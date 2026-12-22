module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# GLMY Elementary Paths, Regular Path Spaces, and Path Complexes

This module develops the foundational combinatorics and differential algebra of
Grigor'yan–Lin–Muranov–Yau (GLMY) elementary paths, regular path spaces, and path complexes on
arbitrary and finite vertex types under standard Lean axioms:

1. **Elementary paths (`PathHomology.ElementaryPath`)**: sequences `Fin (p + 1) → V`, `singleton`,
   `pair`, face deletions `deleteAt`, endpoint truncations `dropLast` and `dropFirst`, simplicial
   face identities `deleteAt_deleteAt_succAbove` and `deleteAt_deleteAt`, vertex insertion
   `insertAt` with fiber characterization `setOf_deleteAt_eq`, duplication `duplicateAt`,
   associative concatenation `append`, pushforward `map`, and regularity.
2. **Full path space $\Lambda_p(V; R)$, boundary, and join**: `PathSpace`, `pathBasisElem`,
   `pathSpace_linearMap_ext`, `pathSpaceCast`, `pathJoin` (associative up to cast), coordinate
   formula `pathBoundary_apply_fintype`, and $\partial^2 = 0$.
3. **Irregular/regular decomposition and regular path space $\mathcal{R}_p(V; R)$**:
   `irregularSubmodule`, `regularSubmodule`, direct-sum decomposition `I_p ⊓ R_p = ⊥` and
   `I_p ⊔ R_p = ⊤`, two-sided ideal invariance of `irregularSubmodule` under `pathJoin`,
   `map_irregularSubmodule_le`, `RegularPath`, `RegularPathSpace`, `regPathJoin`,
   `regularBoundary`, `quotientIrregularEquiv` intertwining `descendedPathBoundary` with
   `regularBoundary`, and `regularBoundary_comp_regularBoundary`.
4. **Abstract, simplicial, and digraph path complexes**: `PathComplex`, `vertexSet`,
   `HasAllVertices`, `truncate`, `ofSimplicialSet`, `mapEquiv`, and `Digraph.pathComplex`.

## Literature references

- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Homotopy theory for digraphs*, Pure Appl. Math.
  Q. 10 (2014), no. 4, 619–674.
- A. Grigor'yan, Y. Muranov, S.-T. Yau, *Homologies of digraphs and Künneth formulas*, Comm. Anal.
  Geom. 25 (2017), 969–1018.
- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Path complexes and their homologies*, J. Math.
  Sci. 248 (2020), no. 5, 564–599.

## Main declarations

- `PathHomology.ElementaryPath`, `PathHomology.ElementaryPath.deleteAt`,
  `PathHomology.ElementaryPath.insertAt`, `PathHomology.ElementaryPath.duplicateAt`,
  `PathHomology.ElementaryPath.append`, `PathHomology.ElementaryPath.IsRegular`
- `PathHomology.PathSpace`, `PathHomology.pathJoin`, `PathHomology.pathBoundary`,
  `PathHomology.pathBoundary_apply_fintype`, `PathHomology.pathBoundary_comp_pathBoundary`
- `PathHomology.irregularSubmodule`, `PathHomology.regularSubmodule`,
  `PathHomology.irregularSubmodule_inf_regularSubmodule`,
  `PathHomology.irregularSubmodule_sup_regularSubmodule`, `PathHomology.map_irregularSubmodule_le`,
  `PathHomology.RegularPath`, `PathHomology.RegularPathSpace`, `PathHomology.regPathJoin`,
  `PathHomology.regularBoundary`, `PathHomology.quotientIrregularEquiv`,
  `PathHomology.regularBoundary_comp_regularBoundary`
- `PathHomology.PathComplex`, `PathHomology.PathComplex.ofSimplicialSet`, `Digraph.pathComplex`,
  `Digraph.pathComplexAllowedOneEquiv`, `Digraph.Iso.mapEquiv_pathComplex`

## References

* Alexander Grigor'yan, Yong Lin, Shing-Tung Yau, *Torsion of digraphs and path complexes*,
  arXiv:2012.07302 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace PathHomology

section ElementaryPaths
variable {V : Type v} {W : Type w}

/-- An elementary `p`-path on `V` is a sequence `(v₀, ..., vₚ)` of `p + 1` vertices. -/
abbrev ElementaryPath (V : Type*) (p : ℕ) : Type _ := Fin (p + 1) → V

namespace ElementaryPath

/-- The elementary `0`-path `(v)` consisting of a single vertex `v`. -/
def singleton (v : V) : ElementaryPath V 0 := fun _ ↦ v

theorem singleton_def (v : V) : singleton v = fun _ ↦ v := by rfl

@[simp, grind =] theorem singleton_apply (v : V) (k : Fin 1) : singleton v k = v := by rfl

/-- `ElementaryPath.singleton` is injective. -/
theorem singleton_injective : Function.Injective (singleton (V := V)) := fun _ _ h ↦ congrFun h 0

@[simp] theorem singleton_inj {u v : V} : singleton u = singleton v ↔ u = v :=
  singleton_injective.eq_iff

/-- Every elementary `0`-path equals `singleton (γ 0)`. -/
theorem eq_singleton (γ : ElementaryPath V 0) : γ = singleton (γ 0) := by
  ext k; rw [Fin.eq_zero k, singleton_apply]

/-- The elementary `1`-path `(u, v)` from `u` to `v`. -/
def pair (u v : V) : ElementaryPath V 1 := Fin.cons u (singleton v)

theorem pair_def (u v : V) : pair u v = Fin.cons u (singleton v) := by rfl

@[simp, grind =] theorem pair_zero (u v : V) : pair u v 0 = u := by rfl

@[simp, grind =] theorem pair_one (u v : V) : pair u v 1 = v := by rfl

/-- Every elementary `1`-path equals `pair (γ 0) (γ 1)`. -/
theorem eq_pair (γ : ElementaryPath V 1) : γ = pair (γ 0) (γ 1) := by
  ext k; fin_cases k <;> simp

/-- Delete the vertex at index `q : Fin (p + 2)` from an elementary `(p + 1)`-path. -/
def deleteAt {p : ℕ} (q : Fin (p + 2)) (γ : ElementaryPath V (p + 1)) : ElementaryPath V p :=
  γ ∘ q.succAbove

theorem deleteAt_def {p : ℕ} (q : Fin (p + 2)) (γ : ElementaryPath V (p + 1)) :
    γ.deleteAt q = γ ∘ q.succAbove := by rfl

@[simp, grind =] theorem deleteAt_apply {p : ℕ} (q : Fin (p + 2))
    (γ : ElementaryPath V (p + 1)) (k : Fin (p + 1)) :
    γ.deleteAt q k = γ (q.succAbove k) := by rfl

/-- Drop the final vertex of an elementary `(p + 1)`-path. -/
def dropLast {p : ℕ} (γ : ElementaryPath V (p + 1)) : ElementaryPath V p :=
  fun k ↦ γ k.castSucc

theorem dropLast_def {p : ℕ} (γ : ElementaryPath V (p + 1)) :
    γ.dropLast = fun k ↦ γ k.castSucc := by rfl

@[simp, grind =] theorem dropLast_apply {p : ℕ} (γ : ElementaryPath V (p + 1))
    (k : Fin (p + 1)) : γ.dropLast k = γ k.castSucc := by rfl

/-- Drop the initial vertex of an elementary `(p + 1)`-path. -/
def dropFirst {p : ℕ} (γ : ElementaryPath V (p + 1)) : ElementaryPath V p := fun k ↦ γ k.succ

theorem dropFirst_def {p : ℕ} (γ : ElementaryPath V (p + 1)) :
    γ.dropFirst = fun k ↦ γ k.succ := by rfl

@[simp, grind =] theorem dropFirst_apply {p : ℕ} (γ : ElementaryPath V (p + 1))
    (k : Fin (p + 1)) : γ.dropFirst k = γ k.succ := by rfl

@[simp, grind =] theorem deleteAt_zero {p : ℕ} (γ : ElementaryPath V (p + 1)) :
    γ.deleteAt 0 = γ.dropFirst := by ext k; simp

@[simp, grind =] theorem deleteAt_last {p : ℕ} (γ : ElementaryPath V (p + 1)) :
    γ.deleteAt (Fin.last (p + 1)) = γ.dropLast := by ext k; simp

/-- Swap identity for two successive vertex deletions along `succAbove` and `predAbove`. -/
theorem deleteAt_deleteAt_succAbove {p : ℕ} (i : Fin (p + 3)) (j : Fin (p + 2))
    (γ : ElementaryPath V (p + 2)) :
    (γ.deleteAt (i.succAbove j)).deleteAt (j.predAbove i) = (γ.deleteAt i).deleteAt j := by
  ext k; simp [Fin.succAbove_succAbove_succAbove_predAbove]

/-- Simplicial face identity: for `q ≤ r`, deleting `r + 1` then `q` equals deleting `q` then `r`.
-/
theorem deleteAt_deleteAt {p : ℕ} {q r : Fin (p + 2)} (hqr : q ≤ r)
    (γ : ElementaryPath V (p + 2)) :
    (γ.deleteAt r.succ).deleteAt q = (γ.deleteAt q.castSucc).deleteAt r := by
  have h1 : q.castSucc.succAbove r = r.succ := Fin.succAbove_castSucc_of_le q r hqr
  have h2 : r.predAbove q.castSucc = q := Fin.predAbove_castSucc_of_le r q hqr
  simpa [h1, h2] using deleteAt_deleteAt_succAbove q.castSucc r γ

/-- Insert a vertex `x : V` at index `q : Fin (p + 2)` into an elementary `p`-path `γ`. -/
def insertAt {p : ℕ} (q : Fin (p + 2)) (x : V) (γ : ElementaryPath V p) :
    ElementaryPath V (p + 1) := q.insertNth x γ

theorem insertAt_def {p : ℕ} (q : Fin (p + 2)) (x : V) (γ : ElementaryPath V p) :
    γ.insertAt q x = q.insertNth x γ := by rfl

@[simp, grind =] theorem insertAt_self {p : ℕ} (q : Fin (p + 2)) (x : V)
    (γ : ElementaryPath V p) : γ.insertAt q x q = x :=
  Fin.insertNth_apply_same (α := fun _ ↦ V) q x γ

@[simp, grind =] theorem insertAt_succAbove {p : ℕ} (q : Fin (p + 2)) (x : V)
    (γ : ElementaryPath V p) (k : Fin (p + 1)) : γ.insertAt q x (q.succAbove k) = γ k :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ V) q x γ k

@[simp, grind =] theorem deleteAt_insertAt_self {p : ℕ} (q : Fin (p + 2)) (x : V)
    (γ : ElementaryPath V p) : (γ.insertAt q x).deleteAt q = γ := by ext k; simp

@[simp, grind =] theorem insertAt_deleteAt_self {p : ℕ} (q : Fin (p + 2))
    (δ : ElementaryPath V (p + 1)) : (δ.deleteAt q).insertAt q (δ q) = δ :=
  Fin.insertNth_self_removeNth (α := fun _ ↦ V) q δ

/-- Inserting a variable vertex `x` at fixed index `q` into `γ` is injective. -/
theorem insertAt_injective {p : ℕ} (q : Fin (p + 2)) (γ : ElementaryPath V p) :
    Function.Injective fun x ↦ γ.insertAt q x :=
  Fin.insertNth_left_injective (α := fun _ ↦ V) γ

/-- Deleting index `q` from `δ` yields `γ` iff `δ = γ.insertAt q (δ q)`. -/
theorem deleteAt_eq_iff {p : ℕ} {q : Fin (p + 2)} {δ : ElementaryPath V (p + 1)}
    {γ : ElementaryPath V p} : δ.deleteAt q = γ ↔ δ = γ.insertAt q (δ q) :=
  ⟨fun h ↦ by rw [← h, insertAt_deleteAt_self], fun h ↦ by rw [h, deleteAt_insertAt_self]⟩

/-- The fiber `{δ | δ.deleteAt q = γ}` equals `Set.range (fun x ↦ γ.insertAt q x)`. -/
theorem setOf_deleteAt_eq {p : ℕ} (q : Fin (p + 2)) (γ : ElementaryPath V p) :
    {δ : ElementaryPath V (p + 1) | δ.deleteAt q = γ} = Set.range fun x ↦ γ.insertAt q x := by
  ext δ
  exact ⟨fun h ↦ ⟨δ q, (deleteAt_eq_iff.mp h).symm⟩,
    fun ⟨x, hx⟩ ↦ hx ▸ deleteAt_insertAt_self q x γ⟩

/-- Push an elementary `p`-path forward along `f : V → W`. -/
def map {p : ℕ} (f : V → W) (γ : ElementaryPath V p) : ElementaryPath W p := f ∘ γ

theorem map_def {p : ℕ} (f : V → W) (γ : ElementaryPath V p) : γ.map f = f ∘ γ := by rfl

@[simp, grind =] theorem map_apply {p : ℕ} (f : V → W) (γ : ElementaryPath V p)
    (k : Fin (p + 1)) : γ.map f k = f (γ k) := by rfl

@[simp] theorem deleteAt_map {p : ℕ} (f : V → W) (q : Fin (p + 2))
    (γ : ElementaryPath V (p + 1)) : (γ.map f).deleteAt q = (γ.deleteAt q).map f := by rfl

@[simp] theorem dropLast_map {p : ℕ} (f : V → W) (γ : ElementaryPath V (p + 1)) :
    (γ.map f).dropLast = γ.dropLast.map f := by rfl

@[simp] theorem dropFirst_map {p : ℕ} (f : V → W) (γ : ElementaryPath V (p + 1)) :
    (γ.map f).dropFirst = γ.dropFirst.map f := by rfl

/-- An elementary `p`-path is regular if no two consecutive vertices coincide. -/
def IsRegular {p : ℕ} (γ : ElementaryPath V p) : Prop :=
  ∀ k : Fin p, γ k.castSucc ≠ γ k.succ

theorem isRegular_def {p : ℕ} (γ : ElementaryPath V p) :
    γ.IsRegular = ∀ k : Fin p, γ k.castSucc ≠ γ k.succ := by rfl

@[grind =] theorem isRegular_iff {p : ℕ} {γ : ElementaryPath V p} :
    γ.IsRegular ↔ ∀ k : Fin p, γ k.castSucc ≠ γ k.succ := by rfl

/-- Constructive decidability of `IsRegular` when `V` has decidable equality. -/
instance instDecidableIsRegular [DecidableEq V] {p : ℕ} (γ : ElementaryPath V p) :
    Decidable γ.IsRegular :=
  inferInstanceAs (Decidable (∀ k : Fin p, γ k.castSucc ≠ γ k.succ))

/-- Every elementary `0`-path is regular. -/
@[simp] theorem isRegular_zero (γ : ElementaryPath V 0) : γ.IsRegular := fun k ↦ Fin.elim0 k

theorem isRegular_singleton (v : V) : (singleton v).IsRegular := isRegular_zero _

@[simp] theorem isRegular_pair_iff {u v : V} : (pair u v).IsRegular ↔ u ≠ v := by
  rw [isRegular_iff]; exact ⟨fun h ↦ h 0, fun h k ↦ by fin_cases k; exact h⟩

/-- Dropping the final vertex preserves regularity. -/
theorem IsRegular.dropLast {p : ℕ} {γ : ElementaryPath V (p + 1)} (h : γ.IsRegular) :
    γ.dropLast.IsRegular := by
  rw [isRegular_iff] at h ⊢
  intro k; rw [dropLast_apply, dropLast_apply, ← Fin.succ_castSucc]; exact h k.castSucc

/-- Dropping the initial vertex preserves regularity. -/
theorem IsRegular.dropFirst {p : ℕ} {γ : ElementaryPath V (p + 1)} (h : γ.IsRegular) :
    γ.dropFirst.IsRegular := by
  rw [isRegular_iff] at h ⊢
  intro k; rw [dropFirst_apply, dropFirst_apply, Fin.succ_castSucc]; exact h k.succ

/-- Strictly monotone paths over a preorder are regular. -/
theorem isRegular_of_strictMono [Preorder V] {p : ℕ} {γ : ElementaryPath V p}
    (h : StrictMono γ) : γ.IsRegular := by
  rw [isRegular_iff]; exact fun k ↦ (h k.castSucc_lt_succ).ne

/-- Injective vertex maps preserve regularity. -/
theorem IsRegular.map {p : ℕ} {f : V → W} (hf : Function.Injective f) {γ : ElementaryPath V p}
    (h : γ.IsRegular) : (γ.map f).IsRegular := by
  rw [isRegular_iff] at h ⊢; exact fun k hk ↦ h k (hf hk)

/-- Index-reassociation equivalence between elementary paths of equal degree. -/
@[expose] def castEquiv {n m : ℕ} (h : n = m) : ElementaryPath V n ≃ ElementaryPath V m where
  toFun p i := p (i.cast (by omega))
  invFun q i := q (i.cast (by omega))
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

@[simp, grind =] theorem castEquiv_apply {n m : ℕ} (h : n = m) (p : ElementaryPath V n)
    (i : Fin (m + 1)) : castEquiv h p i = p (i.cast (by omega)) := rfl

/-- Concatenation of an elementary `n`-path `p` and an elementary `m`-path `q` into an
elementary `(n + m + 1)`-path. -/
@[expose] def append {n m : ℕ} (p : ElementaryPath V n) (q : ElementaryPath V m) :
    ElementaryPath V (n + m + 1) :=
  fun i ↦ Fin.append p q (i.cast (by omega))

theorem append_def {n m : ℕ} (p : ElementaryPath V n) (q : ElementaryPath V m)
    (i : Fin (n + m + 1 + 1)) : p.append q i = Fin.append p q (i.cast (by omega)) := rfl

@[simp, grind =] theorem append_castAdd {n m : ℕ} (p : ElementaryPath V n)
    (q : ElementaryPath V m) (i : Fin (n + 1)) :
    p.append q ((i.castAdd (m + 1)).cast (by omega)) = p i := by
  have hcast : ((i.castAdd (m + 1)).cast (by omega : (n + 1) + (m + 1) = n + m + 1 + 1)).cast
      (by omega : n + m + 1 + 1 = (n + 1) + (m + 1)) = i.castAdd (m + 1) := Fin.ext rfl
  simp [append_def, hcast]

@[simp, grind =] theorem append_natAdd {n m : ℕ} (p : ElementaryPath V n)
    (q : ElementaryPath V m) (j : Fin (m + 1)) :
    p.append q ((Fin.natAdd (n + 1) j).cast (by omega)) = q j := by
  have hcast : ((Fin.natAdd (n + 1) j).cast (by omega : (n + 1) + (m + 1) = n + m + 1 + 1)).cast
      (by omega : n + m + 1 + 1 = (n + 1) + (m + 1)) = Fin.natAdd (n + 1) j := Fin.ext rfl
  simp [append_def, hcast]

theorem append_apply_lt {n m : ℕ} (p : ElementaryPath V n) (q : ElementaryPath V m)
    (i : Fin (n + m + 1 + 1)) (hi : i.val < n + 1) : p.append q i = p ⟨i.val, hi⟩ := by
  have hcast : i.cast (by omega : n + m + 1 + 1 = (n + 1) + (m + 1)) =
      (⟨i.val, hi⟩ : Fin (n + 1)).castAdd (m + 1) := Fin.ext rfl
  rw [append_def, hcast, Fin.append_left]

theorem append_apply_ge {n m : ℕ} (p : ElementaryPath V n) (q : ElementaryPath V m)
    (i : Fin (n + m + 1 + 1)) (hi : n + 1 ≤ i.val) :
    p.append q i = q ⟨i.val - (n + 1), by have := i.isLt; omega⟩ := by
  have hcast : i.cast (by omega : n + m + 1 + 1 = (n + 1) + (m + 1)) =
      Fin.natAdd (n + 1) ⟨i.val - (n + 1), by have := i.isLt; omega⟩ :=
    Fin.ext (by simp [Nat.add_sub_of_le hi])
  rw [append_def, hcast, Fin.append_right]

/-- Associativity of elementary path concatenation up to index reassociation `Fin.cast`. -/
theorem append_assoc {n m k : ℕ} (p : ElementaryPath V n) (q : ElementaryPath V m)
    (r : ElementaryPath V k) :
    (p.append q).append r = (p.append (q.append r)) ∘ Fin.cast (by omega) := by
  ext i; simp only [Function.comp_apply]
  have hi_lt := i.isLt
  by_cases hi₁ : i.val < n + 1
  · have hi₁' : (i.cast (by omega : (n + m + 1) + k + 1 + 1 = n + (m + k + 1) + 1 + 1)).val <
        n + 1 := by rw [Fin.val_cast]; exact hi₁
    have hi₂ : i.val < (n + m + 1) + 1 := by omega
    rw [append_apply_lt (p.append q) r i hi₂, append_apply_lt p q ⟨i.val, hi₂⟩ hi₁,
      append_apply_lt p (q.append r) _ hi₁']
    congr 1
  · have hi₁' : n + 1 ≤
        (i.cast (by omega : (n + m + 1) + k + 1 + 1 = n + (m + k + 1) + 1 + 1)).val := by
      rw [Fin.val_cast]; omega
    rw [append_apply_ge p (q.append r) _ hi₁']; dsimp only [Fin.val_cast]
    by_cases hi₂ : i.val < (n + m + 1) + 1
    · rw [append_apply_lt (p.append q) r i hi₂,
        append_apply_ge p q ⟨i.val, hi₂⟩ (by dsimp only; omega),
        append_apply_lt q r _ (by dsimp only; omega)]
    · rw [append_apply_ge (p.append q) r i (by omega),
        append_apply_ge q r _ (by dsimp only; omega)]
      congr 1; ext; simp; omega

/-- Concatenation of elementary paths is injective in both factors. -/
theorem append_injective {n m : ℕ} :
    Function.Injective (fun pq : ElementaryPath V n × ElementaryPath V m ↦
      pq.1.append pq.2) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h; ext i
  · have hi := congr_fun h ((i.castAdd (m + 1)).cast (by omega))
    change p₁.append q₁ _ = p₂.append q₂ _ at hi
    rwa [append_castAdd, append_castAdd] at hi
  · have hj := congr_fun h ((Fin.natAdd (n + 1) i).cast (by omega))
    change p₁.append q₁ _ = p₂.append q₂ _ at hj
    rwa [append_natAdd, append_natAdd] at hj

/-- Concatenating an irregular path on the left yields an irregular path. -/
theorem not_isRegular_append_left {n m : ℕ} {p : ElementaryPath V n} (hp : ¬ p.IsRegular)
    (q : ElementaryPath V m) : ¬ (p.append q).IsRegular := by
  simp only [isRegular_iff, not_forall, not_not] at hp ⊢
  obtain ⟨i, hi⟩ := hp
  refine ⟨⟨i.val, by omega⟩, ?_⟩
  have h1 : (⟨i.val, by omega⟩ : Fin (n + m + 1)).castSucc =
      (i.castSucc.castAdd (m + 1)).cast (by omega) := Fin.ext rfl
  have h2 : (⟨i.val, by omega⟩ : Fin (n + m + 1)).succ =
      (i.succ.castAdd (m + 1)).cast (by omega) := Fin.ext rfl
  rw [h1, h2, append_castAdd, append_castAdd, hi]

/-- Concatenating an irregular path on the right yields an irregular path. -/
theorem not_isRegular_append_right {n m : ℕ} (p : ElementaryPath V n)
    {q : ElementaryPath V m} (hq : ¬ q.IsRegular) : ¬ (p.append q).IsRegular := by
  simp only [isRegular_iff, not_forall, not_not] at hq ⊢
  obtain ⟨j, hj⟩ := hq
  refine ⟨⟨n + 1 + j.val, by omega⟩, ?_⟩
  have h1 : (⟨n + 1 + j.val, by omega⟩ : Fin (n + m + 1)).castSucc =
      (Fin.natAdd (n + 1) j.castSucc).cast (by omega) := Fin.ext rfl
  have h2 : (⟨n + 1 + j.val, by omega⟩ : Fin (n + m + 1)).succ =
      (Fin.natAdd (n + 1) j.succ).cast (by omega) := Fin.ext (by simp; omega)
  rw [h1, h2, append_natAdd, append_natAdd, hj]

/-- Duplicate vertex `j` of an elementary `n`-path `p` by inserting `p j` at `j.castSucc`. -/
@[expose] def duplicateAt {n : ℕ} (j : Fin (n + 1)) (p : ElementaryPath V n) :
    ElementaryPath V (n + 1) := p.insertAt j.castSucc (p j)

theorem duplicateAt_def {n : ℕ} (j : Fin (n + 1)) (p : ElementaryPath V n) :
    p.duplicateAt j = p.insertAt j.castSucc (p j) := rfl

/-- Every duplicated path `p.duplicateAt j` has equal vertices at `j` and `j + 1`, and hence is
not regular. -/
theorem not_isRegular_duplicateAt {n : ℕ} (j : Fin (n + 1)) (p : ElementaryPath V n) :
    ¬ (p.duplicateAt j).IsRegular := by
  intro hreg
  have h1 : (p.duplicateAt j) j.castSucc = p j := insertAt_self j.castSucc (p j) p
  have h2 : (p.duplicateAt j) j.succ = p j := by
    rw [duplicateAt_def, ← Fin.succAbove_castSucc_self j]
    exact insertAt_succAbove j.castSucc (p j) p j
  exact hreg j (h1.trans h2.symm)

end ElementaryPath
end ElementaryPaths

section FullPathSpace
variable {R : Type u} {V : Type v}

/-- Full `R`-linear path module $\Lambda_p(V; R)$ on elementary `p`-paths. -/
abbrev PathSpace (R : Type*) (V : Type*) [Zero R] (p : ℕ) : Type _ := ElementaryPath V p →₀ R

/-- Standard basis element $e_\gamma \in \Lambda_p(V; R)$ of an elementary `p`-path `γ`. -/
noncomputable def pathBasisElem (R : Type*) [Semiring R] {V : Type*} {p : ℕ}
    (γ : ElementaryPath V p) : PathSpace R V p := Finsupp.single γ 1

theorem pathBasisElem_def (R : Type*) [Semiring R] {p : ℕ} (γ : ElementaryPath V p) :
    pathBasisElem R γ = Finsupp.single γ 1 := by rfl

@[simp] theorem pathBasisElem_self [Semiring R] {p : ℕ} (γ : ElementaryPath V p) :
    pathBasisElem R γ γ = 1 := Finsupp.single_eq_same

theorem pathBasisElem_of_ne [Semiring R] {p : ℕ} {γ δ : ElementaryPath V p} (h : γ ≠ δ) :
    pathBasisElem R γ δ = 0 := Finsupp.single_eq_of_ne h.symm

/-- GLMY alternating boundary operator $\partial : \Lambda_{p+1}(V; R) \to \Lambda_p(V; R)$. -/
noncomputable def pathBoundary (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    PathSpace R V (p + 1) →ₗ[R] PathSpace R V p :=
  Finsupp.linearCombination R fun γ ↦
    ∑ q : Fin (p + 2), (-1 : R) ^ (q : ℕ) • pathBasisElem R (γ.deleteAt q)

theorem pathBoundary_def (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    pathBoundary R V p = Finsupp.linearCombination R fun γ ↦
      ∑ q : Fin (p + 2), (-1 : R) ^ (q : ℕ) • pathBasisElem R (γ.deleteAt q) := by rfl

/-- Evaluation of `pathBoundary` on a basis element `pathBasisElem R γ`. -/
@[simp, grind =] theorem pathBoundary_pathBasisElem (R : Type*) [CommRing R] {V : Type*} {p : ℕ}
    (γ : ElementaryPath V (p + 1)) :
    pathBoundary R V p (pathBasisElem R γ) =
      ∑ q : Fin (p + 2), (-1 : R) ^ (q : ℕ) • pathBasisElem R (γ.deleteAt q) := by
  simp [pathBoundary, pathBasisElem]

/-- Coordinate formula for `pathBoundary` on a finite vertex set `V`. -/
theorem pathBoundary_apply_fintype [CommRing R] [Fintype V] {p : ℕ}
    (v : PathSpace R V (p + 1)) (γ : ElementaryPath V p) :
    pathBoundary R V p v γ =
      ∑ x : V, ∑ q : Fin (p + 2), (-1 : R) ^ (q : ℕ) * v (γ.insertAt q x) := by
  classical
  have hv : v = ∑ δ : ElementaryPath V (p + 1), v δ • pathBasisElem R δ := by
    ext δ; rw [sum_apply, Finset.sum_eq_single δ]
    · simp
    · intro α _ hα; simp [pathBasisElem_of_ne hα]
    · intro h; exact absurd (Finset.mem_univ δ) h
  conv_lhs => rw [hv]
  rw [map_sum, sum_apply]
  simp_rw [map_smul, pathBoundary_pathBasisElem, smul_apply, smul_eq_mul,
    sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ q : Fin (p + 2),
      ∑ δ : ElementaryPath V (p + 1),
        v δ * ((-1 : R) ^ (q : ℕ) * pathBasisElem R (δ.deleteAt q) γ) =
      ∑ x : V, (-1 : R) ^ (q : ℕ) * v (γ.insertAt q x) := fun q ↦ by
    rw [← (Fin.insertNthEquiv (fun _ ↦ V) q).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single γ]
    · have hid : Fin.insertNthEquiv (fun _ ↦ V) q (x, γ) = γ.insertAt q x := rfl
      rw [hid, ElementaryPath.deleteAt_insertAt_self, pathBasisElem_self, mul_one, mul_comm]
    · intro α _ hαγ
      have hid : Fin.insertNthEquiv (fun _ ↦ V) q (x, α) = α.insertAt q x := rfl
      rw [hid, ElementaryPath.deleteAt_insertAt_self, pathBasisElem_of_ne hαγ, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ γ) h
  simp_rw [hinner]; exact Finset.sum_comm

/-- The square of `pathBoundary` vanishes ($\partial^2 = 0$). -/
@[simp] theorem pathBoundary_comp_pathBoundary (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    (pathBoundary R V p).comp (pathBoundary R V (p + 1)) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun γ ↦ LinearMap.ext_ring ?_
  change pathBoundary R V p (pathBoundary R V (p + 1) (pathBasisElem R γ)) = 0
  rw [pathBoundary_pathBasisElem, map_sum]
  simp_rw [map_smul, pathBoundary_pathBasisElem, Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type']
  let term : Fin (p + 3) × Fin (p + 2) → PathSpace R V p := fun ij ↦
    ((-1 : R) ^ (ij.1 : ℕ) * (-1 : R) ^ (ij.2 : ℕ)) •
      pathBasisElem R ((γ.deleteAt ij.1).deleteAt ij.2)
  change ∑ ij : Fin (p + 3) × Fin (p + 2), term ij = 0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ij ↦ ij.1 ≤ ij.2.castSucc) term]
  have hbij : ∑ ij ∈ Finset.univ.filter (fun ij : Fin (p + 3) × Fin (p + 2) ↦
        ¬ ij.1 ≤ ij.2.castSucc), term ij =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin (p + 3) × Fin (p + 2) ↦
        ij.1 ≤ ij.2.castSucc), -term ij := by
    symm
    refine Finset.sum_bij (fun ij _ ↦ (ij.1.succAbove ij.2, ij.2.predAbove ij.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hij
      have hle : i ≤ j.castSucc := (Finset.mem_filter.mp hij).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [Fin.succAbove_of_le_castSucc i j hle, Fin.predAbove_of_le_castSucc j i hle,
        Fin.castSucc_castPred]
      exact Fin.not_le.mpr (lt_of_le_of_lt hle j.castSucc_lt_succ)
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      refine Prod.ext ?_ ?_
      · rw [← Fin.succAbove_succAbove_predAbove i₁ j₁, h1, h2,
          Fin.succAbove_succAbove_predAbove i₂ j₂]
      · rw [← Fin.predAbove_predAbove_succAbove i₁ j₁, h1, h2,
          Fin.predAbove_predAbove_succAbove i₂ j₂]
    · intro ⟨a, b⟩ hab
      have hlt : b.castSucc < a := Fin.not_le.mp (Finset.mem_filter.mp hab).2
      refine ⟨(a.succAbove b, b.predAbove a), ?_,
        Prod.ext (Fin.succAbove_succAbove_predAbove a b) (Fin.predAbove_predAbove_succAbove a b)⟩
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [Fin.succAbove_of_castSucc_lt a b hlt, Fin.predAbove_of_castSucc_lt b a hlt]
      exact Fin.le_castSucc_iff.mpr (by rwa [Fin.succ_pred])
    · intro ⟨i, j⟩ hij
      have hle : i ≤ j.castSucc := (Finset.mem_filter.mp hij).2
      have hi' : (i.succAbove j : ℕ) = (j : ℕ) + 1 := by
        rw [Fin.succAbove_of_le_castSucc i j hle, Fin.val_succ]
      have hj' : (j.predAbove i : ℕ) = (i : ℕ) := by
        rw [Fin.predAbove_of_le_castSucc j i hle, Fin.coe_castPred]
      simp only [term, ElementaryPath.deleteAt_deleteAt_succAbove i j γ, hi', hj', pow_add,
        pow_one, ← neg_smul]
      congr 1; ring
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-- Applying `pathBoundary` twice to any `(p + 2)`-chain yields zero. -/
@[simp] theorem pathBoundary_pathBoundary [CommRing R] {p : ℕ} (v : PathSpace R V (p + 2)) :
    pathBoundary R V p (pathBoundary R V (p + 1) v) = 0 :=
  LinearMap.congr_fun (pathBoundary_comp_pathBoundary R V p) v

/-- Two `R`-linear maps out of `PathSpace R V n` agree iff they agree on all basis elements
`pathBasisElem R γ`. -/
theorem pathSpace_linearMap_ext [CommRing R] {n : ℕ} {M : Type*} [AddCommMonoid M] [Module R M]
    {φ ψ : PathSpace R V n →ₗ[R] M}
    (h : ∀ γ : ElementaryPath V n, φ (pathBasisElem R γ) = ψ (pathBasisElem R γ)) :
    φ = ψ :=
  Finsupp.lhom_ext' fun γ ↦ LinearMap.ext_ring (h γ)

/-- Canonical `R`-linear equivalence `PathSpace R V n ≃ₗ[R] PathSpace R V m` induced by `n = m`.
-/
noncomputable def pathSpaceCast (R : Type*) [CommRing R] {V : Type*} {n m : ℕ} (h : n = m) :
    PathSpace R V n ≃ₗ[R] PathSpace R V m :=
  Finsupp.domLCongr (ElementaryPath.castEquiv h)

@[simp, grind =] theorem pathSpaceCast_pathBasisElem (R : Type*) [CommRing R] {n m : ℕ}
    (h : n = m) (γ : ElementaryPath V n) :
    pathSpaceCast R h (pathBasisElem R γ) = pathBasisElem R (ElementaryPath.castEquiv h γ) := by
  subst h; ext δ; simp [pathSpaceCast, ElementaryPath.castEquiv, pathBasisElem_def]

@[simp, grind =] theorem pathSpaceCast_rfl (R : Type*) [CommRing R] {n : ℕ}
    (ξ : PathSpace R V n) : pathSpaceCast R (rfl : n = n) ξ = ξ := by
  ext γ; simp [pathSpaceCast, ElementaryPath.castEquiv]

/-- The `R`-bilinear path join product
$\Lambda_n(V; R) \otimes_R \Lambda_m(V; R) \to \Lambda_{n + m + 1}(V; R)$ extending
$e_p \cdot e_q = e_{p \cdot q}$ on elementary paths. -/
noncomputable def pathJoin (R : Type*) [CommRing R] {V : Type*} {n m : ℕ} :
    PathSpace R V n →ₗ[R] PathSpace R V m →ₗ[R] PathSpace R V (n + m + 1) :=
  Finsupp.linearCombination R fun p ↦
    Finsupp.linearCombination R fun q ↦ pathBasisElem R (p.append q)

@[simp, grind =] theorem pathJoin_pathBasisElem (R : Type*) [CommRing R] {n m : ℕ}
    (p : ElementaryPath V n) (q : ElementaryPath V m) :
    pathJoin R (pathBasisElem R p) (pathBasisElem R q) = pathBasisElem R (p.append q) := by
  simp [pathJoin, pathBasisElem_def]

/-- Associativity of `pathJoin` up to canonical degree reassociation `pathSpaceCast`. -/
theorem pathJoin_assoc (R : Type*) [CommRing R] {n m k : ℕ}
    (ξ : PathSpace R V n) (η : PathSpace R V m) (ζ : PathSpace R V k) :
    pathSpaceCast R (by omega : (n + m + 1) + k + 1 = n + (m + k + 1) + 1)
      (pathJoin R (pathJoin R ξ η) ζ) = pathJoin R ξ (pathJoin R η ζ) := by
  induction ξ using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | single p a =>
    induction η using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
    | single q b =>
      induction ζ using Finsupp.induction_linear with
      | zero => simp
      | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | single r c =>
        have hp : Finsupp.single p a = a • pathBasisElem R p := by
          ext; simp [pathBasisElem_def]
        have hq : Finsupp.single q b = b • pathBasisElem R q := by
          ext; simp [pathBasisElem_def]
        have hr : Finsupp.single r c = c • pathBasisElem R r := by
          ext; simp [pathBasisElem_def]
        rw [hp, hq, hr]
        simp only [map_smul, LinearMap.smul_apply, pathJoin_pathBasisElem,
          pathSpaceCast_pathBasisElem]
        have heq : ElementaryPath.castEquiv (by omega : (n + m + 1) + k + 1 = n + (m + k + 1) + 1)
            ((p.append q).append r) = p.append (q.append r) := by
          ext i; exact congr_fun (ElementaryPath.append_assoc p q r) (i.cast (by omega))
        rw [heq]

end FullPathSpace

section RegularPathSpace
variable {R : Type u} {V : Type v} {W : Type w}

/-- Irregular submodule $I_p(V; R) \subseteq \Lambda_p(V; R)$ vanishing on regular paths. -/
def irregularSubmodule (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    Submodule R (PathSpace R V p) where
  carrier := {v | ∀ γ : ElementaryPath V p, γ.IsRegular → v γ = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb γ hγ := by simp [ha γ hγ, hb γ hγ]
  smul_mem' c _ ha γ hγ := by simp [ha γ hγ]

@[simp, grind =] theorem mem_irregularSubmodule_iff [CommRing R] {p : ℕ} {v : PathSpace R V p} :
    v ∈ irregularSubmodule R V p ↔
      ∀ γ : ElementaryPath V p, γ.IsRegular → v γ = 0 := by rfl

/-- Every irregular basis path lies in `irregularSubmodule`. -/
theorem pathBasisElem_mem_irregularSubmodule_of_not_isRegular [CommRing R] {p : ℕ}
    {γ : ElementaryPath V p} (hγ : ¬ γ.IsRegular) :
    pathBasisElem R γ ∈ irregularSubmodule R V p :=
  fun _ hδ ↦ pathBasisElem_of_ne fun h ↦ hγ (h ▸ hδ)

/-- `irregularSubmodule R V p` equals the `R`-span of irregular basis paths. -/
theorem irregularSubmodule_eq_span (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    irregularSubmodule R V p =
      Submodule.span R (pathBasisElem R '' {γ : ElementaryPath V p | ¬ γ.IsRegular}) := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [← Finsupp.sum_single v]
    refine Submodule.sum_mem _ fun γ hγ ↦ ?_
    have hnot : ¬ γ.IsRegular := fun hreg ↦ (Finsupp.mem_support_iff.mp hγ) (hv γ hreg)
    have hsingle : Finsupp.single γ (v γ) = v γ • pathBasisElem R γ := by
      ext δ; simp [pathBasisElem_def]
    rw [hsingle]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hnot, rfl⟩)
  · rintro _ ⟨γ, hγ, rfl⟩; exact pathBasisElem_mem_irregularSubmodule_of_not_isRegular hγ

@[simp] theorem irregularSubmodule_zero (R : Type*) [CommRing R] (V : Type*) :
    irregularSubmodule R V 0 = ⊥ := by
  ext v; simp only [mem_irregularSubmodule_iff, Submodule.mem_bot, Finsupp.ext_iff,
    FunLike.coe_zero, Pi.zero_apply]
  exact ⟨fun h γ ↦ h γ (ElementaryPath.isRegular_zero γ), fun h γ _ ↦ h γ⟩

private theorem deleteAt_castSucc_eq_deleteAt_succ_of_eq {p : ℕ} {γ : ElementaryPath V (p + 1)}
    {k : Fin (p + 1)} (hk : γ k.castSucc = γ k.succ) :
    γ.deleteAt k.castSucc = γ.deleteAt k.succ := by
  ext j; rcases lt_trichotomy j k with hlt | rfl | hgt
  · rw [ElementaryPath.deleteAt_apply, ElementaryPath.deleteAt_apply,
      Fin.succAbove_castSucc_of_lt k j hlt, Fin.succAbove_succ_of_le k j hlt.le]
  · rw [ElementaryPath.deleteAt_apply, ElementaryPath.deleteAt_apply,
      Fin.succAbove_castSucc_self, Fin.succAbove_succ_self, hk]
  · rw [ElementaryPath.deleteAt_apply, ElementaryPath.deleteAt_apply,
      Fin.succAbove_castSucc_of_le k j hgt.le, Fin.succAbove_succ_of_lt k j hgt]

private theorem not_isRegular_deleteAt_of_eq {p : ℕ} {γ : ElementaryPath V (p + 1)}
    {k : Fin (p + 1)} (hk : γ k.castSucc = γ k.succ) {q : Fin (p + 2)}
    (hq₁ : q ≠ k.castSucc) (hq₂ : q ≠ k.succ) : ¬ (γ.deleteAt q).IsRegular := by
  rw [ElementaryPath.isRegular_iff]; intro hreg
  have hlt_or_gt : q.val < k.val ∨ k.val + 1 < q.val := by
    have h1 : q.val ≠ k.val := fun h ↦ hq₁ (Fin.ext h)
    have h2 : q.val ≠ k.val + 1 := fun h ↦ hq₂ (Fin.ext h)
    omega
  rcases hlt_or_gt with hlt | hgt
  · have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hlt
    let m : Fin p := k.pred hk0
    have hm : m.succ = k := Fin.succ_pred k hk0
    have hmv : m.val + 1 = k.val := by simpa [Fin.ext_iff] using hm
    have hqm₁ : q ≤ m.castSucc.castSucc := Fin.le_def.mpr (by simp; omega)
    have hqm₂ : q ≤ m.succ.castSucc := Fin.le_def.mpr (by simp; omega)
    exact hreg m (by rw [ElementaryPath.deleteAt_apply, ElementaryPath.deleteAt_apply,
      Fin.succAbove_of_le_castSucc q m.castSucc hqm₁,
      Fin.succAbove_of_le_castSucc q m.succ hqm₂, Fin.succ_castSucc, hm, hk])
  · have hklast : k ≠ Fin.last p := fun h ↦ by have := q.isLt; simp [h] at hgt; omega
    let m : Fin p := k.castPred hklast
    have hm : m.castSucc = k := Fin.castSucc_castPred k hklast
    have hmv : m.val = k.val := by simpa [Fin.ext_iff] using hm
    have hqm₁ : m.castSucc.castSucc < q := Fin.lt_def.mpr (by simp; omega)
    have hqm₂ : m.succ.castSucc < q := Fin.lt_def.mpr (by simp; omega)
    exact hreg m (by rw [ElementaryPath.deleteAt_apply, ElementaryPath.deleteAt_apply,
      Fin.succAbove_of_castSucc_lt q m.castSucc hqm₁,
      Fin.succAbove_of_castSucc_lt q m.succ hqm₂, ← Fin.succ_castSucc, hm, hk])

/-- `pathBoundary` maps irregular `(p + 1)`-chains into irregular `p`-chains
($\partial I_{p+1} \subseteq I_p$). -/
theorem map_irregularSubmodule_le (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    (irregularSubmodule R V (p + 1)).map (pathBoundary R V p) ≤ irregularSubmodule R V p := by
  rw [irregularSubmodule_eq_span R V (p + 1), Submodule.map_span_le]
  rintro _ ⟨γ, hnot, rfl⟩
  change pathBoundary R V p (pathBasisElem R γ) ∈ irregularSubmodule R V p
  rw [Set.mem_ofPred_eq, ElementaryPath.isRegular_iff] at hnot
  push Not at hnot; obtain ⟨k, hk⟩ := hnot
  rw [pathBoundary_pathBasisElem]
  have hne : (k.castSucc : Fin (p + 2)) ≠ k.succ := k.castSucc_lt_succ.ne
  let pairSet : Finset (Fin (p + 2)) := {k.castSucc, k.succ}
  rw [← Finset.sum_sdiff (Finset.subset_univ pairSet)]
  have hpair : ∑ q ∈ pairSet, (-1 : R) ^ (q : ℕ) • pathBasisElem R (γ.deleteAt q) = 0 := by
    rw [Finset.sum_pair hne, deleteAt_castSucc_eq_deleteAt_succ_of_eq hk, Fin.val_castSucc,
      Fin.val_succ, pow_add, pow_one, ← add_smul]; simp
  rw [hpair, add_zero]
  refine Submodule.sum_mem _ fun q hq ↦ Submodule.smul_mem _ _ ?_
  have hq' := (Finset.mem_sdiff.mp hq).2
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
  exact pathBasisElem_mem_irregularSubmodule_of_not_isRegular
    (not_isRegular_deleteAt_of_eq hk hq'.1 hq'.2)

/-- A regular `p`-path on `V` is an elementary `p`-path with no repeated consecutive vertices. -/
abbrev RegularPath (V : Type*) (p : ℕ) : Type _ := {γ : ElementaryPath V p // γ.IsRegular}

namespace RegularPath

/-- Pointwise extensionality for regular `p`-paths. -/
theorem ext {p : ℕ} {α β : RegularPath V p} (h : ∀ k : Fin (p + 1), α.val k = β.val k) :
    α = β :=
  Subtype.ext (funext h)

/-- Regular `0`-path consisting of a single vertex `v`. -/
def singleton (v : V) : RegularPath V 0 :=
  ⟨ElementaryPath.singleton v, ElementaryPath.isRegular_singleton v⟩

theorem singleton_def (v : V) :
    singleton v = ⟨ElementaryPath.singleton v, ElementaryPath.isRegular_singleton v⟩ := by rfl

@[simp, grind =] theorem singleton_coe (v : V) :
    (singleton v).val = ElementaryPath.singleton v := by rfl

theorem singleton_injective : Function.Injective (singleton (V := V)) :=
  fun _ _ h ↦ ElementaryPath.singleton_injective (congrArg Subtype.val h)

@[simp] theorem singleton_inj {u v : V} : singleton u = singleton v ↔ u = v :=
  singleton_injective.eq_iff

theorem eq_singleton (γ : RegularPath V 0) : γ = singleton (γ.val 0) :=
  Subtype.ext (ElementaryPath.eq_singleton γ.val)

/-- Regular `1`-path `(u, v)` for `u ≠ v`. -/
def pair {u v : V} (h : u ≠ v) : RegularPath V 1 :=
  ⟨ElementaryPath.pair u v, ElementaryPath.isRegular_pair_iff.mpr h⟩

theorem pair_def {u v : V} (h : u ≠ v) :
    pair h = ⟨ElementaryPath.pair u v, ElementaryPath.isRegular_pair_iff.mpr h⟩ := by rfl

@[simp, grind =] theorem pair_coe {u v : V} (h : u ≠ v) :
    (pair h).val = ElementaryPath.pair u v := by rfl

/-- Every regular `1`-path equals `pair` applied to its distinct endpoints. -/
theorem eq_pair (γ : RegularPath V 1) :
    γ = pair (u := γ.val 0) (v := γ.val 1) (ElementaryPath.isRegular_iff.mp γ.property 0) :=
  Subtype.ext (ElementaryPath.eq_pair γ.val)

/-- Drop the final vertex of a regular `(p + 1)`-path. -/
def dropLast {p : ℕ} (γ : RegularPath V (p + 1)) : RegularPath V p :=
  ⟨γ.val.dropLast, γ.property.dropLast⟩

theorem dropLast_def {p : ℕ} (γ : RegularPath V (p + 1)) :
    γ.dropLast = ⟨γ.val.dropLast, γ.property.dropLast⟩ := by rfl

@[simp, grind =] theorem dropLast_coe {p : ℕ} (γ : RegularPath V (p + 1)) :
    (γ.dropLast).val = γ.val.dropLast := by rfl

/-- Drop the initial vertex of a regular `(p + 1)`-path. -/
def dropFirst {p : ℕ} (γ : RegularPath V (p + 1)) : RegularPath V p :=
  ⟨γ.val.dropFirst, γ.property.dropFirst⟩

theorem dropFirst_def {p : ℕ} (γ : RegularPath V (p + 1)) :
    γ.dropFirst = ⟨γ.val.dropFirst, γ.property.dropFirst⟩ := by rfl

@[simp, grind =] theorem dropFirst_coe {p : ℕ} (γ : RegularPath V (p + 1)) :
    (γ.dropFirst).val = γ.val.dropFirst := by rfl

/-- Transport regular `p`-paths along `e : V ≃ W`. -/
def mapEquiv {p : ℕ} (e : V ≃ W) : RegularPath V p ≃ RegularPath W p where
  toFun γ := ⟨γ.val.map e, γ.property.map e.injective⟩
  invFun γ := ⟨γ.val.map e.symm, γ.property.map e.symm.injective⟩
  left_inv _ := by apply ext; intro k; simp
  right_inv _ := by apply ext; intro k; simp

@[simp, grind =] theorem mapEquiv_coe {p : ℕ} (e : V ≃ W) (γ : RegularPath V p) :
    (mapEquiv e γ).val = γ.val.map e := by rfl

@[simp, grind =] theorem mapEquiv_symm {p : ℕ} (e : V ≃ W) :
    (mapEquiv e (p := p)).symm = mapEquiv e.symm := by rfl

@[simp] theorem mapEquiv_symm_mapEquiv {p : ℕ} (e : V ≃ W) (γ : RegularPath V p) :
    mapEquiv e.symm (mapEquiv e γ) = γ := (mapEquiv e).symm_apply_apply γ

@[simp] theorem mapEquiv_mapEquiv_symm {p : ℕ} (e : V ≃ W) (γ : RegularPath W p) :
    mapEquiv e (mapEquiv e.symm γ) = γ := (mapEquiv e).apply_symm_apply γ

end RegularPath

/-- Regular path module $\mathcal{R}_p(V; R)$ on regular `p`-paths. -/
abbrev RegularPathSpace (R : Type*) (V : Type*) [Zero R] (p : ℕ) : Type _ :=
  RegularPath V p →₀ R

/-- Standard basis element $e_\gamma \in \mathcal{R}_p(V; R)$ of a regular `p`-path `γ`. -/
noncomputable def regBasisElem (R : Type*) [Semiring R] {V : Type*} {p : ℕ}
    (γ : RegularPath V p) : RegularPathSpace R V p := Finsupp.single γ 1

theorem regBasisElem_def (R : Type*) [Semiring R] {p : ℕ} (γ : RegularPath V p) :
    regBasisElem R γ = Finsupp.single γ 1 := by rfl

@[simp] theorem regBasisElem_self [Semiring R] {p : ℕ} (γ : RegularPath V p) :
    regBasisElem R γ γ = 1 := Finsupp.single_eq_same

theorem regBasisElem_of_ne [Semiring R] {p : ℕ} {γ δ : RegularPath V p} (h : γ ≠ δ) :
    regBasisElem R γ δ = 0 := Finsupp.single_eq_of_ne h.symm

/-- Linear restriction $\Lambda_p(V; R) \to \mathcal{R}_p(V; R)$ discarding irregular paths. -/
noncomputable def toRegularPathSpace (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    PathSpace R V p →ₗ[R] RegularPathSpace R V p :=
  Finsupp.lcomapDomain Subtype.val Subtype.val_injective

theorem toRegularPathSpace_def (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    toRegularPathSpace R V p = Finsupp.lcomapDomain Subtype.val Subtype.val_injective := by rfl

@[simp, grind =] theorem toRegularPathSpace_apply [CommRing R] {p : ℕ} (v : PathSpace R V p)
    (γ : RegularPath V p) : toRegularPathSpace R V p v γ = v γ.val := by rfl

/-- Linear inclusion $\mathcal{R}_p(V; R) \hookrightarrow \Lambda_p(V; R)$ extending by zero. -/
noncomputable def ofRegularPathSpace (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    RegularPathSpace R V p →ₗ[R] PathSpace R V p := Finsupp.lmapDomain R R Subtype.val

theorem ofRegularPathSpace_def (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    ofRegularPathSpace R V p = Finsupp.lmapDomain R R Subtype.val := by rfl

@[simp, grind =] theorem ofRegularPathSpace_regBasisElem [CommRing R] {p : ℕ}
    (γ : RegularPath V p) : ofRegularPathSpace R V p (regBasisElem R γ) = pathBasisElem R γ.val :=
  Finsupp.mapDomain_single

/-- Pointwise evaluation of `ofRegularPathSpace` on an elementary `p`-path `γ`. -/
theorem ofRegularPathSpace_apply [CommRing R] [DecidableEq V] {p : ℕ}
    (v : RegularPathSpace R V p) (γ : ElementaryPath V p) :
    ofRegularPathSpace R V p v γ = if h : γ.IsRegular then v ⟨γ, h⟩ else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]; split_ifs <;> simp
  | single α c =>
    have hmap : ofRegularPathSpace R V p (Finsupp.single α c) = Finsupp.single α.val c :=
      Finsupp.mapDomain_single
    rw [hmap]; split_ifs with h
    · by_cases hα : α.val = γ
      · have hsub : α = ⟨γ, h⟩ := Subtype.ext hα; subst hsub; simp
      · have hsub : α ≠ ⟨γ, h⟩ := fun heq ↦ hα (congrArg Subtype.val heq)
        simp [Finsupp.single_eq_of_ne (Ne.symm hα), Finsupp.single_eq_of_ne (Ne.symm hsub)]
    · exact Finsupp.single_eq_of_ne fun heq ↦ h (heq ▸ α.property)

@[simp] theorem toRegularPathSpace_ofRegularPathSpace [CommRing R] {p : ℕ}
    (v : RegularPathSpace R V p) :
    toRegularPathSpace R V p (ofRegularPathSpace R V p v) = v := by
  classical ext γ; simp [ofRegularPathSpace_apply, γ.property]

@[simp] theorem toRegularPathSpace_pathBasisElem [CommRing R] [DecidableEq V] {p : ℕ}
    (γ : ElementaryPath V p) :
    toRegularPathSpace R V p (pathBasisElem R γ) =
      if h : γ.IsRegular then regBasisElem R ⟨γ, h⟩ else 0 := by
  ext α; rw [toRegularPathSpace_apply]; split_ifs with h
  · by_cases hsub : (⟨γ, h⟩ : RegularPath V p) = α
    · subst hsub; simp
    · have hα : γ ≠ α.val := fun heq ↦ hsub (Subtype.ext heq)
      rw [pathBasisElem_of_ne hα, regBasisElem_of_ne hsub]
  · rw [FunLike.coe_zero, Pi.zero_apply]; exact pathBasisElem_of_ne fun heq ↦ h (heq ▸ α.property)

@[simp] theorem ker_toRegularPathSpace (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    LinearMap.ker (toRegularPathSpace R V p) = irregularSubmodule R V p := by
  ext v; simp only [LinearMap.mem_ker, Finsupp.ext_iff, toRegularPathSpace_apply,
    FunLike.coe_zero, Pi.zero_apply, mem_irregularSubmodule_iff]
  exact ⟨fun h γ hγ ↦ h ⟨γ, hγ⟩, fun h γ ↦ h γ.val γ.property⟩

/-- Regular boundary operator $\partial : \mathcal{R}_{p+1}(V; R) \to \mathcal{R}_p(V; R)$. -/
noncomputable def regularBoundary (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    RegularPathSpace R V (p + 1) →ₗ[R] RegularPathSpace R V p :=
  (toRegularPathSpace R V p).comp ((pathBoundary R V p).comp (ofRegularPathSpace R V (p + 1)))

theorem regularBoundary_def (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    regularBoundary R V p = (toRegularPathSpace R V p).comp
      ((pathBoundary R V p).comp (ofRegularPathSpace R V (p + 1))) := by rfl

/-- Evaluation of `regularBoundary` on `regBasisElem R γ`. -/
@[simp, grind =] theorem regularBoundary_regBasisElem (R : Type*) [CommRing R] {V : Type*}
    [DecidableEq V] {p : ℕ} (γ : RegularPath V (p + 1)) :
    regularBoundary R V p (regBasisElem R γ) =
      ∑ q : Fin (p + 2),
        if h : (γ.val.deleteAt q).IsRegular then
          (-1 : R) ^ (q : ℕ) • regBasisElem R ⟨γ.val.deleteAt q, h⟩
        else 0 := by
  rw [regularBoundary_def]
  simp only [LinearMap.comp_apply, ofRegularPathSpace_regBasisElem, pathBoundary_pathBasisElem,
    map_sum, map_smul, toRegularPathSpace_pathBasisElem]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; split_ifs <;> simp

/-- Degree-`0` evaluation of `regularBoundary` on a regular `1`-path `γ = (u, v)`. -/
theorem regularBoundary_regBasisElem_zero (R : Type*) [CommRing R] {V : Type*}
    (γ : RegularPath V 1) :
    regularBoundary R V 0 (regBasisElem R γ) =
      regBasisElem R γ.dropFirst - regBasisElem R γ.dropLast := by
  classical
  have hbasis : ∀ δ : RegularPath V 0,
      toRegularPathSpace R V 0 (pathBasisElem R δ.val) = regBasisElem R δ := fun δ ↦ by
    rw [toRegularPathSpace_pathBasisElem]; split_ifs with h
    · rfl
    · exact absurd δ.property h
  have h1last : (1 : Fin 2) = Fin.last 1 := rfl
  rw [regularBoundary_def, LinearMap.comp_apply, LinearMap.comp_apply,
    ofRegularPathSpace_regBasisElem, pathBoundary_pathBasisElem, Fin.sum_univ_two, h1last,
    ElementaryPath.deleteAt_zero, ElementaryPath.deleteAt_last, map_add, map_smul, map_smul,
    ← RegularPath.dropFirst_coe, ← RegularPath.dropLast_coe, hbasis, hbasis]
  simp [sub_eq_add_neg]

/-- Coordinate formula for `regularBoundary` on a finite vertex set `V`. -/
theorem regularBoundary_apply_fintype [CommRing R] [Fintype V] [DecidableEq V] {p : ℕ}
    (v : RegularPathSpace R V (p + 1)) (α : RegularPath V p) :
    regularBoundary R V p v α =
      ∑ x : V, ∑ q : Fin (p + 2),
        if h : (α.val.insertAt q x).IsRegular then
          (-1 : R) ^ (q : ℕ) * v ⟨α.val.insertAt q x, h⟩
        else 0 := by
  rw [regularBoundary_def, LinearMap.comp_apply, LinearMap.comp_apply, toRegularPathSpace_apply,
    pathBoundary_apply_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [ofRegularPathSpace_apply]; split_ifs <;> ring

/-- `toRegularPathSpace` intertwines `pathBoundary` with `regularBoundary`. -/
theorem toRegularPathSpace_pathBoundary [CommRing R] {p : ℕ} (v : PathSpace R V (p + 1)) :
    toRegularPathSpace R V p (pathBoundary R V p v) =
      regularBoundary R V p (toRegularPathSpace R V (p + 1) v) := by
  have hmem : v - ofRegularPathSpace R V (p + 1) (toRegularPathSpace R V (p + 1) v) ∈
      irregularSubmodule R V (p + 1) := by
    rw [← ker_toRegularPathSpace, LinearMap.mem_ker, map_sub,
      toRegularPathSpace_ofRegularPathSpace, sub_self]
  have hbd : pathBoundary R V p
      (v - ofRegularPathSpace R V (p + 1) (toRegularPathSpace R V (p + 1) v)) ∈
      LinearMap.ker (toRegularPathSpace R V p) := by
    rw [ker_toRegularPathSpace]; exact map_irregularSubmodule_le R V p ⟨_, hmem, rfl⟩
  rw [LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero] at hbd; exact hbd

/-- Canonical linear isomorphism $\Lambda_p(V; R) / I_p(V; R) \simeq_R \mathcal{R}_p(V; R)$. -/
noncomputable def quotientIrregularEquiv (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    (PathSpace R V p ⧸ irregularSubmodule R V p) ≃ₗ[R] RegularPathSpace R V p :=
  { (irregularSubmodule R V p).liftQ (toRegularPathSpace R V p) (by rw [ker_toRegularPathSpace])
      with
    invFun := (irregularSubmodule R V p).mkQ ∘ ofRegularPathSpace R V p
    left_inv := fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ by
      simp only [Function.comp_apply, Submodule.mkQ_apply, LinearMap.toFun_eq_coe,
        Submodule.liftQ_apply, Submodule.Quotient.eq]
      rw [← ker_toRegularPathSpace, LinearMap.mem_ker, map_sub,
        toRegularPathSpace_ofRegularPathSpace, sub_self]
    right_inv := fun v ↦ by simp }

@[simp, grind =] theorem quotientIrregularEquiv_mk [CommRing R] {p : ℕ} (v : PathSpace R V p) :
    quotientIrregularEquiv R V p (Submodule.Quotient.mk v) = toRegularPathSpace R V p v := by rfl

@[simp, grind =] theorem quotientIrregularEquiv_symm_apply [CommRing R] {p : ℕ}
    (v : RegularPathSpace R V p) :
    (quotientIrregularEquiv R V p).symm v =
      Submodule.Quotient.mk (ofRegularPathSpace R V p v) := by rfl

/-- Descended boundary $\Lambda_{p+1} / I_{p+1} \to \Lambda_p / I_p$. -/
noncomputable def descendedPathBoundary (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    (PathSpace R V (p + 1) ⧸ irregularSubmodule R V (p + 1)) →ₗ[R]
      (PathSpace R V p ⧸ irregularSubmodule R V p) :=
  Submodule.mapQ (irregularSubmodule R V (p + 1)) (irregularSubmodule R V p)
    (pathBoundary R V p) (Submodule.map_le_iff_le_comap.mp (map_irregularSubmodule_le R V p))

/-- `quotientIrregularEquiv` intertwines `descendedPathBoundary` with `regularBoundary`. -/
theorem quotientIrregularEquiv_descendedBoundary (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    (quotientIrregularEquiv R V p).toLinearMap.comp (descendedPathBoundary R V p) =
      (regularBoundary R V p).comp (quotientIrregularEquiv R V (p + 1)).toLinearMap := by
  refine LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun v ↦ ?_
  exact toRegularPathSpace_pathBoundary v

/-- The square of `regularBoundary` vanishes ($\partial^2 = 0$ on $\mathcal{R}_*(V; R)$). -/
@[simp] theorem regularBoundary_comp_regularBoundary (R : Type*) [CommRing R] (V : Type*)
    (p : ℕ) : (regularBoundary R V p).comp (regularBoundary R V (p + 1)) = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  calc regularBoundary R V p (regularBoundary R V (p + 1) v)
      = regularBoundary R V p (regularBoundary R V (p + 1)
          (toRegularPathSpace R V (p + 2) (ofRegularPathSpace R V (p + 2) v))) := by
        rw [toRegularPathSpace_ofRegularPathSpace]
    _ = toRegularPathSpace R V p (pathBoundary R V p
          (pathBoundary R V (p + 1) (ofRegularPathSpace R V (p + 2) v))) := by
        rw [← toRegularPathSpace_pathBoundary, ← toRegularPathSpace_pathBoundary]
    _ = 0 := by rw [pathBoundary_pathBoundary, map_zero]

/-- Applying `regularBoundary` twice to any regular `(p + 2)`-chain yields zero. -/
@[simp] theorem regularBoundary_regularBoundary [CommRing R] {p : ℕ}
    (v : RegularPathSpace R V (p + 2)) :
    regularBoundary R V p (regularBoundary R V (p + 1) v) = 0 :=
  LinearMap.congr_fun (regularBoundary_comp_regularBoundary R V p) v

/-- Linear equivalence on `RegularPathSpace` induced by `e : V ≃ W`. -/
noncomputable def RegularPathSpace.mapEquiv (R : Type*) [CommRing R] (e : V ≃ W) (p : ℕ) :
    RegularPathSpace R V p ≃ₗ[R] RegularPathSpace R W p :=
  Finsupp.domLCongr (RegularPath.mapEquiv e)

@[simp] theorem RegularPathSpace.mapEquiv_regBasisElem [CommRing R] (e : V ≃ W) {p : ℕ}
    (γ : RegularPath V p) :
    RegularPathSpace.mapEquiv R e p (regBasisElem R γ) =
      regBasisElem R (RegularPath.mapEquiv e γ) :=
  Finsupp.domLCongr_single (RegularPath.mapEquiv e) γ 1

@[simp] theorem RegularPathSpace.mapEquiv_apply [CommRing R] (e : V ≃ W) {p : ℕ}
    (v : RegularPathSpace R V p) (γ : RegularPath W p) :
    RegularPathSpace.mapEquiv R e p v γ = v (RegularPath.mapEquiv e.symm γ) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single α c =>
    have hs : RegularPathSpace.mapEquiv R e p (Finsupp.single α c) =
        Finsupp.single (RegularPath.mapEquiv e α) c :=
      Finsupp.domLCongr_single (RegularPath.mapEquiv e) α c
    rw [hs]; by_cases h : RegularPath.mapEquiv e α = γ
    · subst h; simp
    · have h' : α ≠ RegularPath.mapEquiv e.symm γ := fun heq ↦ h (by subst heq; simp)
      simp [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm h')]

@[simp] theorem RegularPathSpace.mapEquiv_symm [CommRing R] (e : V ≃ W) (p : ℕ) :
    (RegularPathSpace.mapEquiv R e p).symm = RegularPathSpace.mapEquiv R e.symm p := by
  rw [RegularPathSpace.mapEquiv, Finsupp.domLCongr_symm, RegularPath.mapEquiv_symm]; rfl

/-- `RegularPathSpace.mapEquiv` commutes with `regularBoundary`. -/
theorem regularBoundary_mapEquiv [CommRing R] (e : V ≃ W) {p : ℕ}
    (v : RegularPathSpace R V (p + 1)) :
    regularBoundary R W p (RegularPathSpace.mapEquiv R e (p + 1) v) =
      RegularPathSpace.mapEquiv R e p (regularBoundary R V p v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single γ c =>
    have hsingle : Finsupp.single γ c = c • regBasisElem R γ := by ext; simp [regBasisElem_def]
    rw [hsingle, map_smul, map_smul, map_smul, map_smul]; congr 1
    rw [RegularPathSpace.mapEquiv_regBasisElem, regularBoundary_regBasisElem,
      regularBoundary_regBasisElem, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hiff : ((RegularPath.mapEquiv e γ).val.deleteAt q).IsRegular ↔
        (γ.val.deleteAt q).IsRegular := by
      rw [RegularPath.mapEquiv_coe, ElementaryPath.deleteAt_map]
      refine ⟨fun h ↦ ?_, fun h ↦ h.map e.injective⟩
      have h' := ElementaryPath.IsRegular.map e.symm.injective h
      have heq : ((γ.val.deleteAt q).map e).map e.symm = γ.val.deleteAt q := by ext k; simp
      rwa [heq] at h'
    split_ifs with hW hV hV
    · rw [map_smul, RegularPathSpace.mapEquiv_regBasisElem]; rfl
    · exact absurd (hiff.mp hW) hV
    · exact absurd (hiff.mpr hV) hW
    · simp

/-- Regular submodule $R_p(V; R) \subseteq \Lambda_p(V; R)$ supported on regular `p`-paths. -/
def regularSubmodule (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    Submodule R (PathSpace R V p) where
  carrier := {v | ∀ γ : ElementaryPath V p, ¬ γ.IsRegular → v γ = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb γ hγ := by simp [ha γ hγ, hb γ hγ]
  smul_mem' _ _ ha γ hγ := by simp [ha γ hγ]

@[simp, grind =] theorem mem_regularSubmodule_iff [CommRing R] {p : ℕ} {v : PathSpace R V p} :
    v ∈ regularSubmodule R V p ↔
      ∀ γ : ElementaryPath V p, ¬ γ.IsRegular → v γ = 0 := by rfl

/-- Every regular basis path lies in `regularSubmodule`. -/
theorem pathBasisElem_mem_regularSubmodule_of [CommRing R] {p : ℕ}
    {γ : ElementaryPath V p} (hγ : γ.IsRegular) :
    pathBasisElem R γ ∈ regularSubmodule R V p :=
  fun _ hδ ↦ pathBasisElem_of_ne fun h ↦ hδ (h ▸ hγ)

/-- Every element in the image of `ofRegularPathSpace R V p` lies in `regularSubmodule R V p`. -/
theorem ofRegularPathSpace_mem_regularSubmodule [CommRing R] {p : ℕ}
    (v : RegularPathSpace R V p) :
    ofRegularPathSpace R V p v ∈ regularSubmodule R V p := fun γ hγ ↦ by
  classical rw [ofRegularPathSpace_apply, dite_eq_right]; exact fun h ↦ absurd h hγ

/-- For every `v : PathSpace R V p`, `v - ofRegularPathSpace R V p (toRegularPathSpace R V p v)`
lies in `irregularSubmodule R V p`. -/
theorem sub_ofRegularPathSpace_toRegularPathSpace_mem_irregularSubmodule [CommRing R] {p : ℕ}
    (v : PathSpace R V p) :
    v - ofRegularPathSpace R V p (toRegularPathSpace R V p v) ∈ irregularSubmodule R V p := by
  rw [← ker_toRegularPathSpace, LinearMap.mem_ker, map_sub, toRegularPathSpace_ofRegularPathSpace,
    sub_self]

/-- Direct-sum disjointness $I_p(V; R) \cap R_p(V; R) = \{0\}$. -/
theorem irregularSubmodule_inf_regularSubmodule (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    irregularSubmodule R V p ⊓ regularSubmodule R V p = ⊥ := by
  rw [eq_bot_iff]; intro v ⟨h₁, h₂⟩; ext γ
  by_cases hγ : γ.IsRegular
  · exact h₁ γ hγ
  · exact h₂ γ hγ

/-- Direct-sum spanning $I_p(V; R) + R_p(V; R) = \Lambda_p(V; R)$. -/
theorem irregularSubmodule_sup_regularSubmodule (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    irregularSubmodule R V p ⊔ regularSubmodule R V p = ⊤ := by
  rw [eq_top_iff]; intro v _
  have hsum : (v - ofRegularPathSpace R V p (toRegularPathSpace R V p v)) +
      ofRegularPathSpace R V p (toRegularPathSpace R V p v) = v := sub_add_cancel _ _
  rw [← hsum]
  exact Submodule.add_mem_sup
    (sub_ofRegularPathSpace_toRegularPathSpace_mem_irregularSubmodule v)
    (ofRegularPathSpace_mem_regularSubmodule _)

/-- On `regularSubmodule R V p`, `ofRegularPathSpace ∘ toRegularPathSpace` is the identity. -/
theorem ofRegularPathSpace_toRegularPathSpace_of_mem_regularSubmodule [CommRing R] {p : ℕ}
    {v : PathSpace R V p} (hv : v ∈ regularSubmodule R V p) :
    ofRegularPathSpace R V p (toRegularPathSpace R V p v) = v := by
  have hbot : v - ofRegularPathSpace R V p (toRegularPathSpace R V p v) ∈
      irregularSubmodule R V p ⊓ regularSubmodule R V p :=
    ⟨sub_ofRegularPathSpace_toRegularPathSpace_mem_irregularSubmodule v,
      Submodule.sub_mem _ hv (ofRegularPathSpace_mem_regularSubmodule _)⟩
  rw [irregularSubmodule_inf_regularSubmodule, Submodule.mem_bot, sub_eq_zero] at hbot
  exact hbot.symm

/-- Canonical extension `ofRegularPathSpace R V p` is injective. -/
theorem ofRegularPathSpace_injective (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    Function.Injective (ofRegularPathSpace R V p) :=
  Function.LeftInverse.injective (toRegularPathSpace_ofRegularPathSpace (R := R) (V := V))

/-- Two `R`-linear maps out of `RegularPathSpace R V p` agree iff they agree on all basis
elements `regBasisElem R γ`. -/
theorem regularPathSpace_linearMap_ext [CommRing R] {p : ℕ} {M : Type*} [AddCommMonoid M]
    [Module R M] {φ ψ : RegularPathSpace R V p →ₗ[R] M}
    (h : ∀ γ : RegularPath V p, φ (regBasisElem R γ) = ψ (regBasisElem R γ)) : φ = ψ :=
  Finsupp.lhom_ext' fun γ ↦ LinearMap.ext_ring (h γ)

/-- Left two-sided ideal property of `irregularSubmodule` under `pathJoin`. -/
theorem pathJoin_mem_irregularSubmodule_left [CommRing R] {n m : ℕ}
    {ξ : PathSpace R V n} (hξ : ξ ∈ irregularSubmodule R V n) (η : PathSpace R V m) :
    pathJoin R ξ η ∈ irregularSubmodule R V (n + m + 1) := by
  rw [← Finsupp.sum_single ξ, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  have hirreg : ¬ p.IsRegular := fun hreg ↦ Finsupp.mem_support_iff.mp hp (hξ p hreg)
  have hsingle : Finsupp.single p (ξ p) = ξ p • pathBasisElem R p := by
    ext; simp [pathBasisElem_def]
  rw [hsingle, map_smul, LinearMap.smul_apply]
  refine Submodule.smul_mem _ _ ?_
  induction η using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | single q b =>
    have hsq : Finsupp.single q b = b • pathBasisElem R q := by
      ext; simp [pathBasisElem_def]
    rw [hsq, map_smul, pathJoin_pathBasisElem]
    exact Submodule.smul_mem _ _
      (pathBasisElem_mem_irregularSubmodule_of_not_isRegular
        (ElementaryPath.not_isRegular_append_left hirreg q))

/-- Right two-sided ideal property of `irregularSubmodule` under `pathJoin`. -/
theorem pathJoin_mem_irregularSubmodule_right [CommRing R] {n m : ℕ}
    (ξ : PathSpace R V n) {η : PathSpace R V m} (hη : η ∈ irregularSubmodule R V m) :
    pathJoin R ξ η ∈ irregularSubmodule R V (n + m + 1) := by
  rw [← Finsupp.sum_single η, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun q hq ↦ ?_
  have hirreg : ¬ q.IsRegular := fun hreg ↦ Finsupp.mem_support_iff.mp hq (hη q hreg)
  have hsingle : Finsupp.single q (η q) = η q • pathBasisElem R q := by
    ext; simp [pathBasisElem_def]
  rw [hsingle, map_smul]
  refine Submodule.smul_mem _ _ ?_
  induction ξ using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ ih₁ ih₂
  | single p a =>
    have hsp : Finsupp.single p a = a • pathBasisElem R p := by
      ext; simp [pathBasisElem_def]
    rw [hsp, map_smul, LinearMap.smul_apply, pathJoin_pathBasisElem]
    exact Submodule.smul_mem _ _
      (pathBasisElem_mem_irregularSubmodule_of_not_isRegular
        (ElementaryPath.not_isRegular_append_right p hirreg))

/-- Induced `R`-bilinear join product on regular path spaces
$\mathcal{R}_n(V; R) \otimes_R \mathcal{R}_m(V; R) \to \mathcal{R}_{n + m + 1}(V; R)$. -/
noncomputable def regPathJoin (R : Type*) [CommRing R] (V : Type*) (n m : ℕ) :
    RegularPathSpace R V n →ₗ[R]
      RegularPathSpace R V m →ₗ[R] RegularPathSpace R V (n + m + 1) where
  toFun x :=
    ((toRegularPathSpace R V (n + m + 1)).comp
      (pathJoin R (ofRegularPathSpace R V n x))).comp (ofRegularPathSpace R V m)
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by simp [map_add]
  map_smul' r x := LinearMap.ext fun y ↦ by simp [map_smul]

@[simp, grind =] theorem regPathJoin_toRegularPathSpace (R : Type*) [CommRing R] (V : Type*)
    (n m : ℕ) (ξ : PathSpace R V n) (η : PathSpace R V m) :
    regPathJoin R V n m (toRegularPathSpace R V n ξ) (toRegularPathSpace R V m η) =
      toRegularPathSpace R V (n + m + 1) (pathJoin R ξ η) := by
  change toRegularPathSpace R V (n + m + 1)
      (pathJoin R (ofRegularPathSpace R V n (toRegularPathSpace R V n ξ))
        (ofRegularPathSpace R V m (toRegularPathSpace R V m η))) =
    toRegularPathSpace R V (n + m + 1) (pathJoin R ξ η)
  have h1 : pathJoin R (ξ - ofRegularPathSpace R V n (toRegularPathSpace R V n ξ)) η ∈
      LinearMap.ker (toRegularPathSpace R V (n + m + 1)) := by
    rw [ker_toRegularPathSpace]
    exact pathJoin_mem_irregularSubmodule_left
      (sub_ofRegularPathSpace_toRegularPathSpace_mem_irregularSubmodule ξ) η
  have h2 : pathJoin R (ofRegularPathSpace R V n (toRegularPathSpace R V n ξ))
      (η - ofRegularPathSpace R V m (toRegularPathSpace R V m η)) ∈
      LinearMap.ker (toRegularPathSpace R V (n + m + 1)) := by
    rw [ker_toRegularPathSpace]
    exact pathJoin_mem_irregularSubmodule_right _
      (sub_ofRegularPathSpace_toRegularPathSpace_mem_irregularSubmodule η)
  rw [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at h1
  rw [LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero] at h2
  exact (h2.symm.trans h1.symm)

end RegularPathSpace

section PathComplexes
variable {V : Type v} {W : Type w}

/-- A GLMY path complex on `V` is a nonempty graded family of allowed regular paths closed under
`dropLast` and `dropFirst`. -/
@[ext]
structure PathComplex (V : Type*) where
  /-- Allowed regular `p`-paths in each degree `p : ℕ`. -/
  allowed : ∀ p : ℕ, Set (RegularPath V p)
  /-- Nonemptiness in at least one degree. -/
  exists_nonempty : ∃ p : ℕ, (allowed p).Nonempty
  /-- Closure under dropping the final vertex. -/
  dropLast_mem : ∀ {p : ℕ} {γ : RegularPath V (p + 1)},
    γ ∈ allowed (p + 1) → γ.dropLast ∈ allowed p
  /-- Closure under dropping the initial vertex. -/
  dropFirst_mem : ∀ {p : ℕ} {γ : RegularPath V (p + 1)},
    γ ∈ allowed (p + 1) → γ.dropFirst ∈ allowed p

namespace PathComplex

/-- Every vertex along an allowed `p`-path belongs to `P.allowed 0` as a singleton. -/
theorem singleton_mem_allowed_zero_of_mem (P : PathComplex V) {p : ℕ}
    {γ : RegularPath V p} (hγ : γ ∈ P.allowed p) (k : Fin (p + 1)) :
    RegularPath.singleton (γ.val k) ∈ P.allowed 0 := by
  induction p with
  | zero => rw [Fin.eq_zero k, ← RegularPath.eq_singleton γ]; exact hγ
  | succ _ ih =>
    cases k using Fin.cases with
    | zero => exact ih (P.dropLast_mem hγ) 0
    | succ j => exact ih (P.dropFirst_mem hγ) j

/-- Every path complex has at least one allowed `0`-path. -/
theorem allowed_zero_nonempty (P : PathComplex V) : (P.allowed 0).Nonempty :=
  let ⟨_, γ, hγ⟩ := P.exists_nonempty
  ⟨RegularPath.singleton (γ.val 0), P.singleton_mem_allowed_zero_of_mem hγ 0⟩

/-- Underlying vertex set `{v : V | RegularPath.singleton v ∈ P.allowed 0}`. -/
def vertexSet (P : PathComplex V) : Set V := {v : V | RegularPath.singleton v ∈ P.allowed 0}

theorem vertexSet_def (P : PathComplex V) :
    P.vertexSet = {v : V | RegularPath.singleton v ∈ P.allowed 0} := by rfl

@[simp, grind =] theorem mem_vertexSet_iff (P : PathComplex V) {v : V} :
    v ∈ P.vertexSet ↔ RegularPath.singleton v ∈ P.allowed 0 := by rfl

/-- The vertex set of any path complex is nonempty. -/
theorem vertexSet_nonempty (P : PathComplex V) : P.vertexSet.Nonempty := by
  obtain ⟨γ, hγ⟩ := P.allowed_zero_nonempty
  exact ⟨γ.val 0, by rwa [mem_vertexSet_iff, ← RegularPath.eq_singleton γ]⟩

/-- `P` contains all vertices of `V` if every singleton `0`-path is allowed. -/
def HasAllVertices (P : PathComplex V) : Prop := ∀ v : V, RegularPath.singleton v ∈ P.allowed 0

theorem hasAllVertices_def (P : PathComplex V) :
    P.HasAllVertices = ∀ v : V, RegularPath.singleton v ∈ P.allowed 0 := by rfl

@[grind =] theorem hasAllVertices_iff (P : PathComplex V) :
    P.HasAllVertices ↔ P.vertexSet = Set.univ := by simp [HasAllVertices, Set.eq_univ_iff_forall]

/-- Degree-truncated path complex keeping allowed paths of length `p ≤ N`. -/
def truncate (P : PathComplex V) (N : ℕ) : PathComplex V where
  allowed p := if p ≤ N then P.allowed p else ∅
  exists_nonempty := ⟨0, by simpa using P.allowed_zero_nonempty⟩
  dropLast_mem {p _} hγ := by
    by_cases hp1 : p + 1 ≤ N
    · have hp : p ≤ N := by omega
      simp only [hp1, hp, ↓reduceIte] at hγ ⊢; exact P.dropLast_mem hγ
    · simp only [hp1, ↓reduceIte] at hγ; exact False.elim hγ
  dropFirst_mem {p _} hγ := by
    by_cases hp1 : p + 1 ≤ N
    · have hp : p ≤ N := by omega
      simp only [hp1, hp, ↓reduceIte] at hγ ⊢; exact P.dropFirst_mem hγ
    · simp only [hp1, ↓reduceIte] at hγ; exact False.elim hγ

@[simp, grind =] theorem truncate_allowed_of_le (P : PathComplex V) {p N : ℕ} (hp : p ≤ N) :
    (P.truncate N).allowed p = P.allowed p := ite_eq_left_iff.mpr fun h ↦ absurd hp h

@[simp, grind =] theorem truncate_allowed_of_gt (P : PathComplex V) {p N : ℕ} (hp : N < p) :
    (P.truncate N).allowed p = ∅ := ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hp)

@[simp] theorem hasAllVertices_truncate_iff (P : PathComplex V) (N : ℕ) :
    (P.truncate N).HasAllVertices ↔ P.HasAllVertices := by simp [HasAllVertices]

/-- Ordered simplicial path complex associated with a nonempty downward-closed family `S` of
nonempty finite vertex subsets over a linearly ordered vertex type `V`. -/
def ofSimplicialSet [LinearOrder V] (S : Set (Finset V))
    (hS_nonempty : ∃ σ ∈ S, σ.Nonempty)
    (hS_down : ∀ {σ τ : Finset V}, τ ∈ S → σ ⊆ τ → σ.Nonempty → σ ∈ S) :
    PathComplex V where
  allowed p := {γ : RegularPath V p | StrictMono γ.val ∧ Finset.univ.image γ.val ∈ S}
  exists_nonempty := by
    obtain ⟨σ, hσ, v, hv⟩ := hS_nonempty
    refine ⟨0, RegularPath.singleton v,
      fun a b hab ↦ absurd hab (Subsingleton.elim (α := Fin 1) a b).not_lt, ?_⟩
    have himg : Finset.univ.image (RegularPath.singleton v).val = {v} := by ext x; simp
    rw [himg]; exact hS_down hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
  dropLast_mem {_ γ} hγ := by
    refine ⟨hγ.1.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h,
      hS_down hγ.2 ?_ ⟨γ.val 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩⟩
    intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem γ.val (Finset.mem_univ k.castSucc)
  dropFirst_mem {_ γ} hγ := by
    refine ⟨hγ.1.comp fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h,
      hS_down hγ.2 ?_ ⟨γ.val 1, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩⟩⟩
    intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem γ.val (Finset.mem_univ k.succ)

@[simp, grind =] theorem mem_ofSimplicialSet_allowed [LinearOrder V] {S : Set (Finset V)}
    {hS_nonempty : ∃ σ ∈ S, σ.Nonempty}
    {hS_down : ∀ {σ τ : Finset V}, τ ∈ S → σ ⊆ τ → σ.Nonempty → σ ∈ S}
    {p : ℕ} {γ : RegularPath V p} :
    γ ∈ (ofSimplicialSet S hS_nonempty hS_down).allowed p ↔
      StrictMono γ.val ∧ Finset.univ.image γ.val ∈ S := by rfl

/-- Transport a path complex along `e : V ≃ W`. -/
def mapEquiv (e : V ≃ W) (P : PathComplex V) : PathComplex W where
  allowed p := RegularPath.mapEquiv e '' P.allowed p
  exists_nonempty :=
    let ⟨p, γ, hγ⟩ := P.exists_nonempty; ⟨p, RegularPath.mapEquiv e γ, γ, hγ, rfl⟩
  dropLast_mem := by
    rintro _ _ ⟨γ, hγ, rfl⟩
    refine ⟨γ.dropLast, P.dropLast_mem hγ, ?_⟩; apply RegularPath.ext; simp
  dropFirst_mem := by
    rintro _ _ ⟨γ, hγ, rfl⟩
    refine ⟨γ.dropFirst, P.dropFirst_mem hγ, ?_⟩; apply RegularPath.ext; simp

@[simp, grind =] theorem mem_mapEquiv_allowed (e : V ≃ W) (P : PathComplex V) {p : ℕ}
    {γ : RegularPath W p} :
    γ ∈ (P.mapEquiv e).allowed p ↔ RegularPath.mapEquiv e.symm γ ∈ P.allowed p := by
  refine ⟨?_, fun h ↦ ⟨RegularPath.mapEquiv e.symm γ, h, by simp⟩⟩
  rintro ⟨α, hα, rfl⟩; simpa using hα

end PathComplex
end PathComplexes
end PathHomology

namespace Digraph
section PathComplex
variable {V : Type v} {W : Type w}

/-- GLMY path complex of a loopless digraph `G` on a nonempty vertex type `V`. -/
def pathComplex [Nonempty V] (G : Digraph V) (hG : G.IsLoopless) :
    PathHomology.PathComplex V where
  allowed p := Set.range fun w : {γ : PathHomology.ElementaryPath V p //
      ∀ k : Fin p, G.Adj (γ k.castSucc) (γ k.succ)} ↦
    ⟨w.val, PathHomology.ElementaryPath.isRegular_iff.mpr fun k ↦ hG.ne_of_adj (w.property k)⟩
  exists_nonempty :=
    let ⟨v⟩ := ‹Nonempty V›
    ⟨0, PathHomology.RegularPath.singleton v,
      ⟨PathHomology.ElementaryPath.singleton v, fun k ↦ Fin.elim0 k⟩, rfl⟩
  dropLast_mem := by
    rintro _ _ ⟨⟨γ, hγ⟩, rfl⟩
    refine ⟨⟨γ.dropLast, fun k ↦ ?_⟩, rfl⟩
    rw [PathHomology.ElementaryPath.dropLast_apply, PathHomology.ElementaryPath.dropLast_apply,
      ← Fin.succ_castSucc]
    exact hγ k.castSucc
  dropFirst_mem := by
    rintro _ _ ⟨⟨γ, hγ⟩, rfl⟩
    refine ⟨⟨γ.dropFirst, fun k ↦ ?_⟩, rfl⟩
    rw [PathHomology.ElementaryPath.dropFirst_apply, PathHomology.ElementaryPath.dropFirst_apply,
      Fin.succ_castSucc]
    exact hγ k.succ

@[simp, grind =] theorem mem_pathComplex_allowed_iff [Nonempty V] {G : Digraph V}
    {hG : G.IsLoopless} {p : ℕ} {γ : PathHomology.RegularPath V p} :
    γ ∈ (G.pathComplex hG).allowed p ↔ ∀ k : Fin p, G.Adj (γ.val k.castSucc) (γ.val k.succ) :=
  ⟨fun ⟨w, hw⟩ ↦ hw ▸ w.property, fun h ↦ ⟨⟨γ.val, h⟩, rfl⟩⟩

/-- Every vertex is an allowed `0`-path in `G.pathComplex hG`. -/
theorem hasAllVertices_pathComplex [Nonempty V] (G : Digraph V) (hG : G.IsLoopless) :
    (G.pathComplex hG).HasAllVertices :=
  fun _ ↦ mem_pathComplex_allowed_iff.mpr fun k ↦ Fin.elim0 k

@[simp] theorem pathComplex_allowed_zero [Nonempty V] (G : Digraph V) (hG : G.IsLoopless) :
    (G.pathComplex hG).allowed 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ mem_pathComplex_allowed_iff.mpr fun k ↦ Fin.elim0 k

/-- Bijection between allowed `1`-paths of `G.pathComplex hG` and directed arcs of `G`. -/
def pathComplexAllowedOneEquiv [Nonempty V] (G : Digraph V) (hG : G.IsLoopless) :
    (G.pathComplex hG).allowed 1 ≃ {e : V × V // G.Adj e.1 e.2} where
  toFun γ := ⟨(γ.val.val 0, γ.val.val 1), mem_pathComplex_allowed_iff.mp γ.property 0⟩
  invFun e := ⟨PathHomology.RegularPath.pair (hG.ne_of_adj e.property),
    mem_pathComplex_allowed_iff.mpr fun k ↦ by fin_cases k; simpa using e.property⟩
  left_inv γ := Subtype.ext (PathHomology.RegularPath.eq_pair γ.val).symm
  right_inv _ := by ext <;> simp

@[simp] theorem pathComplexAllowedOneEquiv_apply_coe [Nonempty V] (G : Digraph V)
    (hG : G.IsLoopless) (γ : (G.pathComplex hG).allowed 1) :
    (G.pathComplexAllowedOneEquiv hG γ).val = (γ.val.val 0, γ.val.val 1) := by rfl

@[simp] theorem pathComplexAllowedOneEquiv_symm_coe [Nonempty V] (G : Digraph V)
    (hG : G.IsLoopless) (e : {e : V × V // G.Adj e.1 e.2}) :
    ((G.pathComplexAllowedOneEquiv hG).symm e).val =
      PathHomology.RegularPath.pair (hG.ne_of_adj e.property) := by rfl

/-- A digraph isomorphism `φ : G₁.Iso G₂` transports `G₁.pathComplex` onto
`G₂.pathComplex`. -/
theorem Iso.mapEquiv_pathComplex [Nonempty V] [Nonempty W] {G₁ : Digraph V} {G₂ : Digraph W}
    (φ : G₁.Iso G₂) (hG₁ : G₁.IsLoopless) :
    (G₁.pathComplex hG₁).mapEquiv φ.toEquiv =
      G₂.pathComplex (φ.isLoopless_iff.mp hG₁) := by
  ext p γ
  simp only [PathHomology.PathComplex.mem_mapEquiv_allowed, mem_pathComplex_allowed_iff,
    PathHomology.RegularPath.mapEquiv_coe, PathHomology.ElementaryPath.map_apply]
  exact forall_congr' fun _ ↦ φ.symm.map_rel_iff

end PathComplex
end Digraph
