module

public import PaperLib.Combinatorics.Hypergraph.CodegreeTuran
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Choose.Basic

/-!
# Shadows and Links of Partite Uniform Hypergraphs: The Frankl–Füredi–Kalai Theorem

This module builds on `shadowHypergraph` (`PaperLib.Combinatorics.Hypergraph.CodegreeTuran`) to
develop the `i`-th iterated shadow hypergraph `iterShadowHypergraph`, the vertex-subset link
hypergraph `setLink`, shadow-link commutation, `k`-partite uniform hypergraphs `IsKPartite`, and the
Frankl–Füredi–Kalai partite shadow theorem on finite `r`-uniform hypergraphs
(`TauCeti.UniformHypergraph`):

1. **Iterated shadow hypergraphs (`iterShadowHypergraph`)**:
   bundling `(Finset.shadow)^[i] H.edges` as an `(r - i)`-uniform hypergraph, step commutation
   `edges_shadow_iterShadowHypergraph`, and exact codimension-`i` face membership
   `mem_iterShadowHypergraph_edges_iff`.
2. **Vertex-subset link hypergraphs (`setLink`) and shadow-link commutation**:
   the `(r - #S)`-uniform link `(H.edges.filter (S ⊆ ·)).image (· \ S)`, membership
   characterizations `mem_setLink_edges_iff_disjoint_union` and `mem_setLink_edges_iff`, exact
   codegree identity `card_edges_setLink_eq_codegree`, and shadow-link commutation
   `shadow_setLink_eq` (`∂ L_H(S) = L_{∂ H}(S)`).
3. **`k`-partite uniform hypergraphs (`IsKPartite`) and hereditary closure**:
   homomorphisms into `complete r (Fin k)`, closure under `shadowHypergraph` and
   `iterShadowHypergraph`, and `(k - #S)`-partiteness of `H.setLink S` for shadow faces
   (`IsKPartite.setLink_of_mem_iterShadow`, `IsKPartite.setLink_of_mem_iterShadow_of_lt`,
   and the sharp boundary witness `not_isKPartite_zero_setLink_complete`).
4. **Frankl–Füredi–Kalai partite shadow theorem** (proved in Lean with standard Lean axioms via
   outer induction on `r ≥ 2`, inner induction on `k ≥ r`, color-class link decomposition, and an
   elementary weighted polynomial identity):
   - `frankl_furedi_kalai_pow`: normalized integer-power shadow inequality,
   - `frankl_furedi_kalai_shadow`: normalized `(1 / r)` vs. `(1 / (r - 1))` root-density form,
   - `choose_mul_rpow_le_card_shadow`: explicit real-power shadow lower bound,
   - `frankl_furedi_kalai_iterShadow`: chained `i`-th iterated partite shadow inequality.
5. **Attainment and sharpness witnesses**:
   exact equality on `complete r (Fin k)` (`frankl_furedi_kalai_eq_complete`) and refutation of the
   `k = 3, r = 3` inequality on the non-`3`-partite `complete 3 (Fin 4)`
   (`not_isKPartite_three_complete_three_fin4`,
   `not_frankl_furedi_kalai_pow_complete_three_fin4`).

## Main declarations

- `TauCeti.UniformHypergraph.iterShadowHypergraph`, `iterShadowHypergraph_def`,
  `edges_iterShadowHypergraph`, `iterShadowHypergraph_zero`, `edges_iterShadowHypergraph_one`,
  `edges_shadow_iterShadowHypergraph`, `mem_iterShadowHypergraph_edges_iff`
- `TauCeti.UniformHypergraph.setLink`, `setLink_def`, `edges_setLink`,
  `mem_setLink_edges_iff_disjoint_union`, `mem_setLink_edges_iff`,
  `card_edges_setLink_eq_codegree`, `shadow_setLink_eq`
- `TauCeti.UniformHypergraph.IsKPartite`, `isKPartite_def`, `isKPartite_iff`,
  `IsHom.shadowHypergraph_complete`, `IsKPartite.shadowHypergraph`,
  `IsKPartite.iterShadowHypergraph`, `IsKPartite.setLink_of_mem_iterShadow`,
  `IsKPartite.setLink_of_mem_iterShadow_of_lt`
- `TauCeti.UniformHypergraph.frankl_furedi_kalai_pow`,
  `TauCeti.UniformHypergraph.frankl_furedi_kalai_shadow`,
  `TauCeti.UniformHypergraph.choose_mul_rpow_le_card_shadow`,
  `TauCeti.UniformHypergraph.frankl_furedi_kalai_iterShadow`
- `TauCeti.UniformHypergraph.frankl_furedi_kalai_eq_complete`,
  `TauCeti.UniformHypergraph.not_isKPartite_three_complete_three_fin4`,
  `TauCeti.UniformHypergraph.not_frankl_furedi_kalai_pow_complete_three_fin4`,
  `TauCeti.UniformHypergraph.not_isKPartite_zero_setLink_complete`

## References

* Xizhi Liu, Jie Ma, Tianhen Wang, Tianming Zhu, *Uniquely colorable hypergraphs*,
  arXiv:2409.01654 (2024) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Iterated shadow hypergraphs -/

section ShadowHypergraph

variable {r : ℕ} {V : Type*}

private lemma sized_iterate_shadow [DecidableEq V] (i : ℕ) (H : UniformHypergraph r V) :
    (((Finset.shadow)^[i] H.edges : Finset (Finset V)) : Set (Finset V)).Sized (r - i) := by
  induction i with
  | zero => simpa using H.sized_edges
  | succ i ih =>
    rw [Function.iterate_succ_apply', Nat.sub_succ]
    exact ih.shadow

/-- The `i`-th iterated shadow hypergraph `∂^(i) H` of an `r`-uniform hypergraph `H`, forming an
`(r - i)`-uniform hypergraph with hyperedge finset `(Finset.shadow)^[i] H.edges`. -/
def iterShadowHypergraph [DecidableEq V] (i : ℕ) (H : UniformHypergraph r V) :
    UniformHypergraph (r - i) V where
  edges := (Finset.shadow)^[i] H.edges
  edge_card _ hA := by exact sized_iterate_shadow i H hA

/-- Definitional unfolding of `H.iterShadowHypergraph i`. -/
lemma iterShadowHypergraph_def [DecidableEq V] (i : ℕ) (H : UniformHypergraph r V) :
    H.iterShadowHypergraph i =
      ⟨(Finset.shadow)^[i] H.edges, fun _ hA ↦ by exact sized_iterate_shadow i H hA⟩ := by rfl

/-- The hyperedge finset of `H.iterShadowHypergraph i` is `(Finset.shadow)^[i] H.edges`. -/
@[simp, grind =] lemma edges_iterShadowHypergraph [DecidableEq V] (i : ℕ)
    (H : UniformHypergraph r V) :
    (H.iterShadowHypergraph i).edges = (Finset.shadow)^[i] H.edges := by rfl

/-- The `0`-th iterated shadow hypergraph of `H` is `H` itself. -/
@[simp, grind =] lemma iterShadowHypergraph_zero [DecidableEq V] (H : UniformHypergraph r V) :
    H.iterShadowHypergraph 0 = H := by
  ext e
  simp

/-- The `1`-st iterated shadow hypergraph of `H` has hyperedge finset `H.shadow`. -/
lemma edges_iterShadowHypergraph_one [DecidableEq V] (H : UniformHypergraph r V) :
    (H.iterShadowHypergraph 1).edges = H.shadow := by rfl

/-- Taking the shadow of the `i`-th iterated shadow hypergraph yields the `(i + 1)`-st iterated
shadow hyperedges. -/
lemma edges_shadow_iterShadowHypergraph [DecidableEq V] (i : ℕ) (H : UniformHypergraph r V) :
    (H.iterShadowHypergraph i).shadow = (H.iterShadowHypergraph (i + 1)).edges := by
  rw [shadow_def, edges_iterShadowHypergraph, edges_iterShadowHypergraph,
    Function.iterate_succ_apply']

/-- For `i ≤ r`, a finset `A` belongs to `(H.iterShadowHypergraph i).edges` if and only if
`#A = r - i` and `A` is contained in some hyperedge of `H`. -/
theorem mem_iterShadowHypergraph_edges_iff [DecidableEq V] {i : ℕ} {H : UniformHypergraph r V}
    (hi : i ≤ r) {A : Finset V} :
    A ∈ (H.iterShadowHypergraph i).edges ↔ #A = r - i ∧ ∃ e ∈ H.edges, A ⊆ e := by
  rw [edges_iterShadowHypergraph, Finset.mem_shadow_iterate_iff_exists_sdiff]
  constructor
  · rintro ⟨e, he, hAe, hsdiff⟩
    have hcard : #e = r := H.edge_card e he
    have hle : #A ≤ r := hcard ▸ card_le_card hAe
    rw [card_sdiff_of_subset hAe, hcard] at hsdiff
    exact ⟨by omega, e, he, hAe⟩
  · rintro ⟨hA, e, he, hAe⟩
    refine ⟨e, he, hAe, ?_⟩
    rw [card_sdiff_of_subset hAe, H.edge_card e he, hA]
    omega

end ShadowHypergraph

/-! ### Vertex-subset link hypergraphs and shadow-link commutation -/

section SetLink

variable {r : ℕ} {V : Type*} [DecidableEq V]

/-- The vertex-subset link hypergraph `L_H(S)` of `S : Finset V` in an `r`-uniform hypergraph `H`,
consisting of all `(r - #S)`-element complements `e \ S` for hyperedges `e ∈ H.edges` containing
`S`. -/
def setLink (H : UniformHypergraph r V) (S : Finset V) : UniformHypergraph (r - #S) V where
  edges := (H.edges.filter (S ⊆ ·)).image (· \ S)
  edge_card f hf := by
    rcases mem_image.mp hf with ⟨e, he, rfl⟩
    rcases mem_filter.mp he with ⟨heH, hSe⟩
    rw [card_sdiff_of_subset hSe, H.edge_card e heH]

/-- Definitional unfolding of `H.setLink S`. -/
lemma setLink_def (H : UniformHypergraph r V) (S : Finset V) :
    H.setLink S = ⟨(H.edges.filter (S ⊆ ·)).image (· \ S), fun f hf ↦ by
      rcases mem_image.mp hf with ⟨e, he, rfl⟩
      rcases mem_filter.mp he with ⟨heH, hSe⟩
      rw [card_sdiff_of_subset hSe, H.edge_card e heH]⟩ := by rfl

/-- The hyperedge finset of `H.setLink S` is `(H.edges.filter (S ⊆ ·)).image (· \ S)`. -/
lemma edges_setLink (H : UniformHypergraph r V) (S : Finset V) :
    (H.setLink S).edges = (H.edges.filter (S ⊆ ·)).image (· \ S) := by rfl

/-- A finset `f` is an edge of `H.setLink S` if and only if `S` and `f` are disjoint and
`S ∪ f ∈ H.edges`. -/
theorem mem_setLink_edges_iff_disjoint_union {H : UniformHypergraph r V} {S f : Finset V} :
    f ∈ (H.setLink S).edges ↔ Disjoint S f ∧ S ∪ f ∈ H.edges := by
  rw [edges_setLink, mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases mem_filter.mp he with ⟨heH, hSe⟩
    exact ⟨disjoint_sdiff_self_right, by rwa [union_sdiff_of_subset hSe]⟩
  · rintro ⟨hdisj, hunion⟩
    exact ⟨S ∪ f, mem_filter.mpr ⟨hunion, subset_union_left⟩, union_sdiff_cancel_left hdisj⟩

/-- A finset `f` is an edge of `H.setLink S` if and only if `S` and `f` are disjoint,
`#f = r - #S`, and `S ∪ f ∈ H.edges`. -/
theorem mem_setLink_edges_iff {H : UniformHypergraph r V} {S f : Finset V} :
    f ∈ (H.setLink S).edges ↔ Disjoint S f ∧ #f = r - #S ∧ S ∪ f ∈ H.edges := by
  rw [mem_setLink_edges_iff_disjoint_union]
  refine ⟨fun ⟨hdisj, hunion⟩ ↦ ⟨hdisj, ?_, hunion⟩, fun ⟨hdisj, _, hunion⟩ ↦ ⟨hdisj, hunion⟩⟩
  have hec := H.edge_card (S ∪ f) hunion
  rw [card_union_of_disjoint hdisj] at hec
  omega

/-- The number of hyperedges in the link `H.setLink S` equals the codegree `H.codegree S`. -/
@[simp, grind =] theorem card_edges_setLink_eq_codegree (H : UniformHypergraph r V)
    (S : Finset V) : #(H.setLink S).edges = H.codegree S := by
  rw [edges_setLink, codegree_def]
  refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
  rw [← union_sdiff_of_subset (mem_filter.mp he₁).2,
    ← union_sdiff_of_subset (mem_filter.mp he₂).2, hEq]

/-- **Shadow-link commutation** (`∂ L_H(S) = L_{∂ H}(S)`): for every `S : Finset V`, the shadow of
the link of `S` in `H` coincides with the link of `S` in `H.shadowHypergraph` (both sides being
empty when `#S ≥ r`). -/
theorem shadow_setLink_eq (H : UniformHypergraph r V) (S : Finset V) :
    (H.setLink S).shadow = (H.shadowHypergraph.setLink S).edges := by
  ext g
  rw [mem_shadow_iff_exists_erase, edges_setLink (H := H.shadowHypergraph), mem_image]
  constructor
  · rintro ⟨f, hf, x, hxf, rfl⟩
    rcases mem_setLink_edges_iff_disjoint_union.mp hf with ⟨hdisj, hunion⟩
    have hxS : x ∉ S := Finset.disjoint_right.mp hdisj hxf
    have hxe : x ∈ S ∪ f := mem_union_right S hxf
    refine ⟨(S ∪ f).erase x, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [edges_shadowHypergraph]
      exact erase_mem_shadow hunion hxe
    · intro u hu
      exact mem_erase.mpr ⟨fun hux ↦ hxS (hux ▸ hu), mem_union_left f hu⟩
    · ext u
      simp only [mem_sdiff, mem_erase, mem_union]
      exact ⟨fun ⟨⟨hux, huSf⟩, huS⟩ ↦ ⟨hux, huSf.resolve_left huS⟩,
        fun ⟨hux, huf⟩ ↦ ⟨⟨hux, Or.inr huf⟩, fun huS ↦ Finset.disjoint_left.mp hdisj huS huf⟩⟩
  · rintro ⟨A, hA, rfl⟩
    rcases mem_filter.mp hA with ⟨hA_sh, hSA⟩
    rw [edges_shadowHypergraph, mem_shadow_iff_exists_erase] at hA_sh
    rcases hA_sh with ⟨e, heH, x, hxe, rfl⟩
    have hxS : x ∉ S := fun hxS ↦ (mem_erase.mp (hSA hxS)).1 rfl
    have hSe : S ⊆ e := fun u hu ↦ (mem_erase.mp (hSA hu)).2
    refine ⟨e \ S, ?_, x, mem_sdiff.mpr ⟨hxe, hxS⟩, ?_⟩
    · rw [edges_setLink]
      exact mem_image_of_mem _ (mem_filter.mpr ⟨heH, hSe⟩)
    · ext u
      simp only [mem_erase, mem_sdiff]
      tauto

end SetLink

/-! ### `k`-partite uniform hypergraphs and hereditary closure -/

section Partite

variable {r : ℕ} {V : Type*}

/-- An `r`-uniform hypergraph `H` is **`k`-partite** (`H.IsKPartite k`) if it admits a hypergraph
homomorphism `φ : V → Fin k` into `complete r (Fin k)` (equivalently, a `k`-coloring injective on
every hyperedge of `H`). -/
def IsKPartite (k : ℕ) (H : UniformHypergraph r V) : Prop :=
  ∃ φ : V → Fin k, H.IsHom (complete r (Fin k)) φ

/-- Definitional unfolding of `H.IsKPartite k`. -/
lemma isKPartite_def (k : ℕ) (H : UniformHypergraph r V) :
    H.IsKPartite k = ∃ φ : V → Fin k, H.IsHom (complete r (Fin k)) φ := by rfl

/-- Logical characterization of `H.IsKPartite k`. -/
@[simp, grind =] lemma isKPartite_iff {k : ℕ} {H : UniformHypergraph r V} :
    H.IsKPartite k ↔ ∃ φ : V → Fin k, H.IsHom (complete r (Fin k)) φ := Iff.rfl

/-- Any homomorphism `φ : V → Fin k` from `H` to `complete r (Fin k)` (`1 ≤ r`) is also a
homomorphism from `H.shadowHypergraph` to `complete (r - 1) (Fin k)`. -/
theorem IsHom.shadowHypergraph_complete [DecidableEq V] {k : ℕ} {H : UniformHypergraph r V}
    {φ : V → Fin k} (hr : 1 ≤ r) (hφ : H.IsHom (complete r (Fin k)) φ) :
    H.shadowHypergraph.IsHom (complete (r - 1) (Fin k)) φ := by
  rw [isHom_complete_right_iff] at hφ ⊢
  intro A hA
  rw [edges_shadowHypergraph, mem_shadow_iff hr] at hA
  rcases hA with ⟨_, e, heH, hAe⟩
  exact (hφ e heH).mono hAe

/-- If `1 ≤ r` and `H` is `k`-partite, then `H.shadowHypergraph` is `k`-partite. -/
theorem IsKPartite.shadowHypergraph [DecidableEq V] {k : ℕ} {H : UniformHypergraph r V}
    (hr : 1 ≤ r) (hH : H.IsKPartite k) : H.shadowHypergraph.IsKPartite k :=
  let ⟨φ, hφ⟩ := hH; ⟨φ, hφ.shadowHypergraph_complete hr⟩

/-- If `i ≤ r` and `H` is `k`-partite, then `H.iterShadowHypergraph i` is `k`-partite. -/
theorem IsKPartite.iterShadowHypergraph [DecidableEq V] {i k : ℕ} {H : UniformHypergraph r V}
    (hi : i ≤ r) (hH : H.IsKPartite k) : (H.iterShadowHypergraph i).IsKPartite k := by
  rcases hH with ⟨φ, hφ⟩
  refine ⟨φ, isHom_complete_right_iff.mpr fun A hA ↦ ?_⟩
  rcases (mem_iterShadowHypergraph_edges_iff hi).mp hA with ⟨_, e, heH, hAe⟩
  exact ((isHom_complete_right_iff.mp hφ) e heH).mono hAe

/-- If `#S < k`, `S ∈ (H.iterShadowHypergraph (r - #S)).edges`, and `H` is `k`-partite, then
`H.setLink S` is `(k - #S)`-partite.

When `#S < r`, the hypothesis `#S < k` holds automatically
(`IsKPartite.setLink_of_mem_iterShadow_of_lt`), whereas at `#S = r = k` with `1 ≤ k`, `V` is
nonempty while `Fin (k - #S) = Fin 0` is empty (`not_isKPartite_zero_setLink_complete`). -/
theorem IsKPartite.setLink_of_mem_iterShadow [DecidableEq V] {k : ℕ} {H : UniformHypergraph r V}
    {S : Finset V} (hSk : #S < k)
    (hSmem : S ∈ (H.iterShadowHypergraph (r - #S)).edges) (hH : H.IsKPartite k) :
    (H.setLink S).IsKPartite (k - #S) := by
  classical
  rcases hH with ⟨φ, hφ⟩
  have hsub_le : r - #S ≤ r := Nat.sub_le r #S
  rcases (mem_iterShadowHypergraph_edges_iff hsub_le).mp hSmem with ⟨_, e₀, he₀, hSe₀⟩
  have hinj_e₀ : Set.InjOn φ e₀ := (isHom_complete_right_iff.mp hφ) e₀ he₀
  have hinj_S : Set.InjOn φ S := hinj_e₀.mono hSe₀
  let R : Finset (Fin k) := Finset.univ \ S.image φ
  have hcard_img : #(S.image φ) = #S := card_image_of_injOn hinj_S
  have hcard_R : #R = k - #S := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard_img]
  have hFintypeR : Fintype.card R = k - #S := by rw [Fintype.card_coe, hcard_R]
  let ψ : R ≃ Fin (k - #S) := Fintype.equivFinOfCardEq hFintypeR
  let c₀ : Fin (k - #S) := ⟨0, Nat.sub_pos_of_lt hSk⟩
  let φ' : V → Fin (k - #S) := fun v ↦
    if hv : φ v ∈ R then ψ ⟨φ v, hv⟩ else c₀
  refine ⟨φ', isHom_complete_right_iff.mpr fun f hf ↦ ?_⟩
  rcases mem_setLink_edges_iff_disjoint_union.mp hf with ⟨hdisj, hunion⟩
  have hinj_uf := (isHom_complete_right_iff.mp hφ) (S ∪ f) hunion
  have hf_R : ∀ u ∈ f, φ u ∈ R := fun u huf ↦ by
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    rw [mem_image]
    rintro ⟨s, hsS, hEq⟩
    have hsu : s = u :=
      hinj_uf (mem_coe.mpr (mem_union_left f hsS)) (mem_coe.mpr (mem_union_right S huf)) hEq
    exact Finset.disjoint_left.mp hdisj hsS (hsu ▸ huf)
  intro u₁ hu₁ u₂ hu₂ hEq
  have hu₁' : u₁ ∈ f := mem_coe.mp hu₁
  have hu₂' : u₂ ∈ f := mem_coe.mp hu₂
  have h₁ : φ u₁ ∈ R := hf_R u₁ hu₁'
  have h₂ : φ u₂ ∈ R := hf_R u₂ hu₂'
  simp only [φ', h₁, h₂, ↓reduceDIte] at hEq
  have hφEq : φ u₁ = φ u₂ := congrArg Subtype.val (ψ.injective hEq)
  exact hinj_uf (mem_coe.mpr (mem_union_right S hu₁'))
    (mem_coe.mpr (mem_union_right S hu₂')) hφEq

/-- For any strict face `#S < r` belonging to `(H.iterShadowHypergraph (r - #S)).edges` of a
`k`-partite `r`-uniform hypergraph `H`, `#S < k` holds automatically and `H.setLink S` is
`(k - #S)`-partite. -/
theorem IsKPartite.setLink_of_mem_iterShadow_of_lt [DecidableEq V] {k : ℕ}
    {H : UniformHypergraph r V} {S : Finset V} (hSr : #S < r)
    (hSmem : S ∈ (H.iterShadowHypergraph (r - #S)).edges) (hH : H.IsKPartite k) :
    (H.setLink S).IsKPartite (k - #S) := by
  have hSk : #S < k := by
    rcases hH with ⟨φ, hφ⟩
    rcases (mem_iterShadowHypergraph_edges_iff (Nat.sub_le r #S)).mp hSmem with ⟨_, e₀, he₀, _⟩
    have hinj := (isHom_complete_right_iff.mp hφ) e₀ he₀
    have hrk : r ≤ k := by
      calc r = #e₀ := (H.edge_card e₀ he₀).symm
        _ = #(e₀.image φ) := (card_image_of_injOn hinj).symm
        _ ≤ #(Finset.univ : Finset (Fin k)) := card_le_card (subset_univ _)
        _ = k := by simp
    exact lt_of_lt_of_le hSr hrk
  exact hH.setLink_of_mem_iterShadow hSk hSmem

end Partite

/-! ### Elementary weighted power-difference polynomial inequality -/

section PolynomialInequality

private lemma weighted_power_diff_poly_eq (m : ℕ) (w : ℝ) :
    (m : ℝ) * w ^ (m + 1) - ((m : ℝ) + 1) * w ^ m + 1 =
      (w - 1) ^ 2 * ∑ j ∈ range m, ((j : ℝ) + 1) * w ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, mul_add, ← ih]
    push_cast
    ring

private lemma one_add_div_mul_pow_sub_one_le_pow {m : ℕ} (hm : 1 ≤ m) {w : ℝ} (hw : 0 ≤ w) :
    1 + (((m : ℝ) + 1) / (m : ℝ)) * (w ^ m - 1) ≤ w ^ (m + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hsum_nonneg : 0 ≤ ∑ j ∈ range m, ((j : ℝ) + 1) * w ^ j :=
    sum_nonneg fun j _ ↦ mul_nonneg (by positivity) (pow_nonneg hw j)
  have hpoly_nonneg : 0 ≤ (m : ℝ) * w ^ (m + 1) - ((m : ℝ) + 1) * w ^ m + 1 := by
    rw [weighted_power_diff_poly_eq]
    exact mul_nonneg (sq_nonneg (w - 1)) hsum_nonneg
  rw [div_mul_eq_mul_div, ← sub_nonneg]
  have hrew : w ^ (m + 1) - (1 + ((m : ℝ) + 1) * (w ^ m - 1) / (m : ℝ)) =
      ((m : ℝ) * w ^ (m + 1) - ((m : ℝ) + 1) * w ^ m + 1) / (m : ℝ) := by
    field_simp [hm_pos.ne']
    ring
  rw [hrew]
  exact div_nonneg hpoly_nonneg hm_pos.le

end PolynomialInequality

/-! ### Binomial absorption helpers, color-class decomposition, and the FFK theorem -/

section FranklFurediKalai

private lemma mul_choose_pred_eq_sub_mul_choose {k r : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * ((k - 1).choose r : ℝ) = ((k - r : ℕ) : ℝ) * (k.choose r : ℝ) := by
  have hnat : (k - 1).choose r * k = k.choose r * (k - r) := by
    simpa [Nat.sub_add_cancel hk] using Nat.choose_mul_succ_eq (k - 1) r
  have hnat' : k * (k - 1).choose r = (k - r) * k.choose r := by
    rw [Nat.mul_comm k, hnat, Nat.mul_comm]
  exact_mod_cast hnat'

private lemma mul_choose_pred_pred_eq_mul_choose {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    (k : ℝ) * ((k - 1).choose (r - 1) : ℝ) = (r : ℝ) * (k.choose r : ℝ) := by
  have hnat : k * (k - 1).choose (r - 1) = k.choose r * r := by
    simpa [Nat.sub_add_cancel hk, Nat.sub_add_cancel hr] using
      Nat.add_one_mul_choose_eq (k - 1) (r - 1)
  have hnat' : k * (k - 1).choose (r - 1) = r * k.choose r := by
    rw [hnat, Nat.mul_comm]
  exact_mod_cast hnat'

private lemma exists_color_class_decomp {r k : ℕ} {V : Type*} [DecidableEq V]
    (hr : 2 ≤ r) (hrk : r ≤ k) (H : UniformHypergraph r V) (hH : H.IsKPartite k) :
    ∃ (H₀ : UniformHypergraph r V) (V_k : Finset V) (D₀ D₁ : Finset (Finset V)),
      H₀.IsKPartite (k - 1) ∧
      (k = r → H₀.edges = ∅) ∧
      (∀ v ∈ V_k, (H.setLink {v}).IsKPartite (k - 1)) ∧
      #H.edges = #H₀.edges + ∑ v ∈ V_k, #(H.setLink {v}).edges ∧
      #H.shadow = #D₀ + #D₁ ∧
      #H₀.shadow ≤ #D₀ ∧
      (∀ v ∈ V_k, #(H.setLink {v}).edges ≤ #D₀) ∧
      (∑ v ∈ V_k, #(H.setLink {v}).shadow) ≤ #D₁ := by
  rcases hH with ⟨φ, hφ⟩
  have hk2 : 2 ≤ k := le_trans hr hrk
  let cLast : Fin k := ⟨k - 1, by omega⟩
  let cZero : Fin (k - 1) := ⟨0, by omega⟩
  let V_supp : Finset V := H.edges.biUnion id
  let V_k : Finset V := V_supp.filter (fun v ↦ φ v = cLast)
  let H₀ : UniformHypergraph r V :=
    ⟨H.edges.filter (fun e ↦ cLast ∉ e.image φ),
      fun e he ↦ H.edge_card e (mem_filter.mp he).1⟩
  let D₀ : Finset (Finset V) := H.shadow.filter (fun A ↦ cLast ∉ A.image φ)
  let D₁ : Finset (Finset V) := H.shadow.filter (fun A ↦ cLast ∈ A.image φ)
  let φ' : V → Fin (k - 1) := fun v ↦
    if hv : (φ v).val < k - 1 then ⟨(φ v).val, hv⟩ else cZero
  have hφ'_lt : ∀ {u : V}, φ u ≠ cLast → (φ u).val < k - 1 := fun {u} hne ↦ by
    have hlt : (φ u).val < k := (φ u).isLt
    have hval : (φ u).val ≠ k - 1 := fun hEq ↦ hne (Fin.ext hEq)
    omega
  have hφ'_inj_of_notMem : ∀ {S : Finset V}, cLast ∉ S.image φ → Set.InjOn φ S →
      Set.InjOn φ' S := by
    intro S hnot hinj u₁ hu₁ u₂ hu₂ hEq
    have hne₁ : φ u₁ ≠ cLast := fun hc ↦ hnot (mem_image.mpr ⟨u₁, mem_coe.mp hu₁, hc⟩)
    have hne₂ : φ u₂ ≠ cLast := fun hc ↦ hnot (mem_image.mpr ⟨u₂, mem_coe.mp hu₂, hc⟩)
    have hlt₁ := hφ'_lt hne₁
    have hlt₂ := hφ'_lt hne₂
    simp only [φ', hlt₁, hlt₂, ↓reduceDIte, Fin.mk.injEq] at hEq
    exact hinj hu₁ hu₂ (Fin.ext hEq)
  have hH₀_part : H₀.IsKPartite (k - 1) := by
    refine ⟨φ', isHom_complete_right_iff.mpr fun e he ↦ ?_⟩
    rcases mem_filter.mp he with ⟨heH, hnot⟩
    exact hφ'_inj_of_notMem hnot ((isHom_complete_right_iff.mp hφ) e heH)
  have hH₀_eq_r : k = r → H₀.edges = ∅ := by
    intro hkr
    rcases H₀.isKPartite_iff.mp hH₀_part with ⟨ψ, hψ⟩
    rw [eq_empty_iff_forall_notMem]
    intro e he
    have hinj := (isHom_complete_right_iff.mp hψ) e he
    have hle : #e ≤ k - 1 := by
      calc #e = #(e.image ψ) := (card_image_of_injOn hinj).symm
        _ ≤ #(Finset.univ : Finset (Fin (k - 1))) := card_le_card (subset_univ _)
        _ = k - 1 := by simp
    have hcard : #e = r := H₀.edge_card e he
    omega
  have hLv_notMem : ∀ {v : V}, v ∈ V_k → ∀ {f : Finset V}, f ∈ (H.setLink {v}).edges →
      v ∉ f ∧ insert v f ∈ H.edges ∧ cLast ∉ f.image φ := by
    intro v hv f hf
    have hφv : φ v = cLast := (mem_filter.mp hv).2
    rcases mem_setLink_edges_iff_disjoint_union.mp hf with ⟨hdisj, hunion⟩
    have hvnot : v ∉ f := Finset.disjoint_singleton_left.mp hdisj
    have hins : insert v f ∈ H.edges := by simpa [singleton_union] using hunion
    have hinj := (isHom_complete_right_iff.mp hφ) (insert v f) hins
    have hcnot : cLast ∉ f.image φ := by
      rw [mem_image]
      rintro ⟨u, huf, hφu⟩
      have huv : u = v := hinj (mem_coe.mpr (mem_insert_of_mem huf))
        (mem_coe.mpr (mem_insert_self v f)) (hφu.trans hφv.symm)
      exact hvnot (huv ▸ huf)
    exact ⟨hvnot, hins, hcnot⟩
  have hLv_part : ∀ v ∈ V_k, (H.setLink {v}).IsKPartite (k - 1) := by
    intro v hv
    refine ⟨φ', isHom_complete_right_iff.mpr fun f hf ↦ ?_⟩
    obtain ⟨_, hins, hcnot⟩ := hLv_notMem hv hf
    have hinj_f : Set.InjOn φ f :=
      ((isHom_complete_right_iff.mp hφ) (insert v f) hins).mono
        (fun x hx ↦ mem_coe.mpr (mem_insert_of_mem (mem_coe.mp hx)))
    exact hφ'_inj_of_notMem hcnot hinj_f
  have hedge_split : #H.edges = #H₀.edges + ∑ v ∈ V_k, #(H.setLink {v}).edges := by
    let E₁ : Finset (Finset V) := H.edges.filter (fun e ↦ cLast ∈ e.image φ)
    have hpart : #H.edges = #H₀.edges + #E₁ := by
      have h := card_filter_add_card_filter_not (s := H.edges) (p := fun e ↦ cLast ∈ e.image φ)
      rw [add_comm] at h
      exact h.symm
    rw [hpart]
    congr 1
    have hdisj_bi : (V_k : Set V).PairwiseDisjoint (fun v ↦ H.edges.filter ({v} ⊆ ·)) := by
      intro v₁ hv₁ v₂ hv₂ hne
      refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
      have hv₁e : v₁ ∈ e := singleton_subset_iff.mp (mem_filter.mp he₁).2
      have hv₂e : v₂ ∈ e := singleton_subset_iff.mp (mem_filter.mp he₂).2
      have hinj := (isHom_complete_right_iff.mp hφ) e (mem_filter.mp he₁).1
      have hφ₁ : φ v₁ = cLast := (mem_filter.mp (mem_coe.mp hv₁)).2
      have hφ₂ : φ v₂ = cLast := (mem_filter.mp (mem_coe.mp hv₂)).2
      exact hne (hinj (mem_coe.mpr hv₁e) (mem_coe.mpr hv₂e) (hφ₁.trans hφ₂.symm))
    have hE₁_eq : E₁ = V_k.biUnion (fun v ↦ H.edges.filter ({v} ⊆ ·)) := by
      ext e
      simp only [E₁, mem_filter, mem_image, mem_biUnion, singleton_subset_iff]
      constructor
      · rintro ⟨heH, v, hve, hφv⟩
        have hv_supp : v ∈ V_supp := mem_biUnion.mpr ⟨e, heH, hve⟩
        exact ⟨v, mem_filter.mpr ⟨hv_supp, hφv⟩, heH, hve⟩
      · rintro ⟨v, hv, heH, hve⟩
        exact ⟨heH, v, hve, (mem_filter.mp hv).2⟩
    rw [hE₁_eq, card_biUnion hdisj_bi]
    refine sum_congr rfl fun v _ ↦ ?_
    rw [card_edges_setLink_eq_codegree, codegree_def]
  have hsh_split : #H.shadow = #D₀ + #D₁ := by
    have h := card_filter_add_card_filter_not (s := H.shadow) (p := fun A ↦ cLast ∈ A.image φ)
    rw [add_comm] at h
    exact h.symm
  have hH₀_sh_le : #H₀.shadow ≤ #D₀ := by
    refine card_le_card fun A hA ↦ ?_
    rw [mem_shadow_iff_exists_erase] at hA
    rcases hA with ⟨e, he₀, x, hxe, rfl⟩
    rcases mem_filter.mp he₀ with ⟨heH, hcnot⟩
    refine mem_filter.mpr ⟨erase_mem_shadow heH hxe, ?_⟩
    intro hc
    exact hcnot (image_subset_iff.mpr
      (fun u hu ↦ mem_image_of_mem φ (erase_subset x e hu)) hc)
  have hLv_le_D₀ : ∀ v ∈ V_k, #(H.setLink {v}).edges ≤ #D₀ := by
    intro v hv
    refine card_le_card fun f hf ↦ ?_
    obtain ⟨hvnot, hins, hcnot⟩ := hLv_notMem hv hf
    refine mem_filter.mpr ⟨?_, hcnot⟩
    have her : (insert v f).erase v = f := erase_insert hvnot
    rw [← her]
    exact erase_mem_shadow hins (mem_insert_self v f)
  have hD₁_ge : (∑ v ∈ V_k, #(H.setLink {v}).shadow) ≤ #D₁ := by
    let F : V → Finset (Finset V) := fun v ↦ (H.setLink {v}).shadow.image (insert v)
    have hF_card : ∀ v ∈ V_k, #(F v) = #(H.setLink {v}).shadow := by
      intro v hv
      refine card_image_of_injOn fun g₁ hg₁ g₂ hg₂ hEq ↦ ?_
      have hg₁' : g₁ ∈ (H.setLink {v}).shadow := mem_coe.mp hg₁
      have hg₂' : g₂ ∈ (H.setLink {v}).shadow := mem_coe.mp hg₂
      rw [mem_shadow_iff_exists_erase] at hg₁' hg₂'
      rcases hg₁' with ⟨f₁, hf₁, x₁, _, rfl⟩
      rcases hg₂' with ⟨f₂, hf₂, x₂, _, rfl⟩
      have hv₁ : v ∉ f₁.erase x₁ := fun h ↦ (hLv_notMem hv hf₁).1 (erase_subset x₁ f₁ h)
      have hv₂ : v ∉ f₂.erase x₂ := fun h ↦ (hLv_notMem hv hf₂).1 (erase_subset x₂ f₂ h)
      have hEr := congrArg (fun s : Finset V ↦ s.erase v) hEq
      rwa [erase_insert hv₁, erase_insert hv₂] at hEr
    have hF_sub : ∀ v ∈ V_k, F v ⊆ D₁ := by
      intro v hv B hB
      rcases mem_image.mp hB with ⟨g, hg, rfl⟩
      rw [mem_shadow_iff_exists_erase] at hg
      rcases hg with ⟨f, hf, x, hxf, rfl⟩
      obtain ⟨hvnot, hins, _⟩ := hLv_notMem hv hf
      have hxv : x ≠ v := fun hEq ↦ hvnot (hEq ▸ hxf)
      have her_eq : insert v (f.erase x) = (insert v f).erase x := by
        ext u
        simp only [mem_insert, mem_erase]
        refine ⟨?_, ?_⟩
        · rintro (rfl | ⟨hux, huf⟩)
          · exact ⟨hxv.symm, Or.inl rfl⟩
          · exact ⟨hux, Or.inr huf⟩
        · rintro ⟨hux, rfl | huf⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hux, huf⟩
      refine mem_filter.mpr ⟨?_, ?_⟩
      · rw [her_eq]
        exact erase_mem_shadow hins (mem_insert_of_mem hxf)
      · exact mem_image.mpr ⟨v, mem_insert_self v _, (mem_filter.mp hv).2⟩
    have hF_disj : (V_k : Set V).PairwiseDisjoint F := by
      intro v₁ hv₁ v₂ hv₂ hne
      have hv₁' : v₁ ∈ V_k := mem_coe.mp hv₁
      have hv₂' : v₂ ∈ V_k := mem_coe.mp hv₂
      refine Finset.disjoint_left.mpr fun B hB₁ hB₂ ↦ ?_
      rcases mem_image.mp hB₁ with ⟨g₁, _, rfl⟩
      rcases mem_image.mp hB₂ with ⟨g₂, hg₂, hEq⟩
      rw [mem_shadow_iff_exists_erase] at hg₂
      rcases hg₂ with ⟨f₂, hf₂, x₂, _, rfl⟩
      have hcnot₂ : cLast ∉ (f₂.erase x₂).image φ := fun hc ↦
        (hLv_notMem hv₂' hf₂).2.2
          (image_subset_iff.mpr (fun u hu ↦ mem_image_of_mem φ (erase_subset x₂ f₂ hu)) hc)
      have hv₁_in : v₁ ∈ insert v₂ (f₂.erase x₂) := hEq ▸ mem_insert_self v₁ g₁
      rcases mem_insert.mp hv₁_in with hv₁₂ | hv₁g₂
      · exact hne hv₁₂
      · exact hcnot₂ (mem_image.mpr ⟨v₁, hv₁g₂, (mem_filter.mp hv₁').2⟩)
    calc ∑ v ∈ V_k, #(H.setLink {v}).shadow
        = ∑ v ∈ V_k, #(F v) := sum_congr rfl fun v hv ↦ (hF_card v hv).symm
      _ = #(V_k.biUnion F) := (card_biUnion hF_disj).symm
      _ ≤ #D₁ := card_le_card (biUnion_subset.mpr hF_sub)
  exact ⟨H₀, V_k, D₀, D₁, hH₀_part, hH₀_eq_r, hLv_part, hedge_split, hsh_split,
    hH₀_sh_le, hLv_le_D₀, hD₁_ge⟩

private lemma pow_le_iff_le {n : ℕ} {a b : ℝ} (hn : n ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ n ≤ b ^ n ↔ a ≤ b := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [← Real.rpow_natCast, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_iff ha hb hn_pos

private lemma ffk_pow_base_two {V : Type*} [DecidableEq V] :
    ∀ {k : ℕ}, 2 ≤ k → ∀ H : UniformHypergraph 2 V, H.IsKPartite k →
      (#H.edges : ℝ) / (k.choose 2 : ℝ) ≤ ((#H.shadow : ℝ) / (k.choose 1 : ℝ)) ^ 2 := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    intro H hH
    obtain ⟨H₀, V_k, D₀, D₁, _, hH₀_eq, _, hedge_split, hsh_split, _, hLv_le_D₀, hD₁_ge⟩ :=
      exists_color_class_decomp le_rfl le_rfl H hH
    have hH₀_zero : #H₀.edges = 0 := by rw [hH₀_eq rfl, card_empty]
    let V_pos := V_k.filter (fun v ↦ (H.setLink {v}).edges.Nonempty)
    let x : ℝ := (#D₀ : ℝ)
    let m : ℝ := (#V_pos : ℝ)
    have hsum_edges : (∑ v ∈ V_k, (#(H.setLink {v}).edges : ℝ)) ≤ m * x := by
      have hsplit : ∑ v ∈ V_k, #(H.setLink {v}).edges = ∑ v ∈ V_pos, #(H.setLink {v}).edges := by
        rw [sum_filter]
        refine sum_congr rfl fun v _ ↦ ?_
        split_ifs with hne
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      have hle_nat : ∑ v ∈ V_k, #(H.setLink {v}).edges ≤ #V_pos * #D₀ := by
        rw [hsplit]
        calc ∑ v ∈ V_pos, #(H.setLink {v}).edges
            ≤ ∑ _v ∈ V_pos, #D₀ := sum_le_sum fun v hv ↦ hLv_le_D₀ v (mem_filter.mp hv).1
          _ = #V_pos * #D₀ := by rw [sum_const, smul_eq_mul]
      change (∑ v ∈ V_k, (#(H.setLink {v}).edges : ℝ)) ≤ (#V_pos : ℝ) * (#D₀ : ℝ)
      exact_mod_cast hle_nat
    have hD₁_m : m ≤ (#D₁ : ℝ) := by
      have h1_nat : #V_pos ≤ ∑ v ∈ V_k, #(H.setLink {v}).shadow := by
        calc #V_pos = ∑ _v ∈ V_pos, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ v ∈ V_pos, #(H.setLink {v}).shadow := by
              refine sum_le_sum fun v hv ↦ ?_
              rcases (mem_filter.mp hv).2 with ⟨f, hf⟩
              have hf1 : #f = 1 := (H.setLink {v}).edge_card f hf
              rcases card_eq_one.mp hf1 with ⟨u, rfl⟩
              exact card_pos.mpr ⟨({u} : Finset V).erase u,
                erase_mem_shadow hf (mem_singleton_self u)⟩
          _ ≤ ∑ v ∈ V_k, #(H.setLink {v}).shadow :=
              sum_le_sum_of_subset (filter_subset _ _)
      change (#V_pos : ℝ) ≤ (#D₁ : ℝ)
      exact_mod_cast h1_nat.trans hD₁_ge
    have hEdges_le : (#H.edges : ℝ) ≤ m * x := by
      have hcast : (#H.edges : ℝ) = (#H₀.edges : ℝ) + ∑ v ∈ V_k, (#(H.setLink {v}).edges : ℝ) := by
        exact_mod_cast hedge_split
      rw [hcast, hH₀_zero, Nat.cast_zero, zero_add]
      exact hsum_edges
    have hSh_ge : x + m ≤ (#H.shadow : ℝ) := by
      have hcast : (#H.shadow : ℝ) = (#D₀ : ℝ) + (#D₁ : ℝ) := by exact_mod_cast hsh_split
      change (#D₀ : ℝ) + (#V_pos : ℝ) ≤ (#H.shadow : ℝ)
      rw [hcast]
      exact add_le_add_right hD₁_m _
    have hc2 : ((2 + 0).choose 2 : ℝ) = 1 := by norm_num
    have hc1 : ((2 + 0).choose 1 : ℝ) = 2 := by norm_num
    rw [hc2, hc1, div_one]
    have hx_nonneg : 0 ≤ x := Nat.cast_nonneg _
    have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
    have hsq : m * x ≤ ((x + m) / 2) ^ 2 := by
      have hdiff : ((x + m) / 2) ^ 2 - m * x = ((x - m) / 2) ^ 2 := by ring
      linarith [sq_nonneg ((x - m) / 2)]
    have hmon : ((x + m) / 2) ^ 2 ≤ ((#H.shadow : ℝ) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact hEdges_le.trans (hsq.trans hmon)
  | succ d ih =>
    intro H hH
    let k := 2 + (d + 1)
    have hk_eq : 2 + (d + 1) = k := rfl
    have hk3 : 3 ≤ k := by omega
    have hk1_ge2 : 2 ≤ k - 1 := by omega
    obtain ⟨H₀, V_k, D₀, D₁, hH₀_part, _, _, hedge_split, hsh_split,
      hH₀_sh_le, hLv_le_D₀, hD₁_ge⟩ := exists_color_class_decomp le_rfl (by omega) H hH
    let V_pos := V_k.filter (fun v ↦ (H.setLink {v}).edges.Nonempty)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    let x : ℝ := (#D₀ : ℝ) / ((k - 1 : ℕ) : ℝ)
    let m : ℝ := (#V_pos : ℝ)
    have hx_mul : ((k - 1 : ℕ) : ℝ) * x = (#D₀ : ℝ) := mul_div_cancel₀ _ hk1_pos.ne'
    have hH₀_bound : (#H₀.edges : ℝ) ≤ ((k - 1).choose 2 : ℝ) * x ^ 2 := by
      have hk_pred : k - 1 = 2 + d := by omega
      have hH₀_ih : (#H₀.edges : ℝ) / ((k - 1).choose 2 : ℝ) ≤
          ((#H₀.shadow : ℝ) / ((k - 1).choose 1 : ℝ)) ^ 2 := by
        rw [hk_pred] at hH₀_part ⊢
        exact ih (by omega) H₀ hH₀_part
      have hc2_pos : (0 : ℝ) < ((k - 1).choose 2 : ℝ) :=
        by exact_mod_cast Nat.choose_pos hk1_ge2
      have hsh_le_x : (#H₀.shadow : ℝ) / ((k - 1).choose 1 : ℝ) ≤ x := by
        rw [Nat.choose_one_right]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hH₀_sh_le) hk1_pos.le
      have hsq_le : ((#H₀.shadow : ℝ) / ((k - 1).choose 1 : ℝ)) ^ 2 ≤ x ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsh_le_x 2
      have hmul := (div_le_iff₀ hc2_pos).mp (hH₀_ih.trans hsq_le)
      rwa [mul_comm] at hmul
    have hsum_edges : (∑ v ∈ V_k, (#(H.setLink {v}).edges : ℝ)) ≤
        m * ((k - 1 : ℕ) : ℝ) * x := by
      have hsplit : ∑ v ∈ V_k, #(H.setLink {v}).edges = ∑ v ∈ V_pos, #(H.setLink {v}).edges := by
        rw [sum_filter]
        refine sum_congr rfl fun v _ ↦ ?_
        split_ifs with hne
        · rfl
        · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      have hle_nat : ∑ v ∈ V_k, #(H.setLink {v}).edges ≤ #V_pos * #D₀ := by
        rw [hsplit]
        calc ∑ v ∈ V_pos, #(H.setLink {v}).edges
            ≤ ∑ _v ∈ V_pos, #D₀ := sum_le_sum fun v hv ↦ hLv_le_D₀ v (mem_filter.mp hv).1
          _ = #V_pos * #D₀ := by rw [sum_const, smul_eq_mul]
      have hle_real : (∑ v ∈ V_k, (#(H.setLink {v}).edges : ℝ)) ≤ m * (#D₀ : ℝ) := by
        change (∑ v ∈ V_k, (#(H.setLink {v}).edges : ℝ)) ≤ (#V_pos : ℝ) * (#D₀ : ℝ)
        exact_mod_cast hle_nat
      rwa [← hx_mul, ← mul_assoc] at hle_real
    have hD₁_m : m ≤ (#D₁ : ℝ) := by
      have h1_nat : #V_pos ≤ ∑ v ∈ V_k, #(H.setLink {v}).shadow := by
        calc #V_pos = ∑ _v ∈ V_pos, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ v ∈ V_pos, #(H.setLink {v}).shadow := by
              refine sum_le_sum fun v hv ↦ ?_
              rcases (mem_filter.mp hv).2 with ⟨f, hf⟩
              have hf1 : #f = 1 := (H.setLink {v}).edge_card f hf
              rcases card_eq_one.mp hf1 with ⟨u, rfl⟩
              exact card_pos.mpr ⟨({u} : Finset V).erase u,
                erase_mem_shadow hf (mem_singleton_self u)⟩
          _ ≤ ∑ v ∈ V_k, #(H.setLink {v}).shadow :=
              sum_le_sum_of_subset (filter_subset _ _)
      change (#V_pos : ℝ) ≤ (#D₁ : ℝ)
      exact_mod_cast h1_nat.trans hD₁_ge
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hc2_k_pos : (0 : ℝ) < (k.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hA_le : (#H.edges : ℝ) / (k.choose 2 : ℝ) ≤
        (((k - 2 : ℕ) : ℝ) * x ^ 2 + 2 * m * x) / (k : ℝ) := by
      have hEdges_le : (#H.edges : ℝ) ≤
          ((k - 1).choose 2 : ℝ) * x ^ 2 + m * ((k - 1 : ℕ) : ℝ) * x := by
        have hcast : (#H.edges : ℝ) =
            (#H₀.edges : ℝ) + ∑ v ∈ V_k, (#(H.setLink {v}).edges : ℝ) := by
          exact_mod_cast hedge_split
        rw [hcast]
        linarith
      have habs1 := mul_choose_pred_eq_sub_mul_choose (k := k) (r := 2) (by omega)
      have habs2 := mul_choose_pred_pred_eq_mul_choose (k := k) (r := 2) (by omega) (by omega)
      rw [Nat.choose_one_right] at habs2
      rw [div_le_div_iff₀ hc2_k_pos hk_pos]
      calc (#H.edges : ℝ) * (k : ℝ)
          ≤ (((k - 1).choose 2 : ℝ) * x ^ 2 + m * ((k - 1 : ℕ) : ℝ) * x) * (k : ℝ) :=
              mul_le_mul_of_nonneg_right hEdges_le hk_pos.le
        _ = ((k : ℝ) * ((k - 1).choose 2 : ℝ)) * x ^ 2 +
              m * ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * x := by ring
        _ = (((k - 2 : ℕ) : ℝ) * (k.choose 2 : ℝ)) * x ^ 2 +
              m * (2 * (k.choose 2 : ℝ)) * x := by rw [habs1, habs2]; push_cast; ring
        _ = (((k - 2 : ℕ) : ℝ) * x ^ 2 + 2 * m * x) * (k.choose 2 : ℝ) := by ring
    have hB_ge : (((k - 1 : ℕ) : ℝ) * x + m) / (k : ℝ) ≤ (#H.shadow : ℝ) / (k.choose 1 : ℝ) := by
      rw [Nat.choose_one_right]
      refine div_le_div_of_nonneg_right ?_ hk_pos.le
      have hcast : (#H.shadow : ℝ) = (#D₀ : ℝ) + (#D₁ : ℝ) := by exact_mod_cast hsh_split
      rw [hcast, ← hx_mul]
      linarith
    have hx_nonneg : 0 ≤ x := by positivity
    have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
    have hk_cast1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hk_cast2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]
    have hsq_alg : (((k - 2 : ℕ) : ℝ) * x ^ 2 + 2 * m * x) / (k : ℝ) ≤
        ((((k - 1 : ℕ) : ℝ) * x + m) / (k : ℝ)) ^ 2 := by
      rw [hk_cast1, hk_cast2]
      have hdiff : ((((k : ℝ) - 1) * x + m) / (k : ℝ)) ^ 2 -
          (((k : ℝ) - 2) * x ^ 2 + 2 * m * x) / (k : ℝ) = ((x - m) / (k : ℝ)) ^ 2 := by
        field_simp [hk_pos.ne']
        ring
      linarith [sq_nonneg ((x - m) / (k : ℝ))]
    have hB_sq : ((((k - 1 : ℕ) : ℝ) * x + m) / (k : ℝ)) ^ 2 ≤
        ((#H.shadow : ℝ) / (k.choose 1 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB_ge 2
    rw [hk_eq]
    exact hA_le.trans (hsq_alg.trans hB_sq)

private lemma ffk_pow_step_ge_three {V : Type*} [DecidableEq V] {m : ℕ} (hm : 2 ≤ m)
    (ih_m : ∀ {k' : ℕ}, m ≤ k' → ∀ H' : UniformHypergraph m V, H'.IsKPartite k' →
      ((#H'.edges : ℝ) / (k'.choose m : ℝ)) ^ (m - 1) ≤
        ((#H'.shadow : ℝ) / (k'.choose (m - 1) : ℝ)) ^ m) :
    ∀ {k : ℕ}, m + 1 ≤ k → ∀ H : UniformHypergraph (m + 1) V, H.IsKPartite k →
      ((#H.edges : ℝ) / (k.choose (m + 1) : ℝ)) ^ m ≤
        ((#H.shadow : ℝ) / (k.choose m : ℝ)) ^ (m + 1) := by
  intro k hrk
  let r : ℕ := m + 1
  have hr_def : m + 1 = r := rfl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrk
  induction d with
  | zero =>
    intro H hH
    have hH' : H.IsKPartite r := by simpa [r] using hH
    change ((#H.edges : ℝ) / (r.choose r : ℝ)) ^ m ≤ ((#H.shadow : ℝ) / (r.choose m : ℝ)) ^ r
    obtain ⟨H₀, V_k, D₀, D₁, _, hH₀_eq, hLv_part, hedge_split, hsh_split,
      _, hLv_le_D₀, hD₁_ge⟩ := exists_color_class_decomp (by omega) le_rfl H hH'
    by_cases hD₀_zero : #D₀ = 0
    · have hH₀_zero : #H₀.edges = 0 := by rw [hH₀_eq rfl, card_empty]
      have hLv_zero : ∀ v ∈ V_k, #(H.setLink {v}).edges = 0 :=
        fun v hv ↦ Nat.eq_zero_of_le_zero ((hLv_le_D₀ v hv).trans (by omega))
      have hH_zero : #H.edges = 0 := by
        rw [hedge_split, hH₀_zero, zero_add, sum_eq_zero hLv_zero]
      rw [hH_zero, Nat.cast_zero, zero_div, zero_pow (by omega)]
      positivity
    · have hD₀_pos : 0 < #D₀ := Nat.pos_of_ne_zero hD₀_zero
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      let x : ℝ := (#D₀ : ℝ) ^ ((m : ℝ)⁻¹)
      have hx_pos : 0 < x := Real.rpow_pos_of_pos (by exact_mod_cast hD₀_pos) _
      have hx_pow : x ^ m = (#D₀ : ℝ) :=
        Real.rpow_inv_natCast_pow (by positivity) (by omega)
      let y : V → ℝ := fun v ↦ (#(H.setLink {v}).edges : ℝ) ^ ((m : ℝ)⁻¹)
      have hy_nonneg : ∀ v, 0 ≤ y v := fun v ↦ by positivity
      have hy_pow : ∀ v, (y v) ^ m = (#(H.setLink {v}).edges : ℝ) :=
        fun v ↦ Real.rpow_inv_natCast_pow (by positivity) (by omega)
      have hy_le_x : ∀ v ∈ V_k, y v ≤ x := fun v hv ↦
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hLv_le_D₀ v hv) (by positivity)
      have hy_mul : ∀ v ∈ V_k, (y v) ^ m ≤ x * (y v) ^ (m - 1) := by
        intro v hv
        have hm_split : m = 1 + (m - 1) := by omega
        conv_lhs => rw [hm_split, pow_add, pow_one]
        exact mul_le_mul_of_nonneg_right (hy_le_x v hv) (pow_nonneg (hy_nonneg v) _)
      have hLv_sh_ge : ∀ v ∈ V_k, (m : ℝ) * (y v) ^ (m - 1) ≤ (#(H.setLink {v}).shadow : ℝ) := by
        intro v hv
        have hr_link : r - #({v} : Finset V) = m := by simp [r]
        let Lv' : UniformHypergraph m V :=
          ⟨(H.setLink {v}).edges, fun f hf ↦ hr_link ▸ (H.setLink {v}).edge_card f hf⟩
        have hLv'_part : Lv'.IsKPartite m := by
          rcases hLv_part v hv with ⟨ψ, hψ⟩
          exact ⟨ψ, isHom_complete_right_iff.mpr fun f hf ↦
            (isHom_complete_right_iff.mp hψ) f hf⟩
        have hih_v := ih_m le_rfl Lv' hLv'_part
        change ((#(H.setLink {v}).edges : ℝ) / (m.choose m : ℝ)) ^ (m - 1) ≤
          ((#(H.setLink {v}).shadow : ℝ) / (m.choose (m - 1) : ℝ)) ^ m at hih_v
        have hchoose_self : (m.choose m : ℝ) = 1 := by simp
        have hchoose_sub : (m.choose (m - 1) : ℝ) = (m : ℝ) := by
          obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ m)
          have hqm : m = q + 1 := by omega
          have hqm1 : m - 1 = q := by omega
          rw [hqm1, hqm, Nat.choose_succ_self_right]
        rw [hchoose_self, div_one, hchoose_sub] at hih_v
        rw [← hy_pow v, ← pow_mul, mul_comm m (m - 1), pow_mul] at hih_v
        have h_root := (pow_le_iff_le (by omega : m ≠ 0)
          (pow_nonneg (hy_nonneg v) _) (by positivity)).mp hih_v
        have hmul := (le_div_iff₀ hm_pos).mp h_root
        rwa [mul_comm] at hmul
      let S : ℝ := ∑ v ∈ V_k, (y v) ^ (m - 1)
      have hS_nonneg : 0 ≤ S := sum_nonneg fun v _ ↦ pow_nonneg (hy_nonneg v) _
      have hH₀_zero : #H₀.edges = 0 := by rw [hH₀_eq rfl, card_empty]
      have hEdges_le : (#H.edges : ℝ) ≤ x * S := by
        have hcast : (#H.edges : ℝ) =
            (#H₀.edges : ℝ) + ∑ v ∈ V_k, (#(H.setLink {v}).edges : ℝ) := by
          exact_mod_cast hedge_split
        rw [hcast, hH₀_zero, Nat.cast_zero, zero_add]
        calc ∑ v ∈ V_k, (#(H.setLink {v}).edges : ℝ)
            = ∑ v ∈ V_k, (y v) ^ m := sum_congr rfl fun v _ ↦ (hy_pow v).symm
          _ ≤ ∑ v ∈ V_k, x * (y v) ^ (m - 1) := sum_le_sum hy_mul
          _ = x * S := by simp only [S, mul_sum]
      have hSh_ge : x ^ m + (m : ℝ) * S ≤ (#H.shadow : ℝ) := by
        have hcast : (#H.shadow : ℝ) = (#D₀ : ℝ) + (#D₁ : ℝ) := by exact_mod_cast hsh_split
        have hD₁_real : (m : ℝ) * S ≤ (#D₁ : ℝ) := by
          calc (m : ℝ) * S = ∑ v ∈ V_k, (m : ℝ) * (y v) ^ (m - 1) := by rw [mul_sum]
            _ ≤ ∑ v ∈ V_k, (#(H.setLink {v}).shadow : ℝ) := sum_le_sum hLv_sh_ge
            _ ≤ (#D₁ : ℝ) := by exact_mod_cast hD₁_ge
        rw [hcast, ← hx_pow]
        linarith
      have hcr_self : (r.choose r : ℝ) = 1 := by simp
      have hcr_m : (r.choose m : ℝ) = (r : ℝ) := by
        change ((m + 1).choose m : ℝ) = ((m + 1 : ℕ) : ℝ)
        rw [Nat.choose_succ_self_right]
      rw [hcr_self, hcr_m, div_one]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      let t : ℝ := S / x ^ m
      have ht_nonneg : 0 ≤ t := div_nonneg hS_nonneg (pow_nonneg hx_pos.le m)
      have hS_eq : S = t * x ^ m := (div_mul_cancel₀ S (pow_ne_zero m hx_pos.ne')).symm
      let w : ℝ := ((1 + (m : ℝ) * t) / (r : ℝ)) ^ ((m : ℝ)⁻¹)
      have hw_nonneg : 0 ≤ w := by positivity
      have hw_pow : w ^ m = (1 + (m : ℝ) * t) / (r : ℝ) :=
        Real.rpow_inv_natCast_pow (by positivity) (by omega)
      have hr_m1 : (r : ℝ) = (m : ℝ) + 1 := by simp [r]
      have ht_le_w : t ≤ w ^ (m + 1) := by
        have hpoly := one_add_div_mul_pow_sub_one_le_pow (m := m) (by omega) hw_nonneg
        have hlhs : 1 + (((m : ℝ) + 1) / (m : ℝ)) * (w ^ m - 1) = t := by
          rw [hw_pow, ← hr_m1]
          field_simp [hm_pos.ne', hr_pos.ne']
          rw [hr_m1]
          ring
        rwa [hlhs] at hpoly
      have hLHS_le : (#H.edges : ℝ) ^ m ≤ (x ^ (m + 1) * t) ^ m := by
        refine pow_le_pow_left₀ (by positivity) ?_ m
        calc (#H.edges : ℝ) ≤ x * S := hEdges_le
          _ = x * (t * x ^ m) := by rw [hS_eq]
          _ = x ^ (m + 1) * t := by ring
      have hmid_le : (x ^ (m + 1) * t) ^ m ≤ ((x ^ m * (1 + (m : ℝ) * t)) / (r : ℝ)) ^ r := by
        calc (x ^ (m + 1) * t) ^ m
            = x ^ ((m + 1) * m) * t ^ m := by rw [mul_pow, ← pow_mul]
          _ ≤ x ^ ((m + 1) * m) * (w ^ (m + 1)) ^ m :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_nonneg ht_le_w m) (by positivity)
          _ = (x ^ m * w ^ m) ^ (m + 1) := by
                rw [← pow_mul, mul_comm (m + 1) m, pow_mul, pow_mul, ← mul_pow]
          _ = ((x ^ m * (1 + (m : ℝ) * t)) / (r : ℝ)) ^ r := by
                rw [hw_pow, mul_div_assoc, hr_def]
      have hRHS_ge : ((x ^ m * (1 + (m : ℝ) * t)) / (r : ℝ)) ^ r ≤
          ((#H.shadow : ℝ) / (r : ℝ)) ^ r := by
        refine pow_le_pow_left₀ (by positivity) ?_ r
        refine div_le_div_of_nonneg_right ?_ hr_pos.le
        have hexp : x ^ m * (1 + (m : ℝ) * t) = x ^ m + (m : ℝ) * S := by
          rw [hS_eq]; ring
        rw [hexp]
        exact hSh_ge
      exact hLHS_le.trans (hmid_le.trans hRHS_ge)
  | succ d ih_d =>
    intro H hH
    let k := r + (d + 1)
    have hk_pred : k - 1 = (m + 1) + d := by omega
    obtain ⟨H₀, V_k, D₀, D₁, hH₀_part, _, hLv_part, hedge_split, hsh_split,
      hH₀_sh_le, hLv_le_D₀, hD₁_ge⟩ :=
      exists_color_class_decomp (by omega) (by omega) H hH
    by_cases hD₀_zero : #D₀ = 0
    · have hH₀_sh_zero : H₀.shadow = ∅ :=
        card_eq_zero.mp (Nat.eq_zero_of_le_zero (hH₀_sh_le.trans (by omega)))
      have hH₀_zero : #H₀.edges = 0 := by
        by_contra hne
        rcases card_pos.mp (Nat.pos_of_ne_zero hne) with ⟨e, he⟩
        have her : #e = r := H₀.edge_card e he
        rcases card_pos.mp (by omega : 0 < #e) with ⟨u, hu⟩
        have hmem : e.erase u ∈ H₀.shadow := erase_mem_shadow he hu
        rw [hH₀_sh_zero] at hmem
        exact notMem_empty _ hmem
      have hLv_zero : ∀ v ∈ V_k, #(H.setLink {v}).edges = 0 :=
        fun v hv ↦ Nat.eq_zero_of_le_zero ((hLv_le_D₀ v hv).trans (by omega))
      have hH_zero : #H.edges = 0 := by
        rw [hedge_split, hH₀_zero, zero_add, sum_eq_zero hLv_zero]
      rw [hH_zero, Nat.cast_zero, zero_div, zero_pow (by omega)]
      positivity
    · have hD₀_pos : 0 < #D₀ := Nat.pos_of_ne_zero hD₀_zero
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hc_k1_m_pos : (0 : ℝ) < ((k - 1).choose m : ℝ) :=
        by exact_mod_cast Nat.choose_pos (by omega : m ≤ k - 1)
      let x : ℝ := ((#D₀ : ℝ) / ((k - 1).choose m : ℝ)) ^ ((m : ℝ)⁻¹)
      have hx_pos : 0 < x :=
        Real.rpow_pos_of_pos (div_pos (by exact_mod_cast hD₀_pos) hc_k1_m_pos) _
      have hx_pow : ((k - 1).choose m : ℝ) * x ^ m = (#D₀ : ℝ) := by
        rw [Real.rpow_inv_natCast_pow (by positivity) (by omega)]
        exact mul_div_cancel₀ _ hc_k1_m_pos.ne'
      let y : V → ℝ := fun v ↦
        ((#(H.setLink {v}).edges : ℝ) / ((k - 1).choose m : ℝ)) ^ ((m : ℝ)⁻¹)
      have hy_nonneg : ∀ v, 0 ≤ y v := fun v ↦ by positivity
      have hy_pow : ∀ v, ((k - 1).choose m : ℝ) * (y v) ^ m = (#(H.setLink {v}).edges : ℝ) := by
        intro v
        rw [Real.rpow_inv_natCast_pow (by positivity) (by omega)]
        exact mul_div_cancel₀ _ hc_k1_m_pos.ne'
      have hy_le_x : ∀ v ∈ V_k, y v ≤ x := by
        intro v hv
        refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hLv_le_D₀ v hv) hc_k1_m_pos.le
      have hy_mul : ∀ v ∈ V_k, (y v) ^ m ≤ x * (y v) ^ (m - 1) := by
        intro v hv
        have hm_split : m = 1 + (m - 1) := by omega
        conv_lhs => rw [hm_split, pow_add, pow_one]
        exact mul_le_mul_of_nonneg_right (hy_le_x v hv) (pow_nonneg (hy_nonneg v) _)
      have hH₀_bound : (#H₀.edges : ℝ) ≤ ((k - 1).choose r : ℝ) * x ^ r := by
        have hpart' : H₀.IsKPartite ((m + 1) + d) := hk_pred ▸ hH₀_part
        have hH₀_ih : ((#H₀.edges : ℝ) / ((k - 1).choose r : ℝ)) ^ m ≤
            ((#H₀.shadow : ℝ) / ((k - 1).choose m : ℝ)) ^ r := by
          rw [hk_pred]
          exact ih_d (by omega) H₀ hpart'
        have hsh_le : (#H₀.shadow : ℝ) / ((k - 1).choose m : ℝ) ≤ x ^ m := by
          rw [div_le_iff₀ hc_k1_m_pos, mul_comm, hx_pow]
          exact_mod_cast hH₀_sh_le
        have hsh_pow : ((#H₀.shadow : ℝ) / ((k - 1).choose m : ℝ)) ^ r ≤ (x ^ r) ^ m := by
          calc ((#H₀.shadow : ℝ) / ((k - 1).choose m : ℝ)) ^ r
              ≤ (x ^ m) ^ r := pow_le_pow_left₀ (by positivity) hsh_le r
            _ = (x ^ r) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
        have h_root := (pow_le_iff_le (by omega : m ≠ 0) (by positivity)
          (pow_nonneg hx_pos.le r)).mp (hH₀_ih.trans hsh_pow)
        have hc_k1_r_pos : (0 : ℝ) < ((k - 1).choose r : ℝ) :=
          by exact_mod_cast Nat.choose_pos (by omega : r ≤ k - 1)
        have hmul := (div_le_iff₀ hc_k1_r_pos).mp h_root
        rwa [mul_comm] at hmul
      have hLv_sh_ge : ∀ v ∈ V_k,
          ((k - 1).choose (m - 1) : ℝ) * (y v) ^ (m - 1) ≤ (#(H.setLink {v}).shadow : ℝ) := by
        intro v hv
        have hr_link : r - #({v} : Finset V) = m := by simp [r]
        let Lv' : UniformHypergraph m V :=
          ⟨(H.setLink {v}).edges, fun f hf ↦ hr_link ▸ (H.setLink {v}).edge_card f hf⟩
        have hLv'_part : Lv'.IsKPartite (k - 1) := by
          rcases hLv_part v hv with ⟨ψ, hψ⟩
          exact ⟨ψ, isHom_complete_right_iff.mpr fun f hf ↦
            (isHom_complete_right_iff.mp hψ) f hf⟩
        have hih_v := ih_m (k' := k - 1) (by omega) Lv' hLv'_part
        change ((#(H.setLink {v}).edges : ℝ) / ((k - 1).choose m : ℝ)) ^ (m - 1) ≤
          ((#(H.setLink {v}).shadow : ℝ) / ((k - 1).choose (m - 1) : ℝ)) ^ m at hih_v
        have hc_m1_pos : (0 : ℝ) < ((k - 1).choose (m - 1) : ℝ) :=
          by exact_mod_cast Nat.choose_pos (by omega : m - 1 ≤ k - 1)
        have h_yv_eq : (#(H.setLink {v}).edges : ℝ) / ((k - 1).choose m : ℝ) = (y v) ^ m := by
          rw [← hy_pow v, mul_div_cancel_left₀ _ hc_k1_m_pos.ne']
        rw [h_yv_eq, ← pow_mul, mul_comm m (m - 1), pow_mul] at hih_v
        have h_root := (pow_le_iff_le (by omega : m ≠ 0)
          (pow_nonneg (hy_nonneg v) _) (by positivity)).mp hih_v
        have hmul := (le_div_iff₀ hc_m1_pos).mp h_root
        rwa [mul_comm] at hmul
      let S : ℝ := ∑ v ∈ V_k, (y v) ^ (m - 1)
      have hS_nonneg : 0 ≤ S := sum_nonneg fun v _ ↦ pow_nonneg (hy_nonneg v) _
      have hEdges_le : (#H.edges : ℝ) ≤
          ((k - 1).choose r : ℝ) * x ^ r + ((k - 1).choose m : ℝ) * x * S := by
        have hcast : (#H.edges : ℝ) =
            (#H₀.edges : ℝ) + ∑ v ∈ V_k, (#(H.setLink {v}).edges : ℝ) := by
          exact_mod_cast hedge_split
        have hsum_le : ∑ v ∈ V_k, (#(H.setLink {v}).edges : ℝ) ≤
            ((k - 1).choose m : ℝ) * x * S := by
          calc ∑ v ∈ V_k, (#(H.setLink {v}).edges : ℝ)
              = ∑ v ∈ V_k, ((k - 1).choose m : ℝ) * (y v) ^ m :=
                  sum_congr rfl fun v _ ↦ (hy_pow v).symm
            _ ≤ ∑ v ∈ V_k, ((k - 1).choose m : ℝ) * (x * (y v) ^ (m - 1)) :=
                  sum_le_sum fun v hv ↦
                    mul_le_mul_of_nonneg_left (hy_mul v hv) hc_k1_m_pos.le
            _ = ((k - 1).choose m : ℝ) * x * S := by
                  simp only [S, mul_sum, mul_assoc]
        rw [hcast]
        linarith
      have hSh_ge : ((k - 1).choose m : ℝ) * x ^ m + ((k - 1).choose (m - 1) : ℝ) * S ≤
          (#H.shadow : ℝ) := by
        have hcast : (#H.shadow : ℝ) = (#D₀ : ℝ) + (#D₁ : ℝ) := by exact_mod_cast hsh_split
        have hD₁_real : ((k - 1).choose (m - 1) : ℝ) * S ≤ (#D₁ : ℝ) := by
          calc ((k - 1).choose (m - 1) : ℝ) * S
              = ∑ v ∈ V_k, ((k - 1).choose (m - 1) : ℝ) * (y v) ^ (m - 1) := by
                  rw [mul_sum]
            _ ≤ ∑ v ∈ V_k, (#(H.setLink {v}).shadow : ℝ) := sum_le_sum hLv_sh_ge
            _ ≤ (#D₁ : ℝ) := by exact_mod_cast hD₁_ge
        rw [hcast, ← hx_pow]
        linarith
      have hc_kr_pos : (0 : ℝ) < (k.choose r : ℝ) :=
        by exact_mod_cast Nat.choose_pos (by omega : r ≤ k)
      have hc_km_pos : (0 : ℝ) < (k.choose m : ℝ) :=
        by exact_mod_cast Nat.choose_pos (by omega : m ≤ k)
      have hA_le : (#H.edges : ℝ) / (k.choose r : ℝ) ≤
          x * ((((k - r : ℕ) : ℝ) * x ^ m + (r : ℝ) * S) / (k : ℝ)) := by
        have habs1 := mul_choose_pred_eq_sub_mul_choose (k := k) (r := r) (by omega)
        have habs2 := mul_choose_pred_pred_eq_mul_choose (k := k) (r := r) (by omega) (by omega)
        change (k : ℝ) * ((k - 1).choose m : ℝ) = (r : ℝ) * (k.choose r : ℝ) at habs2
        rw [mul_div_assoc', div_le_div_iff₀ hc_kr_pos hk_pos]
        calc (#H.edges : ℝ) * (k : ℝ)
            ≤ (((k - 1).choose r : ℝ) * x ^ r + ((k - 1).choose m : ℝ) * x * S) * (k : ℝ) :=
                mul_le_mul_of_nonneg_right hEdges_le hk_pos.le
          _ = ((k : ℝ) * ((k - 1).choose r : ℝ)) * x ^ (m + 1) +
                ((k : ℝ) * ((k - 1).choose m : ℝ)) * x * S := by rw [← hr_def]; ring
          _ = (((k - r : ℕ) : ℝ) * (k.choose r : ℝ)) * x ^ (m + 1) +
                ((r : ℝ) * (k.choose r : ℝ)) * x * S := by rw [habs1, habs2]
          _ = x * (((k - r : ℕ) : ℝ) * x ^ m + (r : ℝ) * S) * (k.choose r : ℝ) := by
                rw [pow_succ']; ring
      have hB_ge : (((k - m : ℕ) : ℝ) * x ^ m + (m : ℝ) * S) / (k : ℝ) ≤
          (#H.shadow : ℝ) / (k.choose m : ℝ) := by
        have habs3 := mul_choose_pred_eq_sub_mul_choose (k := k) (r := m) (by omega)
        have habs4 := mul_choose_pred_pred_eq_mul_choose (k := k) (r := m) (by omega) (by omega)
        rw [div_le_div_iff₀ hk_pos hc_km_pos]
        calc (((k - m : ℕ) : ℝ) * x ^ m + (m : ℝ) * S) * (k.choose m : ℝ)
            = (((k - m : ℕ) : ℝ) * (k.choose m : ℝ)) * x ^ m +
                ((m : ℝ) * (k.choose m : ℝ)) * S := by ring
          _ = ((k : ℝ) * ((k - 1).choose m : ℝ)) * x ^ m +
                ((k : ℝ) * ((k - 1).choose (m - 1) : ℝ)) * S := by rw [← habs3, ← habs4]
          _ = (((k - 1).choose m : ℝ) * x ^ m + ((k - 1).choose (m - 1) : ℝ) * S) * (k : ℝ) := by
                ring
          _ ≤ (#H.shadow : ℝ) * (k : ℝ) := mul_le_mul_of_nonneg_right hSh_ge hk_pos.le
      let t : ℝ := S / x ^ m
      have ht_nonneg : 0 ≤ t := div_nonneg hS_nonneg (pow_nonneg hx_pos.le m)
      have hS_eq : S = t * x ^ m := (div_mul_cancel₀ S (pow_ne_zero m hx_pos.ne')).symm
      let w : ℝ := ((((k - m : ℕ) : ℝ) + (m : ℝ) * t) / (k : ℝ)) ^ ((m : ℝ)⁻¹)
      have hw_nonneg : 0 ≤ w := by positivity
      have hw_pow : w ^ m = (((k - m : ℕ) : ℝ) + (m : ℝ) * t) / (k : ℝ) :=
        Real.rpow_inv_natCast_pow (by positivity) (by omega)
      have hr_m1 : (r : ℝ) = (m : ℝ) + 1 := by simp [r]
      have hk_sub_r : ((k - r : ℕ) : ℝ) = (k : ℝ) - ((m : ℝ) + 1) := by
        rw [Nat.cast_sub (by omega : r ≤ k), hr_m1]
      have hk_sub_m : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := by
        rw [Nat.cast_sub (by omega : m ≤ k)]
      have hlin_le_w : (((k - r : ℕ) : ℝ) + (r : ℝ) * t) / (k : ℝ) ≤ w ^ (m + 1) := by
        have hpoly := one_add_div_mul_pow_sub_one_le_pow (m := m) (by omega) hw_nonneg
        have hlhs : 1 + (((m : ℝ) + 1) / (m : ℝ)) * (w ^ m - 1) =
            (((k - r : ℕ) : ℝ) + (r : ℝ) * t) / (k : ℝ) := by
          rw [hw_pow, hk_sub_r, hk_sub_m, hr_m1]
          field_simp [hm_pos.ne', hk_pos.ne']
          ring
        rwa [hlhs] at hpoly
      have hlin_nonneg : 0 ≤ (((k - r : ℕ) : ℝ) + (r : ℝ) * t) / (k : ℝ) := by positivity
      change ((#H.edges : ℝ) / (k.choose r : ℝ)) ^ m ≤
        ((#H.shadow : ℝ) / (k.choose m : ℝ)) ^ r
      have hA_rew : x * ((((k - r : ℕ) : ℝ) * x ^ m + (r : ℝ) * S) / (k : ℝ)) =
          x ^ (m + 1) * ((((k - r : ℕ) : ℝ) + (r : ℝ) * t) / (k : ℝ)) := by
        rw [hS_eq, pow_succ']
        ring
      have hB_rew : (((k - m : ℕ) : ℝ) * x ^ m + (m : ℝ) * S) / (k : ℝ) =
          x ^ m * ((((k - m : ℕ) : ℝ) + (m : ℝ) * t) / (k : ℝ)) := by
        rw [hS_eq]
        ring
      have h1 : ((#H.edges : ℝ) / (k.choose r : ℝ)) ^ m ≤
          (x ^ (m + 1) * ((((k - r : ℕ) : ℝ) + (r : ℝ) * t) / (k : ℝ))) ^ m := by
        refine pow_le_pow_left₀ (by positivity) ?_ m
        rwa [← hA_rew]
      have h2 : (x ^ (m + 1) * ((((k - r : ℕ) : ℝ) + (r : ℝ) * t) / (k : ℝ))) ^ m ≤
          (x ^ m * ((((k - m : ℕ) : ℝ) + (m : ℝ) * t) / (k : ℝ))) ^ r := by
        calc (x ^ (m + 1) * ((((k - r : ℕ) : ℝ) + (r : ℝ) * t) / (k : ℝ))) ^ m
            = x ^ ((m + 1) * m) * ((((k - r : ℕ) : ℝ) + (r : ℝ) * t) / (k : ℝ)) ^ m := by
                rw [mul_pow, ← pow_mul]
          _ ≤ x ^ ((m + 1) * m) * (w ^ (m + 1)) ^ m :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlin_nonneg hlin_le_w m)
                  (by positivity)
          _ = (x ^ m * w ^ m) ^ (m + 1) := by
                rw [← pow_mul, mul_comm (m + 1) m, pow_mul, pow_mul, ← mul_pow]
          _ = (x ^ m * ((((k - m : ℕ) : ℝ) + (m : ℝ) * t) / (k : ℝ))) ^ r := by
                rw [hw_pow, hr_def]
      have h3 : (x ^ m * ((((k - m : ℕ) : ℝ) + (m : ℝ) * t) / (k : ℝ))) ^ r ≤
          ((#H.shadow : ℝ) / (k.choose m : ℝ)) ^ r := by
        refine pow_le_pow_left₀ (by positivity) ?_ r
        rwa [← hB_rew]
      exact h1.trans (h2.trans h3)

/-- **Frankl–Füredi–Kalai Partite Shadow Theorem** (normalized integer-power form): for every
`k`-partite `r`-uniform hypergraph `H` with `2 ≤ r ≤ k`,
`((#H.edges : ℝ) / (k.choose r : ℝ)) ^ (r - 1) ≤ ((#H.shadow : ℝ) / (k.choose (r - 1) : ℝ)) ^ r`. -/
theorem frankl_furedi_kalai_pow {r k : ℕ} {V : Type*} [DecidableEq V]
    (hr : 2 ≤ r) (hrk : r ≤ k) (H : UniformHypergraph r V) (hH : H.IsKPartite k) :
    ((#H.edges : ℝ) / (k.choose r : ℝ)) ^ (r - 1) ≤
      ((#H.shadow : ℝ) / (k.choose (r - 1) : ℝ)) ^ r := by
  induction r, hr using Nat.le_induction generalizing k with
  | base => simpa using ffk_pow_base_two hrk H hH
  | @succ m hm ih_r =>
    exact ffk_pow_step_ge_three hm (fun hrk' H' hH' ↦ ih_r hrk' H' hH') hrk H hH

/-- **Frankl–Füredi–Kalai Partite Shadow Theorem** (normalized root-density form): for every
`k`-partite `r`-uniform hypergraph `H` with `2 ≤ r ≤ k`,
`((#H.edges : ℝ) / (k.choose r : ℝ)) ^ (1 / (r : ℝ)) ≤
  ((#H.shadow : ℝ) / (k.choose (r - 1) : ℝ)) ^ (1 / ((r - 1 : ℕ) : ℝ))`. -/
theorem frankl_furedi_kalai_shadow {r k : ℕ} {V : Type*} [DecidableEq V]
    (hr : 2 ≤ r) (hrk : r ≤ k) (H : UniformHypergraph r V) (hH : H.IsKPartite k) :
    ((#H.edges : ℝ) / (k.choose r : ℝ)) ^ (1 / (r : ℝ)) ≤
      ((#H.shadow : ℝ) / (k.choose (r - 1) : ℝ)) ^ (1 / ((r - 1 : ℕ) : ℝ)) := by
  have hpow := frankl_furedi_kalai_pow hr hrk H hH
  let A : ℝ := (#H.edges : ℝ) / (k.choose r : ℝ)
  let B : ℝ := (#H.shadow : ℝ) / (k.choose (r - 1) : ℝ)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hexp_nonneg : 0 ≤ 1 / ((r : ℝ) * ((r - 1 : ℕ) : ℝ)) := by positivity
  have hstep := Real.rpow_le_rpow (pow_nonneg hA _) hpow hexp_nonneg
  have hL : (A ^ (r - 1)) ^ (1 / ((r : ℝ) * ((r - 1 : ℕ) : ℝ))) = A ^ (1 / (r : ℝ)) := by
    rw [← Real.rpow_natCast A (r - 1), ← Real.rpow_mul hA]
    congr 1
    field_simp [hr_pos.ne', hr1_pos.ne']
  have hR : (B ^ r) ^ (1 / ((r : ℝ) * ((r - 1 : ℕ) : ℝ))) = B ^ (1 / ((r - 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast B r, ← Real.rpow_mul hB]
    congr 1
    field_simp [hr_pos.ne', hr1_pos.ne']
  rwa [hL, hR] at hstep

/-- **Frankl–Füredi–Kalai Partite Shadow Bound** (explicit shadow-cardinality lower bound): for
every `k`-partite `r`-uniform hypergraph `H` with `2 ≤ r ≤ k`,
`(k.choose (r - 1) : ℝ) * ((#H.edges : ℝ) / (k.choose r : ℝ)) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ≤
  (#H.shadow : ℝ)`. -/
theorem choose_mul_rpow_le_card_shadow {r k : ℕ} {V : Type*} [DecidableEq V]
    (hr : 2 ≤ r) (hrk : r ≤ k) (H : UniformHypergraph r V) (hH : H.IsKPartite k) :
    (k.choose (r - 1) : ℝ) *
        ((#H.edges : ℝ) / (k.choose r : ℝ)) ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ≤
      (#H.shadow : ℝ) := by
  have hpow := frankl_furedi_kalai_pow hr hrk H hH
  let A : ℝ := (#H.edges : ℝ) / (k.choose r : ℝ)
  let B : ℝ := (#H.shadow : ℝ) / (k.choose (r - 1) : ℝ)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hc_pos : (0 : ℝ) < (k.choose (r - 1) : ℝ) :=
    by exact_mod_cast Nat.choose_pos (by omega : r - 1 ≤ k)
  have hstep := Real.rpow_le_rpow (pow_nonneg hA _) hpow (by positivity : 0 ≤ (r : ℝ)⁻¹)
  have hL : (A ^ (r - 1)) ^ ((r : ℝ)⁻¹) = A ^ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) := by
    rw [← Real.rpow_natCast A (r - 1), ← Real.rpow_mul hA, div_eq_mul_inv]
  have hR : (B ^ r) ^ ((r : ℝ)⁻¹) = B := Real.pow_rpow_inv_natCast hB (by omega)
  rw [hL, hR] at hstep
  have hmul := (le_div_iff₀ hc_pos).mp hstep
  rwa [mul_comm] at hmul

/-- **Iterated Frankl–Füredi–Kalai Partite Shadow Inequality**: for every `k`-partite `r`-uniform
hypergraph `H` and every codimension `1 ≤ i < r ≤ k`,
`((#H.edges : ℝ) / (k.choose r : ℝ)) ^ (1 / (r : ℝ)) ≤
  ((#(H.iterShadowHypergraph i).edges : ℝ) / (k.choose (r - i) : ℝ)) ^ (1 / ((r - i : ℕ) : ℝ))`. -/
theorem frankl_furedi_kalai_iterShadow {i r k : ℕ} {V : Type*} [DecidableEq V]
    (hi : 1 ≤ i) (hir : i < r) (hrk : r ≤ k) (H : UniformHypergraph r V) (hH : H.IsKPartite k) :
    ((#H.edges : ℝ) / (k.choose r : ℝ)) ^ (1 / (r : ℝ)) ≤
      ((#(H.iterShadowHypergraph i).edges : ℝ) / (k.choose (r - i) : ℝ)) ^
        (1 / ((r - i : ℕ) : ℝ)) := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [edges_iterShadowHypergraph_one]
    exact frankl_furedi_kalai_shadow (by omega) hrk H hH
  | @succ j hj ih =>
    have hj_lt : j < r := by omega
    have hstep1 := ih hj_lt
    have hpart_j : (H.iterShadowHypergraph j).IsKPartite k :=
      hH.iterShadowHypergraph (by omega)
    have hstep2 := frankl_furedi_kalai_shadow (r := r - j) (k := k)
      (by omega) (by omega) (H.iterShadowHypergraph j) hpart_j
    rw [edges_shadow_iterShadowHypergraph, Nat.sub_sub] at hstep2
    exact hstep1.trans hstep2

end FranklFurediKalai

/-! ### Extremal attainment and sharpness witnesses -/

section Witnesses

/-- Complete `r`-uniform hypergraphs `complete r (Fin k)` are `k`-partite via `id`. -/
lemma isKPartite_complete (r k : ℕ) : (complete r (Fin k)).IsKPartite k :=
  ⟨id, isHom_id (complete r (Fin k))⟩

/-- For `1 ≤ r ≤ k`, the `(r - 1)`-shadow of `complete r (Fin k)` is the full `(r - 1)`-uniform
edge set `(complete (r - 1) (Fin k)).edges`. -/
theorem shadow_complete_eq {r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k) :
    (complete r (Fin k)).shadow = (complete (r - 1) (Fin k)).edges := by
  ext A
  rw [mem_shadow_iff hr, mem_edges_complete]
  refine ⟨fun h ↦ h.1, fun hA ↦ ⟨hA, ?_⟩⟩
  have hcompl_card : #(Finset.univ \ A) = k - (r - 1) := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hA]
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < #(Finset.univ \ A))
  have hxA : x ∉ A := (mem_sdiff.mp hx).2
  refine ⟨insert x A, ?_, subset_insert x A⟩
  rw [mem_edges_complete, card_insert_of_notMem hxA, hA]
  omega

/-- **Extremal attainment on `complete r (Fin k)`**: for all `2 ≤ r ≤ k`, equality holds in the
Frankl–Füredi–Kalai partite shadow inequality on `complete r (Fin k)`. -/
theorem frankl_furedi_kalai_eq_complete {r k : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    ((#(complete r (Fin k)).edges : ℝ) / (k.choose r : ℝ)) ^ (r - 1) =
      ((#(complete r (Fin k)).shadow : ℝ) / (k.choose (r - 1) : ℝ)) ^ r := by
  have hc_r_pos : (0 : ℝ) < (k.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hrk
  have hc_r1_pos : (0 : ℝ) < (k.choose (r - 1) : ℝ) :=
    by exact_mod_cast Nat.choose_pos (by omega : r - 1 ≤ k)
  rw [shadow_complete_eq (by omega) hrk, card_edges_complete, card_edges_complete, Fintype.card_fin,
    div_self hc_r_pos.ne', div_self hc_r1_pos.ne', one_pow, one_pow]

/-- The complete `3`-uniform hypergraph `complete 3 (Fin 4)` is not `3`-partite. -/
theorem not_isKPartite_three_complete_three_fin4 : ¬ (complete 3 (Fin 4)).IsKPartite 3 := by
  rintro ⟨φ, hφ⟩
  obtain ⟨a, b, hab, hφab⟩ := Fintype.exists_ne_map_eq_of_card_lt φ (by decide)
  have hrest : 0 < #(Finset.univ \ ({a, b} : Finset (Fin 4))) := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hab]
    omega
  obtain ⟨c, hc⟩ := card_pos.mp hrest
  have hcab : c ∉ ({a, b} : Finset (Fin 4)) := (mem_sdiff.mp hc).2
  let e : Finset (Fin 4) := insert c {a, b}
  have he : e ∈ (complete 3 (Fin 4)).edges := by
    rw [mem_edges_complete, card_insert_of_notMem hcab, card_pair hab]
  have hinj := (isHom_complete_right_iff.mp hφ) e he
  have hae : a ∈ (e : Set (Fin 4)) :=
    mem_coe.mpr (mem_insert_of_mem (mem_insert_self a {b}))
  have hbe : b ∈ (e : Set (Fin 4)) :=
    mem_coe.mpr (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self b)))
  exact hab (hinj hae hbe hφab)

/-- **Sharpness of `k`-partiteness (`r ≤ k`)**: `complete 3 (Fin 4)` violates the `k = 3, r = 3`
Frankl–Füredi–Kalai inequality (`(4 / 1) ^ 2 = 16 > 8 = (6 / 3) ^ 3`). -/
theorem not_frankl_furedi_kalai_pow_complete_three_fin4 :
    ¬ (((#(complete 3 (Fin 4)).edges : ℝ) / ((3 : ℕ).choose 3 : ℝ)) ^ (3 - 1) ≤
        ((#(complete 3 (Fin 4)).shadow : ℝ) / ((3 : ℕ).choose (3 - 1) : ℝ)) ^ 3) := by
  have hedges : #(complete 3 (Fin 4)).edges = 4 := by
    rw [card_edges_complete, Fintype.card_fin]; decide
  have hshadow : #(complete 3 (Fin 4)).shadow = 6 := by
    rw [shadow_complete_eq (by omega) (by omega), card_edges_complete, Fintype.card_fin]; decide
  have hc33 : (3 : ℕ).choose 3 = 1 := by decide
  have hc32 : (3 : ℕ).choose (3 - 1) = 3 := by decide
  rw [hedges, hshadow, hc33, hc32]
  norm_num

/-- Boundary sharpness for `IsKPartite.setLink_of_mem_iterShadow`: at `#S = r = k = 1` on
`H = complete 1 (Fin 1)` and `S = univ`, `S ∈ (H.iterShadowHypergraph 0).edges` and
`H.IsKPartite 1`, yet `(H.setLink S).IsKPartite (1 - #S)` (`= IsKPartite 0`) fails because `Fin 1`
is nonempty while `Fin 0` is empty. -/
theorem not_isKPartite_zero_setLink_complete :
    ¬ ((complete 1 (Fin 1)).setLink (Finset.univ : Finset (Fin 1))).IsKPartite
        (1 - #(Finset.univ : Finset (Fin 1))) := by
  simp only [card_univ, Fintype.card_fin, Nat.sub_self]
  rintro ⟨φ, _⟩
  exact Fin.elim0 (φ 0)

end Witnesses

end TauCeti.UniformHypergraph
