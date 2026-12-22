module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import PaperLib.Combinatorics.Ramsey.ZeroSumRamsey
public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement

/-!
# Zero-Sum Ramsey Theory for Simple Graphs

Extensions to `PaperLib.Combinatorics.Ramsey.ZeroSumRamsey`: total and copy edge sums on
general host graphs (`EdgeLabeling.edgeSum`, `Copy.edgeSum`) bridged with `IsZeroSumEmbedding`,
monoid-homomorphism and divisibility criteria for `IsZeroSumRamsey` and `zeroSumRamseyNumber`,
isolated-vertex reduction, exact `C₄` and `2K₂` non-monotonicity witnesses, the Alon–Caro
degenerate zero-sum linear conjecture, and ordered non-abelian zero-sum Ramsey theory. All results
are proved under standard Lean axioms.

## References

* Jasmin Katz, Xiaopan Lian, Alexandru Malekshahian, Andrey Shapiro, *A linear upper bound for
  zero-sum Ramsey numbers of bounded degree graphs*, arXiv:2512.17790 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Edge Sums and Zero-Sum Copies -/

section EdgeSums

namespace EdgeLabeling

/-- Sum of all edge labels of `C : G.EdgeLabeling M` when `G.edgeSet` is finite. -/
def edgeSum {V M : Type*} [AddCommMonoid M] {G : SimpleGraph V} [Fintype G.edgeSet]
    (C : G.EdgeLabeling M) : M := ∑ e : G.edgeSet, C e

/-- Definitional expansion of `SimpleGraph.EdgeLabeling.edgeSum`. -/
theorem edgeSum_def {V M : Type*} [AddCommMonoid M] {G : SimpleGraph V} [Fintype G.edgeSet]
    (C : G.EdgeLabeling M) : C.edgeSum = ∑ e : G.edgeSet, C e := by rfl

/-- Total edge sum of a constant edge labeling. -/
theorem edgeSum_const {V M : Type*} [AddCommMonoid M] {G : SimpleGraph V} [Fintype G.edgeSet]
    (m : M) : EdgeLabeling.edgeSum (G := G) (fun _ ↦ m) = Fintype.card G.edgeSet • m :=
  (Finset.sum_const m).trans (by rw [Finset.card_univ])

@[simp, grind =]
theorem edgeSum_const' {V M : Type*} [AddCommMonoid M] {G : SimpleGraph V} [Fintype G.edgeSet]
    (m : M) :
    EdgeLabeling.edgeSum (G := G) (Function.const G.edgeSet m) = Fintype.card G.edgeSet • m :=
  edgeSum_const m

@[simp, grind =]
theorem edgeSum_compRight {V M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {G : SimpleGraph V} [Fintype G.edgeSet] (C : G.EdgeLabeling M) (φ : M →+ N) :
    (C.compRight φ).edgeSum = φ C.edgeSum := by
  simp only [edgeSum_def, EdgeLabeling.compRight_apply]
  exact (map_sum φ (fun e : G.edgeSet ↦ C e) Finset.univ).symm

/-- Graph isomorphisms preserve total edge-label sums under pullback. -/
theorem edgeSum_pullback_iso {V W M : Type*} [AddCommMonoid M] {H : SimpleGraph W}
    {G : SimpleGraph V} [Fintype H.edgeSet] [Fintype G.edgeSet] (e : H ≃g G)
    (C : G.EdgeLabeling M) : (C.pullback e.toHom).edgeSum = C.edgeSum := by
  rw [edgeSum_def, edgeSum_def]; exact Fintype.sum_equiv e.mapEdgeSet _ _ fun _ ↦ rfl

end EdgeLabeling

namespace Copy

/-- Sum of edge labels of `C : G.EdgeLabeling M` over the edges of a copy `f : Copy H G`. -/
def edgeSum {V W M : Type*} [AddCommMonoid M] {H : SimpleGraph W} {G : SimpleGraph V}
    [Fintype H.edgeSet] (C : G.EdgeLabeling M) (f : Copy H G) : M := (C.pullback f.toHom).edgeSum

/-- Definitional expansion of `SimpleGraph.Copy.edgeSum`. -/
theorem edgeSum_def {V W M : Type*} [AddCommMonoid M] {H : SimpleGraph W} {G : SimpleGraph V}
    [Fintype H.edgeSet] (C : G.EdgeLabeling M) (f : Copy H G) :
    f.edgeSum C = (C.pullback f.toHom).edgeSum := by rfl

/-- Explicit sum representation of `SimpleGraph.Copy.edgeSum` via `Copy.mapEdgeSet`. -/
theorem edgeSum_eq_sum {V W M : Type*} [AddCommMonoid M] {H : SimpleGraph W} {G : SimpleGraph V}
    [Fintype H.edgeSet] (C : G.EdgeLabeling M) (f : Copy H G) :
    f.edgeSum C = ∑ e : H.edgeSet, C (f.mapEdgeSet e) := by
  rw [edgeSum_def, EdgeLabeling.edgeSum_def]; rfl

/-- Edge sum over a copy of a constant edge labeling. -/
theorem edgeSum_const {V W M : Type*} [AddCommMonoid M] {H : SimpleGraph W} {G : SimpleGraph V}
    [Fintype H.edgeSet] (f : Copy H G) (m : M) :
    f.edgeSum (fun _ ↦ m : G.EdgeLabeling M) = Fintype.card H.edgeSet • m :=
  (Finset.sum_const m).trans (by rw [Finset.card_univ])

@[simp, grind =]
theorem edgeSum_const' {V W M : Type*} [AddCommMonoid M] {H : SimpleGraph W} {G : SimpleGraph V}
    [Fintype H.edgeSet] (f : Copy H G) (m : M) :
    f.edgeSum (Function.const G.edgeSet m : G.EdgeLabeling M) = Fintype.card H.edgeSet • m :=
  f.edgeSum_const m

@[simp, grind =]
theorem edgeSum_compRight {V W M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    {H : SimpleGraph W} {G : SimpleGraph V} [Fintype H.edgeSet] (C : G.EdgeLabeling M)
    (f : Copy H G) (φ : M →+ N) : f.edgeSum (C.compRight φ) = φ (f.edgeSum C) := by
  rw [edgeSum_def, edgeSum_def]; exact EdgeLabeling.edgeSum_compRight (C.pullback f.toHom) φ

@[simp, grind =]
theorem edgeSum_comp {V W X M : Type*} [AddCommMonoid M] {H : SimpleGraph W}
    {G : SimpleGraph V} {I : SimpleGraph X} [Fintype H.edgeSet] (C : I.EdgeLabeling M)
    (g : Copy G I) (f : Copy H G) : (g.comp f).edgeSum C = f.edgeSum (C.pullback g.toHom) := by
  simp only [edgeSum_eq_sum, EdgeLabeling.pullback_apply]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  congr 1; ext : 1; simp [Copy.mapEdgeSet, Hom.mapEdgeSet, Sym2.map_map]

/-- Bridge between `SimpleGraph.IsZeroSumEmbedding` and `SimpleGraph.Copy.edgeSum`. -/
theorem isZeroSumEmbedding_iff {V W M : Type*} [AddCommMonoid M] {H : SimpleGraph V}
    [Fintype H.edgeSet] (c : TopEdgeLabeling W M) (f : Copy H (⊤ : SimpleGraph W)) :
    H.IsZeroSumEmbedding c f.toEmbedding ↔ f.edgeSum c = 0 := by
  rw [SimpleGraph.isZeroSumEmbedding_iff, Copy.edgeSum_eq_sum]; rfl

end Copy

/-- Characterization of `SimpleGraph.IsZeroSumEmbedding` via `SimpleGraph.Copy.edgeSum` into `⊤`. -/
theorem isZeroSumEmbedding_iff_copy_edgeSum {V W M : Type*} [AddCommMonoid M] {H : SimpleGraph V}
    [Fintype H.edgeSet] (c : TopEdgeLabeling W M) (f : V ↪ W) :
    H.IsZeroSumEmbedding c f ↔
      (⟨⟨f, fun h ↦ f.injective.ne (H.ne_of_adj h)⟩, f.injective⟩ :
        Copy H (⊤ : SimpleGraph W)).edgeSum c = 0 := by
  rw [SimpleGraph.isZeroSumEmbedding_iff, Copy.edgeSum_eq_sum]; rfl

/-- Characterization of `SimpleGraph.IsZeroSumRamsey` in terms of `SimpleGraph.Copy.edgeSum`. -/
theorem isZeroSumRamsey_iff_exists_copy_edgeSum {V W M : Type*} [AddCommMonoid M]
    {H : SimpleGraph V} [Fintype H.edgeSet] :
    H.IsZeroSumRamsey W M ↔
      ∀ c : TopEdgeLabeling W M, ∃ f : Copy H (⊤ : SimpleGraph W), f.edgeSum c = 0 := by
  rw [SimpleGraph.isZeroSumRamsey_iff]
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h c
    exact ⟨⟨⟨f, fun h' ↦ f.injective.ne (H.ne_of_adj h')⟩, f.injective⟩,
      (isZeroSumEmbedding_iff_copy_edgeSum c f).mp hf⟩
  · obtain ⟨f, hf⟩ := h c
    exact ⟨f.toEmbedding, (Copy.isZeroSumEmbedding_iff c f).mpr hf⟩

end EdgeSums

/-! ### 2. Homomorphism Monotonicity, Card-Divisibility Criteria, and Obstructions -/

section ZeroSumPredicates

/-- Any complete zero-sum Ramsey host graph for `(H, M)` contains a copy of `H`. -/
theorem IsZeroSumRamsey.isContained {V W M : Type*} [AddCommMonoid M] {H : SimpleGraph W}
    [Fintype H.edgeSet] (hR : H.IsZeroSumRamsey V M) : H ⊑ (⊤ : SimpleGraph V) :=
  let ⟨f, _⟩ := isZeroSumRamsey_iff_exists_copy_edgeSum.mp hR (fun _ ↦ 0); ⟨f⟩

/-- Pulling back `IsZeroSumRamsey` along an injective additive monoid homomorphism `φ : M →+ N`. -/
theorem IsZeroSumRamsey.of_addMonoidHom_injective {V W M N : Type*} [AddCommMonoid M]
    [AddCommMonoid N] {H : SimpleGraph W} [Fintype H.edgeSet] (φ : M →+ N)
    (hφ : Function.Injective φ) (hR : H.IsZeroSumRamsey V N) : H.IsZeroSumRamsey V M := by
  rw [isZeroSumRamsey_iff_exists_copy_edgeSum] at hR ⊢; intro C
  obtain ⟨f, hf⟩ := hR (C.compRight φ); rw [Copy.edgeSum_compRight] at hf
  exact ⟨f, hφ (hf.trans (map_zero φ).symm)⟩

/-- Monotonicity of `SimpleGraph.zeroSumRamseyNumber` under injective additive monoid
homomorphisms `φ : M →+ N`, provided `R(H, N)` is witnessed. -/
theorem zeroSumRamseyNumber_le_of_addMonoidHom_injective {W M N : Type*} [AddCommMonoid M]
    [AddCommMonoid N] {H : SimpleGraph W} [Fintype H.edgeSet] (φ : M →+ N)
    (hφ : Function.Injective φ) (hNe : ∃ K : ℕ, H.IsZeroSumRamsey (Fin K) N) :
    H.zeroSumRamseyNumber M ≤ H.zeroSumRamseyNumber N := by
  rw [zeroSumRamseyNumber_def]
  exact Nat.sInf_le ((isZeroSumRamsey_fin_zeroSumRamseyNumber hNe).of_addMonoidHom_injective φ hφ)

private lemma nsmul_eq_zero_of_dvd_card {M : Type*} [AddCommGroup M] {n : ℕ}
    (hdvd : Nat.card M ∣ n) (m : M) : n • m = 0 := by
  obtain ⟨k, rfl⟩ := hdvd; simp [mul_nsmul]

private lemma exponent_dvd_of_dvd_card {M : Type*} [AddCommGroup M] {n : ℕ}
    (hdvd : Nat.card M ∣ n) : AddMonoid.exponent M ∣ n :=
  AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr (nsmul_eq_zero_of_dvd_card hdvd)

/-- Monochromatic edge-Ramsey implies zero-sum Ramsey when `|E(H)|` annihilates `M`. -/
theorem isZeroSumRamsey_of_isEdgeRamsey_of_nsmul_eq_zero {V W M : Type*} [AddCommMonoid M]
    {H : SimpleGraph W} [Fintype H.edgeSet]
    (hR : (⊤ : SimpleGraph V).IsEdgeRamsey (fun _ : M ↦ H))
    (hm : ∀ m : M, Fintype.card H.edgeSet • m = 0) : H.IsZeroSumRamsey V M := by
  rw [isZeroSumRamsey_iff]; intro C
  obtain ⟨a, ⟨φ⟩⟩ := isEdgeRamsey_iff.mp hR C
  exact ⟨φ.toEmbedding, φ.isZeroSumEmbedding_of_labelGraph (hm a)⟩

/-- Existence of a complete zero-sum Ramsey host graph when `M` and `W` are finite and `|E(H)|`
annihilates `M`. -/
theorem exists_isZeroSumRamsey_of_nsmul_eq_zero {W M : Type*} [AddCommMonoid M] [Finite M]
    [Finite W] {H : SimpleGraph W} [Fintype H.edgeSet]
    (hm : ∀ m : M, Fintype.card H.edgeSet • m = 0) :
    ∃ N : ℕ, H.IsZeroSumRamsey (Fin N) M :=
  exists_isZeroSumRamsey_of_exponent_dvd (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr hm)

/-- Existence of a complete zero-sum Ramsey host graph under `|M| ∣ |E(H)|`. -/
theorem exists_isZeroSumRamsey_of_dvd_card {W M : Type*} [AddCommGroup M] [Finite M]
    [Finite W] {H : SimpleGraph W} [Fintype H.edgeSet]
    (hdvd : Nat.card M ∣ Fintype.card H.edgeSet) :
    ∃ N : ℕ, H.IsZeroSumRamsey (Fin N) M :=
  exists_isZeroSumRamsey_of_exponent_dvd (exponent_dvd_of_dvd_card hdvd)

/-- Attainment of `SimpleGraph.zeroSumRamseyNumber` under `|M| ∣ |E(H)|`. -/
theorem isZeroSumRamsey_fin_zeroSumRamseyNumber_of_dvd_card {W M : Type*} [AddCommGroup M]
    [Finite M] [Finite W] (H : SimpleGraph W) [Fintype H.edgeSet]
    (hdvd : Nat.card M ∣ Fintype.card H.edgeSet) :
    H.IsZeroSumRamsey (Fin (H.zeroSumRamseyNumber M)) M :=
  isZeroSumRamsey_fin_zeroSumRamseyNumber (exists_isZeroSumRamsey_of_dvd_card hdvd)

/-- Threshold characterization of `SimpleGraph.zeroSumRamseyNumber` under `|M| ∣ |E(H)|`. -/
theorem zeroSumRamseyNumber_le_iff_of_dvd_card {W M : Type*} [AddCommGroup M] [Finite M]
    [Finite W] {H : SimpleGraph W} [Fintype H.edgeSet]
    (hdvd : Nat.card M ∣ Fintype.card H.edgeSet) {N : ℕ} :
    H.zeroSumRamseyNumber M ≤ N ↔ H.IsZeroSumRamsey (Fin N) M :=
  zeroSumRamseyNumber_le_iff (exists_isZeroSumRamsey_of_dvd_card hdvd)

/-- Upper comparison between zero-sum and multicolor Ramsey numbers under `|M| ∣ |E(H)|`. -/
theorem zeroSumRamseyNumber_le_edgeRamseyNumber_of_dvd_card {W M : Type*} [AddCommGroup M]
    [Finite M] [Finite W] (H : SimpleGraph W) [Fintype H.edgeSet]
    (hdvd : Nat.card M ∣ Fintype.card H.edgeSet) :
    H.zeroSumRamseyNumber M ≤ edgeRamseyNumber (fun _ : M ↦ H) :=
  zeroSumRamseyNumber_le_edgeRamseyNumber H (exponent_dvd_of_dvd_card hdvd)

/-- Positivity `1 ≤ H.zeroSumRamseyNumber M` for nonempty target graphs under `|M| ∣ |E(H)|`. -/
theorem one_le_zeroSumRamseyNumber {W M : Type*} [AddCommGroup M] [Finite M] [Finite W]
    [Nonempty W] (H : SimpleGraph W) [Fintype H.edgeSet]
    (hdvd : Nat.card M ∣ Fintype.card H.edgeSet) : 1 ≤ H.zeroSumRamseyNumber M :=
  let : Fintype W := Fintype.ofFinite W
  (Fintype.card_pos (α := W)).trans_le
    (le_zeroSumRamseyNumber (exists_isZeroSumRamsey_of_dvd_card hdvd))

/-- Monochromatic obstruction: if `∃ m : M, |E(H)| • m ≠ 0`, no complete graph is zero-sum
Ramsey for `(H, M)`. -/
theorem not_isZeroSumRamsey_of_exists_nsmul_ne_zero {V W M : Type*} [AddCommMonoid M]
    (H : SimpleGraph W) [Fintype H.edgeSet] (hm : ∃ m : M, Fintype.card H.edgeSet • m ≠ 0) :
    ¬ H.IsZeroSumRamsey V M := by
  refine not_isZeroSumRamsey_of_not_exponent_dvd ?_ V
  rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero, not_forall]
  exact hm

/-- When `∃ m : M, |E(H)| • m ≠ 0`, the totalized `sInf` equals `0`. -/
theorem zeroSumRamseyNumber_eq_zero_of_exists_nsmul_ne_zero {W M : Type*} [AddCommMonoid M]
    (H : SimpleGraph W) [Fintype H.edgeSet] (hm : ∃ m : M, Fintype.card H.edgeSet • m ≠ 0) :
    H.zeroSumRamseyNumber M = 0 := by
  rw [zeroSumRamseyNumber_def]
  have hempty : {N : ℕ | H.IsZeroSumRamsey (Fin N) M} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ↦ not_isZeroSumRamsey_of_exists_nsmul_ne_zero H hm
  rw [hempty, Nat.sInf_empty]

/-- Necessary and sufficient divisibility criterion over `ZMod d` (`d ≥ 1`). -/
theorem exists_isZeroSumRamsey_zmod_iff {W : Type*} [Finite W] {H : SimpleGraph W}
    [Fintype H.edgeSet] {d : ℕ} [NeZero d] :
    (∃ N : ℕ, H.IsZeroSumRamsey (Fin N) (ZMod d)) ↔ d ∣ Fintype.card H.edgeSet := by
  refine ⟨fun ⟨N, hN⟩ ↦ ?_, fun hdvd ↦ ?_⟩
  · by_contra hndvd
    exact not_isZeroSumRamsey_of_exists_nsmul_ne_zero H ⟨1, by
      rwa [nsmul_one, Ne, ZMod.natCast_eq_zero_iff]⟩ hN
  · rw [← ZMod.card d, ← Nat.card_eq_fintype_card] at hdvd
    exact exists_isZeroSumRamsey_of_dvd_card hdvd

end ZeroSumPredicates

/-! ### 3. Isolated-Vertex Reduction -/

section IsolatedVertexReduction

private lemma bijective_mapEdgeSet_induce_nonIsolated {W : Type*} (H : SimpleGraph W) [Fintype W]
    [DecidableRel H.Adj] :
    Function.Bijective (Embedding.induce (G := H) {w : W | 0 < H.degree w}).mapEdgeSet := by
  refine ⟨(Embedding.induce (G := H) {w : W | 0 < H.degree w}).mapEdgeSet.injective, ?_⟩
  rintro ⟨e, he⟩; induction e using Sym2.inductionOn with
  | mk u v => exact ⟨⟨s(⟨u, he.degree_pos_left⟩, ⟨v, he.degree_pos_right⟩), he⟩, rfl⟩

/-- Deleting isolated vertices preserves the number of edges of a finite graph. -/
theorem card_edgeSet_induce_nonIsolated {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] [Fintype H.edgeSet]
    [Fintype (H.induce {w : W | 0 < H.degree w}).edgeSet] :
    Fintype.card (H.induce {w : W | 0 < H.degree w}).edgeSet = Fintype.card H.edgeSet :=
  Fintype.card_of_bijective (bijective_mapEdgeSet_induce_nonIsolated H)

/-- Deleting isolated vertices does not increase the maximum degree. -/
theorem maxDegree_induce_nonIsolated_le {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : (H.induce {w : W | 0 < H.degree w}).maxDegree ≤ H.maxDegree :=
  (Embedding.induce (G := H) {w : W | 0 < H.degree w}).toCopy.maxDegree_mono

/-- Every finite graph has at most `2 * |E(H)|` non-isolated vertices. -/
theorem card_nonIsolated_le_twice_card_edgeSet {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] [Fintype H.edgeSet] :
    Fintype.card {w : W | 0 < H.degree w} ≤ 2 * Fintype.card H.edgeSet := by
  classical
  let T : Finset W := Finset.univ.filter fun w ↦ 0 < H.degree w
  have hcard : Fintype.card {w : W | 0 < H.degree w} = T.card :=
    Fintype.card_of_subtype T fun w ↦ by simp [T]
  have hsum : ∑ w : W, H.degree w = 2 * Fintype.card H.edgeSet := by
    rw [H.sum_degrees_eq_twice_card_edges]; congr 1; convert (card_edgeSet (G := H)).symm
  calc Fintype.card {w : W | 0 < H.degree w}
      = ∑ _ ∈ T, 1 := by rw [hcard, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ w ∈ T, H.degree w := Finset.sum_le_sum fun w hw ↦ (Finset.mem_filter.mp hw).2
    _ ≤ ∑ w : W, H.degree w := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = 2 * Fintype.card H.edgeSet := hsum

/-- Isolated-vertex reduction for zero-sum Ramsey on complete host graphs. -/
theorem isZeroSumRamsey_of_induce_nonIsolated {V W M : Type*} [AddCommMonoid M]
    [Fintype V] [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] [Fintype H.edgeSet]
    [Fintype (H.induce {w : W | 0 < H.degree w}).edgeSet]
    (hR : (H.induce {w : W | 0 < H.degree w}).IsZeroSumRamsey V M)
    (hcard : Fintype.card W ≤ Fintype.card V) : H.IsZeroSumRamsey V M := by
  classical
  let S : Set W := {w : W | 0 < H.degree w}
  rw [isZeroSumRamsey_iff_exists_copy_edgeSum] at hR ⊢; intro C; obtain ⟨f', hf'⟩ := hR C
  have hle_rem : Fintype.card {w : W // w ∉ S} ≤ Fintype.card {v : V // v ∉ Set.range f'} := by
    have hW := Fintype.card_subtype_compl (fun w : W ↦ w ∈ S)
    have hV := Fintype.card_subtype_compl (fun v : V ↦ v ∈ Set.range f')
    have hSle := Fintype.card_subtype_le (fun w : W ↦ w ∈ S)
    have hVle := Fintype.card_subtype_le (fun v : V ↦ v ∈ Set.range f')
    have hS : Fintype.card {w : W // w ∈ S} = Fintype.card {v : V // v ∈ Set.range f'} :=
      Fintype.card_congr (Equiv.ofInjective f' f'.injective)
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hle_rem
  let fFun : W → V := fun w ↦ if hw : w ∈ S then f' ⟨w, hw⟩ else (g ⟨w, hw⟩).val
  have hf_inj : Function.Injective fFun := by
    intro w₁ w₂ heq
    by_cases h₁ : w₁ ∈ S <;> by_cases h₂ : w₂ ∈ S <;> simp only [fFun, h₁, h₂, ↓reduceDIte] at heq
    · exact congrArg Subtype.val (f'.injective heq)
    · exact False.elim ((g ⟨w₂, h₂⟩).property ⟨⟨w₁, h₁⟩, heq⟩)
    · exact False.elim ((g ⟨w₁, h₁⟩).property ⟨⟨w₂, h₂⟩, heq.symm⟩)
    · exact congrArg Subtype.val (g.injective (Subtype.ext heq))
  refine ⟨⟨⟨fFun, fun {u v} huv ↦ hf_inj.ne huv.ne⟩, hf_inj⟩, ?_⟩
  rw [Copy.edgeSum_eq_sum] at hf' ⊢; rw [← hf']; symm
  refine Fintype.sum_bijective (Embedding.induce (G := H) S).mapEdgeSet
    (bijective_mapEdgeSet_induce_nonIsolated H) _ _ fun ⟨e', _⟩ ↦ ?_
  induction e' using Sym2.inductionOn with
  | mk u v =>
    congr 1; ext : 1; change Sym2.map f' s(u, v) = Sym2.map fFun s(u.val, v.val)
    simp only [Sym2.map_mk, fFun, u.property, v.property, ↓reduceDIte]; rfl

/-- Isolated-vertex upper bound on `SimpleGraph.zeroSumRamseyNumber` when witnessed. -/
theorem zeroSumRamseyNumber_le_max_induce_nonIsolated_of_exists {W M : Type*} [AddCommMonoid M]
    [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] [Fintype H.edgeSet]
    [Fintype (H.induce {w : W | 0 < H.degree w}).edgeSet]
    (h : ∃ K : ℕ, (H.induce {w : W | 0 < H.degree w}).IsZeroSumRamsey (Fin K) M) :
    H.zeroSumRamseyNumber M ≤
      max ((H.induce {w : W | 0 < H.degree w}).zeroSumRamseyNumber M) (Fintype.card W) := by
  rw [zeroSumRamseyNumber_def]
  exact Nat.sInf_le (isZeroSumRamsey_of_induce_nonIsolated H
    ((zeroSumRamseyNumber_le_iff h).mp (le_max_left _ _)) (by simp [Fintype.card_fin]))

/-- Isolated-vertex upper bound on `SimpleGraph.zeroSumRamseyNumber` under `|M| ∣ |E(H)|`. -/
theorem zeroSumRamseyNumber_le_max_induce_nonIsolated {W M : Type*} [AddCommGroup M] [Finite M]
    [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] [Fintype H.edgeSet]
    [Fintype (H.induce {w : W | 0 < H.degree w}).edgeSet]
    (hdvd : Nat.card M ∣ Fintype.card H.edgeSet) :
    H.zeroSumRamseyNumber M ≤
      max ((H.induce {w : W | 0 < H.degree w}).zeroSumRamseyNumber M) (Fintype.card W) :=
  zeroSumRamseyNumber_le_max_induce_nonIsolated_of_exists H
    (exists_isZeroSumRamsey_of_dvd_card (by rwa [card_edgeSet_induce_nonIsolated]))

end IsolatedVertexReduction

/-! ### 4. Non-Vacuity and Subgraph Non-Monotonicity Witnesses -/

section Witnesses

private def cycleGraphFourEdgeEquiv : Fin 4 ≃ (cycleGraph 4).edgeSet where
  toFun i := ⟨s(i, i + 1), by fin_cases i <;> decide⟩
  invFun := fun ⟨e, _⟩ ↦ by
    classical
    exact if e = s(0, 1) then 0 else if e = s(1, 2) then 1 else if e = s(2, 3) then 2 else 3
  left_inv i := by fin_cases i <;> decide
  right_inv := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.inductionOn with
    | mk u v => fin_cases u <;> fin_cases v <;> revert he <;> decide

private def complCycleGraphFourEdgeEquiv : Fin 2 ≃ (cycleGraph 4)ᶜ.edgeSet where
  toFun | 0 => ⟨s(0, 2), by decide⟩ | 1 => ⟨s(1, 3), by decide⟩
  invFun := fun ⟨e, _⟩ ↦ by classical exact if e = s(0, 2) then 0 else 1
  left_inv i := by fin_cases i <;> decide
  right_inv := fun ⟨e, he⟩ ↦ by
    induction e using Sym2.inductionOn with
    | mk u v => fin_cases u <;> fin_cases v <;> revert he <;> decide

private def mkCopyFin {N k : ℕ} {H : SimpleGraph (Fin k)} (fn : Fin k → Fin N)
    (hinj : Function.Injective fn := by decide) : Copy H (⊤ : SimpleGraph (Fin N)) :=
  ⟨⟨fn, fun {_ _} hij ↦ hinj.ne hij.ne⟩, hinj⟩

private lemma compl_c4_edgeSum {N : ℕ} (C : TopEdgeLabeling (Fin N) (ZMod 2))
    (f : Copy (cycleGraph 4)ᶜ (⊤ : SimpleGraph (Fin N))) :
    f.edgeSum C =
      C (f.mapEdgeSet ⟨s(0, 2), by decide⟩) + C (f.mapEdgeSet ⟨s(1, 3), by decide⟩) := by
  rw [Copy.edgeSum_eq_sum, ← Fintype.sum_equiv complCycleGraphFourEdgeEquiv _ _ fun _ ↦ rfl]
  simp [Fin.sum_univ_two, complCycleGraphFourEdgeEquiv]

/-- Exact witness: `R(K₂, ZMod 1) = 2`. -/
theorem zeroSumRamseyNumber_top_fin_two_zmod_one :
    (⊤ : SimpleGraph (Fin 2)).zeroSumRamseyNumber (ZMod 1) = 2 := by
  have h2 : (⊤ : SimpleGraph (Fin 2)).IsZeroSumRamsey (Fin 2) (ZMod 1) :=
    isZeroSumRamsey_iff_exists_copy_edgeSum.mpr fun _ ↦ ⟨Copy.id _, Subsingleton.elim _ 0⟩
  exact le_antisymm ((zeroSumRamseyNumber_le_iff ⟨2, h2⟩).mpr h2)
    (by simpa [Fintype.card_fin] using le_zeroSumRamseyNumber ⟨2, h2⟩)

/-- Sharpness witness for the divisibility obstruction: `R(K₂, ZMod 2) = 0` (`sInf ∅`). -/
theorem zeroSumRamseyNumber_top_fin_two_zmod_two :
    (⊤ : SimpleGraph (Fin 2)).zeroSumRamseyNumber (ZMod 2) = 0 := by
  have hempty : {l : ℕ | (⊤ : SimpleGraph (Fin 2)).IsZeroSumRamsey (Fin l) (ZMod 2)} = ∅ :=
    Set.eq_empty_of_forall_notMem not_isZeroSumRamsey_top_fin_two_zmod_two
  rw [zeroSumRamseyNumber_def, hempty, Nat.sInf_empty]

/-- Positive witness: every `ZMod 2` edge labeling of `K₄` has a zero-sum `4`-cycle `C₄`. -/
theorem isZeroSumRamsey_cycleGraph_four_fin_four_zmod_two :
    (cycleGraph 4).IsZeroSumRamsey (Fin 4) (ZMod 2) := by
  rw [isZeroSumRamsey_iff_exists_copy_edgeSum]; intro C
  let f₀ : Copy (cycleGraph 4) (⊤ : SimpleGraph (Fin 4)) := mkCopyFin ![0, 1, 2, 3]
  let f₁ : Copy (cycleGraph 4) (⊤ : SimpleGraph (Fin 4)) := mkCopyFin ![0, 1, 3, 2]
  let f₂ : Copy (cycleGraph 4) (⊤ : SimpleGraph (Fin 4)) := mkCopyFin ![0, 2, 1, 3]
  have heval (f : Copy (cycleGraph 4) (⊤ : SimpleGraph (Fin 4))) :
      f.edgeSum C = C (f.mapEdgeSet ⟨s(0, 1), by decide⟩) + C (f.mapEdgeSet ⟨s(1, 2), by decide⟩) +
        C (f.mapEdgeSet ⟨s(2, 3), by decide⟩) + C (f.mapEdgeSet ⟨s(3, 0), by decide⟩) := by
    rw [Copy.edgeSum_eq_sum, ← Fintype.sum_equiv cycleGraphFourEdgeEquiv _ _ fun _ ↦ rfl]
    simp [Fin.sum_univ_four, cycleGraphFourEdgeEquiv, add_assoc]
  have hsum : f₀.edgeSum C + f₁.edgeSum C + f₂.edgeSum C = 0 := by
    rw [heval f₀, heval f₁, heval f₂]
    have h13 : f₁.mapEdgeSet ⟨s(2, 3), by decide⟩ = ⟨s(2, 3), by decide⟩ := Subtype.ext (by decide)
    have h21 : f₂.mapEdgeSet ⟨s(0, 1), by decide⟩ = ⟨s(2, 0), by decide⟩ := Subtype.ext (by decide)
    have h22 : f₂.mapEdgeSet ⟨s(1, 2), by decide⟩ = ⟨s(1, 2), by decide⟩ := Subtype.ext (by decide)
    rw [h13, h21, h22]
    exact (by decide : ∀ a b c d e g : ZMod 2,
        (a + b + c + d) + (a + e + c + g) + (g + b + e + d) = 0)
      (C ⟨s(0, 1), by decide⟩) (C ⟨s(1, 2), by decide⟩) (C ⟨s(2, 3), by decide⟩)
      (C ⟨s(3, 0), by decide⟩) (C ⟨s(1, 3), by decide⟩) (C ⟨s(2, 0), by decide⟩)
  rcases (by decide : ∀ a b c : ZMod 2, a + b + c = 0 → a = 0 ∨ b = 0 ∨ c = 0) _ _ _ hsum with
    h | h | h
  exacts [⟨f₀, h⟩, ⟨f₁, h⟩, ⟨f₂, h⟩]

/-- Exact witness: `R(C₄, ZMod 2) = 4`. -/
theorem zeroSumRamseyNumber_cycleGraph_four_zmod_two :
    (cycleGraph 4).zeroSumRamseyNumber (ZMod 2) = 4 := by
  have h4 := isZeroSumRamsey_cycleGraph_four_fin_four_zmod_two
  exact le_antisymm ((zeroSumRamseyNumber_le_iff ⟨4, h4⟩).mpr h4)
    (by simpa [Fintype.card_fin] using le_zeroSumRamseyNumber ⟨4, h4⟩)

/-- Negative witness: `K₄` is not zero-sum Ramsey for `2K₂ = (cycleGraph 4)ᶜ` over `ZMod 2`. -/
theorem not_isZeroSumRamsey_compl_cycleGraph_four_fin_four_zmod_two :
    ¬ (cycleGraph 4)ᶜ.IsZeroSumRamsey (Fin 4) (ZMod 2) := by
  rw [isZeroSumRamsey_iff_exists_copy_edgeSum]; intro hR
  let C : TopEdgeLabeling (Fin 4) (ZMod 2) :=
    EdgeLabeling.mk (fun u v _ ↦ if u = 0 ∨ v = 0 then 1 else 0) (fun _ _ _ ↦ by simp [or_comm])
  obtain ⟨f, hf⟩ := hR C; rw [compl_c4_edgeSum] at hf
  obtain ⟨k, hk⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩).2 0
  have hval {u v : Fin 4} (huv : (cycleGraph 4)ᶜ.Adj u v) :
      C (f.mapEdgeSet ⟨s(u, v), huv⟩) = if u = k ∨ v = k then 1 else 0 := by
    change C.get (f u) (f v) (f.toHom.map_adj huv) = _
    have hinj : Function.Injective f := f.injective
    rw [EdgeLabeling.get_mk, ← hk]; simp only [hinj.eq_iff]
  rw [hval (by decide : (cycleGraph 4)ᶜ.Adj 0 2),
    hval (by decide : (cycleGraph 4)ᶜ.Adj 1 3)] at hf
  fin_cases k <;> revert hf <;> decide

/-- Positive witness: `K₅` is zero-sum Ramsey for `2K₂ = (cycleGraph 4)ᶜ` over `ZMod 2`. -/
theorem isZeroSumRamsey_compl_cycleGraph_four_fin_five_zmod_two :
    (cycleGraph 4)ᶜ.IsZeroSumRamsey (Fin 5) (ZMod 2) := by
  rw [isZeroSumRamsey_iff_exists_copy_edgeSum]; intro C
  have step (a b c d : Fin 5) (hnd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
      (heq : C ⟨s(a, c), hnd.2.1⟩ = C ⟨s(b, d), hnd.2.2.2.2.1⟩) :
      ∃ f : Copy (cycleGraph 4)ᶜ (⊤ : SimpleGraph (Fin 5)), f.edgeSum C = 0 := by
    let f : Copy (cycleGraph 4)ᶜ (⊤ : SimpleGraph (Fin 5)) :=
      mkCopyFin ![a, b, c, d] fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
    refine ⟨f, ?_⟩; rw [compl_c4_edgeSum]
    change C ⟨s(a, c), hnd.2.1⟩ + C ⟨s(b, d), hnd.2.2.2.2.1⟩ = 0
    rw [heq, CharTwo.add_self_eq_zero]
  set x := C ⟨s(0, 1), by decide⟩
  by_cases h23 : C ⟨s(2, 3), by decide⟩ = x; · exact step 0 2 1 3 (by decide) h23.symm
  by_cases h34 : C ⟨s(3, 4), by decide⟩ = x; · exact step 0 3 1 4 (by decide) h34.symm
  by_cases h24 : C ⟨s(2, 4), by decide⟩ = x; · exact step 0 2 1 4 (by decide) h24.symm
  by_cases h02 : C ⟨s(0, 2), by decide⟩ = C ⟨s(3, 4), by decide⟩
  · exact step 0 3 2 4 (by decide) h02
  by_cases h13 : C ⟨s(1, 3), by decide⟩ = C ⟨s(2, 4), by decide⟩
  · exact step 1 2 3 4 (by decide) h13
  have aux : ∀ x a b : ZMod 2, a ≠ x → b ≠ a → b = x := by decide
  exact step 0 1 2 3 (by decide) ((aux x _ _ h34 h02).trans (aux x _ _ h24 h13).symm)

/-- Exact witness: `R(2K₂, ZMod 2) = 5`. -/
theorem zeroSumRamseyNumber_compl_cycleGraph_four_zmod_two :
    (cycleGraph 4)ᶜ.zeroSumRamseyNumber (ZMod 2) = 5 := by
  have h5 := isZeroSumRamsey_compl_cycleGraph_four_fin_five_zmod_two
  have hlt : 4 < (cycleGraph 4)ᶜ.zeroSumRamseyNumber (ZMod 2) := by
    by_contra! hle4
    exact not_isZeroSumRamsey_compl_cycleGraph_four_fin_four_zmod_two
      ((zeroSumRamseyNumber_le_iff ⟨5, h5⟩).mp hle4)
  exact le_antisymm ((zeroSumRamseyNumber_le_iff ⟨5, h5⟩).mpr h5) hlt

/-- The two-edge matching `(cycleGraph 4)ᶜ ≃g 2K₂` embeds as a subgraph of `cycleGraph 4`. -/
theorem compl_cycleGraph_four_isContained_cycleGraph_four : (cycleGraph 4)ᶜ ⊑ cycleGraph 4 :=
  ⟨⟨⟨![0, 2, 1, 3], fun {u v} huv ↦ by fin_cases u <;> fin_cases v <;> revert huv <;> decide⟩,
    by decide⟩⟩

/-- Non-monotonicity of zero-sum Ramsey numbers under target containment: `2K₂ ⊑ C₄`, `K₄` is
zero-sum Ramsey for `(C₄, ZMod 2)` but not `(2K₂, ZMod 2)`, and `R(C₄, ZMod 2) < R(2K₂, ZMod 2)`.
-/
theorem exists_isZeroSumRamsey_nonmonotone :
    (cycleGraph 4)ᶜ ⊑ cycleGraph 4 ∧
      (cycleGraph 4).IsZeroSumRamsey (Fin 4) (ZMod 2) ∧
      ¬ (cycleGraph 4)ᶜ.IsZeroSumRamsey (Fin 4) (ZMod 2) ∧
      (cycleGraph 4).zeroSumRamseyNumber (ZMod 2) <
        (cycleGraph 4)ᶜ.zeroSumRamseyNumber (ZMod 2) :=
  ⟨compl_cycleGraph_four_isContained_cycleGraph_four,
    isZeroSumRamsey_cycleGraph_four_fin_four_zmod_two,
    not_isZeroSumRamsey_compl_cycleGraph_four_fin_four_zmod_two,
    by rw [zeroSumRamseyNumber_cycleGraph_four_zmod_two,
      zeroSumRamseyNumber_compl_cycleGraph_four_zmod_two]; decide⟩

end Witnesses

/-! ### 5. Degenerate Zero-Sum Linear Conjecture and Ordered Non-Abelian Variant -/

section OpenConjecturesAndOrdered

universe u v

/-- **Degenerate Zero-Sum Linear Conjecture**: for every `d ≥ 2`, there exists `C : ℕ` such that
for any finite `d`-subgraph-degenerate graph `H` on `W` and any finite additive abelian group `M`
with `|M| ∣ |E(H)|`, `R(H, M) ≤ C * |W|`. -/
def DegenerateZeroSumLinearConjecture : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, ∀ {W : Type u} {M : Type v} [Fintype W] [AddCommGroup M] [Finite M]
    (H : SimpleGraph W) [Fintype H.edgeSet], H.IsSubgraphDegenerate d →
      Nat.card M ∣ Fintype.card H.edgeSet → H.zeroSumRamseyNumber M ≤ C * Fintype.card W

/-- Definitional expansion of `SimpleGraph.DegenerateZeroSumLinearConjecture`. -/
theorem degenerateZeroSumLinearConjecture_def :
    DegenerateZeroSumLinearConjecture.{u, v} =
      (∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, ∀ {W : Type u} {M : Type v} [Fintype W] [AddCommGroup M]
        [Finite M] (H : SimpleGraph W) [Fintype H.edgeSet], H.IsSubgraphDegenerate d →
          Nat.card M ∣ Fintype.card H.edgeSet →
            H.zeroSumRamseyNumber M ≤ C * Fintype.card W) := by rfl

@[simp, grind =]
theorem degenerateZeroSumLinearConjecture_iff :
    DegenerateZeroSumLinearConjecture.{u, v} ↔
      ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, ∀ {W : Type u} {M : Type v} [Fintype W] [AddCommGroup M]
        [Finite M] (H : SimpleGraph W) [Fintype H.edgeSet], H.IsSubgraphDegenerate d →
          Nat.card M ∣ Fintype.card H.edgeSet →
            H.zeroSumRamseyNumber M ≤ C * Fintype.card W := by rfl

/-- A graph `G` is *ordered zero-sum Ramsey* for `(H, M, σ)`, where `M` is a monoid and
`σ : Fin |E(H)| ≃ H.edgeSet` orders `H.edgeSet`, if every `M`-valued edge labeling of `G` admits
a copy `f : Copy H G` with ordered edge product `1 : M`. -/
def IsOrderedZeroSumRamsey {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (M : Type*)
    [Monoid M] [Fintype H.edgeSet] (σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet) : Prop :=
  ∀ C : G.EdgeLabeling M, ∃ f : Copy H G, (List.ofFn fun i ↦ C (f.mapEdgeSet (σ i))).prod = 1

/-- Definitional expansion of `SimpleGraph.IsOrderedZeroSumRamsey`. -/
theorem isOrderedZeroSumRamsey_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (M : Type*) [Monoid M] [Fintype H.edgeSet] (σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet) :
    G.IsOrderedZeroSumRamsey H M σ =
      (∀ C : G.EdgeLabeling M, ∃ f : Copy H G,
        (List.ofFn fun i ↦ C (f.mapEdgeSet (σ i))).prod = 1) := by rfl

@[simp, grind =]
theorem isOrderedZeroSumRamsey_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {M : Type*} [Monoid M] [Fintype H.edgeSet] {σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet} :
    G.IsOrderedZeroSumRamsey H M σ ↔
      ∀ C : G.EdgeLabeling M, ∃ f : Copy H G,
        (List.ofFn fun i ↦ C (f.mapEdgeSet (σ i))).prod = 1 := by rfl

/-- The *ordered zero-sum Ramsey number* for `(H, M, σ)`, defined as the least `N : ℕ` for which
`⊤ : SimpleGraph (Fin N)` is ordered zero-sum Ramsey for `(H, M, σ)`. -/
noncomputable def orderedZeroSumRamseyNumber {W : Type*} (H : SimpleGraph W) (M : Type*)
    [Monoid M] [Fintype H.edgeSet] (σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet) : ℕ :=
  sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsOrderedZeroSumRamsey H M σ}

/-- Definitional expansion of `SimpleGraph.orderedZeroSumRamseyNumber`. -/
theorem orderedZeroSumRamseyNumber_def {W : Type*} (H : SimpleGraph W) (M : Type*)
    [Monoid M] [Fintype H.edgeSet] (σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet) :
    orderedZeroSumRamseyNumber H M σ =
      sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsOrderedZeroSumRamsey H M σ} := by rfl

/-- Upward monotonicity of `SimpleGraph.IsOrderedZeroSumRamsey` under `G ⊑ G'`. -/
theorem IsContained.isOrderedZeroSumRamsey {V V' W M : Type*} [Monoid M] {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : SimpleGraph W} [Fintype H.edgeSet]
    {σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet} (h : G ⊑ G')
    (hR : G.IsOrderedZeroSumRamsey H M σ) : G'.IsOrderedZeroSumRamsey H M σ := by
  obtain ⟨g⟩ := h; rw [isOrderedZeroSumRamsey_iff] at hR ⊢; intro C
  obtain ⟨f, hf⟩ := hR (C.pullback g.toHom)
  refine ⟨g.comp f, ?_⟩
  have heq : (fun i ↦ C ((g.comp f).mapEdgeSet (σ i))) =
      fun i ↦ (C.pullback g.toHom) (f.mapEdgeSet (σ i)) :=
    funext fun i ↦ by
      simp only [EdgeLabeling.pullback_apply]; congr 1; ext : 1
      simp [Copy.mapEdgeSet, Hom.mapEdgeSet, Sym2.map_map]
  rwa [heq]

/-- Pulling back `SimpleGraph.IsOrderedZeroSumRamsey` along an injective monoid hom. -/
theorem IsOrderedZeroSumRamsey.of_monoidHom_injective {V W M N : Type*} [Monoid M] [Monoid N]
    {G : SimpleGraph V} {H : SimpleGraph W} [Fintype H.edgeSet]
    {σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet} (φ : M →* N) (hφ : Function.Injective φ)
    (hR : G.IsOrderedZeroSumRamsey H N σ) : G.IsOrderedZeroSumRamsey H M σ := by
  rw [isOrderedZeroSumRamsey_iff] at hR ⊢; intro C; obtain ⟨f, hf⟩ := hR (C.compRight φ)
  exact ⟨f, hφ (by rw [map_one, φ.map_list_prod, List.map_ofFn]; exact hf)⟩

/-- Over `Multiplicative M` for an additive commutative monoid `M`, ordered zero-sum Ramsey on
`⊤ : SimpleGraph V` agrees with `SimpleGraph.IsZeroSumRamsey` independently of `σ`. -/
theorem isOrderedZeroSumRamsey_top_multiplicative_iff {V W M : Type*} [AddCommMonoid M]
    {H : SimpleGraph W} [Fintype H.edgeSet] (σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet) :
    (⊤ : SimpleGraph V).IsOrderedZeroSumRamsey H (Multiplicative M) σ ↔ H.IsZeroSumRamsey V M := by
  rw [isOrderedZeroSumRamsey_iff, isZeroSumRamsey_iff_exists_copy_edgeSum]
  have hprod (C : TopEdgeLabeling V (Multiplicative M)) (f : Copy H (⊤ : SimpleGraph V)) :
      Multiplicative.toAdd (List.ofFn fun i ↦ C (f.mapEdgeSet (σ i))).prod =
        f.edgeSum (C.compRight Multiplicative.toAdd) := by
    rw [Fin.prod_ofFn, toAdd_prod, Copy.edgeSum_eq_sum]
    simpa [EdgeLabeling.compRight_apply] using
      Fintype.sum_equiv σ (fun i ↦ Multiplicative.toAdd (C (f.mapEdgeSet (σ i))))
        (fun e ↦ Multiplicative.toAdd (C (f.mapEdgeSet e))) (fun _ ↦ rfl)
  refine ⟨fun h C ↦ ?_, fun h C ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h (C.compRight Multiplicative.ofAdd)
    have h0 := congrArg Multiplicative.toAdd hf; rw [hprod, toAdd_one] at h0
    exact ⟨f, (show (C.compRight Multiplicative.ofAdd).compRight Multiplicative.toAdd = C from
      by ext e; rfl) ▸ h0⟩
  · obtain ⟨f, hf⟩ := h (C.compRight Multiplicative.toAdd)
    exact ⟨f, Multiplicative.toAdd.injective (by rw [hprod, toAdd_one]; exact hf)⟩

/-- Equality of ordered and abelian zero-sum Ramsey numbers over `Multiplicative M`. -/
theorem orderedZeroSumRamseyNumber_multiplicative_eq {W M : Type*} [AddCommMonoid M]
    (H : SimpleGraph W) [Fintype H.edgeSet] (σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet) :
    orderedZeroSumRamseyNumber H (Multiplicative M) σ = H.zeroSumRamseyNumber M := by
  simp only [orderedZeroSumRamseyNumber_def, zeroSumRamseyNumber_def]
  congr 1; ext N; exact isOrderedZeroSumRamsey_top_multiplicative_iff σ

/-- Monochromatic edge-Ramsey implies ordered zero-sum Ramsey when `m ^ |E(H)| = 1` for all
`m : M`. -/
theorem isOrderedZeroSumRamsey_of_isEdgeRamsey_of_pow_eq_one {V W M : Type*} [Monoid M]
    {G : SimpleGraph V} {H : SimpleGraph W} [Fintype H.edgeSet]
    (σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet)
    (hR : G.IsEdgeRamsey (fun _ : M ↦ H)) (hm : ∀ m : M, m ^ Fintype.card H.edgeSet = 1) :
    G.IsOrderedZeroSumRamsey H M σ := by
  rw [isOrderedZeroSumRamsey_iff]; intro C; obtain ⟨m, ⟨f⟩⟩ := isEdgeRamsey_iff.mp hR C
  let g : Copy H G := (Copy.ofLE _ _ (EdgeLabeling.labelGraph_le C)).comp f
  refine ⟨g, ?_⟩
  have hconst : ∀ x ∈ List.ofFn fun i ↦ C (g.mapEdgeSet (σ i)), x = m := by
    intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨i, rfl⟩ := hx
    rcases σ i with ⟨e, he⟩; induction e using Sym2.inductionOn with
    | mk u v => exact ((EdgeLabeling.labelGraph_adj (f u) (f v)).mp (f.toHom.map_adj he)).2
  rw [List.prod_eq_pow_length _ m hconst, List.length_ofFn, hm m]

private lemma pow_eq_one_of_dvd_card {M : Type*} [Group M] {n : ℕ}
    (hdvd : Nat.card M ∣ n) (m : M) : m ^ n = 1 := by
  obtain ⟨k, hk⟩ := hdvd; rw [hk, mul_comm, pow_mul, pow_card_eq_one']

/-- Existence of a finite complete ordered zero-sum Ramsey host graph under `|M| ∣ |E(H)|`. -/
theorem exists_top_isOrderedZeroSumRamsey_of_dvd_card {W M : Type*} [Group M] [Finite M]
    [Finite W] (H : SimpleGraph W) [Fintype H.edgeSet]
    (σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet) (hdvd : Nat.card M ∣ Fintype.card H.edgeSet) :
    ∃ N : ℕ, (⊤ : SimpleGraph (Fin N)).IsOrderedZeroSumRamsey H M σ :=
  let ⟨N, hN⟩ := exists_top_isEdgeRamsey (fun _ : M ↦ H)
  ⟨N, isOrderedZeroSumRamsey_of_isEdgeRamsey_of_pow_eq_one σ hN (pow_eq_one_of_dvd_card hdvd)⟩

/-- Attainment of `SimpleGraph.orderedZeroSumRamseyNumber` under `|M| ∣ |E(H)|`. -/
theorem isOrderedZeroSumRamsey_top_orderedZeroSumRamseyNumber {W M : Type*} [Group M] [Finite M]
    [Finite W] (H : SimpleGraph W) [Fintype H.edgeSet]
    (σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet) (hdvd : Nat.card M ∣ Fintype.card H.edgeSet) :
    (⊤ : SimpleGraph (Fin (orderedZeroSumRamseyNumber H M σ))).IsOrderedZeroSumRamsey H M σ :=
  Nat.sInf_mem (s := {K : ℕ | (⊤ : SimpleGraph (Fin K)).IsOrderedZeroSumRamsey H M σ})
    (exists_top_isOrderedZeroSumRamsey_of_dvd_card H σ hdvd)

/-- Threshold characterization of `orderedZeroSumRamseyNumber` under `|M| ∣ |E(H)|`. -/
theorem orderedZeroSumRamseyNumber_le_iff {W M : Type*} [Group M] [Finite M] [Finite W]
    {H : SimpleGraph W} [Fintype H.edgeSet] {σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet}
    (hdvd : Nat.card M ∣ Fintype.card H.edgeSet) {N : ℕ} :
    orderedZeroSumRamseyNumber H M σ ≤ N ↔ (⊤ : SimpleGraph (Fin N)).IsOrderedZeroSumRamsey H M σ :=
  ⟨fun hle ↦ (isContained_top_iff.mpr ⟨Fin.castLEEmb hle⟩).isOrderedZeroSumRamsey
    (isOrderedZeroSumRamsey_top_orderedZeroSumRamseyNumber H σ hdvd), fun hN ↦ Nat.sInf_le hN⟩

/-- Upper bound on ordered zero-sum Ramsey numbers via multicolor Ramsey numbers. -/
theorem orderedZeroSumRamseyNumber_le_edgeRamseyNumber {W M : Type*} [Group M] [Finite M]
    [Finite W] (H : SimpleGraph W) [Fintype H.edgeSet]
    (σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet) (hdvd : Nat.card M ∣ Fintype.card H.edgeSet) :
    orderedZeroSumRamseyNumber H M σ ≤ edgeRamseyNumber (fun _ : M ↦ H) :=
  (orderedZeroSumRamseyNumber_le_iff hdvd).mpr
    (isOrderedZeroSumRamsey_of_isEdgeRamsey_of_pow_eq_one σ
      (isEdgeRamsey_top_edgeRamseyNumber (fun _ : M ↦ H)) (pow_eq_one_of_dvd_card hdvd))

/-- **Bounded-Degree Ordered Zero-Sum Ramsey Problem**: does every degree bound `Δ : ℕ` admit a
constant `C : ℕ` (uniform across all finite groups `M` and edge orderings `σ`) such that every
finite graph `H` on `W` with `H.maxDegree ≤ Δ` and `|M| ∣ |E(H)|` satisfies
`orderedZeroSumRamseyNumber H M σ ≤ C * |W|`? -/
def BoundedDegreeOrderedZeroSumProblem : Prop :=
  ∀ Δ : ℕ, ∃ C : ℕ, ∀ {W : Type u} {M : Type v} [Fintype W] [Group M] [Finite M]
    (H : SimpleGraph W) [DecidableRel H.Adj] [Fintype H.edgeSet]
    (σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet), H.maxDegree ≤ Δ →
      Nat.card M ∣ Fintype.card H.edgeSet → orderedZeroSumRamseyNumber H M σ ≤ C * Fintype.card W

/-- Definitional expansion of `SimpleGraph.BoundedDegreeOrderedZeroSumProblem`. -/
theorem boundedDegreeOrderedZeroSumProblem_def :
    BoundedDegreeOrderedZeroSumProblem.{u, v} =
      (∀ Δ : ℕ, ∃ C : ℕ, ∀ {W : Type u} {M : Type v} [Fintype W] [Group M] [Finite M]
        (H : SimpleGraph W) [DecidableRel H.Adj] [Fintype H.edgeSet]
        (σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet), H.maxDegree ≤ Δ →
          Nat.card M ∣ Fintype.card H.edgeSet →
            orderedZeroSumRamseyNumber H M σ ≤ C * Fintype.card W) := by rfl

@[simp, grind =]
theorem boundedDegreeOrderedZeroSumProblem_iff :
    BoundedDegreeOrderedZeroSumProblem.{u, v} ↔
      ∀ Δ : ℕ, ∃ C : ℕ, ∀ {W : Type u} {M : Type v} [Fintype W] [Group M] [Finite M]
        (H : SimpleGraph W) [DecidableRel H.Adj] [Fintype H.edgeSet]
        (σ : Fin (Fintype.card H.edgeSet) ≃ H.edgeSet), H.maxDegree ≤ Δ →
          Nat.card M ∣ Fintype.card H.edgeSet →
            orderedZeroSumRamseyNumber H M σ ≤ C * Fintype.card W := by rfl

end OpenConjecturesAndOrdered

end SimpleGraph
