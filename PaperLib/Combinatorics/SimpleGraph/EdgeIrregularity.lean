module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Edge-Irregular Vertex Labelings and Edge Irregularity Strength

Theory of edge weights induced by vertex labelings, vertex $k$-labelings, edge-irregular
$k$-labelings, and the edge irregularity strength $\mathrm{es}(G)$ introduced by Ahmad,
Al-Mushayt, and Bača (*Appl. Math. Comput.* 243, 2014, pp. 608–610) on canonical Mathlib
`SimpleGraph` carriers under standard Lean axioms.

## Main declarations

- **Induced edge weights**: `SimpleGraph.edgeWeight`, `SimpleGraph.edgeWeight_def`,
  `SimpleGraph.edgeWeight_mk`, `SimpleGraph.edgeWeight_comp`, `SimpleGraph.edgeWeight_zero`,
  `SimpleGraph.edgeWeight_add`, `SimpleGraph.edgeWeight_const`, `SimpleGraph.two_le_edgeWeight`,
  `SimpleGraph.edgeWeight_le_two_mul`, `SimpleGraph.edgeWeight_mem_Icc`.
- **Vertex $k$-labelings**: `SimpleGraph.IsVertexLabeling`, `SimpleGraph.isVertexLabeling_def`,
  `SimpleGraph.isVertexLabeling_iff`, `SimpleGraph.isVertexLabeling_iff_of_nonempty`,
  `SimpleGraph.IsVertexLabeling.one_le_bound`, `SimpleGraph.IsVertexLabeling.one_le`,
  `SimpleGraph.IsVertexLabeling.le`, `SimpleGraph.IsVertexLabeling.mono`.
- **Edge-irregular $k$-labelings**: `SimpleGraph.IsEdgeIrregularLabeling`,
  `SimpleGraph.isEdgeIrregularLabeling_def`, `SimpleGraph.isEdgeIrregularLabeling_iff`,
  `SimpleGraph.isEdgeIrregularLabeling_iff_of_nonempty`,
  `SimpleGraph.IsEdgeIrregularLabeling.isVertexLabeling`,
  `SimpleGraph.IsEdgeIrregularLabeling.injOn_edgeWeight`,
  `SimpleGraph.IsEdgeIrregularLabeling.edgeWeight_ne`,
  `SimpleGraph.IsEdgeIrregularLabeling.mono`, `SimpleGraph.IsEdgeIrregularLabeling.anti_graph`,
  `SimpleGraph.IsEdgeIrregularLabeling.injOn_neighborSet`,
  `SimpleGraph.Iso.isEdgeIrregularLabeling_iff`.
- **Edge-irregular $k$-labelability & finite existence**: `SimpleGraph.EdgeIrregularLabelable`,
  `SimpleGraph.edgeIrregularLabelable_def`, `SimpleGraph.edgeIrregularLabelable_iff`,
  `SimpleGraph.EdgeIrregularLabelable.mono`, `SimpleGraph.EdgeIrregularLabelable.anti_graph`,
  `SimpleGraph.not_edgeIrregularLabelable_zero`, `SimpleGraph.Iso.edgeIrregularLabelable_iff`,
  `SimpleGraph.edgeIrregularLabelable_two_pow`.
- **Edge irregularity strength $\mathrm{es}(G)$**: `SimpleGraph.edgeIrregularityStrength`,
  `SimpleGraph.edgeIrregularityStrength_def`, `SimpleGraph.edgeIrregularityStrength_spec`,
  `SimpleGraph.exists_isEdgeIrregularLabeling_edgeIrregularityStrength`,
  `SimpleGraph.edgeIrregularityStrength_le`, `SimpleGraph.edgeIrregularityStrength_le_iff`,
  `SimpleGraph.le_edgeIrregularityStrength_iff`, `SimpleGraph.edgeIrregularityStrength_eq_iff`,
  `SimpleGraph.one_le_edgeIrregularityStrength`, `SimpleGraph.edgeIrregularityStrength_mono`,
  `SimpleGraph.Iso.edgeIrregularityStrength_eq`.
- **Ahmad–Al-Mushayt–Bača lower bound & tightness**: `SimpleGraph.ceil_add_one_div_two_rat`,
  `SimpleGraph.ceil_add_one_div_two_real`, `SimpleGraph.degree_le_of_isEdgeIrregularLabeling`,
  `SimpleGraph.maxDegree_le_edgeIrregularityStrength`,
  `SimpleGraph.ceil_card_edgeFinset_add_one_div_two_le_edgeIrregularityStrength`,
  `SimpleGraph.max_ceil_card_edgeFinset_maxDegree_le_edgeIrregularityStrength`,
  `SimpleGraph.max_ceil_real_card_edgeFinset_maxDegree_le_edgeIrregularityStrength`,
  `SimpleGraph.edgeIrregularityStrength_eq_of_le_max`.
- **Exact values & strict-inequality witness**: `SimpleGraph.edgeIrregularityStrength_bot`,
  `SimpleGraph.edgeIrregularityStrength_starGraph`,
  `SimpleGraph.edgeIrregularityStrength_pathGraph`,
  `SimpleGraph.IsTree.edgeIrregularityStrength_of_degree_le_two`,
  `SimpleGraph.edgeIrregularityStrength_top_fin_three`,
  `SimpleGraph.edgeIrregularityStrength_top_fin_four`,
  `SimpleGraph.lt_edgeIrregularityStrength_top_fin_four`.

## References

* Umme Salma, H. M. Nagesh, Narahari N, *On edge irregularity strength of cycle-star graphs*,
  arXiv:2405.12263 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Induced Edge Weights -/

/-- The edge weight $w_\varphi(\{u, v\}) = \varphi(u) + \varphi(v)$ induced on an unordered pair
`e : Sym2 V` by a vertex labeling `φ : V → M` into an additive commutative monoid. -/
@[expose]
def edgeWeight {V M : Type*} [AddCommMonoid M] (φ : V → M) (e : Sym2 V) : M :=
  Sym2.lift ⟨fun u v ↦ φ u + φ v, fun u v ↦ add_comm (φ u) (φ v)⟩ e

lemma edgeWeight_def {V M : Type*} [AddCommMonoid M] (φ : V → M) (e : Sym2 V) :
    edgeWeight φ e = Sym2.lift ⟨fun u v ↦ φ u + φ v, fun u v ↦ add_comm (φ u) (φ v)⟩ e := rfl

@[simp, grind =]
lemma edgeWeight_mk {V M : Type*} [AddCommMonoid M] (φ : V → M) (u v : V) :
    edgeWeight φ s(u, v) = φ u + φ v := rfl

/-- Pulling back a vertex labeling along `f : V → W` evaluates `edgeWeight` on the mapped
unordered pair `e.map f`. -/
theorem edgeWeight_comp {V W M : Type*} [AddCommMonoid M] (ψ : W → M) (f : V → W) (e : Sym2 V) :
    edgeWeight (ψ ∘ f) e = edgeWeight ψ (e.map f) := by
  induction e using Sym2.ind with
  | _ u v => rfl

/-- The identically zero vertex labeling induces zero weight on every unordered pair. -/
@[simp]
theorem edgeWeight_zero {V M : Type*} [AddCommMonoid M] (e : Sym2 V) :
    edgeWeight (0 : V → M) e = 0 := by
  induction e using Sym2.ind with
  | _ u v => simp

/-- `SimpleGraph.edgeWeight` is additive in the vertex labeling. -/
theorem edgeWeight_add {V M : Type*} [AddCommMonoid M] (φ ψ : V → M) (e : Sym2 V) :
    edgeWeight (φ + ψ) e = edgeWeight φ e + edgeWeight ψ e := by
  induction e using Sym2.ind with
  | _ u v => simp [add_add_add_comm]

/-- A constant vertex labeling `v ↦ c` induces constant edge weight `2 • c`. -/
theorem edgeWeight_const {V M : Type*} [AddCommMonoid M] (c : M) (e : Sym2 V) :
    edgeWeight (fun _ ↦ c) e = 2 • c := by
  induction e using Sym2.ind with
  | _ u v => simp [two_nsmul]

/-- If every vertex receives label at least `1`, every unordered pair has edge weight at least
`2`. -/
theorem two_le_edgeWeight {V : Type*} {φ : V → ℕ} (h : ∀ v, 1 ≤ φ v) (e : Sym2 V) :
    2 ≤ edgeWeight φ e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hu := h u
    have hv := h v
    simp only [edgeWeight_mk]
    omega

/-- If every vertex receives label at most `k`, every unordered pair has edge weight at most
`2 * k`. -/
theorem edgeWeight_le_two_mul {V : Type*} {φ : V → ℕ} {k : ℕ} (h : ∀ v, φ v ≤ k) (e : Sym2 V) :
    edgeWeight φ e ≤ 2 * k := by
  induction e using Sym2.ind with
  | _ u v =>
    have hu := h u
    have hv := h v
    simp only [edgeWeight_mk]
    omega

/-- If every vertex label lies in `[1, k]`, then every induced edge weight lies in `[2, 2 * k]`. -/
theorem edgeWeight_mem_Icc {V : Type*} {φ : V → ℕ} {k : ℕ} (h₁ : ∀ v, 1 ≤ φ v)
    (h₂ : ∀ v, φ v ≤ k) (e : Sym2 V) :
    edgeWeight φ e ∈ Set.Icc 2 (2 * k) :=
  ⟨two_le_edgeWeight h₁ e, edgeWeight_le_two_mul h₂ e⟩

/-! ### 2. Vertex `k`-Labelings -/

/-- A *vertex `k`-labeling* on `V` is a map `φ : V → ℕ` with `1 ≤ k` and `1 ≤ φ v ≤ k` for every
vertex `v : V`. Including `1 ≤ k` ensures uniform positive bounds even when `V` is empty. -/
@[expose]
def IsVertexLabeling {V : Type*} (k : ℕ) (φ : V → ℕ) : Prop :=
  1 ≤ k ∧ ∀ v, 1 ≤ φ v ∧ φ v ≤ k

lemma isVertexLabeling_def {V : Type*} (k : ℕ) (φ : V → ℕ) :
    IsVertexLabeling k φ = (1 ≤ k ∧ ∀ v, 1 ≤ φ v ∧ φ v ≤ k) := rfl

lemma isVertexLabeling_iff {V : Type*} {k : ℕ} {φ : V → ℕ} :
    IsVertexLabeling k φ ↔ 1 ≤ k ∧ ∀ v, 1 ≤ φ v ∧ φ v ≤ k := Iff.rfl

/-- On a nonempty vertex type `V`, `1 ≤ k` is automatic from `∀ v, 1 ≤ φ v ∧ φ v ≤ k`. -/
theorem isVertexLabeling_iff_of_nonempty {V : Type*} [Nonempty V] {k : ℕ} {φ : V → ℕ} :
    IsVertexLabeling k φ ↔ ∀ v, 1 ≤ φ v ∧ φ v ≤ k := by
  rw [isVertexLabeling_iff, and_iff_right_iff_imp]
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  exact (h v).1.trans (h v).2

/-- Every vertex `k`-labeling has bound `1 ≤ k`. -/
lemma IsVertexLabeling.one_le_bound {V : Type*} {k : ℕ} {φ : V → ℕ} (h : IsVertexLabeling k φ) :
    1 ≤ k := h.1

/-- Every vertex under a vertex `k`-labeling has label at least `1`. -/
lemma IsVertexLabeling.one_le {V : Type*} {k : ℕ} {φ : V → ℕ} (h : IsVertexLabeling k φ)
    (v : V) : 1 ≤ φ v := (h.2 v).1

/-- Every vertex under a vertex `k`-labeling has label at most `k`. -/
lemma IsVertexLabeling.le {V : Type*} {k : ℕ} {φ : V → ℕ} (h : IsVertexLabeling k φ)
    (v : V) : φ v ≤ k := (h.2 v).2

/-- Monotonicity of `SimpleGraph.IsVertexLabeling` in the upper bound `k`. -/
theorem IsVertexLabeling.mono {V : Type*} {k l : ℕ} {φ : V → ℕ} (h : IsVertexLabeling k φ)
    (hkl : k ≤ l) : IsVertexLabeling l φ :=
  ⟨h.1.trans hkl, fun v ↦ ⟨(h.2 v).1, (h.2 v).2.trans hkl⟩⟩

/-! ### 3. Edge-Irregular `k`-Labelings -/

/-- An *edge-irregular `k`-labeling* of a simple graph `G` (Ahmad, Al-Mushayt, and Bača, 2014) is
a vertex `k`-labeling `φ : V → ℕ` whose induced edge-weight map `edgeWeight φ` is injective on
`G.edgeSet`. -/
@[expose]
def IsEdgeIrregularLabeling {V : Type*} (G : SimpleGraph V) (k : ℕ) (φ : V → ℕ) : Prop :=
  IsVertexLabeling k φ ∧ Set.InjOn (edgeWeight φ) G.edgeSet

lemma isEdgeIrregularLabeling_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (φ : V → ℕ) :
    G.IsEdgeIrregularLabeling k φ =
      (IsVertexLabeling k φ ∧ Set.InjOn (edgeWeight φ) G.edgeSet) := rfl

lemma isEdgeIrregularLabeling_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {φ : V → ℕ} :
    G.IsEdgeIrregularLabeling k φ ↔
      IsVertexLabeling k φ ∧ Set.InjOn (edgeWeight φ) G.edgeSet := Iff.rfl

/-- Characterization of `SimpleGraph.IsEdgeIrregularLabeling` on a nonempty vertex type, omitting
the redundant `1 ≤ k` conjunct. -/
theorem isEdgeIrregularLabeling_iff_of_nonempty {V : Type*} [Nonempty V] {G : SimpleGraph V}
    {k : ℕ} {φ : V → ℕ} :
    G.IsEdgeIrregularLabeling k φ ↔
      (∀ v, 1 ≤ φ v ∧ φ v ≤ k) ∧ Set.InjOn (edgeWeight φ) G.edgeSet := by
  rw [isEdgeIrregularLabeling_iff, isVertexLabeling_iff_of_nonempty]

/-- An edge-irregular `k`-labeling is a vertex `k`-labeling. -/
lemma IsEdgeIrregularLabeling.isVertexLabeling {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {φ : V → ℕ} (h : G.IsEdgeIrregularLabeling k φ) :
    IsVertexLabeling k φ := h.1

/-- An edge-irregular `k`-labeling induces injective edge weights on `G.edgeSet`. -/
lemma IsEdgeIrregularLabeling.injOn_edgeWeight {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {φ : V → ℕ} (h : G.IsEdgeIrregularLabeling k φ) :
    Set.InjOn (edgeWeight φ) G.edgeSet := h.2

/-- Distinct edges of `G` receive distinct weights under an edge-irregular `k`-labeling. -/
theorem IsEdgeIrregularLabeling.edgeWeight_ne {V : Type*} {G : SimpleGraph V} {k : ℕ} {φ : V → ℕ}
    (h : G.IsEdgeIrregularLabeling k φ) {e₁ e₂ : Sym2 V} (he₁ : e₁ ∈ G.edgeSet)
    (he₂ : e₂ ∈ G.edgeSet) (hne : e₁ ≠ e₂) :
    edgeWeight φ e₁ ≠ edgeWeight φ e₂ :=
  fun heq ↦ hne (h.2 he₁ he₂ heq)

/-- Monotonicity of `SimpleGraph.IsEdgeIrregularLabeling` in the label bound `k`. -/
theorem IsEdgeIrregularLabeling.mono {V : Type*} {G : SimpleGraph V} {k l : ℕ} {φ : V → ℕ}
    (h : G.IsEdgeIrregularLabeling k φ) (hkl : k ≤ l) :
    G.IsEdgeIrregularLabeling l φ :=
  ⟨h.1.mono hkl, h.2⟩

/-- Anti-monotonicity of `SimpleGraph.IsEdgeIrregularLabeling` with respect to spanning subgraphs
`G₁ ≤ G₂`. -/
theorem IsEdgeIrregularLabeling.anti_graph {V : Type*} {G₁ G₂ : SimpleGraph V} {k : ℕ}
    {φ : V → ℕ} (h : G₂.IsEdgeIrregularLabeling k φ) (hle : G₁ ≤ G₂) :
    G₁.IsEdgeIrregularLabeling k φ :=
  ⟨h.1, h.2.mono (edgeSet_mono hle)⟩

/-- Every edge-irregular `k`-labeling of `G` restricts injectively to the open neighborhood
`G.neighborSet u` of every vertex `u`. -/
theorem IsEdgeIrregularLabeling.injOn_neighborSet {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {φ : V → ℕ} (h : G.IsEdgeIrregularLabeling k φ) (u : V) :
    Set.InjOn φ (G.neighborSet u) := by
  intro v₁ hv₁ v₂ hv₂ hφ
  have heq : s(u, v₁) = s(u, v₂) := h.injOn_edgeWeight
    (G.mem_edgeSet.mpr hv₁) (G.mem_edgeSet.mpr hv₂) (by simp [hφ])
  rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact False.elim (G.ne_of_adj hv₁ rfl)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsEdgeIrregularLabeling`. -/
theorem Iso.isEdgeIrregularLabeling_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {ψ : W → ℕ} :
    G.IsEdgeIrregularLabeling k (ψ ∘ e) ↔ H.IsEdgeIrregularLabeling k ψ := by
  rw [SimpleGraph.isEdgeIrregularLabeling_iff, SimpleGraph.isEdgeIrregularLabeling_iff]
  refine and_congr ?_ ?_
  · rw [isVertexLabeling_iff, isVertexLabeling_iff]
    exact and_congr_right' ⟨fun h w ↦ by simpa using h (e.symm w), fun h v ↦ h (e v)⟩
  · refine ⟨fun hG e₁ he₁ e₂ he₂ heq ↦ ?_, fun hH e₁ he₁ e₂ he₂ heq ↦ ?_⟩
    · induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have hmap₁ : s(e.symm u₁, e.symm v₁) ∈ G.edgeSet :=
            G.mem_edgeSet.mpr (e.symm.map_adj_iff.mpr (H.mem_edgeSet.mp he₁))
          have hmap₂ : s(e.symm u₂, e.symm v₂) ∈ G.edgeSet :=
            G.mem_edgeSet.mpr (e.symm.map_adj_iff.mpr (H.mem_edgeSet.mp he₂))
          have hweq : edgeWeight (ψ ∘ e) s(e.symm u₁, e.symm v₁) =
              edgeWeight (ψ ∘ e) s(e.symm u₂, e.symm v₂) := by
            simpa using heq
          rcases Sym2.eq_iff.mp (hG hmap₁ hmap₂ hweq) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨e.symm.injective h₁, e.symm.injective h₂⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨e.symm.injective h₁, e.symm.injective h₂⟩)
    · induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have hmap₁ : s(e u₁, e v₁) ∈ H.edgeSet :=
            H.mem_edgeSet.mpr (e.map_adj_iff.mpr (G.mem_edgeSet.mp he₁))
          have hmap₂ : s(e u₂, e v₂) ∈ H.edgeSet :=
            H.mem_edgeSet.mpr (e.map_adj_iff.mpr (G.mem_edgeSet.mp he₂))
          have hweq : edgeWeight ψ s(e u₁, e v₁) = edgeWeight ψ s(e u₂, e v₂) := by
            simpa using heq
          rcases Sym2.eq_iff.mp (hH hmap₁ hmap₂ hweq) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨e.injective h₁, e.injective h₂⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨e.injective h₁, e.injective h₂⟩)

/-! ### 4. Edge-Irregular `k`-Labelability and Binary-Power Existence -/

/-- A simple graph `G` is *edge-irregularly `k`-labelable* if it admits an edge-irregular
`k`-labeling. -/
@[expose]
def EdgeIrregularLabelable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ φ : V → ℕ, G.IsEdgeIrregularLabeling k φ

lemma edgeIrregularLabelable_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    G.EdgeIrregularLabelable k = ∃ φ : V → ℕ, G.IsEdgeIrregularLabeling k φ := rfl

lemma edgeIrregularLabelable_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    G.EdgeIrregularLabelable k ↔ ∃ φ : V → ℕ, G.IsEdgeIrregularLabeling k φ := Iff.rfl

/-- Monotonicity of `SimpleGraph.EdgeIrregularLabelable` in `k`. -/
theorem EdgeIrregularLabelable.mono {V : Type*} {G : SimpleGraph V} {k l : ℕ}
    (hk : G.EdgeIrregularLabelable k) (hkl : k ≤ l) :
    G.EdgeIrregularLabelable l :=
  let ⟨φ, hφ⟩ := hk; ⟨φ, hφ.mono hkl⟩

/-- Anti-monotonicity of `SimpleGraph.EdgeIrregularLabelable` under spanning subgraph inclusion
`G₁ ≤ G₂`. -/
theorem EdgeIrregularLabelable.anti_graph {V : Type*} {G₁ G₂ : SimpleGraph V} {k : ℕ}
    (h : G₂.EdgeIrregularLabelable k) (hle : G₁ ≤ G₂) :
    G₁.EdgeIrregularLabelable k :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ.anti_graph hle⟩

/-- No simple graph is edge-irregularly `0`-labelable. -/
theorem not_edgeIrregularLabelable_zero {V : Type*} (G : SimpleGraph V) :
    ¬ G.EdgeIrregularLabelable 0 :=
  fun ⟨_, hφ⟩ ↦ by
    have := hφ.isVertexLabeling.one_le_bound
    omega

/-- Graph isomorphisms preserve and reflect `SimpleGraph.EdgeIrregularLabelable`. -/
theorem Iso.edgeIrregularLabelable_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} :
    G.EdgeIrregularLabelable k ↔ H.EdgeIrregularLabelable k := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ ∘ e.symm, e.isEdgeIrregularLabeling_iff.mp ?_⟩,
    fun ⟨ψ, hψ⟩ ↦ ⟨ψ ∘ e, e.isEdgeIrregularLabeling_iff.mpr hψ⟩⟩
  convert hφ using 1
  ext v
  simp

private lemma two_pow_add_two_pow_lt_succ {a b : ℕ} (hab : a < b) :
    2 ^ a + 2 ^ b < 2 ^ (b + 1) := by
  have hlt : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) hab
  rw [pow_succ]
  omega

private lemma two_pow_add_two_pow_inj_lt {a b c d : ℕ} (hab : a < b) (hcd : c < d)
    (heq : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  have hbd : b = d := by
    rcases lt_trichotomy b d with hlt | rfl | hgt
    · have h1 := two_pow_add_two_pow_lt_succ hab
      have h2 : 2 ^ (b + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hlt
      exact absurd heq (ne_of_lt ((h1.trans_le h2).trans_le (Nat.le_add_left _ _)))
    · rfl
    · have h1 := two_pow_add_two_pow_lt_succ hcd
      have h2 : 2 ^ (d + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hgt
      exact absurd heq.symm (ne_of_lt ((h1.trans_le h2).trans_le (Nat.le_add_left _ _)))
  subst hbd
  have hac : 2 ^ a = 2 ^ c := by omega
  exact ⟨Nat.pow_right_injective (by decide) hac, rfl⟩

private lemma two_pow_add_two_pow_sym2_eq {a b c d : ℕ} (hab : a ≠ b) (hcd : c ≠ d)
    (heq : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases lt_or_gt_of_ne hab with h₁ | h₁ <;> rcases lt_or_gt_of_ne hcd with h₂ | h₂
  · exact Or.inl (two_pow_add_two_pow_inj_lt h₁ h₂ heq)
  · obtain ⟨rfl, rfl⟩ := two_pow_add_two_pow_inj_lt h₁ h₂ (by omega)
    exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := two_pow_add_two_pow_inj_lt h₁ h₂ (by omega)
    exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := two_pow_add_two_pow_inj_lt h₁ h₂ (by omega)
    exact Or.inl ⟨rfl, rfl⟩

/-- Every simple graph on a finite vertex type `V` is edge-irregularly `2 ^ Nat.card V`-labelable
via distinct powers of two `v ↦ 2 ^ (equivFin V v)`. -/
theorem edgeIrregularLabelable_two_pow {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.EdgeIrregularLabelable (2 ^ Nat.card V) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  have he_inj : Function.Injective (fun v ↦ (e v).val) := Fin.val_injective.comp e.injective
  refine ⟨fun v ↦ 2 ^ (e v).val, ⟨Nat.one_le_two_pow, fun v ↦ ⟨Nat.one_le_two_pow,
    Nat.pow_le_pow_right (by decide) (e v).isLt.le⟩⟩, ?_⟩
  intro e₁ he₁ e₂ he₂ hweq
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have hne₁ : (e u₁).val ≠ (e v₁).val :=
        fun h ↦ G.ne_of_adj (G.mem_edgeSet.mp he₁) (he_inj h)
      have hne₂ : (e u₂).val ≠ (e v₂).val :=
        fun h ↦ G.ne_of_adj (G.mem_edgeSet.mp he₂) (he_inj h)
      simp only [edgeWeight_mk] at hweq
      rcases two_pow_add_two_pow_sym2_eq hne₁ hne₂ hweq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨he_inj h₁, he_inj h₂⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨he_inj h₁, he_inj h₂⟩)

/-! ### 5. Edge Irregularity Strength $\mathrm{es}(G)$ -/

/-- The *edge irregularity strength* $\mathrm{es}(G)$ of a simple graph `G` (Ahmad, Al-Mushayt,
and Bača, 2014): the greatest lower bound (attained as a minimum when `V` is finite) of positive
integers `k` for which `G` admits an edge-irregular `k`-labeling. -/
@[expose]
noncomputable def edgeIrregularityStrength {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.EdgeIrregularLabelable k}

lemma edgeIrregularityStrength_def {V : Type*} (G : SimpleGraph V) :
    G.edgeIrregularityStrength = sInf {k : ℕ | G.EdgeIrregularLabelable k} := rfl

/-- Every simple graph on a finite vertex type is edge-irregularly
`G.edgeIrregularityStrength`-labelable. -/
theorem edgeIrregularityStrength_spec {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.EdgeIrregularLabelable G.edgeIrregularityStrength :=
  Nat.sInf_mem (s := {k : ℕ | G.EdgeIrregularLabelable k})
    ⟨2 ^ Nat.card V, G.edgeIrregularLabelable_two_pow⟩

/-- Explicit existential witness: every simple graph on a finite vertex type admits an
edge-irregular `G.edgeIrregularityStrength`-labeling. -/
theorem exists_isEdgeIrregularLabeling_edgeIrregularityStrength {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ∃ φ : V → ℕ, G.IsEdgeIrregularLabeling G.edgeIrregularityStrength φ :=
  G.edgeIrregularityStrength_spec

/-- If `G` is edge-irregularly `k`-labelable, then `G.edgeIrregularityStrength ≤ k`. -/
theorem edgeIrregularityStrength_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : G.EdgeIrregularLabelable k) :
    G.edgeIrregularityStrength ≤ k :=
  Nat.sInf_le hk

/-- On a finite vertex type, `G.edgeIrregularityStrength ≤ k` if and only if `G` is
edge-irregularly `k`-labelable. -/
@[simp, grind =]
theorem edgeIrregularityStrength_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.edgeIrregularityStrength ≤ k ↔ G.EdgeIrregularLabelable k :=
  ⟨fun h ↦ G.edgeIrregularityStrength_spec.mono h, edgeIrregularityStrength_le⟩

/-- On a finite vertex type, `k ≤ G.edgeIrregularityStrength` if and only if `G` is not
edge-irregularly `l`-labelable for any `l < k`. -/
theorem le_edgeIrregularityStrength_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.edgeIrregularityStrength ↔ ∀ l < k, ¬ G.EdgeIrregularLabelable l :=
  ⟨fun hk _ hlt hl ↦ absurd (edgeIrregularityStrength_le hl) (not_le_of_gt (hlt.trans_le hk)),
    fun h ↦ not_lt.mp fun hlt ↦ h _ hlt G.edgeIrregularityStrength_spec⟩

/-- Characterization of `G.edgeIrregularityStrength = k` on a finite vertex type via
`k`-labelability and minimality. -/
theorem edgeIrregularityStrength_eq_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.edgeIrregularityStrength = k ↔
      G.EdgeIrregularLabelable k ∧ ∀ l < k, ¬ G.EdgeIrregularLabelable l := by
  rw [le_antisymm_iff, edgeIrregularityStrength_le_iff, le_edgeIrregularityStrength_iff]

/-- Every simple graph on a finite vertex type has `1 ≤ G.edgeIrregularityStrength`. -/
theorem one_le_edgeIrregularityStrength {V : Type*} [Finite V] (G : SimpleGraph V) :
    1 ≤ G.edgeIrregularityStrength :=
  le_edgeIrregularityStrength_iff.mpr fun l hl ↦ by
    obtain rfl : l = 0 := by omega
    exact G.not_edgeIrregularLabelable_zero

/-- Subgraph monotonicity: if `G₁ ≤ G₂` on a finite vertex type, then
`G₁.edgeIrregularityStrength ≤ G₂.edgeIrregularityStrength`. -/
theorem edgeIrregularityStrength_mono {V : Type*} [Finite V] {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) :
    G₁.edgeIrregularityStrength ≤ G₂.edgeIrregularityStrength :=
  edgeIrregularityStrength_le (G₂.edgeIrregularityStrength_spec.anti_graph hle)

/-- Graph isomorphisms preserve `SimpleGraph.edgeIrregularityStrength`. -/
theorem Iso.edgeIrregularityStrength_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.edgeIrregularityStrength = H.edgeIrregularityStrength := by
  simp only [edgeIrregularityStrength_def, e.edgeIrregularLabelable_iff]

/-! ### 6. Ceiling Arithmetic Helpers -/

/-- Rational ceiling identity `⌈((m : ℚ) + 1) / 2⌉₊ = (m + 2) / 2` for `m : ℕ`. -/
theorem ceil_add_one_div_two_rat (m : ℕ) : ⌈((m : ℚ) + 1) / 2⌉₊ = (m + 2) / 2 := by
  have hb : (m + 2) / 2 ≠ 0 := by omega
  rw [Nat.ceil_eq_iff hb]
  have h₁ : 2 * ((m + 2) / 2 - 1) < m + 1 := by omega
  have h₂ : m + 1 ≤ 2 * ((m + 2) / 2) := by omega
  have hq₁ : (2 : ℚ) * (((m + 2) / 2 - 1 : ℕ) : ℚ) < (m : ℚ) + 1 := by exact_mod_cast h₁
  have hq₂ : (m : ℚ) + 1 ≤ (2 : ℚ) * (((m + 2) / 2 : ℕ) : ℚ) := by exact_mod_cast h₂
  constructor <;> linarith

/-- Real ceiling identity `⌈((m : ℝ) + 1) / 2⌉₊ = (m + 2) / 2` for `m : ℕ`. -/
theorem ceil_add_one_div_two_real (m : ℕ) : ⌈((m : ℝ) + 1) / 2⌉₊ = (m + 2) / 2 := by
  have hb : (m + 2) / 2 ≠ 0 := by omega
  rw [Nat.ceil_eq_iff hb]
  have h₁ : 2 * ((m + 2) / 2 - 1) < m + 1 := by omega
  have h₂ : m + 1 ≤ 2 * ((m + 2) / 2) := by omega
  have hr₁ : (2 : ℝ) * (((m + 2) / 2 - 1 : ℕ) : ℝ) < (m : ℝ) + 1 := by exact_mod_cast h₁
  have hr₂ : (m : ℝ) + 1 ≤ (2 : ℝ) * (((m + 2) / 2 : ℕ) : ℝ) := by exact_mod_cast h₂
  constructor <;> linarith

/-! ### 7. Ahmad–Al-Mushayt–Bača Lower Bound and Tightness Criterion -/

/-- If `G` admits an edge-irregular `k`-labeling `φ`, every locally finite vertex `v` of `G` has
degree at most `k`. -/
theorem degree_le_of_isEdgeIrregularLabeling {V : Type*} {G : SimpleGraph V} {k : ℕ} {φ : V → ℕ}
    (hφ : G.IsEdgeIrregularLabeling k φ) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v ≤ k := by
  classical
  have hcard : #(G.neighborFinset v) ≤ #(Finset.Icc 1 k) :=
    Finset.card_le_card_of_injOn φ
      (fun w hw ↦ Finset.mem_Icc.mpr ⟨hφ.isVertexLabeling.one_le w, hφ.isVertexLabeling.le w⟩)
      (fun w₁ hw₁ w₂ hw₂ ↦ hφ.injOn_neighborSet v
        ((G.mem_neighborFinset v w₁).mp hw₁) ((G.mem_neighborFinset v w₂).mp hw₂))
  rw [← G.card_neighborFinset_eq_degree v]
  simpa using hcard

/-- Maximum-degree lower bound $\Delta(G) \le \mathrm{es}(G)$ on any finite simple graph `G`. -/
theorem maxDegree_le_edgeIrregularityStrength {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxDegree ≤ G.edgeIrregularityStrength := by
  obtain ⟨φ, hφ⟩ := G.exists_isEdgeIrregularLabeling_edgeIrregularityStrength
  exact G.maxDegree_le_of_forall_degree_le _ fun v ↦ degree_le_of_isEdgeIrregularLabeling hφ v

/-- Edge-count ceiling lower bound $\lceil (|E(G)| + 1) / 2 \rceil \le \mathrm{es}(G)$ on any
finite simple graph `G`, derived from injectivity of edge weights into `[2, 2 * es(G)]`. -/
theorem ceil_card_edgeFinset_add_one_div_two_le_edgeIrregularityStrength {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ⌈((#G.edgeFinset : ℚ) + 1) / 2⌉₊ ≤ G.edgeIrregularityStrength := by
  classical
  set k := G.edgeIrregularityStrength
  obtain ⟨φ, hφ⟩ := G.exists_isEdgeIrregularLabeling_edgeIrregularityStrength
  have hk : 1 ≤ k := hφ.isVertexLabeling.one_le_bound
  have hcard : #G.edgeFinset ≤ #(Finset.Icc 2 (2 * k)) :=
    Finset.card_le_card_of_injOn (edgeWeight φ)
      (fun e he ↦ Finset.mem_Icc.mpr
        (edgeWeight_mem_Icc hφ.isVertexLabeling.one_le hφ.isVertexLabeling.le e))
      (fun e₁ he₁ e₂ he₂ ↦
        hφ.injOn_edgeWeight (G.mem_edgeFinset.mp he₁) (G.mem_edgeFinset.mp he₂))
  rw [Nat.card_Icc] at hcard
  rw [ceil_add_one_div_two_rat]
  omega

/-- Fundamental lower bound of Ahmad, Al-Mushayt, and Bača (*Appl. Math. Comput.* 243, 2014):
$\max\{\lceil (|E(G)| + 1) / 2 \rceil, \Delta(G)\} \le \mathrm{es}(G)$ (rational ceiling
form). -/
theorem max_ceil_card_edgeFinset_maxDegree_le_edgeIrregularityStrength {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    max ⌈((#G.edgeFinset : ℚ) + 1) / 2⌉₊ G.maxDegree ≤ G.edgeIrregularityStrength :=
  max_le (ceil_card_edgeFinset_add_one_div_two_le_edgeIrregularityStrength G)
    (maxDegree_le_edgeIrregularityStrength G)

/-- Fundamental lower bound of Ahmad, Al-Mushayt, and Bača (*Appl. Math. Comput.* 243, 2014):
$\max\{\lceil (|E(G)| + 1) / 2 \rceil, \Delta(G)\} \le \mathrm{es}(G)$ (real ceiling form). -/
theorem max_ceil_real_card_edgeFinset_maxDegree_le_edgeIrregularityStrength {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    max ⌈((#G.edgeFinset : ℝ) + 1) / 2⌉₊ G.maxDegree ≤ G.edgeIrregularityStrength := by
  rw [ceil_add_one_div_two_real, ← ceil_add_one_div_two_rat]
  exact max_ceil_card_edgeFinset_maxDegree_le_edgeIrregularityStrength G

/-- Tightness criterion: if `G` is edge-irregularly `k`-labelable with
`k ≤ max ⌈((#G.edgeFinset : ℚ) + 1) / 2⌉₊ G.maxDegree`, then `G.edgeIrregularityStrength = k`. -/
theorem edgeIrregularityStrength_eq_of_le_max {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hle : k ≤ max ⌈((#G.edgeFinset : ℚ) + 1) / 2⌉₊ G.maxDegree)
    (hlab : G.EdgeIrregularLabelable k) :
    G.edgeIrregularityStrength = k :=
  le_antisymm (edgeIrregularityStrength_le hlab)
    (hle.trans (max_ceil_card_edgeFinset_maxDegree_le_edgeIrregularityStrength G))

/-! ### 8. Exact Values and Strict-Inequality Witness -/

/-- The edgeless graph `⊥` on any finite vertex type has edge irregularity strength `1`. -/
@[simp]
theorem edgeIrregularityStrength_bot {V : Type*} [Finite V] :
    (⊥ : SimpleGraph V).edgeIrregularityStrength = 1 :=
  le_antisymm
    (edgeIrregularityStrength_le ⟨fun _ ↦ 1, ⟨le_rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩, by simp⟩)
    (one_le_edgeIrregularityStrength ⊥)

private lemma exists_eq_mk_of_mem_edgeSet_starGraph {V : Type*} (r : V) {e : Sym2 V}
    (he : e ∈ (starGraph r).edgeSet) : ∃ u ≠ r, e = s(r, u) := by
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨hab, rfl | rfl⟩ := starGraph_adj.mp ((starGraph r).mem_edgeSet.mp he)
    · exact ⟨b, hab.symm, rfl⟩
    · exact ⟨a, hab, Sym2.eq_swap⟩

/-- Every star graph `starGraph r` on a finite vertex type `V` with `2 ≤ Fintype.card V` has edge
irregularity strength `Fintype.card V - 1`. -/
theorem edgeIrregularityStrength_starGraph {V : Type*} [Fintype V] (r : V)
    (h : 2 ≤ Fintype.card V) :
    (starGraph r).edgeIrregularityStrength = Fintype.card V - 1 := by
  classical
  have hlo : Fintype.card V - 1 ≤ (starGraph r).edgeIrregularityStrength := by
    calc
      Fintype.card V - 1 = (starGraph r).degree r := (degree_starGraph_center (r := r)).symm
      _ ≤ (starGraph r).maxDegree := (starGraph r).degree_le_maxDegree r
      _ ≤ (starGraph r).edgeIrregularityStrength :=
        maxDegree_le_edgeIrregularityStrength (starGraph r)
  refine le_antisymm (edgeIrregularityStrength_le ?_) hlo
  set m := Fintype.card V - 1
  let S : Finset V := Finset.univ.erase r
  have hScard : Fintype.card {v : V // v ∈ S} = m := by
    simp [S, m]
  let τ : {v : V // v ∈ S} ≃ Fin m := Fintype.equivFinOfCardEq hScard
  let φ : V → ℕ := fun v ↦ if hv : v ∈ S then (τ ⟨v, hv⟩).val + 1 else 1
  have hφr : φ r = 1 := by simp [φ, S]
  refine ⟨φ, ⟨by omega, fun v ↦ ?_⟩, ?_⟩
  · by_cases hv : v ∈ S
    · simp only [φ, hv, ↓reduceDIte]
      have := (τ ⟨v, hv⟩).isLt
      omega
    · simp only [φ, hv, ↓reduceDIte]
      omega
  · intro e₁ he₁ e₂ he₂ hweq
    obtain ⟨u₁, hu₁, rfl⟩ := exists_eq_mk_of_mem_edgeSet_starGraph r he₁
    obtain ⟨u₂, hu₂, rfl⟩ := exists_eq_mk_of_mem_edgeSet_starGraph r he₂
    have hu₁S : u₁ ∈ S := Finset.mem_erase.mpr ⟨hu₁, Finset.mem_univ u₁⟩
    have hu₂S : u₂ ∈ S := Finset.mem_erase.mpr ⟨hu₂, Finset.mem_univ u₂⟩
    have hφ₁ : φ u₁ = (τ ⟨u₁, hu₁S⟩).val + 1 := by simp [φ, hu₁S]
    have hφ₂ : φ u₂ = (τ ⟨u₂, hu₂S⟩).val + 1 := by simp [φ, hu₂S]
    simp only [edgeWeight_mk, hφr, hφ₁, hφ₂] at hweq
    have hτ : τ ⟨u₁, hu₁S⟩ = τ ⟨u₂, hu₂S⟩ := Fin.ext (by omega)
    have hu : u₁ = u₂ := congrArg Subtype.val (τ.injective hτ)
    rw [hu]

private lemma exists_succ_of_mem_edgeSet_pathGraph {n : ℕ} {e : Sym2 (Fin n)}
    (he : e ∈ (pathGraph n).edgeSet) : ∃ a b : Fin n, a.val + 1 = b.val ∧ e = s(a, b) := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases pathGraph_adj.mp ((pathGraph n).mem_edgeSet.mp he) with huv | hvu
    · exact ⟨u, v, huv, rfl⟩
    · exact ⟨v, u, hvu, Sym2.eq_swap⟩

/-- For every `n ≥ 2`, the path graph `pathGraph n` on `n` vertices has edge irregularity strength
`⌈(n : ℚ) / 2⌉₊`. -/
theorem edgeIrregularityStrength_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).edgeIrregularityStrength = ⌈(n : ℚ) / 2⌉₊ := by
  have htree : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  have hedges : #(pathGraph n).edgeFinset + 1 = n := by
    simpa using htree.card_edgeFinset
  have hceil_eq : ⌈((#(pathGraph n).edgeFinset : ℚ) + 1) / 2⌉₊ = ⌈(n : ℚ) / 2⌉₊ := by
    congr 2
    exact_mod_cast hedges
  have hlo : ⌈(n : ℚ) / 2⌉₊ ≤ (pathGraph n).edgeIrregularityStrength := by
    rw [← hceil_eq]
    exact ceil_card_edgeFinset_add_one_div_two_le_edgeIrregularityStrength (pathGraph n)
  have hk_val : ⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2 := by
    have hn1 : (n : ℚ) = ((n - 1 : ℕ) : ℚ) + 1 := by
      have : (n - 1) + 1 = n := by omega
      exact_mod_cast this.symm
    rw [hn1, ceil_add_one_div_two_rat]
    omega
  refine le_antisymm (edgeIrregularityStrength_le ?_) hlo
  rw [hk_val]
  refine ⟨fun i ↦ i.val / 2 + 1, ⟨by omega, fun i ↦ ?_⟩, ?_⟩
  · dsimp only
    have := i.isLt
    exact ⟨by omega, by omega⟩
  · intro e₁ he₁ e₂ he₂ hweq
    obtain ⟨a₁, b₁, hab₁, rfl⟩ := exists_succ_of_mem_edgeSet_pathGraph he₁
    obtain ⟨a₂, b₂, hab₂, rfl⟩ := exists_succ_of_mem_edgeSet_pathGraph he₂
    simp only [edgeWeight_mk] at hweq
    have ha : a₁.val = a₂.val := by omega
    have hb : b₁.val = b₂.val := by omega
    rw [Fin.ext ha, Fin.ext hb]

/-- Every finite tree `G` on `2 ≤ Fintype.card V` vertices of maximum degree at most `2` is
isomorphic to `pathGraph (Fintype.card V)` and therefore has edge irregularity strength
`⌈(Fintype.card V : ℚ) / 2⌉₊`. -/
theorem IsTree.edgeIrregularityStrength_of_degree_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (hdeg : ∀ x, G.degree x ≤ 2)
    (hcard : 2 ≤ Fintype.card V) :
    G.edgeIrregularityStrength = ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨e⟩ := hG.nonempty_iso_pathGraph_of_degree_le_two hdeg
  rw [e.edgeIrregularityStrength_eq, edgeIrregularityStrength_pathGraph hcard]

private lemma injective_of_isEdgeIrregularLabeling_top {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) {k : ℕ} {φ : V → ℕ}
    (hφ : (⊤ : SimpleGraph V).IsEdgeIrregularLabeling k φ) :
    Function.Injective φ := by
  classical
  intro u v huv
  by_contra hne
  have hlt : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_pair hne, Finset.card_univ]
    omega
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  exact hne (hφ.injOn_neighborSet w hw.1 hw.2 huv)

private lemma card_le_of_isEdgeIrregularLabeling_top {V : Type*} [Fintype V]
    (hV : 3 ≤ Fintype.card V) {k : ℕ} {φ : V → ℕ}
    (hφ : (⊤ : SimpleGraph V).IsEdgeIrregularLabeling k φ) :
    Fintype.card V ≤ k := by
  have hinj := injective_of_isEdgeIrregularLabeling_top hV hφ
  let g : V → Fin k := fun v ↦
    ⟨φ v - 1, by have := hφ.isVertexLabeling.one_le v; have := hφ.isVertexLabeling.le v; omega⟩
  have hginj : Function.Injective g := fun u v huv ↦ by
    have hval : φ u - 1 = φ v - 1 := congrArg Fin.val huv
    have := hφ.isVertexLabeling.one_le u
    have := hφ.isVertexLabeling.one_le v
    exact hinj (by omega)
  simpa using Fintype.card_le_of_injective g hginj

/-- The complete graph $K_3$ (`⊤ : SimpleGraph (Fin 3)`) has edge irregularity strength `3`. -/
theorem edgeIrregularityStrength_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).edgeIrregularityStrength = 3 := by
  have hlo : 3 ≤ (⊤ : SimpleGraph (Fin 3)).edgeIrregularityStrength := by
    obtain ⟨φ, hφ⟩ :=
      (⊤ : SimpleGraph (Fin 3)).exists_isEdgeIrregularLabeling_edgeIrregularityStrength
    simpa using card_le_of_isEdgeIrregularLabeling_top (by decide) hφ
  refine le_antisymm (edgeIrregularityStrength_le ⟨![1, 2, 3], ⟨by decide, fun i ↦ ?_⟩, ?_⟩) hlo
  · fin_cases i <;> decide
  · intro e₁ he₁ e₂ he₂ hweq
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have h₁ : u₁ ≠ v₁ := (⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp he₁
        have h₂ : u₂ ≠ v₂ := (⊤ : SimpleGraph (Fin 3)).mem_edgeSet.mp he₂
        fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;> simp_all

private lemma not_edgeIrregularLabelable_top_fin_four_four :
    ¬ (⊤ : SimpleGraph (Fin 4)).EdgeIrregularLabelable 4 := by
  rintro ⟨φ, hφ⟩
  have hinj := injective_of_isEdgeIrregularLabeling_top (by decide) hφ
  let g : Fin 4 → Fin 4 := fun i ↦
    ⟨φ i - 1, by have := hφ.isVertexLabeling.one_le i; have := hφ.isVertexLabeling.le i; omega⟩
  have hginj : Function.Injective g := fun u v huv ↦ by
    have hval : φ u - 1 = φ v - 1 := congrArg Fin.val huv
    have := hφ.isVertexLabeling.one_le u
    have := hφ.isVertexLabeling.one_le v
    exact hinj (by omega)
  have hgsurj : Function.Surjective g := Finite.surjective_of_injective hginj
  have hex : ∀ m : Fin 4, ∃ i : Fin 4, φ i = m.val + 1 := fun m ↦ by
    obtain ⟨i, hi⟩ := hgsurj m
    have hval : φ i - 1 = m.val := congrArg Fin.val hi
    have := hφ.isVertexLabeling.one_le i
    exact ⟨i, by omega⟩
  obtain ⟨a, ha⟩ := hex 0
  obtain ⟨b, hb⟩ := hex 1
  obtain ⟨c, hc⟩ := hex 2
  obtain ⟨d, hd⟩ := hex 3
  have had : a ≠ d := fun h ↦ by subst h; omega
  have hbc : b ≠ c := fun h ↦ by subst h; omega
  have hne : (s(a, d) : Sym2 (Fin 4)) ≠ s(b, c) := by
    rw [ne_eq, Sym2.eq_iff]
    rintro (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> omega
  exact hφ.edgeWeight_ne ((⊤ : SimpleGraph (Fin 4)).mem_edgeSet.mpr had)
    ((⊤ : SimpleGraph (Fin 4)).mem_edgeSet.mpr hbc) hne
    (by simp only [edgeWeight_mk, ha, hb, hc, hd]; rfl)

/-- The complete graph $K_4$ (`⊤ : SimpleGraph (Fin 4)`) has edge irregularity strength `5`. -/
theorem edgeIrregularityStrength_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).edgeIrregularityStrength = 5 := by
  have hlo : 5 ≤ (⊤ : SimpleGraph (Fin 4)).edgeIrregularityStrength :=
    le_edgeIrregularityStrength_iff.mpr fun l hl hlab ↦
      not_edgeIrregularLabelable_top_fin_four_four (hlab.mono (by omega))
  refine le_antisymm (edgeIrregularityStrength_le ⟨![1, 2, 3, 5], ⟨by decide, fun i ↦ ?_⟩, ?_⟩) hlo
  · fin_cases i <;> decide
  · intro e₁ he₁ e₂ he₂ hweq
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have h₁ : u₁ ≠ v₁ := (⊤ : SimpleGraph (Fin 4)).mem_edgeSet.mp he₁
        have h₂ : u₂ ≠ v₂ := (⊤ : SimpleGraph (Fin 4)).mem_edgeSet.mp he₂
        fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;> simp_all

/-- Strict-inequality witness: on $K_4$, the Ahmad–Al-Mushayt–Bača lower bound equals `4` and is
strictly smaller than `(⊤ : SimpleGraph (Fin 4)).edgeIrregularityStrength = 5`. -/
theorem lt_edgeIrregularityStrength_top_fin_four :
    max ⌈((#(⊤ : SimpleGraph (Fin 4)).edgeFinset : ℚ) + 1) / 2⌉₊
      (⊤ : SimpleGraph (Fin 4)).maxDegree <
      (⊤ : SimpleGraph (Fin 4)).edgeIrregularityStrength := by
  have hcard : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by
    rw [card_edgeFinset_top_eq_card_choose_two]
    decide
  have hdeg : (⊤ : SimpleGraph (Fin 4)).maxDegree = 3 := by
    rw [maxDegree_top]
    decide
  rw [hcard, ceil_add_one_div_two_rat, hdeg, edgeIrregularityStrength_top_fin_four]
  decide

end SimpleGraph
