/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Remoteness.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Sequential Sums of Simple Graphs: Metric, Remoteness, and Connectivity

This module develops the general sequential sum `SimpleGraph.seqSum` of a finite family of simple
graphs, the clique sequential sum `SimpleGraph.cliqueSeqSum`, list-based block specifications
(`SimpleGraph.repeatBlocks`, `SimpleGraph.cliqueListSeqSum`), exact shortest-path distances and
vertex transmissions, interior transmission extremality and strict remoteness drop upon edge
addition, sharp vertex- and edge-connectivity characterizations, distance-layer partition embedding
(`Connected.exists_iso_le_cliqueSeqSum_of_dist`), and concrete sharpness witnesses.

## Main declarations

- **General sequential sum (`SimpleGraph`)**: `seqSum`, `seqSum_def`, `seqSum_adj_mk_self`,
  `seqSum_adj_of_ne`, `seqSum_adj_mk_iff`, `instDecidableRelSeqSumAdj`, `seqSum_connected`,
  `card_edgeFinset_seqSum`.
- **Clique sequential sum and repeated block lists (`SimpleGraph`)**: `cliqueSeqSum`,
  `cliqueSeqSum_def`, `cliqueSeqSum_adj_iff`, `cliqueSeqSum_connected`,
  `cliqueSeqSum_eq_top_of_le_two`, `card_cliqueSeqSum_verts`, `card_edgeFinset_cliqueSeqSum`,
  `two_mul_card_edgeFinset_cliqueSeqSum`, `repeatBlocks`, `repeatBlocks_def`,
  `length_repeatBlocks`, `sum_repeatBlocks`, `cliqueListSeqSum`, `cliqueListSeqSum_def`,
  `cliqueListSeqSum_connected`, `card_cliqueListSeqSum_verts`, `card_edgeFinset_cliqueListSeqSum`.
- **Metric, transmission extremality, and edge-addition drop (`SimpleGraph`)**:
  `dist_cliqueSeqSum`, `transmission_cliqueSeqSum`, `transmission_cliqueSeqSum_lt_endpoint_max`,
  `fst_eq_zero_or_eq_sub_one_of_transmission_eq_maxTransmission`,
  `cliqueSeqSum_remoteness_lt_of_addEdge`.
- **Connectivity bounds and distance-layer embedding (`SimpleGraph`)**:
  `cliqueSeqSum_isVertexConnected_le`, `isVertexConnected_cliqueSeqSum`,
  `cliqueSeqSum_isEdgeConnected_le`, `isEdgeConnected_cliqueSeqSum`,
  `Connected.exists_iso_le_cliqueSeqSum_of_dist`.
- **Sharpness witnesses (`SimpleGraph`)**: `isVertexConnected_two_cliqueSeqSum_witness`,
  `isEdgeConnected_three_cliqueSeqSum_witness`, `cliqueSeqSum_remoteness_drop_witness`.

## References

* Peter Dankelmann, Sonwabile Mafunda, Sufiyan Mallu, *Remoteness of graphs with given size and
  connectivity constraints*, arXiv:2405.15058 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. General Sequential Sums -/

section SeqSum

variable {k : ℕ} {V : Fin k → Type*}

/-- The sequential sum `G_0 + G_1 + ⋯ + G_{k-1}` of a `Fin k`-indexed family of simple graphs:
within each block `i`, adjacency agrees with `G i`, and every vertex in block `i` is adjacent to
every vertex in block `i + 1`. -/
def seqSum (G : ∀ i, SimpleGraph (V i)) : SimpleGraph (Σ i, V i) where
  Adj u v :=
    (∃ i x y, u = ⟨i, x⟩ ∧ v = ⟨i, y⟩ ∧ (G i).Adj x y) ∨
      u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val
  symm := ⟨by
    rintro u v (⟨i, x, y, rfl, rfl, h⟩ | h | h)
    · exact Or.inl ⟨i, y, x, rfl, rfl, h.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨i, x, y, h1, h2, hadj⟩ | h | h
    · cases h1; exact hadj.ne (by simpa using h2)
    · omega
    · omega⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.seqSum`. -/
theorem seqSum_def (G : ∀ i, SimpleGraph (V i)) (u v : Σ i, V i) :
    (seqSum G).Adj u v ↔ (∃ i x y, u = ⟨i, x⟩ ∧ v = ⟨i, y⟩ ∧ (G i).Adj x y) ∨
      u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val := Iff.rfl

/-- Within a single block `i`, adjacency in `seqSum G` coincides with adjacency in `G i`. -/
@[simp, grind =]
theorem seqSum_adj_mk_self {G : ∀ i, SimpleGraph (V i)} {i : Fin k} {x y : V i} :
    (seqSum G).Adj ⟨i, x⟩ ⟨i, y⟩ ↔ (G i).Adj x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨i, x, y, rfl, rfl, h⟩⟩
  rcases h with ⟨j, x', y', h1, h2, hadj⟩ | h | h
  · cases h1; cases h2; exact hadj
  · simp at h
  · simp at h

/-- Two vertices in distinct blocks are adjacent in `seqSum G` iff block indices differ by `1`. -/
theorem seqSum_adj_of_ne {G : ∀ i, SimpleGraph (V i)} {u v : Σ i, V i} (hne : u.1 ≠ v.1) :
    (seqSum G).Adj u v ↔ u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val := by
  refine ⟨fun h ↦ ?_, Or.inr⟩
  rcases h with ⟨i, x, y, rfl, rfl, _⟩ | h <;> [exact absurd rfl hne; exact h]

/-- Full block-coordinate characterization of adjacency in `SimpleGraph.seqSum`. -/
theorem seqSum_adj_mk_iff {G : ∀ i, SimpleGraph (V i)} {i j : Fin k} {x : V i} {y : V j} :
    (seqSum G).Adj ⟨i, x⟩ ⟨j, y⟩ ↔
      (∃ h : j = i, (G i).Adj x (h ▸ y)) ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  by_cases hij : j = i
  · subst hij; simp only [seqSum_adj_mk_self, exists_true_left]
    exact ⟨Or.inl, fun h ↦ h.elim id fun h ↦ by rcases h with h | h <;> omega⟩
  · rw [seqSum_adj_of_ne (Ne.symm hij)]; simp [hij]

/-- Decidable adjacency instance for `SimpleGraph.seqSum`. -/
instance instDecidableRelSeqSumAdj (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (seqSum G).Adj
  | ⟨i, x⟩, ⟨j, y⟩ => if h : j = i then
      decidable_of_iff ((G i).Adj x (h ▸ y)) (by subst h; exact seqSum_adj_mk_self.symm)
    else decidable_of_iff (i.val + 1 = j.val ∨ j.val + 1 = i.val)
      (seqSum_adj_of_ne (u := ⟨i, x⟩) (v := ⟨j, y⟩) (Ne.symm h)).symm

private lemma seqSum_reachable_of_lt {G : ∀ i, SimpleGraph (V i)} (hne : ∀ i, Nonempty (V i)) :
    ∀ (d : ℕ) {i j : Fin k} (x : V i) (y : V j), i.val + d + 1 = j.val →
      (seqSum G).Reachable ⟨i, x⟩ ⟨j, y⟩
  | 0, i, j, x, y, hij =>
    Adj.reachable ((seqSum_adj_of_ne (Fin.ne_of_val_ne (by dsimp; omega))).mpr (Or.inl hij))
  | d + 1, i, j, x, y, hij => by
    let i' : Fin k := ⟨i.val + 1, by omega⟩; obtain ⟨z⟩ := hne i'
    have hadj : (seqSum G).Adj ⟨i, x⟩ ⟨i', z⟩ := (seqSum_adj_of_ne (u := ⟨i, x⟩) (v := ⟨i', z⟩)
      (Fin.ne_of_val_ne (by dsimp [i']; omega))).mpr (Or.inl rfl)
    exact hadj.reachable.trans (seqSum_reachable_of_lt hne d z y (by dsimp [i']; omega))

/-- A sequential sum `seqSum G` is connected whenever `1 ≤ k`, every block `V i` is nonempty,
and when `k = 1` the sole graph `G 0` is connected (for `k ≥ 2`, `G i` need not be connected). -/
theorem seqSum_connected {G : ∀ i, SimpleGraph (V i)} (hpos : 1 ≤ k)
    (hne : ∀ i, Nonempty (V i)) (h1 : k = 1 → ∀ i, (G i).Connected) : (seqSum G).Connected := by
  have : Nonempty (Σ i, V i) := ⟨⟨⟨0, hpos⟩, (hne ⟨0, hpos⟩).some⟩⟩
  refine ⟨fun ⟨i, x⟩ ⟨j, y⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le hpos with rfl | hk2
  · obtain rfl : i = j := Subsingleton.elim i j; obtain ⟨p⟩ := (h1 rfl i) x y
    let f : G i →g seqSum G := ⟨fun z ↦ ⟨i, z⟩, fun h ↦ seqSum_adj_mk_self.mpr h⟩
    exact ⟨p.map f⟩
  · rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact seqSum_reachable_of_lt hne (j.val - i.val - 1) x y (by omega)
    · obtain rfl : i = j := Fin.ext heq
      have hsame : ∀ {i' : Fin k}, i.val + 1 = i'.val ∨ i'.val + 1 = i.val →
          (seqSum G).Reachable ⟨i, x⟩ ⟨i, y⟩ := fun {i'} hi' ↦ by
        obtain ⟨z⟩ := hne i'
        have hne' : i ≠ i' := Fin.ne_of_val_ne (by omega)
        exact (Adj.reachable ((seqSum_adj_of_ne (u := ⟨i, x⟩) (v := ⟨i', z⟩) hne').mpr hi')).trans
          (Adj.reachable ((seqSum_adj_of_ne (u := ⟨i', z⟩) (v := ⟨i, y⟩)
            hne'.symm).mpr hi'.symm))
      by_cases hi0 : i.val = 0
      · exact hsame (i' := ⟨1, hk2⟩) (Or.inl (by dsimp; omega))
      · exact hsame (i' := ⟨i.val - 1, by omega⟩) (Or.inr (by dsimp; omega))
    · exact (seqSum_reachable_of_lt hne (i.val - j.val - 1) y x (by omega)).symm

/-- Exact edge count of `SimpleGraph.seqSum G`. -/
theorem card_edgeFinset_seqSum (G : ∀ i, SimpleGraph (V i)) [∀ i, Fintype (V i)]
    [∀ i, DecidableRel (G i).Adj] [DecidableRel (seqSum G).Adj] :
    (seqSum G).edgeFinset.card = ∑ i : Fin k, (G i).edgeFinset.card +
      ∑ i : Fin (k - 1), Fintype.card (V ⟨i.val, by have := i.isLt; omega⟩) *
        Fintype.card (V ⟨i.val + 1, by have := i.isLt; omega⟩) := by
  classical
  let T := (Σ i : Fin k, (G i).edgeSet) ⊕ (Σ i : Fin (k - 1),
    V ⟨i.val, by have := i.isLt; omega⟩ × V ⟨i.val + 1, by have := i.isLt; omega⟩)
  let φ : T → (seqSum G).edgeSet
    | Sum.inl ⟨i, ⟨e, he⟩⟩ => ⟨e.map (fun x ↦ ⟨i, x⟩),
        by induction e using Sym2.ind with | _ x y => exact seqSum_adj_mk_self.mpr he⟩
    | Sum.inr ⟨i, (x, y)⟩ =>
      ⟨s(⟨⟨i.val, by have := i.isLt; omega⟩, x⟩, ⟨⟨i.val + 1, by have := i.isLt; omega⟩, y⟩),
        (seqSum_adj_of_ne (Fin.ne_of_val_ne (by simp))).mpr (Or.inl rfl)⟩
  have hne_cross : ∀ (i₁ : Fin k) (e₁ : Sym2 (V i₁)) (he₁ : e₁ ∈ (G i₁).edgeSet)
      (i₂ : Fin (k - 1)) (p₂), φ (Sum.inl ⟨i₁, ⟨e₁, he₁⟩⟩) = φ (Sum.inr ⟨i₂, p₂⟩) → False := by
    intro i₁ e₁ he₁ i₂ ⟨x₂, y₂⟩ h; induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    have hval := congrArg Subtype.val h
    simp only [φ, Sym2.map_mk, Sym2.eq_iff, Sigma.mk.injEq] at hval
    rcases hval with ⟨⟨hi1, _⟩, ⟨hi2, _⟩⟩ | ⟨⟨hi1, _⟩, ⟨hi2, _⟩⟩ <;>
      · have h1 := congrArg Fin.val hi1; have h2 := congrArg Fin.val hi2; dsimp at h1 h2; omega
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (⟨i₁, ⟨e₁, he₁⟩⟩ | ⟨i₁, x₁, y₁⟩) (⟨i₂, ⟨e₂, he₂⟩⟩ | ⟨i₂, x₂, y₂⟩) h
      · induction e₁ using Sym2.ind with | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        have hval := congrArg Subtype.val h
        simp only [φ, Sym2.map_mk, Sym2.eq_iff, Sigma.mk.injEq] at hval
        rcases hval with ⟨⟨rfl, h1⟩, ⟨_, h2⟩⟩ | ⟨⟨rfl, h1⟩, ⟨_, h2⟩⟩
        · have ha : a₁ = a₂ := by simpa using h1
          have hb : b₁ = b₂ := by simpa using h2
          subst ha hb; rfl
        · have ha : a₁ = b₂ := by simpa using h1
          have hb : b₁ = a₂ := by simpa using h2
          subst ha hb; exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext Sym2.eq_swap)))
      · exact False.elim (hne_cross i₁ e₁ he₁ i₂ (x₂, y₂) h)
      · exact False.elim (hne_cross i₂ e₂ he₂ i₁ (x₁, y₁) h.symm)
      · have hval := congrArg Subtype.val h
        simp only [φ, Sym2.eq_iff, Sigma.mk.injEq] at hval
        rcases hval with ⟨⟨hi1, hx⟩, ⟨_, hy⟩⟩ | ⟨⟨hi1, _⟩, ⟨hi2, _⟩⟩
        · obtain rfl : i₁ = i₂ := Fin.ext (by simpa using congrArg Fin.val hi1)
          have hx' : x₁ = x₂ := (by simpa using hx)
          have hy' : y₁ = y₂ := (by simpa using hy)
          subst hx' hy'; rfl
        · have h1 := congrArg Fin.val hi1; have h2 := congrArg Fin.val hi2; dsimp at h1 h2; omega
    · rintro ⟨e, he⟩
      have hpair : ∀ {a b : Fin k} (hab : a = b) (z : V a),
          (⟨a, z⟩ : Σ l, V l) = ⟨b, hab ▸ z⟩ := by rintro a _ rfl z; rfl
      induction e using Sym2.ind with | _ u v =>
      rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩; rw [mem_edgeSet, seqSum_adj_mk_iff] at he
      rcases he with ⟨rfl, hadj⟩ | h | h
      · exact ⟨Sum.inl ⟨j, ⟨s(x, y), hadj⟩⟩, rfl⟩
      · let idx : Fin (k - 1) := ⟨i.val, by have := j.isLt; omega⟩
        have hj_eq : j = ⟨idx.val + 1, by have := idx.isLt; omega⟩ := Fin.ext (by simp [idx, h])
        exact ⟨Sum.inr ⟨idx, (x, hj_eq ▸ y)⟩,
          Subtype.ext (congrArg₂ (fun a b : Σ l, V l ↦ s(a, b)) rfl (hpair hj_eq y).symm)⟩
      · let idx : Fin (k - 1) := ⟨j.val, by have := i.isLt; omega⟩
        have hi_eq : i = ⟨idx.val + 1, by have := idx.isLt; omega⟩ := Fin.ext (by simp [idx, h])
        exact ⟨Sum.inr ⟨idx, (y, hi_eq ▸ x)⟩, Subtype.ext (Sym2.eq_swap.trans
          (congrArg₂ (fun a b : Σ l, V l ↦ s(a, b)) (hpair hi_eq x).symm rfl))⟩
  rw [edgeFinset_card, ← Fintype.card_of_bijective hbij, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_sigma]; simp [edgeFinset_card, Fintype.card_prod]

end SeqSum

/-! ### 2. Clique Sequential Sums and Repeated Block Lists -/

section CliqueSeqSum

/-- The clique sequential sum `K_{b_0} + K_{b_1} + ⋯ + K_{b_{k-1}}` with complete blocks. -/
def cliqueSeqSum {k : ℕ} (bs : Fin k → ℕ) : SimpleGraph (Σ i : Fin k, Fin (bs i)) :=
  seqSum fun _ ↦ ⊤

/-- Definitional unfolding of `SimpleGraph.cliqueSeqSum`. -/
theorem cliqueSeqSum_def {k : ℕ} (bs : Fin k → ℕ) : cliqueSeqSum bs = seqSum fun _ ↦ ⊤ := rfl

/-- Adjacency in `cliqueSeqSum bs` characterizes distinct vertices in the same or adjacent
blocks. -/
@[simp, grind =]
theorem cliqueSeqSum_adj_iff {k : ℕ} {bs : Fin k → ℕ} {u v : Σ i : Fin k, Fin (bs i)} :
    (cliqueSeqSum bs).Adj u v ↔
      u ≠ v ∧ (u.1 = v.1 ∨ u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) := by
  rw [cliqueSeqSum_def]; rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩; rw [seqSum_adj_mk_iff]
  constructor
  · rintro (⟨rfl, hne⟩ | h | h)
    · exact ⟨fun h ↦ hne (by simpa using h), Or.inl rfl⟩
    · exact ⟨fun h' ↦ by cases h'; omega, Or.inr (Or.inl h)⟩
    · exact ⟨fun h' ↦ by cases h'; omega, Or.inr (Or.inr h)⟩
  · rintro ⟨hne, h | h | h⟩
    · subst h; exact Or.inl ⟨rfl, fun hxy ↦ hne (by subst hxy; rfl)⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- `cliqueSeqSum bs` is connected whenever `0 < k` and every block has positive size. -/
theorem cliqueSeqSum_connected {k : ℕ} {bs : Fin k → ℕ} (hk : 0 < k) (hbs : ∀ i, 0 < bs i) :
    (cliqueSeqSum bs).Connected :=
  seqSum_connected hk (fun i ↦ ⟨⟨0, hbs i⟩⟩) fun _ i ↦
    by have : Nonempty (Fin (bs i)) := ⟨⟨0, hbs i⟩⟩; exact connected_top

/-- Whenever `k ≤ 2`, `cliqueSeqSum bs` is the complete graph `⊤`. -/
theorem cliqueSeqSum_eq_top_of_le_two {k : ℕ} {bs : Fin k → ℕ} (hk : k ≤ 2) :
    cliqueSeqSum bs = ⊤ := by
  ext u v; rw [cliqueSeqSum_adj_iff, top_adj]; refine ⟨And.left, fun hne ↦ ⟨hne, ?_⟩⟩
  have hu : u.1.val < k := u.1.isLt; have hv : v.1.val < k := v.1.isLt
  by_cases huv : u.1.val = v.1.val <;> [exact Or.inl (Fin.ext huv); exact Or.inr (by omega)]

/-- The number of vertices of `cliqueSeqSum bs` equals `∑ i, bs i`. -/
theorem card_cliqueSeqSum_verts {k : ℕ} (bs : Fin k → ℕ) :
    Fintype.card (Σ i : Fin k, Fin (bs i)) = ∑ i : Fin k, bs i := by simp

/-- Exact edge count of `SimpleGraph.cliqueSeqSum bs`. -/
theorem card_edgeFinset_cliqueSeqSum {k : ℕ} (bs : Fin k → ℕ)
    [inst : DecidableRel (cliqueSeqSum bs).Adj] :
    (cliqueSeqSum bs).edgeFinset.card = ∑ i : Fin k, (bs i).choose 2 +
      ∑ i : Fin (k - 1),
        bs ⟨i.val, by have := i.isLt; omega⟩ * bs ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  have h := @card_edgeFinset_seqSum k (fun i ↦ Fin (bs i)) (fun _ ↦ ⊤) _ _ inst
  change (cliqueSeqSum bs).edgeFinset.card = _ at h
  simp only [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h; exact h

/-- Division-free doubled edge count of `SimpleGraph.cliqueSeqSum bs`. -/
theorem two_mul_card_edgeFinset_cliqueSeqSum {k : ℕ} (bs : Fin k → ℕ)
    [DecidableRel (cliqueSeqSum bs).Adj] :
    2 * (cliqueSeqSum bs).edgeFinset.card = ∑ i : Fin k, bs i * (bs i - 1) +
      2 * ∑ i : Fin (k - 1),
        bs ⟨i.val, by have := i.isLt; omega⟩ * bs ⟨i.val + 1, by have := i.isLt; omega⟩ := by
  rw [card_edgeFinset_cliqueSeqSum, mul_add, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Nat.choose_two_right]
  rcases Nat.even_or_odd (bs i) with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact Nat.mul_div_cancel' ⟨m * (bs i - 1), by rw [hm]; ring⟩
  · exact Nat.mul_div_cancel' ⟨bs i * m, by rw [hm]; simp only [Nat.add_sub_cancel]; ring⟩

/-- Concatenation of `l` copies of a block-size pattern `pat : List ℕ`. -/
def repeatBlocks (pat : List ℕ) (l : ℕ) : List ℕ := (List.replicate l pat).flatten

/-- Definitional unfolding of `SimpleGraph.repeatBlocks`. -/
theorem repeatBlocks_def (pat : List ℕ) (l : ℕ) :
    repeatBlocks pat l = (List.replicate l pat).flatten := rfl

/-- The length of `repeatBlocks pat l` is `l * pat.length`. -/
@[simp] theorem length_repeatBlocks (pat : List ℕ) (l : ℕ) :
    (repeatBlocks pat l).length = l * pat.length := by simp [repeatBlocks_def]

/-- The sum of block sizes in `repeatBlocks pat l` is `l * pat.sum`. -/
@[simp] theorem sum_repeatBlocks (pat : List ℕ) (l : ℕ) :
    (repeatBlocks pat l).sum = l * pat.sum := by simp [repeatBlocks_def, List.sum_flatten]

/-- The clique sequential sum associated to an explicit list `L : List ℕ` of block sizes. -/
def cliqueListSeqSum (L : List ℕ) : SimpleGraph (Σ i : Fin L.length, Fin L[i]) :=
  cliqueSeqSum fun i ↦ L[i]

/-- Definitional unfolding of `SimpleGraph.cliqueListSeqSum`. -/
theorem cliqueListSeqSum_def (L : List ℕ) :
    cliqueListSeqSum L = cliqueSeqSum fun i ↦ L[i] := rfl

/-- `cliqueListSeqSum L` is connected when `L ≠ []` and all block sizes are positive. -/
theorem cliqueListSeqSum_connected {L : List ℕ} (hne : L ≠ []) (hpos : ∀ b ∈ L, 0 < b) :
    (cliqueListSeqSum L).Connected :=
  cliqueSeqSum_connected (List.length_pos_of_ne_nil hne) fun i ↦ hpos L[i] (List.getElem_mem _)

/-- The number of vertices of `cliqueListSeqSum L` equals `L.sum`. -/
theorem card_cliqueListSeqSum_verts (L : List ℕ) :
    Fintype.card (Σ i : Fin L.length, Fin L[i]) = L.sum := by simp [Fin.sum_univ_getElem]

/-- Exact edge count of `SimpleGraph.cliqueListSeqSum L`. -/
theorem card_edgeFinset_cliqueListSeqSum (L : List ℕ)
    [inst : DecidableRel (cliqueListSeqSum L).Adj] :
    (cliqueListSeqSum L).edgeFinset.card =
      ∑ i : Fin L.length, L[i].choose 2 + ∑ i : Fin (L.length - 1), L[i.val] * L[i.val + 1] :=
  @card_edgeFinset_cliqueSeqSum L.length (fun i ↦ L[i]) inst

end CliqueSeqSum

/-! ### 3. Exact Distances, Transmissions, and Edge-Addition Remoteness Drop -/

section MetricAndRemoteness

private lemma natAbs_sub_le_walk_length_cliqueSeqSum {k : ℕ} {bs : Fin k → ℕ}
    {u v : Σ i : Fin k, Fin (bs i)} (p : (cliqueSeqSum bs).Walk u v) :
    Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have hstep : Int.natAbs ((a.1.val : ℤ) - (b.1.val : ℤ)) ≤ 1 := by
      rcases (cliqueSeqSum_adj_iff.mp hadj).2 with h | h | h <;> [simp [h]; omega; omega]
    rw [Walk.length_cons]; omega

private lemma exists_walk_length_eq_sub_cliqueSeqSum {k : ℕ} {bs : Fin k → ℕ}
    (hbs : ∀ i, 0 < bs i) :
    ∀ (d : ℕ) (u v : Σ i : Fin k, Fin (bs i)),
      u.1.val + d + 1 = v.1.val → ∃ p : (cliqueSeqSum bs).Walk u v, p.length = d + 1
  | 0, u, v, huv =>
    ⟨Walk.cons (cliqueSeqSum_adj_iff.mpr
      ⟨fun h ↦ by have hv := congrArg (fun z ↦ z.1.val) h; omega, Or.inr (Or.inl huv)⟩) .nil, rfl⟩
  | d + 1, u, v, huv => by
    let i' : Fin k := ⟨u.1.val + 1, by omega⟩
    let w : Σ i : Fin k, Fin (bs i) := ⟨i', ⟨0, hbs i'⟩⟩
    have hadj : (cliqueSeqSum bs).Adj u w := cliqueSeqSum_adj_iff.mpr
      ⟨fun h ↦ by have hv := congrArg (fun z ↦ z.1.val) h; dsimp [w, i'] at hv; omega,
       Or.inr (Or.inl rfl)⟩
    obtain ⟨q, hq⟩ := exists_walk_length_eq_sub_cliqueSeqSum hbs d w v (by dsimp [w, i']; omega)
    exact ⟨Walk.cons hadj q, by simp [hq]⟩

/-- Exact shortest-path distance in a clique sequential sum `cliqueSeqSum bs` with positive block
sizes: `0` on equal vertices, `1` on distinct vertices in the same block, and `|u.1 - v.1|`
between distinct blocks. -/
theorem dist_cliqueSeqSum {k : ℕ} {bs : Fin k → ℕ} (hbs : ∀ i, 0 < bs i)
    (u v : Σ i : Fin k, Fin (bs i)) :
    (cliqueSeqSum bs).dist u v =
      if u = v then 0
      else if u.1 = v.1 then 1
      else Int.natAbs ((u.1.val : ℤ) - (v.1.val : ℤ)) := by
  by_cases huv : u = v
  · simp [huv]
  · by_cases hfst : u.1 = v.1
    · simp [huv, hfst, dist_eq_one_iff_adj.mpr (cliqueSeqSum_adj_iff.mpr ⟨huv, Or.inl hfst⟩)]
    · rw [ite_eq_right huv, ite_eq_right hfst]
      refine le_antisymm ?_ ?_
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hfst) with hlt | hgt
        · obtain ⟨p, hp⟩ := exists_walk_length_eq_sub_cliqueSeqSum hbs
            (v.1.val - u.1.val - 1) u v (by omega)
          exact (dist_le p).trans (by omega)
        · obtain ⟨p, hp⟩ := exists_walk_length_eq_sub_cliqueSeqSum hbs
            (u.1.val - v.1.val - 1) v u (by omega)
          exact (dist_le p.reverse).trans (by rw [Walk.length_reverse, hp]; omega)
      · obtain ⟨p, hp⟩ := (cliqueSeqSum_connected (Fin.pos u.1) hbs).exists_walk_length_eq_dist u v
        exact (natAbs_sub_le_walk_length_cliqueSeqSum p).trans_eq hp

/-- Exact transmission of a vertex `⟨r, x⟩` in `cliqueSeqSum bs` when all block sizes are
positive: `(bs r - 1) + ∑ j, |j - r| * bs j`. -/
theorem transmission_cliqueSeqSum {k : ℕ} {bs : Fin k → ℕ} (hbs : ∀ i, 0 < bs i)
    (r : Fin k) (x : Fin (bs r)) :
    (cliqueSeqSum bs).transmission ⟨r, x⟩ =
      (bs r - 1) + ∑ j : Fin k, Int.natAbs ((j.val : ℤ) - (r.val : ℤ)) * bs j := by
  classical
  rw [transmission_def, Fintype.sum_sigma, ← Finset.add_sum_erase Finset.univ
    (fun j ↦ ∑ y : Fin (bs j), (cliqueSeqSum bs).dist ⟨r, x⟩ ⟨j, y⟩) (Finset.mem_univ r)]
  have hself : (∑ y : Fin (bs r), (cliqueSeqSum bs).dist ⟨r, x⟩ ⟨r, y⟩) = bs r - 1 := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun y ↦ (cliqueSeqSum bs).dist ⟨r, x⟩ ⟨r, y⟩) (Finset.mem_univ x), dist_self, zero_add]
    have h2 : ∑ y ∈ Finset.univ.erase x, (cliqueSeqSum bs).dist ⟨r, x⟩ ⟨r, y⟩ =
        ∑ _y ∈ Finset.univ.erase x, 1 := Finset.sum_congr rfl fun y hy ↦ by
      have hne : (⟨r, x⟩ : Σ i : Fin k, Fin (bs i)) ≠ ⟨r, y⟩ :=
        fun h ↦ (Finset.mem_erase.mp hy).1 ((by simpa using h : x = y).symm)
      rw [dist_cliqueSeqSum hbs, ite_eq_right hne, ite_eq_left rfl]
    simp [h2]
  have hother : (∑ j ∈ Finset.univ.erase r,
      ∑ y : Fin (bs j), (cliqueSeqSum bs).dist ⟨r, x⟩ ⟨j, y⟩) =
      ∑ j ∈ Finset.univ.erase r, Int.natAbs ((j.val : ℤ) - (r.val : ℤ)) * bs j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≠ r := (Finset.mem_erase.mp hj).1
    have hcon : ∑ y : Fin (bs j), (cliqueSeqSum bs).dist ⟨r, x⟩ ⟨j, y⟩ =
        ∑ _y : Fin (bs j), Int.natAbs ((j.val : ℤ) - (r.val : ℤ)) :=
      Finset.sum_congr rfl fun y _ ↦ by
        have hne : (⟨r, x⟩ : Σ i : Fin k, Fin (bs i)) ≠ ⟨j, y⟩ :=
          fun h ↦ hjr.symm (congrArg Sigma.fst h)
        rw [dist_cliqueSeqSum hbs, ite_eq_right hne, ite_eq_right hjr.symm]; dsimp; omega
    simp [hcon, mul_comm]
  have hrsum : (∑ j : Fin k, Int.natAbs ((j.val : ℤ) - (r.val : ℤ)) * bs j) =
      ∑ j ∈ Finset.univ.erase r, Int.natAbs ((j.val : ℤ) - (r.val : ℤ)) * bs j := by
    have h0 := (Finset.add_sum_erase Finset.univ
      (fun j : Fin k ↦ Int.natAbs ((j.val : ℤ) - (r.val : ℤ)) * bs j) (Finset.mem_univ r)).symm
    simp only [sub_self, Int.natAbs_zero, zero_mul, zero_add] at h0; exact h0
  rw [hself, hother, hrsum]

private lemma cliqueSeqSum_convex_term_le {k : ℕ} (r j : Fin k) :
    (k - 1) * Int.natAbs ((j.val : ℤ) - (r.val : ℤ)) ≤
      (k - 1 - r.val) * j.val + r.val * (k - 1 - j.val) := by
  have hr : r.val < k := r.isLt; have hj : j.val < k := j.isLt
  zify [show 1 ≤ k by omega, show r.val ≤ k - 1 by omega, show j.val ≤ k - 1 by omega]
  rcases le_total (j.val : ℤ) (r.val : ℤ) with h | h <;>
    [rw [abs_of_nonpos (sub_nonpos.mpr h)]; rw [abs_of_nonneg (sub_nonneg.mpr h)]] <;> nlinarith

/-- Every vertex in an interior block (`0 < r.val` and `r.val + 1 < k`, so `3 ≤ k`) has
transmission strictly less than the maximum transmission of the two endpoint blocks `0` and
`k - 1`. -/
theorem transmission_cliqueSeqSum_lt_endpoint_max {k : ℕ} {bs : Fin k → ℕ} (hk : 3 ≤ k)
    (hbs : ∀ i, 0 < bs i) {r : Fin k} (hr0 : 0 < r.val) (hrk : r.val + 1 < k) (x : Fin (bs r)) :
    (cliqueSeqSum bs).transmission ⟨r, x⟩ < max
      ((cliqueSeqSum bs).transmission ⟨⟨0, by omega⟩, ⟨0, hbs _⟩⟩)
      ((cliqueSeqSum bs).transmission ⟨⟨k - 1, by omega⟩, ⟨0, hbs _⟩⟩) := by
  classical
  let e0 : Fin k := ⟨0, by omega⟩; let ek : Fin k := ⟨k - 1, by omega⟩
  let σ0 := (cliqueSeqSum bs).transmission ⟨e0, ⟨0, hbs e0⟩⟩
  let σk := (cliqueSeqSum bs).transmission ⟨ek, ⟨0, hbs ek⟩⟩
  let σr := (cliqueSeqSum bs).transmission ⟨r, x⟩
  have hσ0 : σ0 = (bs e0 - 1) + ∑ j : Fin k, j.val * bs j := by
    dsimp only [σ0]; rw [transmission_cliqueSeqSum hbs e0 ⟨0, hbs e0⟩]; simp [e0]
  have hσk : σk = (bs ek - 1) + ∑ j : Fin k, (k - 1 - j.val) * bs j := by
    dsimp only [σk]; rw [transmission_cliqueSeqSum hbs ek ⟨0, hbs ek⟩]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.val < k := j.isLt
    have hnat : Int.natAbs ((j.val : ℤ) - ((k - 1 : ℕ) : ℤ)) = k - 1 - j.val := by omega
    simp [ek, hnat]
  have hσr : σr = (bs r - 1) + ∑ j : Fin k, Int.natAbs ((j.val : ℤ) - (r.val : ℤ)) * bs j :=
    transmission_cliqueSeqSum hbs r x
  let a := r.val; let b := k - 1 - r.val
  have hab : a + b = k - 1 := by dsimp [a, b]; omega
  have ha1 : 1 ≤ a := hr0; have hb1 : 1 ≤ b := by dsimp [b]; omega
  have hsum_split : (∑ j : Fin k, (b * j.val + a * (k - 1 - j.val)) * bs j) =
      (b * a + a * b) * bs r +
        ∑ j ∈ Finset.univ.erase r, (b * j.val + a * (k - 1 - j.val)) * bs j := by
    simpa only [a, b] using (Finset.add_sum_erase Finset.univ
      (fun j : Fin k ↦ (b * j.val + a * (k - 1 - j.val)) * bs j) (Finset.mem_univ r)).symm
  have hrsum_split : (k - 1) * ∑ j : Fin k, Int.natAbs ((j.val : ℤ) - (r.val : ℤ)) * bs j =
      ∑ j ∈ Finset.univ.erase r, (k - 1) * (Int.natAbs ((j.val : ℤ) - (r.val : ℤ)) * bs j) := by
    have h := (Finset.add_sum_erase Finset.univ
      (fun j : Fin k ↦ Int.natAbs ((j.val : ℤ) - (r.val : ℤ)) * bs j) (Finset.mem_univ r)).symm
    simp only [sub_self, Int.natAbs_zero, zero_mul, zero_add] at h; rw [h, Finset.mul_sum]
  have hrest : (∑ j ∈ Finset.univ.erase r,
      (k - 1) * (Int.natAbs ((j.val : ℤ) - (r.val : ℤ)) * bs j)) ≤
      ∑ j ∈ Finset.univ.erase r, (b * j.val + a * (k - 1 - j.val)) * bs j :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right (bs j) (cliqueSeqSum_convex_term_le r j)
  have hcenter : (k - 1) * (bs r - 1) < (b * a + a * b) * bs r := by
    have h2ab : k - 1 ≤ b * a + a * b := by rw [← hab]; nlinarith
    exact (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (hbs r) Nat.zero_lt_one) (by omega)).trans_le
      (Nat.mul_le_mul_right (bs r) h2ab)
  have hcomb : (k - 1) * σr < b * σ0 + a * σk := calc
    (k - 1) * σr = (k - 1) * (bs r - 1) +
        (k - 1) * ∑ j : Fin k, Int.natAbs ((j.val : ℤ) - (r.val : ℤ)) * bs j := by rw [hσr, mul_add]
    _ < (b * a + a * b) * bs r +
        ∑ j ∈ Finset.univ.erase r, (b * j.val + a * (k - 1 - j.val)) * bs j :=
      Nat.add_lt_add_of_lt_of_le hcenter (hrsum_split ▸ hrest)
    _ = ∑ j : Fin k, (b * j.val + a * (k - 1 - j.val)) * bs j := hsum_split.symm
    _ ≤ b * (bs e0 - 1) + a * (bs ek - 1) +
        ∑ j : Fin k, (b * j.val + a * (k - 1 - j.val)) * bs j := Nat.le_add_left _ _
    _ = b * σ0 + a * σk := by
      rw [hσ0, hσk, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hadd : b * (bs e0 - 1) + ∑ j : Fin k, b * (j.val * bs j) +
            (a * (bs ek - 1) + ∑ j : Fin k, a * ((k - 1 - j.val) * bs j)) =
          b * (bs e0 - 1) + a * (bs ek - 1) +
            ∑ j : Fin k, (b * (j.val * bs j) + a * ((k - 1 - j.val) * bs j)) := by
        rw [Finset.sum_add_distrib]; ring
      rw [hadd]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hmax_le : b * σ0 + a * σk ≤ (k - 1) * max σ0 σk := by
    calc b * σ0 + a * σk ≤ b * max σ0 σk + a * max σ0 σk := Nat.add_le_add
          (Nat.mul_le_mul_left b (le_max_left _ _)) (Nat.mul_le_mul_left a (le_max_right _ _))
      _ = (k - 1) * max σ0 σk := by rw [← add_mul, add_comm b a, hab]
  exact Nat.lt_of_mul_lt_mul_left (hcomb.trans_le hmax_le)

/-- Every vertex attaining the maximum transmission in `cliqueSeqSum bs` (with positive block
sizes) lies in the first block `0` or the last block `k - 1`. -/
theorem fst_eq_zero_or_eq_sub_one_of_transmission_eq_maxTransmission {k : ℕ} {bs : Fin k → ℕ}
    (hbs : ∀ i, 0 < bs i) {w : Σ i : Fin k, Fin (bs i)}
    (hw : (cliqueSeqSum bs).transmission w = (cliqueSeqSum bs).maxTransmission) :
    w.1.val = 0 ∨ w.1.val = k - 1 := by
  rcases w with ⟨r, x⟩; dsimp only; by_contra hnot; push Not at hnot
  have hk3 : 3 ≤ k := by have := r.isLt; omega
  have hlt := transmission_cliqueSeqSum_lt_endpoint_max hk3 hbs
    (Nat.pos_of_ne_zero hnot.1) (by have := r.isLt; omega) x
  have hle : max ((cliqueSeqSum bs).transmission ⟨⟨0, by omega⟩, ⟨0, hbs _⟩⟩)
      ((cliqueSeqSum bs).transmission ⟨⟨k - 1, by omega⟩, ⟨0, hbs _⟩⟩) ≤
      (cliqueSeqSum bs).maxTransmission := max_le
    ((cliqueSeqSum bs).transmission_le_maxTransmission _)
    ((cliqueSeqSum bs).transmission_le_maxTransmission _)
  rw [← hw] at hle; omega

/-- Adding any new edge to a clique sequential sum `cliqueSeqSum bs` (`3 ≤ k`, positive block
sizes) strictly decreases its remoteness whenever every maximum-transmission vertex lies in a
singleton block. -/
theorem cliqueSeqSum_remoteness_lt_of_addEdge {k : ℕ} {bs : Fin k → ℕ} (hk : 3 ≤ k)
    (hbs : ∀ i, 0 < bs i) (hmax : ∀ w : Σ i : Fin k, Fin (bs i),
      (cliqueSeqSum bs).transmission w = (cliqueSeqSum bs).maxTransmission → bs w.1 = 1)
    {H : SimpleGraph (Σ i : Fin k, Fin (bs i))} (hle : cliqueSeqSum bs ≤ H)
    (hne : cliqueSeqSum bs ≠ H) : H.remoteness < (cliqueSeqSum bs).remoteness := by
  have hnt : Nontrivial (Σ i : Fin k, Fin (bs i)) :=
    ⟨⟨⟨⟨0, by omega⟩, ⟨0, hbs _⟩⟩, ⟨⟨1, by omega⟩, ⟨0, hbs _⟩⟩, fun h ↦ by cases h⟩⟩
  have hconn : (cliqueSeqSum bs).Connected := cliqueSeqSum_connected (by omega) hbs
  have hHconn : H.Connected := hconn.mono hle
  have hex : ∃ a b : Σ i : Fin k, Fin (bs i),
      a.1.val + 2 ≤ b.1.val ∧ H.Adj a b ∧ ¬ (cliqueSeqSum bs).Adj a b := by
    have hnot : ¬ (H ≤ cliqueSeqSum bs) := fun h ↦ hne (le_antisymm hle h)
    rw [SimpleGraph.le_iff_adj] at hnot; push Not at hnot; obtain ⟨a, b, habH, habG⟩ := hnot
    have hgap : a.1.val + 2 ≤ b.1.val ∨ b.1.val + 2 ≤ a.1.val := by
      have hiff := cliqueSeqSum_adj_iff.not.mp habG; push Not at hiff
      rcases hiff habH.ne with ⟨h1, _⟩; have hv : a.1.val ≠ b.1.val := Fin.val_ne_of_ne h1; omega
    rcases hgap with h1 | h2
    · exact ⟨a, b, h1, habH, habG⟩
    · exact ⟨b, a, h2, habH.symm, fun h ↦ habG h.symm⟩
  obtain ⟨⟨ai, ax⟩, ⟨bi, bx⟩, hab2, habH, _⟩ := hex; dsimp only at hab2
  refine hconn.remoteness_lt_of_forall_argmax_lt hle fun w hw ↦ ?_
  have hw_end := fst_eq_zero_or_eq_sub_one_of_transmission_eq_maxTransmission hbs hw
  have hbw : bs w.1 = 1 := hmax w hw; rcases w with ⟨wi, wx⟩; dsimp only at hw_end hbw
  have hsub : Subsingleton (Fin (bs wi)) := by rw [hbw]; exact inferInstance
  have hdist0 : wi.val = 0 → ∀ (zi : Fin k) (zx : Fin (bs zi)),
      (cliqueSeqSum bs).dist ⟨wi, wx⟩ ⟨zi, zx⟩ = zi.val := fun hw0 zi zx ↦ by
    by_cases hzi : zi = wi
    · subst hzi; rw [hsub.elim zx wx, dist_self, hw0]
    · have hneq : (⟨wi, wx⟩ : Σ i, Fin (bs i)) ≠ ⟨zi, zx⟩ := fun h ↦ hzi (congrArg Sigma.fst h).symm
      rw [dist_cliqueSeqSum hbs, ite_eq_right hneq, ite_eq_right (Ne.symm hzi)]
      dsimp; rw [hw0]; simp
  have hdistk : wi.val = k - 1 → ∀ (zi : Fin k) (zx : Fin (bs zi)),
      (cliqueSeqSum bs).dist ⟨wi, wx⟩ ⟨zi, zx⟩ = k - 1 - zi.val := fun hwk zi zx ↦ by
    by_cases hzi : zi = wi
    · subst hzi; rw [hsub.elim zx wx, dist_self, hwk, Nat.sub_self]
    · have hneq : (⟨wi, wx⟩ : Σ i, Fin (bs i)) ≠ ⟨zi, zx⟩ := fun h ↦ hzi (congrArg Sigma.fst h).symm
      rw [dist_cliqueSeqSum hbs, ite_eq_right hneq, ite_eq_right (Ne.symm hzi)]
      have hlt : zi.val < k := zi.isLt; dsimp; rw [hwk]; omega
  rw [← hw, transmission_def, transmission_def]
  rcases hw_end with hw0 | hwk
  · refine Finset.sum_lt_sum (fun z _ ↦ (hconn ⟨wi, wx⟩ z).dist_anti hle)
      ⟨⟨bi, bx⟩, Finset.mem_univ _, ?_⟩
    have := hdist0 hw0 ai ax; have := hdist0 hw0 bi bx
    have := hHconn.dist_triangle (u := ⟨wi, wx⟩) (v := ⟨ai, ax⟩) (w := ⟨bi, bx⟩)
    have := (hconn ⟨wi, wx⟩ ⟨ai, ax⟩).dist_anti hle
    have : H.dist ⟨ai, ax⟩ ⟨bi, bx⟩ = 1 := dist_eq_one_iff_adj.mpr habH; omega
  · refine Finset.sum_lt_sum (fun z _ ↦ (hconn ⟨wi, wx⟩ z).dist_anti hle)
      ⟨⟨ai, ax⟩, Finset.mem_univ _, ?_⟩
    have := hdistk hwk bi bx; have := hdistk hwk ai ax
    have := hHconn.dist_triangle (u := ⟨wi, wx⟩) (v := ⟨bi, bx⟩) (w := ⟨ai, ax⟩)
    have := (hconn ⟨wi, wx⟩ ⟨bi, bx⟩).dist_anti hle
    have : H.dist ⟨bi, bx⟩ ⟨ai, ax⟩ = 1 := dist_eq_one_iff_adj.mpr habH.symm
    have : bi.val < k := bi.isLt; omega

end MetricAndRemoteness

/-! ### 4. Connectivity Bounds and Distance-Layer Partition Embedding -/

section ConnectivityAndEmbedding

private lemma exists_mem_support_fst_eq_of_walk {k : ℕ} {bs : Fin k → ℕ}
    {a b : Σ i : Fin k, Fin (bs i)} (p : (cliqueSeqSum bs).Walk a b) (r : ℕ) :
    a.1.val ≤ r → r ≤ b.1.val → ∃ x ∈ p.support, x.1.val = r := by
  induction p with
  | nil => intro ha hb; exact ⟨_, Walk.start_mem_support _, by omega⟩
  | @cons a c b hadj q ih =>
    intro ha hb
    by_cases har : a.1.val = r
    · exact ⟨a, Walk.start_mem_support _, har⟩
    · have hc : c.1.val ≤ r := by
        rcases (cliqueSeqSum_adj_iff.mp hadj).2 with h | h | h <;> [rw [← h]; skip; skip] <;> omega
      obtain ⟨x, hx, hxr⟩ := ih hc hb
      exact ⟨x, Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ hx, hxr⟩

/-- In a `κ`-vertex-connected clique sequential sum with nonempty endpoint blocks, every interior
block has size at least `κ`. -/
theorem cliqueSeqSum_isVertexConnected_le {k κ : ℕ} {bs : Fin k → ℕ}
    (h : (cliqueSeqSum bs).IsVertexConnected κ) {r : Fin k} (hr0 : 0 < r.val)
    (hrk : r.val + 1 < k) (hbs0 : 0 < bs ⟨0, by have := r.isLt; omega⟩)
    (hbsk : 0 < bs ⟨k - 1, by have := r.isLt; omega⟩) : κ ≤ bs r := by
  by_contra! hlt
  let S : Set (Σ i : Fin k, Fin (bs i)) := {w | w.1 = r}
  let f : Fin (bs r) → Σ i : Fin k, Fin (bs i) := fun x ↦ ⟨r, x⟩
  have hfinj : Function.Injective f := fun x y hxy ↦ by simpa [f] using hxy
  have hS_eq : S = Set.range f := by
    ext ⟨j, y⟩; simp only [S, Set.mem_ofPred_eq, Set.mem_range, f]
    exact ⟨fun h ↦ by subst h; exact ⟨y, rfl⟩, fun ⟨x, hx⟩ ↦ (congrArg Sigma.fst hx).symm⟩
  have hScard : S.encard < (κ : ℕ∞) := by
    rw [hS_eq, hfinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact Nat.cast_lt.mpr hlt
  let u : Σ i : Fin k, Fin (bs i) := ⟨⟨0, by have := r.isLt; omega⟩, ⟨0, hbs0⟩⟩
  let v : Σ i : Fin k, Fin (bs i) := ⟨⟨k - 1, by have := r.isLt; omega⟩, ⟨0, hbsk⟩⟩
  have hu : u ∉ S := fun hu' ↦ by simp [S, u, Fin.ext_iff] at hu'; omega
  have hv : v ∉ S := fun hv' ↦ by simp [S, v, Fin.ext_iff] at hv'; omega
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h.isVertexReachable u v) hScard hu hv
  obtain ⟨x, hxp, hxr⟩ :=
    exists_mem_support_fst_eq_of_walk p r.val (by dsimp [u]; omega) (by dsimp [v]; omega)
  exact hp x hxp (Fin.ext hxr)

/-- A clique sequential sum `cliqueSeqSum bs` (`1 ≤ k`, positive block sizes) is
`κ`-vertex-connected whenever `κ + 1 ≤ ∑ i, bs i` and every interior block has size at least `κ`.
-/
theorem isVertexConnected_cliqueSeqSum {k κ : ℕ} {bs : Fin k → ℕ} (hk : 1 ≤ k)
    (hbs : ∀ i, 0 < bs i) (hsum : κ + 1 ≤ ∑ i : Fin k, bs i)
    (hint : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → κ ≤ bs i) :
    (cliqueSeqSum bs).IsVertexConnected κ := by
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · exact isVertexConnected_zero.mpr ⟨⟨⟨0, hk⟩, ⟨0, hbs _⟩⟩⟩
  rcases le_or_gt k 2 with hk2 | hk3
  · rw [cliqueSeqSum_eq_top_of_le_two hk2, isVertexConnected_top_iff,
      ENat.card_eq_coe_fintype_card, card_cliqueSeqSum_verts]
    exact_mod_cast hsum
  · rw [isVertexConnected_iff]
    refine ⟨by rw [ENat.card_eq_coe_fintype_card, card_cliqueSeqSum_verts]; exact_mod_cast hsum,
      fun s hs ↦ ?_⟩
    have hex_surv : ∀ i : Fin k, 0 < i.val → i.val + 1 < k →
        ∃ y : Fin (bs i), (⟨i, y⟩ : Σ j, Fin (bs j)) ∉ s := by
      intro i hi0 hik; by_contra hnone; push Not at hnone
      let f : Fin (bs i) → Σ j : Fin k, Fin (bs j) := fun y ↦ ⟨i, y⟩
      have hfinj : Function.Injective f := fun x y hxy ↦ by simpa [f] using hxy
      have hle : (bs i : ℕ∞) ≤ s.encard := by
        rw [← Fintype.card_fin (bs i), ← ENat.card_eq_coe_fintype_card, ← hfinj.encard_range]
        exact Set.encard_le_encard (by rintro _ ⟨y, rfl⟩; exact hnone y)
      exact (hint i hi0 hik).not_gt (Nat.cast_lt.mp (hle.trans_lt hs))
    let G' := (cliqueSeqSum bs).induce sᶜ
    have hadj_step : ∀ {u v : ↑(sᶜ : Set (Σ l : Fin k, Fin (bs l)))},
        u.val.1.val + 1 = v.val.1.val ∨ v.val.1.val + 1 = u.val.1.val → G'.Adj u v :=
            fun {u v} h ↦ by
      rw [induce_adj, cliqueSeqSum_adj_iff]
      refine ⟨fun heq ↦ ?_, Or.inr h⟩
      have := congrArg (fun z : Σ l : Fin k, Fin (bs l) ↦ z.1.val) heq; omega
    have hchain : ∀ (d : ℕ) {i j : Fin k} (hi0 : 0 < i.val) (hik : i.val + 1 < k)
        (hj0 : 0 < j.val) (hjk : j.val + 1 < k)
        (u v : ↑(sᶜ : Set (Σ l : Fin k, Fin (bs l)))),
        u.val.1 = i → v.val.1 = j → i.val + d = j.val → G'.Reachable u v := by
      intro d; induction d with
      | zero =>
        intro i j _ _ _ _ u v hui hvj hij
        by_cases huv : u = v
        · subst huv; exact .rfl
        · refine Adj.reachable (induce_adj.mpr (cliqueSeqSum_adj_iff.mpr ?_))
          exact ⟨fun heq ↦ huv (Subtype.ext heq),
            Or.inl (by rw [hui, hvj]; exact Fin.ext (by omega))⟩
      | succ d ih =>
        intro i j hi0 hik hj0 hjk u v hui hvj hij
        let i' : Fin k := ⟨i.val + 1, by omega⟩
        obtain ⟨y, hy⟩ := hex_surv i' (by dsimp [i']; omega) (by dsimp [i']; omega)
        let w : ↑(sᶜ : Set (Σ l : Fin k, Fin (bs l))) := ⟨⟨i', y⟩, hy⟩
        exact (hadj_step (Or.inl (by simp [hui, w, i']))).reachable.trans
          (ih (i := i') (by dsimp [i']; omega) (by dsimp [i']; omega) hj0 hjk w v rfl hvj
            (by dsimp [i']; omega))
    have hto_int : ∀ u : ↑(sᶜ : Set (Σ l : Fin k, Fin (bs l))),
        ∃ (i : Fin k) (_ : 0 < i.val) (_ : i.val + 1 < k)
          (w : ↑(sᶜ : Set (Σ l : Fin k, Fin (bs l)))), w.val.1 = i ∧ G'.Reachable u w := by
      intro u
      have hmk : ∀ {i' : Fin k}, 0 < i'.val → i'.val + 1 < k →
          (u.val.1.val + 1 = i'.val ∨ i'.val + 1 = u.val.1.val) →
          ∃ (i : Fin k) (_ : 0 < i.val) (_ : i.val + 1 < k)
            (w : ↑(sᶜ : Set (Σ l : Fin k, Fin (bs l)))),
            w.val.1 = i ∧ G'.Reachable u w := fun {i'} hi0 hik hst ↦ by
        obtain ⟨y, hy⟩ := hex_surv i' hi0 hik
        exact ⟨i', hi0, hik, ⟨⟨i', y⟩, hy⟩, rfl, (hadj_step hst).reachable⟩
      by_cases h0 : u.val.1.val = 0
      · exact hmk (i' := ⟨1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
          (Or.inl (by dsimp; omega))
      · by_cases hk1 : u.val.1.val + 1 = k
        · exact hmk (i' := ⟨k - 2, by omega⟩) (by dsimp; omega) (by dsimp; omega)
            (Or.inr (by dsimp; omega))
        · exact ⟨u.val.1, Nat.pos_of_ne_zero h0, by have := u.val.1.isLt; omega, u, rfl, .rfl⟩
    intro u v; obtain ⟨iu, hiu0, hiuk, wu, hwui, hru⟩ := hto_int u
    obtain ⟨iv, hiv0, hivk, wv, hwvi, hrv⟩ := hto_int v
    rcases le_total iu.val iv.val with hij | hji
    · exact hru.trans ((hchain (iv.val - iu.val) hiu0 hiuk hiv0 hivk wu wv hwui hwvi
        (by omega)).trans hrv.symm)
    · exact hru.trans ((hchain (iu.val - iv.val) hiv0 hivk hiu0 hiuk wv wu hwvi hwui
        (by omega)).symm.trans hrv.symm)

private lemma notMem_fst_le_of_walk_deleteEdges {k : ℕ} {bs : Fin k → ℕ} {r : ℕ}
    (F : Set (Sym2 (Σ i : Fin k, Fin (bs i))))
    (hF : ∀ {a c : Σ i : Fin k, Fin (bs i)}, a.1.val = r → c.1.val = r + 1 → s(a, c) ∈ F)
    {a b : Σ i : Fin k, Fin (bs i)} (p : ((cliqueSeqSum bs).deleteEdges F).Walk a b) :
    a.1.val ≤ r → b.1.val ≤ r := by
  induction p with
  | nil => exact id
  | @cons a c b hadj q ih =>
    intro ha; apply ih
    rcases (cliqueSeqSum_adj_iff.mp hadj.1).2 with h | h | h
    · rw [← h]; exact ha
    · by_cases har : a.1.val = r
      · exact absurd (hF har (by omega)) (deleteEdges_adj.mp hadj).2
      · omega
    · omega

/-- In a `lam`-edge-connected clique sequential sum, every pair of consecutive nonempty blocks has
product size at least `lam`. -/
theorem cliqueSeqSum_isEdgeConnected_le {k lam : ℕ} {bs : Fin k → ℕ}
    (h : (cliqueSeqSum bs).IsEdgeConnected lam) {r : ℕ} (hr : r + 1 < k)
    (hbs1 : 0 < bs ⟨r, by omega⟩) (hbs2 : 0 < bs ⟨r + 1, hr⟩) :
    lam ≤ bs ⟨r, by omega⟩ * bs ⟨r + 1, hr⟩ := by
  by_contra! hlt; let r0 : Fin k := ⟨r, by omega⟩; let r1 : Fin k := ⟨r + 1, hr⟩
  let f : Fin (bs r0) × Fin (bs r1) → Sym2 (Σ i : Fin k, Fin (bs i)) :=
    fun p ↦ s(⟨r0, p.1⟩, ⟨r1, p.2⟩)
  have hfinj : Function.Injective f := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hxy; simp only [f, Sym2.eq_iff, Sigma.mk.injEq] at hxy
    rcases hxy with ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ | ⟨⟨h1, _⟩, _⟩
    · have hx' : x₁ = x₂ := by simpa using hx
      have hy' : y₁ = y₂ := by simpa using hy
      subst hx' hy'; rfl
    · have := congrArg Fin.val h1; dsimp [r0, r1] at this; omega
  let F := Set.range f
  have hFcard : F.encard < (lam : ℕ∞) := by
    rw [hfinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]; exact Nat.cast_lt.mpr hlt
  have hFmem : ∀ {a c : Σ i : Fin k, Fin (bs i)},
      a.1.val = r → c.1.val = r + 1 → s(a, c) ∈ F := by
    rintro ⟨ai, ax⟩ ⟨ci, cx⟩ ha hc
    obtain rfl : ai = r0 := Fin.ext ha; obtain rfl : ci = r1 := Fin.ext hc; exact ⟨(ax, cx), rfl⟩
  obtain ⟨p⟩ := h ⟨r0, ⟨0, hbs1⟩⟩ ⟨r1, ⟨0, hbs2⟩⟩ hFcard
  have hbad := notMem_fst_le_of_walk_deleteEdges F hFmem p (by dsimp [r0]; omega)
  dsimp [r1] at hbad; omega

private lemma isEdgeReachable_of_induce {V : Type*} {G : SimpleGraph V} {B : Set V}
    {k : ℕ∞} (hB : (G.induce B).IsEdgeConnected k) {u v : V} (hu : u ∈ B) (hv : v ∈ B) :
    G.IsEdgeReachable k u v := by
  intro F hF; let s : Set (Sym2 B) := Sym2.map Subtype.val ⁻¹' F
  have hinj : Function.Injective (Sym2.map (Subtype.val : B → V)) := fun e₁ e₂ he ↦ by
    induction e₁ using Sym2.ind; induction e₂ using Sym2.ind
    simpa only [Sym2.map_mk, Sym2.eq_iff, Subtype.coe_inj] using he
  have hs : s.encard < k :=
    (Set.encard_le_encard_of_injOn (Set.mapsTo_preimage _ _) hinj.injOn).trans_lt hF
  obtain ⟨p⟩ := hB ⟨u, hu⟩ ⟨v, hv⟩ hs
  let hom : ((G.induce B).deleteEdges s) →g (G.deleteEdges F) :=
    { toFun := Subtype.val
      map_rel' := fun {x y} hxy ↦ deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp hxy).1,
        fun hmem ↦ (deleteEdges_adj.mp hxy).2 (by simpa [s] using hmem)⟩ }
  exact ⟨p.map hom⟩

private lemma add_one_le_add_of_le_mul_of_le_three {lam a b : ℕ} (hlam : lam ≤ 3) (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hmul : lam ≤ a * b) : lam + 1 ≤ a + b := by
  rcases eq_or_lt_of_le ha with rfl | ha2 <;>
    [omega; rcases eq_or_lt_of_le hb with rfl | hb2 <;> omega]

/-- For `lam ≤ 3`, a clique sequential sum `cliqueSeqSum bs` (`2 ≤ k`, positive block sizes) is
`lam`-edge-connected whenever every pair of adjacent blocks has product size at least `lam`. -/
theorem isEdgeConnected_cliqueSeqSum {k lam : ℕ} {bs : Fin k → ℕ} (hlam : lam ≤ 3)
    (hk : 2 ≤ k) (hbs : ∀ i, 0 < bs i) (hmul : ∀ i : Fin (k - 1),
      lam ≤ bs ⟨i.val, by have := i.isLt; omega⟩ *
        bs ⟨i.val + 1, by have := i.isLt; omega⟩) : (cliqueSeqSum bs).IsEdgeConnected lam := by
  have hadj_reach : ∀ (i : Fin (k - 1)) {u v : Σ j : Fin k, Fin (bs j)},
      (u.1.val = i.val ∨ u.1.val = i.val + 1) → (v.1.val = i.val ∨ v.1.val = i.val + 1) →
      (cliqueSeqSum bs).IsEdgeReachable lam u v := by
    intro i u v hu hv
    let i0 : Fin k := ⟨i.val, by have := i.isLt; omega⟩
    let i1 : Fin k := ⟨i.val + 1, by have := i.isLt; omega⟩
    let B : Set (Σ j : Fin k, Fin (bs j)) := {w | w.1 = i0 ∨ w.1 = i1}
    have htop : (cliqueSeqSum bs).induce B = ⊤ := by
      ext a b; rw [induce_adj, cliqueSeqSum_adj_iff, top_adj]
      refine ⟨fun h hab ↦ h.1 (congrArg Subtype.val hab),
        fun hab ↦ ⟨fun heq ↦ hab (Subtype.ext heq), ?_⟩⟩
      rcases a.property with ha | ha <;> rcases b.property with hb | hb <;>
        [exact Or.inl (ha.trans hb.symm); exact Or.inr (Or.inl (by simp [ha, hb, i0, i1]));
         exact Or.inr (Or.inr (by simp [ha, hb, i0, i1])); exact Or.inl (ha.trans hb.symm)]
    have hBeq : B ≃ Fin (bs i0) ⊕ Fin (bs i1) :=
      { toFun := fun ⟨w, hw⟩ ↦
          if h0 : w.1 = i0 then Sum.inl (h0 ▸ w.2) else Sum.inr ((hw.resolve_left h0) ▸ w.2)
        invFun := fun | Sum.inl x => ⟨⟨i0, x⟩, Or.inl rfl⟩ | Sum.inr y => ⟨⟨i1, y⟩, Or.inr rfl⟩
        left_inv := fun ⟨⟨j, z⟩, hw⟩ ↦ by
          by_cases h0 : j = i0
          · subst h0; simp
          · have h1 : j = i1 := hw.resolve_left h0; subst h1; simp [h0]
        right_inv := fun
          | Sum.inl x => by simp
          | Sum.inr y => by simp [Fin.ne_of_val_ne (by simp [i0, i1] : i1.val ≠ i0.val)] }
    have hvc : ((cliqueSeqSum bs).induce B).IsVertexConnected lam := by
      rw [htop, isVertexConnected_top_iff, ENat.card_congr hBeq,
        ENat.card_eq_coe_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      exact_mod_cast add_one_le_add_of_le_mul_of_le_three hlam (hbs i0) (hbs i1) (hmul i)
    exact isEdgeReachable_of_induce hvc.isEdgeConnected (hu.imp Fin.ext Fin.ext)
      (hv.imp Fin.ext Fin.ext)
  have hchain : ∀ (d : ℕ) {i j : Fin k} (u : Fin (bs i)) (v : Fin (bs j)),
      i.val + d = j.val → (cliqueSeqSum bs).IsEdgeReachable lam ⟨i, u⟩ ⟨j, v⟩ := by
    intro d; induction d with
    | zero =>
      intro i j u v hij; have hi := i.isLt; obtain rfl : i = j := Fin.ext (by omega)
      by_cases hik : i.val + 1 < k
      · exact hadj_reach ⟨i.val, by omega⟩ (Or.inl rfl) (Or.inl rfl)
      · exact hadj_reach ⟨i.val - 1, by omega⟩ (Or.inr (by dsimp; omega))
          (Or.inr (by dsimp; omega))
    | succ d ih =>
      intro i j u v hij
      let i' : Fin k := ⟨i.val + 1, by omega⟩; let w : Fin (bs i') := ⟨0, hbs i'⟩
      exact (hadj_reach ⟨i.val, by omega⟩ (Or.inl rfl) (Or.inr rfl)).trans
        (ih w v (by dsimp [i']; omega))
  rintro ⟨i, x⟩ ⟨j, y⟩; rcases le_total i.val j.val with hij | hji
  · exact hchain (j.val - i.val) x y (by omega)
  · exact (hchain (i.val - j.val) y x (by omega)).symm

private lemma exists_dist_eq_of_walk_le {V : Type*} {G : SimpleGraph V} {u a w : V}
    (q : G.Walk a w) {i : ℕ} (ha : G.dist u a ≤ i) (hi : i ≤ G.dist u w) :
    ∃ x : V, G.dist u x = i := by
  induction q with
  | nil => exact ⟨_, le_antisymm ha hi⟩
  | @cons a c b hadj q' ih =>
    by_cases heq : G.dist u a = i
    · exact ⟨a, heq⟩
    · have hstep := hadj.diff_dist_adj (u := u); exact ih (by omega) hi

/-- Every connected finite simple graph `G` with root vertex `v₀` embeds as a spanning subgraph of
a clique sequential sum `cliqueSeqSum bs` indexed by its distance layers from `v₀`, with
`bs 0 = 1`, exact layer coordinates `(e x).1.val = G.dist v₀ x`, and identical transmission at
`v₀`. -/
theorem Connected.exists_iso_le_cliqueSeqSum_of_dist {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (v₀ : V) :
    ∃ (k : ℕ) (bs : Fin k → ℕ) (e : V ≃ Σ i : Fin k, Fin (bs i)),
      1 ≤ k ∧ (∀ i, 0 < bs i) ∧ (∀ h0 : 0 < k, bs ⟨0, h0⟩ = 1) ∧ (e v₀).1.val = 0 ∧
        (∀ x : V, (e x).1.val = G.dist v₀ x) ∧ G.map e ≤ cliqueSeqSum bs ∧
        G.transmission v₀ = (cliqueSeqSum bs).transmission (e v₀) := by
  classical
  have : Nonempty V := ⟨v₀⟩
  let dmax : ℕ := Finset.univ.sup fun x : V ↦ G.dist v₀ x; let k : ℕ := dmax + 1
  let L : Fin k → Finset V := fun i ↦ Finset.univ.filter fun x : V ↦ G.dist v₀ x = i.val
  let bs : Fin k → ℕ := fun i ↦ (L i).card
  have hle_dmax : ∀ x : V, G.dist v₀ x ≤ dmax :=
    fun x ↦ Finset.le_sup (f := fun y : V ↦ G.dist v₀ y) (Finset.mem_univ x)
  have hdmax_att : ∃ w : V, G.dist v₀ w = dmax := by
    obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ (fun x : V ↦ G.dist v₀ x)
      Finset.univ_nonempty
    exact ⟨w, le_antisymm (hle_dmax w) (Finset.sup_le fun y hy ↦ hw y hy)⟩
  have hbs_pos : ∀ i : Fin k, 0 < bs i := by
    intro i; obtain ⟨w, hw⟩ := hdmax_att; obtain ⟨p⟩ := hG v₀ w
    obtain ⟨x, hx⟩ := exists_dist_eq_of_walk_le p (by simp)
      (hw.symm ▸ Nat.lt_succ_iff.mp i.isLt)
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hbs0 : bs ⟨0, Nat.succ_pos dmax⟩ = 1 := by
    have hL0 : L ⟨0, Nat.succ_pos dmax⟩ = {v₀} := by
      ext x; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        hG.dist_eq_zero_iff]; exact eq_comm
    dsimp only [bs]; rw [hL0, Finset.card_singleton]
  have hmk : ∀ {i₁ i₂ : Fin k}, i₁ = i₂ → ∀ {x : V} (h₁ : x ∈ L i₁) (h₂ : x ∈ L i₂),
      (⟨i₁, ⟨x, h₁⟩⟩ : Σ j, L j) = ⟨i₂, ⟨x, h₂⟩⟩ := by rintro _ _ rfl _ _ _; rfl
  let e_layer : V ≃ Σ i : Fin k, L i :=
    { toFun := fun x ↦ ⟨⟨G.dist v₀ x, Nat.lt_succ_of_le (hle_dmax x)⟩,
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩⟩⟩
      invFun := fun p ↦ p.2.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨i, ⟨x, hx⟩⟩ ↦ hmk (Fin.ext (Finset.mem_filter.mp hx).2) _ _ }
  let e : V ≃ Σ i : Fin k, Fin (bs i) :=
    e_layer.trans (Equiv.sigmaCongrRight fun i ↦ (L i).equivFin)
  have he_fst : ∀ x : V, (e x).1.val = G.dist v₀ x := fun _ ↦ rfl
  have he_v0 : (e v₀).1.val = 0 := by rw [he_fst, dist_self]
  have hle_graph : G.map e ≤ cliqueSeqSum bs := by
    rintro u v ⟨hne, x, y, hadj, rfl, rfl⟩; rw [cliqueSeqSum_adj_iff]; refine ⟨hne, ?_⟩
    have hdiff := hadj.diff_dist_adj (u := v₀)
    have hnz : G.dist v₀ x ≠ 0 ∨ G.dist v₀ y ≠ 0 := by
      by_contra h0; push Not at h0; obtain ⟨hx0, hy0⟩ := h0
      rw [hG.dist_eq_zero_iff] at hx0 hy0; exact hadj.ne (hx0.symm.trans hy0)
    have hx := he_fst x; have hy := he_fst y
    rcases hdiff with h | h | h
    · exact Or.inl (Fin.ext (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have htr : G.transmission v₀ = (cliqueSeqSum bs).transmission (e v₀) := by
    rw [transmission_def, transmission_def]
    refine Fintype.sum_equiv e (fun x ↦ G.dist v₀ x)
      (fun u ↦ (cliqueSeqSum bs).dist (e v₀) u) fun x ↦ ?_
    by_cases hxv : x = v₀
    · subst hxv; simp
    · have hexv : e v₀ ≠ e x := fun h ↦ hxv (e.injective h).symm
      have hpos : 0 < G.dist v₀ x := hG.pos_dist_of_ne (Ne.symm hxv)
      have hne_fst : (e v₀).1 ≠ (e x).1 := Fin.ne_of_val_ne (by rw [he_v0, he_fst]; omega)
      rw [dist_cliqueSeqSum hbs_pos, ite_eq_right hexv, ite_eq_right hne_fst, he_v0, he_fst]; simp
  exact ⟨k, bs, e, Nat.succ_pos dmax, hbs_pos, fun _ ↦ hbs0, he_v0, he_fst, hle_graph, htr⟩

end ConnectivityAndEmbedding

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Sharpness witness for vertex connectivity: `cliqueSeqSum ![1, 2, 2, 1]` is
`2`-vertex-connected but not `3`-vertex-connected. -/
theorem isVertexConnected_two_cliqueSeqSum_witness :
    let bs : Fin 4 → ℕ := ![1, 2, 2, 1]
    (cliqueSeqSum bs).IsVertexConnected 2 ∧ ¬ (cliqueSeqSum bs).IsVertexConnected 3 := by
  intro bs
  refine ⟨isVertexConnected_cliqueSeqSum (by decide) (fun i ↦ by fin_cases i <;> decide)
    (by decide) (fun i hi0 hik ↦ ?_), fun h3 ↦ ?_⟩
  · have hi : i = 1 ∨ i = 2 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
    rcases hi with rfl | rfl <;> decide
  · have hle := cliqueSeqSum_isVertexConnected_le h3 (r := 1) (by decide) (by decide)
      (by decide) (by decide)
    norm_num [bs] at hle

/-- Sharpness witness for edge connectivity: `cliqueSeqSum ![1, 3, 1, 3]` is `3`-edge-connected
(despite having cut-block size `1`) but not `4`-edge-connected. -/
theorem isEdgeConnected_three_cliqueSeqSum_witness :
    let bs : Fin 4 → ℕ := ![1, 3, 1, 3]
    (cliqueSeqSum bs).IsEdgeConnected 3 ∧ ¬ (cliqueSeqSum bs).IsEdgeConnected 4 := by
  intro bs
  refine ⟨isEdgeConnected_cliqueSeqSum (by decide) (by decide)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide), fun h4 ↦ ?_⟩
  have hle := cliqueSeqSum_isEdgeConnected_le h4 (r := 0) (by decide) (by decide) (by decide)
  norm_num [bs] at hle

/-- Non-vacuity witness for `cliqueSeqSum_remoteness_lt_of_addEdge`: adding an edge between the
singleton endpoints of `cliqueSeqSum ![1, 2, 2, 1]` strictly reduces remoteness. -/
theorem cliqueSeqSum_remoteness_drop_witness :
    let bs : Fin 4 → ℕ := ![1, 2, 2, 1]
    let u0 : Σ i : Fin 4, Fin (bs i) := ⟨0, ⟨0, by decide⟩⟩
    let u3 : Σ i : Fin 4, Fin (bs i) := ⟨3, ⟨0, by decide⟩⟩
    let H : SimpleGraph (Σ i : Fin 4, Fin (bs i)) := cliqueSeqSum bs ⊔ SimpleGraph.edge u0 u3
    cliqueSeqSum bs ≤ H ∧ cliqueSeqSum bs ≠ H ∧ H.remoteness < (cliqueSeqSum bs).remoteness := by
  intro bs u0 u3 H
  have hbs : ∀ i : Fin 4, 0 < bs i := fun i ↦ by fin_cases i <;> decide
  have hle : cliqueSeqSum bs ≤ H := le_sup_left
  have hne : cliqueSeqSum bs ≠ H := fun heq ↦ by
    have hadj : (cliqueSeqSum bs).Adj u0 u3 := by
      rw [heq]; exact Or.inr (by simp [SimpleGraph.edge_adj, u0, u3])
    simp [cliqueSeqSum_adj_iff, u0, u3] at hadj
  have hmax : ∀ w : Σ i : Fin 4, Fin (bs i),
      (cliqueSeqSum bs).transmission w = (cliqueSeqSum bs).maxTransmission → bs w.1 = 1 := by
    intro w hw
    rcases fst_eq_zero_or_eq_sub_one_of_transmission_eq_maxTransmission hbs hw with h | h
    · rw [(Fin.ext h : w.1 = 0)]; rfl
    · rw [(Fin.ext h : w.1 = 3)]; rfl
  exact ⟨hle, hne, cliqueSeqSum_remoteness_lt_of_addEdge (by decide) hbs hmax hle hne⟩

end Witnesses

end SimpleGraph
