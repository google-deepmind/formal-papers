/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Wheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Pseudowheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.WheelSystems
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.InducedPathExtraction
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.ConnectedSetUnionAttach
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.WheelSystemBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.MinimalConnectedIsPath
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.TwoPathsHole
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PrismBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203Prelim
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm203AntipathTools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.KiteTailBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Claim3Tools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212EndgameTools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.FirstTargetInducedPathInConnectedSet
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_3
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S02.Thm_2_10
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212RunParity
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212OnlyTwoComplete
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.HoleArithmetic
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S17.Thm_17_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S20.Thm_20_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S21.Thm_21_1
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Statements.S15.Thm_15_7
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.PathGlue
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm212Claim5Antipath

/-!
# 21.2 — the named steps of the printed proof

The printed proof of **21.2** (printed pp. 131–135) is one of the
longest in the paper.  It runs:

* an unnumbered opening claim **(1)**;
* the construction of the path `x_{t+1}-p₁-⋯-p_m`, with the extremal choice *"choose such a
  path such that if possible, every member of `Y` has a neighbour in
  `A_{t−1} ∪ {x_{t+1}, p₁,…,p_m}`"*;
* claims **(2)** and **(3)**;
* the extension of that path to `x_{t+1}-p₁-⋯-p_n` containing neighbours of all of `X_t`,
  and the choice of the indices `i` and `s`;
* claims **(4)**–**(9)** and the concluding paragraph.

This module splits that argument into the six pieces the printed proof itself marks out, so
that `PaperLib.PerfectGraph.Statements.S21.Thm_21_2` is the paper's own chaining of them.  Every
definition below records the printed sentence it renders.

Encoding conventions: a path is the list of its vertices, the
paper's `p₁,…,p_m` are the entries of the list `p` (so `p_k` is `p[k-1]`), and the printed
path `x_{t+1}-p₁-⋯-p_m` is the Lean list `x (t + 1) :: p`.
-/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm212

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Wheels PaperLib.PerfectGraph.Types.Wheels.SPGT
open PaperLib.PerfectGraph.Types.Pseudowheels PaperLib.PerfectGraph.Types.Pseudowheels.SPGT
open PaperLib.PerfectGraph.Types.WheelSystems PaperLib.PerfectGraph.Types.WheelSystems.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.Types.RousselRubio.SPGT PaperLib.PerfectGraph.Types.TriangleCatching.SPGT
open PaperLib.PerfectGraph.ProofLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The standing hypothesis package of **21.2**, verbatim from the statement:
*"Let `G ∈ F₇`, and let `Y ⊆ V(G)`, such that there do not exist `X, P` so that `(X, Y, P)` is
a pseudowheel.  Let `(z, A₀)` be a frame, and let `x₀,…,x_{t+1}` be a wheel system with hub
`Y`, and with `t ≥ 2`.  Define `Xᵢ, Aᵢ` as usual.  Suppose that `x_{t+1}` has no neighbour in
`A_{t−1}`; and moreover that at most one member of `Y` has no neighbour in
`A_{t−1} ∪ {x_{t+1}}`, and any such vertex has a neighbour in `A_t`."* -/
def Setup (G : SimpleGraph V) (Y : Set V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) : Prop :=
  InF7 G ∧
  (¬ ∃ (X : Set V) (P : List V), IsPseudowheel G X Y P) ∧
  IsFrame G z A₀ ∧
  2 ≤ t ∧
  IsHubForWheelSystem G z A₀ x (t + 1) Y ∧
  VertexAnticomplete G (x (t + 1)) (wheelSystemA G z A₀ x (t - 1)) ∧
  Set.Subsingleton
    {y ∈ Y | VertexAnticomplete G y
      (wheelSystemA G z A₀ x (t - 1) ∪ {x (t + 1)})} ∧
  (∀ y ∈ Y,
    VertexAnticomplete G y (wheelSystemA G z A₀ x (t - 1) ∪ {x (t + 1)}) →
      ∃ a ∈ wheelSystemA G z A₀ x t, G.Adj y a)

/-- The conclusion of **21.2**: *"Then there is a wheel in `G` with hub `Y`."* -/
def Concl (G : SimpleGraph V) (Y : Set V) : Prop := ∃ C : List V, IsWheel G C Y

/-- The path built in the paragraph after claim (1):

PAPER: *"Since `x_{t+1}` has a neighbour in `A_t` and none in `A_{t−1}`, there is a path from
`x_{t+1}` to `A_{t−1}` with interior in `A_t \ A_{t−1}`.  Hence there is a path
`x_{t+1}-p₁-⋯-p_m` such that `p₁,…,p_m ∈ A_t \ A_{t−1}` and `p_m` is the unique vertex of this
path with a neighbour in `A_{t−1}`.  (Hence `m ≥ 1`, and `p_m` is `X_{t−1}`-complete.)"*

The printed path is the Lean list `x (t + 1) :: p`; *"`p_m` is the unique vertex of this path
with a neighbour in `A_{t−1}`"* is the last clause (`x_{t+1}` itself has no such neighbour by
the hypothesis of 21.2, so quantifying over the entries of `p` is the whole content). -/
def GoodPath (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) (p : List V) :
    Prop :=
  IsPathList G (x (t + 1) :: p) ∧ p ≠ [] ∧
  (∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t ∧ v ∉ wheelSystemA G z A₀ x (t - 1)) ∧
  (∀ (k : ℕ) (hk : k < p.length),
    (∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj (p[k]'hk) a) ↔ k + 1 = p.length)

/-- *"every member of `Y` has a neighbour in `A_{t−1} ∪ {x_{t+1}, p₁,…,p_m}`"* — the property
by which the path of `GoodPath` is chosen *"if possible"*, and the content of claim (3). -/
def SpanY (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) (Y : Set V)
    (p : List V) : Prop :=
  ∀ y ∈ Y, ∃ a : V,
    (a ∈ wheelSystemA G z A₀ x (t - 1) ∨ a = x (t + 1) ∨ a ∈ p) ∧ G.Adj y a

/-- Claim **(1)**: *"There do not exist `xᵢ, x_j ∈ X_t` joined by an odd path
`xᵢ-x_{t+1}-P-x_j` of length ≥ 5 such that `xᵢ, x_j ∈ X_t` and `P` has interior in `A_t`."*

The printed path is `x i :: x (t+1) :: P` where `P` lists `p₁,…,p_n, x j`; *"`P` has interior
in `A_t`"* is therefore *"every entry of `P` other than `x j` lies in `A_t`"*. -/
def NoOddLeapPath (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) : Prop :=
  ¬ ∃ (i j : ℕ) (P : List V), i ≤ t ∧ j ≤ t ∧
      IsPathFrom G (x i :: x (t + 1) :: P) (x i) (x j) ∧
      Odd (pathLength (x i :: x (t + 1) :: P)) ∧
      5 ≤ pathLength (x i :: x (t + 1) :: P) ∧
      (∀ v ∈ P, v ≠ x j → v ∈ wheelSystemA G z A₀ x t)

/-- Claim **(2)**: *"We may assume that one of `x₀,…,x_t` is nonadjacent to both
`x_{t+1}, p₁`."* -/
def Claim2 (G : SimpleGraph V) (x : ℕ → V) (t : ℕ) (p : List V) : Prop :=
  ∃ s ≤ t, ¬ G.Adj (x s) (x (t + 1)) ∧ ∃ p₁ : V, p.head? = some p₁ ∧ ¬ G.Adj (x s) p₁

/-- The paragraph after claim (3):

PAPER: *"Since `x_t, p_m` have neighbours in `A_{t−1}` and none of `x_{t+1}, p₁,…,p_{m−1}` have
neighbours in `A_{t−1}`, we can extend the path `x_{t+1}-p₁-⋯-p_m` to a path
`x_{t+1}-p₁-⋯-p_m-p_{m+1}-⋯-p_n` containing neighbours of all members of `X_t`.  By (2), we can
choose `i` with `2 ≤ i ≤ n` maximum such that some vertex of `X_t` is nonadjacent to all of
`x_{t+1}, p₁,…,p_{i−1}`; and choose `s` with `0 ≤ s ≤ t` such that `x_s` is nonadjacent to all
of `x_{t+1}, p₁,…,p_{i−1}`.  Since every vertex in `X_t` has a neighbour in
`{x_{t+1}, p₁,…,p_n}`, it follows from the maximality of `i` that every vertex in `X_t` is
adjacent to one of `x_{t+1}, p₁,…,p_i`."*

Here `q` is the extended list `p₁,…,p_n` (so `p <+: q`), and
`(x (t + 1) :: q).take i = [x_{t+1}, p₁,…,p_{i−1}]`,
`(x (t + 1) :: q).take (i + 1) = [x_{t+1}, p₁,…,p_i]`. -/
def Extended (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ)
    (p q : List V) (i s : ℕ) : Prop :=
  p <+: q ∧
  IsPathList G (x (t + 1) :: q) ∧
  (∀ v ∈ q, v ∈ wheelSystemA G z A₀ x t) ∧
  (∀ j ≤ t, ∃ w ∈ x (t + 1) :: q, G.Adj (x j) w) ∧
  2 ≤ i ∧ i ≤ q.length ∧ s ≤ t ∧
  (∀ w ∈ (x (t + 1) :: q).take i, ¬ G.Adj (x s) w) ∧
  (∀ j ≤ t, ∃ w ∈ (x (t + 1) :: q).take (i + 1), G.Adj (x j) w)

/-- Auxiliary: the family of *candidate* paths minimised over in `exists_goodPath_aux`.  A
candidate is an induced path `x_{t+1}-p₁-⋯-p_k` with all of `p₁,…,p_k` in `A_t`, whose last
vertex either lies in `A_{t−1}` or has a neighbour there. -/
private def Cand (G : SimpleGraph V) (z : V) (A₀ : Set V) (x : ℕ → V) (t : ℕ) (p : List V) :
    Prop :=
  IsPathList G (x (t + 1) :: p) ∧ p ≠ [] ∧
  (∀ v ∈ p, v ∈ wheelSystemA G z A₀ x t) ∧
  (∃ a ∈ wheelSystemA G z A₀ x (t - 1), ∃ v : V,
    p.getLast? = some v ∧ (v = a ∨ G.Adj v a))

omit [Fintype V] [DecidableEq V] in
theorem getLast?_take_succ (l : List V) (k : ℕ) (hk : k < l.length) :
    (l.take (k + 1)).getLast? = some (l[k]'hk) := by
  simpa using PathBasics.getLast?_slice l (i := 0) (j := k) (Nat.zero_le _) hk

omit [DecidableEq V] [Fintype V] in
/-- **Existence of the path of the paragraph after claim (1)**, without the extremal clause:

PAPER: *"Since `x_{t+1}` has a neighbour in `A_t` and none in `A_{t−1}`, there is a path from
`x_{t+1}` to `A_{t−1}` with interior in `A_t \ A_{t−1}`.  Hence there is a path
`x_{t+1}-p₁-⋯-p_m` such that `p₁,…,p_m ∈ A_t \ A_{t−1}` and `p_m` is the unique vertex of this
path with a neighbour in `A_{t−1}`."*

Implemented as the paper's *"hence"*: take a shortest candidate path.  A candidate exists
because `A_t` is connected, contains `A_{t−1} ⊇ A₀ ≠ ∅` and a neighbour of `x_{t+1}`, while
`x_{t+1} ∉ A_t` (it is adjacent to `z`).  Minimality then forces both *"`p₁,…,p_m ∉ A_{t−1}`"*
and *"`p_m` is the unique vertex with a neighbour in `A_{t−1}`"*: any earlier vertex with a
neighbour in `A_{t−1}` would give a strictly shorter candidate. -/
private theorem exists_goodPath_aux [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V}
    {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t) :
    ∃ p : List V, GoodPath G z A₀ x t p := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨-, -, hframe, ht, hhub, hxt1, -, -⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hcond2 := hws.2.2.2.2.1
  have hcond4 := hws.2.2.2.2.2.2
  -- `A₀ ⊆ A_{t−1}`, by condition 2 of the wheel system at index `t`.
  obtain ⟨B, hB0, hBcon, -, hBz, hBX⟩ := hcond2 t ht (by omega)
  have hA₀A1 : A₀ ⊆ wheelSystemA G z A₀ x (t - 1) := fun v hv =>
    WheelSystemBasics.mem_wheelSystemA_of_witness hB0 hBcon hBz hBX (hB0 hv)
  obtain ⟨c, hcA₀⟩ := hframe.1
  have hcA1 : c ∈ wheelSystemA G z A₀ x (t - 1) := hA₀A1 hcA₀
  have hcAt : c ∈ wheelSystemA G z A₀ x t :=
    WheelSystemBasics.wheelSystemA_mono (by omega) hcA1
  -- *"`x_{t+1}` has a neighbour in `A_t`"*, by condition 2 at index `t + 1`.
  obtain ⟨B', hB'0, hB'con, ⟨b, hbB', hxb⟩, hB'z, hB'X⟩ := hcond2 (t + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at hB'X
  have hbAt : b ∈ wheelSystemA G z A₀ x t :=
    WheelSystemBasics.mem_wheelSystemA_of_witness hB'0 hB'con hB'z hB'X hbB'
  -- `x_{t+1} ∉ A_t`, since `z` is adjacent to it and `A_t` has no neighbour of `z`.
  have hxnotAt : x (t + 1) ∉ wheelSystemA G z A₀ x t := fun hm =>
    WheelSystemBasics.wheelSystemA_no_nbr hm (hcond4 (t + 1) le_rfl)
  -- An induced path from `x_{t+1}` to `c ∈ A_{t−1}` through `A_t`.
  have hAtcon : ConnectedSet G (wheelSystemA G z A₀ x t) :=
    WheelSystemBasics.connectedSet_wheelSystemA hframe.1
  have hScon : ConnectedSet G (wheelSystemA G z A₀ x t ∪ {x (t + 1)}) :=
    ConnectedSetUnionAttach.connectedSet_union_singleton hAtcon ⟨b, hbAt, hxb⟩
  obtain ⟨q, hq, hqS⟩ := InducedPathExtraction.exists_isPathFrom_of_connected hScon
    (Set.mem_union_right _ rfl) (Set.mem_union_left _ hcAt)
  -- Split off the head `x_{t+1}`.
  obtain ⟨r, hr⟩ : ∃ r : List V, q = x (t + 1) :: r := by
    rcases q with _ | ⟨w, l⟩
    · exact absurd hq.2.1 (by simp)
    · exact ⟨l, by rw [show w = x (t + 1) by simpa using hq.2.1]⟩
  subst hr
  have hrne : r ≠ [] := by
    rintro rfl
    have hcx : x (t + 1) = c := by simpa using hq.2.2
    exact hxnotAt (hcx ▸ hcAt)
  have hrlast : r.getLast? = some c := by
    have hgl := hq.2.2
    rwa [List.getLast?_cons_of_ne_nil hrne] at hgl
  -- `r` is a candidate.
  have hcandr : Cand G z A₀ x t r := by
    refine ⟨hq.1, hrne, ?_, c, hcA1, c, hrlast, Or.inl rfl⟩
    intro v hv
    rcases hqS v (List.mem_cons_of_mem _ hv) with hvAt | hvx
    · exact hvAt
    · exact absurd (by simpa using hq.1.2.1) (by
        simp only [Set.mem_singleton_iff] at hvx
        subst hvx
        simp only [not_and]
        exact fun hcon => absurd hv hcon)
  -- Choose a candidate of minimum length.
  have hexn : ∃ n : ℕ, ∃ p : List V, Cand G z A₀ x t p ∧ p.length = n :=
    ⟨r.length, r, hcandr, rfl⟩
  obtain ⟨p, hpc, hpn⟩ := Nat.find_spec hexn
  have hmin : ∀ w : List V, Cand G z A₀ x t w → p.length ≤ w.length := by
    intro w hw
    rw [hpn]
    exact Nat.find_min' hexn ⟨w, hw, rfl⟩
  obtain ⟨hppath, hpne, hpAt, a₀, ha₀, v₀, hv₀last, hv₀⟩ := hpc
  have hplen0 : 0 < p.length := by
    rcases p with _ | ⟨w, l⟩
    · exact absurd rfl hpne
    · simp
  -- Adjacency along `x_{t+1} :: p`.
  have hadj0 : G.Adj (x (t + 1)) (p[0]'hplen0) := by
    have := PathBasics.path_adj_succ hppath (i := 0) (by simpa using hplen0)
    simpa using this
  have hadjp : ∀ (k : ℕ) (hk : k + 1 < p.length),
      G.Adj (p[k]'(by omega)) (p[k + 1]'hk) := by
    intro k hk
    have := PathBasics.path_adj_succ hppath (i := k + 1) (by simp; omega)
    simpa using this
  have hlastgen : ∀ (k : ℕ) (hk : k < p.length), k + 1 = p.length →
      p.getLast? = some (p[k]'hk) := by
    intro k hk hkeq
    have hgl := getLast?_take_succ p k hk
    rwa [hkeq, List.take_length] at hgl
  -- Truncating a candidate at any position where the next vertex is in `A_{t−1}`.
  have htrunc : ∀ (k : ℕ) (hk : k < p.length),
      (∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj (p[k]'hk) a) → k + 1 = p.length := by
    intro k hk ha
    by_contra hne
    obtain ⟨a, haA1, hpa⟩ := ha
    have hlt : k + 1 < p.length := by omega
    have hcandw : Cand G z A₀ x t (p.take (k + 1)) := by
      refine ⟨?_, ?_, ?_, a, haA1, p[k]'hk, getLast?_take_succ p k hk, Or.inr hpa⟩
      · exact PathBasics.isPathList_take hppath (k := k + 2) (by omega)
      · simp only [ne_eq, List.take_eq_nil_iff, not_or]
        exact ⟨by omega, hpne⟩
      · exact fun w hw => hpAt w (List.take_subset _ _ hw)
    have := hmin _ hcandw
    rw [List.length_take] at this
    omega
  -- No vertex of `p` lies in `A_{t−1}`.
  have hnotA1 : ∀ (k : ℕ) (hk : k < p.length),
      (p[k]'hk) ∉ wheelSystemA G z A₀ x (t - 1) := by
    intro k hk hmem
    rcases k with _ | k'
    · exact hxt1 _ hmem hadj0
    · have hadjk : G.Adj (p[k']'(by omega)) (p[k' + 1]'hk) := hadjp k' hk
      have := htrunc k' (by omega) ⟨_, hmem, hadjk⟩
      omega
  -- Hence the last vertex of `p` genuinely has a neighbour in `A_{t−1}`.
  have hlastnbr : ∀ (k : ℕ) (hk : k < p.length), k + 1 = p.length →
      ∃ a ∈ wheelSystemA G z A₀ x (t - 1), G.Adj (p[k]'hk) a := by
    intro k hk hkeq
    have hveq : v₀ = p[k]'hk := by
      have hgl := hlastgen k hk hkeq
      rw [hgl] at hv₀last
      exact (Option.some.inj hv₀last).symm
    rcases hv₀ with heq | hadj
    · exact absurd (by rw [← hveq, heq]; exact ha₀ : (p[k]'hk) ∈ _) (hnotA1 k hk)
    · exact ⟨a₀, ha₀, by rw [← hveq]; exact hadj⟩
  refine ⟨p, hppath, hpne, ?_, ?_⟩
  · intro w hw
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    exact ⟨hpAt _ hw, hnotA1 k hk⟩
  · intro k hk
    exact ⟨htrunc k hk, hlastnbr k hk⟩

omit [DecidableEq V] [Fintype V] in
/-- **Construction of the path, with its extremal choice** (printed p. 131, the paragraph
following claim (1)):

*"Since `x_{t+1}` has a neighbour in `A_t` and none in `A_{t−1}`, there is a path from
`x_{t+1}` to `A_{t−1}` with interior in `A_t \ A_{t−1}`.  Hence there is a path
`x_{t+1}-p₁-⋯-p_m` such that `p₁,…,p_m ∈ A_t \ A_{t−1}` and `p_m` is the unique vertex of this
path with a neighbour in `A_{t−1}`. …  Choose such a path such that if possible, every member
of `Y` has a neighbour in `A_{t−1} ∪ {x_{t+1}, p₁,…,p_m}`."*

The *"if possible"* is discharged by cases: if some good path spans `Y` in that sense, take
it; otherwise the extremal clause is vacuous and any good path (`exists_goodPath_aux`) will
do. -/
theorem exists_goodPath [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V} {x : ℕ → V}
    {t : ℕ} (h : Setup G Y z A₀ x t) :
    ∃ p : List V, GoodPath G z A₀ x t p ∧
      ((∃ q : List V, GoodPath G z A₀ x t q ∧ SpanY G z A₀ x t Y q) →
        SpanY G z A₀ x t Y p) := by
  classical
  have := Fintype.ofFinite V
  by_cases hex : ∃ q : List V, GoodPath G z A₀ x t q ∧ SpanY G z A₀ x t Y q
  · obtain ⟨q, hq, hs⟩ := hex
    exact ⟨q, hq, fun _ => hs⟩
  · obtain ⟨p, hp⟩ := exists_goodPath_aux h
    exact ⟨p, hp, fun hc => absurd hc hex⟩

omit [DecidableEq V] [Fintype V] in
/-- **Claim (1)** of the printed proof (printed p. 131). -/
theorem claim1 [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (h : Setup G Y z A₀ x t) :
    NoOddLeapPath G z A₀ x t := by
  have := Fintype.ofFinite V
  classical
  rintro ⟨i, j, P, hi, hj, hL, hLodd, hL5, hPAt⟩
  obtain ⟨hG, -, hframe, ht, hhub, hxt₁A, -, -⟩ := h
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hBerge : Berge G := hG.1.1.1.1
  let A := wheelSystemA G z A₀ x (t - 1)
  have hAcon : ConnectedSet G A :=
    WheelSystemBasics.connectedSet_wheelSystemA hframe.1
  have hxiA : ∃ a ∈ A, G.Adj (x i) a :=
    Thm203Prelim.exists_nbr_wheelSystemA hframe hws (by omega) (by omega) (by omega)
  have hxjA : ∃ a ∈ A, G.Adj (x j) a :=
    Thm203Prelim.exists_nbr_wheelSystemA hframe hws (by omega) (by omega) (by omega)
  have hxiNotA : x i ∉ A := Thm203Prelim.x_notMem_wheelSystemA hws (by omega)
  have hxjNotA : x j ∉ A := Thm203Prelim.x_notMem_wheelSystemA hws (by omega)
  have hEndsNe : x i ≠ x j := PathBasics.isPathFrom_ends_ne hL (by omega)
  have hEndsNonadj : ¬ G.Adj (x i) (x j) := by
    have hlen : 3 ≤ (x i :: x (t + 1) :: P).length := by
      rw [PathBasics.pathLength_eq] at hL5
      omega
    have hn := PathBasics.path_ends_not_adj hL.1 hlen
    have hpos : 0 < (x i :: x (t + 1) :: P).length := by simp
    have hzero : (x i :: x (t + 1) :: P)[0]'hpos = x i := by simp
    have hlast : (x i :: x (t + 1) :: P)[(x i :: x (t + 1) :: P).length - 1]'(by omega) =
        x j := PathBasics.getElem_last_of_getLast? hL.2.2 hpos
    rw [hzero, hlast] at hn
    exact hn
  obtain ⟨S, hS, hSint⟩ :=
    MinimalConnectedIsPath.exists_path_interior_in hAcon hxiNotA hxjNotA hxiA hxjA
  have hS3 : 3 ≤ S.length :=
    MinimalConnectedIsPath.three_le_length_of_not_adj hS hEndsNe hEndsNonadj
  have hzS : z ∉ S := by
    intro hz
    by_cases hzi : z = x i
    · exact (hws.2.2.1 i (by omega)).2 hzi.symm
    by_cases hzj : z = x j
    · exact (hws.2.2.1 j (by omega)).2 hzj.symm
    have hzint : z ∈ SPGT.interior S :=
      (PathBasics.mem_interior_iff_of_pathFrom hS).2 ⟨hz, hzi, hzj⟩
    exact Thm203Prelim.z_notMem_wheelSystemA hws (by omega) (hSint z hzint)
  have hSeven : Even (pathLength S) := by
    by_cases hS4 : 4 ≤ S.length
    · have hclose : Even (S.length + 1) :=
        PrismBasics.even_of_path_closed_by_vertex hBerge hS hS4 hzS
          (hws.2.2.2.2.2.2 i (by omega)) (hws.2.2.2.2.2.2 j (by omega))
          (fun v hv => WheelSystemBasics.wheelSystemA_no_nbr (hSint v hv))
      obtain ⟨r, hr⟩ := hclose
      refine ⟨r - 1, ?_⟩
      rw [PathBasics.pathLength_eq]
      omega
    · have hlen : S.length = 3 := by omega
      rw [PathBasics.pathLength_eq, hlen]
      decide
  have hpar : ¬ Even (pathLength (x i :: x (t + 1) :: P) + pathLength S) := by
    intro he
    obtain ⟨a, ha⟩ := hLodd
    obtain ⟨b, hb⟩ := hSeven
    obtain ⟨c, hc⟩ := he
    omega
  have hlinked := TwoPathsHole.interiors_linked hBerge hL hS (by
      rw [PathBasics.pathLength_eq] at hL5
      omega) hS3 hpar
  have hPpath : IsPathList G P := by
    have hpos : 0 < P.length := by
      rw [PathBasics.pathLength_eq] at hL5
      simp only [List.length_cons] at hL5
      omega
    have hd := PathBasics.isPathList_drop hL.1 (k := 2) (by simpa using hpos)
    simpa using hd
  have hPlen : 4 ≤ P.length := by
    rw [PathBasics.pathLength_eq] at hL5
    simp only [List.length_cons] at hL5
    omega
  have hPne : P ≠ [] := by intro he; rw [he] at hPlen; simp at hPlen
  have hPlast : P.getLast? = some (x j) := by
    have hlast := hL.2.2
    simpa [List.getLast?_cons_of_ne_nil hPne] using hlast
  have hxjLast : P[P.length - 1]'(by omega) = x j :=
    PathBasics.getElem_last_of_getLast? hPlast (by omega)
  have hxt₁NotA : x (t + 1) ∉ A :=
    Thm203Prelim.x_notMem_wheelSystemA hws (by omega)
  have hBridge :
      (∃ v ∈ P, v ≠ x j ∧ v ∈ A) ∨
        ∃ v ∈ P, v ≠ x j ∧ ∃ a ∈ A, G.Adj v a := by
    rcases hlinked with ⟨v, hvL, hvS⟩ | ⟨v, hvL, a, haS, hva⟩
    · have hvA := hSint v hvS
      have hvEnds := (PathBasics.mem_interior_iff_of_pathFrom hL).1 hvL
      rcases List.mem_cons.mp hvEnds.1 with hvi | hvrest
      · exact absurd hvi hvEnds.2.1
      rcases List.mem_cons.mp hvrest with hvt | hvP
      · exact absurd (hvt.symm ▸ hvA) hxt₁NotA
      exact Or.inl ⟨v, hvP, hvEnds.2.2, hvA⟩
    · have haA := hSint a haS
      have hvEnds := (PathBasics.mem_interior_iff_of_pathFrom hL).1 hvL
      rcases List.mem_cons.mp hvEnds.1 with hvi | hvrest
      · exact absurd hvi hvEnds.2.1
      rcases List.mem_cons.mp hvrest with hvt | hvP
      · subst hvt
        exact absurd hva (hxt₁A a haA)
      exact Or.inr ⟨v, hvP, hvEnds.2.2, a, haA, hva⟩
  have hLink :
      ({v : V | v ∈ P} ∩ A).Nonempty ∨
        ∃ v ∈ ({v : V | v ∈ P} : Set V), ∃ a ∈ A, G.Adj v a := by
    rcases hBridge with ⟨v, hvP, -, hvA⟩ | ⟨v, hvP, -, a, haA, hva⟩
    · exact Or.inl ⟨v, hvP, hvA⟩
    · exact Or.inr ⟨v, hvP, a, haA, hva⟩
  have hPcon : ConnectedSet G {v : V | v ∈ P} :=
    InducedPathExtraction.connectedSet_setOf_mem_of_isPathList hPpath
  have hFcon : ConnectedSet G (({v : V | v ∈ P} : Set V) ∪ A) :=
    ConnectedSetUnionAttach.connectedSet_union hPcon hAcon hLink
  have hp₁A : P[0]'(by omega) ∉ A := by
    intro hpA
    have hadj := PathBasics.path_adj_succ hL.1 (i := 1) (by simp; omega)
    have hadj' : G.Adj (x (t + 1)) (P[0]'(by omega)) := by simpa using hadj
    exact hxt₁A _ hpA hadj'
  have hexk : ∃ k : ℕ, ∃ hk : k + 1 < P.length,
      ((P[k]'(by omega)) ∈ A ∨ ∃ a ∈ A, G.Adj (P[k]'(by omega)) a) := by
    rcases hBridge with ⟨v, hvP, hvj, hvA⟩ | ⟨v, hvP, hvj, a, haA, hva⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvP
      have hk' : k + 1 < P.length := by
        have hklt : k < P.length := by get_elem_tactic
        by_contra hnot
        have hkeq : k = P.length - 1 := by omega
        apply hvj
        rw [← hxjLast]
        exact hPpath.2.1.getElem_inj_iff.mpr hkeq
      exact ⟨k, hk', Or.inl hvA⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvP
      have hk' : k + 1 < P.length := by
        have hklt : k < P.length := by get_elem_tactic
        by_contra hnot
        have hkeq : k = P.length - 1 := by omega
        apply hvj
        rw [← hxjLast]
        exact hPpath.2.1.getElem_inj_iff.mpr hkeq
      exact ⟨k, hk', Or.inr ⟨a, haA, hva⟩⟩
  let k := Nat.find hexk
  obtain ⟨hkBound, hkSpec⟩ := Nat.find_spec hexk
  have hkMin : ∀ r < k, ¬ (∃ hr : r + 1 < P.length,
      ((P[r]'(by omega)) ∈ A ∨ ∃ a ∈ A, G.Adj (P[r]'(by omega)) a)) := by
    intro r hr
    exact Nat.find_min hexk hr
  have hpkNotA : P[k]'(by omega) ∉ A := by
    intro hpkA
    have hkpos : 0 < k := by
      by_contra hk0
      have hkeq : k = 0 := by omega
      exact hp₁A (by simpa only [hkeq] using hpkA)
    have hpred : k - 1 + 1 < P.length := by omega
    have hadj := PathBasics.path_adj_succ hPpath (i := k - 1) (by omega)
    have hidx : k - 1 + 1 = k := by omega
    have hadj' : G.Adj (P[k - 1]'(by omega)) (P[k]'(by omega)) := by
      simpa only [hidx] using hadj
    exact hkMin (k - 1) (by omega) ⟨hpred, Or.inr ⟨P[k]'(by omega), hpkA, hadj'⟩⟩
  obtain ⟨a, haA, hpka⟩ := hkSpec.resolve_left hpkNotA
  have hpkNeXj : P[k]'(by omega) ≠ x j := by
    rw [← hxjLast]
    exact PathBasics.path_ne_of_ne_index hPpath (by omega) (by omega) (by omega)
  have hpkAt : P[k]'(by omega) ∈ wheelSystemA G z A₀ x t :=
    (hPAt _ (List.getElem_mem (by omega)) hpkNeXj)
  have hpkComplete : VertexComplete G (P[k]'(by omega)) (wheelSystemX x (t - 1)) :=
    Thm203Prelim.vertexComplete_of_nbr_of_notMem hframe hws (by omega)
      (WheelSystemBasics.wheelSystemA_no_nbr hpkAt) hpkNotA ⟨a, haA, hpka⟩
  have hit : i = t := by
    by_contra hne
    have hadj := hpkComplete (x i) ⟨i, by omega, rfl⟩
    have hnadj := PathBasics.path_not_adj_of_gap hL.1
      (i := 0) (j := k + 2) (by simp) (by simp; omega) (by omega) (by omega)
    apply hnadj
    simpa using hadj.symm
  have hjlt : j ≤ t - 1 := by
    by_contra hne
    have hjt : j = t := by omega
    exact hEndsNe (by rw [hit, hjt])
  have hpkxj := hpkComplete (x j) ⟨j, hjlt, rfl⟩
  have hkLast : k + 2 = P.length := by
    have hadj : G.Adj (P[k]'(by omega)) (P[P.length - 1]'(by omega)) := by
      rwa [hxjLast]
    rcases (PathBasics.path_adj_iff hPpath (by omega) (by omega)).1 hadj with hh | hh
    · omega
    · omega
  have hxtxt₁ : G.Adj (x t) (x (t + 1)) := by
    have hadj := PathBasics.path_adj_succ hL.1 (i := 0) (by simp)
    simpa [hit] using hadj
  have hp₁NeXj : P[0]'(by omega) ≠ x j := by
    rw [← hxjLast]
    exact PathBasics.path_ne_of_ne_index hPpath (by omega) (by omega) (by omega)
  have hp₁NonadjXj : ¬ G.Adj (P[0]'(by omega)) (x j) := by
    rw [← hxjLast]
    exact PathBasics.path_not_adj_of_gap hPpath (by omega) (by omega) (by omega) (by omega)
  have hp₁NonadjXt : ¬ G.Adj (P[0]'(by omega)) (x t) := by
    have hn := PathBasics.path_not_adj_of_gap hL.1
      (i := 0) (j := 2) (by simp) (by simp; omega) (by omega) (by omega)
    intro hadj
    apply hn
    simpa [hit] using hadj.symm
  have hxjNonadjXt : ¬ G.Adj (x j) (x t) := by
    have hn := PathBasics.path_ends_not_adj hL.1 (by simp; omega)
    have hlast : (x i :: x (t + 1) :: P)[(x i :: x (t + 1) :: P).length - 1]'(by simp) =
        x j := PathBasics.getElem_last_of_getLast? hL.2.2 (by simp)
    intro hadj
    apply hn
    have hadj' : G.Adj (x i) (x j) := by
      rw [hit]
      exact hadj.symm
    simpa only [List.getElem_cons_zero, hlast] using hadj'
  let T : Set V := {z, x (t + 1), x t}
  let F : Set V := {v : V | v ∈ P} ∪ A
  have hTtri : IsTriangle G T := by
    have hzne1 : z ≠ x (t + 1) := (hws.2.2.1 (t + 1) le_rfl).2.symm
    have hznet : z ≠ x t := (hws.2.2.1 t (by omega)).2.symm
    have hne12 : x (t + 1) ≠ x t := hxtxt₁.ne.symm
    refine ⟨Set.ncard_eq_three.mpr ⟨z, x (t + 1), x t, hzne1, hznet, hne12, rfl⟩, ?_⟩
    intro u hu v hv huv
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact hws.2.2.2.2.2.2 (t + 1) le_rfl
    · exact hws.2.2.2.2.2.2 t (by omega)
    · exact (hws.2.2.2.2.2.2 (t + 1) le_rfl).symm
    · exact (huv rfl).elim
    · exact hxtxt₁.symm
    · exact (hws.2.2.2.2.2.2 t (by omega)).symm
    · exact hxtxt₁
    · exact (huv rfl).elim
  have hFTA : F ⊆ Tᶜ := by
    intro v hv hvT
    rcases hv with hvP | hvA
    · simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hvT
      rcases hvT with hvz | hvxt₁ | hvxt
      · have hzP : z ∈ P := hvz ▸ hvP
        by_cases he : z = x j
        · exact (hws.2.2.1 j (by omega)).2 he.symm
        · exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega)
            ((hPAt z hzP he))
      · have hxt₁P : x (t + 1) ∈ P := hvxt₁ ▸ hvP
        exact (List.nodup_cons.mp (List.nodup_cons.mp hL.1.2.1).2).1 hxt₁P
      · have hn := (List.nodup_cons.mp hL.1.2.1).1
        rw [hit] at hn
        have hxtP : x t ∈ P := hvxt ▸ hvP
        exact hn (List.mem_cons_of_mem _ hxtP)
    · simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hvT
      rcases hvT with hvz | hvxt₁ | hvxt
      · exact Thm203Prelim.z_notMem_wheelSystemA hws (by omega) (hvz ▸ hvA)
      · exact Thm203Prelim.x_notMem_wheelSystemA hws le_rfl (hvxt₁ ▸ hvA)
      · exact Thm203Prelim.x_notMem_wheelSystemA hws (by omega) (hvxt ▸ hvA)
  have hzUnique : ∀ f ∈ F, G.Adj z f → f = x j := by
    intro f hf hzf
    rcases hf with hfP | hfA
    · by_cases he : f = x j
      · exact he
      · exact absurd hzf (WheelSystemBasics.wheelSystemA_no_nbr (hPAt f hfP he))
    · exact absurd hzf (WheelSystemBasics.wheelSystemA_no_nbr hfA)
  have hxt₁Unique : ∀ f ∈ F, G.Adj (x (t + 1)) f → f = P[0]'(by omega) := by
    intro f hf hadj
    rcases hf with hfP | hfA
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hfP
      have hadj' : G.Adj
          ((x i :: x (t + 1) :: P)[1]'(by simp))
          ((x i :: x (t + 1) :: P)[r + 2]'(by simp; omega)) := by simpa using hadj
      rcases (PathBasics.path_adj_iff hL.1 (by simp) (by simp; omega)).1 hadj' with he | he
      · have : r = 0 := by omega
        subst r
        rfl
      · omega
    · exact absurd hadj (hxt₁A f hfA)
  have hxtNoP : ∀ f ∈ P, ¬ G.Adj (x t) f := by
    intro f hfP
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hfP
    have hn := PathBasics.path_not_adj_of_gap hL.1
      (i := 0) (j := r + 2) (by simp) (by simp; omega) (by omega) (by omega)
    simpa [hit] using hn
  have hcatch : Catches G F T := by
    refine ⟨hTtri, hFcon, Set.disjoint_left.mpr hFTA, ?_⟩
    intro v hv
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨x j, Or.inl (PathBasics.getLast_mem hPlast),
        hws.2.2.2.2.2.2 j (by omega)⟩
    · have hadj := PathBasics.path_adj_succ hL.1 (i := 1) (by simp; omega)
      exact ⟨P[0]'(by omega), Or.inl (List.getElem_mem _), by simpa using hadj⟩
    · obtain ⟨a, ha, hxa⟩ :=
        Thm203Prelim.exists_nbr_wheelSystemA hframe hws (i := t) (k := t - 1)
          (by omega) (by omega) (by omega)
      exact ⟨a, Or.inr ha, hxa⟩
  have hAtMostOne : ∀ f ∈ F, (G.neighborSet f ∩ T).ncard ≤ 1 := by
    intro f hf
    apply (Set.ncard_le_one (Set.toFinite _)).2
    intro u hu v hv
    obtain ⟨hfu, huT⟩ := hu
    obtain ⟨hfv, hvT⟩ := hv
    have hfu' : G.Adj f u := by simpa only [SimpleGraph.mem_neighborSet] using hfu
    have hfv' : G.Adj f v := by simpa only [SimpleGraph.mem_neighborSet] using hfv
    simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at huT hvT
    rcases hf with hfP | hfA
    · have hft : ¬ G.Adj (x t) f := hxtNoP f hfP
      rcases huT with rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl
      · rfl
      · have he1 := hzUnique f (Or.inl hfP) hfu'.symm
        have he2 := hxt₁Unique f (Or.inl hfP) hfv'.symm
        exact absurd (he1.symm.trans he2) hp₁NeXj.symm
      · exact (hft (by simpa using hfv'.symm)).elim
      · have he1 := hxt₁Unique f (Or.inl hfP) hfu'.symm
        have he2 := hzUnique f (Or.inl hfP) hfv'.symm
        exact absurd (he1.symm.trans he2) hp₁NeXj
      · rfl
      · exact (hft (by simpa using hfv'.symm)).elim
      · exact (hft (by simpa using hfu'.symm)).elim
      · exact (hft (by simpa using hfu'.symm)).elim
      · rfl
    · have hnz : ¬ G.Adj z f := WheelSystemBasics.wheelSystemA_no_nbr hfA
      have hnx : ¬ G.Adj (x (t + 1)) f := hxt₁A f hfA
      rcases huT with rfl | rfl | rfl <;> rcases hvT with rfl | rfl | rfl
      · rfl
      · exact (hnz hfu'.symm).elim
      · exact (hnz hfu'.symm).elim
      · exact (hnz hfv'.symm).elim
      · rfl
      · exact (hnx hfu'.symm).elim
      · exact (hnz hfv'.symm).elim
      · exact (hnx hfv'.symm).elim
      · rfl
  rcases _root_.PaperLib.PerfectGraph.Statements.S17.SPGT.thm_17_1 G hG T hTtri F hFTA hcatch with
    href | htwo
  · obtain ⟨a₁, a₂, a₃, b₁, b₂, b₃, hTeq, hbF, href⟩ := href
    have hzT : z ∈ ({a₁, a₂, a₃} : Set V) := by rw [← hTeq]; simp [T]
    have hxT : x (t + 1) ∈ ({a₁, a₂, a₃} : Set V) := by rw [← hTeq]; simp [T]
    obtain ⟨bz, hbz, bx, hbx, hzbz, hxbx, hbzbx⟩ :=
      PaperLib.PerfectGraph.Thm203Assembly.reflection_pair href hzT hxT
        (hws.2.2.1 (t + 1) le_rfl).2.symm
    have hbzj := hzUnique bz (hbF hbz) hzbz
    have hbxp := hxt₁Unique bx (hbF hbx) hxbx
    exact hp₁NonadjXj (by simpa [hbzj, hbxp] using hbzbx.symm)
  · obtain ⟨f, hfF, hf2⟩ := htwo
    have hf1 := hAtMostOne f hfF
    omega

omit [DecidableEq V] [Fintype V] in
/-- **Claim (2)** of the printed proof (printed p. 132): *"We may assume that one of
`x₀,…,x_t` is nonadjacent to both `x_{t+1}, p₁`."*  The *"we may assume"* is the printed
alternative that *"`x₀,…,x_{t+1}` is a `Y`-square, and the theorem holds by 20.1"*, i.e. the
conclusion of 21.2 itself. -/
theorem claim2 [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V} {A₀ : Set V} {x : ℕ → V} {t : ℕ}
    (h : Setup G Y z A₀ x t) {p : List V} (hp : GoodPath G z A₀ x t p) :
    Concl G Y ∨ Claim2 G x t p := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨hG, -, hframe, ht, hhub, hxt₁A, -, -⟩ := h
  obtain ⟨hppath, hpne, hpAt, hpattach⟩ := hp
  have hws : IsWheelSystem G z A₀ x (t + 1) := hhub.1
  have hBerge : Berge G := hG.1.1.1.1
  let A := wheelSystemA G z A₀ x (t - 1)
  let X := wheelSystemX x t
  have hplen : 0 < p.length := List.length_pos_of_ne_nil hpne
  let p₁ : V := p[0]'hplen
  have hp₁head : p.head? = some p₁ := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hplen]
  have hp₁mem : p₁ ∈ p := List.getElem_mem hplen
  have hp₁At : p₁ ∈ wheelSystemA G z A₀ x t := (hpAt p₁ hp₁mem).1
  have hp₁NotA : p₁ ∉ A := (hpAt p₁ hp₁mem).2
  have hxt₁p₁ : G.Adj (x (t + 1)) p₁ := by
    have hadj := PathBasics.path_adj_succ hppath (i := 0) (by simp [hplen])
    simpa [p₁] using hadj
  have hXanti : AnticonnectedSet G X :=
    Thm203Prelim.anticonnected_wheelSystemX hws t (by omega)
  have hxt₁NotX : x (t + 1) ∉ X := by
    rintro ⟨j, hj, he⟩
    exact KiteTailBasics.hub_last_ne hhub hj he
  have hp₁NotX : p₁ ∉ X := by
    rintro ⟨j, hj, he⟩
    exact WheelSystemBasics.wheelSystemA_no_nbr hp₁At
      (by simpa [he] using hws.2.2.2.2.2.2 j (by omega))
  have hxt₁NC : ¬ VertexComplete G (x (t + 1)) X :=
    hws.2.2.2.2.2.1 (t + 1) (by omega) le_rfl
  have hp₁NC : ¬ VertexComplete G p₁ X :=
    WheelSystemBasics.wheelSystemA_no_complete hp₁At
  have hxt₁NC' : ∃ w ∈ X, ¬ G.Adj (x (t + 1)) w := by
    by_contra hn
    apply hxt₁NC
    intro w hw
    by_contra hnadj
    exact hn ⟨w, hw, hnadj⟩
  have hp₁NC' : ∃ w ∈ X, ¬ G.Adj p₁ w := by
    by_contra hn
    apply hp₁NC
    intro w hw
    by_contra hnadj
    exact hn ⟨w, hw, hnadj⟩
  obtain ⟨Q, hQ, hQint⟩ :=
    InducedPathExtraction.exists_antipath_interior_in hXanti hxt₁NotX hp₁NotX
      hxt₁NC' hp₁NC'
  have hQNotA : ∀ w ∈ Q, w ∉ A := by
    intro w hw hwA
    by_cases hw₁ : w = x (t + 1)
    · exact Thm203Prelim.x_notMem_wheelSystemA hws (j := t + 1) le_rfl (hw₁ ▸ hwA)
    by_cases hwp : w = p₁
    · exact hp₁NotA (hwp ▸ hwA)
    have hwint : w ∈ SPGT.interior Q :=
      (PathBasics.mem_interior_iff_of_pathFrom hQ).2 ⟨hw, by simp [hw₁],
        by simp [hwp]⟩
    obtain ⟨j, hj, he⟩ := hQint w hwint
    exact Thm203Prelim.x_notMem_wheelSystemA hws (j := j) (by omega) (he ▸ hwA)
  have hQintA : ∀ w ∈ SPGT.interior Q, ∃ a ∈ A, G.Adj w a := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := hQint w hw
    exact Thm203Prelim.exists_nbr_wheelSystemA hframe hws (by omega) (by omega) (by omega)
  have hQintz : ∀ w ∈ SPGT.interior Q, G.Adj z w := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := hQint w hw
    exact hws.2.2.2.2.2.2 j (by omega)
  rcases Nat.even_or_odd (pathLength Q) with hQeven | hQodd
  · have hzNotP₁ : z ≠ p₁ := by
      intro he
      exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega) (he ▸ hp₁At)
    have hzQ : ∀ w ∈ Q, w ≠ p₁ → G.Adj z w := by
      intro w hw hwp
      by_cases hwxt : w = x (t + 1)
      · simpa [hwxt] using hws.2.2.2.2.2.2 (t + 1) le_rfl
      · exact hQintz w ((PathBasics.mem_interior_iff_of_pathFrom hQ).2
          ⟨hw, by simp [hwxt], by simp [hwp]⟩)
    have hzNotQ : z ∉ Q := by
      intro hzQmem
      exact G.irrefl (hzQ z hzQmem hzNotP₁)
    let R := z :: Q.reverse
    have hR : IsAntipathFrom G R z (x (t + 1)) := by
      have hQr := PathBasics.isAntipathFrom_reverse hQ
      apply PathAttach.isPathFrom_cons hQr
      · rw [SimpleGraph.compl_adj]
        exact ⟨hzNotP₁, WheelSystemBasics.wheelSystemA_no_nbr hp₁At⟩
      · simpa [R] using hzNotQ
      · intro w hw hwp
        rw [SimpleGraph.compl_adj]
        intro hc
        exact hc.2 (hzQ w (by simpa using hw) hwp)
    let T : Set V := A ∪ {w : V | w ∈ p.tail}
    have hMemTail : ∀ {w : V}, w ∈ p.tail →
        ∃ j : ℕ, ∃ hj : j < p.length, 1 ≤ j ∧ p[j]'hj = w := by
      intro w hw
      cases p with
      | nil => exact absurd hw (by simp)
      | cons a l =>
          simp only [List.tail_cons] at hw
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
          exact ⟨j + 1, by simp; omega, by omega, by simp⟩
    have hGetElemTail : ∀ (j : ℕ) (hj : j < p.length), 1 ≤ j → p[j]'hj ∈ p.tail := by
      intro j hj hj1
      cases p with
      | nil => simp at hj
      | cons a l =>
          cases j with
          | zero => omega
          | succ k =>
              simp
    have hAcon : ConnectedSet G A :=
      WheelSystemBasics.connectedSet_wheelSystemA hframe.1
    have hTcon : ConnectedSet G T := by
      by_cases htail : p.tail = []
      · simpa [T, htail] using hAcon
      · have htailpos : 0 < p.tail.length := List.length_pos_of_ne_nil htail
        have htailPath : IsPathList G p.tail := by
          have hd := PathBasics.isPathList_drop hppath (k := 2) (by simp at htailpos ⊢; omega)
          simpa using hd
        have htailCon : ConnectedSet G {w : V | w ∈ p.tail} :=
          InducedPathExtraction.connectedSet_setOf_mem_of_isPathList htailPath
        have hlen2 : 2 ≤ p.length := by
          simp [List.length_tail] at htailpos; omega
        let pm : V := p[p.length - 1]'(by omega)
        have hpmTail : pm ∈ p.tail := by
          exact hGetElemTail (p.length - 1) (by omega) (by omega)
        obtain ⟨a, ha, hpma⟩ := (hpattach (p.length - 1) (by omega)).mpr (by omega)
        exact ConnectedSetUnionAttach.connectedSet_union hAcon htailCon
          (Or.inr ⟨a, ha, pm, hpmTail, hpma.symm⟩)
    have hzT : z ∉ T := by
      rintro (hzA | hzTail)
      · exact Thm203Prelim.z_notMem_wheelSystemA hws (by omega) hzA
      · have hzp : z ∈ p := List.mem_of_mem_tail hzTail
        exact Thm203Prelim.z_notMem_wheelSystemA hws (i := t) (by omega)
          ((hpAt z hzp).1)
    have hzTAnti : ∀ a ∈ T, ¬ G.Adj z a := by
      intro a ha
      rcases ha with ha | ha
      · exact WheelSystemBasics.wheelSystemA_no_nbr ha
      · exact WheelSystemBasics.wheelSystemA_no_nbr
          ((hpAt a (List.mem_of_mem_tail ha)).1)
    have hxt₁TAnti : ∀ a ∈ T, ¬ G.Adj (x (t + 1)) a := by
      intro a ha
      rcases ha with ha | ha
      · exact hxt₁A a ha
      · obtain ⟨j, hj, hj1, hje⟩ := hMemTail ha
        have hn := PathBasics.path_not_adj_of_gap hppath
          (i := 0) (j := j + 1) (by simp) (by simp; omega) (by omega) (by omega)
        intro hadj
        apply hn
        simpa only [List.getElem_cons_zero, List.getElem_cons_succ, hje] using hadj
    have hp₁NotTail : p₁ ∉ p.tail := by
      intro hpTail
      obtain ⟨j, hj, hj1, hje⟩ := hMemTail hpTail
      have hpNodup : p.Nodup := (List.nodup_cons.mp hppath.2.1).2
      have hje' : p[j]'hj = p[0]'hplen := by simpa [p₁] using hje
      have : j = 0 := hpNodup.getElem_inj_iff.mp hje'
      omega
    have hQTails : ∀ w ∈ Q, w ∉ p.tail := by
      intro w hw hwTail
      by_cases hwp : w = p₁
      · exact hp₁NotTail (hwp ▸ hwTail)
      · have hwAt := (hpAt w (List.mem_of_mem_tail hwTail)).1
        exact WheelSystemBasics.wheelSystemA_no_nbr hwAt (hzQ w hw hwp)
    have hRT : ∀ w ∈ R, w ∉ T := by
      intro w hw hwT
      rcases hwT with hwA | hwTail
      · rcases List.mem_cons.mp hw with hwz | hwQ
        · exact Thm203Prelim.z_notMem_wheelSystemA hws (by omega) (hwz ▸ hwA)
        · exact hQNotA w (by simpa using hwQ) hwA
      · rcases List.mem_cons.mp hw with hwz | hwQ
        · exact hzT (Or.inr (hwz ▸ hwTail))
        · exact hQTails w (by simpa using hwQ) hwTail
    have hRintT : ∀ w ∈ SPGT.interior R, ∃ a ∈ T, G.Adj w a := by
      intro w hw
      have hwdata := (PathBasics.mem_interior_iff_of_pathFrom hR).1 hw
      have hwQ : w ∈ Q := by
        rcases List.mem_cons.mp hwdata.1 with hwz | hwQr
        · exact absurd hwz hwdata.2.1
        · simpa using hwQr
      by_cases hwp : w = p₁
      · subst w
        by_cases hlen : p.length = 1
        · obtain ⟨a, ha, hadj⟩ := (hpattach 0 hplen).mpr (by omega)
          exact ⟨a, Or.inl ha, by simpa [p₁] using hadj⟩
        · have hlen2 : 2 ≤ p.length := by omega
          let p₂ : V := p[1]'(by omega)
          have hp₂Tail : p₂ ∈ p.tail := hGetElemTail 1 (by omega) (by omega)
          have hadj := PathBasics.path_adj_succ hppath (i := 1) (by simp; omega)
          exact ⟨p₂, Or.inr hp₂Tail, by simpa [p₁, p₂] using hadj⟩
      · have hwint : w ∈ SPGT.interior Q :=
          (PathBasics.mem_interior_iff_of_pathFrom hQ).2
            ⟨hwQ, by simpa using hwdata.2.2, by simp [hwp]⟩
        obtain ⟨a, ha, hadj⟩ := hQintA w hwint
        exact ⟨a, Or.inl ha, hadj⟩
    have hRodd : Odd (pathLength R) := by
      obtain ⟨d, hd⟩ := hQeven
      refine ⟨d, ?_⟩
      rw [PathBasics.pathLength_cons, List.length_reverse, PathBasics.pathLength_eq] at *
      have hQpos := PathBasics.path_length_pos hQ.1
      omega
    have hRlen : pathLength R = 3 :=
      Thm203AntipathTools.antipath_length_three_of_odd hG.1.1 hTcon hR hRodd
        (hws.2.2.2.2.2.2 (t + 1) le_rfl) hRT hzTAnti hxt₁TAnti hRintT
    have hQlen : pathLength Q = 2 := by
      have hrevlen : Q.reverse.length = 3 := by
        simpa only [R, PathBasics.pathLength_cons] using hRlen
      rw [List.length_reverse] at hrevlen
      rw [PathBasics.pathLength_eq]
      have hQpos := PathBasics.path_length_pos hQ.1
      omega
    have hQlength : Q.length = 3 := by
      rw [PathBasics.pathLength_eq] at hQlen
      omega
    let q : V := Q[1]'(by omega)
    have hQzero : Q[0]'(by omega) = x (t + 1) :=
      PathBasics.getElem_zero_of_head? hQ.2.1 (by omega)
    have hQtwo : Q[2]'(by omega) = p₁ := by
      have hh := PathBasics.getElem_last_of_getLast? hQ.2.2 (by omega)
      simpa [hQlength] using hh
    have hqInt : q ∈ SPGT.interior Q := by
      apply (PathBasics.mem_interior_iff_of_pathFrom hQ).2
      refine ⟨List.getElem_mem (by omega), ?_, ?_⟩
      · intro he
        have he' : Q[0]'(by omega) = Q[1]'(by omega) := by
          rw [hQzero]
          simpa [q] using he.symm
        exact (by omega : (0 : ℕ) ≠ 1) (hQ.1.2.1.getElem_inj_iff.mp he')
      · intro he
        have he' : Q[1]'(by omega) = Q[2]'(by omega) := by
          rw [hQtwo]
          simpa [q] using he
        exact (by omega : (1 : ℕ) ≠ 2) (hQ.1.2.1.getElem_inj_iff.mp he')
    obtain ⟨s, hs, hq⟩ := hQint q hqInt
    have hqxt₁ : ¬ G.Adj q (x (t + 1)) := by
      have hadj := PathBasics.path_adj_succ hQ.1 (i := 0) (by omega)
      rw [SimpleGraph.compl_adj] at hadj
      exact fun h => hadj.2 (by simpa only [hQzero, q] using h.symm)
    have hqp₁ : ¬ G.Adj q p₁ := by
      have hadj := PathBasics.path_adj_succ hQ.1 (i := 1) (by omega)
      rw [SimpleGraph.compl_adj] at hadj
      exact fun h => hadj.2 (by simpa only [q, hQtwo] using h)
    exact Or.inr ⟨s, hs, by simpa [← hq] using hqxt₁,
      p₁, hp₁head, by simpa [← hq] using hqp₁⟩
  · have hp₁Nbr : ∃ a ∈ A, G.Adj p₁ a := by
      rcases Thm203AntipathTools.exists_end_nbr_of_odd_antipath hBerge
          (WheelSystemBasics.connectedSet_wheelSystemA hframe.1)
          (Thm203Prelim.z_notMem_wheelSystemA hws (by omega))
          (fun a ha => WheelSystemBasics.wheelSystemA_no_nbr ha)
          hQ hQodd hxt₁p₁ hQNotA hQintA hQintz with hleft | hright
      · obtain ⟨a, ha, hadj⟩ := hleft
        exact (hxt₁A a ha hadj).elim
      · exact hright
    have hplen1 : p.length = 1 := by
      have hh := (hpattach 0 hplen).mp (by simpa [p₁] using hp₁Nbr)
      omega
    have hp₁Complete : VertexComplete G p₁ (wheelSystemX x (t - 1)) :=
      Thm203Prelim.vertexComplete_of_nbr_of_notMem hframe hws (by omega)
        (WheelSystemBasics.wheelSystemA_no_nbr hp₁At) hp₁NotA hp₁Nbr
    have hp₁xt : ¬ G.Adj p₁ (x t) := by
      intro hadj
      apply WheelSystemBasics.wheelSystemA_no_complete hp₁At
      rintro w ⟨j, hj, rfl⟩
      by_cases hjt : j = t
      · simpa [hjt] using hadj
      · exact hp₁Complete (x j) ⟨j, by omega, rfl⟩
    by_cases htxt₁ : G.Adj (x t) (x (t + 1))
    · left
      have hYSquare : IsYSquare G z A₀ x (t + 1) Y := by
        refine ⟨hws, hhub.2.1, hhub.2.2.1, ⟨?_, ?_⟩,
          hhub.2.2.2.2.2.1, hhub.2.2.2.2.2.2, by omega, ?_, ?_, ?_⟩
        · intro hzY
          exact (hhub.2.2.2.1 z hzY).2 rfl
        · intro i hi hxiY
          by_cases hie : i = t + 1
          · exact KiteTailBasics.hub_last_notMem hhub (hie ▸ hxiY)
          · exact G.irrefl (hhub.2.2.2.2.2.1 i (by omega) (x i) hxiY)
        · simpa only [Nat.add_sub_cancel] using htxt₁.symm
        · rw [show t + 1 - 2 = t - 1 by omega]; exact hxt₁A
        · refine ⟨p₁, ?_, hxt₁p₁.symm, ?_⟩
          · simpa only [Nat.add_sub_cancel] using hp₁At
          · rw [show t + 1 - 2 = t - 1 by omega]; exact hp₁Nbr
      exact (_root_.PaperLib.PerfectGraph.Statements.S20.SPGT.thm_20_1 G hG z A₀ hframe Y
        hhub.2.2.2.1 hhub.2.1 hhub.2.2.1
        (Or.inr ⟨x, t + 1, hYSquare⟩)).2
    · exact Or.inr ⟨t, le_rfl, htxt₁, p₁, hp₁head, fun hadj => hp₁xt hadj.symm⟩

omit [DecidableEq V] [Fintype V] in
/-- PAPER (21.2(3), p. 132): the set `A_{t-1} ∪ {p_j,…,p_m}` is
connected, since the last vertex of the path has a neighbour in `A_{t-1}`. -/
theorem goodPath_suffix_connected [Finite V] {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t)
    {p : List V} (hp : GoodPath G z A₀ x t p) (k : ℕ) :
    ConnectedSet G (wheelSystemA G z A₀ x (t - 1) ∪ {v | v ∈ p.drop k}) := by
  classical
  have := Fintype.ofFinite V
  have hA : ConnectedSet G (wheelSystemA G z A₀ x (t - 1)) :=
    WheelSystemBasics.connectedSet_wheelSystemA h.2.2.1.1
  by_cases hk : k < p.length
  · have hpath : IsPathList G (p.drop k) := by
      have hh := PathBasics.isPathList_drop hp.1 (k := k + 1) (by simp; omega)
      simpa using hh
    have hlast : (p.drop k).getLast? = some (p[p.length - 1]'(by omega)) := by
      rw [List.getLast?_drop, ite_eq_right (by omega), List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by omega)]
    obtain ⟨a, ha, hadj⟩ := (hp.2.2.2 (p.length - 1) (by omega)).mpr (by omega)
    exact ConnectedSetUnionAttach.connectedSet_union hA
      (InducedPathExtraction.connectedSet_setOf_mem_of_isPathList hpath)
      (Or.inr ⟨a, ha, _, PathBasics.getLast_mem hlast, hadj.symm⟩)
  · simpa [List.drop_eq_nil_of_le (by omega : p.length ≤ k)] using hA

omit [DecidableEq V] [Fintype V] in
/-- PAPER (21.2(3), p. 132): "all other members of `Y` have neighbours
in `{x_{t+1}} ∪ A_{t-1}`." Thus a path meeting the exceptional `y` meets all of `Y`. -/
theorem spanY_of_exceptional_neighbor {G : SimpleGraph V} {Y : Set V} {z : V}
    {A₀ : Set V} {x : ℕ → V} {t : ℕ} (h : Setup G Y z A₀ x t)
    {y : V} (hy : y ∈ Y)
    (hyno : VertexAnticomplete G y (wheelSystemA G z A₀ x (t - 1) ∪ {x (t + 1)}))
    {r : List V} (hyr : ∃ a ∈ r, G.Adj y a) : SpanY G z A₀ x t Y r := by
  classical
  intro w hw
  by_cases hwe : w = y
  · obtain ⟨a, ha, hya⟩ := hyr
    exact ⟨a, Or.inr (Or.inr ha), by simpa [hwe] using hya⟩
  · have hn : ¬ VertexAnticomplete G w
        (wheelSystemA G z A₀ x (t - 1) ∪ {x (t + 1)}) := by
      intro hn
      exact hwe (h.2.2.2.2.2.2.1 ⟨hw, hn⟩ ⟨hy, hyno⟩)
    simp only [VertexAnticomplete, not_forall, not_not, exists_prop] at hn
    obtain ⟨a, ha, hwa⟩ := hn
    exact ⟨a, ha.imp_right Or.inl, hwa⟩

omit [Fintype V] [DecidableEq V] in
/-- A rotation of a list with no repeated vertex is determined by its first vertex. -/
theorem rotate_index_eq {H : List V} (hnd : H.Nodup)
    {i j : ℕ} (hj : j < H.length) {w : V}
    (hhead : (H.rotate i).head? = some w) (hjw : H[j]'hj = w) :
    H.rotate i = H.rotate j := by
  have hpos : 0 < H.length := by omega
  have hmod : i % H.length < H.length := Nat.mod_lt _ hpos
  have hg : (H.rotate i).head? = H[(0 + i) % H.length]? := by
    rw [List.head?_eq_getElem?, List.getElem?_rotate hpos]
  rw [hg, Nat.zero_add, List.getElem?_eq_getElem hmod] at hhead
  have heq : H[i % H.length]'hmod = w := Option.some.inj hhead
  have hij : i % H.length = j := hnd.getElem_inj_iff.mp (heq.trans hjw.symm)
  rw [← List.rotate_mod H i, hij]

end PaperLib.PerfectGraph.ProofLemmas.Thm212
end
