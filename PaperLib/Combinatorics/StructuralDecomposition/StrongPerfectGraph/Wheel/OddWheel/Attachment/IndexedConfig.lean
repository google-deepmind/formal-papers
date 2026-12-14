/-
Copyright (c) 2026 Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arshia Soltani Moakhar, Iman Gholami, Max Springer, Mahdi JafariRaviz,
MohammadTaghi Hajiaghayi, The PaperLib contributors
Adapted, with changes, from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem (Apache-2.0).
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.StrongPerfectGraph.Decomposition.Classes.Defs
import Mathlib.Tactic.TypeStar

/-!
# The indexed form of the last configuration

Let `(C, Y)` be a wheel in a graph in `F₆`, and let `F` be a connected set off `C` and `Y` with no
`Y`-complete vertex, whose attachments on `C` include two vertices of opposite wheel parity and two
nonadjacent vertices. The attachment theorem for odd wheels says that then some vertex of `F`
enlarges the hub, or some vertex of `F` has a special set of rim neighbours, or a path through `F`
joins the ends of three consecutive `Y`-complete rim vertices. In the main case `F` is the interior
of a path `x₁-f₁-⋯-f_k-x₂` with `k ≥ 2`, where `x₁, x₂` are nonadjacent rim vertices of opposite
wheel parity. Let `X₁` be the set of rim attachments of `F \ {f_k}` and `X₂` that of `F \ {f₁}`. In
the last step of the proof, `f₁` has a single rim neighbour `p₁`. This file fixes the index picture
used there. The rim is read from `p₁`, the path is read as `f`, and `p_i`, `p_j` are the first and
last rim neighbours of `f_k`. The statement that this configuration is impossible is proved
elsewhere.

## Main definitions

* `SingleFirstAttachmentConfig`: the indexed configuration
* `SingleFirstAttachmentImpossible`: the statement that it cannot occur

## References

* M. Chudnovsky, N. Robertson, P. Seymour, R. Thomas, *The strong perfect graph theorem*, Ann. of
  Math. 164 (2006) 51–229, doi:10.4007/annals.2006.164.51
-/

public section

namespace PaperLib.PerfectGraph

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-! ### The index picture

When `X₁` has only one member `p₁`, we fix a base index `b` with `C[b] = p₁` without rotating the
rim. We read the rim via `q d = C[(b + d) % n]` and the path `P` via `f t = P[t]`, with `f 0 = p₁`.
The integers `a` and `c` are the minimum and maximum offsets of rim neighbours of `f_k`.

Every index fact needed for the contradiction is stored as a field of `SingleFirstAttachmentConfig`.
-/

/-- The indexed configuration of the last step. `G` is in `F₆`, `(C, Y)` is a wheel, `q d` is the
rim vertex at position `b + d`, and `P` is the path `p₁-f₁-⋯-f_k-p_m` with `f t` its `t`-th vertex.
The only rim neighbour of `f₁` is `p₁ = q 0`, the inner vertices of the path have no rim neighbours,
`q a` and `q c` are the first and last rim neighbours of `f_k`, some neighbour of `f_k` forms with
`p₁` a nonadjacent pair of opposite parity, and all rim neighbours of `f_k` have parity opposite to
`p₁`. -/
structure SingleFirstAttachmentConfig (G : SimpleGraph V) (C : List V) (Y : Set V) (P : List V)
    (q f : ℕ → V) (b a c k : ℕ) : Prop where
  /-- `G ∈ F₆`. -/
  inF6 : InF6 G
  /-- `(C, Y)` is a wheel. -/
  isWheel : IsWheel G C Y
  /-- The base offset is a genuine position of the rim. -/
  b_lt_length : b < C.length
  /-- `q d` is the rim vertex at cyclic position `b + d`. -/
  getElem?_eq_q : ∀ t : ℕ, C[(b + t) % C.length]? = some (q t)
  /-- `P` is the path `p₁-f₁-⋯-f_k-p_m`. -/
  isPathList : IsPathList G P
  /-- `k = |P| - 2 = |F|`. -/
  length_eq : P.length = k + 2
  /-- The standing assumption `|F| ≥ 2` of this line of the proof. -/
  two_le_k : 2 ≤ k
  /-- `f t` is the `t`-th vertex of `P`. -/
  getElem?_eq_f : ∀ t : ℕ, t < P.length → P[t]? = some (f t)
  /-- `p₁` is both the first vertex of `P` and the base point of the rim. -/
  f_zero_eq : f 0 = q 0
  /-- No `f_t` lies on the rim. -/
  f_notMem_C : ∀ t : ℕ, 1 ≤ t → t ≤ k → f t ∉ C
  /-- No `f_t` lies in the hub. -/
  f_notMem_Y : ∀ t : ℕ, 1 ≤ t → t ≤ k → f t ∉ Y
  /-- No `f_t` is `Y`-complete. -/
  not_vertexComplete_f : ∀ t : ℕ, 1 ≤ t → t ≤ k → ¬ VertexComplete G (f t) Y
  /-- `X₁ = {p₁}`: the only rim neighbour of `f₁` is `p₁`. -/
  adj_f_one_iff : ∀ u : V, u ∈ C → (G.Adj (f 1) u ↔ u = q 0)
  /-- The intermediate `f_t` have no rim neighbours at all. -/
  not_adj_f : ∀ t : ℕ, 2 ≤ t → t + 1 ≤ k → ∀ u : V, u ∈ C → ¬ G.Adj (f t) u
  /-- `p₁` is not a neighbour of `f_k` (it lies in `X₁`, and `X₁ ∩ X₂ = ∅`). -/
  not_adj_f_k_q_zero : ¬ G.Adj (f k) (q 0)
  /-- `p_i` is a neighbour of `f_k`. -/
  adj_f_k_q_a : G.Adj (f k) (q a)
  /-- `p_j` is a neighbour of `f_k`. -/
  adj_f_k_q_c : G.Adj (f k) (q c)
  /-- `i` is minimum. -/
  not_adj_f_k_of_lt_a : ∀ d : ℕ, 1 ≤ d → d < a → ¬ G.Adj (f k) (q d)
  /-- `j` is maximum. -/
  not_adj_f_k_of_c_lt : ∀ d : ℕ, c < d → d < C.length → ¬ G.Adj (f k) (q d)
  /-- The first offset `a` is positive. -/
  one_le_a : 1 ≤ a
  /-- The first offset `a` is at most `|C| - 2`. -/
  a_add_two_le_length : a + 2 ≤ C.length
  /-- The last offset `c` is at least `2`. -/
  two_le_c : 2 ≤ c
  /-- The last offset `c` is at most `|C| - 1`. -/
  c_add_one_le_length : c + 1 ≤ C.length
  /-- The first offset is at most the last. -/
  a_le_c : a ≤ c
  /-- `f_k` has a rim neighbour nonadjacent to `q 0`, at some offset `2 ≤ d ≤ |C| - 2`. -/
  exists_adj_f_k : ∃ d : ℕ, 2 ≤ d ∧ d + 2 ≤ C.length ∧ G.Adj (f k) (q d)
  /-- Every rim neighbour of `f_k` has wheel-parity opposite to `p₁`. -/
  oppositeWheelParity_q : ∀ d : ℕ, G.Adj (f k) (q d) → OppositeWheelParity G C Y (q 0) (q d)

/-! ### The contradiction, packaged

The whole endgame ends in `False`. `SingleFirstAttachmentImpossible G` says that no
`SingleFirstAttachmentConfig` exists in `G`. -/

/-- The configuration `SingleFirstAttachmentConfig` never occurs in `G`. -/
@[expose] def SingleFirstAttachmentImpossible (G : SimpleGraph V) : Prop :=
  ∀ (C : List V) (Y : Set V) (P : List V) (q f : ℕ → V) (b a c k : ℕ),
    SingleFirstAttachmentConfig G C Y P q f b a c k → False

end PaperLib.PerfectGraph
