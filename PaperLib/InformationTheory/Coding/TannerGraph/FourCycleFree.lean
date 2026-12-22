module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import PaperLib.InformationTheory.Coding.TannerGraph.BeliefPropagation

/-!
# Four-Cycle Freeness and Girth Bounds for Tanner Graphs

This module characterizes the absence of $4$-cycles and the girth threshold
$g(\mathcal{T}(H)) \ge 6$ in the bipartite Tanner graph `PaperLib.InformationTheory.tannerGraph H`
of a parity-check matrix $H \in R^{\rho \times \iota}$ over any type with zero, together with
preservation of $4$-cycle freeness under transposes, submatrices, and partial-permutation block
liftings.

## Main definitions

* `PaperLib.Matrix.IsTannerFourCycleFree`: $4$-cycle freeness predicate on a parity-check matrix.

## Main results

* `PaperLib.Matrix.isTannerFourCycleFree_iff`,
  `PaperLib.Matrix.isTannerFourCycleFree_transpose_iff`,
  `PaperLib.Matrix.IsTannerFourCycleFree.submatrix`.
* `PaperLib.Matrix.tannerGraph_not_fourCycle_iff`,
  `PaperLib.Matrix.six_le_tannerGraph_egirth_iff`,
  `PaperLib.Matrix.six_le_tannerGraph_girth_of_isTannerFourCycleFree`.
* `PaperLib.Matrix.IsTannerFourCycleFree.of_block`.

* module scope and overview.
* `PaperLib.Matrix.IsTannerFourCycleFree`,
  `PaperLib.Matrix.isTannerFourCycleFree_iff`,
  `PaperLib.Matrix.isTannerFourCycleFree_transpose_iff`,
  `PaperLib.Matrix.IsTannerFourCycleFree.submatrix`.
* `PaperLib.Matrix.tannerGraph_not_fourCycle_iff`,
  `PaperLib.Matrix.six_le_tannerGraph_egirth_iff`,
  `PaperLib.Matrix.six_le_tannerGraph_girth_of_isTannerFourCycleFree`.
* `PaperLib.Matrix.IsTannerFourCycleFree.of_block`.

## References

* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*,
  Cambridge University Press, 2003, ISBN 978-0-521-78280-7.
* Zeinab Roostaie, Mohammad Gholami, Farzad Parvaresh, *4-Cycle Free Spatially Coupled LDPC
  Codes with an Explicit Construction*, arXiv:2310.12657 (2023) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix

namespace PaperLib.Matrix

open PaperLib.InformationTheory

section FourCycleFree

variable {ρ ι R : Type*} [Zero R]

/-- A matrix `H : Matrix ρ ι R` is **Tanner $4$-cycle free** if it contains no $2 \times 2$
submatrix of nonzero entries, i.e., no distinct rows `r₁ ≠ r₂` and distinct columns `c₁ ≠ c₂`
with `H r₁ c₁`, `H r₁ c₂`, `H r₂ c₁`, and `H r₂ c₂` all nonzero. -/
@[expose]
def IsTannerFourCycleFree (H : Matrix ρ ι R) : Prop :=
  ∀ ⦃r₁ r₂ : ρ⦄ ⦃c₁ c₂ : ι⦄,
    r₁ ≠ r₂ → c₁ ≠ c₂ → H r₁ c₁ ≠ 0 → H r₁ c₂ ≠ 0 → H r₂ c₁ ≠ 0 → H r₂ c₂ ≠ 0 → False

/-- Unfolding characterization of `PaperLib.Matrix.IsTannerFourCycleFree`. -/
theorem isTannerFourCycleFree_iff (H : Matrix ρ ι R) :
    IsTannerFourCycleFree H ↔
      ∀ ⦃r₁ r₂ : ρ⦄ ⦃c₁ c₂ : ι⦄,
        r₁ ≠ r₂ → c₁ ≠ c₂ → H r₁ c₁ ≠ 0 → H r₁ c₂ ≠ 0 → H r₂ c₁ ≠ 0 → H r₂ c₂ ≠ 0 → False :=
  Iff.rfl

/-- Transpose invariance of `PaperLib.Matrix.IsTannerFourCycleFree`. -/
@[simp]
theorem isTannerFourCycleFree_transpose_iff (H : Matrix ρ ι R) :
    IsTannerFourCycleFree Hᵀ ↔ IsTannerFourCycleFree H := by
  constructor
  · intro h r₁ r₂ c₁ c₂ hr hc h11 h12 h21 h22
    exact h hc hr h11 h21 h12 h22
  · intro h c₁ c₂ r₁ r₂ hc hr h11 h21 h12 h22
    exact h hr hc h11 h12 h21 h22

/-- Injective row/column submatrices preserve `PaperLib.Matrix.IsTannerFourCycleFree`. -/
theorem IsTannerFourCycleFree.submatrix {ρ' ι' : Type*} {H : Matrix ρ ι R}
    (hH : IsTannerFourCycleFree H) {f : ρ' → ρ} {g : ι' → ι}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    IsTannerFourCycleFree (H.submatrix f g) := by
  intro r₁ r₂ c₁ c₂ hr hc h11 h12 h21 h22
  exact hH (hf.ne hr) (hg.ne hc) h11 h12 h21 h22

/-- Evenness of walk length in `tannerGraph H` matches endpoint bipartition parity. -/
private lemma tannerGraph_walk_even_length_iff (H : Matrix ρ ι R) :
    ∀ {x y : ι ⊕ ρ} (p : (tannerGraph H).Walk x y),
      Even p.length ↔ (x.isLeft ↔ y.isLeft)
  | x, _, .nil => by simp
  | x, y, .cons (v := z) h p => by
    have ih := tannerGraph_walk_even_length_iff H p
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih]
    cases x <;> cases z <;> simp at h ⊢

/-- Any closed walk in `tannerGraph H` has even length. -/
private lemma tannerGraph_closed_walk_even_length (H : Matrix ρ ι R) {a : ι ⊕ ρ}
    (w : (tannerGraph H).Walk a a) : Even w.length :=
  (tannerGraph_walk_even_length_iff H w).mpr Iff.rfl

/-- `tannerGraph H` has no $4$-cycles if and only if `IsTannerFourCycleFree H`. -/
theorem tannerGraph_not_fourCycle_iff (H : Matrix ρ ι R) :
    (∀ (a : ι ⊕ ρ) (w : (tannerGraph H).Walk a a), w.IsCycle → w.length ≠ 4) ↔
      IsTannerFourCycleFree H := by
  constructor
  · intro hno r₁ r₂ c₁ c₂ hr hc h11 h12 h21 h22
    have e1 : (tannerGraph H).Adj (.inl c₁) (.inr r₁) := h11
    have e2 : (tannerGraph H).Adj (.inr r₁) (.inl c₂) := h12
    have e3 : (tannerGraph H).Adj (.inl c₂) (.inr r₂) := h22
    have e4 : (tannerGraph H).Adj (.inr r₂) (.inl c₁) := h21
    let w : (tannerGraph H).Walk (.inl c₁) (.inl c₁) :=
      .cons e1 (.cons e2 (.cons e3 (.cons e4 .nil)))
    have hw : w.IsCycle := by
      refine ⟨⟨?_, by simp [w]⟩, ?_⟩
      · suffices (¬c₂ = c₁ ∧ ¬r₁ = r₂ ∧ (r₁ = r₂ → ¬c₂ = c₁)) ∧
            ¬c₁ = c₂ ∧ (c₁ = c₂ → ¬r₁ = r₂) ∧ ¬r₁ = r₂ by
          simpa [w]
        exact ⟨⟨Ne.symm hc, hr, fun h ↦ absurd h hr⟩, hc, fun h ↦ absurd h hc, hr⟩
      · suffices ¬r₁ = r₂ ∧ ¬c₂ = c₁ by
          simpa [w]
        exact ⟨hr, Ne.symm hc⟩
    exact hno (.inl c₁) w hw rfl
  · intro hH a w hw hlen
    cases w with
    | nil => simp at hlen
    | @cons _ x₁ _ h1 w1 =>
      cases w1 with
      | nil => simp at hlen
      | @cons _ x₂ _ h2 w2 =>
        cases w2 with
        | nil => simp at hlen
        | @cons _ x₃ _ h3 w3 =>
          cases w3 with
          | nil => simp at hlen
          | @cons _ x₄ _ h4 w4 =>
            cases w4 with
            | cons _ _ => simp at hlen
            | nil =>
              have hsupp := hw.support_nodup
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hsupp
              cases a with
              | inl c₁ =>
                cases x₁ with
                | inl _ => exact False.elim h1
                | inr r₁ =>
                  cases x₂ with
                  | inr _ => exact False.elim h2
                  | inl c₂ =>
                    cases x₃ with
                    | inl _ => exact False.elim h3
                    | inr r₂ =>
                      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false,
                        false_or] at hsupp
                      exact hH hsupp.1 hsupp.2.1 h2 h1 h3 h4
              | inr r₁ =>
                cases x₁ with
                | inr _ => exact False.elim h1
                | inl c₁ =>
                  cases x₂ with
                  | inl _ => exact False.elim h2
                  | inr r₂ =>
                    cases x₃ with
                    | inr _ => exact False.elim h3
                    | inl c₂ =>
                      simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false,
                        false_or] at hsupp
                      exact hH hsupp.2.1 hsupp.1 h2 h3 h1 h4

/-- The extended girth of `tannerGraph H` is at least `6` if and only if
`IsTannerFourCycleFree H`. -/
theorem six_le_tannerGraph_egirth_iff (H : Matrix ρ ι R) :
    (6 : ℕ∞) ≤ (tannerGraph H).egirth ↔ IsTannerFourCycleFree H := by
  rw [SimpleGraph.le_egirth, ← tannerGraph_not_fourCycle_iff]
  constructor
  · intro h6 a w hw h4
    have hle := h6 a w hw
    rw [h4] at hle
    exact absurd hle (by decide)
  · intro hno a w hw
    have h3 : 3 ≤ w.length := hw.three_le_length
    have heven : Even w.length := tannerGraph_closed_walk_even_length H w
    have h4 : w.length ≠ 4 := hno a w hw
    rcases heven with ⟨k, hk⟩
    have h6 : 6 ≤ w.length := by omega
    exact Nat.cast_le.mpr h6

/-- If `IsTannerFourCycleFree H` and `tannerGraph H` is not acyclic, then its natural-number
girth is at least `6`. -/
theorem six_le_tannerGraph_girth_of_isTannerFourCycleFree {H : Matrix ρ ι R}
    (hH : IsTannerFourCycleFree H) (hcyc : ¬ (tannerGraph H).IsAcyclic) :
    6 ≤ (tannerGraph H).girth := by
  rcases SimpleGraph.exists_girth_eq_length.mpr hcyc with ⟨a, w, hw, hlen⟩
  have h6 : (6 : ℕ∞) ≤ w.length := by
    have := (six_le_tannerGraph_egirth_iff H).mpr hH
    exact le_trans this (hw.egirth_le_length)
  rw [hlen]
  exact Nat.cast_le.mp h6

/-- **Block-lifting preservation of $4$-cycle freeness**: let `B : Matrix (α × ρ) (β × ι) R` be a
block matrix whose `(a, b)`-th block has at most one nonzero entry in each row and at most one
nonzero entry in each column. If a block-support matrix `M : Matrix α β S` (over any type `S`
with zero) is $4$-cycle free, then `B` is $4$-cycle free. -/
theorem IsTannerFourCycleFree.of_block {α β S : Type*} [Zero S]
    {B : Matrix (α × ρ) (β × ι) R} {M : Matrix α β S}
    (hsupp : ∀ a b r c, B (a, r) (b, c) ≠ 0 → M a b ≠ 0)
    (hrow : ∀ a b r c₁ c₂, B (a, r) (b, c₁) ≠ 0 → B (a, r) (b, c₂) ≠ 0 → c₁ = c₂)
    (hcol : ∀ a b r₁ r₂ c, B (a, r₁) (b, c) ≠ 0 → B (a, r₂) (b, c) ≠ 0 → r₁ = r₂)
    (hM : IsTannerFourCycleFree M) :
    IsTannerFourCycleFree B := by
  rintro ⟨a₁, r₁⟩ ⟨a₂, r₂⟩ ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ hr hc h11 h12 h21 h22
  by_cases ha : a₁ = a₂
  · subst ha
    by_cases hb : b₁ = b₂
    · subst hb
      have hc' : c₁ = c₂ := hrow a₁ b₁ r₁ c₁ c₂ h11 h12
      subst hc'
      have hr' : r₁ = r₂ := hcol a₁ b₁ r₁ r₂ c₁ h11 h21
      exact hr (congrArg (a₁, ·) hr')
    · have hr' : r₁ = r₂ := hcol a₁ b₁ r₁ r₂ c₁ h11 h21
      exact hr (congrArg (a₁, ·) hr')
  · by_cases hb : b₁ = b₂
    · subst hb
      have hc' : c₁ = c₂ := hrow a₁ b₁ r₁ c₁ c₂ h11 h12
      exact hc (congrArg (b₁, ·) hc')
    · exact hM ha hb (hsupp a₁ b₁ r₁ c₁ h11) (hsupp a₁ b₂ r₁ c₂ h12)
        (hsupp a₂ b₁ r₂ c₁ h21) (hsupp a₂ b₂ r₂ c₂ h22)

end FourCycleFree

end PaperLib.Matrix
