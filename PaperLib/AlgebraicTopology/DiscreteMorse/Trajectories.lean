module

public import PaperLib.AlgebraicTopology.DiscreteMorse.FormanVectorField
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

import PaperLib.AlgebraicTopology.DiscreteMorse.Trajectory

/-!
# Trajectory Reversal, Incidence Weights, and Critical Chains

Reversal bijections between `V`-trajectories and co-`V`-trajectories, finiteness of trajectory
and co-trajectory spaces for gradient vector fields on finite simplicial complexes, signed
incidence coefficients `[σ : τ]`, trajectory weights, and critical / co-critical chains in
`TauCeti.OrderedSimplicialChain`.

## Main declarations

- `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.toCoVTrajectory`,
  `PreAbstractSimplicialComplex.FormanVectorField.CoVTrajectory.toVTrajectory`,
  `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.toCoVTrajectoryEquiv`,
  `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.reverseWithPair`,
  `PreAbstractSimplicialComplex.FormanVectorField.CoVTrajectory.closedToVTrajectory`,
  `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.closedToCoVTrajectory`:
  explicit reversal maps and bijections between `V`-trajectories and co-`V`-trajectories.
- `PreAbstractSimplicialComplex.FormanVectorField.IsGradient.no_closed_coVTrajectory`,
  `PreAbstractSimplicialComplex.FormanVectorField.IsGradient.co_beta_injective`,
  `PreAbstractSimplicialComplex.FormanVectorField.IsGradient.finite_vTrajectory`,
  `PreAbstractSimplicialComplex.FormanVectorField.IsGradient.finite_coVTrajectory`:
  acyclicity of co-trajectories and finiteness of `V`- and co-`V`-trajectories on finite
  complexes.
- `AbstractSimplicialComplex.incidence`,
  `AbstractSimplicialComplex.incidence_eq_boundaryCell`,
  `AbstractSimplicialComplex.incidence_sq_eq_one`,
  `AbstractSimplicialComplex.incidence_int_cast`: signed simplicial incidence coefficients.
- `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.weight`,
  `PreAbstractSimplicialComplex.FormanVectorField.CoVTrajectory.weight`,
  `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.weight_trans`,
  `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.toCoVTrajectory_weight`,
  `PreAbstractSimplicialComplex.FormanVectorField.VTrajectory.reverseWithPair_weight`,
  `PreAbstractSimplicialComplex.FormanVectorField.CoVTrajectory.closedToVTrajectory_weight`:
  signed trajectory weights and reversal weight identities.
- `PreAbstractSimplicialComplex.FormanVectorField.criticalChain`,
  `PreAbstractSimplicialComplex.FormanVectorField.coCriticalChain`: critical and co-critical
  chains associated with a gradient discrete vector field on a finite simplicial complex.

## References

* Sajal Mukherjee, Pritam Chandra Pramanik, *Combinatorial degree version of a generalized
  $\mathbb{Z}_p$-Tucker's lemma with a combinatorial proof*, arXiv:2511.10319 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset

namespace PreAbstractSimplicialComplex.FormanVectorField

section Reversal

variable {ι : Type*} {K : _root_.PreAbstractSimplicialComplex ι}
  {V : K.FormanVectorField} {q : ℕ}

/-- Reverse the interior of a positive-length `(q + 1)`-dimensional `V`-trajectory
`σ₀ ⊃ α₀ ≺ σ₁ ⊃ ... ⊃ α_{r-1} ≺ σ_r` to a `q`-dimensional co-`V`-trajectory
`α_{r-1} ⊂ σ_{r-1} ≻ α_{r-2} ⊂ ... ≻ α₀` of length `r - 1`. -/
@[expose] def VTrajectory.toCoVTrajectory (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len) :
    V.CoVTrajectory q where
  len := P.len - 1
  beta i := P.alpha ⟨P.len - 1 - i, by have := i.isLt; omega⟩
  tau i := P.beta ⟨P.len - 1 - i, by have := i.isLt; omega⟩
  beta_mem i := P.alpha_mem _
  tau_mem i := P.beta_mem _
  paired i := by
    have hi := i.isLt
    have hlt2 : P.len - 2 - (i : ℕ) < P.len := by omega
    rw [show (⟨P.len - 1 - (i.succ : ℕ), by have := i.succ.isLt; omega⟩ : Fin P.len) =
        ⟨P.len - 2 - (i : ℕ), hlt2⟩ from Fin.ext (by simp only [Fin.val_succ]; omega),
      show (⟨P.len - 1 - (i : ℕ), by omega⟩ : Fin (P.len + 1)) =
        (⟨P.len - 2 - (i : ℕ), hlt2⟩ : Fin P.len).succ from
        Fin.ext (by simp only [Fin.val_succ]; omega)]
    exact P.paired ⟨P.len - 2 - (i : ℕ), hlt2⟩
  facet i := by
    have hi := i.isLt
    have hlt1 : P.len - 1 - (i : ℕ) < P.len := by omega
    rw [show (⟨P.len - 1 - (i.castSucc : ℕ), by have := i.castSucc.isLt; omega⟩ : Fin P.len) =
        ⟨P.len - 1 - (i : ℕ), hlt1⟩ from Fin.ext (by simp only [Fin.val_castSucc]),
      show (⟨P.len - 1 - (i : ℕ), by omega⟩ : Fin (P.len + 1)) =
        (⟨P.len - 1 - (i : ℕ), hlt1⟩ : Fin P.len).castSucc from
        Fin.ext (by simp only [Fin.val_castSucc])]
    exact P.facet ⟨P.len - 1 - (i : ℕ), hlt1⟩
  ne_step i := by
    have hi := i.isLt
    have hlt1 : P.len - 1 - (i : ℕ) < P.len := by omega
    have hlt2 : P.len - 2 - (i : ℕ) < P.len := by omega
    intro heq
    have hcast : (⟨P.len - 1 - (i.castSucc : ℕ), by have := i.castSucc.isLt; omega⟩ : Fin P.len) =
        ⟨P.len - 1 - (i : ℕ), hlt1⟩ := Fin.ext (by simp only [Fin.val_castSucc])
    have hsucc : (⟨P.len - 1 - (i.succ : ℕ), by have := i.succ.isLt; omega⟩ : Fin P.len) =
        ⟨P.len - 2 - (i : ℕ), hlt2⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [hcast, hsucc] at heq
    have hp1 : (P.alpha ⟨P.len - 1 - (i : ℕ), hlt1⟩,
        P.beta (⟨P.len - 1 - (i : ℕ), hlt1⟩ : Fin P.len).succ) ∈ V.pairs :=
      P.paired ⟨P.len - 1 - (i : ℕ), hlt1⟩
    rw [heq] at hp1
    have hb := V.pairUp_unique hp1 (P.paired ⟨P.len - 2 - (i : ℕ), hlt2⟩)
    rw [show (⟨P.len - 2 - (i : ℕ), hlt2⟩ : Fin P.len).succ =
        (⟨P.len - 1 - (i : ℕ), hlt1⟩ : Fin P.len).castSucc from
      Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)] at hb
    exact P.ne_step ⟨P.len - 1 - (i : ℕ), hlt1⟩ hb.symm

@[simp] theorem VTrajectory.toCoVTrajectory_len (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len) :
    (P.toCoVTrajectory hlen).len = P.len - 1 := rfl

theorem VTrajectory.toCoVTrajectory_init (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len) :
    (P.toCoVTrajectory hlen).init = P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩ := rfl

theorem VTrajectory.toCoVTrajectory_term (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len) :
    (P.toCoVTrajectory hlen).term = P.alpha ⟨0, hlen⟩ := by
  rw [CoVTrajectory.term_def]; dsimp only [toCoVTrajectory]
  exact congrArg P.alpha (Fin.ext (by simp only [Fin.val_last]; omega))

/-- Extend and reverse a `q`-dimensional co-`V`-trajectory `Q` (from `α` to `β`) into a
`(q + 1)`-dimensional `V`-trajectory from `σ` to `η` whenever `(α, η) ∈ V.pairs`, `β ⊂ σ`, and
`σ` differs from the adjacent `(q + 1)`-face (`Q.tau (last)` if `Q.len > 0`, else `η`). -/
@[expose] def CoVTrajectory.toVTrajectory (Q : V.CoVTrajectory q) {σ η : Finset ι}
    (hσ : σ ∈ K) (hσc : σ.card = q + 2)
    (hpair : (Q.init, η) ∈ V.pairs) (hfac : Q.term ⊂ σ)
    (hne : if h : 0 < Q.len then σ ≠ Q.tau ⟨Q.len - 1, Nat.sub_lt h zero_lt_one⟩ else σ ≠ η) :
    V.VTrajectory (q + 1) where
  len := Q.len + 1
  beta i := if hi0 : (i : ℕ) = 0 then σ
    else if hil : (i : ℕ) = Q.len + 1 then η
    else Q.tau ⟨Q.len - i, by have := i.isLt; omega⟩
  alpha i := Q.beta ⟨Q.len - i, by have := i.isLt; omega⟩
  beta_mem i := by
    have := i.isLt
    split_ifs with hi0 hil
    · exact ⟨hσ, hσc⟩
    · refine ⟨V.upper_mem hpair, ?_⟩
      have h1 := V.card_add_one_of_mem hpair
      have h2 := (Q.beta_mem 0).2
      rw [CoVTrajectory.init_def] at h1
      omega
    · exact Q.tau_mem _
  alpha_mem i := Q.beta_mem _
  paired i := by
    have hi := i.isLt; simp only [Fin.val_succ]
    rw [dite_eq_right (Nat.succ_ne_zero _)]
    split_ifs with hl
    · rw [show (⟨Q.len - (i : ℕ), by omega⟩ : Fin (Q.len + 1)) = 0 from Fin.ext (by simp; omega)]
      exact hpair
    · have hlt : Q.len - 1 - (i : ℕ) < Q.len := by omega
      rw [show (⟨Q.len - (i : ℕ), by omega⟩ : Fin (Q.len + 1)) =
          (⟨Q.len - 1 - (i : ℕ), hlt⟩ : Fin Q.len).succ from
          Fin.ext (by simp only [Fin.val_succ]; omega),
        show (⟨Q.len - ((i : ℕ) + 1), by omega⟩ : Fin Q.len) =
          ⟨Q.len - 1 - (i : ℕ), hlt⟩ from Fin.ext (by simp; omega)]
      exact Q.paired ⟨Q.len - 1 - (i : ℕ), hlt⟩
  facet i := by
    have hi := i.isLt; simp only [Fin.val_castSucc]
    split_ifs with h0 hl
    · rw [show (⟨Q.len - (i : ℕ), by omega⟩ : Fin (Q.len + 1)) = Fin.last Q.len from
        Fin.ext (by simp only [Fin.val_last]; omega)]
      exact hfac
    · omega
    · have hlt : Q.len - (i : ℕ) < Q.len := by omega
      rw [show (⟨Q.len - (i : ℕ), by omega⟩ : Fin (Q.len + 1)) =
          (⟨Q.len - (i : ℕ), hlt⟩ : Fin Q.len).castSucc from
        Fin.ext (by simp only [Fin.val_castSucc])]
      exact Q.facet ⟨Q.len - (i : ℕ), hlt⟩
  ne_step i := by
    have hi := i.isLt; simp only [Fin.val_castSucc, Fin.val_succ]
    rw [dite_eq_right (Nat.succ_ne_zero _)]
    split_ifs with h1 h2 h3
    · have hle : ¬ 0 < Q.len := by omega
      rw [dite_eq_right hle] at hne; exact hne
    · have hpos : 0 < Q.len := by omega
      rw [dite_eq_left hpos] at hne
      rw [show (⟨Q.len - ((i : ℕ) + 1), by omega⟩ : Fin Q.len) =
          ⟨Q.len - 1, Nat.sub_lt hpos zero_lt_one⟩ from Fin.ext (by simp; omega)]
      exact hne
    · omega
    · omega
    · have hpos : 0 < Q.len := by omega
      intro heq
      have htau0 : (⟨Q.len - (i : ℕ), by omega⟩ : Fin Q.len) = ⟨0, hpos⟩ :=
        Fin.ext (by simp; omega)
      rw [htau0] at heq
      have hp0 := Q.paired ⟨0, hpos⟩
      rw [heq] at hp0
      have hbeq := V.pairUp_inj hp0 hpair
      rw [Q.init_def, show (0 : Fin (Q.len + 1)) =
          (⟨0, hpos⟩ : Fin Q.len).castSucc from rfl] at hbeq
      exact Q.ne_step ⟨0, hpos⟩ hbeq.symm
    · intro heq
      have hlt1 : Q.len - (i : ℕ) < Q.len := by omega
      have hlt2 : Q.len - ((i : ℕ) + 1) < Q.len := by omega
      have hp1 := Q.paired ⟨Q.len - (i : ℕ), hlt1⟩
      rw [heq] at hp1
      have hbeq := V.pairUp_inj hp1 (Q.paired ⟨Q.len - ((i : ℕ) + 1), hlt2⟩)
      rw [show (⟨Q.len - ((i : ℕ) + 1), hlt2⟩ : Fin Q.len).succ =
          (⟨Q.len - (i : ℕ), hlt1⟩ : Fin Q.len).castSucc from
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)] at hbeq
      exact Q.ne_step ⟨Q.len - (i : ℕ), hlt1⟩ hbeq.symm

@[simp] theorem CoVTrajectory.toVTrajectory_len (Q : V.CoVTrajectory q) {σ η : Finset ι}
    (hσ : σ ∈ K) (hσc : σ.card = q + 2) (hpair : (Q.init, η) ∈ V.pairs) (hfac : Q.term ⊂ σ)
    (hne : if h : 0 < Q.len then σ ≠ Q.tau ⟨Q.len - 1, Nat.sub_lt h zero_lt_one⟩ else σ ≠ η) :
    (Q.toVTrajectory hσ hσc hpair hfac hne).len = Q.len + 1 := rfl

theorem CoVTrajectory.toVTrajectory_init (Q : V.CoVTrajectory q) {σ η : Finset ι}
    (hσ : σ ∈ K) (hσc : σ.card = q + 2) (hpair : (Q.init, η) ∈ V.pairs) (hfac : Q.term ⊂ σ)
    (hne : if h : 0 < Q.len then σ ≠ Q.tau ⟨Q.len - 1, Nat.sub_lt h zero_lt_one⟩ else σ ≠ η) :
    (Q.toVTrajectory hσ hσc hpair hfac hne).init = σ := rfl

theorem CoVTrajectory.toVTrajectory_term (Q : V.CoVTrajectory q) {σ η : Finset ι}
    (hσ : σ ∈ K) (hσc : σ.card = q + 2) (hpair : (Q.init, η) ∈ V.pairs) (hfac : Q.term ⊂ σ)
    (hne : if h : 0 < Q.len then σ ≠ Q.tau ⟨Q.len - 1, Nat.sub_lt h zero_lt_one⟩ else σ ≠ η) :
    (Q.toVTrajectory hσ hσc hpair hfac hne).term = η := by
  rw [VTrajectory.term_def]; dsimp only [toVTrajectory]
  have h1 : ((Fin.last (Q.len + 1) : Fin ((Q.len + 1) + 1)) : ℕ) ≠ 0 := by
    simp only [Fin.val_last]; omega
  have h2 : ((Fin.last (Q.len + 1) : Fin ((Q.len + 1) + 1)) : ℕ) = Q.len + 1 := Fin.val_last _
  rw [dite_eq_right h1, dite_eq_left h2]

/-- Bijection between positive-length `(q + 1)`-dimensional `V`-trajectories from `σ` to `η` and
`q`-dimensional co-`V`-trajectories from `α` (the partner of `η`) to a facet of `σ`. -/
@[expose] def VTrajectory.toCoVTrajectoryEquiv (V : K.FormanVectorField) {q : ℕ}
    {σ α η : Finset ι} (hσ : σ ∈ K) (hσc : σ.card = q + 2)
    (hpair : (α, η) ∈ V.pairs) :
    {P : V.VTrajectory (q + 1) // 0 < P.len ∧ P.init = σ ∧ P.term = η} ≃
      {Q : V.CoVTrajectory q // Q.init = α ∧ Q.term ⊂ σ ∧
        (if h : 0 < Q.len then σ ≠ Q.tau ⟨Q.len - 1, Nat.sub_lt h zero_lt_one⟩ else σ ≠ η)} where
  toFun P :=
    ⟨P.val.toCoVTrajectory P.property.1,
      by
        have hp := P.val.paired ⟨P.val.len - 1, Nat.sub_lt P.property.1 zero_lt_one⟩
        have hterm : P.val.beta (⟨P.val.len -
            1, Nat.sub_lt P.property.1 zero_lt_one⟩ : Fin P.val.len).succ =
            η := by
          have h1 : (⟨P.val.len - 1, Nat.sub_lt P.property.1 zero_lt_one⟩ : Fin P.val.len).succ =
              Fin.last P.val.len := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
          rw [h1, ← P.val.term_def]; exact P.property.2.2
        rw [hterm] at hp
        exact V.pairDown_unique hp hpair,
      by
        have hfac : P.val.alpha ⟨0, P.property.1⟩ ⊂ P.val.beta
            (⟨0, P.property.1⟩ : Fin P.val.len).castSucc :=
          P.val.facet ⟨0, P.property.1⟩
        have h0 : P.val.beta (⟨0, P.property.1⟩ : Fin P.val.len).castSucc = σ := P.property.2.1
        rw [h0] at hfac
        rwa [P.val.toCoVTrajectory_term P.property.1],
      by
        split_ifs with hq
        · have hne0 := P.val.ne_step ⟨0, P.property.1⟩
          have h0 : P.val.beta (⟨0, P.property.1⟩ : Fin P.val.len).castSucc = σ := P.property.2.1
          have h1 : P.val.beta (⟨0, P.property.1⟩ : Fin P.val.len).succ =
              (P.val.toCoVTrajectory P.property.1).tau
                ⟨(P.val.toCoVTrajectory P.property.1).len - 1, Nat.sub_lt hq zero_lt_one⟩ := by
            dsimp [VTrajectory.toCoVTrajectory]
            have hq' : (P.val.toCoVTrajectory P.property.1).len = P.val.len - 1 := rfl
            exact congrArg P.val.beta (Fin.ext (by dsimp; omega))
          rw [h0, h1] at hne0; exact hne0
        · have hlen1 : P.val.len = 1 := by
            have hq' : ¬ 0 < (P.val.toCoVTrajectory P.property.1).len := hq
            have hlenQ : (P.val.toCoVTrajectory P.property.1).len = P.val.len - 1 := rfl
            omega
          have hne0 := P.val.ne_step ⟨0, P.property.1⟩
          have h0 : P.val.beta (⟨0, P.property.1⟩ : Fin P.val.len).castSucc = σ := P.property.2.1
          have h1 : P.val.beta (⟨0, P.property.1⟩ : Fin P.val.len).succ = η := by
            have hlast : (⟨0, P.property.1⟩ : Fin P.val.len).succ = Fin.last P.val.len :=
              Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
            rw [hlast, ← P.val.term_def]; exact P.property.2.2
          rw [h0, h1] at hne0; exact hne0⟩
  invFun Q :=
    ⟨Q.val.toVTrajectory hσ hσc (Q.property.1.symm ▸ hpair) Q.property.2.1 Q.property.2.2,
      Nat.succ_pos _, rfl,
      Q.val.toVTrajectory_term hσ hσc (Q.property.1.symm ▸ hpair) Q.property.2.1 Q.property.2.2⟩
  left_inv P := by
    refine Subtype.ext (VTrajectory.ext (by simp [Nat.sub_add_cancel P.property.1]) fun i => ?_)
    dsimp only [CoVTrajectory.toVTrajectory, VTrajectory.toCoVTrajectory]
    have hi : (i : ℕ) ≤ P.val.len := by
      have := i.isLt
      simp only [CoVTrajectory.toVTrajectory_len, VTrajectory.toCoVTrajectory_len] at this
      omega
    by_cases h0 : (i : ℕ) = 0
    · refine (dite_eq_left h0).trans ?_
      refine P.property.2.1.symm.trans (P.val.init_def.trans (congrArg P.val.beta (Fin.ext ?_)))
      change 0 = (i : ℕ); exact h0.symm
    · refine (dite_eq_right h0).trans ?_
      have hlen : (P.val.toCoVTrajectory P.property.1).len = P.val.len - 1 := rfl
      by_cases hl : (i : ℕ) = (P.val.toCoVTrajectory P.property.1).len + 1
      · refine (dite_eq_left hl).trans ?_
        refine P.property.2.2.symm.trans (P.val.term_def.trans (congrArg P.val.beta (Fin.ext ?_)))
        simp only [Fin.val_last]; change P.val.len = (i : ℕ); omega
      · refine (dite_eq_right hl).trans (congrArg P.val.beta (Fin.ext ?_))
        change P.val.len - 1 - ((P.val.toCoVTrajectory P.property.1).len - (i : ℕ)) = (i : ℕ)
        omega
  right_inv Q := by
    refine Subtype.ext (CoVTrajectory.ext (by simp) fun i => ?_)
    dsimp only [VTrajectory.toCoVTrajectory, CoVTrajectory.toVTrajectory]
    have hi : (i : ℕ) ≤ Q.val.len := by
      have := i.isLt
      simp only [VTrajectory.toCoVTrajectory_len, CoVTrajectory.toVTrajectory_len] at this
      omega
    exact congrArg Q.val.beta (Fin.ext (by
      change Q.val.len - ((Q.val.len + 1) - 1 - (i : ℕ)) = (i : ℕ)
      omega))

/-- Reverse a positive-length `(q + 1)`-dimensional `V`-trajectory starting at `η` with `(α, η) ∈
V.pairs` by appending the pair `(α, η)` at the end, yielding a `q`-dimensional co-`V`-trajectory
ending at `α`. -/
@[expose] def VTrajectory.reverseWithPair (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len)
    {α η : Finset ι} (hα : α ∈ K) (hpair : (α, η) ∈ V.pairs) (hinit : P.init = η) :
    V.CoVTrajectory q where
  len := P.len
  beta i := if hi : (i : ℕ) < P.len then P.alpha ⟨P.len - 1 - i, by omega⟩ else α
  tau i := P.beta ⟨P.len - 1 - i, by have := i.isLt; omega⟩
  beta_mem i := by
    split_ifs with hi
    · exact P.alpha_mem _
    · exact ⟨hα, by have := V.card_add_one_of_mem hpair; have := (P.beta_mem 0).2
                    rw [← P.init_def, hinit] at *; omega⟩
  tau_mem i := P.beta_mem _
  paired i := by
    have hi := i.isLt; simp only [Fin.val_succ]
    split_ifs with hlt
    · have hlt' : P.len - 2 - (i : ℕ) < P.len := by omega
      rw [show (⟨P.len - 1 - (i : ℕ), by omega⟩ : Fin (P.len + 1)) =
          (⟨P.len - 2 - (i : ℕ), hlt'⟩ : Fin P.len).succ from
          Fin.ext (by simp only [Fin.val_succ]; omega),
        show (⟨P.len - 1 - ((i : ℕ) + 1), by omega⟩ : Fin P.len) =
          ⟨P.len - 2 - (i : ℕ), hlt'⟩ from Fin.ext (by dsimp; omega)]
      exact P.paired ⟨P.len - 2 - (i : ℕ), hlt'⟩
    · rw [show P.beta ⟨P.len - 1 - (i : ℕ), by omega⟩ = η from
        (congrArg P.beta (Fin.ext (by dsimp; omega))).trans (P.init_def.symm.trans hinit)]
      exact hpair
  facet i := by
    have hi := i.isLt; simp only [Fin.val_castSucc]
    rw [dite_eq_left hi]
    have hlt : P.len - 1 - (i : ℕ) < P.len := by omega
    rw [show (⟨P.len - 1 - (i : ℕ), by omega⟩ : Fin (P.len + 1)) =
        (⟨P.len - 1 - (i : ℕ), hlt⟩ : Fin P.len).castSucc from
      Fin.ext (by simp only [Fin.val_castSucc])]
    exact P.facet ⟨P.len - 1 - (i : ℕ), hlt⟩
  ne_step i := by
    have hi := i.isLt; simp only [Fin.val_castSucc, Fin.val_succ]
    rw [dite_eq_left hi]
    split_ifs with h1
    · intro heq
      have hlt1 : P.len - 1 - (i : ℕ) < P.len := by omega
      have hlt2 : P.len - 2 - (i : ℕ) < P.len := by omega
      have hax : (⟨P.len - 1 - ((i : ℕ) + 1), by omega⟩ : Fin P.len) =
          ⟨P.len - 2 - (i : ℕ), hlt2⟩ := Fin.ext (by dsimp; omega)
      rw [hax] at heq
      have hp := P.paired ⟨P.len - 1 - (i : ℕ), hlt1⟩
      rw [heq] at hp
      have hb := V.pairUp_unique hp (P.paired ⟨P.len - 2 - (i : ℕ), hlt2⟩)
      rw [show (⟨P.len - 2 - (i : ℕ), hlt2⟩ : Fin P.len).succ =
          (⟨P.len - 1 - (i : ℕ), hlt1⟩ : Fin P.len).castSucc from
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)] at hb
      exact P.ne_step ⟨P.len - 1 - (i : ℕ), hlt1⟩ hb.symm
    · intro heq
      have hax : (⟨P.len - 1 - (i : ℕ), by omega⟩ : Fin P.len) = ⟨0, hlen⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hax] at heq
      have hp0 := P.paired ⟨0, hlen⟩
      rw [heq] at hp0
      have hb := V.pairUp_unique hp0 hpair
      rw [← hinit, P.init_def] at hb
      exact P.ne_step ⟨0, hlen⟩ hb.symm

@[simp] theorem VTrajectory.reverseWithPair_len (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len)
    {α η : Finset ι} (hα : α ∈ K) (hpair : (α, η) ∈ V.pairs) (hinit : P.init = η) :
    (P.reverseWithPair hlen hα hpair hinit).len = P.len := rfl

theorem VTrajectory.reverseWithPair_init (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len)
    {α η : Finset ι} (hα : α ∈ K) (hpair : (α, η) ∈ V.pairs) (hinit : P.init = η) :
    (P.reverseWithPair hlen hα hpair hinit).init =
      P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩ := by
  rw [CoVTrajectory.init_def]; dsimp only [reverseWithPair]
  refine (dite_eq_left hlen).trans (congrArg P.alpha (Fin.ext ?_))
  rfl

theorem VTrajectory.reverseWithPair_term (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len)
    {α η : Finset ι} (hα : α ∈ K) (hpair : (α, η) ∈ V.pairs) (hinit : P.init = η) :
    (P.reverseWithPair hlen hα hpair hinit).term = α := by
  rw [CoVTrajectory.term_def]; dsimp only [reverseWithPair]
  simp [Fin.val_last]

/-- Reverse a closed nontrivial co-`V`-trajectory of dimension `q` into a closed nontrivial
`V`-trajectory of dimension `q + 1` of the same length. -/
@[expose] def CoVTrajectory.closedToVTrajectory (Q : V.CoVTrajectory q) (hlen : 0 < Q.len)
    (hclosed : Q.term = Q.init) : V.VTrajectory (q + 1) where
  len := Q.len
  beta i := if hi : (i : ℕ) = 0 then Q.tau ⟨0, hlen⟩
    else Q.tau ⟨Q.len - i, by have := i.isLt; omega⟩
  alpha i := Q.beta ⟨Q.len - i, by have := i.isLt; omega⟩
  beta_mem i := by split_ifs <;> exact Q.tau_mem _
  alpha_mem i := Q.beta_mem _
  paired i := by
    have hi := i.isLt; simp only [Fin.val_succ]
    rw [dite_eq_right (Nat.succ_ne_zero _)]
    have hlt : Q.len - ((i : ℕ) + 1) < Q.len := by omega
    rw [show (⟨Q.len - (i : ℕ), by omega⟩ : Fin (Q.len + 1)) =
        (⟨Q.len - ((i : ℕ) + 1), hlt⟩ : Fin Q.len).succ from
        Fin.ext (by simp only [Fin.val_succ]; omega)]
    exact Q.paired ⟨Q.len - ((i : ℕ) + 1), hlt⟩
  facet i := by
    have hi := i.isLt; simp only [Fin.val_castSucc]
    split_ifs with h0
    · rw [show (⟨Q.len - (i : ℕ), by omega⟩ : Fin (Q.len + 1)) = Fin.last Q.len from
          Fin.ext (by simp only [Fin.val_last]; omega),
        ← Q.term_def, hclosed, Q.init_def]
      exact Q.facet ⟨0, hlen⟩
    · have hlt : Q.len - (i : ℕ) < Q.len := by omega
      rw [show (⟨Q.len - (i : ℕ), by omega⟩ : Fin (Q.len + 1)) =
          (⟨Q.len - (i : ℕ), hlt⟩ : Fin Q.len).castSucc from
        Fin.ext (by simp only [Fin.val_castSucc])]
      exact Q.facet ⟨Q.len - (i : ℕ), hlt⟩
  ne_step i := by
    have hi := i.isLt; simp only [Fin.val_castSucc, Fin.val_succ]
    rw [dite_eq_right (Nat.succ_ne_zero _)]
    split_ifs with h1
    · intro heq
      have hlt2 : Q.len - 1 < Q.len := Nat.sub_lt hlen zero_lt_one
      rw [show (⟨Q.len - ((i : ℕ) + 1), by omega⟩ : Fin Q.len) = ⟨Q.len - 1, hlt2⟩ from
        Fin.ext (by dsimp; omega)] at heq
      have hp := Q.paired ⟨0, hlen⟩
      rw [heq] at hp
      have hbeq := V.pairUp_inj hp (Q.paired ⟨Q.len - 1, hlt2⟩)
      have hl : (⟨Q.len - 1, hlt2⟩ : Fin Q.len).succ = Fin.last Q.len :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
      rw [hl, ← Q.term_def, hclosed, Q.init_def] at hbeq
      exact Q.ne_step ⟨0, hlen⟩ hbeq.symm
    · intro heq
      have hlt1 : Q.len - (i : ℕ) < Q.len := by omega
      have hlt2 : Q.len - ((i : ℕ) + 1) < Q.len := by omega
      have hp := Q.paired ⟨Q.len - (i : ℕ), hlt1⟩
      rw [heq] at hp
      have hbeq := V.pairUp_inj hp (Q.paired ⟨Q.len - ((i : ℕ) + 1), hlt2⟩)
      rw [show (⟨Q.len - ((i : ℕ) + 1), hlt2⟩ : Fin Q.len).succ =
          (⟨Q.len - (i : ℕ), hlt1⟩ : Fin Q.len).castSucc from
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)] at hbeq
      exact Q.ne_step ⟨Q.len - (i : ℕ), hlt1⟩ hbeq.symm

@[simp] theorem CoVTrajectory.closedToVTrajectory_len (Q : V.CoVTrajectory q) (hlen : 0 < Q.len)
    (hclosed : Q.term = Q.init) : (Q.closedToVTrajectory hlen hclosed).len = Q.len := rfl

theorem CoVTrajectory.closedToVTrajectory_term_eq_init (Q : V.CoVTrajectory q)
    (hlen : 0 < Q.len) (hclosed : Q.term = Q.init) :
    (Q.closedToVTrajectory hlen hclosed).term = (Q.closedToVTrajectory hlen hclosed).init := by
  change (if hi : ((Fin.last Q.len : Fin (Q.len + 1)) : ℕ) = 0 then Q.tau ⟨0, hlen⟩
      else Q.tau ⟨Q.len - ((Fin.last Q.len : Fin (Q.len + 1)) : ℕ),
        by have := (Fin.last Q.len).isLt; omega⟩) =
    (if hi : ((0 : Fin (Q.len + 1)) : ℕ) = 0 then Q.tau ⟨0, hlen⟩
      else Q.tau ⟨Q.len - ((0 : Fin (Q.len + 1)) : ℕ), by omega⟩)
  rw [dite_eq_right (by simp only [Fin.val_last]; omega), dite_eq_left (Fin.val_zero _)]
  exact congrArg Q.tau (Fin.ext (by simp only [Fin.val_last]; omega))

/-- Reverse a closed nontrivial `V`-trajectory of dimension `q + 1` into a closed nontrivial
co-`V`-trajectory of dimension `q` of the same length. -/
@[expose] def VTrajectory.closedToCoVTrajectory (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len)
    (hclosed : P.term = P.init) : V.CoVTrajectory q where
  len := P.len
  beta i := if hi : (i : ℕ) = 0 then P.alpha ⟨0, hlen⟩
    else P.alpha ⟨P.len - i, by have := i.isLt; omega⟩
  tau i := P.beta ⟨P.len - i, by have := i.isLt; omega⟩
  beta_mem i := by split_ifs <;> exact P.alpha_mem _
  tau_mem i := P.beta_mem _
  paired i := by
    have hi := i.isLt; simp only [Fin.val_succ]
    rw [dite_eq_right (Nat.succ_ne_zero _)]
    have hlt : P.len - 1 - (i : ℕ) < P.len := by omega
    rw [show (⟨P.len - ((i : ℕ) + 1), by omega⟩ : Fin P.len) = ⟨P.len - 1 - (i : ℕ), hlt⟩ from
        Fin.ext (by dsimp; omega),
      show (⟨P.len - (i : ℕ), by omega⟩ : Fin (P.len + 1)) =
        (⟨P.len - 1 - (i : ℕ), hlt⟩ : Fin P.len).succ from
        Fin.ext (by simp only [Fin.val_succ]; omega)]
    exact P.paired ⟨P.len - 1 - (i : ℕ), hlt⟩
  facet i := by
    have hi := i.isLt; simp only [Fin.val_castSucc]
    split_ifs with h0
    · rw [show (⟨P.len - (i : ℕ), by omega⟩ : Fin (P.len + 1)) = Fin.last P.len from
          Fin.ext (by simp only [Fin.val_last]; omega),
        ← P.term_def, hclosed, P.init_def]
      exact P.facet ⟨0, hlen⟩
    · have hlt : P.len - (i : ℕ) < P.len := by omega
      rw [show (⟨P.len - (i : ℕ), by omega⟩ : Fin (P.len + 1)) =
          (⟨P.len - (i : ℕ), hlt⟩ : Fin P.len).castSucc from
        Fin.ext (by simp only [Fin.val_castSucc])]
      exact P.facet ⟨P.len - (i : ℕ), hlt⟩
  ne_step i := by
    have hi := i.isLt; simp only [Fin.val_castSucc, Fin.val_succ]
    rw [dite_eq_right (Nat.succ_ne_zero _)]
    split_ifs with h1
    · intro heq
      have hlt2 : P.len - 1 < P.len := Nat.sub_lt hlen zero_lt_one
      rw [show (⟨P.len - ((i : ℕ) + 1), by omega⟩ : Fin P.len) = ⟨P.len - 1, hlt2⟩ from
        Fin.ext (by dsimp; omega)] at heq
      have hp := P.paired ⟨0, hlen⟩
      rw [heq] at hp
      have hbeq := V.pairUp_unique hp (P.paired ⟨P.len - 1, hlt2⟩)
      have hterm' : P.beta (⟨P.len - 1, hlt2⟩ : Fin P.len).succ = P.init := by
        have hl : (⟨P.len - 1, hlt2⟩ : Fin P.len).succ = Fin.last P.len :=
          Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
        rw [hl, ← P.term_def]; exact hclosed
      exact P.ne_step ⟨0, hlen⟩ (P.init_def.symm.trans (hterm'.symm.trans hbeq.symm))
    · intro heq
      have hlt1 : P.len - (i : ℕ) < P.len := by omega
      have hlt2 : P.len - ((i : ℕ) + 1) < P.len := by omega
      have hp := P.paired ⟨P.len - (i : ℕ), hlt1⟩
      rw [heq] at hp
      have hbeq := V.pairUp_unique hp (P.paired ⟨P.len - ((i : ℕ) + 1), hlt2⟩)
      rw [show (⟨P.len - ((i : ℕ) + 1), hlt2⟩ : Fin P.len).succ =
          (⟨P.len - (i : ℕ), hlt1⟩ : Fin P.len).castSucc from
        Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)] at hbeq
      exact P.ne_step ⟨P.len - (i : ℕ), hlt1⟩ hbeq.symm

/-- A gradient discrete vector field admits no nontrivial closed co-`V`-trajectories. -/
theorem IsGradient.no_closed_coVTrajectory (hV : V.IsGradient) {q : ℕ}
    (Q : V.CoVTrajectory q) (hlen : 0 < Q.len) : Q.term ≠ Q.init := fun hclosed =>
  hV (Q.closedToVTrajectory hlen hclosed)
    (by rw [CoVTrajectory.closedToVTrajectory_len]; exact hlen)
    (Q.closedToVTrajectory_term_eq_init hlen hclosed)

/-- Along any co-`V`-trajectory of a gradient field, the sequence `Q.beta` is injective. -/
theorem IsGradient.co_beta_injective (hV : V.IsGradient) {q : ℕ} (Q : V.CoVTrajectory q) :
    Function.Injective Q.beta := by
  have aux : ∀ i j : Fin (Q.len + 1), (i : ℕ) ≤ (j : ℕ) → Q.beta i = Q.beta j → i = j := by
    intro i j hle hij
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Fin.ext heq
    · exfalso
      let Qsub : V.CoVTrajectory q :=
        { len := (j : ℕ) - (i : ℕ)
          beta := fun k => Q.beta ⟨(i : ℕ) + k, by have := k.isLt; have := j.isLt; omega⟩
          tau := fun k => Q.tau ⟨(i : ℕ) + k, by have := k.isLt; omega⟩
          beta_mem := fun _ => Q.beta_mem _
          tau_mem := fun _ => Q.tau_mem _
          paired := fun k => by
            have := k.isLt
            have hlt' : (i : ℕ) + (k : ℕ) < Q.len := by omega
            rw [show (⟨(i : ℕ) + (k.succ : ℕ), by have := k.succ.isLt; omega⟩ : Fin (Q.len + 1)) =
                (⟨(i : ℕ) + (k : ℕ), hlt'⟩ : Fin Q.len).succ from
              Fin.ext (by simp only [Fin.val_succ]; omega)]
            exact Q.paired ⟨(i : ℕ) + (k : ℕ), hlt'⟩
          facet := fun k => Q.facet ⟨(i : ℕ) + k, by have := k.isLt; omega⟩
          ne_step := fun k => by
            have := k.isLt
            have hlt' : (i : ℕ) + (k : ℕ) < Q.len := by omega
            rw [show (⟨(i : ℕ) + (k.castSucc : ℕ), by have := k.castSucc.isLt; omega⟩ :
                  Fin (Q.len + 1)) = (⟨(i : ℕ) + (k : ℕ), hlt'⟩ : Fin Q.len).castSucc from
                Fin.ext (by simp only [Fin.val_castSucc]),
              show (⟨(i : ℕ) + (k.succ : ℕ), by have := k.succ.isLt; omega⟩ :
                  Fin (Q.len + 1)) = (⟨(i : ℕ) + (k : ℕ), hlt'⟩ : Fin Q.len).succ from
                Fin.ext (by simp only [Fin.val_succ]; omega)]
            exact Q.ne_step ⟨(i : ℕ) + (k : ℕ), hlt'⟩ }
      have hclosed : Qsub.term = Qsub.init := by
        rw [CoVTrajectory.term_def, CoVTrajectory.init_def]; dsimp only [Qsub]
        exact (congrArg Q.beta (Fin.ext (by simp only [Fin.val_last]; omega))).trans hij.symm
      exact hV.no_closed_coVTrajectory Qsub (Nat.sub_pos_of_lt hlt) hclosed
  intro i j hij
  rcases Nat.le_total (i : ℕ) (j : ℕ) with hle | hle
  · exact aux i j hle hij
  · exact (aux j i hle hij.symm).symm

/-- When `V` is gradient and `K` has finitely many faces, there are only finitely many
`V`-trajectories of any fixed dimension `q`. -/
theorem IsGradient.finite_vTrajectory (hV : V.IsGradient) (hfin : K.faces.Finite) (q : ℕ) :
    Finite (V.VTrajectory q) := by
  classical
  let S : Finset (Finset ι) := hfin.toFinset
  refine Finite.of_injective (fun P : V.VTrajectory q =>
      (⟨⟨P.len, by
          have hle := Fintype.card_le_of_injective
            (fun i : Fin (P.len + 1) =>
              (⟨P.beta i, hfin.mem_toFinset.mpr (P.beta_mem i).1⟩ : S))
            (fun i j hij => hV.beta_injective P (congrArg Subtype.val hij))
          simp only [Fintype.card_fin, Fintype.card_coe] at hle; omega⟩,
        fun i : Fin (P.len + 1) =>
          (⟨P.beta i, hfin.mem_toFinset.mpr (P.beta_mem i).1⟩ : S)⟩ :
        Σ n : Fin (S.card + 1), Fin (n + 1) → S)) ?_
  intro P₁ P₂ heq
  have hlen : P₁.len = P₂.len := congrArg (fun x => (x.1 : ℕ)) heq
  apply VTrajectory.ext hlen
  intro i
  cases P₁ with | mk l₁ b₁ a₁ _ _ _ _ _ =>
  cases P₂ with | mk l₂ b₂ a₂ _ _ _ _ _ =>
  dsimp at hlen heq; subst hlen
  exact congrArg Subtype.val (congrFun (eq_of_heq (Sigma.ext_iff.mp heq).2) i)

/-- When `V` is gradient and `K` has finitely many faces, there are only finitely many
co-`V`-trajectories of any fixed dimension `q`. -/
theorem IsGradient.finite_coVTrajectory (hV : V.IsGradient) (hfin : K.faces.Finite) (q : ℕ) :
    Finite (V.CoVTrajectory q) := by
  classical
  let S : Finset (Finset ι) := hfin.toFinset
  refine Finite.of_injective (fun Q : V.CoVTrajectory q =>
      (⟨⟨Q.len, by
          have hle := Fintype.card_le_of_injective
            (fun i : Fin (Q.len + 1) =>
              (⟨Q.beta i, hfin.mem_toFinset.mpr (Q.beta_mem i).1⟩ : S))
            (fun i j hij => hV.co_beta_injective Q (congrArg Subtype.val hij))
          simp only [Fintype.card_fin, Fintype.card_coe] at hle; omega⟩,
        fun i : Fin (Q.len + 1) =>
          (⟨Q.beta i, hfin.mem_toFinset.mpr (Q.beta_mem i).1⟩ : S)⟩ :
        Σ n : Fin (S.card + 1), Fin (n + 1) → S)) ?_
  intro Q₁ Q₂ heq
  have hlen : Q₁.len = Q₂.len := congrArg (fun x => (x.1 : ℕ)) heq
  apply CoVTrajectory.ext hlen
  intro i
  cases Q₁ with | mk l₁ b₁ t₁ _ _ _ _ _ =>
  cases Q₂ with | mk l₂ b₂ t₂ _ _ _ _ _ =>
  dsimp at hlen heq; subst hlen
  exact congrArg Subtype.val (congrFun (eq_of_heq (Sigma.ext_iff.mp heq).2) i)

end Reversal

end PreAbstractSimplicialComplex.FormanVectorField

/-! ### Signed incidences, trajectory weights, and critical chains -/

namespace AbstractSimplicialComplex

section Incidence

variable {ι : Type*} [LinearOrder ι] (K : _root_.AbstractSimplicialComplex ι)

/-- The signed incidence coefficient `[σ : τ]` between faces of `K` with respect to the vertex
order: `boundaryCell R cσ cτ` when `σ, τ ∈ K`, `τ ⊂ σ`, and `σ.card = τ.card + 1`, and `0`
otherwise. -/
@[expose] def incidence (R : Type*) [Ring R] (σ τ : Finset ι) : R := by
  classical
  exact if h : σ ∈ K ∧ τ ∈ K ∧ τ ⊂ σ ∧ σ.card = τ.card + 1 then
    let q := τ.card - 1
    have hτpos : 0 < τ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces h.2.1).1
    have hσc : σ.card = (q + 1) + 1 := by dsimp only [q]; omega
    have hτc : τ.card = q + 1 := by dsimp only [q]; omega
    TauCeti.OrderedSimplicialChain.boundaryCell R
      (⟨⟨σ, h.1⟩, hσc⟩ : K.RealizationCell (q + 1)) (⟨⟨τ, h.2.1⟩, hτc⟩ : K.RealizationCell q)
  else 0

variable {K}

private theorem realIncidence_congr (R : Type*) [Ring R] {q₁ q₂ : ℕ} (hq : q₁ = q₂)
    (cσ₁ : K.RealizationCell (q₁ + 1)) (cτ₁ : K.RealizationCell q₁)
    (cσ₂ : K.RealizationCell (q₂ + 1)) (cτ₂ : K.RealizationCell q₂)
    (hσ : cσ₁.val.val = cσ₂.val.val) (hτ : cτ₁.val.val = cτ₂.val.val) :
    cσ₁.incidence R cτ₁ = cσ₂.incidence R cτ₂ := by
  subst hq; cases Subtype.ext (Subtype.ext hσ); cases Subtype.ext (Subtype.ext hτ); rfl

/-- On a pair of cells of dimensions `q + 1` and `q`, `incidence` coincides with the coefficient
of `TauCeti.OrderedSimplicialChain.boundaryCell`. -/
theorem incidence_eq_boundaryCell (R : Type*) [Ring R] {q : ℕ}
    (cσ : K.RealizationCell (q + 1)) (cτ : K.RealizationCell q) :
    K.incidence R cσ.val.val cτ.val.val =
      TauCeti.OrderedSimplicialChain.boundaryCell R cσ cτ := by
  classical
  rw [← RealizationCell.incidence_def]
  unfold incidence
  split_ifs with h
  · exact realIncidence_congr R (by have := cτ.property; omega) _ _ cσ cτ rfl rfl
  · refine (RealizationCell.incidence_eq_zero_of_not_subset R fun hsub =>
      h ⟨cσ.val.property, cτ.val.property, ?_, ?_⟩).symm
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
        have hc := congrArg Finset.card heq; rw [cτ.property, cσ.property] at hc; omega⟩
    · rw [cσ.property, cτ.property]

/-- If `τ` is not a proper subset of `σ`, the incidence coefficient vanishes. -/
theorem incidence_eq_zero_of_not_ssubset (R : Type*) [Ring R] {σ τ : Finset ι}
    (h : ¬ τ ⊂ σ) : K.incidence R σ τ = 0 := by
  classical
  unfold incidence; exact dite_eq_right fun h' => h h'.2.2.1

/-- The incidence coefficient `[σ : τ]` is nonzero over a nontrivial ring iff `τ` is a
codimension-one face of `σ` in `K`. -/
theorem incidence_ne_zero_iff (R : Type*) [Ring R] [Nontrivial R] {σ τ : Finset ι} :
    K.incidence R σ τ ≠ 0 ↔ σ ∈ K ∧ τ ∈ K ∧ τ ⊂ σ ∧ σ.card = τ.card + 1 := by
  classical
  constructor
  · intro hne; by_contra hnot; exact hne (by unfold incidence; exact dite_eq_right hnot)
  · intro h
    have hτpos : 0 < τ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces h.2.1).1
    let q := τ.card - 1
    have hσc : σ.card = (q + 1) + 1 := by dsimp only [q]; omega
    have hτc : τ.card = q + 1 := by dsimp only [q]; omega
    let cσ : K.RealizationCell (q + 1) := ⟨⟨σ, h.1⟩, hσc⟩
    let cτ : K.RealizationCell q := ⟨⟨τ, h.2.1⟩, hτc⟩
    rw [show K.incidence R σ τ = K.incidence R cσ.val.val cτ.val.val from rfl,
      incidence_eq_boundaryCell, ← RealizationCell.incidence_def,
      RealizationCell.incidence_ne_zero_iff]
    exact h.2.2.1.subset

/-- For a codimension-one pair `τ ⊂ σ` in `K`, the square of `[σ : τ]` is `1`. -/
theorem incidence_sq_eq_one (R : Type*) [Ring R] {σ τ : Finset ι}
    (hσ : σ ∈ K) (hτ : τ ∈ K) (hsub : τ ⊂ σ) (hcard : σ.card = τ.card + 1) :
    K.incidence R σ τ * K.incidence R σ τ = 1 := by
  have hτpos : 0 < τ.card := Finset.card_pos.mpr (K.isRelLowerSet_faces hτ).1
  let q := τ.card - 1
  have hσc : σ.card = (q + 1) + 1 := by dsimp only [q]; omega
  have hτc : τ.card = q + 1 := by dsimp only [q]; omega
  let cσ : K.RealizationCell (q + 1) := ⟨⟨σ, hσ⟩, hσc⟩
  let cτ : K.RealizationCell q := ⟨⟨τ, hτ⟩, hτc⟩
  rw [show K.incidence R σ τ = K.incidence R cσ.val.val cτ.val.val from rfl,
    incidence_eq_boundaryCell, ← RealizationCell.incidence_def]
  exact RealizationCell.incidence_mul_self_of_subset R hsub.subset

/-- The incidence coefficient over `R` is the integer cast of the incidence coefficient over `ℤ`. -/
theorem incidence_int_cast (R : Type*) [Ring R] (σ τ : Finset ι) :
    (K.incidence ℤ σ τ : R) = K.incidence R σ τ := by
  classical
  unfold incidence
  split_ifs with h
  · exact RealizationCell.intCast_intIncidence R _ _
  · simp

end Incidence

end AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex.FormanVectorField

section WeightsAndCriticalChains

open _root_.AbstractSimplicialComplex

variable {ι : Type*} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι}
  {V : K.toPreAbstractSimplicialComplex.FormanVectorField}

/-- The terminal `q`-cell of a `V`-trajectory. -/
@[expose] def VTrajectory.termCell {q : ℕ} (P : V.VTrajectory q) : K.RealizationCell q :=
  ⟨⟨P.term, (P.beta_mem _).1⟩, (P.beta_mem _).2⟩

/-- The terminal `q`-cell of a co-`V`-trajectory. -/
@[expose] def CoVTrajectory.termCell {q : ℕ} (Q : V.CoVTrajectory q) : K.RealizationCell q :=
  ⟨⟨Q.term, (Q.beta_mem _).1⟩, (Q.beta_mem _).2⟩

/-- The integer-valued signed weight `∏ i, (-[β_i : α_i] * [β_{i+1} : α_i])` of a
`V`-trajectory. -/
@[expose] def VTrajectory.weightInt {q : ℕ} (P : V.VTrajectory q) : ℤ :=
  ∏ i : Fin P.len,
    (- K.incidence ℤ (P.beta i.castSucc) (P.alpha i) *
      K.incidence ℤ (P.beta i.succ) (P.alpha i))

/-- The signed weight of a `V`-trajectory in any ring `R`, cast from `ℤ`. -/
@[expose] def VTrajectory.weight {q : ℕ} (P : V.VTrajectory q) (R : Type*) [Ring R] : R :=
  (P.weightInt : R)

/-- The integer-valued signed weight `∏ i, (-[τ_i : β_i] * [τ_i : β_{i+1}])` of a
co-`V`-trajectory. -/
@[expose] def CoVTrajectory.weightInt {q : ℕ} (Q : V.CoVTrajectory q) : ℤ :=
  ∏ i : Fin Q.len,
    (- K.incidence ℤ (Q.tau i) (Q.beta i.castSucc) *
      K.incidence ℤ (Q.tau i) (Q.beta i.succ))

/-- The signed weight of a co-`V`-trajectory in any ring `R`, cast from `ℤ`. -/
@[expose] def CoVTrajectory.weight {q : ℕ} (Q : V.CoVTrajectory q) (R : Type*) [Ring R] : R :=
  (Q.weightInt : R)

@[simp] theorem VTrajectory.weight_refl {q : ℕ} {P : V.VTrajectory q} (hlen : P.len = 0)
    (R : Type*) [Ring R] : P.weight R = 1 := by
  simp only [weight, weightInt]
  have hprod : (∏ i : Fin P.len,
      (- K.incidence ℤ (P.beta i.castSucc) (P.alpha i) *
        K.incidence ℤ (P.beta i.succ) (P.alpha i))) = 1 := by
    apply Finset.prod_eq_one; intro i; exfalso; have := i.isLt; omega
  rw [hprod, Int.cast_one]

@[simp] theorem CoVTrajectory.weight_refl {q : ℕ} {Q : V.CoVTrajectory q} (hlen : Q.len = 0)
    (R : Type*) [Ring R] : Q.weight R = 1 := by
  simp only [weight, weightInt]
  have hprod : (∏ i : Fin Q.len,
      (- K.incidence ℤ (Q.tau i) (Q.beta i.castSucc) *
        K.incidence ℤ (Q.tau i) (Q.beta i.succ))) = 1 := by
    apply Finset.prod_eq_one; intro i; exfalso; have := i.isLt; omega
  rw [hprod, Int.cast_one]

/-- Concatenation multiplies trajectory weights. -/
theorem VTrajectory.weight_trans {q : ℕ} (P₁ P₂ : V.VTrajectory q) (h : P₁.term = P₂.init)
    (R : Type*) [Ring R] : (P₁.trans P₂ h).weight R = P₁.weight R * P₂.weight R := by
  classical
  simp only [weight, ← Int.cast_mul]; congr 1; unfold weightInt
  let e : Fin (P₁.len + P₂.len) ≃ Fin P₁.len ⊕ Fin P₂.len := finSumFinEquiv.symm
  let f1 : Fin P₁.len → ℤ := fun j =>
    - K.incidence ℤ (P₁.beta j.castSucc) (P₁.alpha j) *
      K.incidence ℤ (P₁.beta j.succ) (P₁.alpha j)
  let f2 : Fin P₂.len → ℤ := fun j =>
    - K.incidence ℤ (P₂.beta j.castSucc) (P₂.alpha j) *
      K.incidence ℤ (P₂.beta j.succ) (P₂.alpha j)
  have hprod : (∏ i : Fin (P₁.len + P₂.len),
      (- K.incidence ℤ ((P₁.trans P₂ h).beta i.castSucc) ((P₁.trans P₂ h).alpha i) *
        K.incidence ℤ ((P₁.trans P₂ h).beta i.succ) ((P₁.trans P₂ h).alpha i))) =
      ∏ s : Fin P₁.len ⊕ Fin P₂.len, Sum.elim f1 f2 s := by
    refine Fintype.prod_equiv e _ _ fun i => ?_
    induction i using Fin.addCases with
    | left j =>
      have := j.isLt
      have he : e (Fin.castAdd P₂.len j) = Sum.inl j := by
        dsimp [e]; exact finSumFinEquiv.symm_apply_eq.mpr rfl
      rw [he]
      simp only [Sum.elim_inl, f1, trans, Fin.addCases_left, Fin.val_castSucc, Fin.val_castAdd,
        Fin.val_succ]
      rw [dite_eq_left (by omega), dite_eq_left (by omega)]
      have hb0 : (⟨(j : ℕ), by omega⟩ : Fin (P₁.len + 1)) = j.castSucc :=
        Fin.ext (by simp [Fin.val_castSucc])
      have hb1 : (⟨(j : ℕ) + 1, by omega⟩ : Fin (P₁.len + 1)) = j.succ :=
        Fin.ext (by simp [Fin.val_succ])
      rw [hb0, hb1]
    | right j =>
      have := j.isLt
      have he : e (Fin.natAdd P₁.len j) = Sum.inr j := by
        dsimp [e]; exact finSumFinEquiv.symm_apply_eq.mpr rfl
      rw [he]
      simp only [Sum.elim_inr, f2, trans, Fin.addCases_right, Fin.val_castSucc, Fin.val_natAdd,
        Fin.val_succ]
      split_ifs with h1 h2
      · omega
      · have hj0 : (j : ℕ) = 0 := by omega
        rw [show P₁.beta ⟨P₁.len + (j : ℕ), Nat.lt_succ_of_le h1⟩ = P₁.term from
            congrArg P₁.beta (Fin.ext (by simp [hj0])), h,
          show P₂.init = P₂.beta j.castSucc from congrArg P₂.beta (Fin.ext (by simp [hj0])),
          show (⟨P₁.len + (j : ℕ) + 1 - P₁.len, by omega⟩ : Fin (P₂.len + 1)) = j.succ from
            Fin.ext (by simp only [Fin.val_succ]; omega)]
      · omega
      · rw [show (⟨P₁.len + (j : ℕ) - P₁.len, by omega⟩ : Fin (P₂.len + 1)) = j.castSucc from
            Fin.ext (by simp only [Fin.val_castSucc]; omega),
          show (⟨P₁.len + (j : ℕ) + 1 - P₁.len, by omega⟩ : Fin (P₂.len + 1)) = j.succ from
            Fin.ext (by simp only [Fin.val_succ]; omega)]
  exact hprod.trans (Fintype.prod_sum_type (Sum.elim f1 f2))

private abbrev facePairs {ι : Type*} {K : _root_.AbstractSimplicialComplex ι}
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField) : Set K.FacePair :=
  {p : K.FacePair | (p.1.val, p.2.val) ∈ V.pairs}

private abbrev vCell {ι : Type*} {K : _root_.AbstractSimplicialComplex ι}
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (P : V.VTrajectory q) (i : Fin (P.len + 1)) : K.RealizationCell q :=
  ⟨⟨P.beta i, (P.beta_mem i).1⟩, (P.beta_mem i).2⟩

private abbrev coBetaCell {ι : Type*} {K : _root_.AbstractSimplicialComplex ι}
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q : V.CoVTrajectory q) (i : Fin (Q.len + 1)) : K.RealizationCell q :=
  ⟨⟨Q.beta i, (Q.beta_mem i).1⟩, (Q.beta_mem i).2⟩

private abbrev coTauCell {ι : Type*} {K : _root_.AbstractSimplicialComplex ι}
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q : V.CoVTrajectory q) (i : Fin Q.len) : K.RealizationCell (q + 1) :=
  ⟨⟨Q.tau i, (Q.tau_mem i).1⟩, (Q.tau_mem i).2⟩

private def vTrajPrefix {ι : Type*} {K : _root_.AbstractSimplicialComplex ι}
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (P : V.VTrajectory (q + 1)) :
    (k : ℕ) → (hk : k ≤ P.len) →
      K.Trajectory (facePairs V) (vCell P 0) (vCell P ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => .nil
  | k + 1, hk =>
    let idx : Fin P.len := ⟨k, hk⟩
    have hu : ((⟨P.alpha idx, (P.alpha_mem idx).1⟩ : TauCeti.SetLike.Face K),
        (vCell P ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).val) ∉ facePairs V :=
      fun hmem => P.ne_step idx (V.pairUp_unique hmem (P.paired idx))
    (vTrajPrefix P k (Nat.le_of_succ_le hk)).snoc
      ⟨P.alpha idx, (P.alpha_mem idx).1⟩ (P.facet idx).subset
      (by rw [(P.beta_mem ⟨k, _⟩).2, (P.alpha_mem idx).2]) hu (P.paired idx)

private def coTrajPrefix {ι : Type*} {K : _root_.AbstractSimplicialComplex ι}
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q : V.CoVTrajectory q) :
    (k : ℕ) → (hk : k ≤ Q.len) →
      K.CoTrajectory (facePairs V) (coBetaCell Q 0) (coBetaCell Q ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _ => .nil
  | k + 1, hk =>
    let idx : Fin Q.len := ⟨k, hk⟩
    have hu : ((coBetaCell Q ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩).val,
        (coTauCell Q idx).val) ∉ facePairs V :=
      fun hmem => Q.ne_step idx (V.pairUp_inj hmem (Q.paired idx))
    (coTrajPrefix Q k (Nat.le_of_succ_le hk)).snoc (coTauCell Q idx) (Q.facet idx).subset hu
      (Q.paired idx)

private theorem vTraj_stepPairs_append {ι : Type*} {K : _root_.AbstractSimplicialComplex ι}
    {V : Set K.FacePair} {q : ℕ} {β₀ β₁ β₂ : K.RealizationCell q}
    (P₁ : K.Trajectory V β₀ β₁) (P₂ : K.Trajectory V β₁ β₂) :
    (P₁.append P₂).stepPairs = P₁.stepPairs ++ P₂.stepPairs := by
  induction P₁ with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => simp [Trajectory.stepPairs, ih]

private theorem coTraj_stepPairs_append {ι : Type*} {K : _root_.AbstractSimplicialComplex ι}
    {V : Set K.FacePair} {q : ℕ} {α₀ α₁ α₂ : K.RealizationCell q}
    (Q₁ : K.CoTrajectory V α₀ α₁) (Q₂ : K.CoTrajectory V α₁ α₂) :
    (Q₁.append Q₂).stepPairs = Q₁.stepPairs ++ Q₂.stepPairs := by
  induction Q₁ with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [CoTrajectory.stepPairs, ih]

private theorem revStep_init_stepPairs {ι : Type*} {K : _root_.AbstractSimplicialComplex ι}
    {V : Set K.FacePair} {k : ℕ} {τ : K.RealizationCell k} {σ β : K.RealizationCell (k + 1)}
    (P : K.Trajectory V σ β) (hs : τ.val.val ⊆ β.val.val) (hu : (τ.val, β.val) ∉ V) :
    (P.revStep hs hu).init.stepPairs = P.stepPairs.reverse := by
  induction P with
  | nil => rfl
  | @cons _ β₁ _ α _ _ _ _ r ih =>
    change ((r.revStep hs hu).init.append (.cons _ _ _ _ .nil)).stepPairs =
      ((α, β₁.val) :: r.stepPairs).reverse
    rw [coTraj_stepPairs_append, ih hs hu, List.reverse_cons]
    rfl

private theorem vTrajPrefix_stepPairs {ι : Type*} {K : _root_.AbstractSimplicialComplex ι}
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (P : V.VTrajectory (q + 1)) (k : ℕ) (hk : k ≤ P.len) :
    (vTrajPrefix P k hk).stepPairs = List.ofFn fun i : Fin k =>
      ((⟨P.alpha ⟨i, by omega⟩, (P.alpha_mem _).1⟩ : TauCeti.SetLike.Face K),
        (⟨P.beta ⟨i + 1, by omega⟩, (P.beta_mem _).1⟩ : TauCeti.SetLike.Face K)) := by
  induction k with
  | zero => simp [vTrajPrefix, Trajectory.stepPairs]
  | succ k ih =>
    change ((vTrajPrefix P k (Nat.le_of_succ_le hk)).append (.cons _ _ _ _ _ .nil)).stepPairs = _
    rw [vTraj_stepPairs_append, ih (Nat.le_of_succ_le hk), List.ofFn_succ',
      List.concat_eq_append]
    rfl

private theorem coTrajPrefix_stepPairs {ι : Type*} {K : _root_.AbstractSimplicialComplex ι}
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q : V.CoVTrajectory q) (k : ℕ) (hk : k ≤ Q.len) :
    (coTrajPrefix Q k hk).stepPairs = List.ofFn fun i : Fin k =>
      ((⟨Q.beta ⟨i + 1, by omega⟩, (Q.beta_mem _).1⟩ : TauCeti.SetLike.Face K),
        (⟨Q.tau ⟨i, by omega⟩, (Q.tau_mem _).1⟩ : TauCeti.SetLike.Face K)) := by
  induction k with
  | zero => simp [coTrajPrefix, CoTrajectory.stepPairs]
  | succ k ih =>
    change ((coTrajPrefix Q k (Nat.le_of_succ_le hk)).append (.cons _ _ _ _ .nil)).stepPairs = _
    rw [coTraj_stepPairs_append, ih (Nat.le_of_succ_le hk), List.ofFn_succ',
      List.concat_eq_append]
    rfl

private theorem vTrajPrefix_weight_int {ι : Type*} [LinearOrder ι]
    {K : _root_.AbstractSimplicialComplex ι}
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (P : V.VTrajectory (q + 1)) (k : ℕ) (hk : k ≤ P.len) :
    (vTrajPrefix P k hk).weight ℤ =
      ∏ i : Fin k,
        (- K.incidence ℤ (P.beta ⟨i, by omega⟩) (P.alpha ⟨i, by omega⟩) *
          K.incidence ℤ (P.beta ⟨i + 1, by omega⟩) (P.alpha ⟨i, by omega⟩)) := by
  induction k with
  | zero => exact (Finset.prod_eq_one fun i _ => Fin.elim0 i).symm
  | succ k ih =>
    dsimp only [vTrajPrefix]
    rw [Trajectory.weight_snoc, ih (Nat.le_of_succ_le hk), Fin.prod_univ_castSucc]
    congr 1
    simp only [RealizationCell.incidence_def, ← K.incidence_eq_boundaryCell ℤ, Fin.val_last]
    ring

private theorem coTrajPrefix_weight_int {ι : Type*} [LinearOrder ι]
    {K : _root_.AbstractSimplicialComplex ι}
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q : V.CoVTrajectory q) (k : ℕ) (hk : k ≤ Q.len) :
    (coTrajPrefix Q k hk).weight ℤ =
      ∏ i : Fin k,
        (- K.incidence ℤ (Q.tau ⟨i, by omega⟩) (Q.beta ⟨i, by omega⟩) *
          K.incidence ℤ (Q.tau ⟨i, by omega⟩) (Q.beta ⟨i + 1, by omega⟩)) := by
  induction k with
  | zero => exact (Finset.prod_eq_one fun i _ => Fin.elim0 i).symm
  | succ k ih =>
    dsimp only [coTrajPrefix]
    rw [CoTrajectory.weight_snoc, ih (Nat.le_of_succ_le hk), Fin.prod_univ_castSucc]
    congr 1
    simp only [RealizationCell.incidence_def, ← K.incidence_eq_boundaryCell ℤ, Fin.val_last]
    ring

/-- Reversing the interior of a `V`-trajectory relates its weight to the resulting co-`V`-trajectory
weight via the two endpoint incidences. -/
theorem VTrajectory.toCoVTrajectory_weight {q : ℕ} (P : V.VTrajectory (q + 1))
    (hlen : 0 < P.len) (R : Type*) [Ring R] :
    P.weight R =
      (- K.incidence R P.init (P.toCoVTrajectory hlen).term *
        K.incidence R P.term (P.toCoVTrajectory hlen).init) *
      (P.toCoVTrajectory hlen).weight R := by
  simp only [VTrajectory.weight, CoVTrajectory.weight, ← K.incidence_int_cast R,
    ← Int.cast_neg, ← Int.cast_mul]
  congr 1
  let Q := P.toCoVTrajectory hlen
  let r1 := P.len - 1
  have hr1 : r1 < P.len := Nat.sub_lt hlen zero_lt_one
  have hQ0 : Q.beta 0 = P.alpha ⟨r1, hr1⟩ := rfl
  have hQl : Q.beta (Fin.last Q.len) = P.alpha ⟨0, hlen⟩ := P.toCoVTrajectory_term hlen
  have hsub_last :
      (coBetaCell Q 0).val.val ⊆ (vCell P ⟨r1, Nat.lt_succ_of_le
          (Nat.sub_le P.len 1)⟩).val.val := by
    change Q.beta 0 ⊆ P.beta ⟨r1, Nat.lt_succ_of_le (Nat.sub_le P.len 1)⟩
    rw [hQ0]; exact (P.facet ⟨r1, hr1⟩).subset
  have hu_last : ((coBetaCell Q 0).val,
      (vCell P ⟨r1, Nat.lt_succ_of_le (Nat.sub_le P.len 1)⟩).val) ∉ facePairs V := by
    intro hmem
    change (Q.beta 0, P.beta ⟨r1, Nat.lt_succ_of_le (Nat.sub_le P.len 1)⟩) ∈ V.pairs at hmem
    rw [hQ0] at hmem
    exact P.ne_step ⟨r1, hr1⟩ (V.pairUp_unique hmem (P.paired ⟨r1, hr1⟩))
  let S : K.StepTrajectory (facePairs V) (vCell P 0) (coBetaCell Q 0) :=
    ⟨vCell P ⟨r1, Nat.lt_succ_of_le (Nat.sub_le P.len 1)⟩,
      vTrajPrefix P r1 (Nat.sub_le P.len 1), hsub_last, hu_last⟩
  have hsub_co : (coBetaCell Q (Fin.last Q.len)).val.val ⊆ (vCell P 0).val.val := by
    change Q.beta (Fin.last Q.len) ⊆ P.beta 0
    rw [hQl]; exact (P.facet ⟨0, hlen⟩).subset
  have hu_co : ((coBetaCell Q (Fin.last Q.len)).val, (vCell P 0).val) ∉ facePairs V := by
    intro hmem
    change (Q.beta (Fin.last Q.len), P.beta 0) ∈ V.pairs at hmem
    rw [hQl] at hmem
    exact P.ne_step ⟨0, hlen⟩ (V.pairUp_unique hmem (P.paired ⟨0, hlen⟩))
  let S_co : K.StepCoTrajectory (facePairs V) (coBetaCell Q 0) (vCell P 0) :=
    ⟨coBetaCell Q (Fin.last Q.len), coTrajPrefix Q Q.len le_rfl, hsub_co, hu_co⟩
  have hrev_eq : K.stepTrajectoryRevEquiv (facePairs V) (vCell P 0) (coBetaCell Q 0) S = S_co := by
    refine StepCoTrajectory.ext_stepPairs ?_
    change (S.init.revStep S.subset_last S.unpaired_last).init.stepPairs = S_co.init.stepPairs
    rw [revStep_init_stepPairs, vTrajPrefix_stepPairs, coTrajPrefix_stepPairs]
    have hrlen : Q.len = r1 := rfl
    refine List.ext_getElem (by simp [hrlen]) fun i h1 h2 => ?_
    have hi : i < r1 := by simpa only [List.length_reverse, List.length_ofFn, hrlen] using h1
    rw [List.getElem_reverse]
    simp only [List.length_ofFn, List.getElem_ofFn, Prod.mk.injEq]
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · dsimp only [Q, toCoVTrajectory]
      exact congrArg P.alpha (Fin.ext (by simp only [r1]; omega))
    · dsimp only [Q, toCoVTrajectory]
      exact congrArg P.beta (Fin.ext (by simp only [r1]; omega))
  have hw := K.weight_stepTrajectoryRevEquiv (facePairs V) ℤ (vCell P 0) (coBetaCell Q 0) S
  rw [hrev_eq] at hw
  have hS_wt : S.weight ℤ =
      (vTrajPrefix P r1 (Nat.sub_le P.len 1)).weight ℤ *
        K.incidence ℤ (P.beta ⟨r1, Nat.lt_succ_of_le (Nat.sub_le P.len 1)⟩) Q.init := by
    rw [StepTrajectory.weight_def, RealizationCell.incidence_def, ← K.incidence_eq_boundaryCell ℤ]
    rfl
  have hSco_wt : S_co.weight ℤ =
      (coTrajPrefix Q Q.len le_rfl).weight ℤ * K.incidence ℤ P.init Q.term := by
    change S_co.init.weight ℤ * (vCell P 0).incidence ℤ S_co.lastLower = _
    rw [RealizationCell.incidence_def, ← K.incidence_eq_boundaryCell ℤ]
    rfl
  have hP_split : P.weightInt =
      (vTrajPrefix P r1 (Nat.sub_le P.len 1)).weight ℤ *
        (- K.incidence ℤ (P.beta ⟨r1, Nat.lt_succ_of_le (Nat.sub_le P.len 1)⟩) Q.init *
          K.incidence ℤ P.term Q.init) := by
    have hlen_eq : P.len = r1 + 1 := (Nat.sub_add_cancel hlen).symm
    have hW_eq : P.weightInt =
        ∏ i : Fin (r1 + 1),
          (- K.incidence ℤ (P.beta ⟨i, by omega⟩) (P.alpha ⟨i, by omega⟩) *
            K.incidence ℤ (P.beta ⟨i + 1, by omega⟩) (P.alpha ⟨i, by omega⟩)) :=
      Fintype.prod_equiv (finCongr hlen_eq) _ _ fun _ => rfl
    rw [hW_eq, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← vTrajPrefix_weight_int P r1 (Nat.sub_le P.len 1)]
    rw [show P.beta ⟨r1 + 1, by omega⟩ = P.term from
      (congrArg P.beta (Fin.ext (Nat.sub_add_cancel hlen))).trans P.term_def.symm]
    rfl
  have hQ_wt : Q.weightInt = (coTrajPrefix Q Q.len le_rfl).weight ℤ :=
    (coTrajPrefix_weight_int Q Q.len le_rfl).symm
  have hsq : K.incidence ℤ (P.beta ⟨r1, Nat.lt_succ_of_le (Nat.sub_le P.len 1)⟩) Q.init *
      K.incidence ℤ (P.beta ⟨r1, Nat.lt_succ_of_le (Nat.sub_le P.len 1)⟩) Q.init = 1 := by
    refine K.incidence_sq_eq_one ℤ (P.beta_mem _).1 (P.alpha_mem ⟨r1, hr1⟩).1
      (P.facet ⟨r1, hr1⟩) ?_
    rw [VTrajectory.toCoVTrajectory_init, (P.beta_mem _).2, (P.alpha_mem ⟨r1, hr1⟩).2]
  have heq : S_co.weight ℤ = S.weight ℤ := hw
  rw [hSco_wt, hS_wt, ← hQ_wt] at heq
  have hmul := congrArg (· * K.incidence ℤ P.term Q.init) heq.symm
  rw [hP_split]
  calc (vTrajPrefix P r1 (Nat.sub_le P.len 1)).weight ℤ *
          (-K.incidence ℤ (P.beta ⟨r1, Nat.lt_succ_of_le (Nat.sub_le P.len 1)⟩) Q.init *
            K.incidence ℤ P.term Q.init)
      = -(((vTrajPrefix P r1 (Nat.sub_le P.len 1)).weight ℤ *
          K.incidence ℤ (P.beta ⟨r1, Nat.lt_succ_of_le (Nat.sub_le P.len 1)⟩) Q.init) *
          K.incidence ℤ P.term Q.init) := by ring
    _ = -((Q.weightInt * K.incidence ℤ P.init Q.term) * K.incidence ℤ P.term Q.init) :=
        congrArg Neg.neg hmul
    _ = (-K.incidence ℤ P.init Q.term * K.incidence ℤ P.term Q.init) * Q.weightInt := by ring

/-- Appending `(α₁, η₁)` when reversing a `V`-trajectory relates weights cleanly. -/
theorem VTrajectory.reverseWithPair_weight {q : ℕ} (P : V.VTrajectory (q + 1)) (hlen : 0 < P.len)
    {α η : Finset ι} (hα : α ∈ K) (hpair : (α, η) ∈ V.pairs) (hinit : P.init = η)
    (R : Type*) [Ring R] :
    (P.reverseWithPair hlen hα hpair hinit).weight R =
      K.incidence R η α * K.incidence R P.term (P.alpha ⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩) *
        P.weight R := by
  simp only [VTrajectory.weight, CoVTrajectory.weight, ← K.incidence_int_cast R, ← Int.cast_mul]
  congr 1
  let Q := P.reverseWithPair hlen hα hpair hinit
  let Q0 := P.toCoVTrajectory hlen
  have hlen_eq : Q.len = (P.len - 1) + 1 := (Nat.sub_add_cancel hlen).symm
  have hQ_wt :
      Q.weightInt = Q0.weightInt * (- K.incidence ℤ P.init Q0.term * K.incidence ℤ η α) := by
    let f : Fin Q.len → ℤ := fun i =>
      - K.incidence ℤ (Q.tau i) (Q.beta i.castSucc) * K.incidence ℤ (Q.tau i) (Q.beta i.succ)
    have heq : Q.weightInt = ∏ i : Fin ((P.len - 1) + 1), f ⟨i, by omega⟩ :=
      Fintype.prod_equiv (finCongr hlen_eq) f _ fun _ => rfl
    rw [heq, Fin.prod_univ_castSucc]
    congr 1
    · have heq0 : Q0.weightInt =
          ∏ i : Fin (P.len - 1),
            (- K.incidence ℤ (Q0.tau i) (Q0.beta i.castSucc) *
              K.incidence ℤ (Q0.tau i) (Q0.beta i.succ)) := rfl
      rw [heq0]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : (i : ℕ) < P.len - 1 := i.isLt
      dsimp only [f, Q, Q0, reverseWithPair, toCoVTrajectory]
      rw [dite_eq_left (by simp only [Fin.val_castSucc]; omega),
        dite_eq_left (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)]
      rfl
    · dsimp only [f, Q, Q0, reverseWithPair]
      rw [dite_eq_left (by simp only [Fin.val_castSucc, Fin.val_last]; omega),
        dite_eq_right (by simp only [Fin.val_succ, Fin.val_last]; omega)]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [show P.beta ⟨P.len - 1 - (P.len - 1), by omega⟩ = P.init from
          congrArg P.beta (Fin.ext (by simp)),
        show P.alpha ⟨P.len - 1 - (P.len - 1), by omega⟩ = Q0.term from
          (congrArg P.alpha (Fin.ext (Nat.sub_self (P.len - 1)))).trans
            (P.toCoVTrajectory_term hlen).symm,
        hinit]
  have hsq1 : K.incidence ℤ P.term Q0.init * K.incidence ℤ P.term Q0.init = 1 := by
    refine K.incidence_sq_eq_one ℤ (P.beta_mem _).1 (P.alpha_mem _).1 ?_ ?_
    · rw [VTrajectory.term_def, VTrajectory.toCoVTrajectory_init,
        show Fin.last P.len = (⟨P.len - 1, Nat.sub_lt hlen zero_lt_one⟩ : Fin P.len).succ from
          Fin.ext (by simp only [Fin.val_last, Fin.val_succ]; omega)]
      exact V.ssubset_of_mem (P.paired _)
    · rw [VTrajectory.term_def, VTrajectory.toCoVTrajectory_init,
        (P.beta_mem _).2, (P.alpha_mem _).2]
  have hP_wt : P.weightInt = (- K.incidence ℤ P.init Q0.term * K.incidence ℤ P.term Q0.init) *
      Q0.weightInt := by
    simpa only [VTrajectory.weight, CoVTrajectory.weight, Int.cast_id] using
      P.toCoVTrajectory_weight hlen ℤ
  rw [hQ_wt, hP_wt, ← hinit]
  change Q0.weightInt * (-K.incidence ℤ P.init Q0.term * K.incidence ℤ P.init α) =
    K.incidence ℤ P.init α * K.incidence ℤ P.term Q0.init *
      ((-K.incidence ℤ P.init Q0.term * K.incidence ℤ P.term Q0.init) * Q0.weightInt)
  calc Q0.weightInt * (-K.incidence ℤ P.init Q0.term * K.incidence ℤ P.init α)
      = Q0.weightInt * (-K.incidence ℤ P.init Q0.term * K.incidence ℤ P.init α) * 1 := by ring
    _ = Q0.weightInt * (-K.incidence ℤ P.init Q0.term * K.incidence ℤ P.init α) *
          (K.incidence ℤ P.term Q0.init * K.incidence ℤ P.term Q0.init) := by rw [hsq1]
    _ = K.incidence ℤ P.init α * K.incidence ℤ P.term Q0.init *
          ((-K.incidence ℤ P.init Q0.term * K.incidence ℤ P.term Q0.init) * Q0.weightInt) := by ring

/-- Reversing a closed nontrivial co-`V`-trajectory preserves weight on the nose. -/
theorem CoVTrajectory.closedToVTrajectory_weight {q : ℕ} (Q : V.CoVTrajectory q) (hlen : 0 < Q.len)
    (hclosed : Q.term = Q.init) (R : Type*) [Ring R] :
    (Q.closedToVTrajectory hlen hclosed).weight R = Q.weight R := by
  simp only [VTrajectory.weight, CoVTrajectory.weight]; congr 1
  let P := Q.closedToVTrajectory hlen hclosed
  have hlenP : 0 < P.len := hlen
  let Q0 := P.toCoVTrajectory hlenP
  have hlen_eq : Q.len = (Q.len - 1) + 1 := (Nat.add_sub_of_le hlen).symm.trans (add_comm _ _)
  have hQ_split : Q.weightInt =
      (- K.incidence ℤ (Q.tau ⟨0, hlen⟩) Q.init *
        K.incidence ℤ (Q.tau ⟨0, hlen⟩) (Q.beta ⟨1, Nat.succ_lt_succ hlen⟩)) * Q0.weightInt := by
    let f : Fin Q.len → ℤ := fun i =>
      - K.incidence ℤ (Q.tau i) (Q.beta i.castSucc) * K.incidence ℤ (Q.tau i) (Q.beta i.succ)
    have heq : Q.weightInt = ∏ i : Fin ((Q.len - 1) + 1), f ⟨i, by omega⟩ :=
      Fintype.prod_equiv (finCongr hlen_eq) f _ fun _ => rfl
    rw [heq, Fin.prod_univ_succ]
    congr 1
    · have heq0 : Q0.weightInt =
          ∏ i : Fin (Q.len - 1),
            (- K.incidence ℤ (Q0.tau i) (Q0.beta i.castSucc) *
              K.incidence ℤ (Q0.tau i) (Q0.beta i.succ)) := rfl
      rw [heq0]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : (i : ℕ) < Q.len - 1 := i.isLt
      dsimp only [f, Q0, P, VTrajectory.toCoVTrajectory, closedToVTrajectory]
      rw [dite_eq_right (by omega)]
      refine congrArg₂ (· * ·)
        (congrArg Neg.neg (congrArg₂ (K.incidence ℤ)
          (congrArg Q.tau (Fin.ext (by simp only [Fin.val_succ]; omega)))
          (congrArg Q.beta (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)))))
        (congrArg₂ (K.incidence ℤ)
          (congrArg Q.tau (Fin.ext (by simp only [Fin.val_succ]; omega)))
          (congrArg Q.beta (Fin.ext (by simp only [Fin.val_succ]; omega))))
  have hPinit : P.init = Q.tau ⟨0, hlen⟩ := rfl
  have hPterm : P.term = Q.tau ⟨0, hlen⟩ := by
    change (if hi : ((Fin.last Q.len : Fin (Q.len + 1)) : ℕ) = 0 then Q.tau ⟨0, hlen⟩
        else Q.tau ⟨Q.len - ((Fin.last Q.len : Fin (Q.len + 1)) : ℕ), by omega⟩) = _
    rw [dite_eq_right (by simp [Fin.val_last]; omega)]
    exact congrArg Q.tau (Fin.ext (by simp [Fin.val_last]))
  have hQ0term : Q0.term = Q.init := by
    change (P.toCoVTrajectory hlenP).term = Q.init
    rw [VTrajectory.toCoVTrajectory_term P hlenP]
    exact (congrArg Q.beta (Fin.ext (by simp [Fin.val_last]))).trans (Q.term_def.symm.trans hclosed)
  have hQ0init : Q0.init = Q.beta ⟨1, Nat.succ_lt_succ hlen⟩ := by
    change (P.toCoVTrajectory hlenP).init = _
    rw [VTrajectory.toCoVTrajectory_init P hlenP]
    exact congrArg Q.beta (Fin.ext (by change Q.len - (Q.len - 1) = 1; omega))
  have hP_wt : P.weightInt = (- K.incidence ℤ P.init Q0.term * K.incidence ℤ P.term Q0.init) *
      Q0.weightInt := by
    simpa only [VTrajectory.weight, CoVTrajectory.weight, Int.cast_id] using
      P.toCoVTrajectory_weight hlenP ℤ
  rw [hP_wt, hQ_split, hPinit, hPterm, hQ0term, hQ0init]

/-- The **critical chain** `criticalChain V R q σ` (often written `σ⃗^(V)`): the sum over all
`V`-trajectories `P` of dimension `q` starting at `σ` of `P.weight R • single P.termCell 1`. -/
@[expose] def criticalChain (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] (q : ℕ) (σ : Finset ι) :
    TauCeti.OrderedSimplicialChain K R q :=
  have : Finite (V.VTrajectory q) := hgrad.finite_vTrajectory hfin q
  have : Fintype (V.VTrajectory q) := Fintype.ofFinite _
  ∑ P : V.VTrajectory q with P.init = σ, P.weight R • Finsupp.single P.termCell 1

/-- The **co-critical chain** `coCriticalChain V R q σ` (often written `σ⃖^(V)`): the sum over
all co-`V`-trajectories `Q` of dimension `q` starting at `σ` of
`Q.weight R • single Q.termCell 1`. -/
@[expose] def coCriticalChain (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] (q : ℕ) (σ : Finset ι) :
    TauCeti.OrderedSimplicialChain K R q :=
  have : Finite (V.CoVTrajectory q) := hgrad.finite_coVTrajectory hfin q
  have : Fintype (V.CoVTrajectory q) := Fintype.ofFinite _
  ∑ Q : V.CoVTrajectory q with Q.init = σ, Q.weight R • Finsupp.single Q.termCell 1

private theorem criticalChain_eq_sum (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] (q : ℕ) (σ : Finset ι) [Fintype (V.VTrajectory q)] :
    V.criticalChain hgrad hfin R q σ =
      ∑ P : V.VTrajectory q with P.init = σ, P.weight R • Finsupp.single P.termCell 1 := by
  unfold criticalChain
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem coCriticalChain_eq_sum (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] (q : ℕ) (σ : Finset ι) [Fintype (V.CoVTrajectory q)] :
    V.coCriticalChain hgrad hfin R q σ =
      ∑ Q : V.CoVTrajectory q with Q.init = σ, Q.weight R • Finsupp.single Q.termCell 1 := by
  unfold coCriticalChain
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- If `σ` is not a `q`-face of `K`, its critical chain is zero. -/
theorem criticalChain_eq_zero_of_not_mem (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} {σ : Finset ι} (h : ¬ (σ ∈ K ∧ σ.card = q + 1)) :
    V.criticalChain hgrad hfin R q σ = 0 := by
  have : Finite (V.VTrajectory q) := hgrad.finite_vTrajectory hfin q
  have : Fintype (V.VTrajectory q) := Fintype.ofFinite _
  rw [criticalChain_eq_sum]; apply Finset.sum_eq_zero
  intro P hP; rw [Finset.mem_filter] at hP; exact (h (hP.2 ▸ P.beta_mem 0)).elim

/-- If `σ` is not a `q`-face of `K`, its co-critical chain is zero. -/
theorem coCriticalChain_eq_zero_of_not_mem (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} {σ : Finset ι} (h : ¬ (σ ∈ K ∧ σ.card = q + 1)) :
    V.coCriticalChain hgrad hfin R q σ = 0 := by
  have : Finite (V.CoVTrajectory q) := hgrad.finite_coVTrajectory hfin q
  have : Fintype (V.CoVTrajectory q) := Fintype.ofFinite _
  rw [coCriticalChain_eq_sum]; apply Finset.sum_eq_zero
  intro Q hQ; rw [Finset.mem_filter] at hQ; exact (h (hQ.2 ▸ Q.beta_mem 0)).elim

/-- The coefficient of a critical `q`-cell `σ` in its own critical chain is `1`. -/
theorem criticalChain_apply_self (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} {σ : Finset ι}
    (hcrit : V.IsCritical σ) (hcard : σ.card = q + 1) :
    V.criticalChain hgrad hfin R q σ ⟨⟨σ, hcrit.1⟩, hcard⟩ = 1 := by
  have : Finite (V.VTrajectory q) := hgrad.finite_vTrajectory hfin q
  have : Fintype (V.VTrajectory q) := Fintype.ofFinite _
  rw [criticalChain_eq_sum, sum_apply]
  let P₀ : V.VTrajectory q := VTrajectory.refl V hcrit.1 hcard
  have hsum : ∀ x ∈ (Finset.univ.filter (fun P : V.VTrajectory q => P.init = σ)),
      x ≠ P₀ → (x.weight R • Finsupp.single x.termCell (1 : R)) ⟨⟨σ, hcrit.1⟩, hcard⟩ = 0 := by
    intro P hP hne; rw [Finset.mem_filter] at hP
    by_cases hterm : P.term = σ
    · have hlen0 : P.len = 0 := by
        by_contra hnz; exact hgrad P (Nat.pos_of_ne_zero hnz) (hterm.trans hP.2.symm)
      exfalso; apply hne; apply VTrajectory.ext hlen0
      intro i; rw [show i = 0 from Fin.ext (by omega)]; exact hP.2
    · have hcne : P.termCell ≠ ⟨⟨σ, hcrit.1⟩, hcard⟩ :=
        fun heq => hterm (congrArg (fun c => c.val.val) heq)
      simp [hcne]
  have hmem0 : P₀ ∈ Finset.univ.filter (fun P : V.VTrajectory q => P.init = σ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ P₀, rfl⟩
  rw [Finset.sum_eq_single P₀ hsum (fun hmem => False.elim (hmem hmem0))]
  have htc : P₀.termCell = ⟨⟨σ, hcrit.1⟩, hcard⟩ := Subtype.ext (Subtype.ext rfl)
  simp [htc, VTrajectory.weight_refl (P := P₀) rfl R]

/-- The coefficient of a critical `q`-cell `σ` in its own co-critical chain is `1`. -/
theorem coCriticalChain_apply_self (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} {σ : Finset ι}
    (hcrit : V.IsCritical σ) (hcard : σ.card = q + 1) :
    V.coCriticalChain hgrad hfin R q σ ⟨⟨σ, hcrit.1⟩, hcard⟩ = 1 := by
  have : Finite (V.CoVTrajectory q) := hgrad.finite_coVTrajectory hfin q
  have : Fintype (V.CoVTrajectory q) := Fintype.ofFinite _
  rw [coCriticalChain_eq_sum, sum_apply]
  let Q₀ : V.CoVTrajectory q := CoVTrajectory.refl V hcrit.1 hcard
  have hsum : ∀ x ∈ (Finset.univ.filter (fun Q : V.CoVTrajectory q => Q.init = σ)),
      x ≠ Q₀ → (x.weight R • Finsupp.single x.termCell (1 : R)) ⟨⟨σ, hcrit.1⟩, hcard⟩ = 0 := by
    intro Q hQ hne; rw [Finset.mem_filter] at hQ
    by_cases hterm : Q.term = σ
    · have hlen0 : Q.len = 0 := by
        by_contra hnz
        exact hgrad.no_closed_coVTrajectory Q (Nat.pos_of_ne_zero hnz) (hterm.trans hQ.2.symm)
      exfalso; apply hne; apply CoVTrajectory.ext hlen0
      intro i; rw [show i = 0 from Fin.ext (by omega)]; exact hQ.2
    · have hcne : Q.termCell ≠ ⟨⟨σ, hcrit.1⟩, hcard⟩ :=
        fun heq => hterm (congrArg (fun c => c.val.val) heq)
      simp [hcne]
  have hmem0 : Q₀ ∈ Finset.univ.filter (fun Q : V.CoVTrajectory q => Q.init = σ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ Q₀, rfl⟩
  rw [Finset.sum_eq_single Q₀ hsum (fun hmem => False.elim (hmem hmem0))]
  have htc : Q₀.termCell = ⟨⟨σ, hcrit.1⟩, hcard⟩ := Subtype.ext (Subtype.ext rfl)
  simp [htc, CoVTrajectory.weight_refl (Q := Q₀) rfl R]

/-- The support of `criticalChain V R q σ` is contained in `{σ} ∪ V.downSet`. -/
theorem criticalChain_support_subset (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} {σ : Finset ι}
    {c : K.RealizationCell q} (hc : c ∈ (V.criticalChain hgrad hfin R q σ).support) :
    c.val.val = σ ∨ c.val.val ∈ V.downSet := by
  have : Finite (V.VTrajectory q) := hgrad.finite_vTrajectory hfin q
  have : Fintype (V.VTrajectory q) := Fintype.ofFinite _
  rw [Finsupp.mem_support_iff, criticalChain_eq_sum, sum_apply] at hc
  obtain ⟨P, hP, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [Finset.mem_filter] at hP
  have hceq : P.termCell = c := by
    by_contra hne; apply hterm_ne; simp [hne]
  rw [← hceq]
  by_cases hlen : P.len = 0
  · exact Or.inl ((VTrajectory.init_eq_term_of_len_zero hlen).symm.trans hP.2)
  · exact Or.inr (VTrajectory.term_mem_downSet_of_pos (Nat.pos_of_ne_zero hlen))

/-- The support of `coCriticalChain V R q σ` is contained in `{σ} ∪ V.upSet`. -/
theorem coCriticalChain_support_subset (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} {σ : Finset ι}
    {c : K.RealizationCell q} (hc : c ∈ (V.coCriticalChain hgrad hfin R q σ).support) :
    c.val.val = σ ∨ c.val.val ∈ V.upSet := by
  have : Finite (V.CoVTrajectory q) := hgrad.finite_coVTrajectory hfin q
  have : Fintype (V.CoVTrajectory q) := Fintype.ofFinite _
  rw [Finsupp.mem_support_iff, coCriticalChain_eq_sum, sum_apply] at hc
  obtain ⟨Q, hQ, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [Finset.mem_filter] at hQ
  have hceq : Q.termCell = c := by
    by_contra hne; apply hterm_ne; simp [hne]
  rw [← hceq]
  by_cases hlen : Q.len = 0
  · exact Or.inl ((CoVTrajectory.init_eq_term_of_len_zero hlen).symm.trans hQ.2)
  · exact Or.inr (CoVTrajectory.term_mem_upSet_of_pos (Nat.pos_of_ne_zero hlen))

end WeightsAndCriticalChains

end PreAbstractSimplicialComplex.FormanVectorField
