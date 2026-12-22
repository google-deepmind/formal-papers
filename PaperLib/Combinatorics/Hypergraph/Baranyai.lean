module

public import PaperLib.Combinatorics.Hypergraph.Factorization
public import PaperLib.Combinatorics.Hypergraph.Kneser

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Hypergraph.BaranyaiPartition
import TauCeti.Combinatorics.Network.Rounding

/-!
# Baranyai's Typed Hypergraph 1-Factorization Theorem and Complete / Bipartite Applications

This module establishes Baranyai's (1975) typed hypergraph 1-factorization theorem under standard
Lean axioms via the integer-rounding network circulation theorem
(`TauCeti.exists_integerRounding_isCirculation`), together with its classical applications to
complete `r`-uniform hypergraphs (`Hypergraph.completeUniform V r` and
`TauCeti.UniformHypergraph.complete k V`), its balanced bipartite `r`-uniform refinement on `X ⊕ Y`,
and concrete non-vacuity and sharpness witnesses.

## Main declarations

- `Hypergraph.exists_typed_baranyai_factorization`: general typed Baranyai factorization on
  `Finset (Fin N)`.
- `Hypergraph.exists_oneFactorization_completeUniform`: Baranyai's 1-factorization of
  `completeUniform V r` whenever `1 ≤ r` and `r ∣ Fintype.card V`.
- `Hypergraph.choose_two_mul_sub_two_mul_choose`,
  `Hypergraph.two_mul_dvd_choose_two_mul_sub_two_mul_choose`,
  `Hypergraph.dvd_choose_mul_choose`, `Hypergraph.two_mul_dvd_choose_sq`: binomial divisibility
  identities for balanced bipartite `r`-uniform hypergraphs.
- `Hypergraph.exists_bipartite_baranyai_factorization`: balanced bipartite `r`-uniform
  1-factorization partitioning all cross-`r`-subsets of `X ⊕ Y` into `1`-factors of size `2 * k`.
- `Hypergraph.exists_oneFactorization_completeUniform_fin_four`,
  `Hypergraph.not_exists_oneFactor_completeUniform_fin_three`: concrete witness on `Fin 4` and
  sharpness witness for divisibility on `Fin 3`.
- `TauCeti.UniformHypergraph.IsOneFactorization.card_eq_of_complete`,
  `TauCeti.UniformHypergraph.exists_isOneFactorization_complete_of_dvd`,
  `TauCeti.UniformHypergraph.isOneFactorable_complete_iff`,
  `TauCeti.UniformHypergraph.isOneFactorable_complete_iff_dvd`: Baranyai's 1-factorization theorem
  and exact divisibility characterization on `TauCeti.UniformHypergraph.complete`, with witnesses
  `isOneFactorable_complete_two_fin_one`, `isOneFactorable_complete_two_fin_four`, and
  `not_isOneFactorable_complete_two_fin_three`.

## References

* Smruti Prava Dash, *Vertex-Domatic, Edge-Domatic and Total Domatic Number of Uniform
  Hypergraphs*, arXiv:2009.02783 (2020) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Function Hypergraph

namespace Hypergraph

/-! ### 1. General Typed Baranyai Factorization -/

section TypedBaranyai

private abbrev BaranyaiNode (T : Type*) (M m : ℕ) :=
  Unit ⊕ Fin M ⊕ (T × {S : Finset ℕ // S ∈ (Finset.range m).powerset})

private def BaranyaiQuiver {T : Type*} {M k m : ℕ} (initType : Fin M → Fin k → T)
    (assign : Fin M → Fin k → Finset ℕ) :
    BaranyaiNode T M m → BaranyaiNode T M m → Type
  | Sum.inl (), Sum.inr (Sum.inl _) => Unit
  | Sum.inr (Sum.inl j), Sum.inr (Sum.inr ⟨τ, S⟩) =>
      {i : Fin k // initType j i = τ ∧ assign j i = S.val}
  | Sum.inr (Sum.inr _), Sum.inl () => Unit
  | _, _ => Empty

private local instance instBaranyaiQuiverFintype {T : Type*} [DecidableEq T] {M k m : ℕ}
    (initType : Fin M → Fin k → T) (assign : Fin M → Fin k → Finset ℕ)
    (x y : BaranyaiNode T M m) : Fintype (BaranyaiQuiver initType assign x y) :=
  match x, y with
  | Sum.inl (), Sum.inr (Sum.inl _) => inferInstanceAs (Fintype Unit)
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ⟨_, _⟩) => inferInstanceAs (Fintype {_i : Fin k // _})
  | Sum.inr (Sum.inr _), Sum.inl () => inferInstanceAs (Fintype Unit)
  | Sum.inl (), Sum.inl () | Sum.inl (), Sum.inr (Sum.inr _) | Sum.inr (Sum.inl _), Sum.inl ()
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _)
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => inferInstanceAs (Fintype Empty)

private def baranyaiArrow {T : Type*} {M k m : ℕ} (initType : Fin M → Fin k → T)
    (assign : Fin M → Fin k → Finset ℕ) (hsub : ∀ j i, assign j i ⊆ Finset.range m)
    (j : Fin M) (i : Fin k) :
    BaranyaiQuiver initType assign (Sum.inr (Sum.inl j))
      (Sum.inr (Sum.inr ⟨initType j i, ⟨assign j i, Finset.mem_powerset.mpr (hsub j i)⟩⟩)) :=
  ⟨i, rfl, rfl⟩

private lemma baranyai_assignment_arrow_eq {T K : Type*} {M k m : ℕ}
    {initType : Fin M → Fin k → T} {assign : Fin M → Fin k → Finset ℕ}
    (hsub : ∀ j i, assign j i ⊆ Finset.range m)
    (g : TauCeti.Assignment (BaranyaiQuiver initType assign) K) {j : Fin M} {τ : T}
    {S : {S : Finset ℕ // S ∈ (Finset.range m).powerset}}
    (e : BaranyaiQuiver initType assign (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr ⟨τ, S⟩))) :
    g e = g (baranyaiArrow initType assign hsub j e.val) := by
  rcases e with ⟨i, hτ, hS⟩; subst hτ
  have hS' : (⟨assign j i, Finset.mem_powerset.mpr (hsub j i)⟩ :
      {S : Finset ℕ // S ∈ (Finset.range m).powerset}) = S := Subtype.ext hS
  subst hS'; rfl

private def baranyaiLeftSumEquiv {T : Type*} {M k m : ℕ}
    (initType : Fin M → Fin k → T) (assign : Fin M → Fin k → Finset ℕ)
    (hsub : ∀ j i, assign j i ⊆ Finset.range m) (j : Fin M) :
    (Σ p : T × {S : Finset ℕ // S ∈ (Finset.range m).powerset},
      BaranyaiQuiver initType assign (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr p))) ≃ Fin k where
  toFun x := x.2.val
  invFun i := ⟨(initType j i, ⟨assign j i, Finset.mem_powerset.mpr (hsub j i)⟩),
    baranyaiArrow initType assign hsub j i⟩
  left_inv x := by
    rcases x with ⟨⟨τ, S⟩, ⟨i, hτ, hS⟩⟩; subst hτ
    have hS' : (⟨assign j i, Finset.mem_powerset.mpr (hsub j i)⟩ :
        {S : Finset ℕ // S ∈ (Finset.range m).powerset}) = S := Subtype.ext hS
    subst hS'; rfl
  right_inv _ := rfl

private def baranyaiRightSumEquiv {T : Type*} {M k m : ℕ}
    (initType : Fin M → Fin k → T) (assign : Fin M → Fin k → Finset ℕ)
    (τ : T) (S : {S : Finset ℕ // S ∈ (Finset.range m).powerset}) :
    (Σ j : Fin M,
      BaranyaiQuiver initType assign (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr ⟨τ, S⟩))) ≃
      {p : Fin M × Fin k // initType p.1 p.2 = τ ∧ assign p.1 p.2 = S.val} where
  toFun x := ⟨(x.1, x.2.val), x.2.property⟩
  invFun p := ⟨p.val.1, ⟨p.val.2, p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma baranyai_sum_in_left {T K : Type*} [Fintype T] [DecidableEq T] [AddCommMonoid K]
    {M k m : ℕ} (initType : Fin M → Fin k → T) (assign : Fin M → Fin k → Finset ℕ)
    (φ : TauCeti.Assignment (BaranyaiQuiver initType assign (m := m)) K) (j : Fin M) :
    ∑ w : BaranyaiNode T M m, ∑ e : BaranyaiQuiver initType assign w (Sum.inr (Sum.inl j)), φ e =
      φ (x := Sum.inl ()) (y := Sum.inr (Sum.inl j)) () := by
  simp only [Fintype.sum_sum_type]
  have h0 : ∑ x : Unit,
      ∑ e : BaranyaiQuiver initType assign (Sum.inl x) (Sum.inr (Sum.inl j)), φ e =
      φ (x := Sum.inl ()) (y := Sum.inr (Sum.inl j)) () := by
    rw [Fintype.sum_unique]
    exact Finset.sum_eq_single () (fun e _ he ↦ by cases e; exact (he rfl).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)
  have h1 : ∑ x : Fin M, ∑ e : BaranyaiQuiver initType assign (Sum.inr (Sum.inl x))
      (Sum.inr (Sum.inl j)), φ e = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
  have h2 : ∑ p : T × {S : Finset ℕ // S ∈ (Finset.range m).powerset},
      ∑ e : BaranyaiQuiver initType assign (Sum.inr (Sum.inr p)) (Sum.inr (Sum.inl j)), φ e = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
  rw [h0, h1, h2, add_zero, add_zero]

private lemma baranyai_sum_out_left {T K : Type*} [Fintype T] [DecidableEq T] [AddCommMonoid K]
    {M k m : ℕ} (initType : Fin M → Fin k → T) (assign : Fin M → Fin k → Finset ℕ)
    (hsub : ∀ j i, assign j i ⊆ Finset.range m)
    (φ : TauCeti.Assignment (BaranyaiQuiver initType assign (m := m)) K) (j : Fin M) :
    ∑ w : BaranyaiNode T M m, ∑ e : BaranyaiQuiver initType assign (Sum.inr (Sum.inl j)) w, φ e =
      ∑ i : Fin k, φ (baranyaiArrow initType assign hsub j i) := by
  simp only [Fintype.sum_sum_type]
  have h0 : ∑ x : Unit,
      ∑ e : BaranyaiQuiver initType assign (Sum.inr (Sum.inl j)) (Sum.inl x), φ e = 0 := by
    rw [Fintype.sum_unique]; exact Finset.sum_eq_zero fun e _ ↦ by cases e
  have h1 : ∑ x : Fin M, ∑ e : BaranyaiQuiver initType assign (Sum.inr (Sum.inl j))
      (Sum.inr (Sum.inl x)), φ e = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
  rw [h0, h1, zero_add, zero_add, ← Fintype.sum_sigma']
  refine Fintype.sum_equiv (baranyaiLeftSumEquiv initType assign hsub j) _
    (fun i ↦ φ (baranyaiArrow initType assign hsub j i)) fun x ↦ ?_
  rcases x with ⟨⟨τ, S⟩, ⟨i, hτ, hS⟩⟩
  exact baranyai_assignment_arrow_eq hsub φ ⟨i, hτ, hS⟩

private lemma baranyai_sum_in_right {T K : Type*} [Fintype T] [DecidableEq T] [AddCommMonoid K]
    {M k m : ℕ} (initType : Fin M → Fin k → T) (assign : Fin M → Fin k → Finset ℕ)
    (hsub : ∀ j i, assign j i ⊆ Finset.range m)
    (φ : TauCeti.Assignment (BaranyaiQuiver initType assign (m := m)) K)
    (τ : T) (S : {S : Finset ℕ // S ∈ (Finset.range m).powerset}) :
    ∑ w : BaranyaiNode T M m,
        ∑ e : BaranyaiQuiver initType assign w (Sum.inr (Sum.inr ⟨τ, S⟩)), φ e =
      ∑ p : {p : Fin M × Fin k // initType p.1 p.2 = τ ∧ assign p.1 p.2 = S.val},
        φ (baranyaiArrow initType assign hsub p.val.1 p.val.2) := by
  simp only [Fintype.sum_sum_type]
  have h0 : ∑ x : Unit,
      ∑ e : BaranyaiQuiver initType assign (Sum.inl x) (Sum.inr (Sum.inr ⟨τ, S⟩)), φ e = 0 := by
    rw [Fintype.sum_unique]; exact Finset.sum_eq_zero fun e _ ↦ by cases e
  have h2 : ∑ p : T × {S : Finset ℕ // S ∈ (Finset.range m).powerset},
      ∑ e : BaranyaiQuiver initType assign (Sum.inr (Sum.inr p))
        (Sum.inr (Sum.inr ⟨τ, S⟩)), φ e = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
  rw [h0, h2, zero_add, add_zero, ← Fintype.sum_sigma']
  exact Fintype.sum_equiv (baranyaiRightSumEquiv initType assign τ S) _
    (fun p ↦ φ (baranyaiArrow initType assign hsub p.val.1 p.val.2))
    fun x ↦ baranyai_assignment_arrow_eq hsub φ x.2

private lemma baranyai_sum_out_right {T K : Type*} [Fintype T] [DecidableEq T] [AddCommMonoid K]
    {M k m : ℕ} (initType : Fin M → Fin k → T) (assign : Fin M → Fin k → Finset ℕ)
    (φ : TauCeti.Assignment (BaranyaiQuiver initType assign (m := m)) K)
    (τ : T) (S : {S : Finset ℕ // S ∈ (Finset.range m).powerset}) :
    ∑ w : BaranyaiNode T M m,
        ∑ e : BaranyaiQuiver initType assign (Sum.inr (Sum.inr ⟨τ, S⟩)) w, φ e =
      φ (x := Sum.inr (Sum.inr ⟨τ, S⟩)) (y := Sum.inl ()) () := by
  simp only [Fintype.sum_sum_type]
  have h0 : ∑ x : Unit,
      ∑ e : BaranyaiQuiver initType assign (Sum.inr (Sum.inr ⟨τ, S⟩)) (Sum.inl x), φ e =
      φ (x := Sum.inr (Sum.inr ⟨τ, S⟩)) (y := Sum.inl ()) () := by
    rw [Fintype.sum_unique]
    exact Finset.sum_eq_single () (fun e _ he ↦ by cases e; exact (he rfl).elim)
      (fun h ↦ (h (Finset.mem_univ _)).elim)
  have h1 : ∑ x : Fin M, ∑ e : BaranyaiQuiver initType assign (Sum.inr (Sum.inr ⟨τ, S⟩))
      (Sum.inr (Sum.inl x)), φ e = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
  have h2 : ∑ p : T × {S : Finset ℕ // S ∈ (Finset.range m).powerset},
      ∑ e : BaranyaiQuiver initType assign (Sum.inr (Sum.inr ⟨τ, S⟩))
        (Sum.inr (Sum.inr p)), φ e = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e
  rw [h0, h1, h2, add_zero, add_zero]

private lemma baranyai_step {T : Type*} [Finite T] [DecidableEq T]
    {N M k m : ℕ} (hm : m < N) (target c : T → ℕ) (initType : Fin M → Fin k → T)
    (hsum : ∀ j : Fin M, ∑ i : Fin k, target (initType j i) = N)
    (assign : Fin M → Fin k → Finset ℕ)
    (hsub : ∀ j i, assign j i ⊆ Finset.range m)
    (hle : ∀ j i, #(assign j i) ≤ target (initType j i))
    (hdisj : ∀ j, Pairwise (Disjoint on assign j))
    (hun : ∀ j, Finset.univ.biUnion (assign j) = Finset.range m)
    (hcnt : ∀ τ : T, ∀ S ∈ (Finset.range m).powerset, #S ≤ target τ →
      #{p : Fin M × Fin k | initType p.1 p.2 = τ ∧ assign p.1 p.2 = S} =
        c τ * (N - m).choose (target τ - #S)) :
    ∃ assign' : Fin M → Fin k → Finset ℕ,
      (∀ j i, assign' j i ⊆ Finset.range (m + 1)) ∧
      (∀ j i, #(assign' j i) ≤ target (initType j i)) ∧
      (∀ j, Pairwise (Disjoint on assign' j)) ∧
      (∀ j, Finset.univ.biUnion (assign' j) = Finset.range (m + 1)) ∧
      (∀ τ : T, ∀ S ∈ (Finset.range (m + 1)).powerset, #S ≤ target τ →
        #{p : Fin M × Fin k | initType p.1 p.2 = τ ∧ assign' p.1 p.2 = S} =
          c τ * (N - (m + 1)).choose (target τ - #S)) := by
  let _ : Fintype T := Fintype.ofFinite T
  let arrow := baranyaiArrow initType assign hsub
  have hsum_card : ∀ j : Fin M, ∑ i : Fin k, #(assign j i) = m := fun j ↦ by
    rw [← Finset.card_biUnion (fun a _ b _ hab ↦ hdisj j hab), hun j, Finset.card_range]
  have hsum_diff : ∀ j : Fin M,
      ∑ i : Fin k, (target (initType j i) - #(assign j i)) = N - m := fun j ↦ by
    have hadd : ∑ i : Fin k, (target (initType j i) - #(assign j i)) +
        ∑ i : Fin k, #(assign j i) = ∑ i : Fin k, target (initType j i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle j i)
    rw [hsum_card j, hsum j] at hadd
    omega
  let f : TauCeti.Assignment (BaranyaiQuiver initType assign (m := m)) ℚ := fun x y e ↦
    match x, y, e with
    | Sum.inl (), Sum.inr (Sum.inl _), _ => 1
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr ⟨τ, S⟩), _ =>
        ((target τ - #S.val : ℕ) : ℚ) / ((N - m : ℕ) : ℚ)
    | Sum.inr (Sum.inr ⟨τ, S⟩), Sum.inl (), _ =>
        if #S.val < target τ then
          ((c τ * (N - m - 1).choose (target τ - #S.val - 1) : ℕ) : ℚ)
        else 0
    | Sum.inl (), Sum.inl (), e => Empty.elim e
    | Sum.inl (), Sum.inr (Sum.inr _), e => Empty.elim e
    | Sum.inr (Sum.inl _), Sum.inl (), e => Empty.elim e
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _), e => Empty.elim e
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _), e => Empty.elim e
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _), e => Empty.elim e
  have hex_left : ∀ j : Fin M, TauCeti.excessAt f (Sum.inr (Sum.inl j)) = 0 := fun j ↦ by
    rw [TauCeti.excessAt_def, baranyai_sum_in_left, baranyai_sum_out_left _ _ hsub]
    have hf1 : f (x := Sum.inl ()) (y := Sum.inr (Sum.inl j)) () = 1 := rfl
    have hf_arr : ∀ i : Fin k, f (baranyaiArrow initType assign hsub j i) =
        ((target (initType j i) - #(assign j i) : ℕ) : ℚ) / ((N - m : ℕ) : ℚ) := fun _ ↦ rfl
    rw [hf1]
    simp_rw [hf_arr, ← Finset.sum_div, ← Nat.cast_sum, hsum_diff j]
    rw [div_self (by exact_mod_cast (by omega : N - m ≠ 0)), sub_self]
  have hex_right : ∀ p : T × {S : Finset ℕ // S ∈ (Finset.range m).powerset},
      TauCeti.excessAt f (Sum.inr (Sum.inr p)) = 0 := by
    rintro ⟨τ, S⟩
    rw [TauCeti.excessAt_def, baranyai_sum_in_right _ _ hsub, baranyai_sum_out_right]
    have hf_arr : ∀ p : {p : Fin M × Fin k // initType p.1 p.2 = τ ∧ assign p.1 p.2 = S.val},
        f (baranyaiArrow initType assign hsub p.val.1 p.val.2) =
          ((target τ - #S.val : ℕ) : ℚ) / ((N - m : ℕ) : ℚ) := fun p ↦ by
      change ((target (initType p.val.1 p.val.2) - #(assign p.val.1 p.val.2) : ℕ) : ℚ) / _ = _
      rw [p.property.1, p.property.2]
    simp_rw [hf_arr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_subtype]
    have hf_out : f (x := Sum.inr (Sum.inr ⟨τ, S⟩)) (y := Sum.inl ()) () =
        if #S.val < target τ then
          ((c τ * (N - m - 1).choose (target τ - #S.val - 1) : ℕ) : ℚ)
        else 0 := rfl
    rw [hf_out]
    split_ifs with hlt
    · rw [hcnt τ S.val S.property (le_of_lt hlt)]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hm
      have hd_eq : N - m = d + 1 := by omega
      have hd1_eq : N - m - 1 = d := by omega
      have ht : target τ - #S.val = (target τ - #S.val - 1) + 1 := by omega
      have hch := Nat.add_one_mul_choose_eq d (target τ - #S.val - 1)
      have hnat : c τ * (d + 1).choose (target τ - #S.val - 1 + 1) * (target τ - #S.val - 1 + 1) =
          c τ * d.choose (target τ - #S.val - 1) * (d + 1) := by
        rw [mul_assoc, ← hch]; ring
      have hd_ne : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hin_eq : ((c τ * (N - m).choose (target τ - #S.val) : ℕ) : ℚ) *
          (((target τ - #S.val : ℕ) : ℚ) / ((N - m : ℕ) : ℚ)) =
          ((c τ * (N - m - 1).choose (target τ - #S.val - 1) : ℕ) : ℚ) := by
        rw [hd1_eq, hd_eq, ht, mul_div_assoc', div_eq_iff hd_ne]
        exact_mod_cast hnat
      rw [hin_eq, sub_self]
    · have hz : target τ - #S.val = 0 := by omega
      simp [hz]
  have hf_circ : TauCeti.IsCirculation f := by
    rw [TauCeti.isCirculation_iff]
    rintro (⟨⟩ | j | p)
    · have htot := TauCeti.sum_excessAt f
      simp only [Fintype.sum_sum_type, Fintype.sum_unique, hex_left, Finset.sum_const_zero,
        hex_right, add_zero] at htot
      exact htot
    · exact hex_left j
    · exact hex_right p
  obtain ⟨g, hg_circ, hg_bnd⟩ := TauCeti.exists_integerRounding_isCirculation f hf_circ
  have hg_star_left : ∀ j : Fin M,
      g (by exact () : BaranyaiQuiver initType assign (Sum.inl ()) (Sum.inr (Sum.inl j))) = 1 :=
    fun j ↦ by
      have hb := hg_bnd (by exact () :
        BaranyaiQuiver initType assign (Sum.inl ()) (Sum.inr (Sum.inl j)))
      have hf1 : f (by exact () :
          BaranyaiQuiver initType assign (Sum.inl ()) (Sum.inr (Sum.inl j))) = 1 := rfl
      rw [hf1] at hb; norm_num at hb; omega
  have hg_arr_bnd : ∀ (j : Fin M) (i : Fin k), 0 ≤ g (arrow j i) ∧ g (arrow j i) ≤ 1 :=
    fun j i ↦ by
      have hb := hg_bnd (arrow j i)
      have hle_diff : target (initType j i) - #(assign j i) ≤ N - m := by
        rw [← hsum_diff j]
        exact Finset.single_le_sum (f := fun i' ↦ target (initType j i') - #(assign j i'))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hf0 : 0 ≤ f (arrow j i) := by
        change 0 ≤ ((target (initType j i) - #(assign j i) : ℕ) : ℚ) / ((N - m : ℕ) : ℚ)
        positivity
      have hf1 : f (arrow j i) ≤ 1 := by
        change ((target (initType j i) - #(assign j i) : ℕ) : ℚ) / ((N - m : ℕ) : ℚ) ≤ 1
        exact div_le_one_of_le₀ (by exact_mod_cast hle_diff) (by positivity)
      exact ⟨(Int.floor_nonneg.mpr hf0).trans hb.1,
        hb.2.trans (Int.ceil_le.mpr (by exact_mod_cast hf1))⟩
  have hg_zero_of_ge : ∀ (j : Fin M) (i : Fin k),
      target (initType j i) ≤ #(assign j i) → g (arrow j i) = 0 := fun j i hge ↦ by
    have hb := hg_bnd (arrow j i)
    have hf0 : f (arrow j i) = 0 := by
      change ((target (initType j i) - #(assign j i) : ℕ) : ℚ) / ((N - m : ℕ) : ℚ) = 0
      have hz : target (initType j i) - #(assign j i) = 0 := by omega
      simp [hz]
    rw [hf0] at hb; norm_num at hb; omega
  have hg_sum_left : ∀ j : Fin M, ∑ i : Fin k, g (arrow j i) = 1 := fun j ↦ by
    have hex := (TauCeti.isCirculation_iff g).1 hg_circ (Sum.inr (Sum.inl j))
    rw [TauCeti.excessAt_def, sub_eq_zero, baranyai_sum_in_left,
      baranyai_sum_out_left _ _ hsub, hg_star_left j] at hex
    exact hex.symm
  have hg_unique : ∀ j : Fin M, ∃! i : Fin k, g (arrow j i) = 1 := fun j ↦ by
    have h01 : ∀ i : Fin k, g (arrow j i) = 0 ∨ g (arrow j i) = 1 := fun i ↦ by
      have hb := hg_arr_bnd j i; omega
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin k, g (arrow j i) = 1 := by
      by_contra hno; push Not at hno
      have hs := hg_sum_left j
      simp [fun i ↦ (h01 i).resolve_right (hno i)] at hs
    refine ⟨i₀, hi₀, fun i hi ↦ ?_⟩
    by_contra hne
    have hle_sum : ∑ x ∈ ({i, i₀} : Finset (Fin k)), g (arrow j x) ≤
        ∑ x : Fin k, g (arrow j x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ (hg_arr_bnd j x).1
    rw [Finset.sum_pair hne, hi, hi₀, hg_sum_left j] at hle_sum
    omega
  let assign' : Fin M → Fin k → Finset ℕ := fun j i ↦
    if g (arrow j i) = 1 then insert m (assign j i) else assign j i
  have hm_notMem : ∀ j i, m ∉ assign j i := fun j i hm_mem ↦ by
    have := Finset.mem_range.mp (hsub j i hm_mem); omega
  have hsub' : ∀ j i, assign' j i ⊆ Finset.range (m + 1) := fun j i ↦ by
    dsimp [assign']; split_ifs
    · rw [Finset.range_add_one]; exact Finset.insert_subset_insert m (hsub j i)
    · exact (hsub j i).trans (Finset.range_mono (Nat.le_succ m))
  have hle' : ∀ j i, #(assign' j i) ≤ target (initType j i) := fun j i ↦ by
    dsimp [assign']; split_ifs with h1
    · have hlt : #(assign j i) < target (initType j i) := by
        by_contra hge; exact absurd (hg_zero_of_ge j i (by omega)) (by omega)
      rw [Finset.card_insert_of_notMem (hm_notMem j i)]; omega
    · exact hle j i
  have hdisj' : ∀ j, Pairwise (Disjoint on assign' j) := fun j i₁ i₂ hne ↦ by
    dsimp [Function.onFun, assign']
    obtain ⟨i₀, _, hi₀_uniq⟩ := hg_unique j
    by_cases h1 : g (arrow j i₁) = 1 <;> by_cases h2 : g (arrow j i₂) = 1
    · exact (hne ((hi₀_uniq i₁ h1).trans (hi₀_uniq i₂ h2).symm)).elim
    · simp only [h1, ↓reduceIte, h2, Finset.disjoint_insert_left]
      exact ⟨hm_notMem j i₂, hdisj j hne⟩
    · simp only [h1, ↓reduceIte, h2, Finset.disjoint_insert_right]
      exact ⟨hm_notMem j i₁, hdisj j hne⟩
    · simp only [h1, ↓reduceIte, h2]; exact hdisj j hne
  have hun' : ∀ j, Finset.univ.biUnion (assign' j) = Finset.range (m + 1) := fun j ↦ by
    refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun i _ ↦ hsub' j i) fun x hx ↦ ?_
    rw [Finset.range_add_one, Finset.mem_insert] at hx
    rcases hx with rfl | hxm
    · obtain ⟨i₀, hi₀, _⟩ := hg_unique j
      exact Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, by simp [assign', hi₀]⟩
    · rw [← hun j, Finset.mem_biUnion] at hxm
      obtain ⟨i, _, hxi⟩ := hxm
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
      dsimp [assign']; split_ifs <;> [exact Finset.mem_insert_of_mem hxi; exact hxi]
  have hg_right_count : ∀ (τ : T) (S : Finset ℕ) (hSm : S ∈ (Finset.range m).powerset),
      #S < target τ →
      #{p : Fin M × Fin k | initType p.1 p.2 = τ ∧ assign p.1 p.2 = S ∧ g (arrow p.1 p.2) = 1} =
        c τ * (N - m - 1).choose (target τ - #S - 1) := fun τ S hSm hlt ↦ by
    let S' : {S : Finset ℕ // S ∈ (Finset.range m).powerset} := ⟨S, hSm⟩
    have hex := (TauCeti.isCirculation_iff g).1 hg_circ (Sum.inr (Sum.inr ⟨τ, S'⟩))
    rw [TauCeti.excessAt_def, sub_eq_zero, baranyai_sum_in_right _ _ hsub,
      baranyai_sum_out_right] at hex
    have hout : g (x := Sum.inr (Sum.inr ⟨τ, S'⟩)) (y := Sum.inl ()) () =
        (c τ * (N - m - 1).choose (target τ - #S - 1) : ℤ) := by
      have hb := hg_bnd (by exact () :
        BaranyaiQuiver initType assign (Sum.inr (Sum.inr ⟨τ, S'⟩)) (Sum.inl ()))
      have hfv : f (by exact () :
          BaranyaiQuiver initType assign (Sum.inr (Sum.inr ⟨τ, S'⟩)) (Sum.inl ())) =
          ((c τ * (N - m - 1).choose (target τ - #S - 1) : ℕ) : ℚ) := by
        change (if #S < target τ then
          ((c τ * (N - m - 1).choose (target τ - #S - 1) : ℕ) : ℚ) else 0) = _
        split_ifs; rfl
      rw [hfv, Int.floor_natCast, Int.ceil_natCast] at hb
      change g (x := Sum.inr (Sum.inr ⟨τ, S'⟩)) (y := Sum.inl ()) () = _
      omega
    have hterm : ∀ p : {p : Fin M × Fin k // initType p.1 p.2 = τ ∧ assign p.1 p.2 = S},
        g (baranyaiArrow initType assign hsub p.val.1 p.val.2) =
          if g (arrow p.val.1 p.val.2) = 1 then (1 : ℤ) else 0 := fun p ↦ by
      have h01 := hg_arr_bnd p.val.1 p.val.2
      change g (arrow p.val.1 p.val.2) = _
      split_ifs with h1 <;> omega
    simp_rw [hterm, Finset.sum_boole] at hex
    rw [hout] at hex
    have heq_f : Finset.univ.filter (fun p : {p : Fin M × Fin k //
          initType p.1 p.2 = τ ∧ assign p.1 p.2 = S} ↦ g (arrow p.val.1 p.val.2) = 1) =
        (Finset.univ.filter (fun p : Fin M × Fin k ↦
          initType p.1 p.2 = τ ∧ assign p.1 p.2 = S ∧ g (arrow p.1 p.2) = 1)).attach.map
          ⟨fun p ↦ ⟨p.val, (Finset.mem_filter.mp p.property).2.1,
              (Finset.mem_filter.mp p.property).2.2.1⟩,
            fun _ _ h ↦ by dsimp only at h; exact Subtype.ext (Subtype.mk.inj h)⟩ := by
      ext ⟨⟨j, i⟩, hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists]
      refine ⟨fun h1 ↦ ⟨(j, i), ⟨hj.1, hj.2, h1⟩, rfl⟩, fun ⟨⟨j', i'⟩, hp, hEq⟩ ↦ ?_⟩
      rcases Prod.mk.inj (congrArg Subtype.val hEq : (j', i') = (j, i)) with ⟨rfl, rfl⟩
      exact hp.2.2
    rw [heq_f, Finset.card_map, Finset.card_attach] at hex
    exact Int.ofNat.inj hex
  have hcnt' : ∀ τ : T, ∀ S ∈ (Finset.range (m + 1)).powerset, #S ≤ target τ →
      #{p : Fin M × Fin k | initType p.1 p.2 = τ ∧ assign' p.1 p.2 = S} =
        c τ * (N - (m + 1)).choose (target τ - #S) := fun τ S hS hcard ↦ by
    have hS_sub : S ⊆ Finset.range (m + 1) := Finset.mem_powerset.mp hS
    by_cases hmS : m ∈ S
    · let S₀ := S.erase m
      have hS₀_sub : S₀ ⊆ Finset.range m := fun x hx ↦ by
        have hx' := Finset.mem_erase.mp hx
        have hxr := Finset.mem_range.mp (hS_sub hx'.2)
        exact Finset.mem_range.mpr (by omega)
      have hS₀_card : #S = #S₀ + 1 := (Finset.card_erase_add_one hmS).symm
      have heq_filter :
          Finset.univ.filter (fun p : Fin M × Fin k ↦
            initType p.1 p.2 = τ ∧ assign' p.1 p.2 = S) =
          Finset.univ.filter (fun p : Fin M × Fin k ↦
            initType p.1 p.2 = τ ∧ assign p.1 p.2 = S₀ ∧ g (arrow p.1 p.2) = 1) := by
        ext ⟨j, i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
        intro _
        constructor
        · intro heq
          have hm_in : m ∈ assign' j i := heq ▸ hmS
          have h1 : g (arrow j i) = 1 := by
            by_contra hne
            exact hm_notMem j i ((show assign' j i = assign j i by simp [assign', hne]) ▸ hm_in)
          have ha_eq : assign' j i = insert m (assign j i) := by simp [assign', h1]
          exact ⟨by rw [← Finset.erase_insert (hm_notMem j i), ← ha_eq, heq], h1⟩
        · rintro ⟨herase, h1⟩
          rw [show assign' j i = insert m (assign j i) by simp [assign', h1], herase,
            Finset.insert_erase hmS]
      rw [heq_filter, hg_right_count τ S₀ (Finset.mem_powerset.mpr hS₀_sub) (by omega),
        show N - (m + 1) = N - m - 1 by omega, show target τ - #S = target τ - #S₀ - 1 by omega]
    · have hS_sub_m : S ⊆ Finset.range m := fun x hx ↦ by
        have hxr := Finset.mem_range.mp (hS_sub hx)
        exact Finset.mem_range.mpr (by have : x ≠ m := fun h ↦ hmS (h ▸ hx); omega)
      have hS_pow : S ∈ (Finset.range m).powerset := Finset.mem_powerset.mpr hS_sub_m
      have hsplit :
          #{p : Fin M × Fin k | initType p.1 p.2 = τ ∧ assign p.1 p.2 = S} =
          #{p : Fin M × Fin k | initType p.1 p.2 = τ ∧ assign' p.1 p.2 = S} +
          #{p : Fin M × Fin k | initType p.1 p.2 = τ ∧ assign p.1 p.2 = S ∧
            g (arrow p.1 p.2) = 1} := by
        have hun_f :
            Finset.univ.filter (fun p : Fin M × Fin k ↦
              initType p.1 p.2 = τ ∧ assign p.1 p.2 = S) =
            Finset.univ.filter (fun p : Fin M × Fin k ↦
              initType p.1 p.2 = τ ∧ assign' p.1 p.2 = S) ∪
            Finset.univ.filter (fun p : Fin M × Fin k ↦
              initType p.1 p.2 = τ ∧ assign p.1 p.2 = S ∧ g (arrow p.1 p.2) = 1) := by
          ext ⟨j, i⟩
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨hτ, hSe⟩ ↦ ?_, fun h ↦ ?_⟩
          · by_cases h1 : g (arrow j i) = 1
            · exact Or.inr ⟨hτ, hSe, h1⟩
            · exact Or.inl ⟨hτ, by simp [assign', h1, hSe]⟩
          · rcases h with ⟨hτ, hSe⟩ | ⟨hτ, hSe, _⟩
            · have hne1 : g (arrow j i) ≠ 1 := fun h1 ↦
                hmS (hSe ▸ (by simp [assign', h1] : m ∈ assign' j i))
              exact ⟨hτ, by simpa [assign', hne1] using hSe⟩
            · exact ⟨hτ, hSe⟩
        have hdisj_f : Disjoint
            (Finset.univ.filter fun p : Fin M × Fin k ↦
              initType p.1 p.2 = τ ∧ assign' p.1 p.2 = S)
            (Finset.univ.filter fun p : Fin M × Fin k ↦
              initType p.1 p.2 = τ ∧ assign p.1 p.2 = S ∧ g (arrow p.1 p.2) = 1) := by
          rw [Finset.disjoint_left]
          intro ⟨j, i⟩ hL hR
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL hR
          exact hmS (hL.2 ▸ (by simp [assign', hR.2.2] : m ∈ assign' j i))
        rw [hun_f, Finset.card_union_of_disjoint hdisj_f]
      rcases hcard.eq_or_lt with heq | hlt
      · have h0_rhs :
            #{p : Fin M × Fin k | initType p.1 p.2 = τ ∧ assign p.1 p.2 = S ∧
              g (arrow p.1 p.2) = 1} = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro ⟨j, i⟩ _ ⟨hτ, hS_eq, h1⟩
          have h0 := hg_zero_of_ge j i (by rw [hτ, hS_eq, heq])
          dsimp only at h1
          exact absurd (h0.symm.trans h1) (by decide)
        have hprev := hcnt τ S hS_pow hcard
        rw [h0_rhs, add_zero, hprev, heq, Nat.sub_self, Nat.choose_zero_right, mul_one] at hsplit
        rw [heq, Nat.sub_self, Nat.choose_zero_right, mul_one, ← hsplit]
      · have hprev := hcnt τ S hS_pow hcard
        have h1_rhs := hg_right_count τ S hS_pow hlt
        rw [hprev, h1_rhs] at hsplit
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hm
        have hN : N - m = d + 1 := by omega
        have hN1 : N - (m + 1) = d := by omega
        have hNm1 : N - m - 1 = d := by omega
        obtain ⟨t, ht⟩ : ∃ t, target τ - #S = t + 1 := ⟨target τ - #S - 1, by omega⟩
        have ht1 : target τ - #S - 1 = t := by omega
        rw [hNm1, hN, ht1, ht, Nat.choose_succ_succ' d t, Nat.mul_add] at hsplit
        rw [hN1, ht]
        omega
  exact ⟨assign', hsub', hle', hdisj', hun', hcnt'⟩

/-- **Typed Baranyai 1-factorization theorem.** Given target block sizes `target : T → ℕ`
bounded by `N`, bucket sums `∑ i, target (initType j i) = N`, and exact binomial type counts
`#{p | initType p.1 p.2 = τ} = c τ * N.choose (target τ)`, there exists an assignment of subsets
of `Fin N` partitioning `Fin N` in every bucket `j` such that every subset `S` of size `target τ`
appears with multiplicity `c τ` among slots of type `τ`. -/
theorem exists_typed_baranyai_factorization
    {T : Type*} [DecidableEq T]
    {N M k : ℕ} (target : T → ℕ) (c : T → ℕ) (initType : Fin M → Fin k → T)
    (htarg : ∀ τ : T, target τ ≤ N)
    (hsum : ∀ j : Fin M, ∑ i : Fin k, target (initType j i) = N)
    (hcount : ∀ τ : T, #{p : Fin M × Fin k | initType p.1 p.2 = τ} = c τ * N.choose (target τ)) :
    ∃ assign : Fin M → Fin k → Finset (Fin N),
      (∀ j i, #(assign j i) = target (initType j i)) ∧
      (∀ j, Pairwise (Disjoint on assign j)) ∧
      (∀ j, Finset.univ.biUnion (assign j) = Finset.univ) ∧
      (∀ τ : T, ∀ S : Finset (Fin N), #S = target τ →
        #{p : Fin M × Fin k | initType p.1 p.2 = τ ∧ assign p.1 p.2 = S} = c τ) := by
  let T₀ : Finset T := Finset.univ.image fun p : Fin M × Fin k ↦ initType p.1 p.2
  let initType₀ : Fin M → Fin k → ↥T₀ := fun j i ↦
    ⟨initType j i, Finset.mem_image.mpr ⟨(j, i), Finset.mem_univ _, rfl⟩⟩
  let target₀ : ↥T₀ → ℕ := fun τ ↦ target τ.val
  let c₀ : ↥T₀ → ℕ := fun τ ↦ c τ.val
  have hcount₀ : ∀ τ : ↥T₀,
      #{p : Fin M × Fin k | initType₀ p.1 p.2 = τ} = c₀ τ * N.choose (target₀ τ) := fun τ ↦ by
    have heq : Finset.univ.filter (fun p : Fin M × Fin k ↦ initType₀ p.1 p.2 = τ) =
        Finset.univ.filter (fun p : Fin M × Fin k ↦ initType p.1 p.2 = τ.val) := by
      ext p; simp [initType₀, Subtype.ext_iff]
    rw [heq, hcount τ.val]
  have hind : ∀ m : ℕ, m ≤ N → ∃ assign : Fin M → Fin k → Finset ℕ,
      (∀ j i, assign j i ⊆ Finset.range m) ∧
      (∀ j i, #(assign j i) ≤ target₀ (initType₀ j i)) ∧
      (∀ j, Pairwise (Disjoint on assign j)) ∧
      (∀ j, Finset.univ.biUnion (assign j) = Finset.range m) ∧
      (∀ τ : ↥T₀, ∀ S ∈ (Finset.range m).powerset, #S ≤ target₀ τ →
        #{p : Fin M × Fin k | initType₀ p.1 p.2 = τ ∧ assign p.1 p.2 = S} =
          c₀ τ * (N - m).choose (target₀ τ - #S)) := by
    intro m; induction m with
    | zero =>
      intro _
      refine ⟨fun _ _ ↦ ∅, fun _ _ ↦ Finset.empty_subset _, fun _ _ ↦ Nat.zero_le _,
        fun _ _ _ _ ↦ Finset.disjoint_empty_left _, fun _ ↦ by ext; simp, fun τ S hS _ ↦ ?_⟩
      simp only [Finset.range_zero, Finset.powerset_empty, Finset.mem_singleton] at hS
      subst hS; simp [hcount₀ τ]
    | succ m ih =>
      intro hm
      obtain ⟨assign, hsub, hle, hdisj, hun, hcnt⟩ := ih (Nat.le_of_succ_le hm)
      exact baranyai_step hm target₀ c₀ initType₀ hsum assign hsub hle hdisj hun hcnt
  obtain ⟨assign, hsub, hle, hdisj, hun, hcnt⟩ := hind N le_rfl
  let toFinN : Finset ℕ → Finset (Fin N) := fun A ↦ Finset.univ.filter fun x : Fin N ↦ (x : ℕ) ∈ A
  let fromFinN : Finset (Fin N) → Finset ℕ := fun S ↦ S.map Fin.valEmbedding
  have hfrom_sub : ∀ S : Finset (Fin N), fromFinN S ⊆ Finset.range N := fun S n hn ↦ by
    rw [Finset.mem_map] at hn; obtain ⟨x, _, rfl⟩ := hn; exact Finset.mem_range.mpr x.isLt
  have hfrom_to : ∀ A : Finset ℕ, A ⊆ Finset.range N → fromFinN (toFinN A) = A := fun A hA ↦ by
    ext n
    simp only [fromFinN, toFinN, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨fun ⟨x, hx, hxn⟩ ↦ hxn ▸ hx, fun hn ↦ ⟨⟨n, Finset.mem_range.mp (hA hn)⟩, hn, rfl⟩⟩
  have hto_from : ∀ S : Finset (Fin N), toFinN (fromFinN S) = S := fun S ↦ by
    ext x; simp [toFinN, fromFinN, Fin.val_inj]
  have hcard_to : ∀ A : Finset ℕ, A ⊆ Finset.range N → #(toFinN A) = #A := fun A hA ↦ by
    have := congrArg Finset.card (hfrom_to A hA); rwa [Finset.card_map] at this
  have hcard_eq : ∀ j i, #(assign j i) = target (initType j i) := fun j i ↦ by
    have hsum_eq : ∑ i' : Fin k, #(assign j i') = ∑ i' : Fin k, target (initType j i') := by
      rw [← Finset.card_biUnion (fun a _ b _ hab ↦ hdisj j hab), hun j, Finset.card_range, hsum j]
    exact (Finset.sum_eq_sum_iff_of_le (fun i' _ ↦ hle j i')).mp hsum_eq i (Finset.mem_univ i)
  refine ⟨fun j i ↦ toFinN (assign j i), fun j i ↦ ?_, fun j i₁ i₂ hne ↦ ?_, fun j ↦ ?_,
      fun τ S hS ↦ ?_⟩
  · rw [hcard_to _ (hsub j i), hcard_eq j i]
  · change Disjoint (toFinN (assign j i₁)) (toFinN (assign j i₂))
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [toFinN, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact Finset.disjoint_left.mp (hdisj j hne) hx₁ hx₂
  · ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, toFinN, Finset.mem_filter]
    have hx : (x : ℕ) ∈ Finset.univ.biUnion (assign j) := by
      rw [hun j]; exact Finset.mem_range.mpr x.isLt
    simpa [Finset.mem_biUnion] using hx
  · by_cases hτ : τ ∈ T₀
    · let A := fromFinN S
      have hA_card : #A = target τ := by rw [Finset.card_map, hS]
      have heq_f :
          Finset.univ.filter (fun p : Fin M × Fin k ↦
            initType p.1 p.2 = τ ∧ toFinN (assign p.1 p.2) = S) =
          Finset.univ.filter (fun p : Fin M × Fin k ↦
            initType₀ p.1 p.2 = ⟨τ, hτ⟩ ∧ assign p.1 p.2 = A) := by
        ext ⟨j, i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, initType₀, Subtype.ext_iff]
        exact and_congr_right fun _ ↦
          ⟨fun h ↦ by rw [← hfrom_to _ (hsub j i), h], fun h ↦ by rw [h, hto_from S]⟩
      rw [heq_f, hcnt ⟨τ, hτ⟩ A (Finset.mem_powerset.mpr (hfrom_sub S)) (le_of_eq hA_card),
        hA_card, Nat.sub_self, Nat.sub_self, Nat.choose_zero_right, mul_one]
    · have h0_lhs :
          #{p : Fin M × Fin k | initType p.1 p.2 = τ ∧ toFinN (assign p.1 p.2) = S} = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ ⟨hp, _⟩ ↦
          hτ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩))
      have h0_cnt : #{p : Fin M × Fin k | initType p.1 p.2 = τ} = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ hp ↦
          hτ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩))
      have hcnt_eq := hcount τ
      rw [h0_cnt] at hcnt_eq
      have hc0 : c τ = 0 :=
        (mul_eq_zero.mp hcnt_eq.symm).resolve_right (Nat.choose_pos (htarg τ)).ne'
      rw [h0_lhs, hc0]

end TypedBaranyai

/-! ### 2. Classical Baranyai 1-Factorization of `completeUniform V r` -/

section CompleteUniform

/-- **Baranyai's theorem (1975)** on complete `r`-uniform hypergraphs: whenever `1 ≤ r` and
`r ∣ Fintype.card V`, the hyperedge set `E(completeUniform V r)` partitions into
`M = (Fintype.card V).choose r / (Fintype.card V / r)` vertex-partitioning 1-factors, each
consisting of `Fintype.card V / r` pairwise disjoint `r`-element subsets covering `Set.univ`. -/
theorem exists_oneFactorization_completeUniform {V : Type*} [Fintype V] {r : ℕ}
    (hr : 1 ≤ r) (hdvd : r ∣ Fintype.card V) :
    ∃ (M : ℕ) (P : Fin M → Finset (Set V)),
      M * (Fintype.card V / r) = (Fintype.card V).choose r ∧
      (∀ j, (P j : Set (Set V)) ⊆ E(completeUniform V r)) ∧
      (∀ j, (P j).card = Fintype.card V / r) ∧
      (∀ j, (P j : Set (Set V)).PairwiseDisjoint id) ∧
      (∀ j, ⋃₀ (P j : Set (Set V)) = Set.univ) ∧
      Pairwise (Disjoint on P) ∧
      (⋃ j : Fin M, (P j : Set (Set V))) = E(completeUniform V r) := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    refine ⟨0, Fin.elim0, by simp [Nat.choose_eq_zero_of_lt hr], fun j ↦ j.elim0,
      fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, ?_⟩
    ext e; simp only [Set.iUnion_of_empty, Set.mem_empty_iff_false, mem_completeUniform_edgeSet_iff,
      false_iff, not_and]
    intro _ he; rw [Set.eq_empty_of_isEmpty e, Set.ncard_empty] at he; omega
  · have hle : r ≤ Fintype.card V := Nat.le_of_dvd hpos hdvd
    obtain ⟨Q, _, hQ_deg⟩ := Finset.exists_finpartition_powersetCard_of_dvd (V := V) hr hle hdvd
    have hM_mul : #Q.parts * (Fintype.card V / r) = (Fintype.card V).choose r := by
      have hsum : ∑ C ∈ Q.parts, #C = (Fintype.card V).choose r := by
        simpa [Finset.card_powersetCard, Finset.card_univ] using Q.sum_card_parts
      rw [← hsum, Finset.sum_congr rfl fun C hC ↦ (hQ_deg C hC).1, Finset.sum_const, smul_eq_mul]
    let eQ : Fin #Q.parts ≃ Q.parts := Q.parts.equivFin.symm
    let P : Fin #Q.parts → Finset (Set V) :=
        fun j ↦ (eQ j).val.image (fun s : Finset V ↦ (s : Set V))
    refine ⟨#Q.parts, P, hM_mul, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j E hE; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE)
      exact ⟨Finset.finite_toSet s, by
        rw [Set.ncard_coe_finset]; exact (Finset.mem_powersetCard.mp (Q.le (eQ j).property hs)).2⟩
    · intro j; rw [Finset.card_image_of_injective _ Finset.coe_injective]
      exact (hQ_deg (eQ j).val (eQ j).property).1
    · intro j E₁ hE₁ E₂ hE₂ hne
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE₁)
      obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE₂)
      rw [Function.onFun, id_eq, Set.disjoint_left]; intro v hv₁ hv₂
      have hcard1 := (hQ_deg (eQ j).val (eQ j).property).2 v
      have hle2 : 2 ≤ #{s ∈ (eQ j).val | v ∈ s} := Finset.one_lt_card.mpr
        ⟨s₁, Finset.mem_filter.mpr ⟨hs₁, hv₁⟩, s₂, Finset.mem_filter.mpr ⟨hs₂, hv₂⟩,
          fun h ↦ hne (congrArg _ h)⟩
      omega
    · intro j; ext v
      simp only [Set.mem_sUnion, Finset.mem_coe, P, Finset.mem_image, Set.mem_univ, iff_true]
      have hcard1 := (hQ_deg (eQ j).val (eQ j).property).2 v
      obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < #{s ∈ (eQ j).val | v ∈ s})
      exact ⟨(s : Set V), ⟨s, (Finset.mem_filter.mp hs).1, rfl⟩, (Finset.mem_filter.mp hs).2⟩
    · intro j₁ j₂ hjne; rw [Function.onFun, Finset.disjoint_left]; intro E hE₁ hE₂
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hE₁
      obtain ⟨s₂, hs₂, hEq⟩ := Finset.mem_image.mp hE₂; obtain rfl := Finset.coe_injective hEq
      exact Finset.disjoint_left.mp
        (Q.disjoint (eQ j₁).property (eQ j₂).property (fun h ↦ hjne (eQ.injective
            (Subtype.ext h)))) hs₁ hs₂
    · ext E; simp only [Set.mem_iUnion, Finset.mem_coe, P, Finset.mem_image,
        mem_completeUniform_edgeSet_iff]
      constructor
      · rintro ⟨j, s, hs, rfl⟩; exact ⟨Finset.finite_toSet s, by
          rw [Set.ncard_coe_finset]; exact (Finset.mem_powersetCard.mp (Q.le (eQ j).property hs)).2⟩
      · rintro ⟨hEfin, hEcard⟩
        obtain ⟨C, hC, hsC⟩ := Q.exists_mem (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [← Set.ncard_eq_toFinset_card E hEfin, hEcard]⟩)
        exact ⟨eQ.symm ⟨C, hC⟩, hEfin.toFinset, by simpa using hsC, hEfin.coe_toFinset⟩

end CompleteUniform

/-! ### 3. Balanced Bipartite Baranyai Factorization -/

section BipartiteBaranyai

/-- Closed binomial formula for the number of cross-`r`-subsets of a balanced bipartite vertex set
with parts of size `k * r`. -/
theorem choose_two_mul_sub_two_mul_choose {k r : ℕ} (hr : 1 ≤ r) :
    (2 * (k * r)).choose r - 2 * (k * r).choose r =
      2 * k * ((2 * k * r - 1).choose (r - 1) - (k * r - 1).choose (r - 1)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.choose_eq_zero_of_lt hr]
  · have hkr : 1 ≤ k * r := Nat.mul_pos hk hr
    have h2kr : 1 ≤ 2 * k * r := Nat.mul_pos (Nat.mul_pos (by decide) hk) hr
    have h1 : (2 * (k * r)).choose r = 2 * k * (2 * k * r - 1).choose (r - 1) := by
      have hsucc := Nat.add_one_mul_choose_eq (2 * k * r - 1) (r - 1)
      have ha : 2 * k * r - 1 + 1 = 2 * (k * r) := by
        rw [Nat.sub_add_cancel h2kr]; ring
      have hb : r - 1 + 1 = r := by omega
      rw [ha, hb] at hsucc
      exact Nat.mul_left_cancel hr (by calc
        r * (2 * (k * r)).choose r = (2 * (k * r)).choose r * r := by ring
        _ = 2 * (k * r) * (2 * k * r - 1).choose (r - 1) := hsucc.symm
        _ = r * (2 * k * (2 * k * r - 1).choose (r - 1)) := by ring)
    have h2 : (k * r).choose r = k * (k * r - 1).choose (r - 1) := by
      have hsucc := Nat.add_one_mul_choose_eq (k * r - 1) (r - 1)
      rw [Nat.sub_add_cancel hkr, show r - 1 + 1 = r by omega] at hsucc
      exact Nat.mul_left_cancel hr (by calc
        r * (k * r).choose r = (k * r).choose r * r := by ring
        _ = k * r * (k * r - 1).choose (r - 1) := hsucc.symm
        _ = r * (k * (k * r - 1).choose (r - 1)) := by ring)
    rw [h1, h2, show 2 * (k * (k * r - 1).choose (r - 1)) =
      2 * k * (k * r - 1).choose (r - 1) by ring, Nat.mul_sub]

/-- Divisibility of `(2 * (k * r)).choose r - 2 * (k * r).choose r` by `2 * k` when `1 ≤ r`. -/
theorem two_mul_dvd_choose_two_mul_sub_two_mul_choose {k r : ℕ} (hr : 1 ≤ r) :
    2 * k ∣ (2 * (k * r)).choose r - 2 * (k * r).choose r :=
  ⟨(2 * k * r - 1).choose (r - 1) - (k * r - 1).choose (r - 1),
    choose_two_mul_sub_two_mul_choose hr⟩

/-- Divisibility of `(k * r).choose a * (k * r).choose (r - a)` by `k` when `1 ≤ a ≤ r - 1`. -/
theorem dvd_choose_mul_choose {k r a : ℕ} (ha : 1 ≤ a) (har : a ≤ r - 1) :
    k ∣ (k * r).choose a * (k * r).choose (r - a) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.choose_eq_zero_of_lt ha]
  · have hr : 1 ≤ r := by omega
    have hkr : 1 ≤ k * r := Nat.mul_pos hk hr
    have hca : (k * r).choose a * a = k * r * (k * r - 1).choose (a - 1) := by
      have h := (Nat.add_one_mul_choose_eq (k * r - 1) (a - 1)).symm
      rwa [Nat.sub_add_cancel hkr, show a - 1 + 1 = a by omega] at h
    have hcb : (k * r).choose (r - a) * (r - a) = k * r * (k * r - 1).choose (r - a - 1) := by
      have h := (Nat.add_one_mul_choose_eq (k * r - 1) (r - a - 1)).symm
      rwa [Nat.sub_add_cancel hkr, show r - a - 1 + 1 = r - a by omega] at h
    let q := (k * r - 1).choose (a - 1) * (k * r).choose (r - a) +
      (k * r).choose a * (k * r - 1).choose (r - a - 1)
    have hmul : r * ((k * r).choose a * (k * r).choose (r - a)) = r * (k * q) := by
      calc r * ((k * r).choose a * (k * r).choose (r - a))
          = (k * r).choose a * a * (k * r).choose (r - a) +
              (k * r).choose a * ((k * r).choose (r - a) * (r - a)) := by
            conv_lhs => arg 1; rw [show r = a + (r - a) by omega]
            ring
        _ = k * r * (k * r - 1).choose (a - 1) * (k * r).choose (r - a) +
              (k * r).choose a * (k * r * (k * r - 1).choose (r - a - 1)) := by
            rw [hca, hcb]
        _ = r * (k * q) := by dsimp [q]; ring
    exact ⟨q, Nat.mul_left_cancel hr hmul⟩

/-- Divisibility of `(k * (2 * m)).choose m * (k * (2 * m)).choose m` by `2 * k` when `1 ≤ m`. -/
theorem two_mul_dvd_choose_sq {k m : ℕ} (hm : 1 ≤ m) :
    2 * k ∣ (k * (2 * m)).choose m * (k * (2 * m)).choose m := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.choose_eq_zero_of_lt hm]
  · have hkr : 1 ≤ k * (2 * m) := Nat.mul_pos hk (by omega)
    have hcm : (k * (2 * m)).choose m * m = k * (2 * m) * (k * (2 * m) - 1).choose (m - 1) := by
      have h := (Nat.add_one_mul_choose_eq (k * (2 * m) - 1) (m - 1)).symm
      rwa [Nat.sub_add_cancel hkr, show m - 1 + 1 = m by omega] at h
    let q := (k * (2 * m) - 1).choose (m - 1) * (k * (2 * m)).choose m
    exact ⟨q, Nat.mul_left_cancel (by omega : 0 < 2 * m) (by calc
      (2 * m) * ((k * (2 * m)).choose m * (k * (2 * m)).choose m)
          = 2 * ((k * (2 * m)).choose m * m * (k * (2 * m)).choose m) := by ring
      _ = 2 * (k * (2 * m) * (k * (2 * m) - 1).choose (m - 1) * (k * (2 * m)).choose m) := by
          rw [hcm]
      _ = (2 * m) * ((2 * k) * q) := by dsimp [q]; ring)⟩

private def bipEdge {X Y : Type*} [DecidableEq X] [DecidableEq Y] {N : ℕ}
    (eX : Fin N ≃ X) (eY : Fin N ≃ Y) (AX AY : Finset (Fin N)) : Finset (X ⊕ Y) :=
  AX.map (eX.toEmbedding.trans ⟨Sum.inl, Sum.inl_injective⟩) ∪
    AY.map (eY.toEmbedding.trans ⟨Sum.inr, Sum.inr_injective⟩)

private lemma bipEdge_disjoint_map {X Y : Type*} {N : ℕ} (eX : Fin N ≃ X) (eY : Fin N ≃ Y)
    (AX AY : Finset (Fin N)) :
    Disjoint (AX.map (eX.toEmbedding.trans ⟨Sum.inl, Sum.inl_injective⟩))
      (AY.map (eY.toEmbedding.trans ⟨Sum.inr, Sum.inr_injective⟩)) := by
  rw [Finset.disjoint_left]
  intro z hzX hzY
  simp only [Finset.mem_map, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
    at hzX hzY
  obtain ⟨_, _, rfl⟩ := hzX; obtain ⟨_, _, hEq⟩ := hzY; cases hEq

private lemma bipEdge_card {X Y : Type*} [DecidableEq X] [DecidableEq Y] {N : ℕ}
    (eX : Fin N ≃ X) (eY : Fin N ≃ Y) (AX AY : Finset (Fin N)) :
    (bipEdge eX eY AX AY).card = AX.card + AY.card := by
  rw [bipEdge, Finset.card_union_of_disjoint (bipEdge_disjoint_map eX eY AX AY),
    Finset.card_map, Finset.card_map]

private lemma bipEdge_inj {X Y : Type*} [DecidableEq X] [DecidableEq Y] {N : ℕ}
    (eX : Fin N ≃ X) (eY : Fin N ≃ Y) {AX₁ AY₁ AX₂ AY₂ : Finset (Fin N)}
    (hEq : bipEdge eX eY AX₁ AY₁ = bipEdge eX eY AX₂ AY₂) :
    AX₁ = AX₂ ∧ AY₁ = AY₂ := by
  refine ⟨?_, ?_⟩
  · ext i
    have hmem : Sum.inl (eX i) ∈ bipEdge eX eY AX₁ AY₁ ↔
        Sum.inl (eX i) ∈ bipEdge eX eY AX₂ AY₂ := by rw [hEq]
    simpa [bipEdge, eX.injective.eq_iff] using hmem
  · ext i
    have hmem : Sum.inr (eY i) ∈ bipEdge eX eY AX₁ AY₁ ↔
        Sum.inr (eY i) ∈ bipEdge eX eY AX₂ AY₂ := by rw [hEq]
    simpa [bipEdge, eY.injective.eq_iff] using hmem

private lemma bipEdge_disjoint {X Y : Type*} [DecidableEq X] [DecidableEq Y] {N : ℕ}
    (eX : Fin N ≃ X) (eY : Fin N ≃ Y) {AX₁ AY₁ AX₂ AY₂ : Finset (Fin N)}
    (hdX : Disjoint AX₁ AX₂) (hdY : Disjoint AY₁ AY₂) :
    Disjoint ((bipEdge eX eY AX₁ AY₁ : Set (X ⊕ Y))) (bipEdge eX eY AX₂ AY₂ : Set (X ⊕ Y)) := by
  rw [Set.disjoint_left]
  rintro (x | y) h₁ h₂
  · simp only [Finset.mem_coe, bipEdge, Finset.mem_union, Finset.mem_map,
      Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Sum.inl.injEq,
      reduceCtorEq, and_false, exists_false, or_false] at h₁ h₂
    obtain ⟨i₁, hi₁, hxi₁⟩ := h₁; obtain ⟨i₂, hi₂, hxi₂⟩ := h₂
    exact Finset.disjoint_left.mp hdX hi₁ (eX.injective (hxi₁.trans hxi₂.symm) ▸ hi₂)
  · simp only [Finset.mem_coe, bipEdge, Finset.mem_union, Finset.mem_map,
      Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Sum.inr.injEq,
      reduceCtorEq, and_false, exists_false, false_or] at h₁ h₂
    obtain ⟨i₁, hi₁, hyi₁⟩ := h₁; obtain ⟨i₂, hi₂, hyi₂⟩ := h₂
    exact Finset.disjoint_left.mp hdY hi₁ (eY.injective (hyi₁.trans hyi₂.symm) ▸ hi₂)

private lemma bipEdge_ncard_inter_inl {X Y : Type*} [DecidableEq X] [DecidableEq Y] {N : ℕ}
    (eX : Fin N ≃ X) (eY : Fin N ≃ Y) (AX AY : Finset (Fin N)) :
    ((bipEdge eX eY AX AY : Set (X ⊕ Y)) ∩ Set.range (Sum.inl : X → X ⊕ Y)).ncard = AX.card := by
  have himg : (bipEdge eX eY AX AY : Set (X ⊕ Y)) ∩ Set.range (Sum.inl : X → X ⊕ Y) =
      (Sum.inl ∘ eX) '' (AX : Set (Fin N)) := by
    ext (x | y) <;> simp [bipEdge]
  rw [himg, (Sum.inl_injective.comp eX.injective).injOn.ncard_image, Set.ncard_coe_finset]

private lemma card_filter_lt_two_mul (k : ℕ) : #{i : Fin (2 * k) | i.val < k} = k := by
  let eqv : {i : Fin (2 * k) // i.val < k} ≃ Fin k :=
    { toFun := fun i ↦ ⟨i.val.val, i.property⟩
      invFun := fun i ↦ ⟨⟨i.val, by omega⟩, i.isLt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr eqv, Fintype.card_fin]

private lemma card_filter_not_lt_two_mul (k : ℕ) : #{i : Fin (2 * k) | ¬ i.val < k} = k := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * k))))
    (p := fun i : Fin (2 * k) ↦ i.val < k)
  rw [Finset.card_univ, Fintype.card_fin, card_filter_lt_two_mul] at h
  omega

private lemma bipEdge_eq_of_mem {X Y : Type*} [DecidableEq X] [DecidableEq Y] {N : ℕ}
    (eX : Fin N ≃ X) (eY : Fin N ≃ Y) (E : Set (X ⊕ Y)) {AX AY : Finset (Fin N)}
    (hAX : ∀ i, i ∈ AX ↔ Sum.inl (eX i) ∈ E)
    (hAY : ∀ i, i ∈ AY ↔ Sum.inr (eY i) ∈ E) :
    (bipEdge eX eY AX AY : Set (X ⊕ Y)) = E := by
  ext (x | y)
  · simp only [Finset.mem_coe, bipEdge, Finset.mem_union, Finset.mem_map,
      Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Sum.inl.injEq,
      reduceCtorEq, and_false, exists_false, or_false]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ (hAX i).mp hi,
      fun hx ↦ ⟨eX.symm x, (hAX _).mpr (by simpa using hx), eX.apply_symm_apply x⟩⟩
  · simp only [Finset.mem_coe, bipEdge, Finset.mem_union, Finset.mem_map,
      Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, Sum.inr.injEq,
      reduceCtorEq, and_false, exists_false, false_or]
    exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ (hAY i).mp hi,
      fun hy ↦ ⟨eY.symm y, (hAY _).mpr (by simpa using hy), eY.apply_symm_apply y⟩⟩

private lemma bipartite_stage_bool {X Y : Type*} [Fintype X] [Fintype Y]
    {r k a : ℕ} (ha : 1 ≤ a) (hal : a < r - a) (hk : 1 ≤ k)
    (hX : Fintype.card X = k * r) (hY : Fintype.card Y = k * r) :
    ∃ (M : ℕ) (P : Fin M → Finset (Set (X ⊕ Y))),
      (∀ j, (P j : Set (Set (X ⊕ Y))) ⊆ {e : Set (X ⊕ Y) |
        e.Finite ∧ e.ncard = r ∧ (∃ x : X, Sum.inl x ∈ e) ∧ (∃ y : Y, Sum.inr y ∈ e)}) ∧
      (∀ j, (P j).card = 2 * k) ∧
      (∀ j, (P j : Set (Set (X ⊕ Y))).PairwiseDisjoint id) ∧
      (∀ j, ⋃₀ (P j : Set (Set (X ⊕ Y))) = Set.univ) ∧
      Pairwise (Disjoint on P) ∧
      ∀ e : Set (X ⊕ Y), e ∈ (⋃ j : Fin M, (P j : Set (Set (X ⊕ Y)))) ↔
        e.Finite ∧ e.ncard = r ∧
          ((e ∩ Set.range (Sum.inl : X → X ⊕ Y)).ncard = a ∨
           (e ∩ Set.range (Sum.inl : X → X ⊕ Y)).ncard = r - a) := by
  classical
  have har : a ≤ r - 1 := by omega
  let N := k * r
  let b := r - a
  have hab : a + b = r := by omega
  have hkr_ge : r ≤ N := Nat.le_mul_of_pos_left r hk
  let M := (N.choose a * N.choose b) / k
  have hM_mul : M * k = N.choose a * N.choose b :=
    Nat.div_mul_cancel (dvd_choose_mul_choose ha har)
  let targetX : Bool → ℕ := fun t ↦ if t then a else b
  let cX : Bool → ℕ := fun t ↦ if t then N.choose b else N.choose a
  let initTypeX : Fin M → Fin (2 * k) → Bool := fun _ i ↦ decide (i.val < k)
  have hsumX : ∀ j : Fin M, ∑ i : Fin (2 * k), targetX (initTypeX j i) = N := fun _ ↦ by
    simp only [targetX, initTypeX, decide_eq_true_eq, Finset.sum_ite, Finset.sum_const,
      smul_eq_mul, card_filter_lt_two_mul, card_filter_not_lt_two_mul]
    calc k * a + k * b = k * (a + b) := by ring
      _ = N := by rw [hab]
  have hcountX : ∀ τ : Bool,
      #{p : Fin M × Fin (2 * k) | initTypeX p.1 p.2 = τ} = cX τ * N.choose (targetX τ) := by
    rintro (rfl | rfl)
    · have hf : Finset.univ.filter (fun p : Fin M × Fin (2 * k) ↦ initTypeX p.1 p.2 = false) =
          (Finset.univ : Finset (Fin M)) ×ˢ
            Finset.univ.filter (fun i : Fin (2 * k) ↦ ¬ i.val < k) := by
        ext ⟨j, i⟩; simp [initTypeX]
      rw [hf, Finset.card_product, Finset.card_univ, Fintype.card_fin,
        card_filter_not_lt_two_mul, hM_mul]
      simp [cX, targetX]
    · have hf : Finset.univ.filter (fun p : Fin M × Fin (2 * k) ↦ initTypeX p.1 p.2 = true) =
          (Finset.univ : Finset (Fin M)) ×ˢ
            Finset.univ.filter (fun i : Fin (2 * k) ↦ i.val < k) := by
        ext ⟨j, i⟩; simp [initTypeX]
      rw [hf, Finset.card_product, Finset.card_univ, Fintype.card_fin,
        card_filter_lt_two_mul, hM_mul]
      simp [cX, targetX, mul_comm]
  obtain ⟨assignX, hXcard, hXdisj, hXun, hXcnt⟩ :=
    exists_typed_baranyai_factorization targetX cX initTypeX
      (fun t ↦ by cases t <;> dsimp [targetX, b] <;> exact le_trans (by omega) hkr_ge)
      hsumX hcountX
  let T₂ := {q : Bool × Finset (Fin N) // #q.2 = targetX q.1}
  let targetY : T₂ → ℕ := fun q ↦ r - targetX q.val.1
  let cY : T₂ → ℕ := fun _ ↦ 1
  let initTypeY : Fin M → Fin (2 * k) → T₂ := fun j i ↦
    ⟨(initTypeX j i, assignX j i), hXcard j i⟩
  have hsumY : ∀ j : Fin M, ∑ i : Fin (2 * k), targetY (initTypeY j i) = N := fun j ↦ by
    have hterm : ∀ i : Fin (2 * k),
        targetY (initTypeY j i) = if i.val < k then b else a := fun i ↦ by
      dsimp [targetY, initTypeY, targetX, initTypeX]
      simp only [decide_eq_true_eq]; split_ifs <;> omega
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const, smul_eq_mul,
      card_filter_lt_two_mul, card_filter_not_lt_two_mul]
    calc k * b + k * a = k * (a + b) := by ring
      _ = N := by rw [hab]
  have hcountY : ∀ q : T₂,
      #{p : Fin M × Fin (2 * k) | initTypeY p.1 p.2 = q} = cY q * N.choose (targetY q) := by
    rintro ⟨⟨τ, S⟩, hS⟩
    have hf :
        Finset.univ.filter (fun p : Fin M × Fin (2 * k) ↦ initTypeY p.1 p.2 = ⟨(τ, S), hS⟩) =
        Finset.univ.filter (fun p : Fin M × Fin (2 * k) ↦
          initTypeX p.1 p.2 = τ ∧ assignX p.1 p.2 = S) := by
      ext ⟨j, i⟩
      simp [initTypeY, T₂]
    rw [hf, hXcnt τ S hS]
    cases τ <;> simp [cY, targetY, cX, targetX, b, show r - (r - a) = a by omega]
  obtain ⟨assignY, hYcard, hYdisj, hYun, hYcnt⟩ :=
    exists_typed_baranyai_factorization targetY cY initTypeY
      (fun q ↦ le_trans (Nat.sub_le _ _) hkr_ge) hsumY hcountY
  let eX : Fin N ≃ X := (Fintype.equivFinOfCardEq hX).symm
  let eY : Fin N ≃ Y := (Fintype.equivFinOfCardEq hY).symm
  let P : Fin M → Finset (Set (X ⊕ Y)) := fun j ↦
    Finset.univ.image fun i : Fin (2 * k) ↦
      (bipEdge eX eY (assignX j i) (assignY j i) : Set (X ⊕ Y))
  have hinj_i : ∀ j : Fin M, Function.Injective (fun i : Fin (2 * k) ↦
      (bipEdge eX eY (assignX j i) (assignY j i) : Set (X ⊕ Y))) := fun j i₁ i₂ hEq ↦ by
    by_contra hne
    have hemp : assignX j i₁ = ∅ :=
      Disjoint.eq_bot_of_le (hXdisj j hne) (bipEdge_inj eX eY (Finset.coe_injective hEq)).1.le
    have hc := hXcard j i₁
    rw [hemp, Finset.card_empty] at hc
    dsimp [targetX] at hc; split_ifs at hc <;> omega
  refine ⟨M, P, fun j E hE ↦ ?_, fun j ↦ ?_, fun j E₁ hE₁ E₂ hE₂ hne ↦ ?_, fun j ↦ ?_,
      fun j₁ j₂ hjne ↦ ?_, fun E ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE)
    refine ⟨Finset.finite_toSet _, ?_, ?_, ?_⟩
    · rw [Set.ncard_coe_finset, bipEdge_card, hXcard j i, hYcard j i]
      dsimp [targetY, initTypeY, targetX]; split_ifs <;> omega
    · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp
        (by rw [hXcard j i]; dsimp [targetX]; split_ifs <;> omega)
      exact ⟨eX x₀, by simp [bipEdge, hx₀]⟩
    · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp
        (by rw [hYcard j i]; dsimp [targetY, initTypeY, targetX]; split_ifs <;> omega)
      exact ⟨eY y₀, by simp [bipEdge, hy₀]⟩
  · simp only [P, Finset.card_image_of_injective _ (hinj_i j), Finset.card_univ, Fintype.card_fin]
  · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE₁)
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE₂)
    exact bipEdge_disjoint eX eY (hXdisj j fun h ↦ hne (h ▸ rfl)) (hYdisj j fun h ↦ hne (h ▸ rfl))
  · ext z
    simp only [Set.mem_sUnion, Finset.mem_coe, P, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_univ, iff_true]
    rcases z with x | y
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ((hXun j).symm ▸ Finset.mem_univ (eX.symm x))
      exact ⟨_, ⟨i, rfl⟩, Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
        Finset.mem_map.mpr ⟨eX.symm x, hi, by simp⟩⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ((hYun j).symm ▸ Finset.mem_univ (eY.symm y))
      exact ⟨_, ⟨i, rfl⟩, Finset.mem_coe.mpr <| Finset.mem_union_right _ <|
        Finset.mem_map.mpr ⟨eY.symm y, hi, by simp⟩⟩
  · rw [Function.onFun, Finset.disjoint_left]
    intro E hE₁ hE₂
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hE₁
    obtain ⟨i₂, _, hEq⟩ := Finset.mem_image.mp hE₂
    obtain ⟨hAX, hAY⟩ := bipEdge_inj eX eY (Finset.coe_injective hEq)
    have ht_eq : initTypeX j₁ i₁ = initTypeX j₂ i₂ := by
      have hcard_eq : targetX (initTypeX j₁ i₁) = targetX (initTypeX j₂ i₂) := by
        rw [← hXcard j₁ i₁, ← hXcard j₂ i₂, hAX]
      cases h1 : initTypeX j₁ i₁ <;> cases h2 : initTypeX j₂ i₂
      · rfl
      · rw [h1, h2] at hcard_eq; dsimp [targetX, b] at hcard_eq; omega
      · rw [h1, h2] at hcard_eq; dsimp [targetX, b] at hcard_eq; omega
      · rfl
    have hYtype_eq : initTypeY j₁ i₁ = initTypeY j₂ i₂ := Subtype.ext (Prod.ext ht_eq hAX.symm)
    have hcnt1 := hYcnt (initTypeY j₂ i₂) (assignY j₂ i₂) (hYcard j₂ i₂)
    have hsub2 : ({(j₁, i₁), (j₂, i₂)} : Finset (Fin M × Fin (2 * k))) ⊆
        Finset.univ.filter (fun p ↦
          initTypeY p.1 p.2 = initTypeY j₂ i₂ ∧ assignY p.1 p.2 = assignY j₂ i₂) := by
      intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYtype_eq, hAY.symm⟩
      · rw [Finset.mem_singleton.mp hp]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
    have hcard2 := Finset.card_pair fun h : (j₁, i₁) = (j₂, i₂) ↦ hjne (congrArg Prod.fst h)
    have hc2 := hcard2.symm.trans_le (Finset.card_le_card hsub2)
    dsimp [cY] at hcnt1; omega
  · constructor
    · rintro hE
      simp only [Set.mem_iUnion, Finset.mem_coe, P, Finset.mem_image, Finset.mem_univ, true_and]
        at hE
      obtain ⟨j, i, rfl⟩ := hE
      refine ⟨Finset.finite_toSet _, ?_, ?_⟩
      · rw [Set.ncard_coe_finset, bipEdge_card, hXcard j i, hYcard j i]
        dsimp [targetY, initTypeY, targetX]; split_ifs <;> omega
      · rw [bipEdge_ncard_inter_inl, hXcard j i]
        cases initTypeX j i <;> simp [targetX, b]
    · rintro ⟨_, hEcard, hcX⟩
      let AX : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ Sum.inl (eX i) ∈ E
      let AY : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ Sum.inr (eY i) ∈ E
      have hE_eq : (bipEdge eX eY AX AY : Set (X ⊕ Y)) = E :=
        bipEdge_eq_of_mem eX eY E (fun _ ↦ by simp [AX]) (fun _ ↦ by simp [AY])
      have hAX_card : #AX = (E ∩ Set.range (Sum.inl : X → X ⊕ Y)).ncard := by
        rw [← hE_eq, bipEdge_ncard_inter_inl]
      have hAY_card : #AY = r - #AX := by
        have hsum_c := congrArg Set.ncard hE_eq
        rw [Set.ncard_coe_finset, bipEdge_card, hEcard] at hsum_c; omega
      let τ : Bool := decide (#AX = a)
      have hAX_t : #AX = targetX τ := by
        by_cases hAXa : #AX = a
        · simp [τ, targetX, hAXa]
        · have hτf : τ = false := decide_eq_false hAXa
          rcases hcX with h | h
          · exact (hAXa (hAX_card.trans h)).elim
          · simp [hτf, targetX, b, hAX_card, h]
      have hAY_t : #AY = targetY ⟨(τ, AX), hAX_t⟩ :=
        hAY_card.trans (congrArg (r - ·) hAX_t)
      obtain ⟨⟨j, i⟩, hji⟩ := Finset.card_pos.mp
        (by rw [hYcnt ⟨(τ, AX), hAX_t⟩ AY hAY_t]; simp [cY])
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hji
      have hAX_eq : assignX j i = AX := congrArg (fun q : T₂ ↦ q.val.2) hji.1
      refine Set.mem_iUnion.mpr
        ⟨j, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩)⟩
      rw [hAX_eq, hji.2, hE_eq]

private lemma bipartite_stage_even {X Y : Type*} [Fintype X] [Fintype Y]
    {r k a : ℕ} (ha : 1 ≤ a) (har : 2 * a = r) (hk : 1 ≤ k)
    (hX : Fintype.card X = k * r) (hY : Fintype.card Y = k * r) :
    ∃ (M : ℕ) (P : Fin M → Finset (Set (X ⊕ Y))),
      (∀ j, (P j : Set (Set (X ⊕ Y))) ⊆ {e : Set (X ⊕ Y) |
        e.Finite ∧ e.ncard = r ∧ (∃ x : X, Sum.inl x ∈ e) ∧ (∃ y : Y, Sum.inr y ∈ e)}) ∧
      (∀ j, (P j).card = 2 * k) ∧
      (∀ j, (P j : Set (Set (X ⊕ Y))).PairwiseDisjoint id) ∧
      (∀ j, ⋃₀ (P j : Set (Set (X ⊕ Y))) = Set.univ) ∧
      Pairwise (Disjoint on P) ∧
      ∀ e : Set (X ⊕ Y), e ∈ (⋃ j : Fin M, (P j : Set (Set (X ⊕ Y)))) ↔
        e.Finite ∧ e.ncard = r ∧ (e ∩ Set.range (Sum.inl : X → X ⊕ Y)).ncard = a := by
  classical
  subst har
  let N := k * (2 * a)
  let M := (N.choose a * N.choose a) / (2 * k)
  have hM_mul : M * (2 * k) = N.choose a * N.choose a :=
    Nat.div_mul_cancel (two_mul_dvd_choose_sq ha)
  have ha_le : a ≤ N := le_trans (by omega : a ≤ 2 * a) (Nat.le_mul_of_pos_left _ hk)
  have hsumX : ∀ _j : Fin M, ∑ _i : Fin (2 * k), a = N := fun _ ↦ by simp [N]; ring
  obtain ⟨assignX, hXcard, hXdisj, hXun, hXcnt⟩ :=
    exists_typed_baranyai_factorization (T := Unit) (N := N) (M := M) (k := 2 * k)
      (fun _ ↦ a) (fun _ ↦ N.choose a) (fun _ _ ↦ ()) (fun _ ↦ ha_le) hsumX
      (fun _ ↦ by simp [hM_mul])
  let T₂ := {S : Finset (Fin N) // #S = a}
  let initTypeY : Fin M → Fin (2 * k) → T₂ := fun j i ↦ ⟨assignX j i, hXcard j i⟩
  have hcountY : ∀ q : T₂,
      #{p : Fin M × Fin (2 * k) | initTypeY p.1 p.2 = q} = 1 * N.choose a := by
    rintro ⟨S, hS⟩
    have hf : Finset.univ.filter (fun p : Fin M × Fin (2 * k) ↦ initTypeY p.1 p.2 = ⟨S, hS⟩) =
        Finset.univ.filter (fun p : Fin M × Fin (2 * k) ↦ () = () ∧ assignX p.1 p.2 = S) := by
      ext ⟨j, i⟩
      simp [initTypeY, T₂]
    rw [hf, hXcnt () S hS, one_mul]
  obtain ⟨assignY, hYcard, hYdisj, hYun, hYcnt⟩ :=
    exists_typed_baranyai_factorization (fun _ : T₂ ↦ a) (fun _ : T₂ ↦ 1) initTypeY
      (fun _ ↦ ha_le) hsumX hcountY
  let eX : Fin N ≃ X := (Fintype.equivFinOfCardEq hX).symm
  let eY : Fin N ≃ Y := (Fintype.equivFinOfCardEq hY).symm
  let P : Fin M → Finset (Set (X ⊕ Y)) := fun j ↦
    Finset.univ.image fun i : Fin (2 * k) ↦
      (bipEdge eX eY (assignX j i) (assignY j i) : Set (X ⊕ Y))
  have hinj_i : ∀ j : Fin M, Function.Injective (fun i : Fin (2 * k) ↦
      (bipEdge eX eY (assignX j i) (assignY j i) : Set (X ⊕ Y))) := fun j i₁ i₂ hEq ↦ by
    by_contra hne
    have hemp : assignX j i₁ = ∅ :=
      Disjoint.eq_bot_of_le (hXdisj j hne) (bipEdge_inj eX eY (Finset.coe_injective hEq)).1.le
    have hc := hXcard j i₁
    rw [hemp, Finset.card_empty] at hc; omega
  refine ⟨M, P, fun j E hE ↦ ?_, fun j ↦ ?_, fun j E₁ hE₁ E₂ hE₂ hne ↦ ?_, fun j ↦ ?_,
      fun j₁ j₂ hjne ↦ ?_, fun E ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE)
    refine ⟨Finset.finite_toSet _, ?_, ?_, ?_⟩
    · rw [Set.ncard_coe_finset, bipEdge_card, hXcard j i, hYcard j i]; omega
    · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [hXcard j i]; omega)
      exact ⟨eX x₀, by simp [bipEdge, hx₀]⟩
    · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by rw [hYcard j i]; omega)
      exact ⟨eY y₀, by simp [bipEdge, hy₀]⟩
  · simp only [P, Finset.card_image_of_injective _ (hinj_i j), Finset.card_univ, Fintype.card_fin]
  · obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE₁)
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hE₂)
    exact bipEdge_disjoint eX eY (hXdisj j fun h ↦ hne (h ▸ rfl)) (hYdisj j fun h ↦ hne (h ▸ rfl))
  · ext z
    simp only [Set.mem_sUnion, Finset.mem_coe, P, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_univ, iff_true]
    rcases z with x | y
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ((hXun j).symm ▸ Finset.mem_univ (eX.symm x))
      exact ⟨_, ⟨i, rfl⟩, Finset.mem_coe.mpr <| Finset.mem_union_left _ <|
        Finset.mem_map.mpr ⟨eX.symm x, hi, by simp⟩⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ((hYun j).symm ▸ Finset.mem_univ (eY.symm y))
      exact ⟨_, ⟨i, rfl⟩, Finset.mem_coe.mpr <| Finset.mem_union_right _ <|
        Finset.mem_map.mpr ⟨eY.symm y, hi, by simp⟩⟩
  · rw [Function.onFun, Finset.disjoint_left]
    intro E hE₁ hE₂
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hE₁
    obtain ⟨i₂, _, hEq⟩ := Finset.mem_image.mp hE₂
    obtain ⟨hAX, hAY⟩ := bipEdge_inj eX eY (Finset.coe_injective hEq)
    have hYtype_eq : initTypeY j₁ i₁ = initTypeY j₂ i₂ := Subtype.ext hAX.symm
    have hcnt1 := hYcnt (initTypeY j₂ i₂) (assignY j₂ i₂) (hYcard j₂ i₂)
    have hsub2 : ({(j₁, i₁), (j₂, i₂)} : Finset (Fin M × Fin (2 * k))) ⊆
        Finset.univ.filter (fun p ↦
          initTypeY p.1 p.2 = initTypeY j₂ i₂ ∧ assignY p.1 p.2 = assignY j₂ i₂) := by
      intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hYtype_eq, hAY.symm⟩
      · rw [Finset.mem_singleton.mp hp]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩
    have hcard2 := Finset.card_pair fun h : (j₁, i₁) = (j₂, i₂) ↦ hjne (congrArg Prod.fst h)
    have hc2 := hcard2.symm.trans_le (Finset.card_le_card hsub2)
    omega
  · constructor
    · rintro hE
      simp only [Set.mem_iUnion, Finset.mem_coe, P, Finset.mem_image, Finset.mem_univ, true_and]
        at hE
      obtain ⟨j, i, rfl⟩ := hE
      exact ⟨Finset.finite_toSet _,
        by rw [Set.ncard_coe_finset, bipEdge_card, hXcard j i, hYcard j i]; omega,
        by rw [bipEdge_ncard_inter_inl, hXcard j i]⟩
    · rintro ⟨_, hEcard, hcX⟩
      let AX : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ Sum.inl (eX i) ∈ E
      let AY : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ Sum.inr (eY i) ∈ E
      have hE_eq : (bipEdge eX eY AX AY : Set (X ⊕ Y)) = E :=
        bipEdge_eq_of_mem eX eY E (fun _ ↦ by simp [AX]) (fun _ ↦ by simp [AY])
      have hAX_card : #AX = a := by rw [← hcX, ← hE_eq, bipEdge_ncard_inter_inl]
      have hAY_card : #AY = a := by
        have hsum_c := congrArg Set.ncard hE_eq
        rw [Set.ncard_coe_finset, bipEdge_card, hEcard, hAX_card] at hsum_c; omega
      obtain ⟨⟨j, i⟩, hji⟩ := Finset.card_pos.mp
        (by rw [hYcnt ⟨AX, hAX_card⟩ AY hAY_card]; simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hji
      have hAX_eq : assignX j i = AX := congrArg Subtype.val hji.1
      refine Set.mem_iUnion.mpr
        ⟨j, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩)⟩
      rw [hAX_eq, hji.2, hE_eq]

/-- **Balanced bipartite Baranyai 1-factorization theorem.** For finite vertex sets `X` and `Y`
each of cardinality `k * r` (`1 ≤ k`, `2 ≤ r`), the collection of all `r`-element subsets of
`X ⊕ Y` meeting both `X` and `Y` partitions into `M` vertex-partitioning 1-factors of size
`2 * k`, where `M * (2 * k) = (2 * (k * r)).choose r - 2 * (k * r).choose r`. -/
theorem exists_bipartite_baranyai_factorization {X Y : Type*} [Fintype X] [Fintype Y]
    {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k) (hX : Fintype.card X = k * r)
    (hY : Fintype.card Y = k * r) :
    ∃ (M : ℕ) (P : Fin M → Finset (Set (X ⊕ Y))),
      M * (2 * k) = (2 * (k * r)).choose r - 2 * (k * r).choose r ∧
      (∀ j, (P j : Set (Set (X ⊕ Y))) ⊆ {e : Set (X ⊕ Y) |
        e.Finite ∧ e.ncard = r ∧ (∃ x : X, Sum.inl x ∈ e) ∧ (∃ y : Y, Sum.inr y ∈ e)}) ∧
      (∀ j, (P j).card = 2 * k) ∧
      (∀ j, (P j : Set (Set (X ⊕ Y))).PairwiseDisjoint id) ∧
      (∀ j, ⋃₀ (P j : Set (Set (X ⊕ Y))) = Set.univ) ∧
      Pairwise (Disjoint on P) ∧
      (⋃ j : Fin M, (P j : Set (Set (X ⊕ Y)))) = {e : Set (X ⊕ Y) |
        e.Finite ∧ e.ncard = r ∧ (∃ x : X, Sum.inl x ∈ e) ∧ (∃ y : Y, Sum.inr y ∈ e)} := by
  classical
  let Ebip : Set (Set (X ⊕ Y)) := {e : Set (X ⊕ Y) |
    e.Finite ∧ e.ncard = r ∧ (∃ x : X, Sum.inl x ∈ e) ∧ (∃ y : Y, Sum.inr y ∈ e)}
  let A : Finset ℕ := Finset.Icc 1 (r / 2)
  have h_stage : ∀ a : ↥A, ∃ (Ma : ℕ) (Pa : Fin Ma → Finset (Set (X ⊕ Y))),
      (∀ j, (Pa j : Set (Set (X ⊕ Y))) ⊆ Ebip) ∧
      (∀ j, (Pa j).card = 2 * k) ∧
      (∀ j, (Pa j : Set (Set (X ⊕ Y))).PairwiseDisjoint id) ∧
      (∀ j, ⋃₀ (Pa j : Set (Set (X ⊕ Y))) = Set.univ) ∧
      Pairwise (Disjoint on Pa) ∧
      ∀ e : Set (X ⊕ Y), e ∈ (⋃ j : Fin Ma, (Pa j : Set (Set (X ⊕ Y)))) ↔
        e.Finite ∧ e.ncard = r ∧
          ((e ∩ Set.range (Sum.inl : X → X ⊕ Y)).ncard = a.val ∨
           (e ∩ Set.range (Sum.inl : X → X ⊕ Y)).ncard = r - a.val) := fun a ↦ by
    have ha_mem := Finset.mem_Icc.mp a.property
    by_cases hal : a.val < r - a.val
    · exact bipartite_stage_bool ha_mem.1 hal hk hX hY
    · obtain ⟨Ma, Pa, h1, h2, h3, h4, h5, h6⟩ :=
        bipartite_stage_even ha_mem.1 (by omega : 2 * a.val = r) hk hX hY
      exact ⟨Ma, Pa, h1, h2, h3, h4, h5, fun e ↦
        (h6 e).trans (by simp [show r - a.val = a.val by omega])⟩
  choose Ma Pa h_sub h_card h_disj_in h_cov h_disj_out h_mem using h_stage
  let Idx := Σ a : ↥A, Fin (Ma a)
  let M := Fintype.card Idx
  let eIdx : Fin M ≃ Idx := (Fintype.equivFin Idx).symm
  let P : Fin M → Finset (Set (X ⊕ Y)) := fun j ↦ Pa (eIdx j).1 (eIdx j).2
  have hP_sub : ∀ j, (P j : Set (Set (X ⊕ Y))) ⊆ Ebip := fun j ↦ h_sub _ _
  have hP_card : ∀ j, (P j).card = 2 * k := fun j ↦ h_card _ _
  have hP_disj_in : ∀ j, (P j : Set (Set (X ⊕ Y))).PairwiseDisjoint id := fun j ↦ h_disj_in _ _
  have hP_cov : ∀ j, ⋃₀ (P j : Set (Set (X ⊕ Y))) = Set.univ := fun j ↦ h_cov _ _
  have hP_disj_out : Pairwise (Disjoint on P) := fun j₁ j₂ hjne ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro E hE₁ hE₂
    have hidx_ne : eIdx j₁ ≠ eIdx j₂ := fun h ↦ hjne (eIdx.injective h)
    rcases h1_eq : eIdx j₁ with ⟨a₁, k₁⟩
    rcases h2_eq : eIdx j₂ with ⟨a₂, k₂⟩
    dsimp only [P] at hE₁ hE₂
    rw [h1_eq] at hE₁
    rw [h2_eq] at hE₂
    rcases eq_or_ne a₁ a₂ with rfl | ha_ne
    · have hk_ne : k₁ ≠ k₂ := fun h ↦ hidx_ne (by rw [h1_eq, h2_eq, h])
      exact Finset.disjoint_left.mp (h_disj_out a₁ hk_ne) hE₁ hE₂
    · have h1 := (h_mem a₁ E).mp (Set.mem_iUnion.mpr ⟨k₁, hE₁⟩)
      have h2 := (h_mem a₂ E).mp (Set.mem_iUnion.mpr ⟨k₂, hE₂⟩)
      have ha1 := Finset.mem_Icc.mp a₁.property
      have ha2 := Finset.mem_Icc.mp a₂.property
      have hval_ne : a₁.val ≠ a₂.val := fun h ↦ ha_ne (Subtype.ext h)
      omega
  have hP_union : (⋃ j : Fin M, (P j : Set (Set (X ⊕ Y)))) = Ebip := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ hP_sub j)
      fun E ⟨hEfin, hEcard, ⟨x₀, hx₀⟩, ⟨y₀, hy₀⟩⟩ ↦ ?_
    let Sx := E ∩ Set.range (Sum.inl : X → X ⊕ Y)
    let Sy := E ∩ Set.range (Sum.inr : Y → X ⊕ Y)
    have hS_union : Sx ∪ Sy = E := by ext (x | y) <;> simp [Sx, Sy]
    have hS_disj : Disjoint Sx Sy := by
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨x, rfl⟩⟩ ⟨_, ⟨y, h⟩⟩; cases h
    have hsum_c : Sx.ncard + Sy.ncard = r := by
      rw [← Set.ncard_union_eq hS_disj (hEfin.subset Set.inter_subset_left)
        (hEfin.subset Set.inter_subset_left), hS_union, hEcard]
    have hx_pos : 1 ≤ Sx.ncard := (Set.ncard_pos (hEfin.subset Set.inter_subset_left)).mpr
      ⟨Sum.inl x₀, hx₀, ⟨x₀, rfl⟩⟩
    have hy_pos : 1 ≤ Sy.ncard := (Set.ncard_pos (hEfin.subset Set.inter_subset_left)).mpr
      ⟨Sum.inr y₀, hy₀, ⟨y₀, rfl⟩⟩
    let a0 := min Sx.ncard (r - Sx.ncard)
    have ha0_mem : a0 ∈ A := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcases : Sx.ncard = a0 ∨ Sx.ncard = r - a0 := by
      rcases le_total Sx.ncard (r - Sx.ncard) with hle | hle
      · exact Or.inl (min_eq_left hle).symm
      · exact Or.inr (by simp [a0, min_eq_right hle]; omega)
    obtain ⟨j', hj'⟩ := Set.mem_iUnion.mp ((h_mem ⟨a0, ha0_mem⟩ E).mpr ⟨hEfin, hEcard, hcases⟩)
    refine Set.mem_iUnion.mpr ⟨eIdx.symm ⟨⟨a0, ha0_mem⟩, j'⟩, ?_⟩
    have hP_eq : P (eIdx.symm ⟨⟨a0, ha0_mem⟩, j'⟩) = Pa ⟨a0, ha0_mem⟩ j' := by
      dsimp only [P]; rw [Equiv.apply_symm_apply]
    rw [hP_eq]
    exact hj'
  have hM_count : M * (2 * k) = (2 * (k * r)).choose r - 2 * (k * r).choose r := by
    let allR : Finset (Finset (X ⊕ Y)) := Finset.univ.powersetCard r
    let pureX : Finset (Finset (X ⊕ Y)) :=
      (Finset.univ.image (Sum.inl : X → X ⊕ Y)).powersetCard r
    let pureY : Finset (Finset (X ⊕ Y)) :=
      (Finset.univ.image (Sum.inr : Y → X ⊕ Y)).powersetCard r
    let cross : Finset (Finset (X ⊕ Y)) :=
      allR.filter fun e ↦ (∃ x : X, Sum.inl x ∈ e) ∧ (∃ y : Y, Sum.inr y ∈ e)
    have hsplit_all : allR = cross ∪ (pureX ∪ pureY) := by
      ext e
      simp only [Finset.mem_union, cross, Finset.mem_filter, allR, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, pureX, pureY]
      refine ⟨fun he ↦ ?_, fun h ↦ ?_⟩
      · by_cases hx : ∃ x : X, Sum.inl x ∈ e
        · by_cases hy : ∃ y : Y, Sum.inr y ∈ e
          · exact Or.inl ⟨he, hx, hy⟩
          · refine Or.inr (Or.inl ⟨fun z hz ↦ ?_, he⟩)
            rcases z with x | y
            · exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
            · exact (hy ⟨y, hz⟩).elim
        · refine Or.inr (Or.inr ⟨fun z hz ↦ ?_, he⟩)
          rcases z with x | y
          · exact (hx ⟨x, hz⟩).elim
          · exact Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩
      · rcases h with ⟨he, _, _⟩ | ⟨_, he⟩ | ⟨_, he⟩ <;> exact he
    have hdisj_XY : Disjoint pureX pureY := by
      rw [Finset.disjoint_left]
      intro e heX heY
      simp only [pureX, pureY, Finset.mem_powersetCard] at heX heY
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [heX.2]; omega)
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (heX.1 hz)
      obtain ⟨y, _, hEq⟩ := Finset.mem_image.mp (heY.1 hz)
      cases hEq
    have hdisj_c : Disjoint cross (pureX ∪ pureY) := by
      rw [Finset.disjoint_left]
      intro e hc hXY
      simp only [cross, Finset.mem_filter] at hc
      simp only [Finset.mem_union, pureX, pureY, Finset.mem_powersetCard] at hXY
      rcases hXY with ⟨hsubX, _⟩ | ⟨hsubY, _⟩
      · obtain ⟨y, hy⟩ := hc.2.2
        obtain ⟨x, _, hEq⟩ := Finset.mem_image.mp (hsubX hy); cases hEq
      · obtain ⟨x, hx⟩ := hc.2.1
        obtain ⟨y, _, hEq⟩ := Finset.mem_image.mp (hsubY hx); cases hEq
    have hall_card : allR.card = (2 * (k * r)).choose r := by
      simp [allR, Finset.card_powersetCard, Fintype.card_sum, hX, hY, two_mul]
    have hpX_card : pureX.card = (k * r).choose r := by
      simp [pureX, Finset.card_powersetCard,
        Finset.card_image_of_injective _ Sum.inl_injective, hX]
    have hpY_card : pureY.card = (k * r).choose r := by
      simp [pureY, Finset.card_powersetCard,
        Finset.card_image_of_injective _ Sum.inr_injective, hY]
    have hcross_card : cross.card = (2 * (k * r)).choose r - 2 * (k * r).choose r := by
      have hc_eq := congrArg Finset.card hsplit_all
      rw [Finset.card_union_of_disjoint hdisj_c, Finset.card_union_of_disjoint hdisj_XY,
        hall_card, hpX_card, hpY_card] at hc_eq
      omega
    have hEbip_coe :
        ((fun s : Finset (X ⊕ Y) ↦ (s : Set (X ⊕ Y))) '' (cross : Set (Finset (X ⊕ Y)))) =
          Ebip := by
      ext E
      simp only [Set.mem_image, Finset.mem_coe, cross, Finset.mem_filter, allR,
        Finset.mem_powersetCard, Finset.subset_univ, true_and, Ebip, Set.mem_ofPred_eq]
      refine ⟨fun ⟨e, ⟨hec, hx, hy⟩, heq⟩ ↦
          heq ▸ ⟨Finset.finite_toSet _, by rw [Set.ncard_coe_finset, hec], hx, hy⟩,
        fun ⟨hEfin, hEcard, ⟨x, hxE⟩, ⟨y, hyE⟩⟩ ↦ ⟨hEfin.toFinset,
          ⟨by rw [← Set.ncard_eq_toFinset_card E hEfin, hEcard],
            ⟨x, hEfin.mem_toFinset.mpr hxE⟩,
            ⟨y, hEfin.mem_toFinset.mpr hyE⟩⟩, hEfin.coe_toFinset⟩⟩
    have hEbip_ncard : Ebip.ncard = cross.card := by
      rw [← hEbip_coe, Finset.coe_injective.injOn.ncard_image, Set.ncard_coe_finset]
    have hU_eq : ((Finset.univ.biUnion P : Finset (Set (X ⊕ Y))) : Set (Set (X ⊕ Y))) = Ebip := by
      rw [← hP_union]; ext E; simp
    have hU_card : (Finset.univ.biUnion P).card = M * (2 * k) := by
      rw [Finset.card_biUnion (fun j₁ _ j₂ _ hjne ↦ hP_disj_out hjne)]; simp [hP_card]
    rw [← hU_card, ← Set.ncard_coe_finset, hU_eq, hEbip_ncard, hcross_card]
  exact ⟨M, P, hM_count, hP_sub, hP_card, hP_disj_in, hP_cov, hP_disj_out, hP_union⟩

end BipartiteBaranyai

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section ConcreteWitnesses

/-- Concrete witness of Baranyai's theorem on `completeUniform (Fin 4) 2`: the `6` edges of the
complete `2`-uniform hypergraph on `Fin 4` partition into `3` vertex-partitioning 1-factors, each
consisting of `2` disjoint pairs. -/
theorem exists_oneFactorization_completeUniform_fin_four :
    ∃ P : Fin 3 → Finset (Set (Fin 4)),
      (∀ j, (P j : Set (Set (Fin 4))) ⊆ E(completeUniform (Fin 4) 2)) ∧
      (∀ j, (P j).card = 2) ∧
      (∀ j, (P j : Set (Set (Fin 4))).PairwiseDisjoint id) ∧
      (∀ j, ⋃₀ (P j : Set (Set (Fin 4))) = Set.univ) ∧
      Pairwise (Disjoint on P) ∧
      (⋃ j : Fin 3, (P j : Set (Set (Fin 4)))) = E(completeUniform (Fin 4) 2) := by
  obtain ⟨M, P, hM, hsub, hcard, hdisj, hcov, hpair, hunion⟩ :=
    exists_oneFactorization_completeUniform (V := Fin 4) (r := 2) (by decide) (by decide)
  obtain rfl : M = 3 := by
    simp only [Fintype.card_fin] at hM; have : Nat.choose 4 2 = 6 := (by decide); omega
  exact ⟨P, hsub, fun j ↦ by simpa using hcard j, hdisj, hcov, hpair, hunion⟩

/-- Sharpness witness for the divisibility hypothesis `r ∣ Fintype.card V`:
`completeUniform (Fin 3) 2` admits no vertex-partitioning 1-factor, since any pairwise disjoint
family of `2`-element subsets of `Fin 3` covers an even number of vertices. -/
theorem not_exists_oneFactor_completeUniform_fin_three :
    ¬ ∃ F : Finset (Set (Fin 3)),
      (F : Set (Set (Fin 3))) ⊆ E(completeUniform (Fin 3) 2) ∧
      (F : Set (Set (Fin 3))).PairwiseDisjoint id ∧
      ⋃₀ (F : Set (Set (Fin 3))) = Set.univ := by
  classical
  rintro ⟨F, hsub, hdisj, hcov⟩
  have hsum := congrArg Finset.card (show (F.biUnion fun e ↦ (Set.toFinite e).toFinset) =
      Finset.univ from Finset.eq_univ_iff_forall.mpr fun v ↦ by
    obtain ⟨e, he, hv⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ v)
    exact Finset.mem_biUnion.mpr ⟨e, he, (Set.toFinite e).mem_toFinset.mpr hv⟩)
  rw [Finset.card_biUnion fun e₁ he₁ e₂ he₂ hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
      Set.disjoint_left.mp (hdisj he₁ he₂ hne)
        ((Set.toFinite e₁).mem_toFinset.mp hv₁) ((Set.toFinite e₂).mem_toFinset.mp hv₂),
    Finset.card_univ, Fintype.card_fin, Finset.sum_congr rfl fun e he ↦ by
      rw [← Set.ncard_eq_toFinset_card e (Set.toFinite e), (hsub he).2],
    Finset.sum_const, smul_eq_mul] at hsum
  omega

end ConcreteWitnesses

end Hypergraph

namespace TauCeti.UniformHypergraph

open Finset

section BaranyaiComplete

variable {k : ℕ} {V : Type*}

/-- Every `1`-factorization `ℱ` of `complete k V` for `1 ≤ k ≤ Fintype.card V` has exact
cardinality `(Fintype.card V - 1).choose (k - 1)`. -/
theorem IsOneFactorization.card_eq_of_complete [Fintype V]
    {ℱ : Finset (UniformHypergraph k V)} (hk : 1 ≤ k) (hle : k ≤ Fintype.card V)
    (h : (complete k V).IsOneFactorization ℱ) :
    #ℱ = (Fintype.card V - 1).choose (k - 1) := by
  set n := Fintype.card V
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hk hle
  have hmul : #ℱ * n = k * n.choose k := by simpa [card_edges_complete] using h.card_mul_card_vert
  have hsucc := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [Nat.sub_add_cancel hn_pos, Nat.sub_add_cancel hk] at hsucc
  exact Nat.mul_right_cancel hn_pos (by rw [hmul, mul_comm k, ← hsucc, mul_comm])

/-- **Baranyai's theorem** on `TauCeti.UniformHypergraph.complete`: whenever `1 ≤ k` and
`k ∣ Fintype.card V`, the complete `k`-uniform hypergraph `complete k V` admits a
`1`-factorization `ℱ : Finset (UniformHypergraph k V)`. -/
theorem exists_isOneFactorization_complete_of_dvd [Fintype V]
    (hk : 1 ≤ k) (hdvd : k ∣ Fintype.card V) :
    ∃ ℱ : Finset (UniformHypergraph k V), (complete k V).IsOneFactorization ℱ := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · refine ⟨∅, isOneFactorization_iff.mpr ⟨fun _ h ↦ (notMem_empty _ h).elim, by simp, fun e ↦ ?_⟩⟩
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    simp only [mem_edges_complete, notMem_empty, false_and, exists_false, iff_false]
    intro he; rw [Finset.eq_empty_of_isEmpty e, Finset.card_empty] at he; omega
  · obtain ⟨Q, _, hQ_deg⟩ :=
      Finset.exists_finpartition_powersetCard_of_dvd (V := V) hk (Nat.le_of_dvd hpos hdvd) hdvd
    let mkFactor : Q.parts → UniformHypergraph k V := fun C ↦
      ⟨C.val, fun _ he ↦ (mem_powersetCard.mp (Q.le C.property he)).2⟩
    refine ⟨Finset.univ.image mkFactor, isOneFactorization_iff.mpr ⟨?_, ?_, fun e ↦ ?_⟩⟩
    · rintro F hF; rcases mem_image.mp hF with ⟨C, -, rfl⟩
      exact isOneFactor_iff_degree.mpr ⟨fun e he ↦ mem_edges_complete.mpr
        ((mem_powersetCard.mp (Q.le C.property he)).2),
        fun v ↦ by rw [degree_def, incEdges_def]; exact (hQ_deg C.val C.property).2 v⟩
    · rintro F₁ hF₁ F₂ hF₂ hne
      rcases mem_image.mp hF₁ with ⟨C₁, -, rfl⟩; rcases mem_image.mp hF₂ with ⟨C₂, -, rfl⟩
      exact Q.disjoint C₁.property C₂.property fun h ↦ hne (congrArg mkFactor (Subtype.ext h))
    · constructor
      · intro he
        obtain ⟨C, hC, heC⟩ :=
          Q.exists_mem (mem_powersetCard.mpr ⟨subset_univ e, mem_edges_complete.mp he⟩)
        exact ⟨mkFactor ⟨C, hC⟩, mem_image_of_mem mkFactor (mem_univ _), heC⟩
      · rintro ⟨F, hF, heF⟩; rcases mem_image.mp hF with ⟨C, -, rfl⟩
        exact mem_edges_complete.mpr ((mem_powersetCard.mp (Q.le C.property heF)).2)

/-- **Complete Baranyai characterization** of `1`-factorability of `complete k V` for `1 ≤ k`:
`complete k V` is `1`-factorable if and only if `k ∣ Fintype.card V` or `Fintype.card V < k`
(in the latter case `complete k V` has no edges and is vacuously `1`-factorable with `ℱ = ∅`). -/
theorem isOneFactorable_complete_iff [Fintype V] (hk : 1 ≤ k) :
    (complete k V).IsOneFactorable ↔ k ∣ Fintype.card V ∨ Fintype.card V < k := by
  constructor
  · intro h; by_cases hlt : Fintype.card V < k
    · exact Or.inr hlt
    · exact Or.inl <| h.dvd_card_vert_of_nonempty <| Finset.card_pos.mp <| by
        rw [card_edges_complete]; exact Nat.choose_pos (Nat.le_of_not_lt hlt)
  · rintro (hdvd | hlt)
    · exact exists_isOneFactorization_complete_of_dvd hk hdvd
    · refine isOneFactorable_of_edges_eq_empty ?_
      rw [← Finset.card_eq_zero, card_edges_complete]; exact Nat.choose_eq_zero_of_lt hlt

/-- **Baranyai's divisibility equivalence**: when `1 ≤ k` and
`Fintype.card V = 0 ∨ k ≤ Fintype.card V`, `complete k V` is `1`-factorable if and only if
`k ∣ Fintype.card V`. -/
theorem isOneFactorable_complete_iff_dvd [Fintype V] (hk : 1 ≤ k)
    (hV : Fintype.card V = 0 ∨ k ≤ Fintype.card V) :
    (complete k V).IsOneFactorable ↔ k ∣ Fintype.card V :=
  (isOneFactorable_complete_iff hk).trans
    ⟨(·.elim id fun _ ↦ hV.elim (fun h0 ↦ by rw [h0]; exact dvd_zero k) (fun _ ↦ by omega)),
      Or.inl⟩

/-- Boundary sharpness example: `complete 2 (Fin 1)` has no edges and is `1`-factorable despite
`¬ (2 ∣ 1)`. -/
theorem isOneFactorable_complete_two_fin_one :
    (complete 2 (Fin 1)).IsOneFactorable ∧ ¬ (2 ∣ 1) :=
  ⟨(isOneFactorable_complete_iff (V := Fin 1) (by omega)).mpr (Or.inr (by simp)), by omega⟩

/-- Small base-case example: `complete 2 (Fin 4)` is `1`-factorable. -/
theorem isOneFactorable_complete_two_fin_four : (complete 2 (Fin 4)).IsOneFactorable :=
  (isOneFactorable_complete_iff (V := Fin 4) (by omega)).mpr (Or.inl (by simp))

/-- Small impossibility example: `complete 2 (Fin 3)` is not `1`-factorable. -/
theorem not_isOneFactorable_complete_two_fin_three : ¬ (complete 2 (Fin 3)).IsOneFactorable := by
  rw [isOneFactorable_complete_iff (V := Fin 3) (by omega)]; simp

end BaranyaiComplete

end TauCeti.UniformHypergraph
