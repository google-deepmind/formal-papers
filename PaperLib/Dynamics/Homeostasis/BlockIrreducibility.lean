module

public import PaperLib.Dynamics.Homeostasis.CoreReduction
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables

import PaperLib.Algebra.MvPolynomial.Supported
import PaperLib.Combinatorics.Hall.Permutation
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Full Indecomposability, Pattern Determinants, and Graph Irreducibility Criteria

This module develops Brualdi–Ryser full indecomposability for binary matrix patterns, proves
multivariate polynomial irreducibility of generic pattern determinants over arbitrary integral
domains, and establishes digraph criteria for strongly connected Jacobian blocks and structural
input-output homeostasis blocks:

1. **Brualdi–Ryser full indecomposability (`Dynamics.IsFullyIndecomposable`)**: cardinality
   characterization, equivalence invariance, Hall–Frobenius–König transversal existence
   (`Dynamics.IsFullyIndecomposable.exists_perm`), pinned diagonal placement
   (`Dynamics.IsFullyIndecomposable.exists_perm_apply_eq`), and row-column bipartite support
   connectivity (`Dynamics.IsFullyIndecomposable.reflTransGen_supportEntry`).
2. **Pattern determinant irreducibility (`Dynamics.formalPatternMatrix`,
   `Dynamics.irreducible_det_formalPatternMatrix`)**: multilinearity, active-variable degree `1`,
   `±1` monomial witnesses, and irreducibility of `M.det` in `MvPolynomial Var R` over any domain.
3. **Combinatorial graph criteria (`Dynamics.isFullyIndecomposable_of_stronglyConnected`,
   `Dynamics.isFullyIndecomposable_io_of_no_internal_superSimple`)**: strongly connected Jacobian
   blocks, input-output blocks without internal super-simple cut vertices, and `2 × 2` / `3`-node
   irreducibility and reducibility witnesses.

## References

* Xinni Lin, Fernando Antoneli, Yangyang Wang, *Automated Classification of Homeostasis
  Structure in Input-Output Networks*, arXiv:2603.08882 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Finset Function Matrix Relation
open scoped Pointwise

namespace Dynamics

/-! ### Section 1: Brualdi–Ryser Full Indecomposability and Support Connectivity -/

section FullIndecomposability

/-- Brualdi–Ryser full indecomposability of `P : Idx → Idx → Prop` on a finite nonempty `Idx`:
diagonal activity when `Nat.card Idx = 1`, and absence of nonempty `S, T : Finset Idx` with
`S.card + T.card = Nat.card Idx` spanning a zero subpattern when `2 ≤ Nat.card Idx`. -/
def IsFullyIndecomposable {Idx : Type*} (P : Idx → Idx → Prop) : Prop :=
  Finite Idx ∧ Nonempty Idx ∧ (Nat.card Idx = 1 → ∀ i : Idx, P i i) ∧
    (2 ≤ Nat.card Idx → ∀ S T : Finset Idx, S.Nonempty → T.Nonempty →
      S.card + T.card = Nat.card Idx → ∃ i ∈ S, ∃ j ∈ T, P i j)

lemma isFullyIndecomposable_def {Idx : Type*} (P : Idx → Idx → Prop) :
    IsFullyIndecomposable P = (Finite Idx ∧ Nonempty Idx ∧ (Nat.card Idx = 1 → ∀ i : Idx, P i i) ∧
      (2 ≤ Nat.card Idx → ∀ S T : Finset Idx, S.Nonempty → T.Nonempty →
        S.card + T.card = Nat.card Idx → ∃ i ∈ S, ∃ j ∈ T, P i j)) := rfl

@[simp, grind =]
theorem isFullyIndecomposable_iff {Idx : Type*} {P : Idx → Idx → Prop} :
    IsFullyIndecomposable P ↔ Finite Idx ∧ Nonempty Idx ∧ (Nat.card Idx = 1 → ∀ i : Idx, P i i) ∧
      (2 ≤ Nat.card Idx → ∀ S T : Finset Idx, S.Nonempty → T.Nonempty →
        S.card + T.card = Nat.card Idx → ∃ i ∈ S, ∃ j ∈ T, P i j) := .rfl

/-- Every fully indecomposable pattern lives on a finite index type. -/
theorem IsFullyIndecomposable.finite {Idx : Type*} {P : Idx → Idx → Prop}
    (h : IsFullyIndecomposable P) : Finite Idx := h.1

/-- Every fully indecomposable pattern lives on a nonempty index type. -/
theorem IsFullyIndecomposable.nonempty {Idx : Type*} {P : Idx → Idx → Prop}
    (h : IsFullyIndecomposable P) : Nonempty Idx := h.2.1

/-- Characterization of `Dynamics.IsFullyIndecomposable` under `[Fintype Idx]`. -/
theorem isFullyIndecomposable_fintype_iff {Idx : Type*} [Fintype Idx] {P : Idx → Idx → Prop} :
    IsFullyIndecomposable P ↔ Nonempty Idx ∧ (Fintype.card Idx = 1 → ∀ i : Idx, P i i) ∧
      (2 ≤ Fintype.card Idx → ∀ S T : Finset Idx, S.Nonempty → T.Nonempty →
        S.card + T.card = Fintype.card Idx → ∃ i ∈ S, ∃ j ∈ T, P i j) := by
  simp only [isFullyIndecomposable_iff, Finite.of_fintype, true_and, Nat.card_eq_fintype_card]

/-- Uniform expansion consequence of `IsFullyIndecomposable` whenever `|Idx| ≤ |S| + |T|`. -/
theorem IsFullyIndecomposable.exists_of_card_le_add {Idx : Type*} [Fintype Idx]
    {P : Idx → Idx → Prop} (hP : IsFullyIndecomposable P) {S T : Finset Idx}
    (hS : S.Nonempty) (hT : T.Nonempty) (hcard : Fintype.card Idx ≤ S.card + T.card) :
    ∃ i ∈ S, ∃ j ∈ T, P i j := by
  classical
  obtain ⟨hne, h1, h2⟩ := isFullyIndecomposable_fintype_iff.mp hP
  have hpos : 0 < Fintype.card Idx := Fintype.card_pos_iff.mpr hne
  by_cases hc1 : Fintype.card Idx = 1
  · obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hS, hT
    have : Subsingleton Idx := Fintype.card_le_one_iff_subsingleton.mp hc1.le
    exact ⟨i, hi, j, hj, Subsingleton.elim i j ▸ h1 hc1 i⟩
  · have hc2 : 2 ≤ Fintype.card Idx := by omega
    have hSle : S.card ≤ Fintype.card Idx := S.card_le_univ
    by_cases hSeq : S.card = Fintype.card Idx
    · obtain ⟨⟨j₀, hj₀⟩, ⟨x, hx⟩⟩ := hT, hS
      have hSc : (S.erase x).card = Fintype.card Idx - 1 := by
        rw [Finset.card_erase_of_mem hx, hSeq]
      obtain ⟨i, hi, j, hj, hij⟩ := h2 hc2 (S.erase x) {j₀}
        ((Finset.card_pos (s := S.erase x)).mp (by omega)) (Finset.singleton_nonempty j₀)
        (by rw [hSc, Finset.card_singleton]; omega)
      exact ⟨i, Finset.mem_of_mem_erase hi, j, Finset.mem_singleton.mp hj ▸ hj₀, hij⟩
    · obtain ⟨T', hT'sub, hT'card⟩ :=
        Finset.exists_subset_card_eq (s := T) (n := Fintype.card Idx - S.card) (by omega)
      obtain ⟨i, hi, j, hj, hij⟩ := h2 hc2 S T' hS
        ((Finset.card_pos (s := T')).mp (by omega)) (by omega)
      exact ⟨i, hi, j, hT'sub hj, hij⟩

/-- Single-clause characterization of `Dynamics.IsFullyIndecomposable` under `[Fintype Idx]`. -/
theorem isFullyIndecomposable_iff_forall_le_add_card {Idx : Type*} [Fintype Idx]
    {P : Idx → Idx → Prop} :
    IsFullyIndecomposable P ↔ Nonempty Idx ∧ ∀ S T : Finset Idx, S.Nonempty → T.Nonempty →
      Fintype.card Idx ≤ S.card + T.card → ∃ i ∈ S, ∃ j ∈ T, P i j := by
  refine ⟨fun h ↦ ⟨h.nonempty, fun _ _ ↦ h.exists_of_card_le_add⟩, fun ⟨hne, hall⟩ ↦ ?_⟩
  refine isFullyIndecomposable_fintype_iff.mpr ⟨hne, fun hc1 i ↦ ?_, fun _ _ _ hS hT hs ↦ ?_⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := hall {i} {i} (Finset.singleton_nonempty i)
      (Finset.singleton_nonempty i) (by simp [hc1])
    rwa [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb] at hab
  · exact hall _ _ hS hT hs.ge

/-- Full indecomposability is upward closed under pointwise implication of patterns. -/
theorem IsFullyIndecomposable.mono {Idx : Type*} {P Q : Idx → Idx → Prop}
    (hPQ : ∀ i j, P i j → Q i j) (hP : IsFullyIndecomposable P) : IsFullyIndecomposable Q := by
  obtain ⟨hfin, hne, h1, h2⟩ := hP
  refine ⟨hfin, hne, fun hc i ↦ hPQ i i (h1 hc i), fun hc S T hS hT hsum ↦ ?_⟩
  obtain ⟨i, hi, j, hj, hij⟩ := h2 hc S T hS hT hsum; exact ⟨i, hi, j, hj, hPQ i j hij⟩

/-- Full indecomposability is preserved under pattern transposition `(i, j) ↦ P j i`. -/
theorem IsFullyIndecomposable.flip {Idx : Type*} {P : Idx → Idx → Prop}
    (hP : IsFullyIndecomposable P) : IsFullyIndecomposable (fun i j ↦ P j i) := by
  obtain ⟨hfin, hne, h1, h2⟩ := hP
  refine ⟨hfin, hne, fun hc i ↦ h1 hc i, fun hc S T hS hT hsum ↦ ?_⟩
  obtain ⟨j, hj, i, hi, hji⟩ := h2 hc T S hT hS ((add_comm T.card S.card).trans hsum)
  exact ⟨i, hi, j, hj, hji⟩

/-- Equivalence of full indecomposability under pattern transposition `(i, j) ↦ P j i`. -/
theorem isFullyIndecomposable_flip_iff {Idx : Type*} {P : Idx → Idx → Prop} :
    IsFullyIndecomposable (fun i j ↦ P j i) ↔ IsFullyIndecomposable P :=
  ⟨fun h ↦ h.flip, fun h ↦ h.flip⟩

/-- Full indecomposability is preserved under independent row and column bijections `e₁, e₂`. -/
theorem IsFullyIndecomposable.comp_equiv {Idx Idx' : Type*} {P : Idx → Idx → Prop}
    (hP : IsFullyIndecomposable P) (e₁ e₂ : Idx' ≃ Idx) :
    IsFullyIndecomposable (fun i j ↦ P (e₁ i) (e₂ j)) := by
  have := hP.finite; cases nonempty_fintype Idx
  let : Fintype Idx' := Fintype.ofEquiv Idx e₁.symm
  rw [isFullyIndecomposable_iff_forall_le_add_card]
  refine ⟨⟨e₁.symm hP.nonempty.some⟩, fun S T hS hT hcard ↦ ?_⟩
  have hcard₁ : Fintype.card Idx ≤ (S.map e₁.toEmbedding).card + (T.map e₂.toEmbedding).card := by
    simpa [Fintype.card_congr e₁] using hcard
  obtain ⟨a, ha, b, hb, hab⟩ := hP.exists_of_card_le_add hS.map hT.map hcard₁
  obtain ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩ := Finset.mem_map.mp ha, Finset.mem_map.mp hb
  exact ⟨i, hi, j, hj, hab⟩

/-- Invariance of `Dynamics.IsFullyIndecomposable` under independent row and column bijections. -/
theorem isFullyIndecomposable_comp_equiv_iff {Idx Idx' : Type*} {P : Idx → Idx → Prop}
    (e₁ e₂ : Idx' ≃ Idx) :
    IsFullyIndecomposable (fun i j ↦ P (e₁ i) (e₂ j)) ↔ IsFullyIndecomposable P :=
  ⟨fun h ↦ by simpa using h.comp_equiv e₁.symm e₂.symm, fun h ↦ h.comp_equiv e₁ e₂⟩

/-- **Hall–Frobenius–König permutation existence**: every fully indecomposable pattern `P` admits a
permutation `σ : Equiv.Perm Idx` with `∀ i, P i (σ i)`. -/
theorem IsFullyIndecomposable.exists_perm {Idx : Type*} {P : Idx → Idx → Prop}
    (hP : IsFullyIndecomposable P) : ∃ σ : Equiv.Perm Idx, ∀ i, P i (σ i) := by
  have := hP.finite; cases nonempty_fintype Idx; classical
  refine (Equiv.Perm.all_card_le_filter_card_iff_exists P).mp fun S ↦ ?_
  by_cases hS : S.Nonempty
  · set N : Finset Idx := Finset.univ.filter fun b ↦ ∃ a ∈ S, P a b
    by_contra hlt; push Not at hlt
    have hNcard : N.card + Nᶜ.card = Fintype.card Idx := Finset.card_add_card_compl N
    have hSle : S.card ≤ Fintype.card Idx := S.card_le_univ
    obtain ⟨i, hi, j, hj, hij⟩ := hP.exists_of_card_le_add hS
      ((Finset.card_pos (s := Nᶜ)).mp (by omega)) (by omega)
    exact (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, i, hi, hij⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; exact Nat.zero_le _

/-- **Pinned diagonal theorem (Brualdi–Ryser)**: in a fully indecomposable pattern `P`, every
active entry `(i₀, j₀)` with `P i₀ j₀` lies on an active permutation transversal. -/
theorem IsFullyIndecomposable.exists_perm_apply_eq {Idx : Type*} {P : Idx → Idx → Prop}
    (hP : IsFullyIndecomposable P) {i₀ j₀ : Idx} (hij : P i₀ j₀) :
    ∃ σ : Equiv.Perm Idx, σ i₀ = j₀ ∧ ∀ i, P i (σ i) := by
  have := hP.finite; cases nonempty_fintype Idx; classical
  let P' : Idx → Idx → Prop := fun a b ↦ P a (Equiv.swap i₀ j₀ b)
  have hP' : IsFullyIndecomposable P' := hP.comp_equiv (Equiv.refl Idx) (Equiv.swap i₀ j₀)
  have hhall : ∀ S : Finset Idx, i₀ ∉ S →
      S.card ≤ (Finset.univ.filter fun b ↦ b ≠ i₀ ∧ ∃ a ∈ S, P' a b).card := fun S hi₀S ↦ by
    by_cases hS : S.Nonempty
    · set M : Finset Idx := Finset.univ.filter fun b ↦ b ≠ i₀ ∧ ∃ a ∈ S, P' a b
      by_contra hlt; push Not at hlt
      have hins_card : (insert i₀ M).card = M.card + 1 :=
        Finset.card_insert_of_notMem fun hm ↦ (Finset.mem_filter.mp hm).2.1 rfl
      have hScard_le : S.card ≤ Fintype.card Idx - 1 := by
        simpa using Finset.card_le_card (s := S) (t := Finset.univ.erase i₀) fun x hx ↦
          Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hx hi₀S, Finset.mem_univ x⟩
      have hcard_ge2 : 2 ≤ Fintype.card Idx :=
        let ⟨x, hx⟩ := hS; Fintype.one_lt_card_iff.mpr ⟨x, i₀, ne_of_mem_of_not_mem hx hi₀S⟩
      have hsum' := Finset.card_add_card_compl (insert i₀ M)
      obtain ⟨a, ha, b, hb, hab⟩ := hP'.exists_of_card_le_add hS
        ((Finset.card_pos (s := (insert i₀ M)ᶜ)).mp (by omega)) (by omega)
      have hb_not_ins : b ∉ insert i₀ M := Finset.mem_compl.mp hb
      exact hb_not_ins (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ b, fun h ↦ hb_not_ins (h ▸ Finset.mem_insert_self i₀ M), a, ha, hab⟩))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; exact Nat.zero_le _
  obtain ⟨τ, hτ₀, hτ⟩ := Equiv.Perm.exists_fixing_of_hall_ne_rel hhall
  refine ⟨τ.trans (Equiv.swap i₀ j₀), by simp [hτ₀], fun i ↦ ?_⟩
  by_cases hi : i = i₀
  · subst hi; simpa [hτ₀] using hij
  · exact hτ i hi

/-- Row-column adjacency relation on active matrix positions `Idx × Idx` induced by `P`. -/
def supportEntryBipartite {Idx : Type*} (P : Idx → Idx → Prop) (e₁ e₂ : Idx × Idx) : Prop :=
  P e₁.1 e₁.2 ∧ P e₂.1 e₂.2 ∧ (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2)

lemma supportEntryBipartite_def {Idx : Type*} (P : Idx → Idx → Prop) (e₁ e₂ : Idx × Idx) :
    supportEntryBipartite P e₁ e₂ =
      (P e₁.1 e₁.2 ∧ P e₂.1 e₂.2 ∧ (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2)) := rfl

@[simp, grind =]
theorem supportEntryBipartite_iff {Idx : Type*} {P : Idx → Idx → Prop} {e₁ e₂ : Idx × Idx} :
    supportEntryBipartite P e₁ e₂ ↔
      P e₁.1 e₁.2 ∧ P e₂.1 e₂.2 ∧ (e₁.1 = e₂.1 ∨ e₁.2 = e₂.2) := .rfl

/-- Symmetry of `Dynamics.supportEntryBipartite`. -/
theorem supportEntryBipartite_symm {Idx : Type*} {P : Idx → Idx → Prop} {e₁ e₂ : Idx × Idx}
    (h : supportEntryBipartite P e₁ e₂) : supportEntryBipartite P e₂ e₁ :=
  ⟨h.2.1, h.1, h.2.2.imp Eq.symm Eq.symm⟩

/-- **Bipartite support connectivity**: for a fully indecomposable pattern `P`, any two active
entries `e₁, e₂ : Idx × Idx` are connected by `Relation.ReflTransGen (supportEntryBipartite P)`. -/
theorem IsFullyIndecomposable.reflTransGen_supportEntry {Idx : Type*} {P : Idx → Idx → Prop}
    (hP : IsFullyIndecomposable P) {e₁ e₂ : Idx × Idx}
    (he₁ : P e₁.1 e₁.2) (he₂ : P e₂.1 e₂.2) :
    ReflTransGen (supportEntryBipartite P) e₁ e₂ := by
  have := hP.finite; cases nonempty_fintype Idx; classical
  obtain ⟨σ, hσ⟩ := hP.exists_perm
  have hd_conn : ∀ i₀ i₁ : Idx,
      ReflTransGen (supportEntryBipartite P) (i₀, σ i₀) (i₁, σ i₁) := fun i₀ i₁ ↦ by
    let S : Finset Idx :=
      Finset.univ.filter fun i ↦ ReflTransGen (supportEntryBipartite P) (i₀, σ i₀) (i, σ i)
    have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, .refl⟩⟩
    by_contra hnot
    have hSc : Sᶜ.Nonempty := ⟨i₁, Finset.mem_compl.mpr fun h ↦ hnot (Finset.mem_filter.mp h).2⟩
    have hsum : S.card + (Sᶜ.image σ).card = Fintype.card Idx := by
      rw [Finset.card_image_of_injective Sᶜ σ.injective]; exact Finset.card_add_card_compl S
    obtain ⟨a, ha, c, hc, hac⟩ := hP.exists_of_card_le_add hS (hSc.image σ) hsum.ge
    obtain ⟨b, hb_compl, rfl⟩ := Finset.mem_image.mp hc
    have hstep1 : supportEntryBipartite P (a, σ a) (a, σ b) := ⟨hσ a, hac, .inl rfl⟩
    have hstep2 : supportEntryBipartite P (a, σ b) (b, σ b) := ⟨hac, hσ b, .inr rfl⟩
    have hdb := ((Finset.mem_filter.mp ha).2.tail hstep1).tail hstep2
    exact (Finset.mem_compl.mp hb_compl) (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hdb⟩)
  exact ((ReflTransGen.single ⟨he₁, hσ e₁.1, .inl rfl⟩).trans
    (hd_conn e₁.1 e₂.1)).tail ⟨hσ e₂.1, he₂, .inl rfl⟩

end FullIndecomposability

/-! ### Section 2: Multivariate Polynomial Determinant Irreducibility -/

section PatternDeterminantIrreducibility

/-- Active-entry subtype `{e : Idx × Idx // P e.1 e.2}` for a matrix pattern `P`. -/
abbrev PatternEntryVar {Idx : Type*} (P : Idx → Idx → Prop) : Type _ := {e : Idx × Idx // P e.1 e.2}

lemma patternEntryVar_def {Idx : Type*} (P : Idx → Idx → Prop) :
    PatternEntryVar P = {e : Idx × Idx // P e.1 e.2} := rfl

/-- Symbolic pattern matrix over `MvPolynomial Var R` placing `X (v ⟨(i, j), h⟩)` on `P`. -/
noncomputable def formalPatternMatrix (R : Type*) [CommSemiring R] {Idx Var : Type*}
    (P : Idx → Idx → Prop) (v : PatternEntryVar P → Var) :
    Matrix Idx Idx (MvPolynomial Var R) := by
  classical exact Matrix.of fun i j ↦ if h : P i j then MvPolynomial.X (v ⟨(i, j), h⟩) else 0

lemma formalPatternMatrix_def (R : Type*) [CommSemiring R] {Idx Var : Type*}
    (P : Idx → Idx → Prop) [DecidableRel P] (v : PatternEntryVar P → Var) :
    formalPatternMatrix R P v =
      Matrix.of fun i j ↦ if h : P i j then MvPolynomial.X (v ⟨(i, j), h⟩) else 0 := by
  unfold formalPatternMatrix; congr 1; ext i j; by_cases h : P i j <;> simp [h]

@[simp, grind =]
theorem formalPatternMatrix_apply_pos (R : Type*) [CommSemiring R] {Idx Var : Type*}
    (P : Idx → Idx → Prop) (v : PatternEntryVar P → Var) {i j : Idx} (h : P i j) :
    formalPatternMatrix R P v i j = MvPolynomial.X (v ⟨(i, j), h⟩) := by
  classical simp [formalPatternMatrix, h]

@[simp, grind =]
theorem formalPatternMatrix_apply_neg (R : Type*) [CommSemiring R] {Idx Var : Type*}
    (P : Idx → Idx → Prop) (v : PatternEntryVar P → Var) {i j : Idx} (h : ¬ P i j) :
    formalPatternMatrix R P v i j = 0 := by
  classical simp [formalPatternMatrix, h]

/-- Extensionality identification with `formalPatternMatrix R P v`. -/
theorem eq_formalPatternMatrix {R Idx Var : Type*} [CommSemiring R] {P : Idx → Idx → Prop}
    {v : PatternEntryVar P → Var} {M : Matrix Idx Idx (MvPolynomial Var R)}
    (hpos : ∀ i j (h : P i j), M i j = MvPolynomial.X (v ⟨(i, j), h⟩))
    (hneg : ∀ i j, ¬ P i j → M i j = 0) : M = formalPatternMatrix R P v := by
  ext i j; by_cases h : P i j
  · rw [hpos i j h, formalPatternMatrix_apply_pos R P v h]
  · rw [hneg i j h, formalPatternMatrix_apply_neg R P v h]

section MonomialHelpers
variable {Idx Var : Type*} [Fintype Idx] {P : Idx → Idx → Prop} {v : PatternEntryVar P → Var}

private noncomputable def permMonomial (v : PatternEntryVar P → Var) (σ : Equiv.Perm Idx)
    (hσ : ∀ j : Idx, P (σ j) j) : Var →₀ ℕ := ∑ j : Idx, Finsupp.single (v ⟨(σ j, j), hσ j⟩) 1

private lemma finsupp_sum_apply {α β : Type*} (s : Finset α) (f : α → β →₀ ℕ) (w : β) :
    (∑ a ∈ s, f a) w = ∑ a ∈ s, f a w := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert _ _ ha _ => simp [Finset.sum_insert ha]

private lemma permMonomial_apply (v : PatternEntryVar P → Var) (σ : Equiv.Perm Idx)
    (hσ : ∀ j : Idx, P (σ j) j) (w : Var) :
    permMonomial v σ hσ w = ∑ j : Idx, (Finsupp.single (v ⟨(σ j, j), hσ j⟩) (1 : ℕ)) w :=
  finsupp_sum_apply Finset.univ _ w

private lemma permMonomial_apply_self (hv : Injective v) (σ : Equiv.Perm Idx)
    (hσ : ∀ j : Idx, P (σ j) j) (j₀ : Idx) :
    permMonomial v σ hσ (v ⟨(σ j₀, j₀), hσ j₀⟩) = 1 := by
  classical rw [permMonomial_apply, Finset.sum_eq_single j₀]
  · simp
  · exact fun j _ hjne ↦ Finsupp.single_eq_of_ne fun heq ↦
      hjne (Prod.mk.inj (Subtype.ext_iff.mp (hv heq.symm))).2
  · exact fun habs ↦ absurd (Finset.mem_univ j₀) habs

private lemma permMonomial_apply_le_one (hv : Injective v) (σ : Equiv.Perm Idx)
    (hσ : ∀ j : Idx, P (σ j) j) (w : Var) : permMonomial v σ hσ w ≤ 1 := by
  classical
  by_cases hw : ∃ j : Idx, v ⟨(σ j, j), hσ j⟩ = w
  · obtain ⟨j₀, rfl⟩ := hw; exact (permMonomial_apply_self hv σ hσ j₀).le
  · push Not at hw
    rw [permMonomial_apply, Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne (hw j).symm]
    exact Nat.zero_le 1

private lemma exists_col_of_permMonomial_pos {σ : Equiv.Perm Idx} {hσ : ∀ j : Idx, P (σ j) j}
    {w : Var} (hpos : 0 < permMonomial v σ hσ w) : ∃ j : Idx, v ⟨(σ j, j), hσ j⟩ = w := by
  classical by_contra hall; push Not at hall
  refine (ne_of_gt hpos) ?_
  rw [permMonomial_apply]; exact Finset.sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne (hall j).symm

private lemma permMonomial_injective (hv : Injective v) {σ₁ σ₂ : Equiv.Perm Idx}
    {hσ₁ : ∀ j, P (σ₁ j) j} {hσ₂ : ∀ j, P (σ₂ j) j}
    (heq : permMonomial v σ₁ hσ₁ = permMonomial v σ₂ hσ₂) : σ₁ = σ₂ := by
  ext j; obtain ⟨k, hk⟩ := exists_col_of_permMonomial_pos
    ((heq ▸ permMonomial_apply_self hv σ₁ hσ₁ j) ▸ Nat.zero_lt_one)
  have hpair := Prod.mk.inj (Subtype.ext_iff.mp (hv hk))
  have hkj : k = j := hpair.2; subst hkj; exact hpair.1.symm

end MonomialHelpers

section MonomialCalculus
variable {R Idx Var : Type*} [CommRing R] [Fintype Idx] [DecidableEq Idx]
  {P : Idx → Idx → Prop} {v : PatternEntryVar P → Var}

private lemma leibniz_term_formalPatternMatrix [DecidableRel P] (σ : Equiv.Perm Idx) :
    ((Equiv.Perm.sign σ : ℤ) : MvPolynomial Var R) *
        (∏ j : Idx, formalPatternMatrix R P v (σ j) j) =
      if hσ : ∀ j : Idx, P (σ j) j then
        MvPolynomial.monomial (permMonomial v σ hσ) ((Equiv.Perm.sign σ : ℤ) : R) else 0 := by
  split_ifs with hσ
  · have hprod : (∏ j : Idx, formalPatternMatrix R P v (σ j) j) =
        ∏ j : Idx, (MvPolynomial.X (v ⟨(σ j, j), hσ j⟩) : MvPolynomial Var R) :=
      Finset.prod_congr rfl fun j _ ↦ formalPatternMatrix_apply_pos R P v (hσ j)
    have hcast : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial Var R) =
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : R) := by simp
    rw [hprod, hcast, permMonomial, MvPolynomial.monomial_sum_index]; rfl
  · push Not at hσ; obtain ⟨j₀, hj₀⟩ := hσ
    have h0 : (∏ j : Idx, formalPatternMatrix R P v (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j₀) (formalPatternMatrix_apply_neg R P v hj₀)
    rw [h0, mul_zero]

private lemma exists_perm_of_mem_support_det {m : Var →₀ ℕ}
    (hm : m ∈ (formalPatternMatrix R P v).det.support) :
    ∃ (σ : Equiv.Perm Idx) (hσ : ∀ j : Idx, P (σ j) j), m = permMonomial v σ hσ := by
  classical
  have hne : (formalPatternMatrix R P v).det.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  rw [Matrix.det_apply'] at hne; simp_rw [leibniz_term_formalPatternMatrix] at hne
  rw [MvPolynomial.coeff_sum] at hne; obtain ⟨σ, _, hσ_ne⟩ := exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hσ_ne with hσ
  · rw [MvPolynomial.coeff_monomial] at hσ_ne
    split_ifs at hσ_ne with heq
    · exact ⟨σ, hσ, heq⟩
    · simp at hσ_ne
  · simp at hσ_ne

private lemma coeff_det_permMonomial (hv : Injective v) (σ₀ : Equiv.Perm Idx)
    (hσ₀ : ∀ j : Idx, P (σ₀ j) j) :
    (formalPatternMatrix R P v).det.coeff (permMonomial v σ₀ hσ₀) =
      ((Equiv.Perm.sign σ₀ : ℤ) : R) := by
  classical
  rw [Matrix.det_apply']; simp_rw [leibniz_term_formalPatternMatrix]
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single σ₀]
  · split_ifs; simp
  · intro σ _ hne; split_ifs with hσ
    · rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      exact fun heq ↦ absurd (permMonomial_injective hv heq.symm) hne
    · simp
  · exact fun habs ↦ absurd (Finset.mem_univ σ₀) habs

/-- **Multilinearity of formal pattern determinants**: when `v` is injective on active entries,
every variable `w : Var` has degree at most `1` in `(formalPatternMatrix R P v).det`. -/
theorem degreeOf_det_formalPatternMatrix_le_one (hv : Injective v) (w : Var) :
    (formalPatternMatrix R P v).det.degreeOf w ≤ 1 := by
  rw [MvPolynomial.degreeOf_le_iff]; intro m hm
  obtain ⟨σ, hσ, rfl⟩ := exists_perm_of_mem_support_det hm
  exact permMonomial_apply_le_one hv σ hσ w

/-- Variables outside `Set.range v` have degree `0` in `(formalPatternMatrix R P v).det`. -/
theorem degreeOf_det_formalPatternMatrix_eq_zero_of_notMem_range {w : Var}
    (hw : w ∉ Set.range v) : (formalPatternMatrix R P v).det.degreeOf w = 0 := by
  refine Nat.eq_zero_of_le_zero (MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_)
  obtain ⟨σ, hσ, rfl⟩ := exists_perm_of_mem_support_det hm
  refine Nat.le_zero.mpr ?_; by_contra hpos
  obtain ⟨j, hj⟩ := exists_col_of_permMonomial_pos (Nat.pos_of_ne_zero hpos)
  exact hw ⟨⟨(σ j, j), hσ j⟩, hj⟩

/-- Every active entry `e : PatternEntryVar P` of a fully indecomposable pattern witnesses a
monomial in `(formalPatternMatrix R P v).det` with coefficient `±1` and `v e`-degree `1`. -/
theorem IsFullyIndecomposable.exists_coeff_det_formalPatternMatrix_eq_one_or_neg_one
    (hP : IsFullyIndecomposable P) (hv : Injective v) (e : PatternEntryVar P) :
    ∃ m : Var →₀ ℕ, m (v e) = 1 ∧
      ((formalPatternMatrix R P v).det.coeff m = 1 ∨
        (formalPatternMatrix R P v).det.coeff m = -1) := by
  obtain ⟨τ, hτe, hτ⟩ := hP.exists_perm_apply_eq e.property
  let σ : Equiv.Perm Idx := τ.symm
  have hσ : ∀ j : Idx, P (σ j) j := fun j ↦ by simpa [σ] using hτ (τ.symm j)
  have hσ_e : ⟨(σ e.val.2, e.val.2), hσ e.val.2⟩ = e :=
    Subtype.ext (Prod.ext (τ.symm_apply_apply e.val.1 ▸ congrArg τ.symm hτe.symm) rfl)
  refine ⟨permMonomial v σ hσ, hσ_e ▸ permMonomial_apply_self hv σ hσ e.val.2, ?_⟩
  rw [coeff_det_permMonomial hv σ hσ]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

/-- Over a nontrivial commutative ring, `(formalPatternMatrix R P v).det ≠ 0` when `P` is fully
indecomposable and `v` is injective. -/
theorem IsFullyIndecomposable.det_formalPatternMatrix_ne_zero [Nontrivial R]
    (hP : IsFullyIndecomposable P) (hv : Injective v) :
    (formalPatternMatrix R P v).det ≠ 0 := by
  obtain ⟨τ, hτ⟩ := hP.exists_perm; let i₀ : Idx := hP.nonempty.some
  obtain ⟨m, -, hm⟩ := hP.exists_coeff_det_formalPatternMatrix_eq_one_or_neg_one (R := R) hv
    ⟨(i₀, τ i₀), hτ i₀⟩
  intro h0; rcases hm with h1 | hneg1 <;> rw [h0] at * <;> simp at *

/-- Over a nontrivial commutative ring, every active variable `v e` has degree `1` in
`(formalPatternMatrix R P v).det` when `P` is fully indecomposable. -/
theorem IsFullyIndecomposable.degreeOf_det_formalPatternMatrix_eq_one [Nontrivial R]
    (hP : IsFullyIndecomposable P) (hv : Injective v) (e : PatternEntryVar P) :
    (formalPatternMatrix R P v).det.degreeOf (v e) = 1 := by
  refine le_antisymm (degreeOf_det_formalPatternMatrix_le_one hv (v e)) ?_
  obtain ⟨m, hm1, hcoeff⟩ :=
    hP.exists_coeff_det_formalPatternMatrix_eq_one_or_neg_one (R := R) hv e
  have hmem : m ∈ (formalPatternMatrix R P v).det.support :=
    MvPolynomial.mem_support_iff.mpr (hcoeff.elim (fun h ↦ h ▸ one_ne_zero)
      fun h ↦ h ▸ neg_ne_zero.mpr one_ne_zero)
  rw [MvPolynomial.degreeOf_eq_sup, ← hm1]
  exact Finset.le_sup (f := fun d : Var →₀ ℕ ↦ d (v e)) hmem

/-- Over a nontrivial commutative ring, `(formalPatternMatrix R P v).det.vars` equals
`Finset.univ.image v` when `P` is fully indecomposable. -/
theorem IsFullyIndecomposable.vars_det_formalPatternMatrix [Nontrivial R] [DecidableEq Var]
    [Fintype (PatternEntryVar P)] (hP : IsFullyIndecomposable P) (hv : Injective v) :
    (formalPatternMatrix R P v).det.vars = Finset.univ.image v := by
  ext w; rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, Finset.mem_image]
  refine ⟨fun hdeg ↦ ?_, ?_⟩
  · by_contra hnot
    exact hdeg (degreeOf_det_formalPatternMatrix_eq_zero_of_notMem_range
      fun ⟨e, hw⟩ ↦ hnot ⟨e, Finset.mem_univ e, hw⟩)
  · rintro ⟨e, -, rfl⟩; rw [hP.degreeOf_det_formalPatternMatrix_eq_one hv e]; exact one_ne_zero

/-- Over an integral domain `R`, `(formalPatternMatrix R P v).det` is not a unit when `P` is fully
indecomposable and `v` is injective. -/
theorem IsFullyIndecomposable.not_isUnit_det_formalPatternMatrix [IsDomain R]
    (hP : IsFullyIndecomposable P) (hv : Injective v) :
    ¬ IsUnit (formalPatternMatrix R P v).det := by
  obtain ⟨τ, hτ⟩ := hP.exists_perm; let i₀ : Idx := hP.nonempty.some
  let e₀ : PatternEntryVar P := ⟨(i₀, τ i₀), hτ i₀⟩
  rintro ⟨u, hu⟩
  have hdeg := congrArg (MvPolynomial.degreeOf (v e₀))
    (show (formalPatternMatrix R P v).det * ↑u⁻¹ = 1 from hu ▸ Units.mul_inv u)
  rw [MvPolynomial.degreeOf_mul_eq (hP.det_formalPatternMatrix_ne_zero hv) (Units.ne_zero u⁻¹),
    hP.degreeOf_det_formalPatternMatrix_eq_one hv e₀, MvPolynomial.degreeOf_one] at hdeg
  omega

private lemma isUnit_right_of_det_eq_mul_of_mem_vars [IsDomain R]
    (hP : IsFullyIndecomposable P) (hv : Injective v)
    {f g : MvPolynomial Var R} (hfg : (formalPatternMatrix R P v).det = f * g)
    {e₀ : PatternEntryVar P} (he₀ : v e₀ ∈ f.vars) : IsUnit g := by
  classical
  let : Fintype (PatternEntryVar P) := Subtype.fintype _
  have hd_ne : (formalPatternMatrix R P v).det ≠ 0 := hP.det_formalPatternMatrix_ne_zero hv
  have hf_ne : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hd_ne)
  have hg_ne : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hd_ne)
  have hdisj : Disjoint f.vars g.vars := Finset.disjoint_left.mpr fun w hwf hwg ↦ by
    have h1 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hwf
    have h2 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hwg
    have hle : f.degreeOf w + g.degreeOf w ≤ 1 := by
      rw [← MvPolynomial.degreeOf_mul_eq hf_ne hg_ne, ← hfg]
      exact degreeOf_det_formalPatternMatrix_le_one hv w
    omega
  have hvars_union : f.vars ∪ g.vars = Finset.univ.image v := by
    rw [← MvPolynomial.vars_mul_of_disjoint_vars hdisj hf_ne hg_ne, ← hfg]
    exact hP.vars_det_formalPatternMatrix hv
  have hstep_f : ∀ e₁ e₂ : PatternEntryVar P,
      supportEntryBipartite P e₁.val e₂.val → v e₁ ∈ f.vars → v e₂ ∈ f.vars :=
          fun e₁ e₂ hbip hv₁ ↦ by
    rcases Finset.mem_union.mp
      (hvars_union ▸ Finset.mem_image_of_mem v (Finset.mem_univ e₂)) with hv₂f | hv₂g
    · exact hv₂f
    · exfalso
      by_cases heq : e₁ = e₂
      · exact Finset.disjoint_left.mp hdisj hv₁ (heq ▸ hv₂g)
      · obtain ⟨m₁, hm₁, hm₁e⟩ := (MvPolynomial.mem_vars_iff_mem_support (v e₁)).mp hv₁
        obtain ⟨m₂, hm₂, hm₂e⟩ := (MvPolynomial.mem_vars_iff_mem_support (v e₂)).mp hv₂g
        have hsum_mem : m₁ + m₂ ∈ (formalPatternMatrix R P v).det.support := by
          rw [hfg, MvPolynomial.support_mul_of_disjoint_vars hdisj]
          exact Finset.add_mem_add hm₁ hm₂
        obtain ⟨σ, hσ, hm_eq⟩ := exists_perm_of_mem_support_det hsum_mem
        have hpos1 : 0 < permMonomial v σ hσ (v e₁) := by
          rw [← hm_eq, add_apply]
          exact Nat.pos_of_ne_zero fun h ↦
            Finsupp.mem_support_iff.mp hm₁e (Nat.eq_zero_of_add_eq_zero_right h)
        have hpos2 : 0 < permMonomial v σ hσ (v e₂) := by
          rw [← hm_eq, add_apply]
          exact Nat.pos_of_ne_zero fun h ↦
            Finsupp.mem_support_iff.mp hm₂e (Nat.eq_zero_of_add_eq_zero_left h)
        obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ :=
          exists_col_of_permMonomial_pos hpos1, exists_col_of_permMonomial_pos hpos2
        have hp₁ : (σ j₁, j₁) = e₁.val := Subtype.ext_iff.mp (hv hj₁)
        have hp₂ : (σ j₂, j₂) = e₂.val := Subtype.ext_iff.mp (hv hj₂)
        have hj_eq : j₁ = j₂ := hbip.2.2.elim
          (fun hr ↦ σ.injective ((congrArg Prod.fst hp₁).trans
            (hr.trans (congrArg Prod.fst hp₂).symm)))
          fun hc ↦ (congrArg Prod.snd hp₁).trans (hc.trans (congrArg Prod.snd hp₂).symm)
        exact heq (Subtype.ext (hp₁.symm.trans (hj_eq ▸ hp₂)))
  have hall_f : ∀ y : Idx × Idx, ReflTransGen (supportEntryBipartite P) e₀.val y →
      ∀ hy : P y.1 y.2, v ⟨y, hy⟩ ∈ f.vars := fun y hrel ↦ by
    induction hrel with
    | refl => exact fun _ ↦ he₀
    | @tail z w _ hzw ih => exact fun hw ↦ hstep_f ⟨z, hzw.1⟩ ⟨w, hw⟩ hzw (ih hzw.1)
  have hg_empty : g.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hwg ↦ by
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (hvars_union ▸ Finset.mem_union_right _ hwg)
    exact Finset.disjoint_left.mp hdisj (hall_f e.val
        (hP.reflTransGen_supportEntry e₀.property e.property) e.property) hwg
  have hgC : g = MvPolynomial.C (g.coeff 0) := MvPolynomial.vars_eq_empty_iff_eq_C.mp hg_empty
  obtain ⟨m, -, hcoeff⟩ :=
    hP.exists_coeff_det_formalPatternMatrix_eq_one_or_neg_one (R := R) hv e₀
  have hunit_m : IsUnit ((formalPatternMatrix R P v).det.coeff m) :=
    hcoeff.elim (fun h ↦ h ▸ isUnit_one) fun h ↦ h ▸ isUnit_one.neg
  rw [hfg, hgC, mul_comm f, MvPolynomial.coeff_C_mul] at hunit_m
  exact hgC ▸ MvPolynomial.C.isUnit_map (isUnit_of_mul_isUnit_left hunit_m)

/-- **Determinant irreducibility for fully indecomposable patterns**: over any integral domain `R`,
if `P : Idx → Idx → Prop` is fully indecomposable and `v : PatternEntryVar P → Var` is injective,
then `(formalPatternMatrix R P v).det` is irreducible in `MvPolynomial Var R`. -/
theorem irreducible_det_formalPatternMatrix [IsDomain R] (hP : IsFullyIndecomposable P)
    (hv : Injective v) : Irreducible (formalPatternMatrix R P v).det := by
  classical
  let : Fintype (PatternEntryVar P) := Subtype.fintype _
  refine irreducible_iff.mpr ⟨hP.not_isUnit_det_formalPatternMatrix hv, fun f g hfg ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := hP.exists_perm; let i₀ : Idx := hP.nonempty.some
  let e₀ : PatternEntryVar P := ⟨(i₀, τ i₀), hτ i₀⟩
  have hmem : v e₀ ∈ (f * g).vars := by
    rw [← hfg, hP.vars_det_formalPatternMatrix hv]
    exact Finset.mem_image_of_mem v (Finset.mem_univ e₀)
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul f g hmem) with hvf | hvg
  · exact .inr (isUnit_right_of_det_eq_mul_of_mem_vars hP hv hfg hvf)
  · exact .inl (isUnit_right_of_det_eq_mul_of_mem_vars hP hv ((mul_comm g f) ▸ hfg) hvg)

end MonomialCalculus

/-- Predicate-based form of `Dynamics.irreducible_det_formalPatternMatrix`. -/
theorem irreducible_det_of_isFullyIndecomposable {R Idx Var : Type*}
    [CommRing R] [IsDomain R] [Fintype Idx] [DecidableEq Idx]
    {P : Idx → Idx → Prop} {v : PatternEntryVar P → Var} {M : Matrix Idx Idx (MvPolynomial Var R)}
    (hP : IsFullyIndecomposable P) (hv : Injective v)
    (hpos : ∀ i j (h : P i j), M i j = MvPolynomial.X (v ⟨(i, j), h⟩))
    (hneg : ∀ i j, ¬ P i j → M i j = 0) : Irreducible M.det := by
  rw [eq_formalPatternMatrix hpos hneg]; exact irreducible_det_formalPatternMatrix hP hv

/-- Submatrix determinant irreducibility for `(formalJacobian G).map (MvPolynomial.map ...)` over
any integral domain `R` along injective embeddings `f, g` with fully indecomposable subpattern. -/
theorem irreducible_det_submatrix_formalJacobian_map (R : Type*) [CommRing R] [IsDomain R]
    {V Idx : Type*} [Fintype Idx] [DecidableEq V] [DecidableEq Idx] (G : Digraph V) {f g : Idx → V}
    (hf : Injective f) (hg : Injective g)
    (hFI : IsFullyIndecomposable (fun i j : Idx ↦ f i = g j ∨ G.Adj (g j) (f i))) :
    Irreducible
      ((((formalJacobian G).map (MvPolynomial.map (Int.castRingHom R))).submatrix f g).det) := by
  let P : Idx → Idx → Prop := fun i j ↦ f i = g j ∨ G.Adj (g j) (f i)
  let v : PatternEntryVar P → FormalEntryVar G := fun e ↦ ⟨(f e.val.1, g e.val.2), e.property⟩
  have hv : Injective v := fun _ _ h ↦
    let hp := Prod.mk.inj (Subtype.ext_iff.mp h); Subtype.ext (Prod.ext (hf hp.1) (hg hp.2))
  exact irreducible_det_of_isFullyIndecomposable hFI hv
    (fun _ _ h ↦ by simp [formalJacobian_apply_pos G h, v])
    (fun _ _ h ↦ by simp [formalJacobian_apply_neg G h])

/-- Integer specialization of `Dynamics.irreducible_det_submatrix_formalJacobian_map`. -/
theorem irreducible_det_submatrix_formalJacobian {V Idx : Type*}
    [Fintype Idx] [DecidableEq V] [DecidableEq Idx] (G : Digraph V) {f g : Idx → V}
    (hf : Injective f) (hg : Injective g)
    (hFI : IsFullyIndecomposable (fun i j : Idx ↦ f i = g j ∨ G.Adj (g j) (f i))) :
    Irreducible (((formalJacobian G).submatrix f g).det) := by
  have hmap : (formalJacobian G).map (MvPolynomial.map (Int.castRingHom ℤ)) = formalJacobian G := by
    ext i j; simp [Int.castRingHom_int, MvPolynomial.map_id]
  simpa only [hmap] using irreducible_det_submatrix_formalJacobian_map ℤ G hf hg hFI

end PatternDeterminantIrreducibility

/-! ### Section 3: Combinatorial Graph Criteria for Full Indecomposability -/

section GraphCriteria

private lemma exists_adj_out_of_reflTransGen {W : Type*} {D : Digraph W} {S : Finset W} {x y : W}
    (hwalk : ReflTransGen D.Adj x y) (hx : x ∉ S) (hy : y ∈ S) :
    ∃ j ∉ S, ∃ i ∈ S, D.Adj j i := by
  classical
  induction hwalk with
  | refl => exact absurd hy hx
  | @tail u z _ huz ih => exact if hu : u ∈ S then ih hu else ⟨u, hu, z, hy, huz⟩

/-- **Strongly connected Jacobian pattern criterion**: on any finite nonempty strongly connected
digraph `D : Digraph W`, `P i j := i = j ∨ D.Adj j i` is fully indecomposable. -/
theorem isFullyIndecomposable_of_stronglyConnected {W : Type*} [Finite W] [Nonempty W]
    {D : Digraph W} (hSC : D.IsStronglyConnected) :
    IsFullyIndecomposable (fun i j : W ↦ i = j ∨ D.Adj j i) := by
  cases nonempty_fintype W; classical
  refine isFullyIndecomposable_fintype_iff.mpr
    ⟨‹Nonempty W›, fun _ i ↦ .inl rfl, fun _ S T hS hT hsum ↦ ?_⟩
  by_cases hinter : (S ∩ T).Nonempty
  · obtain ⟨i, hi⟩ := hinter
    exact ⟨i, (Finset.mem_inter.mp hi).1, i, (Finset.mem_inter.mp hi).2, .inl rfl⟩
  · have hdisj : Disjoint S T :=
      disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hinter)
    have hunion := Finset.eq_univ_of_card (S ∪ T) ((Finset.card_union_of_disjoint hdisj).trans hsum)
    obtain ⟨⟨x, hxT⟩, ⟨y, hyS⟩⟩ := hT, hS
    obtain ⟨j, hj_not_S, i, hiS, hadj⟩ :=
      exists_adj_out_of_reflTransGen (hSC x y) (Finset.disjoint_right.mp hdisj hxT) hyS
    exact ⟨i, hiS, j, (Finset.mem_union.mp (hunion ▸ Finset.mem_univ j)).resolve_left hj_not_S,
      .inr hadj⟩

/-- `(formalJacobian G).det` is irreducible for any finite nonempty strongly connected `G`. -/
theorem irreducible_det_formalJacobian_of_stronglyConnected {V : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] {G : Digraph V} (hSC : G.IsStronglyConnected) :
    Irreducible (formalJacobian G).det := by
  simpa using irreducible_det_submatrix_formalJacobian G injective_id injective_id
    (isFullyIndecomposable_of_stronglyConnected hSC)

/-- Principal formal Jacobian determinant irreducibility on a strongly connected `G.induce S`. -/
theorem irreducible_det_formalJacobian_induce_of_stronglyConnected {V : Type*} [DecidableEq V]
    (G : Digraph V) {S : Set V} [Fintype S] [Nonempty S] (hSC : (G.induce S).IsStronglyConnected) :
    Irreducible (((formalJacobian G).submatrix (Subtype.val : S → V) Subtype.val).det) := by
  classical
  exact irreducible_det_submatrix_formalJacobian G Subtype.val_injective Subtype.val_injective
    ((isFullyIndecomposable_of_stronglyConnected hSC).mono fun _ _ h ↦
      h.imp (congrArg Subtype.val) Digraph.induce_adj.mp)

private lemma reflTransGen_induce_ne_of_chain {W : Type*} {D : Digraph W} {z : W} {L : List W}
    (hch : L.IsChain D.Adj) (hne : ∀ w ∈ L, w ≠ z) {u v : W}
    (hu : L.head? = some u) (hv : L.getLast? = some v) :
    ReflTransGen (D.induce {w : W | w ≠ z}).Adj
      ⟨u, hne u (List.mem_of_head? hu)⟩ ⟨v, hne v (List.mem_of_getLast? hv)⟩ := by
  induction L generalizing u with
  | nil => simp at hu
  | cons x t ih =>
    cases Option.some.inj hu; cases t with
    | nil => cases Option.some.inj hv; exact .refl
    | cons y rest =>
      rw [List.isChain_cons_cons] at hch
      exact ReflTransGen.head (Digraph.induce_adj.mpr hch.1)
        (ih hch.2 (fun w hw ↦ hne w (List.mem_cons_of_mem x hw)) rfl hv)

/-- Any directed path `P` from `u` to `v` avoiding `z` gives reachability in `D.induce {w ≠ z}`. -/
theorem isDownstream_induce_ne_of_isDirectedPathFromTo {W : Type*} {D : Digraph W}
    {P : List W} {u v z : W} (hP : D.IsDirectedPathFromTo P u v) (hne : ∀ w ∈ P, w ≠ z) :
    IsDownstream (D.induce {w : W | w ≠ z})
      ⟨u, hne u (List.mem_of_head? hP.2.1)⟩ ⟨v, hne v (List.mem_of_getLast? hP.2.2)⟩ :=
  reflTransGen_induce_ne_of_chain hP.1.isChain hne hP.2.1 hP.2.2

private lemma not_reflTransGen_induce_ne_of_cut {W : Type*} {D : Digraph W}
    {A B : Finset W} {z : W} (hdisj : Disjoint A B)
    (hcover : ∀ w : W, w ≠ z → w ∉ B → w ∈ A) (hno_edge : ∀ b ∈ B, ∀ a ∈ A, ¬ D.Adj b a)
    {u v : {w : W // w ≠ z}} (hu : u.val ∈ B) (hv : v.val ∈ A) :
    ¬ ReflTransGen (D.induce {w : W | w ≠ z}).Adj u v := fun hwalk ↦ by
  have hstay : ∀ x : {w : W // w ≠ z},
      ReflTransGen (D.induce {w : W | w ≠ z}).Adj u x → x.val ∈ B := fun x hx ↦ by
    induction hx with
    | refl => exact hu
    | @tail p q _ hpq ih =>
      exact by_cases (fun hqB : q.val ∈ B ↦ hqB) fun hqB ↦
        False.elim (hno_edge p.val ih q.val (hcover q.val q.property hqB)
            (Digraph.induce_adj.mp hpq))
  exact Finset.disjoint_left.mp hdisj hv (hstay v hwalk)

/-- **Input-output structural cut criterion for full indecomposability**: if `ρ₁ ≠ ρ₂`,
`IsDownstream D ρ₁ ρ₂`, every `w ≠ ρ₁` reaches `ρ₂` in `D \ {ρ₁}`, `ρ₁` reaches every `w ≠ ρ₂` in
`D \ {ρ₂}`, and `(D, ρ₁, ρ₂)` has no internal super-simple node, then for every bijection `e`,
`i j ↦ i.1 = (e j).1 ∨ D.Adj (e j).1 i.1` is fully indecomposable. -/
theorem isFullyIndecomposable_io_of_no_internal_superSimple {W : Type*} [Finite W]
    {D : Digraph W} {ρ₁ ρ₂ : W} (hρ : ρ₁ ≠ ρ₂) (hdown : IsDownstream D ρ₁ ρ₂)
    (hToOut : ∀ w : W, (hw : w ≠ ρ₁) →
      IsDownstream (D.induce {x : W | x ≠ ρ₁}) ⟨w, hw⟩ ⟨ρ₂, hρ.symm⟩)
    (hFromIn : ∀ w : W, (hw : w ≠ ρ₂) →
      IsDownstream (D.induce {x : W | x ≠ ρ₂}) ⟨ρ₁, hρ⟩ ⟨w, hw⟩)
    (hNoInternal : ∀ z : W, IsSuperSimpleNode D ρ₁ ρ₂ z → z = ρ₁ ∨ z = ρ₂)
    (e : {w : W // w ≠ ρ₁} ≃ {w : W // w ≠ ρ₂}) :
    IsFullyIndecomposable (fun i j : {w : W // w ≠ ρ₁} ↦ i.val = (e j).val ∨
        D.Adj (e j).val i.val) := by
  cases nonempty_fintype W; classical
  have hcard_R : Fintype.card {w : W // w ≠ ρ₁} + 1 = Fintype.card W := by
    rw [Fintype.card_of_subtype (Finset.univ.erase ρ₁) fun w ↦ by simp]
    simpa using Finset.card_erase_add_one (Finset.mem_univ ρ₁)
  refine isFullyIndecomposable_fintype_iff.mpr
    ⟨⟨⟨ρ₂, hρ.symm⟩⟩, fun hc1 r ↦ ?_, fun _ S T hS hT hsum ↦ ?_⟩
  · have huniv2 : (Finset.univ : Finset W) = {ρ₁, ρ₂} :=
      (Finset.eq_univ_of_card {ρ₁, ρ₂} ((Finset.card_pair hρ).trans (by omega))).symm
    have hmem2 : ∀ x : W, x = ρ₁ ∨ x = ρ₂ := fun x ↦ by
      have hx : x ∈ (Finset.univ : Finset W) := Finset.mem_univ x; rw [huniv2] at hx; simpa using hx
    right; rw [(hmem2 r.val).resolve_left r.property, (hmem2 (e r).val).resolve_right
        (e r).property]
    by_contra hnadj
    have hstay : ∀ x : W, ReflTransGen D.Adj ρ₁ x → x = ρ₁ := fun x hx ↦ by
      induction hx with
      | refl => rfl
      | @tail p q _ hpq ih => subst ih; exact (hmem2 q).elim id fun hq2 ↦ absurd (hq2 ▸ hpq) hnadj
    exact hρ (hstay ρ₂ hdown).symm
  · by_contra hzero; push Not at hzero
    let A : Finset W := S.map ⟨Subtype.val, Subtype.val_injective⟩
    let B : Finset W := (T.map e.toEmbedding).map ⟨Subtype.val, Subtype.val_injective⟩
    have hρ₁_not_A : ρ₁ ∉ A := fun hm ↦ let ⟨r, _, hr⟩ := Finset.mem_map.mp hm; r.property hr
    have hρ₂_not_B : ρ₂ ∉ B := fun hm ↦ let ⟨c, _, hce⟩ := Finset.mem_map.mp hm; c.property hce
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun w hwA hwB ↦ by
      obtain ⟨r, hrS, rfl⟩ := Finset.mem_map.mp hwA
      obtain ⟨c, hcT, hce⟩ := Finset.mem_map.mp hwB; obtain ⟨t, htT, rfl⟩ := Finset.mem_map.mp hcT
      exact (hzero r hrS t htT).1 hce.symm
    have hno_edge : ∀ b ∈ B, ∀ a ∈ A, ¬ D.Adj b a := fun b hbB a haA hadj ↦ by
      obtain ⟨r, hrS, rfl⟩ := Finset.mem_map.mp haA
      obtain ⟨c, hcT, rfl⟩ := Finset.mem_map.mp hbB; obtain ⟨t, htT, rfl⟩ := Finset.mem_map.mp hcT
      exact (hzero r hrS t htT).2 hadj
    have hAB_card : (A ∪ B).card + 1 = Fintype.card W := by
      rw [Finset.card_union_of_disjoint hdisj]
      have hAc : A.card = S.card := Finset.card_map _
      have hBc : B.card = T.card := (Finset.card_map _).trans (Finset.card_map _)
      omega
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp
      (show (A ∪ B)ᶜ.card = 1 by have := Finset.card_add_card_compl (A ∪ B); omega)
    have hz_not_AB : z ∉ A ∪ B := Finset.mem_compl.mp (hz_eq ▸ Finset.mem_singleton_self z)
    have hcover : ∀ w : W, w ≠ z → w ∉ B → w ∈ A := fun w hwz hwB ↦
      (Finset.mem_union.mp (by_contra fun hnot ↦
        hwz (Finset.mem_singleton.mp (hz_eq ▸ Finset.mem_compl.mpr hnot)))).resolve_right hwB
    by_cases hz1 : z = ρ₁
    · subst hz1; obtain ⟨b, hbB⟩ := hT.map.map
      exact not_reflTransGen_induce_ne_of_cut hdisj hcover hno_edge hbB
        (hcover ρ₂ hρ.symm hρ₂_not_B)
        (hToOut b fun h ↦ hz_not_AB (Finset.mem_union_right A (h ▸ hbB)))
    · by_cases hz2 : z = ρ₂
      · subst hz2; obtain ⟨a, haA⟩ := hS.map
        exact not_reflTransGen_induce_ne_of_cut hdisj hcover hno_edge
          (by_contra fun hn ↦ hρ₁_not_A (hcover ρ₁ hρ hn)) haA
          (hFromIn a fun h ↦ hz_not_AB (Finset.mem_union_left B (h ▸ haA)))
      · have hρ₁_B : ρ₁ ∈ B := by_contra fun hn ↦ hρ₁_not_A (hcover ρ₁ (Ne.symm hz1) hn)
        have hρ₂_A : ρ₂ ∈ A := hcover ρ₂ (Ne.symm hz2) hρ₂_not_B
        have hall_paths : ∀ P : List W, IsIOPath D ρ₁ ρ₂ P → z ∈ P := fun P hP ↦ by
          by_contra hzP
          exact not_reflTransGen_induce_ne_of_cut hdisj hcover hno_edge hρ₁_B hρ₂_A
            (isDownstream_induce_ne_of_isDirectedPathFromTo (z := z) hP.1 fun w hw heq ↦
              hzP (heq ▸ hw))
        obtain ⟨P₀, hP₀⟩ := exists_isIOPath_of_isDownstream hρ hdown
        exact (hNoInternal z ⟨⟨P₀, hP₀, hall_paths P₀ hP₀⟩, hall_paths⟩).elim hz1 hz2

/-- SISO specialization of `Dynamics.isFullyIndecomposable_io_of_no_internal_superSimple`. -/
theorem isFullyIndecomposable_siso_of_no_internal_superSimple {W : Type*} [Finite W] [DecidableEq W]
    {D : Digraph W} {ρ₁ ρ₂ : W} (hρ : ρ₁ ≠ ρ₂) (hdown : IsDownstream D ρ₁ ρ₂)
    (hToOut : ∀ w : W, (hw : w ≠ ρ₁) →
      IsDownstream (D.induce {x : W | x ≠ ρ₁}) ⟨w, hw⟩ ⟨ρ₂, hρ.symm⟩)
    (hFromIn : ∀ w : W, (hw : w ≠ ρ₂) →
      IsDownstream (D.induce {x : W | x ≠ ρ₂}) ⟨ρ₁, hρ⟩ ⟨w, hw⟩)
    (hNoInternal : ∀ z : W, IsSuperSimpleNode D ρ₁ ρ₂ z → z = ρ₁ ∨ z = ρ₂) :
    IsFullyIndecomposable (fun r c : {w : W // w ≠ ρ₁} ↦
      r.val = Equiv.swap ρ₁ ρ₂ c.val ∨ D.Adj (Equiv.swap ρ₁ ρ₂ c.val) r.val) :=
  isFullyIndecomposable_io_of_no_internal_superSimple hρ hdown hToOut hFromIn hNoInternal
    (sisoColEquiv ρ₁ ρ₂).symm

/-- Formal SISO homeostasis determinant irreducibility without internal super-simple nodes. -/
theorem irreducible_det_formalHomeostasisMatrix_of_no_internal_superSimple {V : Type*}
    [Fintype V] [DecidableEq V] {G : Digraph V} {ι o : V}
    (hιo : ι ≠ o) (hdown : IsDownstream G ι o)
    (hToOut : ∀ w : V, (hw : w ≠ ι) → IsDownstream (G.induce {x : V | x ≠ ι}) ⟨w, hw⟩ ⟨o, hιo.symm⟩)
    (hFromIn : ∀ w : V, (hw : w ≠ o) → IsDownstream (G.induce {x : V | x ≠ o}) ⟨ι, hιo⟩ ⟨w, hw⟩)
    (hNoInternal : ∀ z : V, IsSuperSimpleNode G ι o z → z = ι ∨ z = o) :
    Irreducible ((sisoHomeostasisMatrix (formalJacobian G) ι o).det) :=
  irreducible_det_submatrix_formalJacobian G Subtype.val_injective
    ((Equiv.swap ι o).injective.comp Subtype.val_injective)
    (isFullyIndecomposable_siso_of_no_internal_superSimple hιo hdown hToOut hFromIn hNoInternal)

/-- Rectangular block determinant irreducibility on an induced subnetwork `G.induce S`. -/
theorem irreducible_det_formalHomeostasisRect_submatrix_of_no_internal_superSimple
    {V : Type*} [DecidableEq V] (G : Digraph V) {S : Set V} [Fintype S]
    {ρ₁ ρ₂ : S} (hρ : ρ₁ ≠ ρ₂) (hdown : IsDownstream (G.induce S) ρ₁ ρ₂)
    (hToOut : ∀ w : S, (hw : w ≠ ρ₁) →
      IsDownstream ((G.induce S).induce {x : S | x ≠ ρ₁}) ⟨w, hw⟩ ⟨ρ₂, hρ.symm⟩)
    (hFromIn : ∀ w : S, (hw : w ≠ ρ₂) →
      IsDownstream ((G.induce S).induce {x : S | x ≠ ρ₂}) ⟨ρ₁, hρ⟩ ⟨w, hw⟩)
    (hNoInternal : ∀ z : S, IsSuperSimpleNode (G.induce S) ρ₁ ρ₂ z → z = ρ₁ ∨ z = ρ₂)
    (e : {w : S // w ≠ ρ₁} ≃ {w : S // w ≠ ρ₂}) :
    Irreducible (((formalJacobian G).submatrix
      (fun r : {w : S // w ≠ ρ₁} ↦ r.val.val) (fun r : {w : S // w ≠ ρ₁} ↦
          (e r).val.val)).det) := by
  classical
  exact irreducible_det_submatrix_formalJacobian G
    (Subtype.val_injective.comp Subtype.val_injective)
    (Subtype.val_injective.comp (Subtype.val_injective.comp e.injective))
    ((isFullyIndecomposable_io_of_no_internal_superSimple hρ hdown hToOut hFromIn hNoInternal
      e).mono fun _ _ h ↦ h.imp (congrArg Subtype.val) Digraph.induce_adj.mp)

end GraphCriteria

/-! ### Section 4: Canonical `2 × 2` and `3`-Node Benchmarks and Sharpness Witnesses -/

section Witnesses

/-- Generic `2 × 2` symbolic matrix over `MvPolynomial (Fin 2 × Fin 2) ℤ`. -/
noncomputable def completeFormalFin2 : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) ℤ) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

/-- Explicit determinant formula `X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0)`. -/
theorem det_completeFormalFin2 : completeFormalFin2.det =
    MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) := by
  rw [Matrix.det_fin_two]; rfl

/-- The all-active pattern on `Fin 2` is fully indecomposable. -/
theorem isFullyIndecomposable_top_fin2 : IsFullyIndecomposable (fun _ _ : Fin 2 ↦ True) :=
  (isFullyIndecomposable_of_stronglyConnected Digraph.isStronglyConnected_top).mono fun _ _ _ ↦ ⟨⟩

/-- Positive witness: `X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0)` is irreducible over `ℤ`. -/
theorem irreducible_det_completeFormalFin2 :
    Irreducible (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
      MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) : MvPolynomial (Fin 2 × Fin 2) ℤ) := by
  rw [← det_completeFormalFin2]
  exact irreducible_det_of_isFullyIndecomposable isFullyIndecomposable_top_fin2
    Subtype.val_injective (fun _ _ _ ↦ rfl) (fun _ _ h ↦ absurd trivial h)

/-- The `2 × 2` lower-triangular pattern `(i, j) ↦ j ≤ i` on `Fin 2` (omitting `(0, 1)`). -/
def lowerTriangularPatternFin2 (i j : Fin 2) : Prop := j ≤ i

/-- The `2 × 2` lower-triangular symbolic matrix with `0` at `(0, 1)`. -/
noncomputable def lowerTriangularFormalFin2 :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) ℤ) :=
  Matrix.of fun i j ↦ if j ≤ i then MvPolynomial.X (i, j) else 0

/-- Sharpness witness: `lowerTriangularPatternFin2` fails `IsFullyIndecomposable`. -/
theorem not_isFullyIndecomposable_lowerTriangularPatternFin2 :
    ¬ IsFullyIndecomposable lowerTriangularPatternFin2 := by
  rw [isFullyIndecomposable_fintype_iff]; rintro ⟨-, -, h2⟩
  obtain ⟨i, hi, j, hj, hij⟩ := h2 (by decide) {0} {1}
    (Finset.singleton_nonempty 0) (Finset.singleton_nonempty 1) (by decide)
  rw [Finset.mem_singleton.mp hi, Finset.mem_singleton.mp hj, lowerTriangularPatternFin2] at hij
  exact absurd hij (by decide)

/-- `lowerTriangularFormalFin2.det` factors as `X (0, 0) * X (1, 1)`. -/
theorem det_lowerTriangularFormalFin2 :
    lowerTriangularFormalFin2.det = MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) := by
  rw [Matrix.det_fin_two]; have h01 : ¬ ((1 : Fin 2) ≤ 0) := by decide
  simp [lowerTriangularFormalFin2, h01]

private lemma not_isUnit_X_fin2 (p : Fin 2 × Fin 2) :
    ¬ IsUnit (MvPolynomial.X p : MvPolynomial (Fin 2 × Fin 2) ℤ) := by
  rintro ⟨u, hu⟩
  have hdeg := congrArg (MvPolynomial.degreeOf p)
    (show (MvPolynomial.X p : MvPolynomial (Fin 2 × Fin 2) ℤ) * ↑u⁻¹ = 1 from hu ▸ Units.mul_inv u)
  rw [MvPolynomial.degreeOf_mul_eq (MvPolynomial.X_ne_zero p) (Units.ne_zero u⁻¹),
    MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_one] at hdeg
  omega

/-- Sharpness witness: `lowerTriangularFormalFin2.det` is reducible over `ℤ`. -/
theorem not_irreducible_det_lowerTriangularFormalFin2 :
    ¬ Irreducible lowerTriangularFormalFin2.det := by
  rw [det_lowerTriangularFormalFin2]; intro hirr
  exact (hirr.isUnit_or_isUnit rfl).elim (not_isUnit_X_fin2 (0, 0)) (not_isUnit_X_fin2 (1, 1))

/-- Feedforward shortcut-triangle digraph on `Fin 3` with arcs `0 → 1`, `1 → 2`, and `0 → 2`. -/
def shortcutTriangleDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)

/-- Intended-domain SISO witness: on `shortcutTriangleDigraph` from `0` to `2`, the formal
homeostasis determinant is irreducible. -/
theorem irreducible_det_formalHomeostasisMatrix_shortcutTriangle :
    Irreducible ((sisoHomeostasisMatrix (formalJacobian shortcutTriangleDigraph) 0 2).det) := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hadj02 : shortcutTriangleDigraph.Adj 0 2 := .inr (.inr ⟨rfl, rfl⟩)
  refine irreducible_det_formalHomeostasisMatrix_of_no_internal_superSimple h02 (.single hadj02)
    (fun w hw ↦ ?_) (fun w hw ↦ ?_) (fun z hz ↦ ?_)
  · fin_cases w
    · exact absurd rfl hw
    · exact .single (Digraph.induce_adj.mpr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact .refl
  · fin_cases w
    · exact .refl
    · exact .single (Digraph.induce_adj.mpr (.inl ⟨rfl, rfl⟩))
    · exact absurd rfl hw
  · fin_cases z
    · exact .inl rfl
    · have hpath : IsIOPath shortcutTriangleDigraph 0 2 [0, 2] :=
        ⟨⟨⟨by simp, by decide, List.isChain_cons_cons.mpr ⟨hadj02, List.isChain_singleton 2⟩⟩,
          rfl, rfl⟩, by decide⟩
      exact False.elim (by simpa using hz.2 [0, 2] hpath)
    · exact .inr rfl

end Witnesses

end Dynamics
