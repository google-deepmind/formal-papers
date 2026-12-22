module

public import PaperLib.Optimization.Control.PositiveSystem.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Hankel Matrices, Bounded Hankel Operators, and Kronecker's Realization Theorem

Infinite and truncated Hankel matrices, bounded
$\ell^\infty(\mathbb{N}) \to \ell^\infty(\mathbb{N})$ Hankel operators on $\ell^1(\mathbb{N})$
symbols, controllability and observability bridges for discrete-time SISO linear systems, and
Kronecker's minimal realization theorem:

1. **Hankel matrices, ranks, and column-space characterization**: infinite and finite-truncation
   Hankel matrices `PositiveSystem.hankelMatrix`, `PositiveSystem.truncHankelMatrix`, shifted Hankel
   matrices `PositiveSystem.shiftedHankelMatrix`, `PositiveSystem.truncShiftedHankelMatrix`, Hankel
   and shifted Hankel ranks `PositiveSystem.hankelRank`, `PositiveSystem.shiftedHankelRank`, finite
   Hankel rank `PositiveSystem.HasFiniteHankelRank`, uniform truncation rank boundedness
   `PositiveSystem.hasFiniteHankelRank_iff_bddAbove`, shift rank inequalities
   `PositiveSystem.shiftedHankelRank_le_hankelRank` and
   `PositiveSystem.hankelRank_le_shiftedHankelRank_add_one`, shift invariance
   `PositiveSystem.hasFiniteHankelRank_iff_shifted`, `PositiveSystem.hasFiniteHankelRank_shift`,
   `PositiveSystem.hasFiniteHankelRank_add_right`, and finite-dimensional column-span equivalence
   `PositiveSystem.hasFiniteHankelRank_iff_finite_columnSpan`.
2. **Controllability, observability, minimality, and matrix bridges**: SISO controllability
   `PositiveSystem.IsControllable`, observability `PositiveSystem.IsObservable`, minimality
   `PositiveSystem.IsMinimal`, canonical equivalences `PositiveSystem.isControllable_iff_matrix` and
   `PositiveSystem.isObservable_iff_matrix` with `Matrix.IsControllable` and `Matrix.IsObservable`,
   and finite-horizon Cayley–Hamilton criteria `PositiveSystem.isControllable_iff_span_fin` and
   `PositiveSystem.isObservable_iff_forall_lt`.
3. **Kronecker's minimal realization theorem and linear recurrences**: realization rank bound
   `PositiveSystem.shiftedHankelRank_realization_le`, finiteness of realizable impulse responses
   `PositiveSystem.hasFiniteHankelRank_of_realization`, Kronecker's minimal realization existence
   and state-dimension optimality
   `PositiveSystem.exists_minimal_realization_of_hasFiniteHankelRank`, realizability equivalence
   `PositiveSystem.hasFiniteHankelRank_iff_exists_realization`, constant-coefficient linear
   recurrence equivalence `PositiveSystem.hasFiniteHankelRank_iff_exists_recurrence`, and internal
   positivity inclusion `PositiveSystem.IsInternallyPositive.hasFiniteHankelRank`.
4. **Bounded $\ell^\infty(\mathbb{N}) \to \ell^\infty(\mathbb{N})$ Hankel operator**: for
   `g : lp (fun _ : ℕ ↦ ℝ) 1`, the continuous linear Hankel operator `PositiveSystem.hankelCLM g`,
   norm bound `PositiveSystem.norm_hankelCLM_le`, linearity in the symbol $g$, evaluation on basis
   pulses `PositiveSystem.hankelCLM_single`, and operator-range finite-dimensionality equivalence
   `PositiveSystem.hasFiniteHankelRank_iff_finiteDimensional_range_hankelCLM`.

## Main declarations

- `PositiveSystem.hankelMatrix`, `PositiveSystem.truncHankelMatrix`,
  `PositiveSystem.shiftedHankelMatrix`, `PositiveSystem.truncShiftedHankelMatrix`,
  `PositiveSystem.hankelRank`, `PositiveSystem.shiftedHankelRank`,
  `PositiveSystem.HasFiniteHankelRank`, `PositiveSystem.hasFiniteHankelRank_iff_bddAbove`,
  `PositiveSystem.shiftedHankelRank_le_hankelRank`,
  `PositiveSystem.hankelRank_le_shiftedHankelRank_add_one`,
  `PositiveSystem.hasFiniteHankelRank_iff_shifted`,
  `PositiveSystem.hasFiniteHankelRank_shift`,
  `PositiveSystem.hasFiniteHankelRank_add_right`,
  `PositiveSystem.hasFiniteHankelRank_iff_finite_columnSpan`.
- `PositiveSystem.IsControllable`, `PositiveSystem.IsObservable`, `PositiveSystem.IsMinimal`,
  `PositiveSystem.reachableSubmodule_eq_span`, `PositiveSystem.isControllable_iff_matrix`,
  `PositiveSystem.isObservable_iff_matrix`, `PositiveSystem.isControllable_iff_span_fin`,
  `PositiveSystem.isObservable_iff_forall_lt`.
- `PositiveSystem.shiftedHankelRank_realization_le`,
  `PositiveSystem.hasFiniteHankelRank_of_realization`,
  `PositiveSystem.exists_minimal_realization_of_hasFiniteHankelRank`,
  `PositiveSystem.hasFiniteHankelRank_iff_exists_realization`,
  `PositiveSystem.hasFiniteHankelRank_iff_exists_recurrence`,
  `PositiveSystem.IsInternallyPositive.hasFiniteHankelRank`.
- `PositiveSystem.summable_hankel_mul`, `PositiveSystem.hankelCLM`,
  `PositiveSystem.hankelCLM_def`, `PositiveSystem.hankelCLM_apply_coe`,
  `PositiveSystem.norm_hankelCLM_le`, `PositiveSystem.hankelCLM_zero`,
  `PositiveSystem.hankelCLM_add`, `PositiveSystem.hankelCLM_smul`,
  `PositiveSystem.hankelCLM_neg`, `PositiveSystem.hankelCLM_sub`,
  `PositiveSystem.hankelCLM_single`,
  `PositiveSystem.hasFiniteHankelRank_iff_finiteDimensional_range_hankelCLM`.

## References

* Mohammad Khosravi, Roy S. Smith, *Regularized Identification with Internal Positivity
  Side-Information*, arXiv:2111.00407 (2021) (source licensed under CC BY 4.0).
-/

public section

open Matrix
open scoped BigOperators ENNReal

namespace PositiveSystem

/-! ### Hankel Matrices, Ranks, and Finite Hankel Rank -/

/-- Infinite Hankel matrix $\mathcal{H}(g)_{i, j} = g_{i + j}$ of a sequence
$g : \mathbb{N} \to \mathbb{R}$. -/
def hankelMatrix (g : ℕ → ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦ g (i + j)

/-- Definitional equality for `PositiveSystem.hankelMatrix`. -/
theorem hankelMatrix_def (g : ℕ → ℝ) :
    hankelMatrix g = Matrix.of fun i j ↦ g (i + j) := by rfl

@[simp, grind =]
lemma hankelMatrix_apply (g : ℕ → ℝ) (i j : ℕ) :
    hankelMatrix g i j = g (i + j) := by rfl

/-- Finite $(p, q)$-truncation $H_{p, q}(g) = (g_{i + j})_{0 \le i < p,\, 0 \le j < q}$ of the
Hankel matrix of $g : \mathbb{N} \to \mathbb{R}$. -/
def truncHankelMatrix (g : ℕ → ℝ) (p q : ℕ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ g (i.val + j.val)

/-- Definitional equality for `PositiveSystem.truncHankelMatrix`. -/
theorem truncHankelMatrix_def (g : ℕ → ℝ) (p q : ℕ) :
    truncHankelMatrix g p q = Matrix.of fun i j ↦ g (i.val + j.val) := by rfl

@[simp, grind =]
lemma truncHankelMatrix_apply (g : ℕ → ℝ) (p q : ℕ) (i : Fin p) (j : Fin q) :
    truncHankelMatrix g p q i j = g (i.val + j.val) := by rfl

/-- Infinite shifted Hankel matrix $\mathcal{H}_1(g)_{i, j} = g_{i + j + 1}$ of a sequence
$g : \mathbb{N} \to \mathbb{R}$. -/
def shiftedHankelMatrix (g : ℕ → ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun i j ↦ g (i + j + 1)

/-- Definitional equality for `PositiveSystem.shiftedHankelMatrix`. -/
theorem shiftedHankelMatrix_def (g : ℕ → ℝ) :
    shiftedHankelMatrix g = Matrix.of fun i j ↦ g (i + j + 1) := by rfl

@[simp, grind =]
lemma shiftedHankelMatrix_apply (g : ℕ → ℝ) (i j : ℕ) :
    shiftedHankelMatrix g i j = g (i + j + 1) := by rfl

/-- Finite $(p, q)$-truncation $H^{(1)}_{p, q}(g) = (g_{i + j + 1})_{0 \le i < p,\, 0 \le j < q}$
of the shifted Hankel matrix of $g : \mathbb{N} \to \mathbb{R}$. -/
def truncShiftedHankelMatrix (g : ℕ → ℝ) (p q : ℕ) : Matrix (Fin p) (Fin q) ℝ :=
  Matrix.of fun i j ↦ g (i.val + j.val + 1)

/-- Definitional equality for `PositiveSystem.truncShiftedHankelMatrix`. -/
theorem truncShiftedHankelMatrix_def (g : ℕ → ℝ) (p q : ℕ) :
    truncShiftedHankelMatrix g p q = Matrix.of fun i j ↦ g (i.val + j.val + 1) := by rfl

@[simp, grind =]
lemma truncShiftedHankelMatrix_apply (g : ℕ → ℝ) (p q : ℕ) (i : Fin p) (j : Fin q) :
    truncShiftedHankelMatrix g p q i j = g (i.val + j.val + 1) := by rfl

/-- Hankel rank $\mathrm{rank}\,\mathcal{H}(g) = \sup_{p, q \ge 1} \mathrm{rank}\,H_{p, q}(g)$
in $\mathbb{N} \cup \{\infty\}$. -/
noncomputable def hankelRank (g : ℕ → ℝ) : ℕ∞ :=
  ⨆ (p : ℕ) (q : ℕ), ((truncHankelMatrix g (p + 1) (q + 1)).rank : ℕ∞)

/-- Definitional equality for `PositiveSystem.hankelRank`. -/
theorem hankelRank_def (g : ℕ → ℝ) :
    hankelRank g = ⨆ (p : ℕ) (q : ℕ), ((truncHankelMatrix g (p + 1) (q + 1)).rank : ℕ∞) := by rfl

/-- Shifted Hankel rank
$\mathrm{rank}\,\mathcal{H}_1(g) = \sup_{p, q \ge 1} \mathrm{rank}\,H^{(1)}_{p, q}(g)$ in
$\mathbb{N} \cup \{\infty\}$. -/
noncomputable def shiftedHankelRank (g : ℕ → ℝ) : ℕ∞ :=
  ⨆ (p : ℕ) (q : ℕ), ((truncShiftedHankelMatrix g (p + 1) (q + 1)).rank : ℕ∞)

/-- Definitional equality for `PositiveSystem.shiftedHankelRank`. -/
theorem shiftedHankelRank_def (g : ℕ → ℝ) :
    shiftedHankelRank g =
      ⨆ (p : ℕ) (q : ℕ), ((truncShiftedHankelMatrix g (p + 1) (q + 1)).rank : ℕ∞) := by rfl

/-- A sequence $g : \mathbb{N} \to \mathbb{R}$ has *finite Hankel rank* if
$\mathrm{rank}\,\mathcal{H}(g) < \infty$. -/
def HasFiniteHankelRank (g : ℕ → ℝ) : Prop :=
  hankelRank g < ⊤

/-- Definitional equality for `PositiveSystem.HasFiniteHankelRank`. -/
theorem hasFiniteHankelRank_def (g : ℕ → ℝ) :
    HasFiniteHankelRank g = (hankelRank g < ⊤) := by rfl

@[simp, grind =]
lemma hasFiniteHankelRank_iff (g : ℕ → ℝ) :
    HasFiniteHankelRank g ↔ hankelRank g < ⊤ := by rfl

private lemma le_iSup₂_enat (f : ℕ → ℕ → ℕ) (p q : ℕ) :
    (f p q : ℕ∞) ≤ ⨆ (i : ℕ) (j : ℕ), (f i j : ℕ∞) :=
  le_iSup_of_le p (le_iSup (fun j ↦ (f p j : ℕ∞)) q)

/-- A sequence $g : \mathbb{N} \to \mathbb{R}$ has finite Hankel rank if and only if the ranks of
its finite truncations $H_{p+1, q+1}(g)$ are uniformly bounded above. -/
theorem hasFiniteHankelRank_iff_bddAbove (g : ℕ → ℝ) :
    HasFiniteHankelRank g ↔
      BddAbove (Set.range fun pq : ℕ × ℕ ↦ (truncHankelMatrix g (pq.1 + 1) (pq.2 + 1)).rank) := by
  constructor
  · intro hg
    rw [hasFiniteHankelRank_iff, hankelRank_def, lt_top_iff_ne_top] at hg
    obtain ⟨R, hR⟩ := WithTop.ne_top_iff_exists.mp hg
    refine ⟨R, ?_⟩
    rintro _ ⟨⟨p, q⟩, rfl⟩
    have hle : ((truncHankelMatrix g (p + 1) (q + 1)).rank : ℕ∞) ≤ (R : ℕ∞) :=
      (le_iSup₂_enat (fun i j ↦ (truncHankelMatrix g (i + 1) (j + 1)).rank) p q).trans_eq hR.symm
    exact Nat.cast_le.mp hle
  · rintro ⟨R, hR⟩
    rw [hasFiniteHankelRank_iff, hankelRank_def]
    refine lt_of_le_of_lt (iSup₂_le fun p q ↦ ?_) (WithTop.coe_lt_top R)
    exact Nat.cast_le.mpr (hR ⟨(p, q), rfl⟩)

/-- The shifted Hankel rank never exceeds the Hankel rank:
$\mathrm{rank}\,\mathcal{H}_1(g) \le \mathrm{rank}\,\mathcal{H}(g)$. -/
theorem shiftedHankelRank_le_hankelRank (g : ℕ → ℝ) :
    shiftedHankelRank g ≤ hankelRank g := by
  rw [shiftedHankelRank_def, hankelRank_def]
  refine iSup₂_le fun p q ↦ ?_
  have hsub : truncShiftedHankelMatrix g (p + 1) (q + 1) =
      (truncHankelMatrix g (p + 2) (q + 1)).submatrix Fin.succ id := by
    ext i j
    simp [Nat.add_right_comm]
  have hrank : (truncShiftedHankelMatrix g (p + 1) (q + 1)).rank ≤
      (truncHankelMatrix g (p + 2) (q + 1)).rank := by
    rw [hsub]
    exact Matrix.rank_submatrix_le _ _ _
  exact le_trans (Nat.cast_le.mpr hrank)
    (le_iSup₂_enat (fun i j ↦ (truncHankelMatrix g (i + 1) (j + 1)).rank) (p + 1) q)

private lemma rank_le_rank_submatrix_succ_add_one {p n : ℕ}
    (M : Matrix (Fin (p + 1)) (Fin n) ℝ) :
    M.rank ≤ (M.submatrix Fin.succ id).rank + 1 := by
  rw [← M.finrank_span_range_row, ← (M.submatrix Fin.succ id).finrank_span_range_row]
  have hrange : Set.range M.row =
      insert (M.row 0) (Set.range (M.submatrix Fin.succ id).row) := by
    ext v
    simp only [Set.mem_range, Set.mem_insert_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; exact Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i,
      fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩⟩
  rw [hrange, Submodule.span_insert]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (ℝ ∙ M.row 0) (Submodule.span ℝ (Set.range (M.submatrix Fin.succ id).row))
  have h1 : Module.finrank ℝ (ℝ ∙ M.row 0) ≤ 1 :=
    (finrank_span_le_card ({M.row 0} : Set (Fin n → ℝ))).trans_eq (by simp)
  omega

/-- Deleting the top row reduces the Hankel rank by at most one:
$\mathrm{rank}\,\mathcal{H}(g) \le \mathrm{rank}\,\mathcal{H}_1(g) + 1$. -/
theorem hankelRank_le_shiftedHankelRank_add_one (g : ℕ → ℝ) :
    hankelRank g ≤ shiftedHankelRank g + 1 := by
  rw [hankelRank_def, shiftedHankelRank_def]
  refine iSup₂_le fun p q ↦ ?_
  have hsub : (truncHankelMatrix g (p + 1) (q + 1)).submatrix Fin.succ id =
      (truncShiftedHankelMatrix g (p + 1) (q + 1)).submatrix Fin.castSucc id := by
    ext i j
    simp [Nat.add_right_comm]
  have hrank : (truncHankelMatrix g (p + 1) (q + 1)).rank ≤
      (truncShiftedHankelMatrix g (p + 1) (q + 1)).rank + 1 := by
    have h1 := rank_le_rank_submatrix_succ_add_one (truncHankelMatrix g (p + 1) (q + 1))
    rw [hsub] at h1
    exact le_trans h1 (Nat.add_le_add_right (Matrix.rank_submatrix_le _ _ _) 1)
  have hcast : ((truncHankelMatrix g (p + 1) (q + 1)).rank : ℕ∞) ≤
      ((truncShiftedHankelMatrix g (p + 1) (q + 1)).rank : ℕ∞) + 1 := by
    exact_mod_cast hrank
  exact le_trans hcast (add_le_add_left
    (le_iSup₂_enat (fun i j ↦ (truncShiftedHankelMatrix g (i + 1) (j + 1)).rank) p q) 1)

/-- Finiteness of the Hankel rank is equivalent to finiteness of the shifted Hankel rank. -/
theorem hasFiniteHankelRank_iff_shifted (g : ℕ → ℝ) :
    HasFiniteHankelRank g ↔ shiftedHankelRank g < ⊤ :=
  ⟨fun hg ↦ lt_of_le_of_lt (shiftedHankelRank_le_hankelRank g) hg, fun h ↦
    lt_of_le_of_lt (hankelRank_le_shiftedHankelRank_add_one g)
      (WithTop.add_lt_top.mpr ⟨h, WithTop.coe_lt_top 1⟩)⟩

/-- Forward single-step shift invariance of finite Hankel rank: $g$ has finite Hankel rank if and
only if $t \mapsto g(t + 1)$ has finite Hankel rank. -/
theorem hasFiniteHankelRank_shift (g : ℕ → ℝ) :
    HasFiniteHankelRank g ↔ HasFiniteHankelRank (fun t ↦ g (t + 1)) := by
  rw [hasFiniteHankelRank_iff_shifted, hasFiniteHankelRank_iff, shiftedHankelRank_def,
    hankelRank_def]
  rfl

/-- Multi-step shift invariance of finite Hankel rank: for every $s \in \mathbb{N}$, $g$ has finite
Hankel rank if and only if $t \mapsto g(t + s)$ has finite Hankel rank. -/
theorem hasFiniteHankelRank_add_right (g : ℕ → ℝ) (s : ℕ) :
    HasFiniteHankelRank g ↔ HasFiniteHankelRank (fun t ↦ g (t + s)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [ih, hasFiniteHankelRank_shift]
    have heq : (fun t ↦ g (t + 1 + s)) = fun t ↦ g (t + (s + 1)) :=
      funext fun t ↦ congrArg g (by omega)
    exact Iff.of_eq (congrArg HasFiniteHankelRank heq)

private lemma linearIndependent_snoc_of_notMem {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k : ℕ} {v : Fin k → V} (hv : LinearIndependent ℝ v) {w : V}
    (hw : w ∉ Submodule.span ℝ (Set.range v)) :
    LinearIndependent ℝ (Fin.snoc v w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hlast : c (Fin.last k) = 0 := by
    by_contra hne
    have hcomb : w = -(c (Fin.last k))⁻¹ • ∑ i : Fin k, c (Fin.castSucc i) • v i := by
      have h1 : c (Fin.last k) • w = -∑ i : Fin k, c (Fin.castSucc i) • v i :=
        eq_neg_of_add_eq_zero_right hc
      calc
        w = (c (Fin.last k))⁻¹ • (c (Fin.last k) • w) := by
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = -(c (Fin.last k))⁻¹ • ∑ i : Fin k, c (Fin.castSucc i) • v i := by
          rw [h1, smul_neg, neg_smul]
    exact hw (hcomb ▸ Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
  rw [hlast, zero_smul, add_zero] at hc
  exact Fin.lastCases hlast (Fintype.linearIndependent_iff.mp hv _ hc)

private lemma exists_linearIndependent_of_not_finiteDimensional {V : Type*}
    [AddCommGroup V] [Module ℝ V] (A : Set V) (hnot : ¬ FiniteDimensional ℝ (Submodule.span ℝ A)) :
    ∀ k : ℕ, ∃ v : Fin k → V, (∀ m, v m ∈ A) ∧ LinearIndependent ℝ v := by
  intro k
  induction k with
  | zero => exact ⟨Fin.elim0, fun m ↦ m.elim0, linearIndependent_empty_type⟩
  | succ k ih =>
    obtain ⟨v, hvA, hvli⟩ := ih
    have hnot_sub : ¬ A ⊆ Submodule.span ℝ (Set.range v) := by
      intro hsub
      have hle : Submodule.span ℝ A ≤ Submodule.span ℝ (Set.range v) :=
        Submodule.span_le.mpr hsub
      have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
      exact hnot (Module.Finite.of_injective (Submodule.inclusion hle)
        (Submodule.inclusion_injective hle))
    obtain ⟨w, hwA, hwspan⟩ := Set.not_subset.mp hnot_sub
    exact ⟨Fin.snoc v w, Fin.lastCases (by simpa using hwA) (fun m' ↦ by simpa using hvA m'),
      linearIndependent_snoc_of_notMem hvli hwspan⟩

/-- Column-space characterization of finite Hankel rank: $g : \mathbb{N} \to \mathbb{R}$ has
finite Hankel rank if and only if the subspace of $\mathbb{R}^{\mathbb{N}}$ spanned by its
columns $\{i \mapsto g(i + j) : j \in \mathbb{N}\}$ is finite-dimensional. -/
theorem hasFiniteHankelRank_iff_finite_columnSpan (g : ℕ → ℝ) :
    HasFiniteHankelRank g ↔
      FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun j : ℕ ↦ fun i : ℕ ↦ g (i + j))) := by
  classical
  set W : Submodule ℝ (ℕ → ℝ) :=
    Submodule.span ℝ (Set.range fun j : ℕ ↦ fun i : ℕ ↦ g (i + j))
  constructor
  · intro hg
    obtain ⟨R, hR⟩ := (hasFiniteHankelRank_iff_bddAbove g).mp hg
    by_contra hnot
    obtain ⟨v, hvA, hvli⟩ := exists_linearIndependent_of_not_finiteDimensional
      (Set.range fun j : ℕ ↦ fun i : ℕ ↦ g (i + j)) hnot (R + 1)
    choose j hj using hvA
    let T : (Fin (R + 1) → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := fun c i ↦ ∑ m : Fin (R + 1), c m * v m i
        map_add' := fun c₁ c₂ ↦ by ext i; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by ext i; simp [mul_assoc, Finset.mul_sum] }
    have hkerT : LinearMap.ker T = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      have hcomb : (∑ m : Fin (R + 1), c m • v m) = 0 := by
        ext i
        simpa [T] using congrFun hc i
      exact funext (Fintype.linearIndependent_iff.mp hvli c hcomb)
    let Tp (p : ℕ) : (Fin (R + 1) → ℝ) →ₗ[ℝ] (Fin (p + 1) → ℝ) :=
      { toFun := fun c i ↦ T c i.val
        map_add' := fun c₁ c₂ ↦ by ext i; simp
        map_smul' := fun r c ↦ by ext i; simp }
    have hexp : ∃ p : ℕ, LinearMap.ker (Tp p) = ⊥ := by
      by_contra hnone
      push Not at hnone
      have hex_dim : ∃ d : ℕ, ∃ p : ℕ, Module.finrank ℝ (LinearMap.ker (Tp p)) = d :=
        ⟨_, 0, rfl⟩
      obtain ⟨p₀, hp₀⟩ := Nat.find_spec hex_dim
      obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hnone p₀)
      have hTc_ne : T c ≠ 0 := fun h ↦
        hc_ne (LinearMap.ker_eq_bot.mp hkerT (h.trans (map_zero T).symm))
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hTc_ne
      let p₁ := max p₀ i₀
      have hle_ker : LinearMap.ker (Tp p₁) ≤ LinearMap.ker (Tp p₀) := by
        intro c' hc'
        rw [LinearMap.mem_ker] at hc' ⊢
        ext ⟨i, hi⟩
        exact congrFun hc' ⟨i, Nat.lt_of_lt_of_le hi (Nat.succ_le_succ (le_max_left p₀ i₀))⟩
      have hc_not_mem : c ∉ LinearMap.ker (Tp p₁) := fun hc₁ ↦
        hi₀ (congrFun (LinearMap.mem_ker.mp hc₁) ⟨i₀, Nat.lt_succ_of_le (le_max_right p₀ i₀)⟩)
      have hlt_dim := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne hle_ker fun heq ↦ hc_not_mem (heq ▸ hc_mem))
      rw [hp₀] at hlt_dim
      exact Nat.find_min hex_dim hlt_dim ⟨p₁, rfl⟩
    obtain ⟨p, hp⟩ := hexp
    let q : ℕ := Finset.univ.sup j
    let colMap : Fin (R + 1) → Fin (q + 1) := fun m ↦
      ⟨j m, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ m))⟩
    let Msub := (truncHankelMatrix g (p + 1) (q + 1)).submatrix id colMap
    have hTp_eq : ∀ c, Tp p c = Msub *ᵥ c := by
      intro c
      ext i
      simp only [Tp, LinearMap.coe_mk, AddHom.coe_mk, T, Matrix.mulVec_apply, dotProduct,
        Matrix.row_apply, Msub, colMap, Matrix.submatrix_apply, id_eq, truncHankelMatrix_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hvm : v m i.val = g (i.val + j m) := (congrFun (hj m) i.val).symm
      rw [hvm, mul_comm]
    have hinj : Function.Injective Msub.mulVecLin := fun c₁ c₂ h ↦
      LinearMap.ker_eq_bot.mp hp (by ext i; simpa [hTp_eq] using congrFun h i)
    have hrank_eq : Msub.rank = R + 1 := by
      rw [← Msub.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj hinj,
        Module.finrank_fin_fun]
    have hrank_le : Msub.rank ≤ R :=
      le_trans (Matrix.rank_submatrix_le _ _ _) (hR ⟨(p, q), rfl⟩)
    omega
  · intro hfin
    rw [hasFiniteHankelRank_iff_bddAbove]
    refine ⟨Module.finrank ℝ W, ?_⟩
    rintro _ ⟨⟨p, q⟩, rfl⟩
    let res : (ℕ → ℝ) →ₗ[ℝ] (Fin (p + 1) → ℝ) :=
      { toFun := fun f i ↦ f i.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hspan_le : Submodule.span ℝ (Set.range (truncHankelMatrix g (p + 1) (q + 1)).col) ≤
        LinearMap.range (res.comp W.subtype) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨⟨fun i ↦ g (i + j.val), Submodule.subset_span ⟨j.val, rfl⟩⟩, by
        ext i
        simp [res]⟩
    dsimp only
    rw [← (truncHankelMatrix g (p + 1) (q + 1)).finrank_span_range_col]
    exact le_trans (Submodule.finrank_mono hspan_le) (LinearMap.finrank_range_le _)

/-! ### Controllability, Observability, Minimality, and Canonical Matrix Bridges -/

/-- Reachability (controllability) of a discrete-time SISO linear system
`S : LinearStateSpace n`: the reachable subspace spanned by $A^j b$ ($j \in \mathbb{N}$)
equals all of $\mathbb{R}^n$. -/
def IsControllable {n : ℕ} (S : LinearStateSpace n) : Prop :=
  Submodule.span ℝ (Set.range fun j : ℕ ↦ (S.A ^ j) *ᵥ S.b) = ⊤

/-- Definitional equality for `PositiveSystem.IsControllable`. -/
theorem isControllable_def {n : ℕ} (S : LinearStateSpace n) :
    IsControllable S = (Submodule.span ℝ (Set.range fun j : ℕ ↦ (S.A ^ j) *ᵥ S.b) = ⊤) := by rfl

@[simp, grind =]
lemma isControllable_iff {n : ℕ} (S : LinearStateSpace n) :
    IsControllable S ↔ Submodule.span ℝ (Set.range fun j : ℕ ↦ (S.A ^ j) *ᵥ S.b) = ⊤ := by
  rfl

/-- Observability of a discrete-time SISO linear system `S : LinearStateSpace n`:
any initial state $x \in \mathbb{R}^n$ producing zero output $c \cdot (A^i x) = 0$ for all
$i \in \mathbb{N}$ must be $x = 0$. -/
def IsObservable {n : ℕ} (S : LinearStateSpace n) : Prop :=
  ∀ x : Fin n → ℝ, (∀ i : ℕ, S.c ⬝ᵥ ((S.A ^ i) *ᵥ x) = 0) → x = 0

/-- Definitional equality for `PositiveSystem.IsObservable`. -/
theorem isObservable_def {n : ℕ} (S : LinearStateSpace n) :
    IsObservable S = (∀ x : Fin n → ℝ, (∀ i : ℕ, S.c ⬝ᵥ ((S.A ^ i) *ᵥ x) = 0) → x = 0) := by
  rfl

@[simp, grind =]
lemma isObservable_iff {n : ℕ} (S : LinearStateSpace n) :
    IsObservable S ↔ ∀ x : Fin n → ℝ, (∀ i : ℕ, S.c ⬝ᵥ ((S.A ^ i) *ᵥ x) = 0) → x = 0 := by
  rfl

/-- Minimality of a discrete-time SISO linear system `S : LinearStateSpace n`:
both controllable and observable. -/
def IsMinimal {n : ℕ} (S : LinearStateSpace n) : Prop :=
  IsControllable S ∧ IsObservable S

/-- Definitional equality for `PositiveSystem.IsMinimal`. -/
theorem isMinimal_def {n : ℕ} (S : LinearStateSpace n) :
    IsMinimal S = (IsControllable S ∧ IsObservable S) := by rfl

@[simp, grind =]
lemma isMinimal_iff {n : ℕ} (S : LinearStateSpace n) :
    IsMinimal S ↔ IsControllable S ∧ IsObservable S := by rfl

private lemma range_pow_mul_singleton_eq_span {n : ℕ} (S : LinearStateSpace n) (k : ℕ) :
    LinearMap.range ((S.A ^ k * Matrix.of fun i (_ : Fin 1) ↦ S.b i).mulVecLin) =
      ℝ ∙ ((S.A ^ k) *ᵥ S.b) := by
  ext x
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u 0, ?_⟩
    rw [← Matrix.mulVec_mulVec]
    have hBu : (Matrix.of fun i (_ : Fin 1) ↦ S.b i) *ᵥ u = u 0 • S.b := by
      ext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hBu, Matrix.mulVec_smul]
  · rintro ⟨r, rfl⟩
    refine ⟨fun _ ↦ r, ?_⟩
    rw [← Matrix.mulVec_mulVec]
    have hBu : (Matrix.of fun i (_ : Fin 1) ↦ S.b i) *ᵥ (fun _ : Fin 1 ↦ r) = r • S.b := by
      ext i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hBu, Matrix.mulVec_smul]

/-- The multi-input `Matrix.reachableSubmodule` of `S.A` with singleton input column `S.b` equals
the span of $\{A^j b : j \in \mathbb{N}\}$. -/
theorem reachableSubmodule_eq_span {n : ℕ} (S : LinearStateSpace n) :
    Matrix.reachableSubmodule S.A (Matrix.of fun i (_ : Fin 1) ↦ S.b i) =
      Submodule.span ℝ (Set.range fun j : ℕ ↦ (S.A ^ j) *ᵥ S.b) := by
  rw [Matrix.reachableSubmodule_def, Submodule.span_range_eq_iSup]
  exact iSup_congr (range_pow_mul_singleton_eq_span S)

/-- Canonical bridge from `PositiveSystem.IsControllable` to `Matrix.IsControllable` on a singleton
input index set `Fin 1`. -/
theorem isControllable_iff_matrix {n : ℕ} (S : LinearStateSpace n) :
    IsControllable S ↔ Matrix.IsControllable S.A (Matrix.of fun i (_ : Fin 1) ↦ S.b i) := by
  rw [isControllable_iff, Matrix.isControllable_iff, reachableSubmodule_eq_span]

/-- Canonical bridge from `PositiveSystem.IsObservable` to `Matrix.IsObservable` on a singleton
output index set `Fin 1`. -/
theorem isObservable_iff_matrix {n : ℕ} (S : LinearStateSpace n) :
    IsObservable S ↔ Matrix.IsObservable S.A (Matrix.of fun (_ : Fin 1) j ↦ S.c j) := by
  rw [isObservable_iff, Matrix.isObservable_iff_forall_eq_zero]
  have hrow : ∀ (x : Fin n → ℝ) (k : ℕ),
      ((Matrix.of fun (_ : Fin 1) j ↦ S.c j) * S.A ^ k) *ᵥ x = 0 ↔
        S.c ⬝ᵥ ((S.A ^ k) *ᵥ x) = 0 := by
    intro x k
    rw [← Matrix.mulVec_mulVec]
    constructor
    · intro h
      have h0 := congrFun h 0
      simpa [Matrix.mulVec, dotProduct] using h0
    · intro h
      ext r
      fin_cases r
      simpa [Matrix.mulVec, dotProduct] using h
  simp only [hrow]

/-- Finite-horizon Cayley–Hamilton controllability criterion: `S : LinearStateSpace n` is
controllable if and only if $\{A^j b : 0 \le j < n\}$ spans $\mathbb{R}^n$. -/
theorem isControllable_iff_span_fin {n : ℕ} (S : LinearStateSpace n) :
    IsControllable S ↔
      Submodule.span ℝ (Set.range fun j : Fin n ↦ (S.A ^ j.val) *ᵥ S.b) = ⊤ := by
  rw [isControllable_iff_matrix, Matrix.isControllable_iff_reachableSubmoduleUpTo_card,
    Fintype.card_fin, Matrix.reachableSubmoduleUpTo_def]
  have hsup : (⨆ k ∈ Finset.range n,
      LinearMap.range ((S.A ^ k * Matrix.of fun i (_ : Fin 1) ↦ S.b i).mulVecLin)) =
      Submodule.span ℝ (Set.range fun j : Fin n ↦ (S.A ^ j.val) *ᵥ S.b) := by
    rw [Submodule.span_range_eq_iSup]
    refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (iSup_le fun j ↦ ?_)
    · rw [range_pow_mul_singleton_eq_span]
      exact le_iSup_of_le ⟨k, Finset.mem_range.mp hk⟩ le_rfl
    · exact le_iSup₂_of_le j.val (Finset.mem_range.mpr j.isLt)
        (range_pow_mul_singleton_eq_span S j.val).ge
  rw [hsup]

/-- Finite-horizon Cayley–Hamilton observability criterion: `S : LinearStateSpace n` is observable
if and only if every $x \in \mathbb{R}^n$ with $c \cdot (A^i x) = 0$ for all $0 \le i < n$ is
zero. -/
theorem isObservable_iff_forall_lt {n : ℕ} (S : LinearStateSpace n) :
    IsObservable S ↔
      ∀ x : Fin n → ℝ, (∀ i < n, S.c ⬝ᵥ ((S.A ^ i) *ᵥ x) = 0) → x = 0 := by
  rw [isObservable_iff_matrix, Matrix.isObservable_iff_unobservableSubmoduleUpTo_card,
    Fintype.card_fin, Submodule.eq_bot_iff]
  refine forall_congr' fun x ↦ ?_
  rw [Matrix.mem_unobservableSubmoduleUpTo_iff]
  have hrow : ∀ i : ℕ,
      ((Matrix.of fun (_ : Fin 1) j ↦ S.c j) * S.A ^ i) *ᵥ x = 0 ↔
        S.c ⬝ᵥ ((S.A ^ i) *ᵥ x) = 0 := by
    intro i
    rw [← Matrix.mulVec_mulVec]
    constructor
    · intro h
      simpa [Matrix.mulVec, dotProduct] using congrFun h 0
    · intro h
      ext r
      fin_cases r
      simpa [Matrix.mulVec, dotProduct] using h
  simp only [hrow]

/-! ### Kronecker's Minimal Realization Theorem and Linear Recurrences -/

/-- Rank upper bound for realizable systems: if `S : LinearStateSpace n`, then
$\mathrm{rank}\,\mathcal{H}_1(g^{(S)}) \le n$. -/
theorem shiftedHankelRank_realization_le {n : ℕ} (S : LinearStateSpace n) :
    shiftedHankelRank S.impulseResponse ≤ n := by
  rw [shiftedHankelRank_def]
  refine iSup₂_le fun p q ↦ ?_
  let O : Matrix (Fin (p + 1)) (Fin n) ℝ :=
    Matrix.of fun i k ↦ ∑ l : Fin n, S.c l * (S.A ^ i.val) l k
  let C : Matrix (Fin n) (Fin (q + 1)) ℝ :=
    Matrix.of fun k j ↦ ((S.A ^ j.val) *ᵥ S.b) k
  have hfac : truncShiftedHankelMatrix S.impulseResponse (p + 1) (q + 1) = O * C := by
    ext i j
    rw [truncShiftedHankelMatrix_apply, LinearStateSpace.impulseResponse_succ, Matrix.mul_apply]
    simp only [O, C, Matrix.of_apply]
    have hsum : (∑ k : Fin n, (∑ l : Fin n, S.c l * (S.A ^ i.val) l k) *
        ((S.A ^ j.val) *ᵥ S.b) k) =
        ∑ l : Fin n, S.c l * ∑ k : Fin n, (S.A ^ i.val) l k * ((S.A ^ j.val) *ᵥ S.b) k := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hsum, show S.c ⬝ᵥ ((S.A ^ (i.val + j.val)) *ᵥ S.b) =
      S.c ⬝ᵥ ((S.A ^ i.val) *ᵥ ((S.A ^ j.val) *ᵥ S.b)) by rw [pow_add, Matrix.mulVec_mulVec]]
    rfl
  have hrank : (truncShiftedHankelMatrix S.impulseResponse (p + 1) (q + 1)).rank ≤ n := by
    rw [hfac]
    exact le_trans (Matrix.rank_mul_le_right O C) (Matrix.rank_le_height C)
  exact Nat.cast_le.mpr hrank

/-- Every impulse response admitting a finite-dimensional state-space realization has finite
Hankel rank. -/
theorem hasFiniteHankelRank_of_realization {n : ℕ} (S : LinearStateSpace n) :
    HasFiniteHankelRank S.impulseResponse := by
  rw [hasFiniteHankelRank_iff_shifted]
  exact lt_of_le_of_lt (shiftedHankelRank_realization_le S) (WithTop.coe_lt_top n)

private lemma exists_submatrix_det_ne_zero {m n r : ℕ} (hr_pos : 0 < r)
    (H : Matrix (Fin m) (Fin n) ℝ) (hr : H.rank = r) :
    ∃ (rowIdx : Fin r → Fin m) (colIdx : Fin r → Fin n), (H.submatrix rowIdx colIdx).det ≠ 0 := by
  classical
  have _ : NeZero r := ⟨hr_pos.ne'⟩
  obtain ⟨κ₁, a₁, ha₁_inj, hspan₁, hli₁⟩ := exists_linearIndependent' ℝ H.col
  have _ : Finite κ₁ := Finite.of_injective a₁ ha₁_inj
  have _ : Fintype κ₁ := Fintype.ofFinite κ₁
  have hcard₁ : Fintype.card κ₁ = r := by
    rw [← finrank_span_eq_card hli₁, hspan₁, H.finrank_span_range_col, hr]
  let e₁ : Fin r ≃ κ₁ := (Fintype.equivFinOfCardEq hcard₁).symm
  let colIdx : Fin r → Fin n := a₁ ∘ e₁
  have hli_col : LinearIndependent ℝ (H.col ∘ colIdx) := hli₁.comp e₁ e₁.injective
  let H₁ : Matrix (Fin m) (Fin r) ℝ := H.submatrix id colIdx
  have hH₁_rank : H₁.rank = r := by
    rw [← H₁.finrank_span_range_col]
    have hcol : H₁.col = H.col ∘ colIdx := rfl
    rw [hcol, finrank_span_eq_card hli_col, Fintype.card_fin]
  obtain ⟨κ₂, a₂, ha₂_inj, hspan₂, hli₂⟩ := exists_linearIndependent' ℝ (H₁ᵀ).col
  have _ : Finite κ₂ := Finite.of_injective a₂ ha₂_inj
  have _ : Fintype κ₂ := Fintype.ofFinite κ₂
  have hcard₂ : Fintype.card κ₂ = r := by
    rw [← finrank_span_eq_card hli₂, hspan₂, (H₁ᵀ).finrank_span_range_col,
      Matrix.rank_transpose, hH₁_rank]
  let e₂ : Fin r ≃ κ₂ := (Fintype.equivFinOfCardEq hcard₂).symm
  let rowIdx : Fin r → Fin m := a₂ ∘ e₂
  have hli_row : LinearIndependent ℝ ((H₁ᵀ).col ∘ rowIdx) := hli₂.comp e₂ e₂.injective
  refine ⟨rowIdx, colIdx, ?_⟩
  let P : Matrix (Fin r) (Fin r) ℝ := H.submatrix rowIdx colIdx
  have hPt_col : (Pᵀ).col = (H₁ᵀ).col ∘ rowIdx := rfl
  have hli_Pt : LinearIndependent ℝ (Pᵀ).col := hPt_col ▸ hli_row
  have hdet_Pt : (Pᵀ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det (Pᵀ)).mp
      (Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hli_Pt))).ne_zero
  rwa [Matrix.det_transpose] at hdet_Pt

private def castLinearStateSpace {m n : ℕ} : m = n → LinearStateSpace m → LinearStateSpace n
  | rfl, S => S

private lemma impulseResponse_castLinearStateSpace {m n : ℕ} :
    ∀ (h : m = n) (S : LinearStateSpace m),
      (castLinearStateSpace h S).impulseResponse = S.impulseResponse
  | rfl, _ => rfl

private lemma isMinimal_castLinearStateSpace {m n : ℕ} :
    ∀ (h : m = n) (S : LinearStateSpace m),
      IsMinimal (castLinearStateSpace h S) ↔ IsMinimal S
  | rfl, _ => Iff.rfl

/-- Kronecker's minimal realization theorem: if $g : \mathbb{N} \to \mathbb{R}$ has finite
Hankel rank and shifted Hankel rank $r \in \mathbb{N}$, then $g$ admits a realization of state
dimension $\max(1, r)$ (which is minimal whenever $r \ge 1$), and every realization of $g$ has
state dimension at least $\max(1, r)$. -/
theorem exists_minimal_realization_of_hasFiniteHankelRank {g : ℕ → ℝ}
    (hg : HasFiniteHankelRank g) :
    ∃ (r : ℕ), (r : ℕ∞) = shiftedHankelRank g ∧
      ∃ S : LinearStateSpace (max 1 r), S.impulseResponse = g ∧ (r = 0 ∨ IsMinimal S) ∧
        ∀ {m : ℕ} (S' : LinearStateSpace m), S'.impulseResponse = g → max 1 r ≤ m := by
  classical
  have hshift_lt : shiftedHankelRank g < ⊤ := (hasFiniteHankelRank_iff_shifted g).mp hg
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp hshift_lt)
  refine ⟨r, hr, ?_⟩
  have hmin_bound : ∀ {m : ℕ} (S' : LinearStateSpace m), S'.impulseResponse = g → max 1 r ≤ m := by
    intro m S' hS'
    have hr_le : (r : ℕ∞) ≤ (m : ℕ∞) := calc
      (r : ℕ∞) = shiftedHankelRank g := hr
      _ = shiftedHankelRank S'.impulseResponse := by rw [hS']
      _ ≤ m := shiftedHankelRank_realization_le S'
    exact max_le S'.hn (Nat.cast_le.mp hr_le)
  have hrank_le : ∀ p q : ℕ, (truncShiftedHankelMatrix g (p + 1) (q + 1)).rank ≤ r := fun p q ↦
    Nat.cast_le.mp ((le_iSup₂_enat (fun i j ↦ (truncShiftedHankelMatrix g (i + 1) (j + 1)).rank)
      p q).trans_eq hr.symm)
  rcases Nat.eq_or_lt_of_le (Nat.zero_le r) with rfl | hr_pos
  · have hg_zero : ∀ t : ℕ, g (t + 1) = 0 := by
      intro t
      have hrange_bot : LinearMap.range (truncShiftedHankelMatrix g (t + 1) 1).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp
          ((truncShiftedHankelMatrix g (t + 1) 1).finrank_range_mulVecLin.trans
            (Nat.le_zero.mp (hrank_le t 0)))
      have hmv : (truncShiftedHankelMatrix g (t + 1) 1) *ᵥ (Pi.single 0 1) = 0 := by
        rw [← Submodule.mem_bot ℝ, ← hrange_bot]
        exact ⟨Pi.single 0 1, rfl⟩
      simpa [Matrix.mulVec_single] using congrFun hmv ⟨t, Nat.lt_succ_self t⟩
    let S0 : LinearStateSpace (max 1 0) :=
      { A := 0, b := 0, c := 0, d := g 0, hn := Nat.one_pos }
    refine ⟨S0, ?_, Or.inl rfl, hmin_bound⟩
    funext t
    cases t with
    | zero => rfl
    | succ t => simp [S0, hg_zero t]
  · have hex_rank : ∃ p₀ q₀ : ℕ, (truncShiftedHankelMatrix g (p₀ + 1) (q₀ + 1)).rank = r := by
      by_contra hnone
      push Not at hnone
      have hsup_le : shiftedHankelRank g ≤ ((r - 1 : ℕ) : ℕ∞) := by
        rw [shiftedHankelRank_def]
        exact iSup₂_le fun p q ↦
          Nat.cast_le.mpr (Nat.le_pred_of_lt (lt_of_le_of_ne (hrank_le p q) (hnone p q)))
      rw [← hr] at hsup_le
      have hnat : r ≤ r - 1 := Nat.cast_le.mp hsup_le
      omega
    obtain ⟨p₀, q₀, hpq₀⟩ := hex_rank
    let H₀ := truncShiftedHankelMatrix g (p₀ + 1) (q₀ + 1)
    obtain ⟨rowIdx, colIdx, hP_det⟩ := exists_submatrix_det_ne_zero hr_pos H₀ hpq₀
    let iIdx : Fin r → ℕ := fun α ↦ (rowIdx α).val
    let jIdx : Fin r → ℕ := fun β ↦ (colIdx β).val
    let P : Matrix (Fin r) (Fin r) ℝ := H₀.submatrix rowIdx colIdx
    let Pinv : Matrix (Fin r) (Fin r) ℝ := P⁻¹
    have hPinvP : Pinv * P = 1 := Matrix.nonsing_inv_mul P (Ne.isUnit hP_det)
    let Q : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun α β ↦ g (iIdx α + jIdx β + 2)
    let xVec : ℕ → Fin r → ℝ := fun j ↦ Pinv *ᵥ (fun α : Fin r ↦ g (iIdx α + j + 1))
    have hcol_span : ∀ i j : ℕ,
        g (i + j + 1) = ∑ β : Fin r, g (i + jIdx β + 1) * xVec j β := by
      intro i j
      let rMap : Fin (r + 1) → Fin (max p₀ i + 1) := Fin.snoc
        (fun α ↦ ⟨iIdx α, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp (rowIdx α).isLt)
          (le_max_left p₀ i))⟩)
        ⟨i, Nat.lt_succ_of_le (le_max_right p₀ i)⟩
      let cMap : Fin (r + 1) → Fin (max q₀ j + 1) := Fin.snoc
        (fun β ↦ ⟨jIdx β, Nat.lt_succ_of_le (le_trans (Nat.lt_succ_iff.mp (colIdx β).isLt)
          (le_max_left q₀ j))⟩)
        ⟨j, Nat.lt_succ_of_le (le_max_right q₀ j)⟩
      let B : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
        (truncShiftedHankelMatrix g (max p₀ i + 1) (max q₀ j + 1)).submatrix rMap cMap
      have hB_rank : B.rank ≤ r :=
        le_trans (Matrix.rank_submatrix_le _ _ _) (hrank_le (max p₀ i) (max q₀ j))
      let cols : Fin r → (Fin (r + 1) → ℝ) := fun β ↦ B.col (Fin.castSucc β)
      have hcols_li : LinearIndependent ℝ cols := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hPc : P *ᵥ c = 0 := by
          ext α
          rw [Matrix.mulVec_apply, dotProduct]
          simpa [cols, B, rMap, cMap, P, H₀, mul_comm] using congrFun hc (Fin.castSucc α)
        have hc0 : c = 0 := by
          calc
            c = (Pinv * P) *ᵥ c := by rw [hPinvP, one_mulVec]
            _ = Pinv *ᵥ (P *ᵥ c) := (Matrix.mulVec_mulVec c Pinv P).symm
            _ = 0 := by rw [hPc, mulVec_zero]
        exact congrFun hc0
      let W₁ : Submodule ℝ (Fin (r + 1) → ℝ) := Submodule.span ℝ (Set.range cols)
      let W₂ : Submodule ℝ (Fin (r + 1) → ℝ) := Submodule.span ℝ (Set.range B.col)
      have hW₁W₂ : W₁ ≤ W₂ := by
        rw [Submodule.span_le]
        rintro _ ⟨β, rfl⟩
        exact Submodule.subset_span ⟨Fin.castSucc β, rfl⟩
      have hdim₁ : Module.finrank ℝ W₁ = r := by
        rw [finrank_span_eq_card hcols_li, Fintype.card_fin]
      have hdim₂ : Module.finrank ℝ W₂ = r := by
        have hle1 : Module.finrank ℝ W₁ ≤ Module.finrank ℝ W₂ := Submodule.finrank_mono hW₁W₂
        rw [hdim₁] at hle1
        have hle2 : Module.finrank ℝ W₂ ≤ r := by
          rw [B.finrank_span_range_col]
          exact hB_rank
        omega
      have hlast_mem : B.col (Fin.last r) ∈ W₁ := by
        rw [Submodule.eq_of_le_of_finrank_eq hW₁W₂ (hdim₁.trans hdim₂.symm)]
        exact Submodule.subset_span ⟨Fin.last r, rfl⟩
      let bcols := Module.Basis.span hcols_li
      let y : Fin r → ℝ := fun β ↦ bcols.repr ⟨B.col (Fin.last r), hlast_mem⟩ β
      have hy : (∑ β : Fin r, y β • cols β) = B.col (Fin.last r) := by
        simpa [y, bcols, Module.Basis.span_apply] using
          congrArg Subtype.val (bcols.sum_repr ⟨B.col (Fin.last r), hlast_mem⟩)
      have hy_eq : y = xVec j := by
        have hPy : P *ᵥ y = fun α : Fin r ↦ g (iIdx α + j + 1) := by
          ext α
          rw [Matrix.mulVec_apply, dotProduct]
          simpa [cols, B, rMap, cMap, P, H₀, mul_comm] using congrFun hy (Fin.castSucc α)
        calc
          y = (Pinv * P) *ᵥ y := by rw [hPinvP, one_mulVec]
          _ = Pinv *ᵥ (P *ᵥ y) := (Matrix.mulVec_mulVec y Pinv P).symm
          _ = xVec j := by rw [hPy]
      have hlast := congrFun hy (Fin.last r)
      rw [hy_eq] at hlast
      simpa [cols, B, rMap, cMap, mul_comm] using hlast.symm
    let Sr : LinearStateSpace r :=
      { A := Pinv * Q, b := xVec 0, c := fun β ↦ g (jIdx β + 1), d := g 0, hn := hr_pos }
    have hpow : ∀ j : ℕ, (Sr.A ^ j) *ᵥ Sr.b = xVec j := by
      intro j
      induction j with
      | zero => simp [Sr]
      | succ j ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
        change (Pinv * Q) *ᵥ xVec j = xVec (j + 1)
        rw [← Matrix.mulVec_mulVec]
        congr 1
        ext α
        rw [Matrix.mulVec_apply, dotProduct]
        simpa [Q, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          (hcol_span (iIdx α + 1) j).symm
    have himp : Sr.impulseResponse = g := by
      funext t
      cases t with
      | zero => rfl
      | succ t =>
        rw [LinearStateSpace.impulseResponse_succ, hpow t, dotProduct]
        simpa [Sr] using (hcol_span 0 t).symm
    have hx_basis : ∀ β : Fin r, xVec (jIdx β) = Pi.single β (1 : ℝ) := by
      intro β
      have hPcol : (fun α : Fin r ↦ g (iIdx α + jIdx β + 1)) = P *ᵥ Pi.single β (1 : ℝ) := by
        ext α
        simp [P, H₀, iIdx, jIdx]
      change Pinv *ᵥ (fun α : Fin r ↦ g (iIdx α + jIdx β + 1)) = Pi.single β (1 : ℝ)
      rw [hPcol, Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec]
    have hctrl : IsControllable Sr := by
      have hbasis_range : Set.range (Pi.basisFun ℝ (Fin r)) =
          Set.range (fun β : Fin r ↦ Pi.single β (1 : ℝ)) := by
        ext x
        simp
      rw [isControllable_iff, eq_top_iff, ← (Pi.basisFun ℝ (Fin r)).span_eq, hbasis_range,
        Submodule.span_le]
      rintro _ ⟨β, rfl⟩
      dsimp only
      rw [← hx_basis β, ← hpow (jIdx β)]
      exact Submodule.subset_span ⟨jIdx β, rfl⟩
    have hobs : IsObservable Sr := by
      rw [isObservable_iff]
      intro y hy
      have hbasis_eval : ∀ (i : ℕ) (β : Fin r),
          Sr.c ⬝ᵥ ((Sr.A ^ i) *ᵥ Pi.single β (1 : ℝ)) = g (i + jIdx β + 1) := by
        intro i β
        rw [← hx_basis β, ← hpow (jIdx β), Matrix.mulVec_mulVec, ← pow_add, hpow (i + jIdx β),
          dotProduct]
        simpa [Sr] using (hcol_span 0 (i + jIdx β)).symm
      have hPy : P *ᵥ y = 0 := by
        ext α
        have hy_expand : y = ∑ β : Fin r, y β • Pi.single β (1 : ℝ) := by
          ext γ
          simp [Pi.single_apply]
        have h0 := hy (iIdx α)
        rw [hy_expand, Matrix.mulVec_sum] at h0
        simp_rw [Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul,
          hbasis_eval (iIdx α)] at h0
        rw [Matrix.mulVec_apply, dotProduct]
        simpa [P, H₀, iIdx, jIdx, mul_comm] using h0
      calc
        y = (Pinv * P) *ᵥ y := by rw [hPinvP, one_mulVec]
        _ = Pinv *ᵥ (P *ᵥ y) := (Matrix.mulVec_mulVec y Pinv P).symm
        _ = 0 := by rw [hPy, mulVec_zero]
    have hdim_eq : r = max 1 r := (Nat.max_eq_right hr_pos).symm
    refine ⟨castLinearStateSpace hdim_eq Sr, ?_, Or.inr ?_, hmin_bound⟩
    · rw [impulseResponse_castLinearStateSpace hdim_eq Sr, himp]
    · rw [isMinimal_castLinearStateSpace hdim_eq Sr]
      exact ⟨hctrl, hobs⟩

/-- Kronecker's realizability equivalence: a sequence $g : \mathbb{N} \to \mathbb{R}$ has finite
Hankel rank if and only if it is the impulse response of some finite-dimensional state-space
system `S : LinearStateSpace n`. -/
theorem hasFiniteHankelRank_iff_exists_realization (g : ℕ → ℝ) :
    HasFiniteHankelRank g ↔ ∃ (n : ℕ) (S : LinearStateSpace n), S.impulseResponse = g := by
  constructor
  · intro hg
    obtain ⟨r, _, S, hS, _, _⟩ := exists_minimal_realization_of_hasFiniteHankelRank hg
    exact ⟨max 1 r, S, hS⟩
  · rintro ⟨n, S, rfl⟩
    exact hasFiniteHankelRank_of_realization S

/-- Linear recurrence equivalence: a sequence $g : \mathbb{N} \to \mathbb{R}$ has finite Hankel
rank if and only if its strictly causal part $(g_{t+1})_{t \in \mathbb{N}}$ satisfies a
homogeneous constant-coefficient linear recurrence of order $m \ge 1$. -/
theorem hasFiniteHankelRank_iff_exists_recurrence (g : ℕ → ℝ) :
    HasFiniteHankelRank g ↔
      ∃ (m : ℕ) (_ : 0 < m) (a : Fin m → ℝ),
        ∀ t : ℕ, g (t + m + 1) + ∑ k : Fin m, a k * g (t + k.val + 1) = 0 := by
  rw [hasFiniteHankelRank_iff_exists_realization]
  constructor
  · rintro ⟨n, S, rfl⟩
    refine ⟨n, S.hn, fun k ↦ (S.A.charpoly).coeff k.val, fun t ↦ ?_⟩
    have hch : Polynomial.aeval S.A S.A.charpoly = 0 := Matrix.aeval_self_charpoly S.A
    have hdeg : S.A.charpoly.natDegree = n :=
      (Matrix.charpoly_natDegree_eq_dim S.A).trans (Fintype.card_fin n)
    have hmon : S.A.charpoly.Monic := Matrix.charpoly_monic S.A
    have hpoly : S.A.charpoly = Polynomial.X ^ n +
        ∑ k : Fin n, Polynomial.C (S.A.charpoly.coeff k.val) * Polynomial.X ^ k.val := by
      have hlead : S.A.charpoly.coeff n = 1 := by
        simpa [Polynomial.leadingCoeff, hdeg] using hmon.leadingCoeff
      have has := S.A.charpoly.as_sum_range_C_mul_X_pow
      rw [hdeg, Finset.sum_range_succ, hlead, map_one, one_mul, add_comm] at has
      nth_rw 1 [has]
      congr 1
      exact (Fin.sum_univ_eq_sum_range _ n).symm
    rw [hpoly, map_add, map_sum, map_pow, Polynomial.aeval_X] at hch
    have hmat : S.A ^ n + ∑ k : Fin n, (S.A.charpoly.coeff k.val) • (S.A ^ k.val) = 0 := by
      simpa [Algebra.algebraMap_eq_smul_one] using hch
    have hvec := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M *ᵥ ((S.A ^ t) *ᵥ S.b)) hmat
    rw [Matrix.zero_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec] at hvec
    have hdot := congrArg (fun v : Fin n → ℝ ↦ S.c ⬝ᵥ v) hvec
    rw [dotProduct_zero, dotProduct_add, dotProduct_sum] at hdot
    simp_rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.mulVec_mulVec, ← pow_add]
      at hdot
    rw [LinearStateSpace.impulseResponse_succ, Nat.add_comm t n]
    convert hdot using 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearStateSpace.impulseResponse_succ, Nat.add_comm t k.val]
  · rintro ⟨m, hm, a, hrec⟩
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
      if j.val = i.val + 1 then 1 else if i.val + 1 = m then -a j else 0
    let b : Fin m → ℝ := fun i ↦ g (i.val + 1)
    let c : Fin m → ℝ := fun i ↦ if i.val = 0 then 1 else 0
    let S : LinearStateSpace m := { A := A, b := b, c := c, d := g 0, hn := hm }
    have hpow : ∀ t : ℕ, ∀ i : Fin m, ((S.A ^ t) *ᵥ S.b) i = g (t + i.val + 1) := by
      intro t
      induction t with
      | zero => intro i; simp [S, b]
      | succ t ih =>
        intro i
        rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_apply, dotProduct]
        simp_rw [Matrix.row_apply, ih]
        by_cases hi : i.val + 1 < m
        · have hne : i.val + 1 ≠ m := by omega
          have hsingle : (∑ j : Fin m, S.A i j * g (t + j.val + 1)) =
              S.A i (⟨i.val + 1, hi⟩ : Fin m) * g (t + (i.val + 1) + 1) := by
            refine Finset.sum_eq_single (⟨i.val + 1, hi⟩ : Fin m)
              (fun j _ hj ↦ ?_) (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
            have hjne : j.val ≠ i.val + 1 := fun h ↦ hj (Fin.ext h)
            simp [S, A, hjne, hne]
          rw [hsingle]
          simp [S, A, Nat.add_left_comm, Nat.add_comm]
        · have him : i.val + 1 = m := by omega
          have hterm : ∀ j : Fin m, S.A i j * g (t + j.val + 1) = -(a j * g (t + j.val + 1)) := by
            intro j
            have hjm : j.val ≠ m := ne_of_lt j.isLt
            simp [S, A, him, hjm]
          simp_rw [hterm, Finset.sum_neg_distrib]
          have hgoal : -(∑ j : Fin m, a j * g (t + j.val + 1)) = g (t + m + 1) := by
              linarith [hrec t]
          rw [hgoal]
          congr 1
          omega
    refine ⟨m, S, ?_⟩
    funext t
    cases t with
    | zero => rfl
    | succ t =>
      rw [LinearStateSpace.impulseResponse_succ, dotProduct]
      have hsingle : (∑ i : Fin m, S.c i * ((S.A ^ t) *ᵥ S.b) i) =
          S.c ⟨0, hm⟩ * ((S.A ^ t) *ᵥ S.b) ⟨0, hm⟩ := by
        refine Finset.sum_eq_single (⟨0, hm⟩ : Fin m)
          (fun i _ hi ↦ ?_) (fun hmem ↦ False.elim (hmem (Finset.mem_univ _)))
        have hine : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
        simp [S, c, hine]
      rw [hsingle, hpow t ⟨0, hm⟩]
      simp [S, c]

/-- Every internally positive impulse response has finite Hankel rank. -/
theorem IsInternallyPositive.hasFiniteHankelRank {g : ℕ → ℝ} (hg : IsInternallyPositive g) :
    HasFiniteHankelRank g := by
  obtain ⟨n, S, _, rfl⟩ := hg.2
  exact hasFiniteHankelRank_of_realization S

/-! ### Bounded $\ell^\infty(\mathbb{N}) \to \ell^\infty(\mathbb{N})$ Hankel Operator -/

private lemma summable_abs_lp_one (g : lp (fun _ : ℕ ↦ ℝ) 1) :
    Summable fun t : ℕ ↦ |(g : ℕ → ℝ) t| := by
  simpa [Real.norm_eq_abs] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)).mp g.memℓp

private lemma norm_lp_one_eq_tsum (g : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖g‖ = ∑' t : ℕ, |(g : ℕ → ℝ) t| := by
  have h1 : (0 : ℝ) < (1 : ℝ≥0∞).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h1 g]
  simp [Real.norm_eq_abs]

private lemma tsum_shift_abs_le_norm (g : lp (fun _ : ℕ ↦ ℝ) 1) (i : ℕ) :
    (∑' j : ℕ, |(g : ℕ → ℝ) (i + j)|) ≤ ‖g‖ := by
  rw [norm_lp_one_eq_tsum g, ← (summable_abs_lp_one g).sum_add_tsum_nat_add i]
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range i, |(g : ℕ → ℝ) k| :=
    Finset.sum_nonneg fun k _ ↦ abs_nonneg _
  have heq : (∑' j : ℕ, |(g : ℕ → ℝ) (i + j)|) = ∑' j : ℕ, |(g : ℕ → ℝ) (j + i)| :=
    tsum_congr fun j ↦ by rw [Nat.add_comm]
  linarith

/-- Summability of the $i$-th row series $j \mapsto g_{i + j} v_j$ of the Hankel operator for
`g : lp (fun _ : ℕ ↦ ℝ) 1` and `v : lp (fun _ : ℕ ↦ ℝ) ⊤`. -/
theorem summable_hankel_mul (g : lp (fun _ : ℕ ↦ ℝ) 1) (v : lp (fun _ : ℕ ↦ ℝ) ⊤) (i : ℕ) :
    Summable fun j : ℕ ↦ (g : ℕ → ℝ) (i + j) * (v : ℕ → ℝ) j := by
  have hg_shift : Summable fun j : ℕ ↦ |(g : ℕ → ℝ) (i + j)| := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff i).mpr (summable_abs_lp_one g)
  refine Summable.of_norm_bounded (hg_shift.mul_right ‖v‖) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero v j)
    (abs_nonneg _)

private lemma abs_tsum_hankel_mul_le (g : lp (fun _ : ℕ ↦ ℝ) 1) (v : lp (fun _ : ℕ ↦ ℝ) ⊤)
    (i : ℕ) :
    |∑' j : ℕ, (g : ℕ → ℝ) (i + j) * (v : ℕ → ℝ) j| ≤ ‖g‖ * ‖v‖ := by
  have hg_shift : Summable fun j : ℕ ↦ |(g : ℕ → ℝ) (i + j)| := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff i).mpr (summable_abs_lp_one g)
  have hterm : ∀ j : ℕ, ‖(g : ℕ → ℝ) (i + j) * (v : ℕ → ℝ) j‖ ≤ |(g : ℕ → ℝ) (i + j)| * ‖v‖ :=
    fun j ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero v j)
        (abs_nonneg _)
  have hnorm_sum : Summable fun j : ℕ ↦ ‖(g : ℕ → ℝ) (i + j) * (v : ℕ → ℝ) j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm (hg_shift.mul_right ‖v‖)
  calc
    |∑' j : ℕ, (g : ℕ → ℝ) (i + j) * (v : ℕ → ℝ) j|
      = ‖∑' j : ℕ, (g : ℕ → ℝ) (i + j) * (v : ℕ → ℝ) j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j : ℕ, ‖(g : ℕ → ℝ) (i + j) * (v : ℕ → ℝ) j‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, |(g : ℕ → ℝ) (i + j)| * ‖v‖ :=
        Summable.tsum_le_tsum hterm hnorm_sum (hg_shift.mul_right ‖v‖)
    _ = (∑' j : ℕ, |(g : ℕ → ℝ) (i + j)|) * ‖v‖ := tsum_mul_right
    _ ≤ ‖g‖ * ‖v‖ := mul_le_mul_of_nonneg_right (tsum_shift_abs_le_norm g i) (norm_nonneg v)

private noncomputable def hankelLpElem (g : lp (fun _ : ℕ ↦ ℝ) 1) (v : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨fun i : ℕ ↦ ∑' j : ℕ, (g : ℕ → ℝ) (i + j) * (v : ℕ → ℝ) j, by
    rw [memℓp_infty_iff]
    refine ⟨‖g‖ * ‖v‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    simpa [Real.norm_eq_abs] using abs_tsum_hankel_mul_le g v i⟩

/-- Bounded continuous linear Hankel operator
$\mathcal{H}_g : \ell^\infty(\mathbb{N}) \to \ell^\infty(\mathbb{N})$ associated with an integrable
symbol `g : lp (fun _ : ℕ ↦ ℝ) 1`, defined coordinatewise by
$(\mathcal{H}_g v)_i = \sum_{j=0}^\infty g_{i + j} v_j$. -/
noncomputable def hankelCLM (g : lp (fun _ : ℕ ↦ ℝ) 1) :
    lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  LinearMap.mkContinuous
    { toFun := hankelLpElem g
      map_add' := fun v₁ v₂ ↦ by
        ext i
        simp only [hankelLpElem, FunLike.coe_add, Pi.add_apply, mul_add]
        exact (summable_hankel_mul g v₁ i).tsum_add (summable_hankel_mul g v₂ i)
      map_smul' := fun c v ↦ by
        ext i
        simp only [hankelLpElem, lp.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        have heq : (fun j : ℕ ↦ (g : ℕ → ℝ) (i + j) * (c * (v : ℕ → ℝ) j)) =
            fun j : ℕ ↦ c * ((g : ℕ → ℝ) (i + j) * (v : ℕ → ℝ) j) :=
          funext fun j ↦ by ring
        rw [heq]
        exact (summable_hankel_mul g v i).tsum_const_smul c }
    ‖g‖
    fun v ↦ lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg g) (norm_nonneg v)) fun i ↦ by
      simpa [hankelLpElem, Real.norm_eq_abs] using abs_tsum_hankel_mul_le g v i

/-- Function-level definitional identity for `PositiveSystem.hankelCLM`. -/
theorem hankelCLM_def (g : lp (fun _ : ℕ ↦ ℝ) 1) (v : lp (fun _ : ℕ ↦ ℝ) ⊤) :
    (hankelCLM g v : ℕ → ℝ) =
      fun i : ℕ ↦ ∑' j : ℕ, (g : ℕ → ℝ) (i + j) * (v : ℕ → ℝ) j := by rfl

@[simp, grind =]
lemma hankelCLM_apply_coe (g : lp (fun _ : ℕ ↦ ℝ) 1) (v : lp (fun _ : ℕ ↦ ℝ) ⊤) (i : ℕ) :
    (hankelCLM g v : ℕ → ℝ) i = ∑' j : ℕ, (g : ℕ → ℝ) (i + j) * (v : ℕ → ℝ) j := by rfl

/-- Operator norm bound $\|\mathcal{H}_g\|_{\ell^\infty \to \ell^\infty} \le \|g\|_1$ for
`PositiveSystem.hankelCLM`. -/
theorem norm_hankelCLM_le (g : lp (fun _ : ℕ ↦ ℝ) 1) :
    ‖hankelCLM g‖ ≤ ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg g) _

/-- `PositiveSystem.hankelCLM` maps the zero $\ell^1(\mathbb{N})$ symbol to the zero operator. -/
@[simp, grind =]
theorem hankelCLM_zero : hankelCLM 0 = 0 := by
  ext v i
  simp

/-- Additivity of `PositiveSystem.hankelCLM` with respect to the $\ell^1(\mathbb{N})$ symbol. -/
@[simp, grind =]
theorem hankelCLM_add (g₁ g₂ : lp (fun _ : ℕ ↦ ℝ) 1) :
    hankelCLM (g₁ + g₂) = hankelCLM g₁ + hankelCLM g₂ := by
  ext v i
  simp only [add_apply, hankelCLM_apply_coe, add_mul]
  exact (summable_hankel_mul g₁ v i).tsum_add (summable_hankel_mul g₂ v i)

/-- Scalar homogeneity of `PositiveSystem.hankelCLM` with respect to the $\ell^1(\mathbb{N})$
symbol. -/
@[simp, grind =]
theorem hankelCLM_smul (c : ℝ) (g : lp (fun _ : ℕ ↦ ℝ) 1) :
    hankelCLM (c • g) = c • hankelCLM g := by
  ext v i
  simp only [smul_apply, smul_eq_mul, hankelCLM_apply_coe, mul_assoc]
  exact (summable_hankel_mul g v i).tsum_const_smul c

/-- Negation equivariance of `PositiveSystem.hankelCLM` in the symbol. -/
@[simp, grind =]
theorem hankelCLM_neg (g : lp (fun _ : ℕ ↦ ℝ) 1) :
    hankelCLM (-g) = -hankelCLM g := by
  simpa using hankelCLM_smul (-1 : ℝ) g

/-- Subtraction equivariance of `PositiveSystem.hankelCLM` in the symbol. -/
@[simp, grind =]
theorem hankelCLM_sub (g₁ g₂ : lp (fun _ : ℕ ↦ ℝ) 1) :
    hankelCLM (g₁ - g₂) = hankelCLM g₁ - hankelCLM g₂ := by
  simp [sub_eq_add_neg]

/-- Action of `PositiveSystem.hankelCLM` on a coordinate pulse `lp.single ⊤ j c`: the $i$-th output
coordinate equals $g_{i + j} c$ (in particular, $c = 1$ extracts the $j$-th Hankel column). -/
theorem hankelCLM_single (g : lp (fun _ : ℕ ↦ ℝ) 1) (j : ℕ) (c : ℝ) (i : ℕ) :
    (hankelCLM g (lp.single ⊤ j c) : ℕ → ℝ) i = (g : ℕ → ℝ) (i + j) * c := by
  rw [hankelCLM_apply_coe, tsum_eq_single j]
  · simp
  · intro k hk
    simp [lp.single_apply, hk]

/-- Operator-range characterization of finite Hankel rank on $\ell^1(\mathbb{N})$: an integrable
impulse response `g : lp (fun _ : ℕ ↦ ℝ) 1` has finite Hankel rank if and only if the range of its
bounded $\ell^\infty(\mathbb{N}) \to \ell^\infty(\mathbb{N})$ Hankel operator `hankelCLM g` is
finite-dimensional over $\mathbb{R}$. -/
theorem hasFiniteHankelRank_iff_finiteDimensional_range_hankelCLM
    (g : lp (fun _ : ℕ ↦ ℝ) 1) :
    HasFiniteHankelRank (g : ℕ → ℝ) ↔
      FiniteDimensional ℝ (LinearMap.range (hankelCLM g).toLinearMap) := by
  constructor
  · intro hg
    obtain ⟨m, _, a, hrec⟩ := (hasFiniteHankelRank_iff_exists_recurrence (g : ℕ → ℝ)).mp hg
    have hy_rec : ∀ y ∈ LinearMap.range (hankelCLM g).toLinearMap, ∀ t : ℕ,
        (y : ℕ → ℝ) (t + m + 1) + ∑ k : Fin m, a k * (y : ℕ → ℝ) (t + k.val + 1) = 0 := by
      rintro _ ⟨v, rfl⟩ t
      simp only [ContinuousLinearMap.coe_coe, hankelCLM_apply_coe]
      have hsum_k : ∀ k : Fin m,
          a k * (∑' j : ℕ, (g : ℕ → ℝ) (t + k.val + 1 + j) * (v : ℕ → ℝ) j) =
            ∑' j : ℕ, a k * ((g : ℕ → ℝ) (t + k.val + 1 + j) * (v : ℕ → ℝ) j) :=
        fun k ↦ tsum_mul_left.symm
      simp_rw [hsum_k]
      have hfin_sum : (∑ k : Fin m,
          ∑' j : ℕ, a k * ((g : ℕ → ℝ) (t + k.val + 1 + j) * (v : ℕ → ℝ) j)) =
          ∑' j : ℕ, ∑ k : Fin m, a k * ((g : ℕ → ℝ) (t + k.val + 1 + j) * (v : ℕ → ℝ) j) :=
        (Summable.tsum_finsetSum fun k _ ↦
          (summable_hankel_mul g v (t + k.val + 1)).mul_left (a k)).symm
      rw [hfin_sum, ← (summable_hankel_mul g v (t + m + 1)).tsum_add
        (summable_sum fun k _ ↦
          (summable_hankel_mul g v (t + k.val + 1)).mul_left (a k))]
      have hzero : ∀ j : ℕ,
          (g : ℕ → ℝ) (t + m + 1 + j) * (v : ℕ → ℝ) j +
            (∑ k : Fin m, a k * ((g : ℕ → ℝ) (t + k.val + 1 + j) * (v : ℕ → ℝ) j)) = 0 := by
        intro j
        have hfactor :
            (g : ℕ → ℝ) (t + m + 1 + j) * (v : ℕ → ℝ) j +
              (∑ k : Fin m, a k * ((g : ℕ → ℝ) (t + k.val + 1 + j) * (v : ℕ → ℝ) j)) =
            ((g : ℕ → ℝ) ((t + j) + m + 1) +
              ∑ k : Fin m, a k * (g : ℕ → ℝ) ((t + j) + k.val + 1)) * (v : ℕ → ℝ) j := by
          rw [add_mul, Finset.sum_mul]
          congr 1
          · rw [show t + m + 1 + j = t + j + m + 1 by omega]
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [show t + k.val + 1 + j = t + j + k.val + 1 by omega, mul_assoc]
        rw [hfactor, hrec (t + j), zero_mul]
      simp [hzero]
    let proj : LinearMap.range (hankelCLM g).toLinearMap →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
      { toFun := fun y r ↦ (y.val : ℕ → ℝ) r.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective proj := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro z hz
      rw [LinearMap.mem_ker] at hz
      apply Subtype.ext
      ext n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases hn : n ≤ m
        · exact congrFun hz ⟨n, Nat.lt_succ_of_le hn⟩
        · obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t + m + 1 := ⟨n - (m + 1), by omega⟩
          have hzt := hy_rec z.val z.property t
          have hsum0 : (∑ k : Fin m, a k * (z.val : ℕ → ℝ) (t + k.val + 1)) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by
              have hlt : t + k.val + 1 < t + m + 1 := by omega
              have hk0 : (z.val : ℕ → ℝ) (t + k.val + 1) = 0 := ih (t + k.val + 1) hlt
              rw [hk0, mul_zero]
          rw [hsum0, add_zero] at hzt
          exact hzt
    exact Module.Finite.of_injective proj hinj
  · intro hfin
    rw [hasFiniteHankelRank_iff_finite_columnSpan]
    let coeLM : lp (fun _ : ℕ ↦ ℝ) ⊤ →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := fun w ↦ (w : ℕ → ℝ)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let R := LinearMap.range (hankelCLM g).toLinearMap
    have hle : Submodule.span ℝ (Set.range fun j : ℕ ↦ fun i : ℕ ↦ (g : ℕ → ℝ) (i + j)) ≤
        LinearMap.range (coeLM.comp R.subtype) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      refine ⟨⟨hankelCLM g (lp.single ⊤ j 1), ⟨lp.single ⊤ j 1, rfl⟩⟩, ?_⟩
      ext i
      change (hankelCLM g (lp.single ⊤ j 1) : ℕ → ℝ) i = (g : ℕ → ℝ) (i + j)
      simp only [hankelCLM_single, mul_one]
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end PositiveSystem
