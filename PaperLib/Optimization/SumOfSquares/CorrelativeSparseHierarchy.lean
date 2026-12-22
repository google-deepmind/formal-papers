module

public import PaperLib.Optimization.SumOfSquares.SparsePutinar

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Correlative Sparse Moment–SOS (CSSOS) Hierarchies and Convergence

This module develops Lasserre's correlative sparse moment–SOS (CSSOS) primal moment and dual
sum-of-squares hierarchies (both for inequality-constrained problems and for equality plus
inequality constraints) over correlative sparsity tree decompositions, including weak duality,
hierarchy monotonicity, comparison with dense relaxations, and asymptotic convergence via
Grimm–Netzer–Schweighofer's sparse Putinar theorem.

## Main declarations

- `IsSparseMomentFeasible`, `sparseMomentVal`, `IsSparseSOSFeasible`,
  `isSparseSOSFeasible_iff_boundedDegreeSOS`, `sparseSOSVal`, `sparseOptVal`.
- `IsSparseEqMomentFeasible`, `sparseEqMomentVal`, `IsSparseEqSOSFeasible`, `sparseEqSOSVal`,
  `sparseEqOptVal`.
- `sparseSOS_le_sparseMoment`, `sparseSOSVal_le_sparseMomentVal`,
  `sparseEqSOS_le_sparseEqMoment`, `sparseEqSOSVal_le_sparseEqMomentVal`,
  `sparseMomentVal_le_dense`, `sparseEqMomentVal_le_dense`,
  `memTruncatedQuadraticModule_sigma_of_isSparseSOSFeasible`.
- `exists_isSparseSOSFeasible_of_lt_sparseOptVal`,
  `exists_isSparseEqSOSFeasible_of_lt_sparseEqOptVal`,
  `tendsto_sparseSOSVal`, `tendsto_sparseMomentVal`,
  `tendsto_sparseEqSOSVal`, `tendsto_sparseEqMomentVal`.
- `isSparseMomentFeasible_box_fin2_fin3_witness`,
  `isSparseSOSFeasible_box_fin2_fin3_witness`,
  `isSparseEqMomentFeasible_box_fin2_fin3_witness`,
  `isSparseEqSOSFeasible_box_fin2_fin3_witness`,
  `not_isSparseMomentFeasible_overlap_mismatch`.

## References

* Llorenç Balada Gaggioli, Didier Henrion, Milan Korda, *Global optimization of low-rank
  polynomials*, arXiv:2512.08394 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Truncated Quadratic Module Helpers -/

section CSSOSHierarchy

private lemma memTruncatedQuadraticModule_add {σ J : Type*} [Fintype J] {d₁ d₂ : ℕ}
    {g : J → MvPolynomial σ ℝ} {p₁ p₂ : MvPolynomial σ ℝ}
    (h₁ : MvPolynomial.MemTruncatedQuadraticModule d₁ g p₁)
    (h₂ : MvPolynomial.MemTruncatedQuadraticModule d₂ g p₂) :
    MvPolynomial.MemTruncatedQuadraticModule (max d₁ d₂) g (p₁ + p₂) := by
  obtain ⟨s₀₁, s₁, hs₀₁, hs₁, rfl⟩ := h₁
  obtain ⟨s₀₂, s₂, hs₀₂, hs₂, rfl⟩ := h₂
  have hsum_eq :
      s₀₁ + ∑ j, s₁ j * g j + (s₀₂ + ∑ j, s₂ j * g j) =
        s₀₁ + s₀₂ + ∑ j, (s₁ j + s₂ j) * g j := by
    simp only [add_mul, Finset.sum_add_distrib]
    abel
  refine ⟨s₀₁ + s₀₂, fun j ↦ s₁ j + s₂ j,
    (hs₀₁.mono (le_max_left _ _)).add (hs₀₂.mono (le_max_right _ _)), fun j ↦ ?_, hsum_eq⟩
  obtain ⟨m₁, q₁, hq₁, hs₁j⟩ := hs₁ j
  obtain ⟨m₂, q₂, hq₂, hs₂j⟩ := hs₂ j
  refine ⟨m₁ + m₂, Fin.append q₁ q₂, Fin.addCases
    (fun a ↦ by simpa [Fin.append_left] using (hq₁ a).trans (le_max_left d₁ d₂))
    (fun a ↦ by simpa [Fin.append_right] using (hq₂ a).trans (le_max_right d₁ d₂)), ?_⟩
  dsimp only
  rw [hs₁j, hs₂j, Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

private lemma exists_memTruncatedQuadraticModule_of_mem_quadraticModuleClosure {σ J : Type*}
    [Fintype J] {g : J → MvPolynomial σ ℝ} {p : MvPolynomial σ ℝ}
    (hp : p ∈ AddSubmonoid.quadraticModuleClosure (Set.range g)) :
    ∃ d : ℕ, MvPolynomial.MemTruncatedQuadraticModule d g p := by
  classical
  rw [AddSubmonoid.quadraticModuleClosure_def] at hp
  induction hp using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩ | ⟨a, _, ⟨j₀, rfl⟩, rfl⟩
    · exact ⟨2 * a.totalDegree, a ^ 2, fun _ ↦ 0, MvPolynomial.isSumOfSquaresOfDegree_sq le_rfl,
        fun _ ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩, by simp⟩
    · refine ⟨2 * a.totalDegree + (g j₀).totalDegree, 0,
        fun j ↦ if j = j₀ then a ^ 2 else 0, MvPolynomial.isSumOfSquaresOfDegree_zero _,
        fun j ↦ ?_, by simp⟩
      by_cases hj : j = j₀
      · subst hj
        exact ⟨1, fun _ ↦ a, fun _ ↦ le_rfl, by simp⟩
      · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp [hj]⟩
  | zero => exact ⟨0, MvPolynomial.memTruncatedQuadraticModule_zero 0 g⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨d₁, h₁⟩ := ihx
    obtain ⟨d₂, h₂⟩ := ihy
    exact ⟨max d₁ d₂, memTruncatedQuadraticModule_add h₁ h₂⟩

private lemma memTruncatedQuadraticModule_totalDegree_le {σ J : Type*} [Fintype J] {d : ℕ}
    {g : J → MvPolynomial σ ℝ} {p : MvPolynomial σ ℝ}
    (hp : MvPolynomial.MemTruncatedQuadraticModule d g p) : p.totalDegree ≤ d := by
  obtain ⟨s₀, s, hs₀, hs, rfl⟩ := hp
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hs₀.totalDegree_le ?_)
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun j _ ↦ ?_)
  obtain ⟨m, q, hq, hsj⟩ := hs j
  rw [hsj, Finset.sum_mul]
  exact (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun i _ ↦
    (MvPolynomial.totalDegree_mul _ _).trans
      (le_trans (Nat.add_le_add_right (MvPolynomial.totalDegree_pow (q i) 2) _) (hq i)))

private lemma memTruncatedQuadraticModule_two_mul_iff_boundedDegreeSOS {σ J : Type*} [Fintype J]
    {k : ℕ} {g : J → MvPolynomial σ ℝ} (hg : ∀ j, polyHalfDegree (g j) ≤ k)
    {p : MvPolynomial σ ℝ} :
    MvPolynomial.MemTruncatedQuadraticModule (2 * k) g p ↔
      ∃ (s₀ : MvPolynomial σ ℝ) (s : J → MvPolynomial σ ℝ), IsBoundedDegreeSOS k s₀ ∧
        (∀ j, IsBoundedDegreeSOS (k - polyHalfDegree (g j)) (s j)) ∧ p = s₀ + ∑ j, s j * g j := by
  have hdeg_iff : ∀ (j : J) (d : ℕ), 2 * d + (g j).totalDegree ≤ 2 * k ↔
      d ≤ k - polyHalfDegree (g j) := fun j d ↦ by
    have hgj := hg j
    rw [polyHalfDegree_def] at hgj ⊢
    omega
  constructor
  · rintro ⟨s₀, s, ⟨m₀, q₀, hq₀, hs₀⟩, hs, rfl⟩
    have hq₀' : ∀ i, (q₀ i).totalDegree ≤ k := fun i ↦ by
      have hi := hq₀ i
      omega
    refine ⟨s₀, s, ⟨m₀, q₀, hq₀', hs₀⟩, fun j ↦ ?_, rfl⟩
    obtain ⟨m, q, hq, hsj⟩ := hs j
    exact ⟨m, q, fun i ↦ (hdeg_iff j _).mp (hq i), hsj⟩
  · rintro ⟨s₀, s, ⟨m₀, q₀, hq₀, hs₀⟩, hs, rfl⟩
    have hq₀' : ∀ i, 2 * (q₀ i).totalDegree ≤ 2 * k := fun i ↦ by
      have hi := hq₀ i
      omega
    refine ⟨s₀, s, ⟨m₀, q₀, hq₀', hs₀⟩, fun j ↦ ?_, rfl⟩
    obtain ⟨m, q, hq, hsj⟩ := hs j
    exact ⟨m, q, fun i ↦ (hdeg_iff j _).mpr (hq i), hsj⟩

/-! ### CSSOS Primal `(P^{cs}_k)` and Dual `(D^{cs}_k)` Definitions -/

section HierarchyDefs

variable {σ ι : Type*}

/-- Primal CSSOS moment feasibility `(P^{cs}_k)` at relaxation order `k`. -/
def IsSparseMomentFeasible (k : ℕ) (I : ι → Finset σ) {J : ι → Type*}
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ) : Prop :=
  (∀ a j, polyHalfDegree (g a j) ≤ k) ∧ (∀ a, (momentMatrix k (L a)).PosSemidef) ∧
  (∀ a j, (localizingMatrix (k - polyHalfDegree (g a j)) (g a j) (L a)).PosSemidef) ∧
  (∀ a, L a 1 = 1) ∧ (∀ a b (p_a : MvPolynomial (I a) ℝ) (p_b : MvPolynomial (I b) ℝ),
    p_a.totalDegree ≤ 2 * k → cliqueLift I a p_a = cliqueLift I b p_b → L a p_a = L b p_b)

theorem isSparseMomentFeasible_def (k : ℕ) (I : ι → Finset σ) {J : ι → Type*}
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ) :
    IsSparseMomentFeasible k I g L =
      ((∀ a j, polyHalfDegree (g a j) ≤ k) ∧ (∀ a, (momentMatrix k (L a)).PosSemidef) ∧
       (∀ a j, (localizingMatrix (k - polyHalfDegree (g a j)) (g a j) (L a)).PosSemidef) ∧
       (∀ a, L a 1 = 1) ∧ (∀ a b (p_a : MvPolynomial (I a) ℝ) (p_b : MvPolynomial (I b) ℝ),
         p_a.totalDegree ≤ 2 * k → cliqueLift I a p_a = cliqueLift I b p_b →
           L a p_a = L b p_b)) := rfl

@[simp, grind =] theorem isSparseMomentFeasible_iff {k : ℕ} {I : ι → Finset σ}
    {J : ι → Type*} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ} : IsSparseMomentFeasible k I g L ↔
      (∀ a j, polyHalfDegree (g a j) ≤ k) ∧ (∀ a, (momentMatrix k (L a)).PosSemidef) ∧
      (∀ a j, (localizingMatrix (k - polyHalfDegree (g a j)) (g a j) (L a)).PosSemidef) ∧
      (∀ a, L a 1 = 1) ∧ (∀ a b (p_a : MvPolynomial (I a) ℝ) (p_b : MvPolynomial (I b) ℝ),
        p_a.totalDegree ≤ 2 * k → cliqueLift I a p_a = cliqueLift I b p_b →
          L a p_a = L b p_b) := Iff.rfl

/-- Primal CSSOS moment relaxation value `inf {∑ a, L a (f_a a) | IsSparseMomentFeasible}`. -/
noncomputable def sparseMomentVal [Fintype ι] (k : ℕ) (I : ι → Finset σ)
    {J : ι → Type*} (g : ∀ a, J a → MvPolynomial (I a) ℝ)
    (f_a : ∀ a, MvPolynomial (I a) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ,
    IsSparseMomentFeasible k I g L ∧ r = ∑ a, L a (f_a a)}

theorem sparseMomentVal_def [Fintype ι] (k : ℕ) (I : ι → Finset σ) {J : ι → Type*}
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ) :
    sparseMomentVal k I g f_a = sInf {r : ℝ | ∃ L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ,
      IsSparseMomentFeasible k I g L ∧ r = ∑ a, L a (f_a a)} := rfl

/-- Dual CSSOS sum-of-squares feasibility `(D^{cs}_k)` at relaxation order `k`. -/
def IsSparseSOSFeasible [Fintype ι] {J : ι → Type*} [∀ a, Fintype (J a)] (k : ℕ)
    (I : ι → Finset σ) (g : ∀ a, J a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ)
    (lam : ℝ) : Prop :=
  ∃ p : ∀ a, MvPolynomial (I a) ℝ,
    (∀ a, MvPolynomial.MemTruncatedQuadraticModule (2 * k) (g a) (p a)) ∧
    ∑ a, cliqueLift I a (f_a a) - C lam = ∑ a, cliqueLift I a (p a)

theorem isSparseSOSFeasible_def [Fintype ι] {J : ι → Type*} [∀ a, Fintype (J a)] (k : ℕ)
    (I : ι → Finset σ) (g : ∀ a, J a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ)
    (lam : ℝ) : IsSparseSOSFeasible k I g f_a lam = (∃ p : ∀ a, MvPolynomial (I a) ℝ,
      (∀ a, MvPolynomial.MemTruncatedQuadraticModule (2 * k) (g a) (p a)) ∧
      ∑ a, cliqueLift I a (f_a a) - C lam = ∑ a, cliqueLift I a (p a)) := rfl

@[simp, grind =] theorem isSparseSOSFeasible_iff [Fintype ι] {J : ι → Type*} [∀ a, Fintype (J a)]
    {k : ℕ} {I : ι → Finset σ} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ} {lam : ℝ} : IsSparseSOSFeasible k I g f_a lam ↔
      ∃ p : ∀ a, MvPolynomial (I a) ℝ,
        (∀ a, MvPolynomial.MemTruncatedQuadraticModule (2 * k) (g a) (p a)) ∧
        ∑ a, cliqueLift I a (f_a a) - C lam = ∑ a, cliqueLift I a (p a) := Iff.rfl

/-- Explicit `s₀ a, s a j` expansion of `IsSparseSOSFeasible`. -/
theorem isSparseSOSFeasible_iff_boundedDegreeSOS [Fintype ι] {J : ι → Type*} [∀ a, Fintype (J a)]
    {k : ℕ} {I : ι → Finset σ} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    (hg : ∀ a j, polyHalfDegree (g a j) ≤ k) {f_a : ∀ a, MvPolynomial (I a) ℝ} {lam : ℝ} :
    IsSparseSOSFeasible k I g f_a lam ↔
      ∃ (s₀ : ∀ a, MvPolynomial (I a) ℝ) (s : ∀ a, J a → MvPolynomial (I a) ℝ),
        (∀ a, IsBoundedDegreeSOS k (s₀ a)) ∧
        (∀ a j, IsBoundedDegreeSOS (k - polyHalfDegree (g a j)) (s a j)) ∧
        ∑ a, cliqueLift I a (f_a a) - C lam =
          ∑ a, cliqueLift I a (s₀ a + ∑ j, s a j * g a j) := by
  constructor
  · rintro ⟨p, hp, heq⟩
    choose s₀ s hs₀ hs hpeq using fun a : ι ↦
      (memTruncatedQuadraticModule_two_mul_iff_boundedDegreeSOS (hg a)).mp (hp a)
    exact ⟨s₀, s, hs₀, hs, heq.trans (Finset.sum_congr rfl fun a _ ↦ by rw [hpeq a])⟩
  · rintro ⟨s₀, s, hs₀, hs, heq⟩
    exact ⟨fun a ↦ s₀ a + ∑ j, s a j * g a j, fun a ↦
      (memTruncatedQuadraticModule_two_mul_iff_boundedDegreeSOS (hg a)).mpr
        ⟨s₀ a, s a, hs₀ a, hs a, rfl⟩, heq⟩

/-- Dual CSSOS sum-of-squares relaxation value `sup {lam | IsSparseSOSFeasible k I g f_a lam}`. -/
noncomputable def sparseSOSVal [Fintype ι] {J : ι → Type*} [∀ a, Fintype (J a)] (k : ℕ)
    (I : ι → Finset σ) (g : ∀ a, J a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ) :
    ℝ := sSup {lam : ℝ | IsSparseSOSFeasible k I g f_a lam}

theorem sparseSOSVal_def [Fintype ι] {J : ι → Type*} [∀ a, Fintype (J a)] (k : ℕ)
    (I : ι → Finset σ) (g : ∀ a, J a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ) :
    sparseSOSVal k I g f_a = sSup {lam : ℝ | IsSparseSOSFeasible k I g f_a lam} := rfl

/-- Sparse optimization infimum `inf {eval x (∑ cliqueLift I a (f_a a)) | x ∈ sparseFeasible}`. -/
noncomputable def sparseOptVal [Fintype ι] (I : ι → Finset σ) {J : ι → Type*}
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ sparseFeasible I g, r = eval x (∑ a, cliqueLift I a (f_a a))}

theorem sparseOptVal_def [Fintype ι] (I : ι → Finset σ) {J : ι → Type*}
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ) : sparseOptVal I g f_a =
      sInf {r : ℝ | ∃ x ∈ sparseFeasible I g, r = eval x (∑ a, cliqueLift I a (f_a a))} := rfl

/-- Primal CSSOS moment feasibility with equality constraints `h` at relaxation order `k`. -/
def IsSparseEqMomentFeasible (k : ℕ) (I : ι → Finset σ) {J H : ι → Type*}
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ)
    (L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ) : Prop :=
  IsSparseMomentFeasible k I g L ∧ ∀ a e (p : MvPolynomial (I a) ℝ),
    p.totalDegree + (h a e).totalDegree ≤ 2 * k → L a (p * h a e) = 0

theorem isSparseEqMomentFeasible_def (k : ℕ) (I : ι → Finset σ) {J H : ι → Type*}
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ)
    (L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ) : IsSparseEqMomentFeasible k I g h L =
      (IsSparseMomentFeasible k I g L ∧ ∀ a e (p : MvPolynomial (I a) ℝ),
        p.totalDegree + (h a e).totalDegree ≤ 2 * k → L a (p * h a e) = 0) := rfl

@[simp, grind =] theorem isSparseEqMomentFeasible_iff {k : ℕ} {I : ι → Finset σ}
    {J H : ι → Type*} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {h : ∀ a, H a → MvPolynomial (I a) ℝ} {L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ} :
    IsSparseEqMomentFeasible k I g h L ↔ IsSparseMomentFeasible k I g L ∧
      ∀ a e (p : MvPolynomial (I a) ℝ), p.totalDegree + (h a e).totalDegree ≤ 2 * k →
        L a (p * h a e) = 0 := Iff.rfl

/-- Primal CSSOS moment relaxation value with equality constraints `h`. -/
noncomputable def sparseEqMomentVal [Fintype ι] (k : ℕ) (I : ι → Finset σ)
    {J H : ι → Type*} (g : ∀ a, J a → MvPolynomial (I a) ℝ)
    (h : ∀ a, H a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ,
    IsSparseEqMomentFeasible k I g h L ∧ r = ∑ a, L a (f_a a)}

theorem sparseEqMomentVal_def [Fintype ι] (k : ℕ) (I : ι → Finset σ) {J H : ι → Type*}
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ)
    (f_a : ∀ a, MvPolynomial (I a) ℝ) : sparseEqMomentVal k I g h f_a =
      sInf {r : ℝ | ∃ L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ,
        IsSparseEqMomentFeasible k I g h L ∧ r = ∑ a, L a (f_a a)} := rfl

/-- Dual CSSOS SOS feasibility with equality constraints `h` at relaxation order `k`. -/
def IsSparseEqSOSFeasible [Fintype ι] {J H : ι → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (H a)]
    (k : ℕ) (I : ι → Finset σ) (g : ∀ a, J a → MvPolynomial (I a) ℝ)
    (h : ∀ a, H a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ) (lam : ℝ) : Prop :=
  ∃ (p : ∀ a, MvPolynomial (I a) ℝ) (τ : ∀ a, H a → MvPolynomial (I a) ℝ),
    (∀ a, MvPolynomial.MemTruncatedQuadraticModule (2 * k) (g a) (p a)) ∧
    (∀ a e, (τ a e * h a e).totalDegree ≤ 2 * k) ∧
    ∑ a, cliqueLift I a (f_a a) - C lam = ∑ a, cliqueLift I a (p a + ∑ e, τ a e * h a e)

theorem isSparseEqSOSFeasible_def [Fintype ι] {J H : ι → Type*} [∀ a, Fintype (J a)]
    [∀ a, Fintype (H a)] (k : ℕ) (I : ι → Finset σ) (g : ∀ a, J a → MvPolynomial (I a) ℝ)
    (h : ∀ a, H a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ) (lam : ℝ) :
    IsSparseEqSOSFeasible k I g h f_a lam = (∃ (p : ∀ a, MvPolynomial (I a) ℝ)
      (τ : ∀ a, H a → MvPolynomial (I a) ℝ),
      (∀ a, MvPolynomial.MemTruncatedQuadraticModule (2 * k) (g a) (p a)) ∧
      (∀ a e, (τ a e * h a e).totalDegree ≤ 2 * k) ∧
      ∑ a, cliqueLift I a (f_a a) - C lam = ∑ a, cliqueLift I a (p a + ∑ e, τ a e * h a e)) := rfl

@[simp, grind =] theorem isSparseEqSOSFeasible_iff [Fintype ι] {J H : ι → Type*}
    [∀ a, Fintype (J a)] [∀ a, Fintype (H a)] {k : ℕ} {I : ι → Finset σ}
    {g : ∀ a, J a → MvPolynomial (I a) ℝ} {h : ∀ a, H a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ} {lam : ℝ} : IsSparseEqSOSFeasible k I g h f_a lam ↔
      ∃ (p : ∀ a, MvPolynomial (I a) ℝ) (τ : ∀ a, H a → MvPolynomial (I a) ℝ),
        (∀ a, MvPolynomial.MemTruncatedQuadraticModule (2 * k) (g a) (p a)) ∧
        (∀ a e, (τ a e * h a e).totalDegree ≤ 2 * k) ∧
        ∑ a, cliqueLift I a (f_a a) - C lam =
          ∑ a, cliqueLift I a (p a + ∑ e, τ a e * h a e) := Iff.rfl

/-- Dual CSSOS SOS relaxation value with equality constraints `h`. -/
noncomputable def sparseEqSOSVal [Fintype ι] {J H : ι → Type*} [∀ a, Fintype (J a)]
    [∀ a, Fintype (H a)] (k : ℕ) (I : ι → Finset σ) (g : ∀ a, J a → MvPolynomial (I a) ℝ)
    (h : ∀ a, H a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ) : ℝ :=
  sSup {lam : ℝ | IsSparseEqSOSFeasible k I g h f_a lam}

theorem sparseEqSOSVal_def [Fintype ι] {J H : ι → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (H a)]
    (k : ℕ) (I : ι → Finset σ) (g : ∀ a, J a → MvPolynomial (I a) ℝ)
    (h : ∀ a, H a → MvPolynomial (I a) ℝ) (f_a : ∀ a, MvPolynomial (I a) ℝ) :
    sparseEqSOSVal k I g h f_a = sSup {lam : ℝ | IsSparseEqSOSFeasible k I g h f_a lam} := rfl

/-- The equality-and-inequality sparse polynomial optimization infimum. -/
noncomputable def sparseEqOptVal [Fintype ι] (I : ι → Finset σ) {J H : ι → Type*}
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ)
    (f_a : ∀ a, MvPolynomial (I a) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x ∈ sparseEqFeasible I g h, r = eval x (∑ a, cliqueLift I a (f_a a))}

theorem sparseEqOptVal_def [Fintype ι] (I : ι → Finset σ) {J H : ι → Type*}
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ)
    (f_a : ∀ a, MvPolynomial (I a) ℝ) : sparseEqOptVal I g h f_a =
      sInf {r : ℝ | ∃ x ∈ sparseEqFeasible I g h, r = eval x (∑ a, cliqueLift I a (f_a a))} := rfl

end HierarchyDefs

/-! ### Weak Duality and Hierarchy Monotonicity -/

section WeakDualityAndMonotonicity

variable {σ ι : Type*}

private lemma sum_moment_eq_of_sum_cliqueLift_eq_C [Fintype ι] [Nonempty ι] {k : ℕ}
    {I : ι → Finset σ} {L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ} (hL1 : ∀ a, L a 1 = 1)
    (hOverlap : ∀ a b (p_a : MvPolynomial (I a) ℝ) (p_b : MvPolynomial (I b) ℝ),
      p_a.totalDegree ≤ 2 * k → cliqueLift I a p_a = cliqueLift I b p_b → L a p_a = L b p_b)
    {u : ∀ a, MvPolynomial (I a) ℝ} (hu_deg : ∀ a, (u a).totalDegree ≤ 2 * k) {lam : ℝ}
    (heq : ∑ a, cliqueLift I a (u a) = C lam) : ∑ a, L a (u a) = lam := by
  classical
  let y_glob : (σ →₀ ℕ) → ℝ := fun α ↦ if h : ∃ a : ι, ∃ p : MvPolynomial (I a) ℝ,
    p.totalDegree ≤ 2 * k ∧ cliqueLift I a p = monomial α 1
    then L h.choose h.choose_spec.choose else 0
  let L_glob : MvPolynomial σ ℝ →ₗ[ℝ] ℝ := MvPolynomial.rieszFunctional y_glob
  have hL_mon : ∀ (a : ι) (β : I a →₀ ℕ), β.sum (fun _ e ↦ e) ≤ 2 * k →
      L a (monomial β 1) = L_glob (cliqueLift I a (monomial β 1)) := fun a β hβ ↦ by
    let α := β.mapDomain Subtype.val
    have hlift : cliqueLift I a (monomial β 1) = monomial α 1 := by
      simp [cliqueLift_def, MvPolynomial.rename_monomial, α]
    have hdeg := (MvPolynomial.totalDegree_monomial_le β (1 : ℝ)).trans hβ
    have hex : ∃ a' : ι, ∃ p : MvPolynomial (I a') ℝ,
        p.totalDegree ≤ 2 * k ∧ cliqueLift I a' p = monomial α 1 := ⟨a, monomial β 1, hdeg, hlift⟩
    have hy : y_glob α = L hex.choose hex.choose_spec.choose := by
      dsimp [y_glob]
      rw [dite_eq_left hex]
    rw [hlift, MvPolynomial.rieszFunctional_monomial, one_mul, hy]
    exact hOverlap a hex.choose (monomial β 1) hex.choose_spec.choose hdeg
      (hlift.trans hex.choose_spec.choose_spec.2.symm)
  have hL_eq : ∀ (a : ι) (q : MvPolynomial (I a) ℝ), q.totalDegree ≤ 2 * k →
      L a q = L_glob (cliqueLift I a q) := fun a q hq ↦ by
    conv_lhs => rw [q.as_sum, map_sum]
    conv_rhs => rw [q.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [show monomial β (q.coeff β) = q.coeff β • monomial β (1 : ℝ) by
        rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact congrArg (q.coeff β * ·) (hL_mon a β ((MvPolynomial.le_totalDegree hβ).trans hq))
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  have hL1_glob : L_glob 1 = 1 := by
    rw [← map_one (cliqueLift I a₀), ← hL_eq a₀ 1 (by simp), hL1 a₀]
  calc ∑ a, L a (u a) = ∑ a, L_glob (cliqueLift I a (u a)) :=
        Finset.sum_congr rfl fun a _ ↦ hL_eq a (u a) (hu_deg a)
    _ = L_glob (C lam) := by rw [← map_sum, heq]
    _ = lam := by
        rw [show C lam = lam • (1 : MvPolynomial σ ℝ) by simp [smul_eq_C_mul],
          map_smul, smul_eq_mul, hL1_glob, mul_one]

private lemma nonneg_clique_of_isSparseMomentFeasible {k : ℕ} {I : ι → Finset σ}
    {J : ι → Type*} [∀ a, Fintype (J a)] {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ} (hL : IsSparseMomentFeasible k I g L) (a : ι)
    {p : MvPolynomial (I a) ℝ} (hp : MvPolynomial.MemTruncatedQuadraticModule (2 * k) (g a) p) :
    0 ≤ L a p := by
  have hM : MvPolynomial.IsMomentPSD k (L a) := fun q hq ↦
    (posSemidef_momentMatrix_iff.mp (hL.2.1 a)) (q ^ 2) (isBoundedDegreeSOS_sq hq)
  have hLoc : ∀ j : J a, MvPolynomial.IsLocalizingPSD k (g a j) (L a) := fun j q hq ↦ by
    have hdj := hL.1 a j
    have hq' : q.totalDegree ≤ k - polyHalfDegree (g a j) := by
      rw [polyHalfDegree_def] at hdj ⊢
      omega
    simpa only [mul_comm (g a j) (q ^ 2)] using
      (posSemidef_localizingMatrix_iff.mp (hL.2.2.1 a j)) (q ^ 2) (isBoundedDegreeSOS_sq hq')
  exact MvPolynomial.nonneg_of_memTruncatedQuadraticModule hM hLoc hp

/-- **Weak CSSOS Moment–SOS Duality (Pointwise)**. -/
theorem sparseSOS_le_sparseMoment [Fintype ι] [Nonempty ι] {k : ℕ}
    {I : ι → Finset σ} {J : ι → Type*} [∀ a, Fintype (J a)]
    {g : ∀ a, J a → MvPolynomial (I a) ℝ} {f_a : ∀ a, MvPolynomial (I a) ℝ}
    {L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ} {lam : ℝ}
    (hf_deg : ∀ a, polyHalfDegree (f_a a) ≤ k)
    (hL : IsSparseMomentFeasible k I g L) (hSOS : IsSparseSOSFeasible k I g f_a lam) :
    lam ≤ ∑ a, L a (f_a a) := by
  obtain ⟨p, hp, heq⟩ := hSOS
  have hu_deg : ∀ a, (f_a a - p a).totalDegree ≤ 2 * k := fun a ↦ by
    rw [sub_eq_add_neg, show -p a = (-1 : ℝ) • p a by simp]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (polyHalfDegree_le_iff.mp (hf_deg a))
      ((MvPolynomial.totalDegree_smul_le _ _).trans
        (memTruncatedQuadraticModule_totalDegree_le (hp a))))
  have hsum : ∑ a, L a (f_a a - p a) = lam :=
    sum_moment_eq_of_sum_cliqueLift_eq_C hL.2.2.2.1 hL.2.2.2.2 hu_deg <| by
      simp_rw [map_sub, Finset.sum_sub_distrib]
      rw [sub_eq_iff_eq_add] at heq ⊢
      linear_combination heq
  have hnonneg : 0 ≤ ∑ a, L a (p a) :=
    Finset.sum_nonneg fun a _ ↦ nonneg_clique_of_isSparseMomentFeasible hL a (hp a)
  simp_rw [map_sub, Finset.sum_sub_distrib] at hsum
  linarith

/-- **Weak CSSOS Moment–SOS Duality (Optimal Values)**. -/
theorem sparseSOSVal_le_sparseMomentVal [Fintype ι] [Nonempty ι] {k : ℕ}
    {I : ι → Finset σ} {J : ι → Type*} [∀ a, Fintype (J a)]
    {g : ∀ a, J a → MvPolynomial (I a) ℝ} {f_a : ∀ a, MvPolynomial (I a) ℝ}
    (hf_deg : ∀ a, polyHalfDegree (f_a a) ≤ k) (hSOS_ne : ∃ lam, IsSparseSOSFeasible k I g f_a lam)
    (hMom_ne : ∃ L, IsSparseMomentFeasible k I g L) :
    sparseSOSVal k I g f_a ≤ sparseMomentVal k I g f_a := by
  obtain ⟨lam₀, hlam₀⟩ := hSOS_ne
  obtain ⟨L₀, hL₀⟩ := hMom_ne
  refine csSup_le ⟨lam₀, hlam₀⟩ fun lam hlam ↦ le_csInf ⟨∑ a, L₀ a (f_a a), L₀, hL₀, rfl⟩ ?_
  rintro _ ⟨L, hL, rfl⟩
  exact sparseSOS_le_sparseMoment hf_deg hL hlam

/-- **Weak Equality-Constrained CSSOS Duality (Pointwise)**. -/
theorem sparseEqSOS_le_sparseEqMoment [Fintype ι] [Nonempty ι] {k : ℕ}
    {I : ι → Finset σ} {J H : ι → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (H a)]
    {g : ∀ a, J a → MvPolynomial (I a) ℝ} {h : ∀ a, H a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ} {L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ} {lam : ℝ}
    (hf_deg : ∀ a, polyHalfDegree (f_a a) ≤ k)
    (hL : IsSparseEqMomentFeasible k I g h L) (hSOS : IsSparseEqSOSFeasible k I g h f_a lam) :
    lam ≤ ∑ a, L a (f_a a) := by
  obtain ⟨p, τ, hp, hτ_deg, heq⟩ := hSOS
  have hu_deg : ∀ a, (f_a a - (p a + ∑ e, τ a e * h a e)).totalDegree ≤ 2 * k := fun a ↦ by
    rw [sub_eq_add_neg, show -(p a + ∑ e, τ a e * h a e) = (-1 : ℝ) • (p a + ∑ e, τ a e * h a e)
      by simp only [neg_smul, one_smul]]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (polyHalfDegree_le_iff.mp (hf_deg a))
      ((MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_add _ _).trans
        (max_le (memTruncatedQuadraticModule_totalDegree_le (hp a))
          ((MvPolynomial.totalDegree_finsetSum Finset.univ _).trans
            (Finset.sup_le fun e _ ↦ hτ_deg a e))))))
  have hsum : ∑ a, L a (f_a a - (p a + ∑ e, τ a e * h a e)) = lam :=
    sum_moment_eq_of_sum_cliqueLift_eq_C hL.1.2.2.2.1 hL.1.2.2.2.2 hu_deg <| by
      simp_rw [map_sub, Finset.sum_sub_distrib]
      rw [sub_eq_iff_eq_add] at heq ⊢
      linear_combination heq
  have hvan : ∀ a e, L a (τ a e * h a e) = 0 := fun a e ↦ by
    by_cases hτ0 : τ a e = 0
    · simp [hτ0]
    · by_cases hh0 : h a e = 0
      · simp [hh0]
      · exact hL.2 a e (τ a e)
          ((MvPolynomial.totalDegree_mul_of_isDomain hτ0 hh0).symm.trans_le (hτ_deg a e))
  have hnonneg : 0 ≤ ∑ a, L a (p a + ∑ e, τ a e * h a e) := Finset.sum_nonneg fun a _ ↦ by
    rw [map_add, map_sum, Finset.sum_eq_zero (fun e _ ↦ hvan a e), add_zero]
    exact nonneg_clique_of_isSparseMomentFeasible hL.1 a (hp a)
  simp_rw [map_sub, Finset.sum_sub_distrib] at hsum
  linarith

/-- **Weak Equality-Constrained CSSOS Duality (Optimal Values)**. -/
theorem sparseEqSOSVal_le_sparseEqMomentVal [Fintype ι] [Nonempty ι] {k : ℕ}
    {I : ι → Finset σ} {J H : ι → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (H a)]
    {g : ∀ a, J a → MvPolynomial (I a) ℝ} {h : ∀ a, H a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ} (hf_deg : ∀ a, polyHalfDegree (f_a a) ≤ k)
    (hSOS_ne : ∃ lam, IsSparseEqSOSFeasible k I g h f_a lam)
    (hMom_ne : ∃ L, IsSparseEqMomentFeasible k I g h L) :
    sparseEqSOSVal k I g h f_a ≤ sparseEqMomentVal k I g h f_a := by
  obtain ⟨lam₀, hlam₀⟩ := hSOS_ne
  obtain ⟨L₀, hL₀⟩ := hMom_ne
  refine csSup_le ⟨lam₀, hlam₀⟩ fun lam hlam ↦ le_csInf ⟨∑ a, L₀ a (f_a a), L₀, hL₀, rfl⟩ ?_
  rintro _ ⟨L, hL, rfl⟩
  exact sparseEqSOS_le_sparseEqMoment hf_deg hL hlam

theorem sparseSOS_le_eval_of_mem_sparseFeasible [Fintype ι] {J : ι → Type*} [∀ a, Fintype (J a)]
    {k : ℕ} {I : ι → Finset σ} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ} {lam : ℝ} (hSOS : IsSparseSOSFeasible k I g f_a lam)
    {x : σ → ℝ} (hx : x ∈ sparseFeasible I g) : lam ≤ eval x (∑ a, cliqueLift I a (f_a a)) := by
  obtain ⟨p, hp, heq⟩ := hSOS
  have hev := congrArg (eval x) heq
  simp only [map_sub, eval_C, map_sum, eval_cliqueLift] at hev
  have hnonneg : 0 ≤ ∑ a : ι, eval (fun v : I a ↦ x v.val) (p a) := Finset.sum_nonneg fun a _ ↦
    (hp a).eval_nonneg_of_mem_basicClosedSet (fun _ ⟨j, hj⟩ ↦ hj ▸ hx a j)
  linarith [show eval x (∑ a, cliqueLift I a (f_a a)) =
    ∑ a, eval (fun v : I a ↦ x v.val) (f_a a) by simp]

theorem sparseEqSOS_le_eval_of_mem_sparseEqFeasible [Fintype ι] {J H : ι → Type*}
    [∀ a, Fintype (J a)] [∀ a, Fintype (H a)] {k : ℕ} {I : ι → Finset σ}
    {g : ∀ a, J a → MvPolynomial (I a) ℝ} {h : ∀ a, H a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ} {lam : ℝ} (hSOS : IsSparseEqSOSFeasible k I g h f_a lam)
    {x : σ → ℝ} (hx : x ∈ sparseEqFeasible I g h) :
    lam ≤ eval x (∑ a, cliqueLift I a (f_a a)) := by
  obtain ⟨p, τ, hp, -, heq⟩ := hSOS
  have hev := congrArg (eval x) heq
  simp only [map_sub, eval_C, map_sum, eval_cliqueLift, map_add, map_mul,
    Finset.sum_add_distrib] at hev
  have hnonneg : 0 ≤ ∑ a : ι, eval (fun v : I a ↦ x v.val) (p a) := Finset.sum_nonneg fun a _ ↦
    (hp a).eval_nonneg_of_mem_basicClosedSet (fun _ ⟨j, hj⟩ ↦ hj ▸ hx.1 a j)
  have hzero : ∑ a : ι, ∑ e : H a,
      eval (fun v : I a ↦ x v.val) (τ a e) * eval (fun v : I a ↦ x v.val) (h a e) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun e _ ↦ by rw [hx.2 a e, mul_zero]
  linarith [show eval x (∑ a, cliqueLift I a (f_a a)) =
    ∑ a, eval (fun v : I a ↦ x v.val) (f_a a) by simp]

theorem isSparseMomentFeasible_eval {k : ℕ} {I : ι → Finset σ} {J : ι → Type*}
    {g : ∀ a, J a → MvPolynomial (I a) ℝ} (hg : ∀ a j, polyHalfDegree (g a j) ≤ k)
    {x : σ → ℝ} (hx : x ∈ sparseFeasible I g) :
    IsSparseMomentFeasible k I g (fun a ↦ (aeval (fun v : I a ↦ x v.val)).toLinearMap) :=
  ⟨hg, fun _ ↦ posSemidef_momentMatrix_eval k _,
    fun a j ↦ posSemidef_localizingMatrix_eval_of_nonneg _ (hx a j), fun _ ↦ by simp,
    fun a b p_a p_b _ heq ↦ by
      simp only [AlgHom.toLinearMap_apply, aeval_eq_eval]
      rw [← eval_cliqueLift I a p_a x, ← eval_cliqueLift I b p_b x, heq]⟩

theorem isSparseEqMomentFeasible_eval {k : ℕ} {I : ι → Finset σ} {J H : ι → Type*}
    {g : ∀ a, J a → MvPolynomial (I a) ℝ} {h : ∀ a, H a → MvPolynomial (I a) ℝ}
    (hg : ∀ a j, polyHalfDegree (g a j) ≤ k) {x : σ → ℝ} (hx : x ∈ sparseEqFeasible I g h) :
    IsSparseEqMomentFeasible k I g h (fun a ↦ (aeval (fun v : I a ↦ x v.val)).toLinearMap) :=
  ⟨isSparseMomentFeasible_eval hg hx.1,
    fun a e p _ ↦ by simp [AlgHom.toLinearMap_apply, aeval_eq_eval, hx.2 a e]⟩

theorem sparseMomentVal_le_eval_of_mem_sparseFeasible [Fintype ι] {k : ℕ}
    {I : ι → Finset σ} {J : ι → Type*} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ} (hg : ∀ a j, polyHalfDegree (g a j) ≤ k)
    (hbdd : BddBelow {r : ℝ | ∃ L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ,
      IsSparseMomentFeasible k I g L ∧ r = ∑ a, L a (f_a a)})
    {x : σ → ℝ} (hx : x ∈ sparseFeasible I g) :
    sparseMomentVal k I g f_a ≤ eval x (∑ a, cliqueLift I a (f_a a)) :=
  csInf_le hbdd ⟨_, isSparseMomentFeasible_eval hg hx, by simp [aeval_eq_eval]⟩

theorem sparseEqMomentVal_le_eval_of_mem_sparseEqFeasible [Fintype ι] {k : ℕ}
    {I : ι → Finset σ} {J H : ι → Type*} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {h : ∀ a, H a → MvPolynomial (I a) ℝ} {f_a : ∀ a, MvPolynomial (I a) ℝ}
    (hg : ∀ a j, polyHalfDegree (g a j) ≤ k)
    (hbdd : BddBelow {r : ℝ | ∃ L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ,
      IsSparseEqMomentFeasible k I g h L ∧ r = ∑ a, L a (f_a a)})
    {x : σ → ℝ} (hx : x ∈ sparseEqFeasible I g h) :
    sparseEqMomentVal k I g h f_a ≤ eval x (∑ a, cliqueLift I a (f_a a)) :=
  csInf_le hbdd ⟨_, isSparseEqMomentFeasible_eval hg hx, by simp [aeval_eq_eval]⟩

theorem IsSparseSOSFeasible.mono [Fintype ι] {J : ι → Type*} [∀ a, Fintype (J a)] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {I : ι → Finset σ} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ} {lam : ℝ} (h : IsSparseSOSFeasible k₁ I g f_a lam) :
    IsSparseSOSFeasible k₂ I g f_a lam :=
  let ⟨p, hp, heq⟩ := h
  ⟨p, fun a ↦ (hp a).mono (by omega), heq⟩

theorem sparseSOSVal_mono [Fintype ι] {J : ι → Type*} [∀ a, Fintype (J a)] {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) {I : ι → Finset σ} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ} (hne : ∃ lam, IsSparseSOSFeasible k₁ I g f_a lam)
    (hbdd : BddAbove {lam : ℝ | IsSparseSOSFeasible k₂ I g f_a lam}) :
    sparseSOSVal k₁ I g f_a ≤ sparseSOSVal k₂ I g f_a := csSup_le_csSup hbdd hne fun _ h ↦ h.mono hk

theorem IsSparseMomentFeasible.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {I : ι → Finset σ}
    {J : ι → Type*} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ} (hg₁ : ∀ a j, polyHalfDegree (g a j) ≤ k₁)
    (hL : IsSparseMomentFeasible k₂ I g L) : IsSparseMomentFeasible k₁ I g L :=
  ⟨hg₁, fun a ↦ posSemidef_momentMatrix_iff.mpr fun p hp ↦
      posSemidef_momentMatrix_iff.mp (hL.2.1 a) p (hp.mono hk),
    fun a j ↦ posSemidef_localizingMatrix_iff.mpr fun p hp ↦
      posSemidef_localizingMatrix_iff.mp (hL.2.2.1 a j) p (hp.mono (Nat.sub_le_sub_right hk _)),
    hL.2.2.2.1, fun a b p_a p_b hdeg heq ↦ hL.2.2.2.2 a b p_a p_b (hdeg.trans (by omega)) heq⟩

theorem sparseMomentVal_mono [Fintype ι] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {I : ι → Finset σ} {J : ι → Type*} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ} (hg₁ : ∀ a j, polyHalfDegree (g a j) ≤ k₁)
    (hne : ∃ L, IsSparseMomentFeasible k₂ I g L)
    (hbdd : BddBelow {r : ℝ | ∃ L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ,
      IsSparseMomentFeasible k₁ I g L ∧ r = ∑ a, L a (f_a a)}) :
    sparseMomentVal k₁ I g f_a ≤ sparseMomentVal k₂ I g f_a :=
  let ⟨L₀, hL₀⟩ := hne
  csInf_le_csInf hbdd ⟨_, L₀, hL₀, rfl⟩ fun _ ⟨L, hL, hr⟩ ↦ ⟨L, hL.mono hk hg₁, hr⟩

theorem IsSparseEqSOSFeasible.mono [Fintype ι] {J H : ι → Type*} [∀ a, Fintype (J a)]
    [∀ a, Fintype (H a)] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {I : ι → Finset σ}
    {g : ∀ a, J a → MvPolynomial (I a) ℝ} {h : ∀ a, H a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ} {lam : ℝ} (hSOS : IsSparseEqSOSFeasible k₁ I g h f_a lam) :
    IsSparseEqSOSFeasible k₂ I g h f_a lam :=
  let ⟨p, τ, hp, hτ, heq⟩ := hSOS
  ⟨p, τ, fun a ↦ (hp a).mono (by omega), fun a e ↦ (hτ a e).trans (by omega), heq⟩

theorem sparseEqSOSVal_mono [Fintype ι] {J H : ι → Type*} [∀ a, Fintype (J a)]
    [∀ a, Fintype (H a)] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {I : ι → Finset σ}
    {g : ∀ a, J a → MvPolynomial (I a) ℝ} {h : ∀ a, H a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ} (hne : ∃ lam, IsSparseEqSOSFeasible k₁ I g h f_a lam)
    (hbdd : BddAbove {lam : ℝ | IsSparseEqSOSFeasible k₂ I g h f_a lam}) :
    sparseEqSOSVal k₁ I g h f_a ≤ sparseEqSOSVal k₂ I g h f_a :=
  csSup_le_csSup hbdd hne fun _ h ↦ h.mono hk

theorem IsSparseEqMomentFeasible.mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {I : ι → Finset σ}
    {J H : ι → Type*} {g : ∀ a, J a → MvPolynomial (I a) ℝ} {h : ∀ a, H a → MvPolynomial (I a) ℝ}
    {L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ} (hg₁ : ∀ a j, polyHalfDegree (g a j) ≤ k₁)
    (hL : IsSparseEqMomentFeasible k₂ I g h L) : IsSparseEqMomentFeasible k₁ I g h L :=
  ⟨hL.1.mono hk hg₁, fun a e p hp ↦ hL.2 a e p (hp.trans (by omega))⟩

theorem sparseEqMomentVal_mono [Fintype ι] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {I : ι → Finset σ} {J H : ι → Type*} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {h : ∀ a, H a → MvPolynomial (I a) ℝ} {f_a : ∀ a, MvPolynomial (I a) ℝ}
    (hg₁ : ∀ a j, polyHalfDegree (g a j) ≤ k₁) (hne : ∃ L, IsSparseEqMomentFeasible k₂ I g h L)
    (hbdd : BddBelow {r : ℝ | ∃ L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ,
      IsSparseEqMomentFeasible k₁ I g h L ∧ r = ∑ a, L a (f_a a)}) :
    sparseEqMomentVal k₁ I g h f_a ≤ sparseEqMomentVal k₂ I g h f_a :=
  let ⟨L₀, hL₀⟩ := hne
  csInf_le_csInf hbdd ⟨_, L₀, hL₀, rfl⟩ fun _ ⟨L, hL, hr⟩ ↦ ⟨L, hL.mono hk hg₁, hr⟩

end WeakDualityAndMonotonicity

/-! ### Comparison with Dense Relaxations -/

section DenseComparison

variable {σ ι : Type*}

/-- Pulling back a dense PSD moment functional along `cliqueLift I a` yields a sparse family. -/
theorem isSparseMomentFeasible_comp_cliqueLift [Finite σ] {k : ℕ} {I : ι → Finset σ}
    {J : ι → Type*} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    (hg : ∀ a j, polyHalfDegree (g a j) ≤ k) {L_dense : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL1 : L_dense 1 = 1) (hM : (momentMatrix k L_dense).PosSemidef)
    (hLoc : ∀ a j, (localizingMatrix (k - polyHalfDegree (g a j))
      (cliqueLift I a (g a j)) L_dense).PosSemidef) :
    IsSparseMomentFeasible k I g (fun a ↦ L_dense.comp (cliqueLift I a).toLinearMap) := by
  refine ⟨hg, fun a ↦ ?_, fun a j ↦ ?_, fun _ ↦ by simp [hL1], fun _ _ _ _ _ heq ↦ by simp [heq]⟩
  · refine posSemidef_momentMatrix_iff.mpr fun p hp ↦ ?_
    obtain ⟨m, q, hq, rfl⟩ := hp
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_sum]
    simpa [map_pow] using posSemidef_momentMatrix_iff.mp hM _
      ⟨m, fun i ↦ cliqueLift I a (q i), fun i ↦ (totalDegree_cliqueLift_le _ _ _).trans (hq i), rfl⟩
  · refine posSemidef_localizingMatrix_iff.mpr fun p hp ↦ ?_
    obtain ⟨m, q, hq, rfl⟩ := hp
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    simpa [map_sum, map_pow] using posSemidef_localizingMatrix_iff.mp (hLoc a j) _
      ⟨m, fun i ↦ cliqueLift I a (q i), fun i ↦ (totalDegree_cliqueLift_le _ _ _).trans (hq i), rfl⟩

/-- **Dense Relaxation Comparison (Inequality Hierarchy)**. -/
theorem sparseMomentVal_le_dense [Finite σ] [Fintype ι] {k : ℕ} {I : ι → Finset σ}
    {J : ι → Type*} {g : ∀ a, J a → MvPolynomial (I a) ℝ} {f_a : ∀ a, MvPolynomial (I a) ℝ}
    (hg : ∀ a j, polyHalfDegree (g a j) ≤ k)
    (hbdd : BddBelow {r : ℝ | ∃ L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ,
      IsSparseMomentFeasible k I g L ∧ r = ∑ a, L a (f_a a)})
    {L_dense : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL1 : L_dense 1 = 1)
    (hM : (momentMatrix k L_dense).PosSemidef) (hLoc : ∀ a j, (localizingMatrix
      (k - polyHalfDegree (g a j)) (cliqueLift I a (g a j)) L_dense).PosSemidef) :
    sparseMomentVal k I g f_a ≤ L_dense (∑ a, cliqueLift I a (f_a a)) :=
  csInf_le hbdd ⟨_, isSparseMomentFeasible_comp_cliqueLift hg hL1 hM hLoc, by simp [map_sum]⟩

/-- Pullback of a dense moment functional with equality vanishing to `IsSparseEqMomentFeasible`. -/
theorem isSparseEqMomentFeasible_comp_cliqueLift [Finite σ] {k : ℕ} {I : ι → Finset σ}
    {J H : ι → Type*} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {h : ∀ a, H a → MvPolynomial (I a) ℝ} (hg : ∀ a j, polyHalfDegree (g a j) ≤ k)
    {L_dense : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL1 : L_dense 1 = 1)
    (hM : (momentMatrix k L_dense).PosSemidef)
    (hLoc : ∀ a j, (localizingMatrix (k - polyHalfDegree (g a j))
      (cliqueLift I a (g a j)) L_dense).PosSemidef)
    (hEq : ∀ a e (p : MvPolynomial σ ℝ),
      p.totalDegree + (cliqueLift I a (h a e)).totalDegree ≤ 2 * k →
      L_dense (p * cliqueLift I a (h a e)) = 0) :
    IsSparseEqMomentFeasible k I g h (fun a ↦ L_dense.comp (cliqueLift I a).toLinearMap) :=
  ⟨isSparseMomentFeasible_comp_cliqueLift hg hL1 hM hLoc, fun a e p hp ↦ by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    exact hEq a e (cliqueLift I a p) (by simpa [totalDegree_cliqueLift] using hp)⟩

/-- **Dense Relaxation Comparison (Equality + Inequality Hierarchy)**. -/
theorem sparseEqMomentVal_le_dense [Finite σ] [Fintype ι] {k : ℕ} {I : ι → Finset σ}
    {J H : ι → Type*} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {h : ∀ a, H a → MvPolynomial (I a) ℝ} {f_a : ∀ a, MvPolynomial (I a) ℝ}
    (hg : ∀ a j, polyHalfDegree (g a j) ≤ k)
    (hbdd : BddBelow {r : ℝ | ∃ L : ∀ a, MvPolynomial (I a) ℝ →ₗ[ℝ] ℝ,
      IsSparseEqMomentFeasible k I g h L ∧ r = ∑ a, L a (f_a a)})
    {L_dense : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL1 : L_dense 1 = 1)
    (hM : (momentMatrix k L_dense).PosSemidef)
    (hLoc : ∀ a j, (localizingMatrix (k - polyHalfDegree (g a j))
      (cliqueLift I a (g a j)) L_dense).PosSemidef)
    (hEq : ∀ a e (p : MvPolynomial σ ℝ),
      p.totalDegree + (cliqueLift I a (h a e)).totalDegree ≤ 2 * k →
      L_dense (p * cliqueLift I a (h a e)) = 0) :
    sparseEqMomentVal k I g h f_a ≤ L_dense (∑ a, cliqueLift I a (f_a a)) :=
  csInf_le hbdd ⟨_, isSparseEqMomentFeasible_comp_cliqueLift hg hL1 hM hLoc hEq, by simp [map_sum]⟩

/-- Every sparse SOS certificate lifts to a dense truncated quadratic-module certificate. -/
theorem memTruncatedQuadraticModule_sigma_of_isSparseSOSFeasible [Fintype ι] {J : ι → Type*}
    [∀ a, Fintype (J a)] {k : ℕ} {I : ι → Finset σ} {g : ∀ a, J a → MvPolynomial (I a) ℝ}
    {f_a : ∀ a, MvPolynomial (I a) ℝ} {lam : ℝ} (hSOS : IsSparseSOSFeasible k I g f_a lam) :
    MvPolynomial.MemTruncatedQuadraticModule (2 * k)
      (fun aj : Σ a, J a ↦ cliqueLift I aj.1 (g aj.1 aj.2))
      (∑ a, cliqueLift I a (f_a a) - C lam) := by
  classical
  obtain ⟨p, hp, heq⟩ := hSOS
  rw [heq]
  have hlift_mem : ∀ a : ι, MvPolynomial.MemTruncatedQuadraticModule (2 * k)
      (fun aj : Σ b, J b ↦ cliqueLift I aj.1 (g aj.1 aj.2)) (cliqueLift I a (p a)) := by
    intro a
    obtain ⟨s₀, s, ⟨m₀, q₀, hq₀, hs₀⟩, hs, hpa⟩ := hp a
    have hs₀_lift : cliqueLift I a s₀ = ∑ i : Fin m₀, (cliqueLift I a (q₀ i)) ^ 2 := by
      rw [hs₀, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    refine ⟨cliqueLift I a s₀, fun aj ↦ if h : aj.1 = a then cliqueLift I a (s (h ▸ aj.2)) else 0,
      ⟨m₀, fun i ↦ cliqueLift I a (q₀ i),
        fun i ↦ (Nat.mul_le_mul_left 2 (totalDegree_cliqueLift_le _ _ _)).trans (hq₀ i),
        hs₀_lift⟩,
      fun aj ↦ ?_, ?_⟩
    · by_cases haj : aj.1 = a
      · rcases aj with ⟨b, j⟩
        dsimp only at haj
        subst haj
        obtain ⟨m, q, hq, hsj⟩ := hs j
        refine ⟨m, fun i ↦ cliqueLift I b (q i), fun i ↦ ?_, by simp [hsj, map_sum, map_pow]⟩
        calc 2 * (cliqueLift I b (q i)).totalDegree + (cliqueLift I b (g b j)).totalDegree
            ≤ 2 * (q i).totalDegree + (g b j).totalDegree :=
              add_le_add (Nat.mul_le_mul_left 2 (totalDegree_cliqueLift_le _ _ _))
                (totalDegree_cliqueLift_le _ _ _)
          _ ≤ 2 * k := hq i
      · simp only [haj, ↓reduceDIte]
        exact ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩
    · rw [hpa, map_add, map_sum]
      congr 1
      rw [Fintype.sum_sigma]
      simp_rw [map_mul]
      symm
      refine (Finset.sum_eq_single a (fun b _ hba ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ a)).elim)).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      · simp [hba]
      · dsimp only
        split_ifs with h
        · rfl
        · exact (h rfl).elim
  have hsum_mem : ∀ t : Finset ι, MvPolynomial.MemTruncatedQuadraticModule (2 * k)
      (fun aj : Σ b, J b ↦ cliqueLift I aj.1 (g aj.1 aj.2))
      (∑ a ∈ t, cliqueLift I a (p a)) := fun t ↦ by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact MvPolynomial.memTruncatedQuadraticModule_zero _ _
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      simpa only [max_self] using memTruncatedQuadraticModule_add (hlift_mem a) ih
  exact hsum_mem Finset.univ

end DenseComparison

/-! ### Asymptotic Convergence of CSSOS Hierarchies -/

section Convergence

private lemma tendsto_of_eps_sandwich {f : ℕ → ℝ} {v : ℝ}
    (h : ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, v - ε / 2 ≤ f k ∧ f k ≤ v) :
    Tendsto f atTop (nhds v) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := h ε hε
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := hk₀ k hk
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hup)]
  linarith

private lemma tendsto_sSup_of_eps_attained {v : ℝ} {S : ℕ → Set ℝ}
    (hup : ∀ k (lam : ℝ), lam ∈ S k → lam ≤ v)
    (hlow : ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, v - ε / 2 ∈ S k) :
    Tendsto (fun k : ℕ ↦ sSup (S k)) atTop (nhds v) :=
  tendsto_of_eps_sandwich fun ε hε ↦ let ⟨k₀, hk₀⟩ := hlow ε hε
    ⟨k₀, fun k hk ↦ ⟨le_csSup ⟨v, hup k⟩ (hk₀ k hk), csSup_le ⟨_, hk₀ k hk⟩ (hup k)⟩⟩

private lemma tendsto_sInf_of_sos_sandwich {v : ℝ} {mom : ℕ → ℝ} {S : ℕ → Set ℝ}
    (hup : ∀ k (lam : ℝ), lam ∈ S k → lam ≤ v)
    (hlow : ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, v - ε / 2 ∈ S k ∧ sSup (S k) ≤ mom k ∧ mom k ≤ v) :
    Tendsto mom atTop (nhds v) :=
  tendsto_of_eps_sandwich fun ε hε ↦
    let ⟨k₀, hk₀⟩ := hlow ε hε
    ⟨k₀, fun k hk ↦
      let ⟨hm, hsm, hmv⟩ := hk₀ k hk
      ⟨(le_csSup ⟨v, hup k⟩ hm).trans hsm, hmv⟩⟩

private lemma sInf_eval_attained {σ : Type*} {K : Set (σ → ℝ)} (hK : IsCompact K)
    (hne : K.Nonempty) (f : MvPolynomial σ ℝ) : ∃ x₀ ∈ K,
    sInf {r : ℝ | ∃ x ∈ K, r = eval x f} = eval x₀ f ∧
    ∀ x ∈ K, sInf {r : ℝ | ∃ x ∈ K, r = eval x f} ≤ eval x f := by
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (MvPolynomial.continuous_eval f).continuousOn
  have heq : sInf {r : ℝ | ∃ x ∈ K, r = eval x f} = eval x₀ f :=
    IsLeast.csInf_eq ⟨⟨x₀, hx₀, rfl⟩, fun _ ⟨x, hx, hr⟩ ↦ hr ▸ hmin hx⟩
  exact ⟨x₀, hx₀, heq, fun x hx ↦ heq ▸ hmin hx⟩

private lemma sum_cliqueLift_sub_C {σ ι : Type*} [Fintype ι] [DecidableEq ι] (I : ι → Finset σ)
    (f_a : ∀ a, MvPolynomial (I a) ℝ) (a₀ : ι) (lam : ℝ) :
    ∑ a, cliqueLift I a (f_a a) - C lam =
      ∑ a, cliqueLift I a (f_a a - if a = a₀ then C lam else 0) := by
  simp only [map_sub, Finset.sum_sub_distrib, apply_ite (cliqueLift I _), map_zero, cliqueLift_C,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sparseSOS_attains_eps {σ ι : Type*} [Finite σ] [Fintype ι] [Nonempty ι]
    {T : SimpleGraph ι} {I : ι → Finset σ} (hDecomp : IsCorrelativeSparsityDecomp T I)
    {J : ι → Type*} [∀ a, Fintype (J a)] (g : ∀ a, J a → MvPolynomial (I a) ℝ)
    (hArch : IsCliqueArchimedean g) (f_a : ∀ a, MvPolynomial (I a) ℝ)
    (hmin : ∀ x ∈ sparseFeasible I g, sparseOptVal I g f_a ≤ eval x (∑ a, cliqueLift I a (f_a a)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, IsSparseSOSFeasible k I g f_a (sparseOptVal I g f_a - δ) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  let lam := sparseOptVal I g f_a - δ
  have hf_sub := sum_cliqueLift_sub_C I f_a a₀ lam
  obtain ⟨q, hq_mem, hq_eq⟩ := sparse_putinar hDecomp g hArch
    (fun a ↦ f_a a - if a = a₀ then C lam else 0) rfl fun x hx ↦ by
      rw [← hf_sub, map_sub, eval_C, sub_pos]
      linarith [hmin x hx]
  choose d hd using
    fun a ↦ exists_memTruncatedQuadraticModule_of_mem_quadraticModuleClosure (hq_mem a)
  refine ⟨Finset.univ.sup fun a : ι ↦ (d a + 1) / 2, fun k hk ↦ ⟨q, fun a ↦ ?_, hf_sub.trans hq_eq⟩⟩
  have hda := Finset.le_sup (f := fun a : ι ↦ (d a + 1) / 2) (Finset.mem_univ a)
  exact (hd a).mono (by omega)

private lemma sparseEqSOS_attains_eps {σ ι : Type*} [Finite σ] [Fintype ι] [Nonempty ι]
    {T : SimpleGraph ι} {I : ι → Finset σ} (hDecomp : IsCorrelativeSparsityDecomp T I)
    {J H : ι → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (H a)]
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ)
    (hArch : ∀ a, (AddSubmonoid.quadraticModuleClosure (Set.range (g a) ∪ Set.range (h a) ∪
      Set.range (fun e ↦ -h a e))).IsArchimedeanQuadraticModule)
    (f_a : ∀ a, MvPolynomial (I a) ℝ) (hmin : ∀ x ∈ sparseEqFeasible I g h,
      sparseEqOptVal I g h f_a ≤ eval x (∑ a, cliqueLift I a (f_a a))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, IsSparseEqSOSFeasible k I g h f_a (sparseEqOptVal I g h f_a - δ) := by
  classical
  obtain ⟨a₀⟩ := ‹Nonempty ι›
  let lam := sparseEqOptVal I g h f_a - δ
  have hf_sub := sum_cliqueLift_sub_C I f_a a₀ lam
  obtain ⟨q, τ, hq_mem, hq_eq⟩ := sparse_putinar_with_eq hDecomp g h hArch
    (fun a ↦ f_a a - if a = a₀ then C lam else 0) rfl fun x hx ↦ by
      rw [← hf_sub, map_sub, eval_C, sub_pos]
      linarith [hmin x hx]
  choose d hd using
    fun a ↦ exists_memTruncatedQuadraticModule_of_mem_quadraticModuleClosure (hq_mem a)
  let kd := Finset.univ.sup fun a : ι ↦ (d a + 1) / 2
  let kτ := Finset.univ.sup fun a : ι ↦ Finset.univ.sup fun e : H a ↦
    ((τ a e * h a e).totalDegree + 1) / 2
  have hsum_eq : ∀ a : ι, ∑ e ∈ (τ a).support, τ a e * h a e = ∑ e : H a, τ a e * h a e :=
    fun a ↦ Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ by
      rw [Finsupp.notMem_support_iff.mp he, zero_mul]
  refine ⟨max kd kτ, fun k hk ↦ ⟨q, fun a e ↦ τ a e, fun a ↦ ?_, fun a e ↦ ?_, ?_⟩⟩
  · have hda := Finset.le_sup (f := fun a : ι ↦ (d a + 1) / 2) (Finset.mem_univ a)
    have hle := (le_max_left kd kτ).trans hk
    exact (hd a).mono (by omega)
  · have h1 := Finset.le_sup (f := fun e : H a ↦ ((τ a e * h a e).totalDegree + 1) / 2)
      (Finset.mem_univ e)
    have h2 := Finset.le_sup (f := fun a : ι ↦ Finset.univ.sup fun e : H a ↦
      ((τ a e * h a e).totalDegree + 1) / 2) (Finset.mem_univ a)
    have hle := (le_max_right kd kτ).trans hk
    dsimp only at *
    omega
  · simp_rw [← hsum_eq]
    exact hf_sub.trans hq_eq

/-- Under clique-Archimedeanness and nonemptiness, any scalar `lam < sparseOptVal I g f_a` is
certified by `IsSparseSOSFeasible k I g f_a lam` for all sufficiently large `k ≥ k₀`. -/
theorem exists_isSparseSOSFeasible_of_lt_sparseOptVal {σ ι : Type*} [Finite σ] [Fintype ι]
    [Nonempty ι] {T : SimpleGraph ι} {I : ι → Finset σ}
    (hDecomp : IsCorrelativeSparsityDecomp T I)
    {J : ι → Type*} [∀ a, Fintype (J a)] (g : ∀ a, J a → MvPolynomial (I a) ℝ)
    (hArch : IsCliqueArchimedean g) (hne : (sparseFeasible I g).Nonempty)
    (f_a : ∀ a, MvPolynomial (I a) ℝ) {lam : ℝ} (hlam : lam < sparseOptVal I g f_a) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, IsSparseSOSFeasible k I g f_a lam := by
  obtain ⟨_, _, _, hmin⟩ := sInf_eval_attained
    (isCompact_sparseFeasible hDecomp.2.1 hArch) hne (∑ a, cliqueLift I a (f_a a))
  have hsub : sparseOptVal I g f_a - (sparseOptVal I g f_a - lam) = lam := sub_sub_cancel _ _
  rw [← hsub]
  exact sparseSOS_attains_eps hDecomp g hArch f_a hmin (sub_pos.mpr hlam)

/-- Under equality-augmented clique-Archimedeanness and nonemptiness, any scalar
`lam < sparseEqOptVal I g h f_a` is certified by `IsSparseEqSOSFeasible k I g h f_a lam` for all
sufficiently large `k ≥ k₀`. -/
theorem exists_isSparseEqSOSFeasible_of_lt_sparseEqOptVal {σ ι : Type*} [Finite σ] [Fintype ι]
    [Nonempty ι] {T : SimpleGraph ι} {I : ι → Finset σ}
    (hDecomp : IsCorrelativeSparsityDecomp T I)
    {J H : ι → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (H a)]
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ)
    (hArch : ∀ a, (AddSubmonoid.quadraticModuleClosure (Set.range (g a) ∪ Set.range (h a) ∪
      Set.range (fun e ↦ -h a e))).IsArchimedeanQuadraticModule)
    (hne : (sparseEqFeasible I g h).Nonempty)
    (f_a : ∀ a, MvPolynomial (I a) ℝ) {lam : ℝ} (hlam : lam < sparseEqOptVal I g h f_a) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, IsSparseEqSOSFeasible k I g h f_a lam := by
  obtain ⟨_, _, _, hmin⟩ := sInf_eval_attained
    (isCompact_sparseEqFeasible hDecomp.2.1 hArch) hne (∑ a, cliqueLift I a (f_a a))
  have hsub : sparseEqOptVal I g h f_a - (sparseEqOptVal I g h f_a - lam) = lam :=
    sub_sub_cancel _ _
  rw [← hsub]
  exact sparseEqSOS_attains_eps hDecomp g h hArch f_a hmin (sub_pos.mpr hlam)

private noncomputable def degSupBound {ι : Type*} [Fintype ι] {σ : Type*} {I : ι → Finset σ}
    {J : ι → Type*} [∀ a, Fintype (J a)] (g : ∀ a, J a → MvPolynomial (I a) ℝ)
    (f_a : ∀ a, MvPolynomial (I a) ℝ) (kd : ℕ) : ℕ :=
  max (Finset.univ.sup fun a : ι ↦ polyHalfDegree (f_a a))
    (max (Finset.univ.sup fun a : ι ↦ Finset.univ.sup fun j : J a ↦ polyHalfDegree (g a j)) kd)

private lemma deg_bounds_sup {ι : Type*} [Fintype ι] {σ : Type*} {I : ι → Finset σ}
    {J : ι → Type*} [∀ a, Fintype (J a)] (g : ∀ a, J a → MvPolynomial (I a) ℝ)
    (f_a : ∀ a, MvPolynomial (I a) ℝ) (kd k : ℕ) (hk : degSupBound g f_a kd ≤ k) :
    (∀ a, polyHalfDegree (f_a a) ≤ k) ∧ (∀ a j, polyHalfDegree (g a j) ≤ k) ∧ kd ≤ k :=
  ⟨fun a ↦ (Finset.le_sup (f := fun a : ι ↦ polyHalfDegree (f_a a)) (Finset.mem_univ a)).trans
      ((le_max_left _ _).trans hk),
   fun a j ↦ ((Finset.le_sup (f := fun j : J a ↦ polyHalfDegree (g a j)) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun a : ι ↦ Finset.univ.sup fun j : J a ↦ polyHalfDegree (g a j))
        (Finset.mem_univ a))).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hk),
   ((le_max_right _ _).trans (le_max_right _ _)).trans hk⟩

/-- **CSSOS Dual Convergence Theorem**. -/
theorem tendsto_sparseSOSVal {σ ι : Type*} [Finite σ] [Fintype ι] [Nonempty ι]
    {T : SimpleGraph ι} {I : ι → Finset σ} (hDecomp : IsCorrelativeSparsityDecomp T I)
    {J : ι → Type*} [∀ a, Fintype (J a)] (g : ∀ a, J a → MvPolynomial (I a) ℝ)
    (hArch : IsCliqueArchimedean g) (hne : (sparseFeasible I g).Nonempty)
    (f_a : ∀ a, MvPolynomial (I a) ℝ) :
    Tendsto (fun k : ℕ ↦ sparseSOSVal k I g f_a) atTop (nhds (sparseOptVal I g f_a)) := by
  obtain ⟨x_opt, hx_opt, hf_opt, hmin⟩ := sInf_eval_attained
    (isCompact_sparseFeasible hDecomp.2.1 hArch) hne (∑ a, cliqueLift I a (f_a a))
  exact tendsto_sSup_of_eps_attained (fun _ _ hl ↦ (sparseOptVal_def I g f_a ▸ hf_opt) ▸
      sparseSOS_le_eval_of_mem_sparseFeasible hl hx_opt)
    fun ε hε ↦ sparseSOS_attains_eps hDecomp g hArch f_a hmin (half_pos hε)

/-- **CSSOS Primal Convergence Theorem**. -/
theorem tendsto_sparseMomentVal {σ ι : Type*} [Finite σ] [Fintype ι] [Nonempty ι]
    {T : SimpleGraph ι} {I : ι → Finset σ} (hDecomp : IsCorrelativeSparsityDecomp T I)
    {J : ι → Type*} [∀ a, Finite (J a)] (g : ∀ a, J a → MvPolynomial (I a) ℝ)
    (hArch : IsCliqueArchimedean g) (hne : (sparseFeasible I g).Nonempty)
    (f_a : ∀ a, MvPolynomial (I a) ℝ) :
    Tendsto (fun k : ℕ ↦ sparseMomentVal k I g f_a) atTop (nhds (sparseOptVal I g f_a)) := by
  classical
  let _ : ∀ a, Fintype (J a) := fun a ↦ Fintype.ofFinite (J a)
  obtain ⟨x_opt, hx_opt, hf_opt, hmin⟩ := sInf_eval_attained
    (isCompact_sparseFeasible hDecomp.2.1 hArch) hne (∑ a, cliqueLift I a (f_a a))
  refine tendsto_sInf_of_sos_sandwich
    (S := fun k ↦ {lam : ℝ | IsSparseSOSFeasible k I g f_a lam})
    (fun _ _ hl ↦ (sparseOptVal_def I g f_a ▸ hf_opt) ▸
      sparseSOS_le_eval_of_mem_sparseFeasible hl hx_opt) fun ε hε ↦ ?_
  obtain ⟨kd, hkd⟩ := sparseSOS_attains_eps hDecomp g hArch f_a hmin (half_pos hε)
  refine ⟨degSupBound g f_a kd, fun k hk ↦ ?_⟩
  obtain ⟨hk_f, hk_g, hk_d⟩ := deg_bounds_sup g f_a kd k hk
  have hk_SOS := hkd k hk_d
  exact ⟨hk_SOS, sparseSOSVal_le_sparseMomentVal hk_f ⟨_, hk_SOS⟩
      ⟨_, isSparseMomentFeasible_eval hk_g hx_opt⟩,
    (sparseOptVal_def I g f_a ▸ hf_opt).symm ▸ sparseMomentVal_le_eval_of_mem_sparseFeasible hk_g
      ⟨_, fun _ ⟨L, hL, hr⟩ ↦ hr ▸ sparseSOS_le_sparseMoment hk_f hL hk_SOS⟩ hx_opt⟩

/-- **Equality-Constrained CSSOS Dual Convergence Theorem**. -/
theorem tendsto_sparseEqSOSVal {σ ι : Type*} [Finite σ] [Fintype ι] [Nonempty ι]
    {T : SimpleGraph ι} {I : ι → Finset σ} (hDecomp : IsCorrelativeSparsityDecomp T I)
    {J H : ι → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (H a)]
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ)
    (hArch : ∀ a, (AddSubmonoid.quadraticModuleClosure (Set.range (g a) ∪ Set.range (h a) ∪
      Set.range (fun e ↦ -h a e))).IsArchimedeanQuadraticModule)
    (hne : (sparseEqFeasible I g h).Nonempty) (f_a : ∀ a, MvPolynomial (I a) ℝ) :
    Tendsto (fun k : ℕ ↦ sparseEqSOSVal k I g h f_a) atTop (nhds (sparseEqOptVal I g h f_a)) := by
  obtain ⟨x_opt, hx_opt, hf_opt, hmin⟩ := sInf_eval_attained
    (isCompact_sparseEqFeasible hDecomp.2.1 hArch) hne (∑ a, cliqueLift I a (f_a a))
  exact tendsto_sSup_of_eps_attained (fun _ _ hl ↦ (sparseEqOptVal_def I g h f_a ▸ hf_opt) ▸
      sparseEqSOS_le_eval_of_mem_sparseEqFeasible hl hx_opt)
    fun ε hε ↦ sparseEqSOS_attains_eps hDecomp g h hArch f_a hmin (half_pos hε)

/-- **Equality-Constrained CSSOS Primal Convergence Theorem**. -/
theorem tendsto_sparseEqMomentVal {σ ι : Type*} [Finite σ] [Fintype ι] [Nonempty ι]
    {T : SimpleGraph ι} {I : ι → Finset σ} (hDecomp : IsCorrelativeSparsityDecomp T I)
    {J H : ι → Type*} [∀ a, Finite (J a)] [∀ a, Finite (H a)]
    (g : ∀ a, J a → MvPolynomial (I a) ℝ) (h : ∀ a, H a → MvPolynomial (I a) ℝ)
    (hArch : ∀ a, (AddSubmonoid.quadraticModuleClosure (Set.range (g a) ∪ Set.range (h a) ∪
      Set.range (fun e ↦ -h a e))).IsArchimedeanQuadraticModule)
    (hne : (sparseEqFeasible I g h).Nonempty) (f_a : ∀ a, MvPolynomial (I a) ℝ) :
    Tendsto (fun k : ℕ ↦ sparseEqMomentVal k I g h f_a)
      atTop (nhds (sparseEqOptVal I g h f_a)) := by
  classical
  let _ : ∀ a, Fintype (J a) := fun a ↦ Fintype.ofFinite (J a)
  let _ : ∀ a, Fintype (H a) := fun a ↦ Fintype.ofFinite (H a)
  obtain ⟨x_opt, hx_opt, hf_opt, hmin⟩ := sInf_eval_attained
    (isCompact_sparseEqFeasible hDecomp.2.1 hArch) hne (∑ a, cliqueLift I a (f_a a))
  refine tendsto_sInf_of_sos_sandwich
    (S := fun k ↦ {lam : ℝ | IsSparseEqSOSFeasible k I g h f_a lam})
    (fun _ _ hl ↦ (sparseEqOptVal_def I g h f_a ▸ hf_opt) ▸
      sparseEqSOS_le_eval_of_mem_sparseEqFeasible hl hx_opt) fun ε hε ↦ ?_
  obtain ⟨kd, hkd⟩ := sparseEqSOS_attains_eps hDecomp g h hArch f_a hmin (half_pos hε)
  refine ⟨degSupBound g f_a kd, fun k hk ↦ ?_⟩
  obtain ⟨hk_f, hk_g, hk_d⟩ := deg_bounds_sup g f_a kd k hk
  have hk_SOS := hkd k hk_d
  exact ⟨hk_SOS, sparseEqSOSVal_le_sparseEqMomentVal hk_f ⟨_, hk_SOS⟩
      ⟨_, isSparseEqMomentFeasible_eval hk_g hx_opt⟩,
    (sparseEqOptVal_def I g h f_a ▸ hf_opt).symm ▸
      sparseEqMomentVal_le_eval_of_mem_sparseEqFeasible hk_g
        ⟨_, fun _ ⟨L, hL, hr⟩ ↦ hr ▸ sparseEqSOS_le_sparseEqMoment hk_f hL hk_SOS⟩ hx_opt⟩

end Convergence

end CSSOSHierarchy

/-! ### Concrete CSSOS Witnesses -/

section CSSOSWitnesses

/-- Positive `IsSparseMomentFeasible` witness on `boxCliques23` at `k = 1` via `![1/2, 0, -1/2]`. -/
theorem isSparseMomentFeasible_box_fin2_fin3_witness :
    let x : Fin 3 → ℝ := ![1 / 2, 0, -1 / 2]
    IsSparseMomentFeasible 1 boxCliques23 boxCliqueConstraints23
      (fun a ↦ (aeval (fun v : boxCliques23 a ↦ x v.val)).toLinearMap) := by
  intro x
  refine isSparseMomentFeasible_eval (fun a v ↦ ?_) (fun a v ↦ ?_)
  · rw [polyHalfDegree_le_iff, boxCliqueConstraints23_def]
    dsimp only
    rw [sub_eq_add_neg,
      show -(X v ^ 2 : MvPolynomial (boxCliques23 a) ℝ) = (-1 : ℝ) • X v ^ 2 by simp]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      ((MvPolynomial.totalDegree_smul_le _ _).trans (by simp)))
  · simp only [boxCliqueConstraints23_def, map_sub, map_one, map_pow, eval_X, sub_nonneg]
    have hx_le : ∀ i : Fin 3, x i ^ 2 ≤ 1 := fun i ↦ by
      fin_cases i
      · norm_num [x]
      · norm_num [x]
      · norm_num [x]
    exact hx_le v.val

/-- Positive `IsSparseSOSFeasible` witness on `boxCliques23` at `k = 1` for `X_0^2 + X_1^2 + X_2^2`.
-/
theorem isSparseSOSFeasible_box_fin2_fin3_witness :
    let x0 : boxCliques23 0 := ⟨0, by simp [boxCliques23_def]⟩
    let x1 : boxCliques23 0 := ⟨1, by simp [boxCliques23_def]⟩
    let y2 : boxCliques23 1 := ⟨2, by simp [boxCliques23_def]⟩
    let f_a : ∀ a : Fin 2, MvPolynomial (boxCliques23 a) ℝ :=
      fun a ↦ match a with
        | 0 => X x0 ^ 2 + X x1 ^ 2
        | 1 => X y2 ^ 2
    IsSparseSOSFeasible 1 boxCliques23 boxCliqueConstraints23 f_a 0 := by
  intro x0 x1 y2 f_a
  refine ⟨f_a, fun a ↦ ?_, by simp⟩
  fin_cases a
  · refine ⟨X x0 ^ 2 + X x1 ^ 2, fun _ ↦ 0, ?_,
      fun _ ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩, by simp [f_a]⟩
    exact (MvPolynomial.isSumOfSquaresOfDegree_sq (by simp)).add
      (MvPolynomial.isSumOfSquaresOfDegree_sq (by simp))
  · refine ⟨X y2 ^ 2, fun _ ↦ 0, MvPolynomial.isSumOfSquaresOfDegree_sq (by simp),
      fun _ ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩, by simp [f_a]⟩

/-- Positive `IsSparseEqMomentFeasible` witness on `boxCliques23` at `k = 1` with `X_1 = 0`. -/
theorem isSparseEqMomentFeasible_box_fin2_fin3_witness :
    let x : Fin 3 → ℝ := ![1 / 2, 0, -1 / 2]
    let h_a : ∀ a : Fin 2, Fin 1 → MvPolynomial (boxCliques23 a) ℝ :=
      fun a _ ↦ match a with
        | 0 => X ⟨1, by simp [boxCliques23_def]⟩
        | 1 => 0
    IsSparseEqMomentFeasible 1 boxCliques23 boxCliqueConstraints23 h_a
      (fun a ↦ (aeval (fun v : boxCliques23 a ↦ x v.val)).toLinearMap) := by
  intro x h_a
  refine ⟨isSparseMomentFeasible_box_fin2_fin3_witness, fun a e p _ ↦ ?_⟩
  fin_cases a
  · simp [h_a, x, AlgHom.toLinearMap_apply, aeval_eq_eval]
  · simp [h_a]

/-- Positive `IsSparseEqSOSFeasible` witness on `boxCliques23` at `k = 1` with `X_1 = 0`. -/
theorem isSparseEqSOSFeasible_box_fin2_fin3_witness :
    let x0 : boxCliques23 0 := ⟨0, by simp [boxCliques23_def]⟩
    let x1 : boxCliques23 0 := ⟨1, by simp [boxCliques23_def]⟩
    let y2 : boxCliques23 1 := ⟨2, by simp [boxCliques23_def]⟩
    let h_a : ∀ a : Fin 2, Fin 1 → MvPolynomial (boxCliques23 a) ℝ :=
      fun a _ ↦ match a with
        | 0 => X x1
        | 1 => 0
    let f_a : ∀ a : Fin 2, MvPolynomial (boxCliques23 a) ℝ :=
      fun a ↦ match a with
        | 0 => X x0 ^ 2 + X x1
        | 1 => X y2 ^ 2
    IsSparseEqSOSFeasible 1 boxCliques23 boxCliqueConstraints23 h_a f_a 0 := by
  intro x0 x1 y2 h_a f_a
  refine ⟨fun a ↦ match a with
      | 0 => X x0 ^ 2
      | 1 => X y2 ^ 2,
    fun a _ ↦ match a with
      | 0 => 1
      | 1 => 0,
    fun a ↦ ?_, fun a _ ↦ ?_, ?_⟩
  · fin_cases a
    · exact ⟨X x0 ^ 2, fun _ ↦ 0, MvPolynomial.isSumOfSquaresOfDegree_sq (by simp),
        fun _ ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩, by simp⟩
    · exact ⟨X y2 ^ 2, fun _ ↦ 0, MvPolynomial.isSumOfSquaresOfDegree_sq (by simp),
        fun _ ↦ ⟨0, Fin.elim0, fun i ↦ i.elim0, by simp⟩, by simp⟩
  · fin_cases a
    · simp [h_a]
    · simp [h_a]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp [f_a, h_a]

/-- Negative witness: mismatched separator evaluation on `X_1` fails `IsSparseMomentFeasible 1`. -/
theorem not_isSparseMomentFeasible_overlap_mismatch :
    let L : ∀ a : Fin 2, MvPolynomial (boxCliques23 a) ℝ →ₗ[ℝ] ℝ := fun a ↦
      match a with
      | 0 => (aeval (fun _ : boxCliques23 0 ↦ (0 : ℝ))).toLinearMap
      | 1 => (aeval (fun _ : boxCliques23 1 ↦ (1 : ℝ))).toLinearMap
    (∀ a, (momentMatrix 1 (L a)).PosSemidef) ∧
    (∀ a j, (localizingMatrix (1 - polyHalfDegree (boxCliqueConstraints23 a j))
      (boxCliqueConstraints23 a j) (L a)).PosSemidef) ∧
    (∀ a, L a 1 = 1) ∧ ¬ IsSparseMomentFeasible 1 boxCliques23 boxCliqueConstraints23 L := by
  intro L
  refine ⟨fun a ↦ ?_, fun a v ↦ ?_, fun a ↦ ?_, fun hfeas ↦ ?_⟩
  · fin_cases a
    · exact posSemidef_momentMatrix_eval 1 _
    · exact posSemidef_momentMatrix_eval 1 _
  · fin_cases a
    · exact posSemidef_localizingMatrix_eval_of_nonneg _ (by simp [boxCliqueConstraints23_def])
    · exact posSemidef_localizingMatrix_eval_of_nonneg _ (by simp [boxCliqueConstraints23_def])
  · fin_cases a
    · simp [L]
    · simp [L]
  · have heq := hfeas.2.2.2.2 0 1 (X ⟨1, by simp [boxCliques23_def]⟩)
      (X ⟨1, by simp [boxCliques23_def]⟩) (by simp) (by simp)
    simp [L] at heq

end CSSOSWitnesses

end Optimization.SumOfSquares
