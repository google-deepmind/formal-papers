module

public import PaperLib.Optimization.SumOfSquares.LasserreDuality
public import PaperLib.Optimization.Conic.VolumeLP

import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Dense Lasserre Moment–SOS Hierarchy and Putinar Convergence

This module develops the dense Lasserre semidefinite programming (moment/SOS) hierarchy for
constrained polynomial optimization problems (POPs) on basic closed semialgebraic sets over `ℝ`:

1. **Polynomial optimization problems**: the feasible set
   `popFeasible g = basicClosedSet (Set.range g)` and optimal value
   `popOptVal f g = sInf ((fun x ↦ eval x f) '' popFeasible g)`, together with
   closedness, compactness under Archimedean quadratic modules, and attainment on compact nonempty
   feasible sets.
2. **Dense Lasserre primal `(P_k)` and dual `(D_k)`**: moment-matrix and localizing-matrix
   feasibility `IsLasserreMomentFeasible k g L`, primal moment relaxation value
   `lasserreMomentVal k f g`, bounded-degree SOS dual feasibility `IsLasserreSOSFeasible k f g lam`,
   canonical bridges `isLasserreMomentFeasible_iff_isMomentSDPRelaxFeasible` and
   `isLasserreSOSFeasible_iff_isPutinarSOSLowerBound`, the Gram-matrix PSD characterization
   `isLasserreSOSFeasible_iff_exists_posSemidef`, the bridge to
   `MvPolynomial.MemTruncatedQuadraticModule`, and dual relaxation value `lasserreSOSVal k f g`.
3. **Point evaluation, weak duality, and hierarchy monotonicity**: feasibility of point evaluations
   `(aeval x).toLinearMap`, weak duality `lasserreSOS_le_moment` and
   `lasserreSOSVal_le_lasserreMomentVal`, upper bounding `popOptVal`, and degree monotonicity
   for moment and localizing submatrices as well as relaxation values.
4. **Putinar convergence**: under `[Finite σ]`, Archimedeanness of
   `AddSubmonoid.quadraticModuleClosure (Set.range g)`, and nonemptiness of `popFeasible g`, both
   `lasserreSOSVal k f g` and `lasserreMomentVal k f g` converge to `popOptVal f g` as `k → ∞`.
5. **Nontrivial `Fin 2` witnesses**: exact finite convergence at `k = 1` for `X 0 ^ 2 + X 1 ^ 2`
   on the unit box `[-1, 1]^2` (`popOptVal = lasserreSOSVal 1 = lasserreMomentVal 1 = 0`),
   together with sharpness/negative witnesses for SOS over-certification and infeasible moment
   functionals.

## Main declarations

- `Optimization.SumOfSquares.popFeasible`,
  `Optimization.SumOfSquares.popOptVal`,
  `Optimization.SumOfSquares.isGLB_popOptVal_of_isCompact`,
  `Optimization.SumOfSquares.exists_eval_eq_popOptVal_of_isCompact`.
- `Optimization.SumOfSquares.IsLasserreMomentFeasible`,
  `Optimization.SumOfSquares.isLasserreMomentFeasible_iff_isMomentSDPRelaxFeasible`,
  `Optimization.SumOfSquares.lasserreMomentVal`,
  `Optimization.SumOfSquares.IsLasserreSOSFeasible`,
  `Optimization.SumOfSquares.isLasserreSOSFeasible_iff_isPutinarSOSLowerBound`,
  `Optimization.SumOfSquares.isLasserreSOSFeasible_iff_exists_posSemidef`,
  `Optimization.SumOfSquares.isLasserreSOSFeasible_of_memTruncatedQuadraticModule`,
  `Optimization.SumOfSquares.isLasserreSOSFeasible_iff_memTruncatedQuadraticModule`,
  `Optimization.SumOfSquares.lasserreSOSVal`.
- `Optimization.SumOfSquares.isLasserreMomentFeasible_eval`,
  `Optimization.SumOfSquares.lasserreSOS_le_moment`,
  `Optimization.SumOfSquares.lasserreSOS_le_eval`,
  `Optimization.SumOfSquares.lasserreSOSVal_le_lasserreMomentVal`,
  `Optimization.SumOfSquares.lasserreMomentVal_le_popOptVal`,
  `Optimization.SumOfSquares.lasserreSOSVal_le_popOptVal`,
  `Optimization.SumOfSquares.IsLasserreMomentFeasible.mono`,
  `Optimization.SumOfSquares.IsLasserreSOSFeasible.mono`,
  `Optimization.SumOfSquares.lasserreMomentVal_mono`,
  `Optimization.SumOfSquares.lasserreSOSVal_mono`.
- `Optimization.SumOfSquares.exists_isLasserreSOSFeasible_of_forall_eval_pos`,
  `Optimization.SumOfSquares.tendsto_lasserreSOSVal`,
  `Optimization.SumOfSquares.tendsto_lasserreMomentVal`.
- `Optimization.SumOfSquares.isArchimedeanQuadraticModule_unitBox_fin2`,
  `Optimization.SumOfSquares.popOptVal_unitBox_sumSq_fin2`,
  `Optimization.SumOfSquares.lasserreSOSVal_unitBox_sumSq_fin2`,
  `Optimization.SumOfSquares.lasserreMomentVal_unitBox_sumSq_fin2`,
  `Optimization.SumOfSquares.not_isLasserreSOSFeasible_unitBox_sumSq_fin2`,
  `Optimization.SumOfSquares.not_isLasserreMomentFeasible_neg_eval_zero_fin2`,
  `Optimization.SumOfSquares.not_isLasserreMomentFeasible_eval_two_zero_fin2`.

## References

* Llorenç Balada Gaggioli, Didier Henrion, Milan Korda, *Global optimization of low-rank
  polynomials*, arXiv:2512.08394 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MvPolynomial Set Topology
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Polynomial optimization feasible set and optimal value -/

section POP

variable {σ : Type*} {m : ℕ}

/-- The feasible set `{x : σ → ℝ | ∀ j : Fin m, 0 ≤ eval x (g j)}` of a constrained polynomial
optimization problem with constraint family `g : Fin m → MvPolynomial σ ℝ`. -/
@[expose] def popFeasible (g : Fin m → MvPolynomial σ ℝ) : Set (σ → ℝ) :=
  basicClosedSet (Set.range g)

/-- Definitional formula for `Optimization.SumOfSquares.popFeasible`. -/
theorem popFeasible_def (g : Fin m → MvPolynomial σ ℝ) :
    popFeasible g = basicClosedSet (Set.range g) := rfl

/-- Membership characterization for `Optimization.SumOfSquares.popFeasible`. -/
@[simp, grind =] theorem mem_popFeasible_iff {g : Fin m → MvPolynomial σ ℝ} {x : σ → ℝ} :
    x ∈ popFeasible g ↔ ∀ j : Fin m, 0 ≤ eval x (g j) := by
  simp [popFeasible]

/-- Every polynomial optimization feasible set `popFeasible g` is closed in `σ → ℝ`. -/
theorem isClosed_popFeasible (g : Fin m → MvPolynomial σ ℝ) :
    IsClosed (popFeasible g) :=
  isClosed_basicClosedSet (Set.range g)

/-- If the quadratic module generated by `Set.range g` is Archimedean, then `popFeasible g` is
compact in `σ → ℝ`. -/
theorem isCompact_popFeasible {g : Fin m → MvPolynomial σ ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule) :
    IsCompact (popFeasible g) := by
  rw [popFeasible_def, ← basicClosedSet_quadraticModuleClosure (Set.range g)]
  exact hArch.isCompact_basicClosedSet

/-- Optimal value `sInf ((fun x ↦ eval x f) '' popFeasible g)` of minimizing `f` over
`popFeasible g`. -/
@[expose] noncomputable def popOptVal (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) : ℝ :=
  sInf ((fun x ↦ eval x f) '' popFeasible g)

/-- Definitional formula for `Optimization.SumOfSquares.popOptVal`. -/
theorem popOptVal_def (f : MvPolynomial σ ℝ) (g : Fin m → MvPolynomial σ ℝ) :
    popOptVal f g = sInf ((fun x ↦ eval x f) '' popFeasible g) := rfl

/-- Every feasible point `x ∈ popFeasible g` bounds `popOptVal f g` from above whenever the
objective image is bounded below. -/
theorem popOptVal_le_eval {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    (hbdd : BddBelow ((fun x ↦ eval x f) '' popFeasible g))
    {x : σ → ℝ} (hx : x ∈ popFeasible g) :
    popOptVal f g ≤ eval x f :=
  csInf_le hbdd ⟨x, hx, rfl⟩

/-- Any lower bound on `eval x f` across all `x ∈ popFeasible g` is at most `popOptVal f g` when
`popFeasible g` is nonempty. -/
theorem le_popOptVal {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    (hne : (popFeasible g).Nonempty) {c : ℝ} (hc : ∀ x ∈ popFeasible g, c ≤ eval x f) :
    c ≤ popOptVal f g :=
  le_csInf (hne.image _) fun _ ⟨x, hx, hr⟩ ↦ hr ▸ hc x hx

/-- When `popFeasible g` is nonempty and the objective is bounded below on it, `popOptVal f g` is
the greatest lower bound of `(fun x ↦ eval x f) '' popFeasible g`. -/
theorem isGLB_popOptVal {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    (hne : (popFeasible g).Nonempty)
    (hbdd : BddBelow ((fun x ↦ eval x f) '' popFeasible g)) :
    IsGLB ((fun x ↦ eval x f) '' popFeasible g) (popOptVal f g) :=
  isGLB_csInf (hne.image _) hbdd

/-- When `popFeasible g` is compact and nonempty, `popOptVal f g` is the greatest lower bound of
`(fun x ↦ eval x f) '' popFeasible g`. -/
theorem isGLB_popOptVal_of_isCompact {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    (hcomp : IsCompact (popFeasible g)) (hne : (popFeasible g).Nonempty) :
    IsGLB ((fun x ↦ eval x f) '' popFeasible g) (popOptVal f g) :=
  isGLB_popOptVal hne (hcomp.image (continuous_eval f)).bddBelow

/-- When `popFeasible g` is compact and nonempty, `popOptVal f g` is attained at some feasible
point `x ∈ popFeasible g`. -/
theorem exists_eval_eq_popOptVal_of_isCompact {f : MvPolynomial σ ℝ}
    {g : Fin m → MvPolynomial σ ℝ}
    (hcomp : IsCompact (popFeasible g)) (hne : (popFeasible g).Nonempty) :
    ∃ x ∈ popFeasible g, eval x f = popOptVal f g := by
  obtain ⟨x, hx, hmin⟩ := hcomp.exists_isMinOn hne (continuous_eval f).continuousOn
  refine ⟨x, hx, le_antisymm (le_popOptVal hne fun y hy ↦ hmin hy) ?_⟩
  exact popOptVal_le_eval (hcomp.image (continuous_eval f)).bddBelow hx

end POP

/-! ### Dense Lasserre primal `(P_k)` and dual `(D_k)` -/

section LasserreDefinitions

variable {σ : Type*} {m : ℕ}

/-- Order-`k` dense Lasserre moment (primal) feasibility for a linear functional
`L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ` with respect to constraints `g : Fin m → MvPolynomial σ ℝ`:
`L 1 = 1`, `(momentMatrix k L).PosSemidef`, and for every `j`, `polyHalfDegree (g j) ≤ k` and
`(localizingMatrix (k - polyHalfDegree (g j)) (g j) L).PosSemidef`. -/
@[expose] def IsLasserreMomentFeasible (k : ℕ) (g : Fin m → MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) : Prop :=
  L 1 = 1 ∧ (momentMatrix k L).PosSemidef ∧
    ∀ j : Fin m, polyHalfDegree (g j) ≤ k ∧
      (localizingMatrix (k - polyHalfDegree (g j)) (g j) L).PosSemidef

/-- Definitional formula for `Optimization.SumOfSquares.IsLasserreMomentFeasible`. -/
theorem isLasserreMomentFeasible_def (k : ℕ) (g : Fin m → MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    IsLasserreMomentFeasible k g L =
      (L 1 = 1 ∧ (momentMatrix k L).PosSemidef ∧
        ∀ j : Fin m, polyHalfDegree (g j) ≤ k ∧
          (localizingMatrix (k - polyHalfDegree (g j)) (g j) L).PosSemidef) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsLasserreMomentFeasible`. -/
@[simp, grind =] theorem isLasserreMomentFeasible_iff {k : ℕ} {g : Fin m → MvPolynomial σ ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    IsLasserreMomentFeasible k g L ↔
      L 1 = 1 ∧ (momentMatrix k L).PosSemidef ∧
        ∀ j : Fin m, polyHalfDegree (g j) ≤ k ∧
          (localizingMatrix (k - polyHalfDegree (g j)) (g j) L).PosSemidef := Iff.rfl

/-- Bridge identifying `IsLasserreMomentFeasible k g L` with
`SemialgebraicPOP.IsMomentSDPRelaxFeasible` together with `∀ j, polyHalfDegree (g j) ≤ k`. -/
theorem isLasserreMomentFeasible_iff_isMomentSDPRelaxFeasible {obj : MvPolynomial σ ℝ} {k : ℕ}
    {g : Fin m → MvPolynomial σ ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    IsLasserreMomentFeasible k g L ↔
      (∀ j, polyHalfDegree (g j) ≤ k) ∧
        (SemialgebraicPOP.mk obj Empty.elim g).IsMomentSDPRelaxFeasible k L := by
  rw [isLasserreMomentFeasible_iff, SemialgebraicPOP.isMomentSDPRelaxFeasible_iff]
  refine ⟨fun ⟨h1, hM, hj⟩ ↦ ⟨fun j ↦ (hj j).1, h1, hM, fun j ↦ (hj j).2, fun i ↦ i.elim⟩,
    fun ⟨hdeg, h1, hM, hloc, _⟩ ↦ ⟨h1, hM, fun j ↦ ⟨hdeg j, hloc j⟩⟩⟩

/-- Order-`k` dense Lasserre moment relaxation value
`sInf {r | ∃ L, IsLasserreMomentFeasible k g L ∧ r = L f}`. -/
@[expose] noncomputable def lasserreMomentVal (k : ℕ) (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) : ℝ :=
  sInf {r | ∃ L, IsLasserreMomentFeasible k g L ∧ r = L f}

/-- Definitional formula for `Optimization.SumOfSquares.lasserreMomentVal`. -/
theorem lasserreMomentVal_def (k : ℕ) (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) :
    lasserreMomentVal k f g = sInf {r | ∃ L, IsLasserreMomentFeasible k g L ∧ r = L f} := rfl

/-- Order-`k` dense Lasserre SOS (dual) feasibility for a scalar `lam : ℝ`: there exist
bounded-degree SOS multipliers `s₀` and `s j` witnessing `f - C lam = s₀ + ∑ j, s j * g j` with
`polyHalfDegree (g j) ≤ k` and `IsBoundedDegreeSOS (k - polyHalfDegree (g j)) (s j)`. -/
@[expose] def IsLasserreSOSFeasible (k : ℕ) (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (lam : ℝ) : Prop :=
  ∃ (s₀ : MvPolynomial σ ℝ) (s : Fin m → MvPolynomial σ ℝ),
    IsBoundedDegreeSOS k s₀ ∧
      (∀ j, polyHalfDegree (g j) ≤ k ∧ IsBoundedDegreeSOS (k - polyHalfDegree (g j)) (s j)) ∧
      f - C lam = s₀ + ∑ j, s j * g j

/-- Definitional formula for `Optimization.SumOfSquares.IsLasserreSOSFeasible`. -/
theorem isLasserreSOSFeasible_def (k : ℕ) (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) (lam : ℝ) :
    IsLasserreSOSFeasible k f g lam =
      (∃ (s₀ : MvPolynomial σ ℝ) (s : Fin m → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS k s₀ ∧
          (∀ j, polyHalfDegree (g j) ≤ k ∧
            IsBoundedDegreeSOS (k - polyHalfDegree (g j)) (s j)) ∧
          f - C lam = s₀ + ∑ j, s j * g j) := rfl

/-- Characterization of `Optimization.SumOfSquares.IsLasserreSOSFeasible`. -/
@[simp, grind =] theorem isLasserreSOSFeasible_iff {k : ℕ} {f : MvPolynomial σ ℝ}
    {g : Fin m → MvPolynomial σ ℝ} {lam : ℝ} :
    IsLasserreSOSFeasible k f g lam ↔
      ∃ (s₀ : MvPolynomial σ ℝ) (s : Fin m → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS k s₀ ∧
          (∀ j, polyHalfDegree (g j) ≤ k ∧
            IsBoundedDegreeSOS (k - polyHalfDegree (g j)) (s j)) ∧
          f - C lam = s₀ + ∑ j, s j * g j := Iff.rfl

/-- Bridge identifying `IsLasserreSOSFeasible k f g lam` with
`IsPutinarSOSLowerBound k g f lam` together with `∀ j, polyHalfDegree (g j) ≤ k`. -/
theorem isLasserreSOSFeasible_iff_isPutinarSOSLowerBound {k : ℕ} {f : MvPolynomial σ ℝ}
    {g : Fin m → MvPolynomial σ ℝ} {lam : ℝ} :
    IsLasserreSOSFeasible k f g lam ↔
      (∀ j, polyHalfDegree (g j) ≤ k) ∧ IsPutinarSOSLowerBound k g f lam := by
  rw [isLasserreSOSFeasible_iff, isPutinarSOSLowerBound_iff]
  constructor
  · rintro ⟨s₀, s, hs₀, hs, heq⟩
    refine ⟨fun j ↦ (hs j).1, s₀, s, hs₀, fun j ↦ (hs j).2, ?_⟩
    simpa only [mul_comm] using heq
  · rintro ⟨hdeg, s₀, s, hs₀, hs, heq⟩
    refine ⟨s₀, s, hs₀, fun j ↦ ⟨hdeg j, hs j⟩, ?_⟩
    simpa only [mul_comm] using heq

/-- Gram-matrix PSD characterization of order-`k` dense Lasserre SOS feasibility over `[Fintype σ]`.
-/
theorem isLasserreSOSFeasible_iff_exists_posSemidef [Fintype σ] {k : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ} {lam : ℝ} :
    IsLasserreSOSFeasible k f g lam ↔
      ∃ (Q₀ : Matrix (BoundedDegreeIndex σ k) (BoundedDegreeIndex σ k) ℝ)
        (Q : ∀ j : Fin m, Matrix (BoundedDegreeIndex σ (k - polyHalfDegree (g j)))
          (BoundedDegreeIndex σ (k - polyHalfDegree (g j))) ℝ),
        Q₀.PosSemidef ∧ (∀ j, polyHalfDegree (g j) ≤ k ∧ (Q j).PosSemidef) ∧
          f - C lam = gramPoly Q₀ + ∑ j, gramPoly (Q j) * g j := by
  classical
  refine ⟨fun ⟨s₀, s, hs₀, hs, heq⟩ ↦ ?_, fun ⟨Q₀, Q, hQ₀, hQ, heq⟩ ↦ ?_⟩
  · obtain ⟨Q₀, hQ₀, rfl⟩ := isBoundedDegreeSOS_iff_exists_posSemidef.mp hs₀
    have hmat : ∀ j : Fin m, ∃ Qj, Qj.PosSemidef ∧ gramPoly Qj = s j := fun j ↦
      isBoundedDegreeSOS_iff_exists_posSemidef.mp (hs j).2
    choose Q hQ_psd hQ_eq using hmat
    refine ⟨Q₀, Q, hQ₀, fun j ↦ ⟨(hs j).1, hQ_psd j⟩, ?_⟩
    rw [heq]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hQ_eq j]
  · refine ⟨gramPoly Q₀, fun j ↦ gramPoly (Q j),
      isBoundedDegreeSOS_gramPoly_of_posSemidef hQ₀,
      fun j ↦ ⟨(hQ j).1, isBoundedDegreeSOS_gramPoly_of_posSemidef (hQ j).2⟩, heq⟩

/-- Bridge from `MvPolynomial.MemTruncatedQuadraticModule` to `IsLasserreSOSFeasible`: any
degree-`d` truncated quadratic module certificate for `f - C lam` yields an order-`k` Lasserre
SOS certificate whenever `d ≤ 2 * k` and every generator satisfies `polyHalfDegree (g j) ≤ k`. -/
theorem isLasserreSOSFeasible_of_memTruncatedQuadraticModule {d k : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ} {lam : ℝ}
    (hk : d ≤ 2 * k) (hdeg : ∀ j, polyHalfDegree (g j) ≤ k)
    (hmem : MemTruncatedQuadraticModule d g (f - C lam)) :
    IsLasserreSOSFeasible k f g lam := by
  obtain ⟨s₀, s, ⟨m₀, q₀, hq₀, rfl⟩, hs, heq⟩ := hmem
  have hq₀' : ∀ i, (q₀ i).totalDegree ≤ k := fun i ↦ by
    have h1 := hq₀ i
    omega
  refine ⟨_, s, ⟨m₀, q₀, hq₀', rfl⟩, fun j ↦ ⟨hdeg j, ?_⟩, heq⟩
  obtain ⟨mj, qj, hqj, hsj⟩ := hs j
  refine ⟨mj, qj, fun i ↦ ?_, hsj⟩
  have h1 := hqj i
  have h2 : polyHalfDegree (g j) = ((g j).totalDegree + 1) / 2 := polyHalfDegree_def (g j)
  omega

/-- Conversely, every order-`k` Lasserre SOS certificate yields membership of `f - C lam` in
`MemTruncatedQuadraticModule (2 * k) g`. -/
theorem memTruncatedQuadraticModule_of_isLasserreSOSFeasible {k : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ} {lam : ℝ}
    (hSOS : IsLasserreSOSFeasible k f g lam) :
    MemTruncatedQuadraticModule (2 * k) g (f - C lam) := by
  obtain ⟨s₀, s, ⟨m₀, q₀, hq₀, rfl⟩, hs, heq⟩ := hSOS
  refine ⟨_, s, ⟨m₀, q₀, fun i ↦ Nat.mul_le_mul_left 2 (hq₀ i), rfl⟩, fun j ↦ ?_, heq⟩
  obtain ⟨hj_deg, mj, qj, hqj, hsj⟩ := hs j
  refine ⟨mj, qj, fun i ↦ ?_, hsj⟩
  have h1 := hqj i
  have h2 := totalDegree_le_two_mul_polyHalfDegree (g j)
  omega

/-- Equivalence between `IsLasserreSOSFeasible k f g lam` and generator degree bounds together with
`MemTruncatedQuadraticModule (2 * k) g (f - C lam)`. -/
theorem isLasserreSOSFeasible_iff_memTruncatedQuadraticModule {k : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ} {lam : ℝ} :
    IsLasserreSOSFeasible k f g lam ↔
      (∀ j, polyHalfDegree (g j) ≤ k) ∧ MemTruncatedQuadraticModule (2 * k) g (f - C lam) :=
  ⟨fun h ↦ let ⟨_, _, _, hs, _⟩ := h
      ⟨fun j ↦ (hs j).1, memTruncatedQuadraticModule_of_isLasserreSOSFeasible h⟩,
    fun ⟨hdeg, hmem⟩ ↦ isLasserreSOSFeasible_of_memTruncatedQuadraticModule le_rfl hdeg hmem⟩

/-- Order-`k` dense Lasserre SOS relaxation value
`sSup {lam : ℝ | IsLasserreSOSFeasible k f g lam}`. -/
@[expose] noncomputable def lasserreSOSVal (k : ℕ) (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) : ℝ :=
  sSup {lam : ℝ | IsLasserreSOSFeasible k f g lam}

/-- Definitional formula for `Optimization.SumOfSquares.lasserreSOSVal`. -/
theorem lasserreSOSVal_def (k : ℕ) (f : MvPolynomial σ ℝ)
    (g : Fin m → MvPolynomial σ ℝ) :
    lasserreSOSVal k f g = sSup {lam : ℝ | IsLasserreSOSFeasible k f g lam} := rfl

end LasserreDefinitions

/-! ### Point evaluation, weak duality, and hierarchy monotonicity -/

section WeakDualityAndMonotonicity

private lemma linearMap_C_eq_of_map_one {σ : Type*} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL1 : L 1 = 1) (r : ℝ) : L (C r) = r := by
  rw [C_eq_smul_one, map_smul, hL1, smul_eq_mul, mul_one]

/-- Every feasible point `x ∈ popFeasible g` induces a moment-feasible point-evaluation functional
`(aeval x).toLinearMap` at every order `k` dominating `polyHalfDegree (g j)`. -/
theorem isLasserreMomentFeasible_eval {σ : Type*} [Finite σ] {m k : ℕ}
    {g : Fin m → MvPolynomial σ ℝ} {x : σ → ℝ}
    (hx : x ∈ popFeasible g) (hdeg : ∀ j : Fin m, polyHalfDegree (g j) ≤ k) :
    IsLasserreMomentFeasible k g (aeval x).toLinearMap := by
  rw [isLasserreMomentFeasible_iff_isMomentSDPRelaxFeasible (obj := (0 : MvPolynomial σ ℝ))]
  exact ⟨hdeg, SemialgebraicPOP.isMomentSDPRelaxFeasible_eval
    (P := SemialgebraicPOP.mk 0 Empty.elim g)
    (SemialgebraicPOP.mem_popFeasibleSet_iff.mpr ⟨fun i ↦ i.elim, mem_popFeasible_iff.mp hx⟩) k⟩

/-- **Weak duality (pointwise)**: every order-`k` SOS lower bound `lam` is at most `L f` for
every order-`k` moment-feasible functional `L`. -/
theorem lasserreSOS_le_moment {σ : Type*} [Finite σ] {m k : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ} {lam : ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hSOS : IsLasserreSOSFeasible k f g lam) (hMom : IsLasserreMomentFeasible k g L) :
    lam ≤ L f := by
  obtain ⟨s₀, s, hs₀, hs, heq⟩ := hSOS
  obtain ⟨hL1, hM, hloc⟩ := hMom
  have hdiff : L (f - C lam) = L f - lam := by
    rw [map_sub, linearMap_C_eq_of_map_one hL1]
  have hs₀_nonneg : 0 ≤ L s₀ := posSemidef_momentMatrix_iff.mp hM s₀ hs₀
  have hsum_nonneg : 0 ≤ ∑ j : Fin m, L (s j * g j) := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [mul_comm]
    exact posSemidef_localizingMatrix_iff.mp (hloc j).2 (s j) (hs j).2
  have hrhs : L (f - C lam) = L s₀ + ∑ j : Fin m, L (s j * g j) := by
    rw [heq, map_add, map_sum]
  linarith

/-- Every order-`k` SOS lower bound `lam` is at most `eval x f` at every feasible point
`x ∈ popFeasible g`. -/
theorem lasserreSOS_le_eval {σ : Type*} {m k : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ} {lam : ℝ} {x : σ → ℝ}
    (hSOS : IsLasserreSOSFeasible k f g lam) (hx : x ∈ popFeasible g) :
    lam ≤ eval x f :=
  (isLasserreSOSFeasible_iff_isPutinarSOSLowerBound.mp hSOS).2.le_eval_of_mem hx

/-- Existence of an order-`k` SOS certificate bounds the order-`k` moment objective set below. -/
theorem bddBelow_lasserreMomentValueSet_of_exists_isLasserreSOSFeasible
    {σ : Type*} [Finite σ] {m k : ℕ} {f : MvPolynomial σ ℝ}
    {g : Fin m → MvPolynomial σ ℝ} (hDualNe : ∃ lam, IsLasserreSOSFeasible k f g lam) :
    BddBelow {r | ∃ L, IsLasserreMomentFeasible k g L ∧ r = L f} :=
  let ⟨lam, hlam⟩ := hDualNe
  ⟨lam, fun _ ⟨_, hL, hr⟩ ↦ hr ▸ lasserreSOS_le_moment hlam hL⟩

/-- Nonemptiness of `popFeasible g` bounds the order-`k` SOS lower-bound set above. -/
theorem bddAbove_lasserreSOSValueSet_of_nonempty {σ : Type*} {m k : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    (hne : (popFeasible g).Nonempty) :
    BddAbove {lam : ℝ | IsLasserreSOSFeasible k f g lam} :=
  let ⟨x, hx⟩ := hne
  ⟨eval x f, fun _ hlam ↦ lasserreSOS_le_eval hlam hx⟩

/-- **Weak duality**: when both the order-`k` SOS and moment problems are feasible,
`lasserreSOSVal k f g ≤ lasserreMomentVal k f g`. -/
theorem lasserreSOSVal_le_lasserreMomentVal {σ : Type*} [Finite σ] {m k : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    (hDualNe : ∃ lam, IsLasserreSOSFeasible k f g lam)
    (hMomNe : ∃ L, IsLasserreMomentFeasible k g L) :
    lasserreSOSVal k f g ≤ lasserreMomentVal k f g := by
  obtain ⟨lam₀, hlam₀⟩ := hDualNe
  obtain ⟨L₀, hL₀⟩ := hMomNe
  exact csSup_le ⟨lam₀, hlam₀⟩ fun lam hlam ↦
    le_csInf ⟨L₀ f, L₀, hL₀, rfl⟩ fun r ⟨L, hL, hr⟩ ↦ hr ▸ lasserreSOS_le_moment hlam hL

/-- When `popFeasible g` is nonempty, `k` dominates all `polyHalfDegree (g j)`, and the order-`k`
moment value set is bounded below, `lasserreMomentVal k f g ≤ popOptVal f g`. -/
theorem lasserreMomentVal_le_popOptVal {σ : Type*} [Finite σ] {m k : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    (hne : (popFeasible g).Nonempty) (hdeg : ∀ j : Fin m, polyHalfDegree (g j) ≤ k)
    (hbdd : BddBelow {r | ∃ L, IsLasserreMomentFeasible k g L ∧ r = L f}) :
    lasserreMomentVal k f g ≤ popOptVal f g :=
  le_csInf (hne.image _) fun _ ⟨x, hx, hr⟩ ↦
    hr ▸ csInf_le hbdd ⟨(aeval x).toLinearMap, isLasserreMomentFeasible_eval hx hdeg, rfl⟩

/-- When `popFeasible g` is nonempty and the order-`k` SOS dual is feasible,
`lasserreMomentVal k f g ≤ popOptVal f g`. -/
theorem lasserreMomentVal_le_popOptVal_of_exists_isLasserreSOSFeasible
    {σ : Type*} [Finite σ] {m k : ℕ} {f : MvPolynomial σ ℝ}
    {g : Fin m → MvPolynomial σ ℝ} (hne : (popFeasible g).Nonempty)
    (hDualNe : ∃ lam, IsLasserreSOSFeasible k f g lam) :
    lasserreMomentVal k f g ≤ popOptVal f g := by
  obtain ⟨lam, hlam⟩ := hDualNe
  have hdeg : ∀ j, polyHalfDegree (g j) ≤ k := by
    obtain ⟨_, _, -, hs, -⟩ := hlam
    exact fun j ↦ (hs j).1
  exact lasserreMomentVal_le_popOptVal hne hdeg
    (bddBelow_lasserreMomentValueSet_of_exists_isLasserreSOSFeasible ⟨lam, hlam⟩)

/-- When `popFeasible g` is nonempty and the order-`k` SOS dual is feasible,
`lasserreSOSVal k f g ≤ popOptVal f g`. -/
theorem lasserreSOSVal_le_popOptVal {σ : Type*} {m k : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    (hne : (popFeasible g).Nonempty) (hDualNe : ∃ lam, IsLasserreSOSFeasible k f g lam) :
    lasserreSOSVal k f g ≤ popOptVal f g :=
  let ⟨lam₀, hlam₀⟩ := hDualNe
  csSup_le ⟨lam₀, hlam₀⟩ fun _ hlam ↦
    le_csInf (hne.image _) fun _ ⟨_, hx, hr⟩ ↦ hr ▸ lasserreSOS_le_eval hlam hx

/-- Principal-submatrix positive semidefiniteness monotonicity for `momentMatrix`. -/
theorem posSemidef_momentMatrix_mono {σ : Type*} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hM : (momentMatrix d₂ L).PosSemidef) :
    (momentMatrix d₁ L).PosSemidef := by
  let ι : BoundedDegreeIndex σ d₁ → BoundedDegreeIndex σ d₂ :=
    fun α ↦ ⟨α.val, α.property.trans hd⟩
  have hsub : (momentMatrix d₂ L).submatrix ι ι = momentMatrix d₁ L := by
    ext α β
    rfl
  rw [← hsub]
  exact hM.submatrix ι

/-- Principal-submatrix positive semidefiniteness monotonicity for `localizingMatrix`. -/
theorem posSemidef_localizingMatrix_mono {σ : Type*} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {g : MvPolynomial σ ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hM : (localizingMatrix d₂ g L).PosSemidef) :
    (localizingMatrix d₁ g L).PosSemidef := by
  let ι : BoundedDegreeIndex σ d₁ → BoundedDegreeIndex σ d₂ :=
    fun α ↦ ⟨α.val, α.property.trans hd⟩
  have hsub : (localizingMatrix d₂ g L).submatrix ι ι = localizingMatrix d₁ g L := by
    ext α β
    rfl
  rw [← hsub]
  exact hM.submatrix ι

/-- Moment feasibility at order `k₂` restricts to order `k₁ ≤ k₂` provided `k₁` dominates every
constraint half-degree `polyHalfDegree (g j)`. -/
theorem IsLasserreMomentFeasible.mono {σ : Type*} {m k₁ k₂ : ℕ}
    {g : Fin m → MvPolynomial σ ℝ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hL : IsLasserreMomentFeasible k₂ g L) (hk : k₁ ≤ k₂)
    (hdeg : ∀ j : Fin m, polyHalfDegree (g j) ≤ k₁) :
    IsLasserreMomentFeasible k₁ g L :=
  ⟨hL.1, posSemidef_momentMatrix_mono hk hL.2.1, fun j ↦
    ⟨hdeg j, posSemidef_localizingMatrix_mono (Nat.sub_le_sub_right hk _) (hL.2.2 j).2⟩⟩

/-- SOS feasibility at order `k₁` lifts monotonically to every higher order `k₂ ≥ k₁`. -/
theorem IsLasserreSOSFeasible.mono {σ : Type*} {m k₁ k₂ : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ} {lam : ℝ}
    (hSOS : IsLasserreSOSFeasible k₁ f g lam) (hk : k₁ ≤ k₂) :
    IsLasserreSOSFeasible k₂ f g lam := by
  rw [isLasserreSOSFeasible_iff_isPutinarSOSLowerBound] at hSOS ⊢
  exact ⟨fun j ↦ (hSOS.1 j).trans hk, hSOS.2.mono hk⟩

/-- Monotonicity of the dense Lasserre moment relaxation values `lasserreMomentVal k f g` in `k`.
-/
theorem lasserreMomentVal_mono {σ : Type*} {m k₁ k₂ : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    (hk : k₁ ≤ k₂) (hdeg : ∀ j : Fin m, polyHalfDegree (g j) ≤ k₁)
    (hbdd₁ : BddBelow {r | ∃ L, IsLasserreMomentFeasible k₁ g L ∧ r = L f})
    (hMomNe₂ : ∃ L, IsLasserreMomentFeasible k₂ g L) :
    lasserreMomentVal k₁ f g ≤ lasserreMomentVal k₂ f g :=
  let ⟨L₂, hL₂⟩ := hMomNe₂
  csInf_le_csInf hbdd₁ ⟨L₂ f, L₂, hL₂, rfl⟩ fun _ ⟨L, hL, hr⟩ ↦
    ⟨L, hL.mono hk hdeg, hr⟩

/-- Monotonicity of the dense Lasserre SOS relaxation values `lasserreSOSVal k f g` in `k`. -/
theorem lasserreSOSVal_mono {σ : Type*} {m k₁ k₂ : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    (hk : k₁ ≤ k₂) (hDualNe₁ : ∃ lam, IsLasserreSOSFeasible k₁ f g lam)
    (hbdd₂ : BddAbove {lam : ℝ | IsLasserreSOSFeasible k₂ f g lam}) :
    lasserreSOSVal k₁ f g ≤ lasserreSOSVal k₂ f g :=
  let ⟨lam₁, hlam₁⟩ := hDualNe₁
  csSup_le_csSup hbdd₂ ⟨lam₁, hlam₁⟩ fun _ hlam ↦ hlam.mono hk

end WeakDualityAndMonotonicity

/-! ### Putinar convergence of the dense Lasserre hierarchy -/

section PutinarConvergence

/-- Under Archimedean quadratic-module generation over `[Finite σ]`, any scalar `lam` strictly
below `eval x f` everywhere on `popFeasible g` becomes Lasserre SOS feasible for all sufficiently
large relaxation orders `k ≥ k₀`. -/
theorem exists_isLasserreSOSFeasible_of_forall_eval_pos {σ : Type*} [Finite σ] {m : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ} {lam : ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule)
    (hpos : ∀ x ∈ popFeasible g, lam < eval x f) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, IsLasserreSOSFeasible k f g lam := by
  obtain ⟨d₀, hd₀⟩ := exists_isPutinarSOSLowerBound_of_forall_eval_pos hArch hpos
  let k₀ : ℕ := max d₀ (Finset.univ.sup fun j : Fin m ↦ polyHalfDegree (g j))
  refine ⟨k₀, fun k hk ↦ isLasserreSOSFeasible_iff_isPutinarSOSLowerBound.mpr ⟨fun j ↦ ?_, ?_⟩⟩
  · exact (Finset.le_sup (f := fun j : Fin m ↦ polyHalfDegree (g j)) (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans hk)
  · exact hd₀ k ((le_max_left _ _).trans hk)

/-- **Putinar Convergence for the Dense Lasserre SOS Hierarchy**: under `[Finite σ]`,
Archimedeanness of `AddSubmonoid.quadraticModuleClosure (Set.range g)`, and nonemptiness of
`popFeasible g`, `lasserreSOSVal k f g` converges to `popOptVal f g` as `k → ∞`. -/
theorem tendsto_lasserreSOSVal {σ : Type*} [Finite σ] {m : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule)
    (hne : (popFeasible g).Nonempty) :
    Tendsto (fun k ↦ lasserreSOSVal k f g) atTop (nhds (popOptVal f g)) := by
  have hcomp : IsCompact (popFeasible g) := isCompact_popFeasible hArch
  have hbdd : BddBelow ((fun x ↦ eval x f) '' popFeasible g) :=
    (hcomp.image (continuous_eval f)).bddBelow
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := exists_isLasserreSOSFeasible_of_forall_eval_pos (f := f) (g := g)
    (lam := popOptVal f g - ε / 2) hArch fun x hx ↦ by
      have hle := popOptVal_le_eval hbdd hx
      linarith
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hSOS : IsLasserreSOSFeasible k f g (popOptVal f g - ε / 2) := hk₀ k hk
  have hlow : popOptVal f g - ε / 2 ≤ lasserreSOSVal k f g :=
    le_csSup (bddAbove_lasserreSOSValueSet_of_nonempty hne) hSOS
  have hup : lasserreSOSVal k f g ≤ popOptVal f g :=
    lasserreSOSVal_le_popOptVal hne ⟨_, hSOS⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith
  · linarith

/-- **Putinar Convergence for the Dense Lasserre Moment Hierarchy**: under `[Finite σ]`,
Archimedeanness of `AddSubmonoid.quadraticModuleClosure (Set.range g)`, and nonemptiness of
`popFeasible g`, `lasserreMomentVal k f g` converges to `popOptVal f g` as `k → ∞`. -/
theorem tendsto_lasserreMomentVal {σ : Type*} [Finite σ] {m : ℕ}
    {f : MvPolynomial σ ℝ} {g : Fin m → MvPolynomial σ ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range g)).IsArchimedeanQuadraticModule)
    (hne : (popFeasible g).Nonempty) :
    Tendsto (fun k ↦ lasserreMomentVal k f g) atTop (nhds (popOptVal f g)) := by
  have hcomp : IsCompact (popFeasible g) := isCompact_popFeasible hArch
  have hbdd : BddBelow ((fun x ↦ eval x f) '' popFeasible g) :=
    (hcomp.image (continuous_eval f)).bddBelow
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := exists_isLasserreSOSFeasible_of_forall_eval_pos (f := f) (g := g)
    (lam := popOptVal f g - ε / 2) hArch fun x hx ↦ by
      have hle := popOptVal_le_eval hbdd hx
      linarith
  have ⟨x₀, hx₀⟩ := hne
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hSOS : IsLasserreSOSFeasible k f g (popOptVal f g - ε / 2) := hk₀ k hk
  have hdeg : ∀ j : Fin m, polyHalfDegree (g j) ≤ k := by
    obtain ⟨_, s, -, hs, -⟩ := hSOS
    exact fun j ↦ (hs j).1
  have hMom₀ : IsLasserreMomentFeasible k g (aeval x₀).toLinearMap :=
    isLasserreMomentFeasible_eval hx₀ hdeg
  have hlow : popOptVal f g - ε / 2 ≤ lasserreMomentVal k f g :=
    le_csInf ⟨(aeval x₀).toLinearMap f, (aeval x₀).toLinearMap, hMom₀, rfl⟩
      fun r ⟨L, hL, hr⟩ ↦ hr ▸ lasserreSOS_le_moment hSOS hL
  have hup : lasserreMomentVal k f g ≤ popOptVal f g :=
    lasserreMomentVal_le_popOptVal_of_exists_isLasserreSOSFeasible hne ⟨_, hSOS⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith
  · linarith

end PutinarConvergence

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

private lemma zero_mem_popFeasible_unitBox_fin2 :
    (0 : Fin 2 → ℝ) ∈
      popFeasible (![1 - X 0 ^ 2, 1 - X 1 ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℝ) := by
  rw [mem_popFeasible_iff]
  intro j
  fin_cases j
  · simp
  · simp

private lemma polyHalfDegree_unitBox_fin2_le_one (j : Fin 2) :
    polyHalfDegree
        ((![1 - X 0 ^ 2, 1 - X 1 ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℝ) j) ≤ 1 := by
  have hle : ∀ i : Fin 2, (1 - X i ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 := fun i ↦ by
    rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [show -(X i ^ 2 : MvPolynomial (Fin 2) ℝ) = (-1 : ℝ) • X i ^ 2 by simp]
    exact (totalDegree_smul_le _ _).trans ((totalDegree_pow _ 2).trans (by simp [totalDegree_X]))
  rw [polyHalfDegree_le_iff]
  fin_cases j
  · exact hle 0
  · exact hle 1

/-- Positive non-vacuity witness for Putinar hypotheses on `Fin 2`: the unit box quadratic module
generated by `![1 - X 0 ^ 2, 1 - X 1 ^ 2]` is Archimedean and its feasible set is nonempty. -/
theorem isArchimedeanQuadraticModule_unitBox_fin2 :
    AddSubmonoid.IsArchimedeanQuadraticModule
      (AddSubmonoid.quadraticModuleClosure
        (Set.range (![1 - X 0 ^ 2, 1 - X 1 ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℝ))) ∧
      (popFeasible (![1 - X 0 ^ 2, 1 - X 1 ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℝ)).Nonempty := by
  refine ⟨AddSubmonoid.isArchimedeanQuadraticModule_iff_forall_X_sq.mpr
    ⟨AddSubmonoid.isQuadraticModule_quadraticModuleClosure _, fun i ↦ ⟨1, ?_⟩⟩,
    ⟨0, zero_mem_popFeasible_unitBox_fin2⟩⟩
  refine AddSubmonoid.subset_quadraticModuleClosure _ ⟨i, ?_⟩
  fin_cases i
  · simp
  · simp

/-- Exact POP optimal value `0` for `X 0 ^ 2 + X 1 ^ 2` on the unit box `[-1, 1]^2`. -/
theorem popOptVal_unitBox_sumSq_fin2 :
    popOptVal (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)
      ![1 - X 0 ^ 2, 1 - X 1 ^ 2] = 0 := by
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow
        ((fun x ↦ eval x (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)) ''
          popFeasible (![1 - X 0 ^ 2, 1 - X 1 ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℝ)) :=
      ⟨0, by
        rintro _ ⟨x, _, rfl⟩
        simp only [map_add, map_pow, eval_X]
        positivity⟩
    simpa only [map_add, map_pow, eval_X, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero] using
      popOptVal_le_eval hbdd zero_mem_popFeasible_unitBox_fin2
  · refine le_popOptVal ⟨0, zero_mem_popFeasible_unitBox_fin2⟩ fun x _ ↦ ?_
    simp only [map_add, map_pow, eval_X]
    positivity

/-- Order-`1` Lasserre moment feasibility of point evaluation at `0` on `[-1, 1]^2`. -/
theorem isLasserreMomentFeasible_unitBox_zero_fin2 :
    IsLasserreMomentFeasible 1
      (![1 - X 0 ^ 2, 1 - X 1 ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℝ)
      (aeval (0 : Fin 2 → ℝ)).toLinearMap :=
  isLasserreMomentFeasible_eval zero_mem_popFeasible_unitBox_fin2 polyHalfDegree_unitBox_fin2_le_one

/-- Order-`1` Lasserre SOS feasibility of `lam = 0` for `X 0 ^ 2 + X 1 ^ 2` on `[-1, 1]^2`. -/
theorem isLasserreSOSFeasible_unitBox_sumSq_fin2 :
    IsLasserreSOSFeasible 1 (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)
      ![1 - X 0 ^ 2, 1 - X 1 ^ 2] 0 :=
  ⟨X 0 ^ 2 + X 1 ^ 2, fun _ ↦ 0, isBoundedDegreeSOS_X_zero_sq_add_X_one_sq,
    fun j ↦ ⟨polyHalfDegree_unitBox_fin2_le_one j, isBoundedDegreeSOS_zero _⟩, by simp⟩

/-- Exact finite convergence at `k = 1` for the Lasserre SOS dual value of `X 0 ^ 2 + X 1 ^ 2` on
`[-1, 1]^2`. -/
theorem lasserreSOSVal_unitBox_sumSq_fin2 :
    lasserreSOSVal 1 (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)
      ![1 - X 0 ^ 2, 1 - X 1 ^ 2] = 0 := by
  refine le_antisymm ?_ ?_
  · rw [← popOptVal_unitBox_sumSq_fin2]
    exact lasserreSOSVal_le_popOptVal ⟨0, zero_mem_popFeasible_unitBox_fin2⟩
      ⟨0, isLasserreSOSFeasible_unitBox_sumSq_fin2⟩
  · exact le_csSup
      (bddAbove_lasserreSOSValueSet_of_nonempty ⟨0, zero_mem_popFeasible_unitBox_fin2⟩)
      isLasserreSOSFeasible_unitBox_sumSq_fin2

/-- Exact finite convergence at `k = 1` for the Lasserre moment primal value of `X 0 ^ 2 + X 1 ^ 2`
on `[-1, 1]^2`. -/
theorem lasserreMomentVal_unitBox_sumSq_fin2 :
    lasserreMomentVal 1 (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)
      ![1 - X 0 ^ 2, 1 - X 1 ^ 2] = 0 := by
  refine le_antisymm ?_ ?_
  · rw [← popOptVal_unitBox_sumSq_fin2]
    exact lasserreMomentVal_le_popOptVal_of_exists_isLasserreSOSFeasible
      ⟨0, zero_mem_popFeasible_unitBox_fin2⟩ ⟨0, isLasserreSOSFeasible_unitBox_sumSq_fin2⟩
  · rw [← lasserreSOSVal_unitBox_sumSq_fin2]
    exact lasserreSOSVal_le_lasserreMomentVal ⟨0, isLasserreSOSFeasible_unitBox_sumSq_fin2⟩
      ⟨(aeval (0 : Fin 2 → ℝ)).toLinearMap,
        isLasserreMomentFeasible_eval zero_mem_popFeasible_unitBox_fin2
          polyHalfDegree_unitBox_fin2_le_one⟩

/-- Sharpness / negative witness on `Fin 2`: `lam = 1` is not order-`1` Lasserre SOS feasible for
`X 0 ^ 2 + X 1 ^ 2` on `[-1, 1]^2` (cannot certify strictly above the optimal value `0`). -/
theorem not_isLasserreSOSFeasible_unitBox_sumSq_fin2 :
    ¬ IsLasserreSOSFeasible 1 (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ)
      ![1 - X 0 ^ 2, 1 - X 1 ^ 2] 1 := by
  intro h
  have hle := lasserreSOS_le_eval h zero_mem_popFeasible_unitBox_fin2
  simp only [map_add, map_pow, eval_X, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at hle
  linarith

/-- Negative witness on `Fin 2`: the negated evaluation functional `-((aeval 0).toLinearMap)` is
not order-`1` Lasserre moment feasible (violates normalization `L 1 = 1`). -/
theorem not_isLasserreMomentFeasible_neg_eval_zero_fin2 :
    ¬ IsLasserreMomentFeasible 1
      (![1 - X 0 ^ 2, 1 - X 1 ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℝ)
      (-((aeval (0 : Fin 2 → ℝ)).toLinearMap)) := by
  intro h
  have h1 := h.1
  simp only [LinearMap.neg_apply, AlgHom.toLinearMap_apply, map_one] at h1
  norm_num at h1

/-- Negative witness on `Fin 2`: evaluating at the infeasible point `![2, 0]` violates order-`1`
localizing-matrix PSD feasibility for `[-1, 1]^2` despite satisfying `L 1 = 1` and
`(momentMatrix 1 L).PosSemidef`. -/
theorem not_isLasserreMomentFeasible_eval_two_zero_fin2 :
    ¬ IsLasserreMomentFeasible 1
      (![1 - X 0 ^ 2, 1 - X 1 ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℝ)
      (aeval (![2, 0] : Fin 2 → ℝ)).toLinearMap := by
  intro h
  have hnonneg : 0 ≤ (aeval (![2, 0] : Fin 2 → ℝ)).toLinearMap
      ((![1 - X 0 ^ 2, 1 - X 1 ^ 2] : Fin 2 → MvPolynomial (Fin 2) ℝ) 0 * 1) :=
    posSemidef_localizingMatrix_iff.mp (h.2.2 0).2 1 (isBoundedDegreeSOS_one _)
  simp only [Matrix.cons_val_zero, mul_one, AlgHom.toLinearMap_apply, aeval_eq_eval,
    map_sub, map_one, map_pow, eval_X] at hnonneg
  norm_num at hnonneg

end Witnesses

end Optimization.SumOfSquares
