module

public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import PaperLib.Optimization.SumOfSquares.LasserreHierarchy

import PaperLib.Data.EReal.Lattice
import PaperLib.Optimization.Conic.SymmetricSDP
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Lasserre Moment–Sum-of-Squares Hierarchy, Strong Duality, and Asymptotic Convergence

This module develops the primal–dual semidefinite-programming theory and asymptotic Putinar
convergence of Lasserre's moment–sum-of-squares (moment–SOS) hierarchy for polynomial optimization
over basic closed semialgebraic sets:

1. **Order-`d` moment relaxations and strict feasibility**: `IsMomentRelaxFeasible`,
   `isMomentRelaxFeasible_iff_isMomentSDPRelaxFeasible` (bridging onto
   `SemialgebraicPOP.IsMomentSDPRelaxFeasible`), `IsStrictlyMomentRelaxFeasible`,
   point-evaluation feasibility on `MvPolynomial.basicClosedSet`, and extended-real optimal values
   `momentMinVal` and `momentMaxVal`.
2. **Order-`d` Putinar sum-of-squares bounds**: `IsPutinarSOSLowerBound`,
   `IsPutinarSOSUpperBound`, semialgebraic soundness on `MvPolynomial.basicClosedSet`, hierarchy
   monotonicity in `d`, and extended-real optimal values `sosMaxLowerBound` and `sosMinUpperBound`.
3. **Weak and strong moment–SOS duality**: unconditional weak duality
   `sosMaxLowerBound_le_momentMinVal` and `momentMaxVal_le_sosMinUpperBound`, and Slater strong
   duality `momentMaxVal_eq_sosMinUpperBound_of_slater` and
   `sosMaxLowerBound_eq_momentMinVal_of_slater` together with sum-of-squares certificate attainment
   `exists_isPutinarSOSUpperBound_eq_momentMaxVal_of_slater` and
   `exists_isPutinarSOSLowerBound_eq_momentMinVal_of_slater` via a block-diagonal symmetric SDP
   reduction to `Optimization.SymmSDP`.
4. **Asymptotic Putinar convergence**: `exists_isPutinarSOSLowerBound_of_forall_eval_pos` and
   monotone convergence `iSup_sosMaxLowerBound_eq_sInf_eval` and
   `iInf_sosMinUpperBound_eq_sSup_eval` as `d → ∞` under Archimedeanness of
   `AddSubmonoid.quadraticModuleClosure (Set.range h)`.
5. **Univariate unit-interval witnesses**: an explicit interior two-atom measure on `[-1, 1]`
   satisfying `IsStrictlyMomentRelaxFeasible`, exact order-`1` value `0` for `X 0 ^ 2`, and a
   negative unnormalized witness.

## Main declarations

- `IsMomentRelaxFeasible`, `isMomentRelaxFeasible_iff_isMomentSDPRelaxFeasible`,
  `IsStrictlyMomentRelaxFeasible`, `truncatedRieszMap_eval_of_totalDegree_le`,
  `isMomentRelaxFeasible_eval_of_mem`, `momentMinVal`, `momentMaxVal`.
- `IsPutinarSOSLowerBound`, `IsPutinarSOSUpperBound`, `sosMaxLowerBound`, `sosMinUpperBound`,
  `sosMaxLowerBound_mono`, `sosMinUpperBound_mono`.
- `sosMaxLowerBound_le_momentMinVal`, `momentMaxVal_le_sosMinUpperBound`,
  `momentMaxVal_eq_sosMinUpperBound_of_slater`, `sosMaxLowerBound_eq_momentMinVal_of_slater`,
  `exists_isPutinarSOSUpperBound_eq_momentMaxVal_of_slater`,
  `exists_isPutinarSOSLowerBound_eq_momentMinVal_of_slater`.
- `exists_isPutinarSOSLowerBound_of_forall_eval_pos`, `iSup_sosMaxLowerBound_eq_sInf_eval`,
  `iInf_sosMinUpperBound_eq_sSup_eval`.
- `unitIntervalConstraint`, `unitIntervalInteriorMoment`,
  `isStrictlyMomentRelaxFeasible_unitInterval`, `sosMaxLowerBound_unitInterval_sq`,
  `momentMinVal_unitInterval_sq`, `not_isMomentRelaxFeasible_unitInterval_zero`.

## References

* Rayan Mazouz, Luca Laurenti, Morteza Lahijanian, *Time-Varying Reach-Avoid Control
  Certificates for Stochastic Systems*, arXiv:2603.25816 (2026) (source licensed under CC BY
  4.0).
-/

public section

open MvPolynomial
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Order-`d` moment relaxations, strict feasibility, and point-evaluation bounds -/

section MomentRelaxation

variable {σ ι : Type*} [Fintype σ]

/-- Order-`d` moment-relaxation feasibility of a truncated moment vector
`y : BoundedDegreeIndex σ (2 * d) → ℝ` with respect to polynomial constraints
`h : ι → MvPolynomial σ ℝ`. -/
def IsMomentRelaxFeasible (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (y : BoundedDegreeIndex σ (2 * d) → ℝ) : Prop :=
  y ⟨0, by simp⟩ = 1 ∧ (momentMatrix d (truncatedRieszMap d y)).PosSemidef ∧
    ∀ j : ι,
      (localizingMatrix (d - polyHalfDegree (h j)) (h j) (truncatedRieszMap d y)).PosSemidef

/-- Definitional formula for `Optimization.SumOfSquares.IsMomentRelaxFeasible`. -/
theorem isMomentRelaxFeasible_def (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (y : BoundedDegreeIndex σ (2 * d) → ℝ) :
    IsMomentRelaxFeasible d h y =
      (y ⟨0, by simp⟩ = 1 ∧ (momentMatrix d (truncatedRieszMap d y)).PosSemidef ∧
        ∀ j : ι, (localizingMatrix (d - polyHalfDegree (h j)) (h j)
          (truncatedRieszMap d y)).PosSemidef) := by rfl

@[simp, grind =] lemma isMomentRelaxFeasible_iff {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {y : BoundedDegreeIndex σ (2 * d) → ℝ} :
    IsMomentRelaxFeasible d h y ↔
      y ⟨0, by simp⟩ = 1 ∧ (momentMatrix d (truncatedRieszMap d y)).PosSemidef ∧
        ∀ j : ι, (localizingMatrix (d - polyHalfDegree (h j)) (h j)
          (truncatedRieszMap d y)).PosSemidef := by rfl

/-- Bridge identifying `IsMomentRelaxFeasible d h y` with
`SemialgebraicPOP.IsMomentSDPRelaxFeasible` for the inequality-only `SemialgebraicPOP` on `h`
evaluated at `truncatedRieszMap d y`. -/
theorem isMomentRelaxFeasible_iff_isMomentSDPRelaxFeasible {obj : MvPolynomial σ ℝ} {d : ℕ}
    {h : ι → MvPolynomial σ ℝ} {y : BoundedDegreeIndex σ (2 * d) → ℝ} :
    IsMomentRelaxFeasible d h y ↔
      (SemialgebraicPOP.mk obj Empty.elim h).IsMomentSDPRelaxFeasible d
        (truncatedRieszMap d y) := by
  rw [isMomentRelaxFeasible_iff, SemialgebraicPOP.isMomentSDPRelaxFeasible_iff,
    truncatedRieszMap_one]
  exact ⟨fun ⟨h0, hM, hloc⟩ ↦ ⟨h0, hM, hloc, fun i ↦ i.elim⟩,
    fun ⟨h0, hM, hloc, _⟩ ↦ ⟨h0, hM, hloc⟩⟩

/-- Strict order-`d` moment-relaxation feasibility (moment Slater condition) of
`y : BoundedDegreeIndex σ (2 * d) → ℝ` with respect to `h : ι → MvPolynomial σ ℝ`. -/
def IsStrictlyMomentRelaxFeasible (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (y : BoundedDegreeIndex σ (2 * d) → ℝ) : Prop :=
  y ⟨0, by simp⟩ = 1 ∧ (momentMatrix d (truncatedRieszMap d y)).PosDef ∧
    ∀ j : ι, (localizingMatrix (d - polyHalfDegree (h j)) (h j) (truncatedRieszMap d y)).PosDef

/-- Definitional formula for `Optimization.SumOfSquares.IsStrictlyMomentRelaxFeasible`. -/
theorem isStrictlyMomentRelaxFeasible_def (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (y : BoundedDegreeIndex σ (2 * d) → ℝ) :
    IsStrictlyMomentRelaxFeasible d h y =
      (y ⟨0, by simp⟩ = 1 ∧ (momentMatrix d (truncatedRieszMap d y)).PosDef ∧
        ∀ j : ι, (localizingMatrix (d - polyHalfDegree (h j)) (h j)
          (truncatedRieszMap d y)).PosDef) := by rfl

@[simp, grind =] lemma isStrictlyMomentRelaxFeasible_iff {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {y : BoundedDegreeIndex σ (2 * d) → ℝ} :
    IsStrictlyMomentRelaxFeasible d h y ↔
      y ⟨0, by simp⟩ = 1 ∧ (momentMatrix d (truncatedRieszMap d y)).PosDef ∧
        ∀ j : ι, (localizingMatrix (d - polyHalfDegree (h j)) (h j)
          (truncatedRieszMap d y)).PosDef := by rfl

/-- Every strictly feasible moment vector is feasible for the order-`d` moment relaxation. -/
theorem IsStrictlyMomentRelaxFeasible.isMomentRelaxFeasible {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {y : BoundedDegreeIndex σ (2 * d) → ℝ} (hy : IsStrictlyMomentRelaxFeasible d h y) :
    IsMomentRelaxFeasible d h y :=
  ⟨hy.1, hy.2.1.posSemidef, fun j ↦ (hy.2.2 j).posSemidef⟩

private lemma eq_sum_boundedDegreeIndex {m : ℕ} {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ m) :
    p = ∑ α : BoundedDegreeIndex σ m, C (p.coeff α.val) * monomial α.val 1 := by
  classical
  have hsub : p.support ⊆
      (Finset.univ : Finset (BoundedDegreeIndex σ m)).map ⟨Subtype.val, Subtype.val_injective⟩ :=
    fun s hs ↦ Finset.mem_map.mpr
      ⟨⟨s, (MvPolynomial.le_totalDegree hs).trans hp⟩, Finset.mem_univ _, rfl⟩
  calc p = ∑ s ∈ p.support, monomial s (p.coeff s) := p.as_sum
    _ = ∑ s ∈ (Finset.univ : Finset (BoundedDegreeIndex σ m)).map
          ⟨Subtype.val, Subtype.val_injective⟩, monomial s (p.coeff s) :=
        Finset.sum_subset hsub fun s _ hs ↦ by rw [notMem_support_iff.mp hs, monomial_zero]
    _ = ∑ α : BoundedDegreeIndex σ m, C (p.coeff α.val) * monomial α.val 1 := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun α _ ↦ by dsimp; rw [C_mul_monomial, mul_one]

/-- On any polynomial `p` of total degree at most `2 * d`, `truncatedRieszMap d` applied to the
point-evaluation moment vector `α ↦ eval x (monomial α.1 1)` equals `eval x p`. -/
theorem truncatedRieszMap_eval_of_totalDegree_le {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p.totalDegree ≤ 2 * d) (x : σ → ℝ) :
    truncatedRieszMap d (fun α ↦ eval x (monomial α.val 1)) p = eval x p := by
  conv_rhs => rw [eq_sum_boundedDegreeIndex hp]
  simp [truncatedRieszMap_def]

/-- For every point `x ∈ basicClosedSet (Set.range h)` and relaxation order `d` satisfying
`∀ j, polyHalfDegree (h j) ≤ d`, the point-evaluation moment vector `α ↦ eval x (monomial α.1 1)`
is feasible for the order-`d` moment relaxation. -/
theorem isMomentRelaxFeasible_eval_of_mem {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    (hd : ∀ j : ι, polyHalfDegree (h j) ≤ d) {x : σ → ℝ}
    (hx : x ∈ MvPolynomial.basicClosedSet (Set.range h)) :
    IsMomentRelaxFeasible d h (fun α ↦ eval x (monomial α.val 1)) := by
  refine ⟨by simp, ?_, fun j ↦ ?_⟩
  · convert posSemidef_momentMatrix_eval d x using 1
    ext α β; rw [momentMatrix_truncatedRieszMap_apply, momentMatrix_apply]; rfl
  · convert posSemidef_localizingMatrix_eval_of_nonneg (d - polyHalfDegree (h j))
      (hx (h j) ⟨j, rfl⟩) using 1
    ext α β; rw [localizingMatrix_apply, localizingMatrix_apply]
    refine truncatedRieszMap_eval_of_totalDegree_le ?_ x
    calc (h j * monomial (α.val + β.val) (1 : ℝ)).totalDegree
        ≤ (h j).totalDegree + (monomial (α.val + β.val) (1 : ℝ)).totalDegree := totalDegree_mul _ _
      _ ≤ 2 * polyHalfDegree (h j) + (α.val + β.val).degree :=
          Nat.add_le_add (totalDegree_le_two_mul_polyHalfDegree (h j)) (totalDegree_monomial_le _ _)
      _ ≤ 2 * d := by rw [map_add]; have := α.property; have := β.property; have := hd j; omega

/-- Order-`d` moment relaxation minimum value in `EReal` (`⊤` when infeasible). -/
noncomputable def momentMinVal (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) : EReal :=
  sInf ((fun y ↦ (truncatedRieszMap d y f : EReal)) '' {y | IsMomentRelaxFeasible d h y})

/-- Definitional formula for `Optimization.SumOfSquares.momentMinVal`. -/
theorem momentMinVal_def (d : ℕ) (h : ι → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) :
    momentMinVal d h f =
      sInf ((fun y ↦ (truncatedRieszMap d y f : EReal)) '' {y | IsMomentRelaxFeasible d h y}) := by
  rfl

/-- Order-`d` moment relaxation maximum value in `EReal` (`⊥` when infeasible). -/
noncomputable def momentMaxVal (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) : EReal :=
  sSup ((fun y ↦ (truncatedRieszMap d y f : EReal)) '' {y | IsMomentRelaxFeasible d h y})

/-- Definitional formula for `Optimization.SumOfSquares.momentMaxVal`. -/
theorem momentMaxVal_def (d : ℕ) (h : ι → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) :
    momentMaxVal d h f =
      sSup ((fun y ↦ (truncatedRieszMap d y f : EReal)) '' {y | IsMomentRelaxFeasible d h y}) := by
  rfl

/-- Sign-duality identity `momentMinVal d h f = -momentMaxVal d h (-f)`. -/
theorem momentMinVal_eq_neg_momentMaxVal_neg (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) :
    momentMinVal d h f = -momentMaxVal d h (-f) := by
  rw [momentMinVal_def, momentMaxVal_def, EReal.neg_sSup_image, ← Set.image_comp]
  congr 1; ext y; simp [Function.comp_apply]

/-- Every semialgebraic feasible point `x ∈ basicClosedSet (Set.range h)` upper-bounds
`momentMinVal d h f` whenever `f.totalDegree ≤ 2 * d` and `∀ j, polyHalfDegree (h j) ≤ d`. -/
theorem momentMinVal_le_eval_of_mem {d : ℕ} {h : ι → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ}
    (hf : f.totalDegree ≤ 2 * d) (hd : ∀ j : ι, polyHalfDegree (h j) ≤ d)
    {x : σ → ℝ} (hx : x ∈ MvPolynomial.basicClosedSet (Set.range h)) :
    momentMinVal d h f ≤ (eval x f : EReal) := by
  refine sInf_le ⟨fun α ↦ eval x (monomial α.val 1), isMomentRelaxFeasible_eval_of_mem hd hx, ?_⟩
  dsimp only; rw [truncatedRieszMap_eval_of_totalDegree_le hf x]

/-- Every semialgebraic feasible point `x ∈ basicClosedSet (Set.range h)` lower-bounds
`momentMaxVal d h f` whenever `f.totalDegree ≤ 2 * d` and `∀ j, polyHalfDegree (h j) ≤ d`. -/
theorem eval_le_momentMaxVal_of_mem {d : ℕ} {h : ι → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ}
    (hf : f.totalDegree ≤ 2 * d) (hd : ∀ j : ι, polyHalfDegree (h j) ≤ d)
    {x : σ → ℝ} (hx : x ∈ MvPolynomial.basicClosedSet (Set.range h)) :
    (eval x f : EReal) ≤ momentMaxVal d h f := by
  refine le_sSup ⟨fun α ↦ eval x (monomial α.val 1), isMomentRelaxFeasible_eval_of_mem hd hx, ?_⟩
  dsimp only; rw [truncatedRieszMap_eval_of_totalDegree_le hf x]

end MomentRelaxation

/-! ### Order-`d` Putinar sum-of-squares bounds and hierarchy monotonicity -/

section PutinarSOS

variable {σ ι : Type*} [Fintype ι]

/-- Order-`d` Putinar sum-of-squares lower-bound certificate `f - C lam = s₀ + ∑ j, h j * s j`. -/
def IsPutinarSOSLowerBound (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) (lam : ℝ) : Prop :=
  ∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ), IsBoundedDegreeSOS d s₀ ∧
    (∀ j : ι, IsBoundedDegreeSOS (d - polyHalfDegree (h j)) (s j)) ∧
    f - C lam = s₀ + ∑ j : ι, h j * s j

/-- Definitional formula for `Optimization.SumOfSquares.IsPutinarSOSLowerBound`. -/
theorem isPutinarSOSLowerBound_def (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) (lam : ℝ) :
    IsPutinarSOSLowerBound d h f lam =
      ∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ), IsBoundedDegreeSOS d s₀ ∧
        (∀ j : ι, IsBoundedDegreeSOS (d - polyHalfDegree (h j)) (s j)) ∧
        f - C lam = s₀ + ∑ j : ι, h j * s j := by rfl

@[simp, grind =] lemma isPutinarSOSLowerBound_iff {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} {lam : ℝ} :
    IsPutinarSOSLowerBound d h f lam ↔
      ∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ), IsBoundedDegreeSOS d s₀ ∧
        (∀ j : ι, IsBoundedDegreeSOS (d - polyHalfDegree (h j)) (s j)) ∧
        f - C lam = s₀ + ∑ j : ι, h j * s j := by rfl

/-- Order-`d` Putinar sum-of-squares upper-bound certificate `C lam - f = s₀ + ∑ j, h j * s j`. -/
def IsPutinarSOSUpperBound (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) (lam : ℝ) : Prop :=
  ∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ), IsBoundedDegreeSOS d s₀ ∧
    (∀ j : ι, IsBoundedDegreeSOS (d - polyHalfDegree (h j)) (s j)) ∧
    C lam - f = s₀ + ∑ j : ι, h j * s j

/-- Definitional formula for `Optimization.SumOfSquares.IsPutinarSOSUpperBound`. -/
theorem isPutinarSOSUpperBound_def (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) (lam : ℝ) :
    IsPutinarSOSUpperBound d h f lam =
      ∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ), IsBoundedDegreeSOS d s₀ ∧
        (∀ j : ι, IsBoundedDegreeSOS (d - polyHalfDegree (h j)) (s j)) ∧
        C lam - f = s₀ + ∑ j : ι, h j * s j := by rfl

@[simp, grind =] lemma isPutinarSOSUpperBound_iff {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} {lam : ℝ} :
    IsPutinarSOSUpperBound d h f lam ↔
      ∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ), IsBoundedDegreeSOS d s₀ ∧
        (∀ j : ι, IsBoundedDegreeSOS (d - polyHalfDegree (h j)) (s j)) ∧
        C lam - f = s₀ + ∑ j : ι, h j * s j := by rfl

/-- Sign-reversal equivalence between Putinar lower bounds for `f` and upper bounds for `-f`. -/
theorem isPutinarSOSLowerBound_iff_isPutinarSOSUpperBound_neg {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} {lam : ℝ} :
    IsPutinarSOSLowerBound d h f lam ↔ IsPutinarSOSUpperBound d h (-f) (-lam) := by
  have heq : C (-lam) - (-f) = f - C lam := by rw [map_neg]; ring
  rw [isPutinarSOSLowerBound_iff, isPutinarSOSUpperBound_iff, heq]

/-- Every order-`d` Putinar SOS lower bound `lam` satisfies `lam ≤ eval x f` on
`basicClosedSet (Set.range h)`. -/
theorem IsPutinarSOSLowerBound.le_eval_of_mem {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} {lam : ℝ} (hlam : IsPutinarSOSLowerBound d h f lam)
    {x : σ → ℝ} (hx : x ∈ MvPolynomial.basicClosedSet (Set.range h)) :
    lam ≤ eval x f := by
  obtain ⟨s₀, s, hs₀, hs, heq⟩ := hlam
  have hsub : eval x f - lam = eval x s₀ + ∑ j : ι, eval x (h j) * eval x (s j) := by
    simpa [map_sub, map_add, map_sum, map_mul] using congrArg (eval x) heq
  have hsum : 0 ≤ ∑ j : ι, eval x (h j) * eval x (s j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hx (h j) ⟨j, rfl⟩) ((hs j).eval_nonneg x)
  linarith [hs₀.eval_nonneg x]

/-- Every order-`d` Putinar SOS upper bound `lam` satisfies `eval x f ≤ lam` on
`basicClosedSet (Set.range h)`. -/
theorem IsPutinarSOSUpperBound.eval_le_of_mem {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} {lam : ℝ} (hlam : IsPutinarSOSUpperBound d h f lam)
    {x : σ → ℝ} (hx : x ∈ MvPolynomial.basicClosedSet (Set.range h)) :
    eval x f ≤ lam := by
  have hlow : IsPutinarSOSLowerBound d h (-f) (-lam) := by
    rwa [isPutinarSOSLowerBound_iff_isPutinarSOSUpperBound_neg, neg_neg, neg_neg]
  have hle := hlow.le_eval_of_mem hx; rw [map_neg] at hle; linarith

/-- Monotonicity of `IsPutinarSOSLowerBound` in the relaxation order `d`. -/
theorem IsPutinarSOSLowerBound.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {h : ι → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} {lam : ℝ} (hlam : IsPutinarSOSLowerBound d₁ h f lam) :
    IsPutinarSOSLowerBound d₂ h f lam := by
  obtain ⟨s₀, s, hs₀, hs, heq⟩ := hlam
  exact ⟨s₀, s, hs₀.mono hd, fun j ↦ (hs j).mono (Nat.sub_le_sub_right hd _), heq⟩

/-- Monotonicity of `IsPutinarSOSUpperBound` in the relaxation order `d`. -/
theorem IsPutinarSOSUpperBound.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {h : ι → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} {lam : ℝ} (hlam : IsPutinarSOSUpperBound d₁ h f lam) :
    IsPutinarSOSUpperBound d₂ h f lam := by
  obtain ⟨s₀, s, hs₀, hs, heq⟩ := hlam
  exact ⟨s₀, s, hs₀.mono hd, fun j ↦ (hs j).mono (Nat.sub_le_sub_right hd _), heq⟩

/-- Order-`d` Putinar SOS maximum lower bound in `EReal` (`⊥` when no certificate exists). -/
noncomputable def sosMaxLowerBound (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) : EReal :=
  sSup ((fun lam : ℝ ↦ (lam : EReal)) '' {lam | IsPutinarSOSLowerBound d h f lam})

/-- Definitional formula for `Optimization.SumOfSquares.sosMaxLowerBound`. -/
theorem sosMaxLowerBound_def (d : ℕ) (h : ι → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) :
    sosMaxLowerBound d h f =
      sSup ((fun lam : ℝ ↦ (lam : EReal)) '' {lam | IsPutinarSOSLowerBound d h f lam}) := by rfl

/-- Order-`d` Putinar SOS minimum upper bound in `EReal` (`⊤` when no certificate exists). -/
noncomputable def sosMinUpperBound (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) : EReal :=
  sInf ((fun lam : ℝ ↦ (lam : EReal)) '' {lam | IsPutinarSOSUpperBound d h f lam})

/-- Definitional formula for `Optimization.SumOfSquares.sosMinUpperBound`. -/
theorem sosMinUpperBound_def (d : ℕ) (h : ι → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) :
    sosMinUpperBound d h f =
      sInf ((fun lam : ℝ ↦ (lam : EReal)) '' {lam | IsPutinarSOSUpperBound d h f lam}) := by rfl

/-- Sign-duality identity `sosMaxLowerBound d h f = -sosMinUpperBound d h (-f)`. -/
theorem sosMaxLowerBound_eq_neg_sosMinUpperBound_neg (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) :
    sosMaxLowerBound d h f = -sosMinUpperBound d h (-f) := by
  rw [sosMaxLowerBound_def, sosMinUpperBound_def, EReal.neg_sInf_image]
  congr 1; ext v; constructor
  · rintro ⟨lam, hlam, rfl⟩
    exact ⟨(-lam : ℝ), ⟨-lam, isPutinarSOSLowerBound_iff_isPutinarSOSUpperBound_neg.mp hlam, rfl⟩,
      by simp⟩
  · rintro ⟨_, ⟨lam, hlam, rfl⟩, rfl⟩
    refine ⟨-lam, ?_, by simp⟩
    change IsPutinarSOSLowerBound d h f (-lam)
    rwa [isPutinarSOSLowerBound_iff_isPutinarSOSUpperBound_neg, neg_neg]

/-- Hierarchy monotonicity of `sosMaxLowerBound` in the relaxation order `d`. -/
theorem sosMaxLowerBound_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) :
    sosMaxLowerBound d₁ h f ≤ sosMaxLowerBound d₂ h f :=
  sSup_le_sSup <| Set.image_mono fun _ hlam ↦ hlam.mono hd

/-- Hierarchy antitonicity of `sosMinUpperBound` in the relaxation order `d`. -/
theorem sosMinUpperBound_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) :
    sosMinUpperBound d₂ h f ≤ sosMinUpperBound d₁ h f :=
  sInf_le_sInf <| Set.image_mono fun _ hlam ↦ hlam.mono hd

end PutinarSOS

/-! ### Weak moment–SOS duality -/

section WeakDuality

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

/-- Pointwise weak duality: `lam ≤ truncatedRieszMap d y f` for feasible `lam` and `y`. -/
theorem IsPutinarSOSLowerBound.le_truncatedRieszMap {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} {lam : ℝ} (hlam : IsPutinarSOSLowerBound d h f lam)
    {y : BoundedDegreeIndex σ (2 * d) → ℝ} (hy : IsMomentRelaxFeasible d h y) :
    lam ≤ truncatedRieszMap d y f := by
  obtain ⟨s₀, s, hs₀, hs, heq⟩ := hlam
  let L := truncatedRieszMap d y
  have hC : L (C lam) = lam := by
    rw [show (C lam : MvPolynomial σ ℝ) = lam • 1 by rw [Algebra.smul_def, mul_one]; rfl,
      map_smul, smul_eq_mul, truncatedRieszMap_one, hy.1, mul_one]
  have hL : L f - lam = L s₀ + ∑ j : ι, L (h j * s j) := by
    have hsub := congrArg L heq; rwa [map_sub, hC, map_add, map_sum] at hsub
  have hsum : 0 ≤ ∑ j : ι, L (h j * s j) :=
    Finset.sum_nonneg fun j _ ↦ posSemidef_localizingMatrix_iff.mp (hy.2.2 j) (s j) (hs j)
  linarith [posSemidef_momentMatrix_iff.mp hy.2.1 s₀ hs₀]

/-- Pointwise weak duality for upper bounds: `truncatedRieszMap d y f ≤ lam`. -/
theorem IsPutinarSOSUpperBound.truncatedRieszMap_le {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} {lam : ℝ} (hlam : IsPutinarSOSUpperBound d h f lam)
    {y : BoundedDegreeIndex σ (2 * d) → ℝ} (hy : IsMomentRelaxFeasible d h y) :
    truncatedRieszMap d y f ≤ lam := by
  have hlow : IsPutinarSOSLowerBound d h (-f) (-lam) := by
    rwa [isPutinarSOSLowerBound_iff_isPutinarSOSUpperBound_neg, neg_neg, neg_neg]
  have hle := hlow.le_truncatedRieszMap hy; rw [map_neg] at hle; linarith

/-- **Weak Moment–SOS Duality** (minimization form):
`sosMaxLowerBound d h f ≤ momentMinVal d h f`. -/
theorem sosMaxLowerBound_le_momentMinVal (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) :
    sosMaxLowerBound d h f ≤ momentMinVal d h f := by
  rw [sosMaxLowerBound_def, momentMinVal_def, sSup_le_iff, Set.forall_mem_image]
  exact fun _ hlam ↦ le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun _ hy ↦
    EReal.coe_le_coe_iff.mpr (hlam.le_truncatedRieszMap hy)

/-- **Weak Moment–SOS Duality** (maximization form):
`momentMaxVal d h f ≤ sosMinUpperBound d h f`. -/
theorem momentMaxVal_le_sosMinUpperBound (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) :
    momentMaxVal d h f ≤ sosMinUpperBound d h f := by
  have hle := sosMaxLowerBound_le_momentMinVal d h (-f)
  rw [sosMaxLowerBound_eq_neg_sosMinUpperBound_neg, momentMinVal_eq_neg_momentMaxVal_neg,
    neg_neg] at hle
  exact EReal.neg_le_neg_iff.mp hle

end WeakDuality

/-! ### Strong moment–SOS duality and certificate attainment under Slater strict feasibility -/

section StrongDuality

private lemma mvTotalDegree_neg {σ : Type*} (p : MvPolynomial σ ℝ) :
    (-p).totalDegree = p.totalDegree :=
  MvPolynomial.totalDegree_neg p

private abbrev PosBoundedIdx (σ : Type*) (d : ℕ) :=
  {α : BoundedDegreeIndex σ (2 * d) // 0 < α.val.degree}

private abbrev LasserreBlockIdx (σ ι : Type*) (d : ℕ) (h : ι → MvPolynomial σ ℝ) :=
  BoundedDegreeIndex σ d ⊕ (Σ j : ι, BoundedDegreeIndex σ (d - polyHalfDegree (h j)))

private noncomputable def lasserreBlockDiag {σ ι : Type*} (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (M₀ : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ)
    (M : ∀ j : ι, Matrix (BoundedDegreeIndex σ (d - polyHalfDegree (h j)))
      (BoundedDegreeIndex σ (d - polyHalfDegree (h j))) ℝ) :
    Matrix (LasserreBlockIdx σ ι d h) (LasserreBlockIdx σ ι d h) ℝ := by
  classical
  exact Matrix.of fun u v ↦ match u, v with
    | Sum.inl α, Sum.inl β => M₀ α β
    | Sum.inr ⟨j₁, α⟩, Sum.inr ⟨j₂, β⟩ => if hj : j₁ = j₂ then M j₁ α (hj ▸ β) else 0
    | _, _ => 0

private lemma lasserreBlockDiag_isSymm {σ ι : Type*} (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    {M₀ : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ}
    {M : ∀ j : ι, Matrix (BoundedDegreeIndex σ (d - polyHalfDegree (h j)))
      (BoundedDegreeIndex σ (d - polyHalfDegree (h j))) ℝ}
    (hM₀ : M₀.IsSymm) (hM : ∀ j : ι, (M j).IsSymm) :
    (lasserreBlockDiag d h M₀ M).IsSymm := by
  classical
  ext u v; rcases u with α | ⟨j₁, α⟩ <;> rcases v with β | ⟨j₂, β⟩
  · simp [lasserreBlockDiag, hM₀.apply β α]
  · simp [lasserreBlockDiag]
  · simp [lasserreBlockDiag]
  · simp only [Matrix.transpose_apply, lasserreBlockDiag, Matrix.of_apply]
    by_cases hj : j₁ = j₂
    · subst hj; simp [(hM j₁).apply β α]
    · simp [hj, Ne.symm hj]

private lemma lasserreBlockDiag_posDef {σ ι : Type*} [Finite σ] [Finite ι]
    (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    {M₀ : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ}
    {M : ∀ j : ι, Matrix (BoundedDegreeIndex σ (d - polyHalfDegree (h j)))
      (BoundedDegreeIndex σ (d - polyHalfDegree (h j))) ℝ}
    (h₀ : M₀.PosDef) (hj : ∀ j : ι, (M j).PosDef) :
    (lasserreBlockDiag d h M₀ M).PosDef := by
  cases nonempty_fintype σ
  cases nonempty_fintype ι
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr
      (lasserreBlockDiag_isSymm d h (Matrix.isHermitian_iff_isSymm.mp h₀.isHermitian)
        fun j ↦ Matrix.isHermitian_iff_isSymm.mp (hj j).isHermitian)) fun w hw ↦ ?_
  have hquad : dotProduct (star w) ((lasserreBlockDiag d h M₀ M).mulVec w) =
      dotProduct (fun α ↦ w (Sum.inl α)) (M₀.mulVec (fun α ↦ w (Sum.inl α))) +
      ∑ j : ι, dotProduct (fun α ↦ w (Sum.inr ⟨j, α⟩))
        ((M j).mulVec (fun α ↦ w (Sum.inr ⟨j, α⟩))) := by
    rw [star_trivial]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_sigma]
    congr 1
    · exact Finset.sum_congr rfl fun α _ ↦
        congrArg (w (Sum.inl α) * ·) (by simp [lasserreBlockDiag])
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦
        congrArg (w (Sum.inr ⟨j, α⟩) * ·) ?_
      have hs : ∑ j₂ : ι, ∑ β, lasserreBlockDiag d h M₀ M (Sum.inr ⟨j, α⟩) (Sum.inr ⟨j₂, β⟩) *
          w (Sum.inr ⟨j₂, β⟩) = ∑ β, M j α β * w (Sum.inr ⟨j, β⟩) := by
        rw [Finset.sum_eq_single j]
        · simp [lasserreBlockDiag]
        · intro j₂ _ hj₂; simp [lasserreBlockDiag, Ne.symm hj₂]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
      simp only [lasserreBlockDiag, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
        zero_add] at hs ⊢
      exact hs
  rw [hquad]
  by_cases hw₀ : (fun α ↦ w (Sum.inl α)) = 0
  · have hex : ∃ j : ι, (fun α ↦ w (Sum.inr ⟨j, α⟩)) ≠ 0 := by
      by_contra hall; push Not at hall; apply hw; ext u; rcases u with α | ⟨j, α⟩
      · exact congrFun hw₀ α
      · exact congrFun (hall j) α
    obtain ⟨j₀, hj₀⟩ := hex
    have hsum := Finset.single_le_sum
      (f := fun j ↦ dotProduct (fun α ↦ w (Sum.inr ⟨j, α⟩))
        ((M j).mulVec (fun α ↦ w (Sum.inr ⟨j, α⟩))))
      (fun j _ ↦ by
        have hnn := (hj j).posSemidef.dotProduct_mulVec_nonneg (fun α ↦ w (Sum.inr ⟨j, α⟩))
        rwa [star_trivial] at hnn)
      (Finset.mem_univ j₀)
    have hpos := (hj j₀).dotProduct_mulVec_pos hj₀
    have hnn0 := h₀.posSemidef.dotProduct_mulVec_nonneg (fun α ↦ w (Sum.inl α))
    rw [star_trivial] at hpos hnn0
    linarith
  · have hsum : 0 ≤ ∑ j : ι, dotProduct (fun α ↦ w (Sum.inr ⟨j, α⟩))
        ((M j).mulVec (fun α ↦ w (Sum.inr ⟨j, α⟩))) :=
      Finset.sum_nonneg fun j _ ↦ by
        have hnn := (hj j).posSemidef.dotProduct_mulVec_nonneg (fun α ↦ w (Sum.inr ⟨j, α⟩))
        rwa [star_trivial] at hnn
    have hpos0 := h₀.dotProduct_mulVec_pos hw₀
    rw [star_trivial] at hpos0
    linarith

private lemma lasserre_riesz_trace_eq {σ ι : Type*} [Fintype σ] [Fintype ι]
    (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (X : Matrix (LasserreBlockIdx σ ι d h) (LasserreBlockIdx σ ι d h) ℝ) :
    Matrix.symmTraceInner
      (lasserreBlockDiag d h (momentMatrix d L)
        (fun j ↦ localizingMatrix (d - polyHalfDegree (h j)) (h j) L)) X =
      L (gramPoly (X.submatrix Sum.inl Sum.inl) +
        ∑ j : ι, h j *
          gramPoly (X.submatrix (fun α ↦ Sum.inr ⟨j, α⟩) (fun α ↦ Sum.inr ⟨j, α⟩))) := by
  classical
  have htr : Matrix.symmTraceInner
      (lasserreBlockDiag d h (momentMatrix d L)
        (fun j ↦ localizingMatrix (d - polyHalfDegree (h j)) (h j) L)) X =
      Matrix.symmTraceInner (momentMatrix d L) (X.submatrix Sum.inl Sum.inl) +
      ∑ j : ι, Matrix.symmTraceInner (localizingMatrix (d - polyHalfDegree (h j)) (h j) L)
        (X.submatrix (fun α ↦ Sum.inr ⟨j, α⟩) (fun α ↦ Sum.inr ⟨j, α⟩)) := by
    simp only [Matrix.symmTraceInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_sum_type, Fintype.sum_sigma, Matrix.submatrix_apply]
    congr 1
    · exact Finset.sum_congr rfl fun α _ ↦ by simp [lasserreBlockDiag]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
      have hs : ∑ j₂ : ι, ∑ β, lasserreBlockDiag d h (momentMatrix d L)
            (fun k ↦ localizingMatrix (d - polyHalfDegree (h k)) (h k) L)
            (Sum.inr ⟨j, α⟩) (Sum.inr ⟨j₂, β⟩) * X (Sum.inr ⟨j₂, β⟩) (Sum.inr ⟨j, α⟩) =
          ∑ β, localizingMatrix (d - polyHalfDegree (h j)) (h j) L α β *
            X (Sum.inr ⟨j, β⟩) (Sum.inr ⟨j, α⟩) := by
        rw [Finset.sum_eq_single j]
        · simp [lasserreBlockDiag]
        · intro j₂ _ hj₂; simp [lasserreBlockDiag, Ne.symm hj₂]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
      simp only [lasserreBlockDiag, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
        zero_add] at hs ⊢
      exact hs
  rw [htr, map_add, map_sum, Matrix.symmTraceInner_comm (momentMatrix d L),
    Matrix.symmTraceInner_def, ← rieszLinearMap_gramPoly_eq_trace_mul]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.symmTraceInner_comm (localizingMatrix _ _ _), Matrix.symmTraceInner_def,
    ← rieszLinearMap_mul_gramPoly_eq_trace_mul]

private def extendMomentVec {σ : Type*} (d : ℕ) (z : PosBoundedIdx σ d → ℝ) :
    BoundedDegreeIndex σ (2 * d) → ℝ :=
  fun α ↦ if hα : 0 < α.val.degree then z ⟨α, hα⟩ else 1

private lemma eq_zero_idx_of_not_pos {σ : Type*} {m : ℕ} {α : BoundedDegreeIndex σ m}
    (hα : ¬0 < α.val.degree) : α = ⟨0, by simp⟩ :=
  Subtype.ext ((Finsupp.degree_eq_zero_iff α.val).mp (Nat.eq_zero_of_not_pos hα))

private lemma extendMomentVec_restrict {σ : Type*} {d : ℕ}
    {y : BoundedDegreeIndex σ (2 * d) → ℝ} (hy0 : y ⟨0, by simp⟩ = 1) :
    extendMomentVec d (fun l : PosBoundedIdx σ d ↦ y l.val) = y := by
  ext α; simp only [extendMomentVec]; split_ifs with hα
  · rfl
  · rw [eq_zero_idx_of_not_pos hα, hy0]

private lemma truncatedRieszMap_extendMomentVec_eq {σ : Type*} [Fintype σ]
    (d : ℕ) (z : PosBoundedIdx σ d → ℝ) :
    truncatedRieszMap d (extendMomentVec d z) =
      MvPolynomial.lcoeff ℝ 0 + ∑ l : PosBoundedIdx σ d, z l • MvPolynomial.lcoeff ℝ l.val.val := by
  refine LinearMap.ext fun p ↦ ?_
  rw [LinearMap.add_apply, LinearMap.sum_apply, truncatedRieszMap_def, MvPolynomial.lcoeff_apply]
  have hpart := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (BoundedDegreeIndex σ (2 * d)))
    (fun α : BoundedDegreeIndex σ (2 * d) ↦ 0 < α.val.degree)
    (fun α ↦ p.coeff α.val * extendMomentVec d z α)).symm
  rw [hpart, add_comm]; congr 1
  · have hfilt : Finset.filter (fun α : BoundedDegreeIndex σ (2 * d) ↦ ¬0 < α.val.degree)
        Finset.univ = {⟨0, by simp⟩} := by
      ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨eq_zero_idx_of_not_pos, fun h0 ↦ by subst h0; simp⟩
    rw [hfilt, Finset.sum_singleton]; simp [extendMomentVec]
  · rw [Finset.sum_subtype (p := fun α : BoundedDegreeIndex σ (2 * d) ↦ 0 < α.val.degree)
        _ (fun _ ↦ by simp)]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [extendMomentVec, l.property, mul_comm]

private noncomputable def lasserreSymmSDP {σ ι : Type*} (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) :
    Optimization.SymmSDP (PosBoundedIdx σ d) (LasserreBlockIdx σ ι d h) where
  cost := lasserreBlockDiag d h (momentMatrix d (MvPolynomial.lcoeff ℝ 0))
    (fun j ↦ localizingMatrix (d - polyHalfDegree (h j)) (h j) (MvPolynomial.lcoeff ℝ 0))
  constraint l := -lasserreBlockDiag d h (momentMatrix d (MvPolynomial.lcoeff ℝ l.val.val))
    (fun j ↦ localizingMatrix (d - polyHalfDegree (h j)) (h j) (MvPolynomial.lcoeff ℝ l.val.val))
  rhs l := f.coeff l.val.val

private lemma lasserreSymmSDP_isSymm {σ ι : Type*} (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) :
    (lasserreSymmSDP d h f).IsSymm :=
  ⟨lasserreBlockDiag_isSymm d h (momentMatrix_isSymm _ _) fun _ ↦ localizingMatrix_isSymm _ _ _,
    fun _ ↦ (lasserreBlockDiag_isSymm d h (momentMatrix_isSymm _ _)
      fun _ ↦ localizingMatrix_isSymm _ _ _).neg⟩

private lemma lasserreSymmSDP_dualSlack {σ ι : Type*} [Fintype σ]
    (d : ℕ) (h : ι → MvPolynomial σ ℝ)
    (f : MvPolynomial σ ℝ) (z : PosBoundedIdx σ d → ℝ) :
    (lasserreSymmSDP d h f).dualSlack z =
      lasserreBlockDiag d h (momentMatrix d (truncatedRieszMap d (extendMomentVec d z)))
        (fun j ↦ localizingMatrix (d - polyHalfDegree (h j)) (h j)
          (truncatedRieszMap d (extendMomentVec d z))) := by
  classical
  have hM : momentMatrix d (truncatedRieszMap d (extendMomentVec d z)) =
      momentMatrix d (MvPolynomial.lcoeff ℝ 0) +
        ∑ l : PosBoundedIdx σ d, z l • momentMatrix d (MvPolynomial.lcoeff ℝ l.val.val) := by
    rw [truncatedRieszMap_extendMomentVec_eq, momentMatrix_add]; congr 1
    induction (Finset.univ : Finset (PosBoundedIdx σ d)) using Finset.induction_on with
    | empty => simp [momentMatrix_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, momentMatrix_add, momentMatrix_smul, ih]
  have hL : ∀ j : ι, localizingMatrix (d - polyHalfDegree (h j)) (h j)
      (truncatedRieszMap d (extendMomentVec d z)) =
      localizingMatrix (d - polyHalfDegree (h j)) (h j) (MvPolynomial.lcoeff ℝ 0) +
        ∑ l : PosBoundedIdx σ d, z l •
          localizingMatrix (d - polyHalfDegree (h j)) (h j) (MvPolynomial.lcoeff ℝ l.val.val) := by
    intro j; rw [truncatedRieszMap_extendMomentVec_eq, localizingMatrix_add_map]; congr 1
    induction (Finset.univ : Finset (PosBoundedIdx σ d)) using Finset.induction_on with
    | empty => simp [localizingMatrix_zero_map]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, localizingMatrix_add_map,
        localizingMatrix_smul_map, ih]
  ext u v; rw [Optimization.SymmSDP.dualSlack_apply]
  rcases u with α | ⟨j₁, α⟩ <;> rcases v with β | ⟨j₂, β⟩
  · have hMαβ := congrFun (congrFun hM α) β
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hMαβ
    simp only [lasserreSymmSDP, lasserreBlockDiag, Matrix.of_apply, Matrix.neg_apply,
      mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    exact hMαβ.symm
  · simp [lasserreSymmSDP, lasserreBlockDiag]
  · simp [lasserreSymmSDP, lasserreBlockDiag]
  · by_cases hj : j₁ = j₂
    · subst hj
      have hLαβ := congrFun (congrFun (hL j₁) α) β
      simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hLαβ
      simp only [lasserreSymmSDP, lasserreBlockDiag, Matrix.of_apply, ↓reduceDIte,
        Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
      exact hLαβ.symm
    · simp [lasserreSymmSDP, lasserreBlockDiag, hj]

private lemma isPutinarSOSUpperBound_of_primalFeasible {σ ι : Type*} [Fintype σ] [Fintype ι]
    {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ 2 * d)
    (hd : ∀ j : ι, polyHalfDegree (h j) ≤ d)
    {X : Matrix (LasserreBlockIdx σ ι d h) (LasserreBlockIdx σ ι d h) ℝ}
    (hX : (lasserreSymmSDP d h f).IsPrimalFeasible X) :
    IsPutinarSOSUpperBound d h f (f.coeff 0 + (lasserreSymmSDP d h f).primalObjective X) := by
  let Q₀ := X.submatrix Sum.inl Sum.inl
  let Q := fun j : ι ↦ X.submatrix (fun α ↦ Sum.inr ⟨j, α⟩) (fun α ↦ Sum.inr ⟨j, α⟩)
  let pX : MvPolynomial σ ℝ := gramPoly Q₀ + ∑ j : ι, h j * gramPoly (Q j)
  refine ⟨gramPoly Q₀, fun j ↦ gramPoly (Q j),
    isBoundedDegreeSOS_gramPoly_of_posSemidef (hX.1.submatrix Sum.inl),
    fun j ↦ isBoundedDegreeSOS_gramPoly_of_posSemidef (hX.1.submatrix (fun α ↦ Sum.inr ⟨j, α⟩)),
    ?_⟩
  have hobj : (lasserreSymmSDP d h f).primalObjective X = pX.coeff 0 := by
    rw [Optimization.SymmSDP.primalObjective_def]
    simpa [lasserreSymmSDP, pX, Q₀, Q] using
      lasserre_riesz_trace_eq d h (MvPolynomial.lcoeff ℝ 0) X
  have hpdeg : pX.totalDegree ≤ 2 * d := by
    refine le_trans (totalDegree_add _ _) (max_le (gramPoly_totalDegree_le Q₀) ?_)
    refine le_trans (totalDegree_finsetSum _ _) (Finset.sup_le fun j _ ↦ ?_)
    calc (h j * gramPoly (Q j)).totalDegree
        ≤ (h j).totalDegree + (gramPoly (Q j)).totalDegree := totalDegree_mul _ _
      _ ≤ 2 * polyHalfDegree (h j) + 2 * (d - polyHalfDegree (h j)) :=
          Nat.add_le_add (totalDegree_le_two_mul_polyHalfDegree (h j))
            (gramPoly_totalDegree_le (Q j))
      _ = 2 * d := by have := hd j; omega
  have hsum_eq : f + pX = C (f.coeff 0 + pX.coeff 0) := by
    rw [eq_sum_boundedDegreeIndex (le_trans (totalDegree_add _ _) (max_le hf hpdeg))]
    have hsingle : ∑ α : BoundedDegreeIndex σ (2 * d),
        C ((f + pX).coeff α.val) * monomial α.val (1 : ℝ) =
            C ((f + pX).coeff 0) * monomial 0 1 := by
      rw [Finset.sum_eq_single ⟨0, by simp⟩]
      · intro α _ hα
        have hpos : 0 < α.val.degree := by
          by_contra hnp; exact hα (eq_zero_idx_of_not_pos hnp)
        have hl := hX.2 ⟨α, hpos⟩
        simp only [lasserreSymmSDP, Matrix.symmTraceInner_neg_left, lasserre_riesz_trace_eq,
          MvPolynomial.lcoeff_apply] at hl
        have hc : (f + pX).coeff α.val = 0 := by
          have hadd := (MvPolynomial.lcoeff ℝ α.val).map_add f pX
          simp only [MvPolynomial.lcoeff_apply] at hadd
          linarith
        rw [hc, map_zero, zero_mul]
      · intro h0; exact False.elim (h0 (Finset.mem_univ _))
    have hc0 := (MvPolynomial.lcoeff ℝ 0).map_add f pX
    simp only [MvPolynomial.lcoeff_apply] at hc0
    rw [hsingle, monomial_zero', map_one, mul_one, hc0]
  rw [hobj]; linear_combination -hsum_eq

/-- **Putinar SOS Upper-Bound Attainment under Slater**: if `IsStrictlyMomentRelaxFeasible d h y₀`
holds and `momentMaxVal d h f < ⊤` (with `f.totalDegree ≤ 2 * d` and
`∀ j, polyHalfDegree (h j) ≤ d`), then some order-`d` Putinar SOS upper bound `lam : ℝ` attains
`momentMaxVal d h f`. -/
theorem exists_isPutinarSOSUpperBound_eq_momentMaxVal_of_slater {σ ι : Type*}
    [Fintype σ] [Fintype ι] {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ 2 * d)
    (hd : ∀ j : ι, polyHalfDegree (h j) ≤ d)
    {y₀ : BoundedDegreeIndex σ (2 * d) → ℝ} (hy₀ : IsStrictlyMomentRelaxFeasible d h y₀)
    (hfin : momentMaxVal d h f < ⊤) :
    ∃ lam : ℝ, IsPutinarSOSUpperBound d h f lam ∧ (lam : EReal) = momentMaxVal d h f := by
  let P := lasserreSymmSDP d h f
  have hz₀ : P.IsStrictlyDualFeasible (fun l ↦ y₀ l.val) := by
    rw [Optimization.SymmSDP.isStrictlyDualFeasible_iff, lasserreSymmSDP_dualSlack,
      extendMomentVec_restrict hy₀.1]
    exact lasserreBlockDiag_posDef d h hy₀.2.1 hy₀.2.2
  have hbot : ⊥ < momentMaxVal d h f := lt_of_lt_of_le (EReal.bot_lt_coe _)
    (le_sSup ⟨y₀, hy₀.isMomentRelaxFeasible, rfl⟩)
  set v := (momentMaxVal d h f).toReal
  have hv : (v : EReal) = momentMaxVal d h f := EReal.coe_toReal hfin.ne hbot.ne'
  have hdual_le : P.dualOptVal ≤ ((v - f.coeff 0 : ℝ) : EReal) := by
    refine Optimization.SymmSDP.dualOptVal_le_iff.mpr fun z hz ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [Optimization.SymmSDP.isDualFeasible_iff, lasserreSymmSDP_dualSlack] at hz
    have hyz : IsMomentRelaxFeasible d h (extendMomentVec d z) := by
      refine ⟨by simp [extendMomentVec], ?_, fun j ↦ ?_⟩
      · convert hz.submatrix Sum.inl; ext α β; simp [lasserreBlockDiag]
      · convert hz.submatrix (fun α ↦ Sum.inr ⟨j, α⟩); ext α β; simp [lasserreBlockDiag]
    have hobj : f.coeff 0 + P.dualObjective z = truncatedRieszMap d (extendMomentVec d z) f := by
      rw [truncatedRieszMap_extendMomentVec_eq, LinearMap.add_apply, LinearMap.sum_apply,
        Optimization.SymmSDP.dualObjective_def]
      simp [P, lasserreSymmSDP, mul_comm]
    have hle_v : truncatedRieszMap d (extendMomentVec d z) f ≤ v :=
      EReal.coe_le_coe_iff.mp (hv.symm ▸ le_sSup ⟨extendMomentVec d z, hyz, rfl⟩)
    linarith
  obtain ⟨X, hXopt, hXeq⟩ := Optimization.SymmSDP.exists_primalOptimal_of_slater
    (lasserreSymmSDP_isSymm d h f) hz₀ (lt_of_le_of_lt hdual_le (EReal.coe_lt_top _))
  let lam := f.coeff 0 + P.primalObjective X
  have hlam : IsPutinarSOSUpperBound d h f lam :=
    isPutinarSOSUpperBound_of_primalFeasible hf hd hXopt.1
  refine ⟨lam, hlam, le_antisymm ?_ ?_⟩
  · rw [← hv, EReal.coe_le_coe_iff]
    have hp_le : P.primalObjective X ≤ v - f.coeff 0 :=
      EReal.coe_le_coe_iff.mp (hXeq ▸ hdual_le)
    dsimp [lam]; linarith
  · exact le_trans (momentMaxVal_le_sosMinUpperBound d h f) (sInf_le ⟨lam, hlam, rfl⟩)

/-- **Lasserre Strong Moment–SOS Duality** (maximization / upper-bound form): under
`f.totalDegree ≤ 2 * d`, `∀ j, polyHalfDegree (h j) ≤ d`, and
`IsStrictlyMomentRelaxFeasible d h y₀`, `momentMaxVal d h f = sosMinUpperBound d h f`. -/
theorem momentMaxVal_eq_sosMinUpperBound_of_slater {σ ι : Type*} [Fintype σ] [Fintype ι]
    {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ 2 * d)
    (hd : ∀ j : ι, polyHalfDegree (h j) ≤ d)
    {y₀ : BoundedDegreeIndex σ (2 * d) → ℝ} (hy₀ : IsStrictlyMomentRelaxFeasible d h y₀) :
    momentMaxVal d h f = sosMinUpperBound d h f := by
  rcases eq_top_or_lt_top (momentMaxVal d h f) with htop | hlt
  · exact le_antisymm (momentMaxVal_le_sosMinUpperBound d h f) (htop ▸ le_top)
  · obtain ⟨lam, hlam, heq⟩ :=
      exists_isPutinarSOSUpperBound_eq_momentMaxVal_of_slater hf hd hy₀ hlt
    exact le_antisymm (momentMaxVal_le_sosMinUpperBound d h f) (heq ▸ sInf_le ⟨lam, hlam, rfl⟩)

/-- **Lasserre Strong Moment–SOS Duality** (minimization / lower-bound form): under
`f.totalDegree ≤ 2 * d`, `∀ j, polyHalfDegree (h j) ≤ d`, and
`IsStrictlyMomentRelaxFeasible d h y₀`, `sosMaxLowerBound d h f = momentMinVal d h f`. -/
theorem sosMaxLowerBound_eq_momentMinVal_of_slater {σ ι : Type*} [Fintype σ] [Fintype ι]
    {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ 2 * d)
    (hd : ∀ j : ι, polyHalfDegree (h j) ≤ d)
    {y₀ : BoundedDegreeIndex σ (2 * d) → ℝ} (hy₀ : IsStrictlyMomentRelaxFeasible d h y₀) :
    sosMaxLowerBound d h f = momentMinVal d h f := by
  rw [sosMaxLowerBound_eq_neg_sosMinUpperBound_neg, momentMinVal_eq_neg_momentMaxVal_neg,
    momentMaxVal_eq_sosMinUpperBound_of_slater ((mvTotalDegree_neg f).symm ▸ hf) hd hy₀]

/-- **Putinar SOS Lower-Bound Attainment under Slater**: if `IsStrictlyMomentRelaxFeasible d h y₀`
holds and `⊥ < momentMinVal d h f` (with `f.totalDegree ≤ 2 * d` and
`∀ j, polyHalfDegree (h j) ≤ d`), then some order-`d` Putinar SOS lower bound `lam : ℝ` attains
`momentMinVal d h f`. -/
theorem exists_isPutinarSOSLowerBound_eq_momentMinVal_of_slater {σ ι : Type*}
    [Fintype σ] [Fintype ι] {d : ℕ} {h : ι → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ 2 * d)
    (hd : ∀ j : ι, polyHalfDegree (h j) ≤ d)
    {y₀ : BoundedDegreeIndex σ (2 * d) → ℝ} (hy₀ : IsStrictlyMomentRelaxFeasible d h y₀)
    (hfin : ⊥ < momentMinVal d h f) :
    ∃ lam : ℝ, IsPutinarSOSLowerBound d h f lam ∧ (lam : EReal) = momentMinVal d h f := by
  have hlt : momentMaxVal d h (-f) < ⊤ := by
    rw [momentMinVal_eq_neg_momentMaxVal_neg] at hfin
    by_contra hge; rw [top_unique (le_of_not_gt hge)] at hfin; simp at hfin
  obtain ⟨μ, hμ, hμeq⟩ := exists_isPutinarSOSUpperBound_eq_momentMaxVal_of_slater
    ((mvTotalDegree_neg f).symm ▸ hf) hd hy₀ hlt
  refine ⟨-μ, ?_, by rw [momentMinVal_eq_neg_momentMaxVal_neg, ← hμeq, EReal.coe_neg]⟩
  rwa [isPutinarSOSLowerBound_iff_isPutinarSOSUpperBound_neg, neg_neg]

end StrongDuality

/-! ### Asymptotic Putinar convergence as `d → ∞` -/

section AsymptoticConvergence

variable {σ ι : Type*} [Finite σ] [Fintype ι]

omit [Finite σ] in
private lemma exists_order_of_mem_quadraticModuleClosure {h : ι → MvPolynomial σ ℝ}
    {p : MvPolynomial σ ℝ} (hp : p ∈ AddSubmonoid.quadraticModuleClosure (Set.range h)) :
    ∃ (d : ℕ) (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ), IsBoundedDegreeSOS d s₀ ∧
      (∀ j : ι, IsBoundedDegreeSOS (d - polyHalfDegree (h j)) (s j)) ∧
      p = s₀ + ∑ j : ι, h j * s j := by
  classical
  rw [AddSubmonoid.quadraticModuleClosure_def] at hp
  induction hp using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩ | ⟨a, _, ⟨i, rfl⟩, rfl⟩
    · exact ⟨a.totalDegree, a ^ 2, 0, isBoundedDegreeSOS_sq le_rfl,
        fun _ ↦ isBoundedDegreeSOS_zero _, by simp⟩
    · refine ⟨polyHalfDegree (h i) + a.totalDegree, 0, fun j ↦ if j = i then a ^ 2 else 0,
        isBoundedDegreeSOS_zero _, fun j ↦ ?_, by simp [mul_ite, mul_comm]⟩
      by_cases hj : j = i
      · simp only [hj, ↓reduceIte, Nat.add_sub_cancel_left]
        exact isBoundedDegreeSOS_sq le_rfl
      · simp only [hj, ↓reduceIte]
        exact isBoundedDegreeSOS_zero _
  | zero => exact ⟨0, 0, 0, isBoundedDegreeSOS_zero 0, fun _ ↦ isBoundedDegreeSOS_zero _, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨d₁, s₀₁, s₁, hs₀₁, hs₁, hx⟩ := ihx
    obtain ⟨d₂, s₀₂, s₂, hs₀₂, hs₂, hy⟩ := ihy
    refine ⟨max d₁ d₂, s₀₁ + s₀₂, fun j ↦ s₁ j + s₂ j,
      (hs₀₁.mono (le_max_left _ _)).add (hs₀₂.mono (le_max_right _ _)),
      fun j ↦ ((hs₁ j).mono (Nat.sub_le_sub_right (le_max_left _ _) _)).add
        ((hs₂ j).mono (Nat.sub_le_sub_right (le_max_right _ _) _)), ?_⟩
    rw [hx, hy]; simp [mul_add, Finset.sum_add_distrib, add_add_add_comm]

/-- Under Archimedeanness of `AddSubmonoid.quadraticModuleClosure (Set.range h)`, any scalar
`lam` strictly below `eval x f` everywhere on `basicClosedSet (Set.range h)` is an order-`d`
Putinar SOS lower bound for all sufficiently large `d ≥ d₀`. -/
theorem exists_isPutinarSOSLowerBound_of_forall_eval_pos {h : ι → MvPolynomial σ ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range h)).IsArchimedeanQuadraticModule)
    {f : MvPolynomial σ ℝ} {lam : ℝ}
    (hpos : ∀ x ∈ MvPolynomial.basicClosedSet (Set.range h), lam < eval x f) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, IsPutinarSOSLowerBound d h f lam := by
  have hmem : f - C lam ∈ AddSubmonoid.quadraticModuleClosure (Set.range h) :=
    MvPolynomial.mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule hArch fun x hx ↦ by
      rw [MvPolynomial.basicClosedSet_quadraticModuleClosure] at hx
      simpa [map_sub, sub_pos] using hpos x hx
  obtain ⟨d₀, s₀, s, hs₀, hs, heq⟩ := exists_order_of_mem_quadraticModuleClosure hmem
  exact ⟨d₀, fun d hd ↦ IsPutinarSOSLowerBound.mono hd ⟨s₀, s, hs₀, hs, heq⟩⟩

/-- **Asymptotic Putinar Convergence** (minimization form): under Archimedeanness of
`AddSubmonoid.quadraticModuleClosure (Set.range h)`, `⨆ d : ℕ, sosMaxLowerBound d h f` equals
`sInf ((fun x ↦ (eval x f : EReal)) '' basicClosedSet (Set.range h))`. -/
theorem iSup_sosMaxLowerBound_eq_sInf_eval {h : ι → MvPolynomial σ ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range h)).IsArchimedeanQuadraticModule)
    (f : MvPolynomial σ ℝ) :
    ⨆ d : ℕ, sosMaxLowerBound d h f =
      sInf ((fun x : σ → ℝ ↦ (eval x f : EReal)) '' MvPolynomial.basicClosedSet (Set.range h)) := by
  refine le_antisymm (iSup_le fun d ↦ ?_) ?_
  · rw [sosMaxLowerBound_def, sSup_le_iff, Set.forall_mem_image]
    exact fun _ hlam ↦ le_sInf_iff.mpr <| Set.forall_mem_image.mpr fun _ hx ↦
      EReal.coe_le_coe_iff.mpr (hlam.le_eval_of_mem hx)
  · generalize hu : (⨆ d : ℕ, sosMaxLowerBound d h f) = u
    have hcert : ∀ lam : ℝ,
        (∀ x ∈ MvPolynomial.basicClosedSet (Set.range h), 0 < eval x f - lam) →
        (lam : EReal) ≤ u := fun lam hpos ↦ by
      rw [← hu]
      obtain ⟨d, hd⟩ := exists_isPutinarSOSLowerBound_of_forall_eval_pos hArch
        fun x hx ↦ sub_pos.mp (hpos x hx)
      exact le_iSup_of_le d (le_sSup ⟨lam, hd d le_rfl, rfl⟩)
    generalize hv : sInf ((fun x : σ → ℝ ↦ (eval x f : EReal)) ''
      MvPolynomial.basicClosedSet (Set.range h)) = v
    induction v using EReal.rec with
    | bot => exact bot_le
    | coe r =>
      have heps : ∀ ε : ℝ, 0 < ε → ((r - ε : ℝ) : EReal) ≤ u := fun ε hε ↦ hcert (r - ε)
        fun x hx ↦ by
          have hle : sInf ((fun x : σ → ℝ ↦ (eval x f : EReal)) ''
              MvPolynomial.basicClosedSet (Set.range h)) ≤ (eval x f : EReal) :=
            sInf_le ⟨x, hx, rfl⟩
          rw [hv, EReal.coe_le_coe_iff] at hle
          linarith
      induction u using EReal.rec with
      | bot => exact False.elim ((EReal.bot_lt_coe (r - 1)).not_ge (heps 1 one_pos))
      | coe a =>
        rw [EReal.coe_le_coe_iff]; by_contra hlt; push Not at hlt
        linarith [EReal.coe_le_coe_iff.mp (heps ((r - a) / 2) (by linarith))]
      | top => exact le_top
    | top =>
      have hall : ∀ M : ℝ, (M : EReal) ≤ u := fun M ↦ hcert M fun x hx ↦ by
        have hle : sInf ((fun x : σ → ℝ ↦ (eval x f : EReal)) ''
            MvPolynomial.basicClosedSet (Set.range h)) ≤ (eval x f : EReal) :=
          sInf_le ⟨x, hx, rfl⟩
        rw [hv] at hle
        exact False.elim ((EReal.coe_lt_top (eval x f)).not_ge hle)
      induction u using EReal.rec with
      | bot => exact False.elim ((EReal.bot_lt_coe 0).not_ge (hall 0))
      | coe a => linarith [EReal.coe_le_coe_iff.mp (hall (a + 1))]
      | top => exact le_rfl

/-- **Asymptotic Putinar Convergence** (maximization form): under Archimedeanness of
`AddSubmonoid.quadraticModuleClosure (Set.range h)`, `⨅ d : ℕ, sosMinUpperBound d h f` equals
`sSup ((fun x ↦ (eval x f : EReal)) '' basicClosedSet (Set.range h))`. -/
theorem iInf_sosMinUpperBound_eq_sSup_eval {h : ι → MvPolynomial σ ℝ}
    (hArch : (AddSubmonoid.quadraticModuleClosure (Set.range h)).IsArchimedeanQuadraticModule)
    (f : MvPolynomial σ ℝ) :
    ⨅ d : ℕ, sosMinUpperBound d h f =
      sSup ((fun x : σ → ℝ ↦ (eval x f : EReal)) '' MvPolynomial.basicClosedSet (Set.range h)) := by
  have hlhs : (⨅ d : ℕ, sosMinUpperBound d h f) = -⨆ d : ℕ, sosMaxLowerBound d h (-f) := by
    rw [EReal.neg_iSup]; refine iInf_congr fun d ↦ ?_
    rw [sosMaxLowerBound_eq_neg_sosMinUpperBound_neg, neg_neg, neg_neg]
  rw [hlhs, iSup_sosMaxLowerBound_eq_sInf_eval hArch (-f), EReal.neg_sInf_image, ← Set.image_comp]
  congr 1; ext x; simp [Function.comp_apply]

end AsymptoticConvergence

/-! ### Univariate unit-interval Slater and boundary witnesses on `Fin 1` -/

section Witnesses

/-- Univariate unit-interval constraint family `h_0(X_0) = 1 - X_0^2` cutting out `[-1, 1]`. -/
noncomputable def unitIntervalConstraint : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  fun _ ↦ 1 - X 0 ^ 2

/-- Definitional formula for `Optimization.SumOfSquares.unitIntervalConstraint`. -/
theorem unitIntervalConstraint_def :
    unitIntervalConstraint = fun _ : Fin 1 ↦ (1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2 := by rfl

@[simp, grind =] lemma unitIntervalConstraint_apply (j : Fin 1) :
    unitIntervalConstraint j = 1 - X 0 ^ 2 := by rfl

/-- Truncated order-`2` moment vector of `(1 / 2) δ_{-1/2} + (1 / 2) δ_{1/2}` on `[-1, 1]`. -/
noncomputable def unitIntervalInteriorMoment : BoundedDegreeIndex (Fin 1) 2 → ℝ :=
  fun α ↦ (1 / 2 : ℝ) * eval (fun _ : Fin 1 ↦ (-1 / 2 : ℝ)) (monomial α.val 1) +
    (1 / 2 : ℝ) * eval (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (monomial α.val 1)

/-- Definitional formula for `Optimization.SumOfSquares.unitIntervalInteriorMoment`. -/
theorem unitIntervalInteriorMoment_def :
    unitIntervalInteriorMoment = fun α : BoundedDegreeIndex (Fin 1) 2 ↦
      (1 / 2 : ℝ) * eval (fun _ : Fin 1 ↦ (-1 / 2 : ℝ)) (monomial α.val 1) +
        (1 / 2 : ℝ) * eval (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (monomial α.val 1) := by rfl

private lemma truncatedRieszMap_unitIntervalInteriorMoment {p : MvPolynomial (Fin 1) ℝ}
    (hp : p.totalDegree ≤ 2) :
    truncatedRieszMap 1 unitIntervalInteriorMoment p =
      (1 / 2 : ℝ) * eval (fun _ : Fin 1 ↦ (-1 / 2 : ℝ)) p +
        (1 / 2 : ℝ) * eval (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) p := by
  have hlin : truncatedRieszMap 1 unitIntervalInteriorMoment p =
      (1 / 2 : ℝ) * truncatedRieszMap 1
          (fun α ↦ eval (fun _ : Fin 1 ↦ (-1 / 2 : ℝ)) (monomial α.val 1)) p +
        (1 / 2 : ℝ) * truncatedRieszMap 1
          (fun α ↦ eval (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) (monomial α.val 1)) p := by
    simp only [truncatedRieszMap_def, unitIntervalInteriorMoment_def, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, truncatedRieszMap_eval_of_totalDegree_le (d := 1) hp,
    truncatedRieszMap_eval_of_totalDegree_le (d := 1) hp]

private lemma polyHalfDegree_unitIntervalConstraint (j : Fin 1) :
    polyHalfDegree (unitIntervalConstraint j) = 1 := by
  rw [unitIntervalConstraint_apply]
  have hle : ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2).totalDegree ≤ 2 := by
    rw [sub_eq_add_neg]
    refine le_trans (totalDegree_add _ _) (max_le ?_ ?_)
    · rw [← map_one (C : ℝ →+* MvPolynomial (Fin 1) ℝ), totalDegree_C]; exact Nat.zero_le 2
    · rw [totalDegree_neg]
      exact le_trans (totalDegree_pow _ _) (by rw [totalDegree_X])
  have hge : 2 ≤ ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2).totalDegree := by
    have hmem : Finsupp.single (0 : Fin 1) 2 ∈
        ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2).support := by
      rw [mem_support_iff, AddMonoidAlgebra.coeff_sub_apply,
        show (1 : MvPolynomial (Fin 1) ℝ).coeff (Finsupp.single 0 2) = 0 from
          coeff_C_of_ne_zero (by simp) 1,
        show (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2 =
          monomial (Finsupp.single 0 2) 1 by rw [X_pow_eq_monomial]]
      simp
    simpa using MvPolynomial.le_totalDegree hmem
  rw [polyHalfDegree_def]; omega

/-- The interior two-atom moment vector `unitIntervalInteriorMoment` is strictly feasible for the
order-`1` Lasserre moment relaxation of `1 - X_0^2 ≥ 0`. -/
theorem isStrictlyMomentRelaxFeasible_unitInterval :
    IsStrictlyMomentRelaxFeasible 1 unitIntervalConstraint unitIntervalInteriorMoment := by
  let x₁ : Fin 1 → ℝ := fun _ ↦ -1 / 2
  let x₂ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  refine ⟨by simp [unitIntervalInteriorMoment_def]; norm_num, ?_, fun j ↦ ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (momentMatrix_isHermitian 1 _) fun c hc ↦ ?_
    rw [star_trivial, dotProduct_momentMatrix_mulVec]
    let q : MvPolynomial (Fin 1) ℝ := ∑ α : BoundedDegreeIndex (Fin 1) 1, C (c α) * monomial α.val 1
    have hq_deg : (q ^ 2).totalDegree ≤ 2 := by
      refine le_trans (totalDegree_pow _ _) ?_
      have hq1 : q.totalDegree ≤ 1 :=
        le_trans (totalDegree_finsetSum _ _)
          (Finset.sup_le fun (α : BoundedDegreeIndex (Fin 1) 1) _ ↦
            le_trans (totalDegree_mul _ _) (by
              rw [totalDegree_C, zero_add]; exact (totalDegree_monomial_le _ _).trans α.property))
      omega
    rw [show (∑ α : BoundedDegreeIndex (Fin 1) 1, C (c α) * monomial α.val 1) ^ 2 = q ^ 2 from rfl,
      truncatedRieszMap_unitIntervalInteriorMoment hq_deg, map_pow, map_pow]
    by_contra hnp
    change ¬0 < (1 / 2 : ℝ) * eval x₁ q ^ 2 + (1 / 2 : ℝ) * eval x₂ q ^ 2 at hnp
    have hsq1 : eval x₁ q = 0 := by nlinarith [sq_nonneg (eval x₁ q), sq_nonneg (eval x₂ q)]
    have hsq2 : eval x₂ q = 0 := by nlinarith [sq_nonneg (eval x₁ q), sq_nonneg (eval x₂ q)]
    let α₀ : BoundedDegreeIndex (Fin 1) 1 := ⟨0, by simp⟩
    let α₁ : BoundedDegreeIndex (Fin 1) 1 := ⟨Finsupp.single 0 1, by simp⟩
    have huniv : (Finset.univ : Finset (BoundedDegreeIndex (Fin 1) 1)) = {α₀, α₁} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hdeg : α.val 0 ≤ 1 := by
        have := α.property; rwa [Finsupp.degree_eq_sum, Fin.sum_univ_one] at this
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdeg with h0 | h1
      · left; exact Subtype.ext (Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; simpa [α₀] using h0)
      · right; exact Subtype.ext (Finsupp.ext fun i ↦ by rw [Fin.eq_zero i]; simpa [α₁] using h1)
    have hne : α₀ ≠ α₁ := fun h ↦ by
      have := congrArg (fun β : BoundedDegreeIndex (Fin 1) 1 ↦ β.val 0) h; simp [α₀, α₁] at this
    have hev : ∀ x : Fin 1 → ℝ, eval x q = c α₀ + c α₁ * x 0 := fun x ↦ by
      change eval x (∑ α ∈ Finset.univ, C (c α) * monomial α.val 1) = _
      rw [huniv, Finset.sum_pair hne]; simp [α₀, α₁, eval_monomial]
    rw [hev x₁] at hsq1; rw [hev x₂] at hsq2
    apply hc; ext α; simp only [Pi.zero_apply]
    rcases Finset.mem_insert.mp (huniv ▸ Finset.mem_univ α) with rfl | hmem'
    · dsimp [x₁, x₂] at hsq1 hsq2; linarith
    · rw [Finset.mem_singleton.mp hmem']; dsimp [x₁, x₂] at hsq1 hsq2; linarith
  · rw [polyHalfDegree_unitIntervalConstraint j]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (localizingMatrix_isHermitian 0 _ _) fun c hc ↦ ?_
    rw [star_trivial, dotProduct_localizingMatrix_mulVec]
    let α₀ : BoundedDegreeIndex (Fin 1) 0 := ⟨0, by simp⟩
    have huniv : (Finset.univ : Finset (BoundedDegreeIndex (Fin 1) 0)) = {α₀} := by
      ext α; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact eq_zero_idx_of_not_pos (by have := α.property; omega)
    have hsum :
        (∑ α : BoundedDegreeIndex (Fin 1) 0, C (c α) * monomial α.val (1 : ℝ)) = C (c α₀) := by
      rw [huniv, Finset.sum_singleton]; simp [α₀]
    rw [hsum, unitIntervalConstraint_apply]
    have hc0 : c α₀ ≠ 0 := fun h0 ↦ hc <| funext fun α ↦ by
      have hα : α ∈ ({α₀} : Finset (BoundedDegreeIndex (Fin 1) 0)) := huniv ▸ Finset.mem_univ α
      rw [Finset.mem_singleton.mp hα, h0]; rfl
    have hg_deg : ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2).totalDegree ≤ 2 := by
      have := polyHalfDegree_unitIntervalConstraint 0
      rw [unitIntervalConstraint_apply, polyHalfDegree_def] at this; omega
    rw [show ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2) * C (c α₀) ^ 2 =
        (c α₀ ^ 2) • ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2) by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow]; ring,
      map_smul, smul_eq_mul, truncatedRieszMap_unitIntervalInteriorMoment hg_deg]
    have hpos : 0 < c α₀ ^ 2 := sq_pos_of_ne_zero hc0
    have hval : (1 / 2 : ℝ) * eval x₁ ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2) +
        (1 / 2 : ℝ) * eval x₂ ((1 : MvPolynomial (Fin 1) ℝ) - X 0 ^ 2) = 3 / 4 := by
      simp [x₁, x₂]; norm_num
    change 0 < c α₀ ^ 2 * ((1 / 2 : ℝ) * eval x₁ (1 - X 0 ^ 2) +
      (1 / 2 : ℝ) * eval x₂ (1 - X 0 ^ 2))
    rw [hval]; linarith

/-- Exact order-`1` Putinar SOS lower bound value `0` for `X_0^2` on `[-1, 1]`. -/
theorem sosMaxLowerBound_unitInterval_sq :
    sosMaxLowerBound 1 unitIntervalConstraint (X 0 ^ 2) = 0 := by
  refine le_antisymm ?_ ?_
  · rw [sosMaxLowerBound_def, sSup_le_iff, Set.forall_mem_image]
    intro lam hlam
    have h0 : (0 : Fin 1 → ℝ) ∈ MvPolynomial.basicClosedSet (Set.range unitIntervalConstraint) := by
      rintro _ ⟨_, rfl⟩; simp [unitIntervalConstraint_apply]
    have hle : lam ≤ 0 := by simpa using hlam.le_eval_of_mem h0
    exact EReal.coe_le_coe_iff.mpr hle
  · have hcert : IsPutinarSOSLowerBound 1 unitIntervalConstraint (X 0 ^ 2) 0 :=
      ⟨X 0 ^ 2, 0, isBoundedDegreeSOS_sq (by simp), fun _ ↦ isBoundedDegreeSOS_zero _, by simp⟩
    exact le_sSup ⟨(0 : ℝ), hcert, rfl⟩

/-- Exact order-`1` moment relaxation minimum value `0` for `X_0^2` on `[-1, 1]`, deduced via
Slater strong duality. -/
theorem momentMinVal_unitInterval_sq :
    momentMinVal 1 unitIntervalConstraint (X 0 ^ 2) = 0 := by
  have hdeg : ((X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ 2).totalDegree ≤ 2 * 1 :=
    le_trans (totalDegree_pow _ _) (by rw [totalDegree_X])
  rw [← sosMaxLowerBound_eq_momentMinVal_of_slater hdeg
    (fun j ↦ (polyHalfDegree_unitIntervalConstraint j).le)
    isStrictlyMomentRelaxFeasible_unitInterval, sosMaxLowerBound_unitInterval_sq]

/-- Negative witness: `0` is not feasible for the order-`1` moment relaxation of
`unitIntervalConstraint`. -/
theorem not_isMomentRelaxFeasible_unitInterval_zero :
    ¬ IsMomentRelaxFeasible 1 unitIntervalConstraint 0 :=
  fun h ↦ one_ne_zero h.1.symm

end Witnesses

end Optimization.SumOfSquares
