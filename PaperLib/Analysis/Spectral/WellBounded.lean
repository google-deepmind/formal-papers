module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.RankOneNet

/-!
# Well-Bounded Operators, Spectral Families, and Type (B) Operators

A bounded linear operator `T` on a normed space `X` over `ℝ` or `ℂ` is *well-bounded* (Smart 1960)
if it admits an `AC[a, b]` functional-calculus polynomial bound

`‖p(T)‖ ≤ K * (‖p(a)‖ + ∫ t in Set.Icc a b, ‖p'(t)‖)`

for all polynomials `p ∈ 𝕜[X]`. A *spectral family* of projections `(E s)_{s : ℝ}` (Ringrose 1960,
Berkson–Dowson 1971, Dowson 1978) is a uniformly norm-bounded, monotone, right-continuous family of
idempotents with strong left-hand limits that vanishes below `a` and equals `1` on `[b, ∞)`. When
`T` is recovered in the strong operator topology as the Riemann–Stieltjes integral
`∫_[a, b]^⊕ t dE(t)` along the directed refinement net of finite partitions of `[a, b]`, `T` is
automatically well-bounded and is called a *well-bounded operator of type (B)*.

This module develops these canonical operator-theoretic definitions, partition-refinement
Riemann–Stieltjes sums, orthogonality of spectral increments, polynomial evaluation and summation
by parts, the implication from Riemann–Stieltjes spectral representation to well-boundedness,
type (B) base cases (real scalar multiples of the identity and arbitrary bounded idempotents),
failure of well-boundedness for `i • id` on nontrivial complex normed spaces, and increasing
sequences of commuting projections.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Well-bounded operators**:
  `ContinuousLinearMap.IsWellBounded`, `ContinuousLinearMap.isWellBounded_def`,
  `ContinuousLinearMap.isWellBounded_iff`,
  `ContinuousLinearMap.isWellBounded_iff_intervalIntegral`.
- **Spectral families of projections**:
  `ContinuousLinearMap.IsConcentratedOn`, `ContinuousLinearMap.isConcentratedOn_def`,
  `ContinuousLinearMap.isConcentratedOn_iff`, `ContinuousLinearMap.IsSpectralFamily`,
  `ContinuousLinearMap.isSpectralFamily_def`, `ContinuousLinearMap.isSpectralFamily_iff`,
  `ContinuousLinearMap.IsSpectralFamily.commute`.
- **Interval partitions and Riemann–Stieltjes operator integrals**:
  `ContinuousLinearMap.IntervalPartition`, `ContinuousLinearMap.IntervalPartition.twoPoint`,
  `ContinuousLinearMap.IntervalPartition.insertPt`,
  `ContinuousLinearMap.IntervalPartition.atTop_neBot`,
  `ContinuousLinearMap.IntervalPartition.orderEmbOfFin_zero_eq_a`,
  `ContinuousLinearMap.IntervalPartition.orderEmbOfFin_last_eq_b`,
  `ContinuousLinearMap.riemannStieltjesSum`, `ContinuousLinearMap.riemannStieltjesSum_const`,
  `ContinuousLinearMap.comp_sub_orderEmbOfFin`, `ContinuousLinearMap.sum_smul_sub_eq`,
  `ContinuousLinearMap.aeval_riemannStieltjesSum`,
  `ContinuousLinearMap.HasRiemannStieltjesIntegral`.
- **Type (B) well-bounded operators, base cases, and sharpness**:
  `ContinuousLinearMap.IsWellBoundedTypeB`,
  `ContinuousLinearMap.isWellBounded_of_hasRiemannStieltjesIntegral_id`,
  `ContinuousLinearMap.isWellBoundedTypeB_of_hasRiemannStieltjesIntegral_id`,
  `ContinuousLinearMap.isWellBoundedTypeB_real_smul_id`,
  `ContinuousLinearMap.isWellBoundedTypeB_zero`,
  `ContinuousLinearMap.isWellBoundedTypeB_id`,
  `ContinuousLinearMap.isWellBoundedTypeB_of_isIdempotentElem`,
  `ContinuousLinearMap.not_isWellBounded_I_smul_id`.
- **Increasing sequences of projections**:
  `ContinuousLinearMap.IsIncreasingProjSeq`, `ContinuousLinearMap.isIncreasingProjSeq_def`,
  `ContinuousLinearMap.isIncreasingProjSeq_iff`, `ContinuousLinearMap.IsIncreasingProjSeq.commute`,
  `ContinuousLinearMap.IsIncreasingProjSeq.ne_of_ne`.

## References

* D. R. Smart, *Conditionally convergent spectral expansions*, J. Austral. Math. Soc. **1**
  (1960), 319–333.
* J. R. Ringrose, *On well-bounded operators*, J. Austral. Math. Soc. **1** (1960), 334–343.
* E. Berkson and H. R. Dowson, *On uniquely decomposable well-bounded operators*, Proc. London
  Math. Soc. (3) **22** (1971), 339–358.
* H. R. Dowson, *Spectral Theory of Linear Operators*, London Mathematical Society Monographs,
  vol. 12, Academic Press, 1978, Chapters 15–17.
* Alan Stoneham, *Constructing Well-bounded Operators not of type (B) on a Class of Inductive
  Limits*, arXiv:2208.08633 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace ContinuousLinearMap

/-! ### Section 1: Well-bounded operators -/

section WellBounded

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A continuous linear operator `T : X →L[𝕜] X` is *well-bounded* if there exist a compact real
interval `[a, b]` and a constant `K > 0` such that `‖p(T)‖` is controlled by the `AC[a, b]` norm
`‖p(a)‖ + ∫_{[a, b]} ‖p'(t)‖ dt` for every polynomial `p : Polynomial 𝕜`. -/
def IsWellBounded (T : X →L[𝕜] X) : Prop :=
  ∃ a b K : ℝ, a ≤ b ∧ 0 < K ∧
    ∀ p : Polynomial 𝕜,
      ‖Polynomial.aeval T p‖ ≤
        K * (‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
          ∫ t in Set.Icc a b,
            ‖Polynomial.aeval (algebraMap ℝ 𝕜 t) (Polynomial.derivative p)‖)

theorem isWellBounded_def (T : X →L[𝕜] X) :
    T.IsWellBounded =
      ∃ a b K : ℝ, a ≤ b ∧ 0 < K ∧
        ∀ p : Polynomial 𝕜,
          ‖Polynomial.aeval T p‖ ≤
            K * (‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
              ∫ t in Set.Icc a b,
                ‖Polynomial.aeval (algebraMap ℝ 𝕜 t) (Polynomial.derivative p)‖) := by
  exact rfl

theorem isWellBounded_iff {T : X →L[𝕜] X} :
    T.IsWellBounded ↔
      ∃ a b K : ℝ, a ≤ b ∧ 0 < K ∧
        ∀ p : Polynomial 𝕜,
          ‖Polynomial.aeval T p‖ ≤
            K * (‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
              ∫ t in Set.Icc a b,
                ‖Polynomial.aeval (algebraMap ℝ 𝕜 t) (Polynomial.derivative p)‖) :=
  Iff.rfl

/-- Characterization of `IsWellBounded` in terms of the oriented interval integral `∫ t in a..b`. -/
theorem isWellBounded_iff_intervalIntegral {T : X →L[𝕜] X} :
    T.IsWellBounded ↔
      ∃ a b K : ℝ, a ≤ b ∧ 0 < K ∧
        ∀ p : Polynomial 𝕜,
          ‖Polynomial.aeval T p‖ ≤
            K * (‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
              ∫ t in a..b,
                ‖Polynomial.aeval (algebraMap ℝ 𝕜 t) (Polynomial.derivative p)‖) := by
  rw [isWellBounded_iff]
  refine exists_congr fun a ↦ exists_congr fun b ↦ exists_congr fun K ↦
    and_congr_right fun hab ↦ and_congr_right fun _ ↦ forall_congr' fun p ↦ ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

end WellBounded

/-! ### Section 2: Spectral families of projections -/

section SpectralFamily

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A projection-valued map `E : ℝ → X →L[𝕜] X` is *concentrated on `[a, b]`* if `a ≤ b`,
`E s = 0` for `s ≤ a` (specifically for `s < a` and at `s = a`), and `E s = 1` for `s ≥ b`
(including `s = b`). -/
def IsConcentratedOn (E : ℝ → X →L[𝕜] X) (a b : ℝ) : Prop :=
  a ≤ b ∧ (∀ s < a, E s = 0) ∧ (∀ s ≥ b, E s = 1) ∧ E a = 0 ∧ E b = 1

theorem isConcentratedOn_def (E : ℝ → X →L[𝕜] X) (a b : ℝ) :
    IsConcentratedOn E a b =
      (a ≤ b ∧ (∀ s < a, E s = 0) ∧ (∀ s ≥ b, E s = 1) ∧ E a = 0 ∧ E b = 1) := by
  exact rfl

theorem isConcentratedOn_iff {E : ℝ → X →L[𝕜] X} {a b : ℝ} :
    IsConcentratedOn E a b ↔
      a ≤ b ∧ (∀ s < a, E s = 0) ∧ (∀ s ≥ b, E s = 1) ∧ E a = 0 ∧ E b = 1 :=
  Iff.rfl

/-- Endpoint order `a ≤ b` from `IsConcentratedOn E a b`. -/
theorem IsConcentratedOn.le {E : ℝ → X →L[𝕜] X} {a b : ℝ} (h : IsConcentratedOn E a b) :
    a ≤ b :=
  h.1

/-- Vanishing strictly to the left of `a` from `IsConcentratedOn E a b`. -/
theorem IsConcentratedOn.eq_zero_of_lt {E : ℝ → X →L[𝕜] X} {a b : ℝ}
    (h : IsConcentratedOn E a b) {s : ℝ} (hs : s < a) : E s = 0 :=
  h.2.1 s hs

/-- Identity value on `[b, ∞)` from `IsConcentratedOn E a b`. -/
theorem IsConcentratedOn.eq_one_of_le {E : ℝ → X →L[𝕜] X} {a b : ℝ}
    (h : IsConcentratedOn E a b) {s : ℝ} (hs : b ≤ s) : E s = 1 :=
  h.2.2.1 s hs

/-- Vanishing at the left endpoint `a` from `IsConcentratedOn E a b`. -/
theorem IsConcentratedOn.eq_zero_left {E : ℝ → X →L[𝕜] X} {a b : ℝ}
    (h : IsConcentratedOn E a b) : E a = 0 :=
  h.2.2.2.1

/-- Identity value at the right endpoint `b` from `IsConcentratedOn E a b`. -/
theorem IsConcentratedOn.eq_one_right {E : ℝ → X →L[𝕜] X} {a b : ℝ}
    (h : IsConcentratedOn E a b) : E b = 1 :=
  h.2.2.2.2

/-- A *spectral family of projections* on `X` (concentrated on a compact interval) is a uniformly
norm-bounded family `E : ℝ → X →L[𝕜] X` of idempotent operators concentrated on some `[a, b]`,
satisfying `E(s) E(t) = E(min(s, t))`, strong right-continuity at every `u ∈ ℝ`, and existence of
strong left-hand limits at every `u ∈ ℝ`. -/
def IsSpectralFamily (E : ℝ → X →L[𝕜] X) : Prop :=
  (∀ s : ℝ, IsIdempotentElem (E s)) ∧
  (∃ a b : ℝ, IsConcentratedOn E a b) ∧
  BddAbove (Set.range fun s : ℝ ↦ ‖E s‖) ∧
  (∀ s t : ℝ, (E s).comp (E t) = E (min s t)) ∧
  (∀ u : ℝ, ∀ x : X,
    Filter.Tendsto (fun s : ℝ ↦ E s x) (nhdsWithin u (Set.Ioi u)) (nhds (E u x)) ∧
    ∃ y : X, Filter.Tendsto (fun s : ℝ ↦ E s x) (nhdsWithin u (Set.Iio u)) (nhds y))

theorem isSpectralFamily_def (E : ℝ → X →L[𝕜] X) :
    IsSpectralFamily E =
      ((∀ s : ℝ, IsIdempotentElem (E s)) ∧
      (∃ a b : ℝ, IsConcentratedOn E a b) ∧
      BddAbove (Set.range fun s : ℝ ↦ ‖E s‖) ∧
      (∀ s t : ℝ, (E s).comp (E t) = E (min s t)) ∧
      (∀ u : ℝ, ∀ x : X,
        Filter.Tendsto (fun s : ℝ ↦ E s x) (nhdsWithin u (Set.Ioi u)) (nhds (E u x)) ∧
        ∃ y : X, Filter.Tendsto (fun s : ℝ ↦ E s x) (nhdsWithin u (Set.Iio u)) (nhds y))) := by
  exact rfl

theorem isSpectralFamily_iff {E : ℝ → X →L[𝕜] X} :
    IsSpectralFamily E ↔
      (∀ s : ℝ, IsIdempotentElem (E s)) ∧
      (∃ a b : ℝ, IsConcentratedOn E a b) ∧
      BddAbove (Set.range fun s : ℝ ↦ ‖E s‖) ∧
      (∀ s t : ℝ, (E s).comp (E t) = E (min s t)) ∧
      (∀ u : ℝ, ∀ x : X,
        Filter.Tendsto (fun s : ℝ ↦ E s x) (nhdsWithin u (Set.Ioi u)) (nhds (E u x)) ∧
        ∃ y : X, Filter.Tendsto (fun s : ℝ ↦ E s x) (nhdsWithin u (Set.Iio u)) (nhds y)) :=
  Iff.rfl

/-- Every operator in a spectral family is idempotent. -/
theorem IsSpectralFamily.isIdempotentElem {E : ℝ → X →L[𝕜] X} (h : IsSpectralFamily E) (s : ℝ) :
    IsIdempotentElem (E s) :=
  h.1 s

/-- Every spectral family is concentrated on some compact interval `[a, b]`. -/
theorem IsSpectralFamily.exists_isConcentratedOn {E : ℝ → X →L[𝕜] X} (h : IsSpectralFamily E) :
    ∃ a b : ℝ, IsConcentratedOn E a b :=
  h.2.1

/-- Operator norms in a spectral family are uniformly bounded above. -/
theorem IsSpectralFamily.bddAbove_norm {E : ℝ → X →L[𝕜] X} (h : IsSpectralFamily E) :
    BddAbove (Set.range fun s : ℝ ↦ ‖E s‖) :=
  h.2.2.1

/-- Composition law `E(s) E(t) = E(min(s, t))` for a spectral family. -/
theorem IsSpectralFamily.comp_eq_min {E : ℝ → X →L[𝕜] X} (h : IsSpectralFamily E) (s t : ℝ) :
    (E s).comp (E t) = E (min s t) :=
  h.2.2.2.1 s t

/-- Strong right-continuity of a spectral family at `u : ℝ`. -/
theorem IsSpectralFamily.tendsto_nhdsWithin_Ioi {E : ℝ → X →L[𝕜] X} (h : IsSpectralFamily E)
    (u : ℝ) (x : X) :
    Filter.Tendsto (fun s : ℝ ↦ E s x) (nhdsWithin u (Set.Ioi u)) (nhds (E u x)) :=
  (h.2.2.2.2 u x).1

/-- Strong left-hand limit existence of a spectral family at `u : ℝ`. -/
theorem IsSpectralFamily.exists_tendsto_nhdsWithin_Iio {E : ℝ → X →L[𝕜] X}
    (h : IsSpectralFamily E) (u : ℝ) (x : X) :
    ∃ y : X, Filter.Tendsto (fun s : ℝ ↦ E s x) (nhdsWithin u (Set.Iio u)) (nhds y) :=
  (h.2.2.2.2 u x).2

/-- Any two projections in a spectral family commute. -/
theorem IsSpectralFamily.commute {E : ℝ → X →L[𝕜] X} (h : IsSpectralFamily E) (s t : ℝ) :
    Commute (E s) (E t) := by
  change (E s).comp (E t) = (E t).comp (E s)
  rw [h.comp_eq_min, h.comp_eq_min, min_comm]

end SpectralFamily

/-! ### Section 3: Interval partitions and Riemann–Stieltjes operator integrals -/

/-- A finite partition of the compact interval `[a, b]` containing both endpoints `a` and `b`. -/
@[ext]
structure IntervalPartition (a b : ℝ) where
  /-- The underlying finite set of partition nodes. -/
  pts : Finset ℝ
  /-- Membership of the left endpoint `a`. -/
  a_mem : a ∈ pts
  /-- Membership of the right endpoint `b`. -/
  b_mem : b ∈ pts
  /-- Inclusion of all partition nodes in `[a, b]`. -/
  pts_subset : ∀ t ∈ pts, t ∈ Set.Icc a b

namespace IntervalPartition

/-- Refinement partial order on `IntervalPartition a b`: `P ≤ Q` iff `P.pts ⊆ Q.pts`. -/
instance instPartialOrder (a b : ℝ) : PartialOrder (IntervalPartition a b) :=
  PartialOrder.lift pts fun _ _ ↦ IntervalPartition.ext

@[simp, grind =]
theorem le_iff_pts_subset {a b : ℝ} {P Q : IntervalPartition a b} :
    P ≤ Q ↔ P.pts ⊆ Q.pts :=
  Iff.rfl

/-- Common refinement semilattice structure on `IntervalPartition a b` given by node union. -/
noncomputable instance instSemilatticeSup (a b : ℝ) :
    SemilatticeSup (IntervalPartition a b) where
  sup P Q :=
    { pts := P.pts ∪ Q.pts
      a_mem := Finset.mem_union_left _ P.a_mem
      b_mem := Finset.mem_union_left _ P.b_mem
      pts_subset := fun t ht ↦ by
        rcases Finset.mem_union.mp ht with hP | hQ
        · exact P.pts_subset t hP
        · exact Q.pts_subset t hQ }
  le_sup_left P Q := Finset.subset_union_left
  le_sup_right P Q := Finset.subset_union_right
  sup_le P Q R hPR hQR := Finset.union_subset hPR hQR

@[simp, grind =]
theorem pts_sup {a b : ℝ} (P Q : IntervalPartition a b) :
    (P ⊔ Q).pts = P.pts ∪ Q.pts :=
  rfl

/-- Existence of a partition of `[a, b]` witnesses `a ≤ b`. -/
theorem le_of_partition {a b : ℝ} (P : IntervalPartition a b) : a ≤ b :=
  (P.pts_subset a P.a_mem).2

/-- The coarse two-endpoint partition `{a, b}` of `[a, b]` for `a ≤ b`. -/
noncomputable def twoPoint {a b : ℝ} (hab : a ≤ b) : IntervalPartition a b where
  pts := {a, b}
  a_mem := by simp
  b_mem := by simp
  pts_subset t ht := by
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact ⟨le_rfl, hab⟩
    · rw [Finset.mem_singleton.mp ht']
      exact ⟨hab, le_rfl⟩

@[simp, grind =]
theorem pts_twoPoint {a b : ℝ} (hab : a ≤ b) : (twoPoint hab).pts = {a, b} := by
  exact rfl

/-- Adjoining a point `c ∈ [a, b]` to a partition `P` produces a finer partition. -/
noncomputable def insertPt {a b : ℝ} (P : IntervalPartition a b) {c : ℝ}
    (hc : c ∈ Set.Icc a b) : IntervalPartition a b where
  pts := insert c P.pts
  a_mem := Finset.mem_insert_of_mem P.a_mem
  b_mem := Finset.mem_insert_of_mem P.b_mem
  pts_subset t ht := by
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact hc
    · exact P.pts_subset t ht'

@[simp, grind =]
theorem pts_insertPt {a b : ℝ} (P : IntervalPartition a b) {c : ℝ} (hc : c ∈ Set.Icc a b) :
    (P.insertPt hc).pts = insert c P.pts := by
  exact rfl

/-- Inserting a point refines the partition. -/
theorem le_insertPt {a b : ℝ} (P : IntervalPartition a b) {c : ℝ} (hc : c ∈ Set.Icc a b) :
    P ≤ P.insertPt hc :=
  Finset.subset_insert c P.pts

/-- When `a ≤ b`, the partition refinement filter `Filter.atTop` on `IntervalPartition a b` is
non-trivial. -/
theorem atTop_neBot {a b : ℝ} (hab : a ≤ b) :
    (Filter.atTop : Filter (IntervalPartition a b)).NeBot := by
  have : Nonempty (IntervalPartition a b) := ⟨twoPoint hab⟩
  exact Filter.atTop_neBot

/-- The first node of the increasing enumeration of `P.pts` is `a`. -/
theorem orderEmbOfFin_zero_eq_a {a b : ℝ} (P : IntervalPartition a b) {m : ℕ}
    (hm : P.pts.card = m + 1) :
    P.pts.orderEmbOfFin hm 0 = a := by
  let t := P.pts.orderEmbOfFin hm
  apply le_antisymm
  · have ha_range : a ∈ Set.range t := by
      rw [Finset.range_orderEmbOfFin]
      exact P.a_mem
    obtain ⟨k, hk⟩ := ha_range
    exact (t.monotone (Fin.zero_le k)).trans_eq hk
  · exact (P.pts_subset (t 0) (Finset.orderEmbOfFin_mem P.pts hm 0)).1

/-- The last node of the increasing enumeration of `P.pts` is `b`. -/
theorem orderEmbOfFin_last_eq_b {a b : ℝ} (P : IntervalPartition a b) {m : ℕ}
    (hm : P.pts.card = m + 1) :
    P.pts.orderEmbOfFin hm (Fin.last m) = b := by
  let t := P.pts.orderEmbOfFin hm
  apply le_antisymm
  · exact (P.pts_subset (t (Fin.last m)) (Finset.orderEmbOfFin_mem P.pts hm (Fin.last m))).2
  · have hb_range : b ∈ Set.range t := by
      rw [Finset.range_orderEmbOfFin]
      exact P.b_mem
    obtain ⟨k, hk⟩ := hb_range
    exact hk.symm.trans_le (t.monotone (Fin.le_last k))

end IntervalPartition

section RiemannStieltjes

private lemma sum_sub_castSucc {G : Type*} [AddCommGroup G] :
    ∀ (m : ℕ) (F : Fin (m + 1) → G),
      ∑ j : Fin m, (F j.succ - F j.castSucc) = F (Fin.last m) - F 0
  | 0, F => by simp
  | m + 1, F => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_sub_castSucc m (fun k ↦ F k.castSucc)
    simp only [Fin.succ_castSucc, Fin.castSucc_zero] at ih ⊢
    rw [ih, Fin.succ_last]
    abel

/-- **Summation by parts (Abel summation)** on `Fin (m + 1)`: rewrites a right-endpoint Stieltjes
sum `∑ j, c(j + 1) • (F(j + 1) - F(j))` into boundary terms minus increments of `c` against left
values `F(j)`. Holds unconditionally for all `m : ℕ` (including `m = 0`). -/
theorem sum_smul_sub_eq {R G : Type*} [Ring R] [AddCommGroup G] [Module R G]
    {m : ℕ} (c : Fin (m + 1) → R) (F : Fin (m + 1) → G) :
    ∑ j : Fin m, c j.succ • (F j.succ - F j.castSucc) =
      c (Fin.last m) • F (Fin.last m) - c 0 • F 0 -
        ∑ j : Fin m, (c j.succ - c j.castSucc) • F j.castSucc := by
  have htel : ∑ j : Fin m, (c j.succ • F j.succ - c j.castSucc • F j.castSucc) =
      c (Fin.last m) • F (Fin.last m) - c 0 • F 0 :=
    sum_sub_castSucc m (fun k ↦ c k • F k)
  have hpoint : ∀ j : Fin m,
      c j.succ • (F j.succ - F j.castSucc) =
        (c j.succ • F j.succ - c j.castSucc • F j.castSucc) -
          (c j.succ - c j.castSucc) • F j.castSucc := by
    intro j
    rw [smul_sub, sub_smul]
    abel
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, htel]

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Right-endpoint Riemann–Stieltjes operator sum
`g(a) E(a) + ∑_{j=0}^{m-1} g(t_{j+1}) (E(t_{j+1}) - E(t_j))` associated with
`P : IntervalPartition a b`. -/
noncomputable def riemannStieltjesSum {a b : ℝ} (g : ℝ → 𝕜) (E : ℝ → X →L[𝕜] X)
    (P : IntervalPartition a b) : X →L[𝕜] X :=
  let hpos : 0 < P.pts.card := Finset.Nonempty.card_pos ⟨a, P.a_mem⟩
  let m : ℕ := P.pts.card - 1
  let hm : P.pts.card = m + 1 := (Nat.sub_add_cancel hpos).symm
  let t : Fin (m + 1) ↪o ℝ := P.pts.orderEmbOfFin hm
  g a • E a + ∑ j : Fin m, g (t j.succ) • (E (t j.succ) - E (t j.castSucc))

theorem riemannStieltjesSum_def {a b : ℝ} (g : ℝ → 𝕜) (E : ℝ → X →L[𝕜] X)
    (P : IntervalPartition a b) :
    riemannStieltjesSum g E P =
      let hpos : 0 < P.pts.card := Finset.Nonempty.card_pos ⟨a, P.a_mem⟩
      let m : ℕ := P.pts.card - 1
      let hm : P.pts.card = m + 1 := (Nat.sub_add_cancel hpos).symm
      let t : Fin (m + 1) ↪o ℝ := P.pts.orderEmbOfFin hm
      g a • E a + ∑ j : Fin m, g (t j.succ) • (E (t j.succ) - E (t j.castSucc)) := by
  exact rfl

theorem riemannStieltjesSum_apply {a b : ℝ} (g : ℝ → 𝕜) (E : ℝ → X →L[𝕜] X)
    (P : IntervalPartition a b) (x : X) :
    riemannStieltjesSum g E P x =
      let hpos : 0 < P.pts.card := Finset.Nonempty.card_pos ⟨a, P.a_mem⟩
      let m : ℕ := P.pts.card - 1
      let hm : P.pts.card = m + 1 := (Nat.sub_add_cancel hpos).symm
      let t : Fin (m + 1) ↪o ℝ := P.pts.orderEmbOfFin hm
      g a • E a x + ∑ j : Fin m, g (t j.succ) • (E (t j.succ) x - E (t j.castSucc) x) := by
  rw [riemannStieltjesSum_def]
  simp

/-- For a constant scalar integrand `fun _ ↦ c`, the Riemann–Stieltjes sum telescopes to
`c • E b`. -/
theorem riemannStieltjesSum_const {a b : ℝ} (c : 𝕜) (E : ℝ → X →L[𝕜] X)
    (P : IntervalPartition a b) :
    riemannStieltjesSum (fun _ ↦ c) E P = c • E b := by
  rw [riemannStieltjesSum_def]
  set m : ℕ := P.pts.card - 1
  have hm : P.pts.card = m + 1 :=
    (Nat.sub_add_cancel (Finset.Nonempty.card_pos ⟨a, P.a_mem⟩)).symm
  change c • E a + ∑ j : Fin m,
      c • (E (P.pts.orderEmbOfFin hm j.succ) - E (P.pts.orderEmbOfFin hm j.castSucc)) = c • E b
  rw [← Finset.smul_sum, sum_sub_castSucc m (fun k ↦ E (P.pts.orderEmbOfFin hm k)),
    P.orderEmbOfFin_zero_eq_a hm, P.orderEmbOfFin_last_eq_b hm, ← smul_add, add_sub_cancel]

/-- Pairwise orthogonality and idempotence of projection increments along any strictly increasing
grid `t : Fin (m + 1) ↪o ℝ` when `E(s) E(u) = E(min(s, u))`. -/
theorem comp_sub_orderEmbOfFin {E : ℝ → X →L[𝕜] X}
    (hmin : ∀ s u : ℝ, (E s).comp (E u) = E (min s u))
    {m : ℕ} (t : Fin (m + 1) ↪o ℝ) (i j : Fin m) :
    (E (t i.succ) - E (t i.castSucc)).comp (E (t j.succ) - E (t j.castSucc)) =
      if i = j then E (t i.succ) - E (t i.castSucc) else 0 := by
  have expand : (E (t i.succ) - E (t i.castSucc)).comp (E (t j.succ) - E (t j.castSucc)) =
      E (min (t i.succ) (t j.succ)) - E (min (t i.succ) (t j.castSucc)) -
        (E (min (t i.castSucc) (t j.succ)) - E (min (t i.castSucc) (t j.castSucc))) := by
    simp only [comp_sub, sub_comp, hmin]
    abel
  rw [expand]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_right_iff.mpr (ne_of_lt hij).elim]
    have h1 : t i.succ ≤ t j.castSucc := t.monotone (Fin.succ_le_castSucc_iff.mpr hij)
    have h2 : t i.castSucc ≤ t i.succ := t.monotone (Fin.castSucc_le_succ i)
    have h3 : t j.castSucc ≤ t j.succ := t.monotone (Fin.castSucc_le_succ j)
    rw [min_eq_left (h1.trans h3), min_eq_left h1, min_eq_left (h2.trans (h1.trans h3)),
      min_eq_left (h2.trans h1), sub_self, sub_self, sub_zero]
  · simp only [↓reduceIte, min_self]
    have h2 : t i.castSucc ≤ t i.succ := t.monotone (Fin.castSucc_le_succ i)
    rw [min_eq_right h2, min_eq_left h2, sub_self, sub_zero]
  · rw [ite_eq_right_iff.mpr (ne_of_gt hji).elim]
    have h1 : t j.succ ≤ t i.castSucc := t.monotone (Fin.succ_le_castSucc_iff.mpr hji)
    have h2 : t i.castSucc ≤ t i.succ := t.monotone (Fin.castSucc_le_succ i)
    have h3 : t j.castSucc ≤ t j.succ := t.monotone (Fin.castSucc_le_succ j)
    rw [min_eq_right (h1.trans h2), min_eq_right (h3.trans (h1.trans h2)),
      min_eq_right h1, min_eq_right (h3.trans h1), sub_sub_sub_cancel_right, sub_self]

/-- Polynomial functional calculus of a Riemann–Stieltjes sum of the identity against a family
satisfying `E a = 0`, `E b = 1`, and `E(s) E(u) = E(min(s, u))`: since the increments form a
complete family of pairwise orthogonal idempotents, `p(S_P) = ∑_j p(t_{j+1}) Δ_j`. -/
theorem aeval_riemannStieltjesSum {a b : ℝ} {E : ℝ → X →L[𝕜] X}
    (ha : E a = 0) (hb : E b = 1) (hmin : ∀ s u : ℝ, (E s).comp (E u) = E (min s u))
    (P : IntervalPartition a b) (p : Polynomial 𝕜) :
    let m : ℕ := P.pts.card - 1
    let hm : P.pts.card = m + 1 :=
      (Nat.sub_add_cancel (Finset.Nonempty.card_pos ⟨a, P.a_mem⟩)).symm
    let t : Fin (m + 1) ↪o ℝ := P.pts.orderEmbOfFin hm
    Polynomial.aeval (riemannStieltjesSum (algebraMap ℝ 𝕜) E P) p =
      ∑ j : Fin m,
        Polynomial.aeval (algebraMap ℝ 𝕜 (t j.succ)) p •
          (E (t j.succ) - E (t j.castSucc)) := by
  set m : ℕ := P.pts.card - 1
  have hm : P.pts.card = m + 1 :=
    (Nat.sub_add_cancel (Finset.Nonempty.card_pos ⟨a, P.a_mem⟩)).symm
  set t : Fin (m + 1) ↪o ℝ := P.pts.orderEmbOfFin hm
  set Δ : Fin m → X →L[𝕜] X := fun j ↦ E (t j.succ) - E (t j.castSucc)
  have hΔ_sum : ∑ j : Fin m, Δ j = 1 := by
    rw [sum_sub_castSucc m (fun k ↦ E (t k)), P.orderEmbOfFin_zero_eq_a hm,
      P.orderEmbOfFin_last_eq_b hm, ha, hb, sub_zero]
  have hΔ_mul : ∀ i j : Fin m, Δ i * Δ j = if i = j then Δ i else 0 :=
    fun i j ↦ comp_sub_orderEmbOfFin hmin t i j
  let ψ : Polynomial 𝕜 →ₐ[𝕜] (X →L[𝕜] X) :=
    { toFun q := ∑ j : Fin m, Polynomial.aeval (algebraMap ℝ 𝕜 (t j.succ)) q • Δ j
      map_one' := by simp [hΔ_sum]
      map_mul' q₁ q₂ := by
        simp only [map_mul]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, smul_mul_smul_comm, hΔ_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      map_zero' := by simp
      map_add' q₁ q₂ := by
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      commutes' c := by
        change ∑ j : Fin m,
            Polynomial.aeval (algebraMap ℝ 𝕜 (t j.succ)) (Polynomial.C c) • Δ j =
          algebraMap 𝕜 (X →L[𝕜] X) c
        simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ← Finset.smul_sum,
          hΔ_sum, smul_assoc, one_smul] }
  have hψ : Polynomial.aeval (riemannStieltjesSum (algebraMap ℝ 𝕜) E P) = ψ := by
    apply Polynomial.algHom_ext
    rw [Polynomial.aeval_X, riemannStieltjesSum_def]
    change algebraMap ℝ 𝕜 a • E a +
        ∑ j : Fin m, algebraMap ℝ 𝕜 (t j.succ) • Δ j =
      ∑ j : Fin m,
        Polynomial.aeval (algebraMap ℝ 𝕜 (t j.succ)) Polynomial.X • Δ j
    simp only [ha, smul_zero, zero_add, Polynomial.aeval_X]
  exact DFunLike.congr_fun hψ p

/-- `HasRiemannStieltjesIntegral g E a b T` means `a ≤ b` and the Riemann–Stieltjes operator sums
`riemannStieltjesSum g E P` converge to `T` in the strong operator topology along the partition
refinement filter `Filter.atTop`. -/
def HasRiemannStieltjesIntegral (g : ℝ → 𝕜) (E : ℝ → X →L[𝕜] X) (a b : ℝ)
    (T : X →L[𝕜] X) : Prop :=
  a ≤ b ∧ ∀ x : X,
    Filter.Tendsto (fun P : IntervalPartition a b ↦ riemannStieltjesSum g E P x)
      Filter.atTop (nhds (T x))

theorem hasRiemannStieltjesIntegral_def (g : ℝ → 𝕜) (E : ℝ → X →L[𝕜] X) (a b : ℝ)
    (T : X →L[𝕜] X) :
    HasRiemannStieltjesIntegral g E a b T =
      (a ≤ b ∧ ∀ x : X,
        Filter.Tendsto (fun P : IntervalPartition a b ↦ riemannStieltjesSum g E P x)
          Filter.atTop (nhds (T x))) := by
  exact rfl

theorem hasRiemannStieltjesIntegral_iff {g : ℝ → 𝕜} {E : ℝ → X →L[𝕜] X} {a b : ℝ}
    {T : X →L[𝕜] X} :
    HasRiemannStieltjesIntegral g E a b T ↔
      a ≤ b ∧ ∀ x : X,
        Filter.Tendsto (fun P : IntervalPartition a b ↦ riemannStieltjesSum g E P x)
          Filter.atTop (nhds (T x)) :=
  Iff.rfl

end RiemannStieltjes

/-! ### Section 4: Well-bounded operators of type (B) -/

section TypeB

private lemma continuous_aeval_algebraMap {𝕜 : Type*} [RCLike 𝕜] (p : Polynomial 𝕜) :
    Continuous (fun s : ℝ ↦ Polynomial.aeval (algebraMap ℝ 𝕜 s) p) := by
  refine Polynomial.induction_on' p
    (fun q₁ q₂ h₁ h₂ ↦ by
      simp_rw [map_add]
      exact continuous_add.comp (h₁.prodMk h₂))
    (fun n c ↦ ?_)
  simp only [Polynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
  exact continuous_const.mul (RCLike.continuous_ofReal.pow n)

private lemma intervalIntegral_aeval_derivative {𝕜 : Type*} [RCLike 𝕜] (p : Polynomial 𝕜)
    (u v : ℝ) :
    ∫ s in u..v, Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p) =
      Polynomial.aeval (algebraMap ℝ 𝕜 v) p - Polynomial.aeval (algebraMap ℝ 𝕜 u) p := by
  refine Polynomial.induction_on' p
    (fun q₁ q₂ h₁ h₂ ↦ by
      simp only [map_add]
      rw [intervalIntegral.integral_add
        ((continuous_aeval_algebraMap _).intervalIntegrable u v)
        ((continuous_aeval_algebraMap _).intervalIntegrable u v), h₁, h₂]
      abel)
    (fun n c ↦ ?_)
  cases n with
  | zero =>
    simp
  | succ k =>
    rw [Polynomial.derivative_monomial, Nat.add_sub_cancel]
    have hint_pow : ∫ s in u..v, ((k : ℝ) + 1) * s ^ k = v ^ (k + 1) - u ^ (k + 1) := by
      have hderiv : ∀ s ∈ Set.uIcc u v,
          HasDerivAt (fun x : ℝ ↦ x ^ (k + 1)) (((k : ℝ) + 1) * s ^ k) s := by
        intro s _
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) s
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (continuous_pow k)).intervalIntegrable u v)
    have hfun : (fun s : ℝ ↦
          Polynomial.aeval (algebraMap ℝ 𝕜 s)
            (Polynomial.monomial k (c * ((k + 1 : ℕ) : 𝕜)))) =
        fun s : ℝ ↦ (((k : ℝ) + 1) * s ^ k) • c := by
      ext s
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
        Algebra.smul_def, map_mul, map_add, Nat.cast_add, Nat.cast_one, map_natCast,
        map_one, map_pow]
      ring
    rw [hfun, intervalIntegral.integral_smul_const, hint_pow]
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply,
      Algebra.smul_def, map_sub, map_pow]
    ring

private lemma norm_aeval_sub_le_intervalIntegral {𝕜 : Type*} [RCLike 𝕜] (p : Polynomial 𝕜)
    {u v : ℝ} (huv : u ≤ v) :
    ‖Polynomial.aeval (algebraMap ℝ 𝕜 v) p - Polynomial.aeval (algebraMap ℝ 𝕜 u) p‖ ≤
      ∫ s in u..v, ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ := by
  rw [← intervalIntegral_aeval_derivative p u v]
  exact intervalIntegral.norm_integral_le_integral_norm huv

private lemma sum_intervalIntegral_adjacent {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ (m : ℕ) (t : Fin (m + 1) → ℝ),
      ∑ j : Fin m, ∫ s in t j.castSucc..t j.succ, f s = ∫ s in t 0..t (Fin.last m), f s
  | 0, t => by simp
  | m + 1, t => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_intervalIntegral_adjacent hf m (fun k ↦ t k.castSucc)
    simp only [Fin.succ_castSucc, Fin.castSucc_zero] at ih ⊢
    rw [ih, Fin.succ_last]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A continuous linear operator `T : X →L[𝕜] X` is *well-bounded of type (B)* if `T` is
well-bounded and admits a spectral family `E` concentrated on a compact interval `[a, b]` such
that `T = ∫_[a, b]^⊕ t dE(t)` in the strong operator topology. -/
def IsWellBoundedTypeB (T : X →L[𝕜] X) : Prop :=
  T.IsWellBounded ∧
    ∃ (E : ℝ → X →L[𝕜] X) (a b : ℝ),
      IsSpectralFamily E ∧ IsConcentratedOn E a b ∧
      HasRiemannStieltjesIntegral (algebraMap ℝ 𝕜) E a b T

theorem isWellBoundedTypeB_def (T : X →L[𝕜] X) :
    T.IsWellBoundedTypeB =
      (T.IsWellBounded ∧
        ∃ (E : ℝ → X →L[𝕜] X) (a b : ℝ),
          IsSpectralFamily E ∧ IsConcentratedOn E a b ∧
          HasRiemannStieltjesIntegral (algebraMap ℝ 𝕜) E a b T) := by
  exact rfl

theorem isWellBoundedTypeB_iff {T : X →L[𝕜] X} :
    T.IsWellBoundedTypeB ↔
      T.IsWellBounded ∧
        ∃ (E : ℝ → X →L[𝕜] X) (a b : ℝ),
          IsSpectralFamily E ∧ IsConcentratedOn E a b ∧
          HasRiemannStieltjesIntegral (algebraMap ℝ 𝕜) E a b T :=
  Iff.rfl

/-- Every well-bounded operator of type (B) is well-bounded. -/
theorem IsWellBoundedTypeB.isWellBounded {T : X →L[𝕜] X} (h : T.IsWellBoundedTypeB) :
    T.IsWellBounded :=
  h.1

private lemma norm_aeval_riemannStieltjesSum_le {a b M : ℝ} {E : ℝ → X →L[𝕜] X}
    (hc : IsConcentratedOn E a b) (hM0 : 0 ≤ M) (hM : ∀ s : ℝ, ‖E s‖ ≤ M)
    (hmin : ∀ s u : ℝ, (E s).comp (E u) = E (min s u))
    (P : IntervalPartition a b) (p : Polynomial 𝕜) :
    ‖Polynomial.aeval (riemannStieltjesSum (algebraMap ℝ 𝕜) E P) p‖ ≤
      (1 + M) * (‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
        ∫ t in Set.Icc a b,
          ‖Polynomial.aeval (algebraMap ℝ 𝕜 t) (Polynomial.derivative p)‖) := by
  have hab : a ≤ b := hc.le
  rw [aeval_riemannStieltjesSum hc.eq_zero_left hc.eq_one_right hmin P p]
  set m : ℕ := P.pts.card - 1
  have hm : P.pts.card = m + 1 :=
    (Nat.sub_add_cancel (Finset.Nonempty.card_pos ⟨a, P.a_mem⟩)).symm
  set t : Fin (m + 1) ↪o ℝ := P.pts.orderEmbOfFin hm
  let c : Fin (m + 1) → 𝕜 := fun k ↦ Polynomial.aeval (algebraMap ℝ 𝕜 (t k)) p
  change ‖∑ j : Fin m, c j.succ • (E (t j.succ) - E (t j.castSucc))‖ ≤ _
  rw [sum_smul_sub_eq c (fun k ↦ E (t k)), P.orderEmbOfFin_zero_eq_a hm,
    P.orderEmbOfFin_last_eq_b hm, hc.eq_zero_left, hc.eq_one_right, smul_zero, sub_zero]
  have hcont : Continuous fun s : ℝ ↦
      ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ :=
    (continuous_aeval_algebraMap (Polynomial.derivative p)).norm
  have hint_eq : ∫ s in a..b, ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ =
      ∫ s in Set.Icc a b, ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]
  have hInt_nonneg : 0 ≤
      ∫ s in Set.Icc a b, ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ :=
    MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
  have hbnd_b : ‖c (Fin.last m) • (1 : X →L[𝕜] X)‖ ≤
      ‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
        ∫ s in Set.Icc a b, ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ := by
    have hc_last : c (Fin.last m) = Polynomial.aeval (algebraMap ℝ 𝕜 b) p := by
      simp [c, t, P.orderEmbOfFin_last_eq_b hm]
    calc ‖c (Fin.last m) • (1 : X →L[𝕜] X)‖
        = ‖Polynomial.aeval (algebraMap ℝ 𝕜 b) p‖ * ‖(1 : X →L[𝕜] X)‖ := by
          rw [hc_last, norm_smul]
      _ ≤ ‖Polynomial.aeval (algebraMap ℝ 𝕜 b) p‖ * 1 :=
          mul_le_mul_of_nonneg_left norm_id_le (norm_nonneg _)
      _ = ‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p +
            (Polynomial.aeval (algebraMap ℝ 𝕜 b) p -
              Polynomial.aeval (algebraMap ℝ 𝕜 a) p)‖ := by ring_nf
      _ ≤ ‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
            ‖Polynomial.aeval (algebraMap ℝ 𝕜 b) p -
              Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ := norm_add_le _ _
      _ ≤ ‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
            ∫ s in Set.Icc a b,
              ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ := by
          gcongr
          rw [← hint_eq]
          exact norm_aeval_sub_le_intervalIntegral p hab
  have hbnd_sum : ‖∑ j : Fin m, (c j.succ - c j.castSucc) • E (t j.castSucc)‖ ≤
      M * ∫ s in Set.Icc a b,
        ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ := by
    calc ‖∑ j : Fin m, (c j.succ - c j.castSucc) • E (t j.castSucc)‖
        ≤ ∑ j : Fin m, ‖(c j.succ - c j.castSucc) • E (t j.castSucc)‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, ‖c j.succ - c j.castSucc‖ * ‖E (t j.castSucc)‖ := by
          simp_rw [norm_smul]
      _ ≤ ∑ j : Fin m,
            (∫ s in t j.castSucc..t j.succ,
              ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖) * M := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_ (hM _) (norm_nonneg _) ?_
          · exact norm_aeval_sub_le_intervalIntegral p (t.monotone (Fin.castSucc_le_succ j))
          · exact le_trans (norm_nonneg _)
              (norm_aeval_sub_le_intervalIntegral p (t.monotone (Fin.castSucc_le_succ j)))
      _ = M * ∑ j : Fin m,
            ∫ s in t j.castSucc..t j.succ,
              ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ := by
          rw [← Finset.sum_mul, mul_comm]
      _ = M * ∫ s in Set.Icc a b,
            ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ := by
          rw [sum_intervalIntegral_adjacent hcont m t, P.orderEmbOfFin_zero_eq_a hm,
            P.orderEmbOfFin_last_eq_b hm, hint_eq]
  calc ‖c (Fin.last m) • (1 : X →L[𝕜] X) -
          ∑ j : Fin m, (c j.succ - c j.castSucc) • E (t j.castSucc)‖
      ≤ ‖c (Fin.last m) • (1 : X →L[𝕜] X)‖ +
          ‖∑ j : Fin m, (c j.succ - c j.castSucc) • E (t j.castSucc)‖ := norm_sub_le _ _
    _ ≤ (‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
          ∫ s in Set.Icc a b,
            ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖) +
          M * ∫ s in Set.Icc a b,
            ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖ :=
        add_le_add hbnd_b hbnd_sum
    _ ≤ (1 + M) * (‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
          ∫ s in Set.Icc a b,
            ‖Polynomial.aeval (algebraMap ℝ 𝕜 s) (Polynomial.derivative p)‖) := by
        have hpa : 0 ≤ ‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ := norm_nonneg _
        nlinarith

/-- If `T` is represented in the strong operator topology as the Riemann–Stieltjes integral
`∫_[a, b]^⊕ t dE(t)` of a spectral family `E` concentrated on `[a, b]`, then `T` is well-bounded
(with interval `[a, b]` and constant `1 + M`, where `‖E s‖ ≤ M`). Completeness of `X` is not
required. -/
theorem isWellBounded_of_hasRiemannStieltjesIntegral_id {E : ℝ → X →L[𝕜] X} {a b : ℝ}
    {T : X →L[𝕜] X} (hE : IsSpectralFamily E) (hc : IsConcentratedOn E a b)
    (hint : HasRiemannStieltjesIntegral (algebraMap ℝ 𝕜) E a b T) :
    T.IsWellBounded := by
  obtain ⟨M₀, hM₀⟩ := hE.bddAbove_norm
  let M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ s : ℝ, ‖E s‖ ≤ M := fun s ↦
    (hM₀ (Set.mem_range_self s)).trans (le_max_left M₀ 0)
  let B : Polynomial 𝕜 → ℝ := fun p ↦
    (1 + M) * (‖Polynomial.aeval (algebraMap ℝ 𝕜 a) p‖ +
      ∫ t in Set.Icc a b,
        ‖Polynomial.aeval (algebraMap ℝ 𝕜 t) (Polynomial.derivative p)‖)
  have hB_nonneg : ∀ p : Polynomial 𝕜, 0 ≤ B p := fun p ↦
    mul_nonneg (by linarith) (add_nonneg (norm_nonneg _)
      (MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _))
  have hSP_bound : ∀ (p : Polynomial 𝕜) (P : IntervalPartition a b),
      ‖Polynomial.aeval (riemannStieltjesSum (algebraMap ℝ 𝕜) E P) p‖ ≤ B p :=
    fun p P ↦ norm_aeval_riemannStieltjesSum_le hc hM0 hM hE.comp_eq_min P p
  have haeval_tendsto : ∀ (p : Polynomial 𝕜) (x : X),
      Filter.Tendsto
        (fun P : IntervalPartition a b ↦
          Polynomial.aeval (riemannStieltjesSum (algebraMap ℝ 𝕜) E P) p x)
        Filter.atTop (nhds (Polynomial.aeval T p x)) := by
    intro p
    refine Polynomial.induction_on p
      (fun c x ↦ by
        simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_apply,
          one_apply_eq_self]
        exact tendsto_const_nhds)
      (fun q₁ q₂ h₁ h₂ x ↦ by
        simp only [map_add, add_apply]
        exact (h₁ x).add (h₂ x))
      (fun n c ih x ↦ ?_)
    have hmul : Polynomial.C c * Polynomial.X ^ (n + 1) =
        (Polynomial.C c * Polynomial.X ^ n) * Polynomial.X := by ring
    have hstep : ∀ S : X →L[𝕜] X,
        Polynomial.aeval S (Polynomial.C c * Polynomial.X ^ (n + 1)) =
          (Polynomial.aeval S (Polynomial.C c * Polynomial.X ^ n)).comp S := by
      intro S
      rw [hmul, map_mul, Polynomial.aeval_X, ContinuousLinearMap.mul_def]
    simp_rw [hstep]
    exact ContinuousLinearMap.tendsto_comp_apply_of_eventually_norm_le ih hint.2
      (Filter.Eventually.of_forall (hSP_bound (Polynomial.C c * Polynomial.X ^ n))) x
  have _ : (Filter.atTop : Filter (IntervalPartition a b)).NeBot :=
    IntervalPartition.atTop_neBot hc.le
  refine ⟨a, b, 1 + M, hc.le, by linarith, fun p ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (hB_nonneg p) fun x ↦ ?_
  refine le_of_tendsto (haeval_tendsto p x).norm (Filter.Eventually.of_forall fun P ↦ ?_)
  exact (ContinuousLinearMap.le_opNorm _ x).trans
    (mul_le_mul_of_nonneg_right (hSP_bound p P) (norm_nonneg x))

/-- Any operator represented in the strong operator topology as `∫_[a, b]^⊕ t dE(t)` for a
spectral family `E` concentrated on `[a, b]` is well-bounded of type (B). -/
theorem isWellBoundedTypeB_of_hasRiemannStieltjesIntegral_id {E : ℝ → X →L[𝕜] X} {a b : ℝ}
    {T : X →L[𝕜] X} (hE : IsSpectralFamily E) (hc : IsConcentratedOn E a b)
    (hint : HasRiemannStieltjesIntegral (algebraMap ℝ 𝕜) E a b T) :
    T.IsWellBoundedTypeB :=
  ⟨isWellBounded_of_hasRiemannStieltjesIntegral_id hE hc hint, E, a, b, hE, hc, hint⟩

/-! ### Section 5: Base cases and sharpness -/

/-- Every real scalar multiple `algebraMap ℝ 𝕜 c • id` of the identity operator on `X` is
well-bounded of type (B), represented by the step spectral family `E s = if s < c then 0 else 1`
concentrated on `[c - 1, c]`. -/
theorem isWellBoundedTypeB_real_smul_id (c : ℝ) :
    (algebraMap ℝ 𝕜 c • ContinuousLinearMap.id 𝕜 X).IsWellBoundedTypeB := by
  let E : ℝ → X →L[𝕜] X := fun s ↦ if s < c then 0 else 1
  have hc : IsConcentratedOn E (c - 1) c := by
    refine ⟨by linarith, fun s hs ↦ ?_, fun s hs ↦ ?_, ?_, ?_⟩
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : s < c) h
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs)
    · exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : c - 1 < c) h
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl c)
  have hE : IsSpectralFamily E := by
    refine ⟨fun s ↦ ?_, ⟨c - 1, c, hc⟩, ⟨‖(1 : X →L[𝕜] X)‖, ?_⟩, fun s t ↦ ?_, fun u x ↦ ⟨?_, ?_⟩⟩
    · dsimp only [E]
      split_ifs
      · exact IsIdempotentElem.zero
      · exact IsIdempotentElem.one
    · rintro _ ⟨s, rfl⟩
      dsimp only [E]
      split_ifs
      · simp
      · exact le_rfl
    · by_cases hs : s < c <;> by_cases ht : t < c
      · have hmin : min s t < c := lt_of_le_of_lt (min_le_left s t) hs
        simp [E, hs, ht, hmin]
      · have hmin : min s t < c := lt_of_le_of_lt (min_le_left s t) hs
        simp [E, hs, ht, hmin]
      · have hmin : min s t < c := lt_of_le_of_lt (min_le_right s t) ht
        simp [E, hs, ht, hmin]
      · have hmin : ¬ min s t < c := not_lt.mpr (le_min (not_lt.mp hs) (not_lt.mp ht))
        simp only [E, hs, ht, hmin, ↓reduceIte]
        rfl
    · by_cases hu : u < c
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hu)] with s (hs : s < c)
        simp [E, hs, hu]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : u < s)
        have hsc : ¬ s < c := by linarith [not_lt.mp hu]
        simp [E, hu, hsc]
    · by_cases hu : u ≤ c
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < u)
        have hsc : s < c := lt_of_lt_of_le hs hu
        simp [E, hsc]
      · refine ⟨x, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.mp hu))] with s (hs : c < s)
        have hsc : ¬ s < c := not_lt.mpr hs.le
        simp [E, hsc]
  have hint : HasRiemannStieltjesIntegral (algebraMap ℝ 𝕜) E (c - 1) c
      (algebraMap ℝ 𝕜 c • ContinuousLinearMap.id 𝕜 X) := by
    refine ⟨by linarith, fun x ↦ ?_⟩
    have hsum_eq : ∀ P : IntervalPartition (c - 1) c,
        riemannStieltjesSum (algebraMap ℝ 𝕜) E P =
          algebraMap ℝ 𝕜 c • ContinuousLinearMap.id 𝕜 X := by
      intro P
      rw [riemannStieltjesSum_def]
      set m : ℕ := P.pts.card - 1
      have hm : P.pts.card = m + 1 :=
        (Nat.sub_add_cancel (Finset.Nonempty.card_pos ⟨c - 1, P.a_mem⟩)).symm
      set t : Fin (m + 1) ↪o ℝ := P.pts.orderEmbOfFin hm
      change algebraMap ℝ 𝕜 (c - 1) • E (c - 1) +
          ∑ j : Fin m, algebraMap ℝ 𝕜 (t j.succ) • (E (t j.succ) - E (t j.castSucc)) = _
      have hcard : 2 ≤ P.pts.card := by
        have hsub : ({c - 1, c} : Finset ℝ) ⊆ P.pts := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact P.a_mem
          · rw [Finset.mem_singleton.mp hz']
            exact P.b_mem
        have hc2 : ({c - 1, c} : Finset ℝ).card = 2 :=
          Finset.card_pair (by linarith)
        linarith [Finset.card_le_card hsub]
      have hm_pos : 0 < m := by omega
      let j_last : Fin m := ⟨m - 1, by omega⟩
      have hj_succ : j_last.succ = Fin.last m := by
        ext
        simp [j_last]
        omega
      rw [hc.eq_zero_left, smul_zero, zero_add, Finset.sum_eq_single j_last]
      · rw [hj_succ, P.orderEmbOfFin_last_eq_b hm, hc.eq_one_right]
        have hlt : t j_last.castSucc < c := by
          rw [← P.orderEmbOfFin_last_eq_b hm, ← hj_succ]
          exact t.strictMono Fin.castSucc_lt_succ
        have hE0 : E (t j_last.castSucc) = 0 := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
        rw [hE0, sub_zero]
        rfl
      · intro j _ hj_ne
        have hj_lt : j.succ < Fin.last m := by
          refine lt_of_le_of_ne (Fin.le_last j.succ) fun heq ↦ hj_ne ?_
          ext
          have := congrArg Fin.val heq
          simp only [Fin.val_succ, Fin.val_last] at this
          simp [j_last]
          omega
        have h1 : t j.succ < c := by
          rw [← P.orderEmbOfFin_last_eq_b hm]
          exact t.strictMono hj_lt
        have h2 : t j.castSucc < c :=
          lt_trans (t.strictMono Fin.castSucc_lt_succ) h1
        have hE1 : E (t j.succ) = 0 := ite_eq_left_iff.mpr fun h ↦ absurd h1 h
        have hE2 : E (t j.castSucc) = 0 := ite_eq_left_iff.mpr fun h ↦ absurd h2 h
        rw [hE1, hE2, sub_self, smul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ j_last) hmem
    simp_rw [hsum_eq]
    exact tendsto_const_nhds
  exact isWellBoundedTypeB_of_hasRiemannStieltjesIntegral_id hE hc hint

/-- The zero operator `(0 : X →L[𝕜] X)` is well-bounded of type (B). -/
theorem isWellBoundedTypeB_zero : (0 : X →L[𝕜] X).IsWellBoundedTypeB := by
  simpa using isWellBoundedTypeB_real_smul_id (𝕜 := 𝕜) (X := X) 0

/-- The identity operator `ContinuousLinearMap.id 𝕜 X` is well-bounded of type (B). -/
theorem isWellBoundedTypeB_id : (ContinuousLinearMap.id 𝕜 X).IsWellBoundedTypeB := by
  simpa using isWellBoundedTypeB_real_smul_id (𝕜 := 𝕜) (X := X) 1

/-- Every continuous idempotent operator `P : X →L[𝕜] X` (`P² = P`) is well-bounded of type (B),
represented by the three-step spectral family `E s = 0` (`s < 0`), `1 - P` (`0 ≤ s < 1`), `1`
(`s ≥ 1`) concentrated on `[-1, 1]`. -/
theorem isWellBoundedTypeB_of_isIdempotentElem {P : X →L[𝕜] X} (hP : IsIdempotentElem P) :
    P.IsWellBoundedTypeB := by
  let Q : X →L[𝕜] X := 1 - P
  have hQ : IsIdempotentElem Q := hP.one_sub
  let E : ℝ → X →L[𝕜] X := fun s ↦ if s < 0 then 0 else if s < 1 then Q else 1
  have hc : IsConcentratedOn E (-1) 1 := by
    refine ⟨by norm_num, fun s hs ↦ ?_, fun s hs ↦ ?_, ?_, ?_⟩
    · have hs0 : s < 0 := by linarith
      simp [E, hs0]
    · have hs0 : ¬ s < 0 := by linarith
      have hs1 : ¬ s < 1 := not_lt.mpr hs
      simp [E, hs0, hs1]
    · simp [E]
    · simp [E]
  have hE : IsSpectralFamily E := by
    refine ⟨fun s ↦ ?_, ⟨-1, 1, hc⟩, ⟨‖Q‖ + ‖(1 : X →L[𝕜] X)‖, ?_⟩,
      fun s t ↦ ?_, fun u x ↦ ⟨?_, ?_⟩⟩
    · dsimp only [E]
      split_ifs
      · exact IsIdempotentElem.zero
      · exact hQ
      · exact IsIdempotentElem.one
    · rintro _ ⟨s, rfl⟩
      dsimp only [E]
      split_ifs
      · simp only [norm_zero]
        positivity
      · linarith [norm_nonneg (1 : X →L[𝕜] X)]
      · linarith [norm_nonneg Q]
    · have hQQ : Q.comp Q = Q := hQ.eq
      have hQ1 : Q.comp (1 : X →L[𝕜] X) = Q := by ext; rfl
      have h1Q : (1 : X →L[𝕜] X).comp Q = Q := by ext; rfl
      have h11 : (1 : X →L[𝕜] X).comp (1 : X →L[𝕜] X) = 1 := by ext; rfl
      rcases le_total s t with hst | hts
      · rw [min_eq_left hst]
        by_cases hs0 : s < 0
        · simp [E, hs0]
        · by_cases hs1 : s < 1
          · by_cases ht1 : t < 1
            · have ht0 : ¬ t < 0 := by linarith
              simp [E, hs0, hs1, ht0, ht1, hQQ]
            · have ht0 : ¬ t < 0 := by linarith
              simp [E, hs0, hs1, ht0, ht1, hQ1]
          · have ht0 : ¬ t < 0 := by linarith
            have ht1 : ¬ t < 1 := by linarith
            simp [E, hs0, hs1, ht0, ht1, h11]
      · rw [min_eq_right hts]
        by_cases ht0 : t < 0
        · simp [E, ht0]
        · by_cases ht1 : t < 1
          · by_cases hs1 : s < 1
            · have hs0 : ¬ s < 0 := by linarith
              simp [E, hs0, hs1, ht0, ht1, hQQ]
            · have hs0 : ¬ s < 0 := by linarith
              simp [E, hs0, hs1, ht0, ht1, h1Q]
          · have hs0 : ¬ s < 0 := by linarith
            have hs1 : ¬ s < 1 := by linarith
            simp [E, hs0, hs1, ht0, ht1, h11]
    · by_cases hu0 : u < 0
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hu0)] with s (hs : s < 0)
        simp [E, hs, hu0]
      · by_cases hu1 : u < 1
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Iio_mem_nhds hu1)] with s (hsu : u < s) (hs1 : s < 1)
          have hs0 : ¬ s < 0 := by linarith
          simp [E, hu0, hu1, hs0, hs1]
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hsu : u < s)
          have hs0 : ¬ s < 0 := by linarith
          have hs1 : ¬ s < 1 := by linarith
          simp [E, hu0, hu1, hs0, hs1]
    · by_cases hu0 : u ≤ 0
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s (hsu : s < u)
        have hs0 : s < 0 := lt_of_lt_of_le hsu hu0
        simp [E, hs0]
      · by_cases hu1 : u ≤ 1
        · refine ⟨Q x, tendsto_const_nhds.congr' ?_⟩
          filter_upwards [self_mem_nhdsWithin,
              nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.mp hu0))] with s (hsu : s < u) (hs0 : 0 < s)
          have hs0' : ¬ s < 0 := not_lt.mpr hs0.le
          have hs1 : s < 1 := lt_of_lt_of_le hsu hu1
          simp [E, hs0', hs1]
        · refine ⟨x, tendsto_const_nhds.congr' ?_⟩
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (not_le.mp hu1))] with s (hs1 : 1 < s)
          have hs0' : ¬ s < 0 := by linarith
          have hs1' : ¬ s < 1 := not_lt.mpr hs1.le
          simp [E, hs0', hs1']
  have hint : HasRiemannStieltjesIntegral (algebraMap ℝ 𝕜) E (-1) 1 P := by
    refine ⟨by norm_num, fun x ↦ ?_⟩
    have h11_le : (-1 : ℝ) ≤ 1 := by norm_num
    have h0_Icc : (0 : ℝ) ∈ Set.Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
    let P₀ : IntervalPartition (-1) 1 := (IntervalPartition.twoPoint h11_le).insertPt h0_Icc
    have h0_P₀ : (0 : ℝ) ∈ P₀.pts := by
      rw [show P₀.pts = insert 0 (IntervalPartition.twoPoint h11_le).pts from
        IntervalPartition.pts_insertPt _ h0_Icc]
      exact Finset.mem_insert_self 0 _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.mem_atTop P₀] with R hR
    have h0_mem : (0 : ℝ) ∈ R.pts := hR h0_P₀
    have hsum_eq : riemannStieltjesSum (algebraMap ℝ 𝕜) E R = P := by
      rw [riemannStieltjesSum_def]
      set m : ℕ := R.pts.card - 1
      have hm : R.pts.card = m + 1 :=
        (Nat.sub_add_cancel (Finset.Nonempty.card_pos ⟨-1, R.a_mem⟩)).symm
      set t : Fin (m + 1) ↪o ℝ := R.pts.orderEmbOfFin hm
      change algebraMap ℝ 𝕜 (-1) • E (-1) +
          ∑ j : Fin m, algebraMap ℝ 𝕜 (t j.succ) • (E (t j.succ) - E (t j.castSucc)) = P
      have h0_range : (0 : ℝ) ∈ Set.range t := by
        rw [Finset.range_orderEmbOfFin]
        exact h0_mem
      obtain ⟨k₀, hk₀⟩ := h0_range
      have hcard : 2 ≤ R.pts.card := by
        have hsub : ({-1, 1} : Finset ℝ) ⊆ R.pts := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact R.a_mem
          · rw [Finset.mem_singleton.mp hz']
            exact R.b_mem
        have hc2 : ({-1, 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
        linarith [Finset.card_le_card hsub]
      have hm_pos : 0 < m := by omega
      let j_last : Fin m := ⟨m - 1, by omega⟩
      have hj_succ : j_last.succ = Fin.last m := by
        ext
        simp [j_last]
        omega
      have hk₀_lt_last : k₀ < Fin.last m := by
        refine lt_of_le_of_ne (Fin.le_last k₀) fun heq ↦ ?_
        have hb : t (Fin.last m) = 1 := R.orderEmbOfFin_last_eq_b hm
        rw [← heq, hk₀] at hb
        norm_num at hb
      have hk₀_le_jlast : k₀ ≤ j_last.castSucc := by
        rw [Fin.le_def]
        have hlt_val : k₀.val < m := by simpa using Fin.lt_def.mp hk₀_lt_last
        simp only [Fin.val_castSucc, j_last]
        omega
      rw [hc.eq_zero_left, smul_zero, zero_add, Finset.sum_eq_single j_last]
      · rw [hj_succ, R.orderEmbOfFin_last_eq_b hm, hc.eq_one_right, map_one, one_smul]
        have h0_le : 0 ≤ t j_last.castSucc := by
          rw [← hk₀]
          exact t.monotone hk₀_le_jlast
        have hlt1 : t j_last.castSucc < 1 := by
          rw [← R.orderEmbOfFin_last_eq_b hm, ← hj_succ]
          exact t.strictMono Fin.castSucc_lt_succ
        have hEQ : E (t j_last.castSucc) = Q := by
          simp [E, not_lt.mpr h0_le, hlt1]
        rw [hEQ]
        simp [Q]
      · intro j _ hj_ne
        have hj_lt : j.succ < Fin.last m := by
          refine lt_of_le_of_ne (Fin.le_last j.succ) fun heq ↦ hj_ne ?_
          ext
          have := congrArg Fin.val heq
          simp only [Fin.val_succ, Fin.val_last] at this
          simp [j_last]
          omega
        have hsucc_lt1 : t j.succ < 1 := by
          rw [← R.orderEmbOfFin_last_eq_b hm]
          exact t.strictMono hj_lt
        rcases lt_trichotomy j.succ k₀ with hlt0 | heq0 | hgt0
        · have hs1 : t j.succ < 0 := by rw [← hk₀]; exact t.strictMono hlt0
          have hs2 : t j.castSucc < 0 :=
            lt_trans (t.strictMono Fin.castSucc_lt_succ) hs1
          simp [E, hs1, hs2]
        · rw [heq0, hk₀, map_zero, zero_smul]
        · have hk₀_le_cast : k₀ ≤ j.castSucc := Fin.le_castSucc_iff.mpr hgt0
          have h0_cast : ¬ t j.castSucc < 0 :=
            not_lt.mpr (by rw [← hk₀]; exact t.monotone hk₀_le_cast)
          have h0_succ : ¬ t j.succ < 0 := not_lt.mpr (by
            rw [← hk₀]
            exact (t.monotone hk₀_le_cast).trans (t.monotone (Fin.castSucc_le_succ j)))
          have hcast_lt1 : t j.castSucc < 1 :=
            lt_trans (t.strictMono Fin.castSucc_lt_succ) hsucc_lt1
          simp [E, h0_cast, h0_succ, hsucc_lt1, hcast_lt1]
      · intro hmem
        exact absurd (Finset.mem_univ j_last) hmem
    rw [hsum_eq]
  exact isWellBoundedTypeB_of_hasRiemannStieltjesIntegral_id hE hc hint

private lemma one_add_mul_le_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have ih := one_add_mul_le_pow hδ n
    have hmul : (1 + (n : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ n * (1 + δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hexp : 1 + ((n : ℝ) + 1) * δ ≤ (1 + (n : ℝ) * δ) * (1 + δ) := by
      have : 0 ≤ (n : ℝ) * δ ^ 2 := by positivity
      nlinarith
    exact hexp.trans hmul

/-- **Sharpness / imaginary-spectrum obstruction**: on any nontrivial complex normed space `Y`, the
operator `Complex.I • ContinuousLinearMap.id ℂ Y` is *not* well-bounded. -/
theorem not_isWellBounded_I_smul_id {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [Nontrivial Y] :
    ¬ (Complex.I • ContinuousLinearMap.id ℂ Y).IsWellBounded := by
  rintro ⟨a, b, K, hab, hK, hbound⟩
  let R : ℝ := max |a| |b|
  have hR_nonneg : 0 ≤ R := le_trans (abs_nonneg a) (le_max_left _ _)
  let M : ℝ := R ^ 2 + 1
  have hM_pos : 0 < M := by positivity
  let r : ℝ := Real.sqrt (R ^ 2 + M ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_lt : r < M + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have : (M + 1) ^ 2 - (R ^ 2 + M ^ 2) = R ^ 2 + 3 := by
      dsimp only [M]
      ring
    nlinarith [sq_nonneg R]
  let δ : ℝ := (M + 1) / r - 1
  have hδ_pos : 0 < δ := sub_pos.mpr ((one_lt_div hr_pos).mpr hr_lt)
  let q : Polynomial ℂ := Polynomial.X + Polynomial.C ((M : ℂ) * Complex.I)
  have hnorm_on_Icc : ∀ t ∈ Set.Icc a b, ‖(t : ℂ) + (M : ℂ) * Complex.I‖ ≤ r := by
    intro t ht
    have ht_abs : |t| ≤ R := abs_le.mpr
      ⟨by linarith [le_abs_self (-a), neg_abs_le a, le_max_left |a| |b|, ht.1],
       ht.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
    have ht_sq : t ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hR_nonneg])
    have hnorm_eq : ‖(t : ℂ) + (M : ℂ) * Complex.I‖ = Real.sqrt (t ^ 2 + M ^ 2) := by
      have hre : ((t : ℂ) + (M : ℂ) * Complex.I).re = t := by simp
      have him : ((t : ℂ) + (M : ℂ) * Complex.I).im = M := by simp
      rw [Complex.norm_def, Complex.normSq_apply, hre, him]
      ring_nf
    rw [hnorm_eq]
    exact Real.sqrt_le_sqrt (by linarith)
  have hineq : ∀ m : ℕ, 0 < m →
      (1 + δ) ^ m ≤ K * (1 + (b - a) * (m : ℝ) / r) := by
    intro m hm_pos
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
    have hspec := hbound (q ^ (k + 1))
    have hT_q : Polynomial.aeval (Complex.I • ContinuousLinearMap.id ℂ Y) q =
        (((M + 1 : ℝ) : ℂ) * Complex.I) • (1 : Y →L[ℂ] Y) := by
      simp only [q, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_eq_smul_one]
      ext y
      simp only [add_apply, smul_apply, id_apply, one_apply_eq_self, Complex.ofReal_add,
        Complex.ofReal_one]
      module
    have hLHS : ‖Polynomial.aeval (Complex.I • ContinuousLinearMap.id ℂ Y) (q ^ (k + 1))‖ =
        (M + 1) ^ (k + 1) := by
      rw [map_pow, hT_q, smul_pow, one_pow, mul_pow, norm_smul, norm_mul, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_I, one_pow, mul_one,
        show (1 : Y →L[ℂ] Y) = ContinuousLinearMap.id ℂ Y from rfl, norm_id, mul_one]
    have ha_le : ‖Polynomial.aeval (algebraMap ℝ ℂ a) (q ^ (k + 1))‖ ≤ r ^ (k + 1) := by
      rw [map_pow, norm_pow]
      have ha_eval : Polynomial.aeval (algebraMap ℝ ℂ a) q = (a : ℂ) + (M : ℂ) * Complex.I := by
        simp [q]
      rw [ha_eval]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_on_Icc a ⟨le_rfl, hab⟩) (k + 1)
    have hderiv_q : Polynomial.derivative (q ^ (k + 1)) =
        Polynomial.C ((k + 1 : ℕ) : ℂ) * q ^ k := by
      rw [Polynomial.derivative_pow, show Polynomial.derivative q = 1 by simp [q], mul_one,
        Nat.add_sub_cancel]
    have hint_le :
        (∫ t in Set.Icc a b,
          ‖Polynomial.aeval (algebraMap ℝ ℂ t) (Polynomial.derivative (q ^ (k + 1)))‖) ≤
          (b - a) * ((k + 1 : ℕ) : ℝ) * r ^ k := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
      have hpt : ∀ t ∈ Set.Icc a b,
          ‖Polynomial.aeval (algebraMap ℝ ℂ t) (Polynomial.derivative (q ^ (k + 1)))‖ ≤
            ((k + 1 : ℕ) : ℝ) * r ^ k := by
        intro t ht
        rw [hderiv_q, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_eq_mul,
          mul_one, map_pow, norm_mul, Complex.norm_natCast, norm_pow]
        have ht_eval : Polynomial.aeval (algebraMap ℝ ℂ t) q = (t : ℂ) + (M : ℂ) * Complex.I := by
          simp [q]
        rw [ht_eval]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hnorm_on_Icc t ht) k) (Nat.cast_nonneg _)
      have hcont : Continuous fun t : ℝ ↦
          ‖Polynomial.aeval (algebraMap ℝ ℂ t) (Polynomial.derivative (q ^ (k + 1)))‖ :=
        (continuous_aeval_algebraMap _).norm
      calc ∫ t in a..b,
            ‖Polynomial.aeval (algebraMap ℝ ℂ t) (Polynomial.derivative (q ^ (k + 1)))‖
          ≤ ∫ _ in a..b, (((k + 1 : ℕ) : ℝ) * r ^ k) :=
            intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable a b)
              intervalIntegrable_const hpt
        _ = (b - a) * ((k + 1 : ℕ) : ℝ) * r ^ k := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
            ring
    rw [hLHS] at hspec
    have hcomb : (M + 1) ^ (k + 1) ≤ K * (r ^ (k + 1) + (b - a) * ((k + 1 : ℕ) : ℝ) * r ^ k) :=
      hspec.trans (mul_le_mul_of_nonneg_left (add_le_add ha_le hint_le) hK.le)
    have hr_pow_pos : 0 < r ^ (k + 1) := pow_pos hr_pos (k + 1)
    have h1d : 1 + δ = (M + 1) / r := by simp [δ]
    rw [h1d, div_pow, div_le_iff₀ hr_pow_pos]
    calc (M + 1) ^ (k + 1)
        ≤ K * (r ^ (k + 1) + (b - a) * ((k + 1 : ℕ) : ℝ) * r ^ k) := hcomb
      _ = K * (1 + (b - a) * ((k + 1 : ℕ) : ℝ) / r) * r ^ (k + 1) := by
          rw [pow_succ r k]
          field_simp [hr_pos.ne']
  let C₁ : ℝ := 2 * K * (b - a) / r
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((C₁ + K + 1) / δ ^ 2))
  have hN_pos : 0 < 2 * N := by
    have : 1 < (N : ℝ) := (le_max_left _ _).trans_lt hN
    have : 0 < N := by exact_mod_cast lt_trans zero_lt_one this
    omega
  have hupper := hineq (2 * N) hN_pos
  have hbern := one_add_mul_le_pow hδ_pos.le N
  have hlower : (N : ℝ) ^ 2 * δ ^ 2 ≤ (1 + δ) ^ (2 * N) := by
    have h1 : (N : ℝ) * δ ≤ (1 + δ) ^ N := by linarith
    have h2 : ((N : ℝ) * δ) ^ 2 ≤ ((1 + δ) ^ N) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    simpa only [mul_pow, ← pow_mul, mul_comm N 2] using h2
  have hN_gt : (C₁ + K + 1) / δ ^ 2 < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have hN_ge1 : (1 : ℝ) ≤ N := le_of_lt ((le_max_left _ _).trans_lt hN)
  have hquad : C₁ + K + 1 < (N : ℝ) * δ ^ 2 := (div_lt_iff₀ (pow_pos hδ_pos 2)).mp hN_gt
  have hlin : K * (1 + (b - a) * ((2 * N : ℕ) : ℝ) / r) = K + C₁ * (N : ℝ) := by
    simp only [C₁, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hlin] at hupper
  have hN_nonneg : 0 ≤ K + 1 := by positivity
  have : K + C₁ * (N : ℝ) < (N : ℝ) ^ 2 * δ ^ 2 := by
    calc K + C₁ * (N : ℝ)
        ≤ (C₁ + K + 1) * (N : ℝ) - 1 := by nlinarith
      _ < ((N : ℝ) * δ ^ 2) * (N : ℝ) - 1 := by nlinarith
      _ < (N : ℝ) ^ 2 * δ ^ 2 := by ring_nf; linarith
  linarith

end TypeB

/-! ### Section 6: Increasing sequences of projections -/

section IncreasingProjSeq

variable {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X]

/-- An *increasing sequence of projections* on `X` is an injective sequence `P : ℕ → X →L[𝕜] X` of
idempotents satisfying `P(k) P(l) = P(min(k, l))`. -/
def IsIncreasingProjSeq (P : ℕ → X →L[𝕜] X) : Prop :=
  (∀ k : ℕ, IsIdempotentElem (P k)) ∧
  (∀ k l : ℕ, (P k).comp (P l) = P (min k l)) ∧
  Function.Injective P

theorem isIncreasingProjSeq_def (P : ℕ → X →L[𝕜] X) :
    IsIncreasingProjSeq P =
      ((∀ k : ℕ, IsIdempotentElem (P k)) ∧
      (∀ k l : ℕ, (P k).comp (P l) = P (min k l)) ∧
      Function.Injective P) := by
  exact rfl

@[simp, grind =]
theorem isIncreasingProjSeq_iff {P : ℕ → X →L[𝕜] X} :
    IsIncreasingProjSeq P ↔
      (∀ k : ℕ, IsIdempotentElem (P k)) ∧
      (∀ k l : ℕ, (P k).comp (P l) = P (min k l)) ∧
      Function.Injective P :=
  Iff.rfl

/-- Every term of an increasing projection sequence is idempotent. -/
theorem IsIncreasingProjSeq.isIdempotentElem {P : ℕ → X →L[𝕜] X}
    (h : IsIncreasingProjSeq P) (k : ℕ) :
    IsIdempotentElem (P k) :=
  h.1 k

/-- Composition identity `P(k) P(l) = P(min(k, l))` for an increasing projection sequence. -/
theorem IsIncreasingProjSeq.comp_eq_min {P : ℕ → X →L[𝕜] X}
    (h : IsIncreasingProjSeq P) (k l : ℕ) :
    (P k).comp (P l) = P (min k l) :=
  h.2.1 k l

/-- Any two projections in an increasing projection sequence commute. -/
theorem IsIncreasingProjSeq.commute {P : ℕ → X →L[𝕜] X}
    (h : IsIncreasingProjSeq P) (k l : ℕ) :
    Commute (P k) (P l) := by
  change (P k).comp (P l) = (P l).comp (P k)
  rw [h.comp_eq_min, h.comp_eq_min, min_comm]

/-- Injectivity of an increasing projection sequence. -/
theorem IsIncreasingProjSeq.injective {P : ℕ → X →L[𝕜] X} (h : IsIncreasingProjSeq P) :
    Function.Injective P :=
  h.2.2

/-- Distinct indices in an increasing projection sequence yield distinct projections. -/
theorem IsIncreasingProjSeq.ne_of_ne {P : ℕ → X →L[𝕜] X} (h : IsIncreasingProjSeq P)
    {k l : ℕ} (hkl : k ≠ l) :
    P k ≠ P l :=
  h.injective.ne hkl

end IncreasingProjSeq

end ContinuousLinearMap
