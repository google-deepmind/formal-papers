module

public import PaperLib.Analysis.Normed.AsymptoticConvexity.Basic
public import PaperLib.MeasureTheory.Function.KyFanMetric

import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.L1Space.AEEqFun
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Sprawling Uniform Convexity and Convergence in Measure on $L^p(\mu)$

This module develops the Basset–Lancien–Procházka $\varepsilon$-spider characterization of
asymptotic midpoint uniform convexity (`AMUC`), the linear modulus lower bound from
$\varepsilon$-spider separation, the almost-everywhere norm-splitting identity in $L^1(\mu; E)$
(Brézis–Lieb without $L^1$-boundedness), and the Ky Fan extended metric topology of convergence
in measure and relative compactness in measure on $L^p(\mu; E)$ ($0 \le p \le \infty$). All public
declarations live in `namespace PaperLib.NormedSpace.AsymptoticConvexity`.

## Main definitions

* `PaperLib.NormedSpace.AsymptoticConvexity.IsSpiderRoot`: predicate asserting that `x` in the
  closed unit ball of a real normed space `E` is the midpoint of two unit-ball sequences `(y n)`
  and `(z n)` with `ε ≤ ‖y m - y n‖` for all `m ≠ n`.
* `PaperLib.NormedSpace.AsymptoticConvexity.IsAsymptoticallySprawlingUniformlyConvex`: typeclass
  (`ASUC`) asserting that for every `ε > 0`, `ε`-spider roots are uniformly bounded away from the
  unit sphere (`‖x‖ ≤ 1 - δ`).
* `PaperLib.NormedSpace.AsymptoticConvexity.InMeasureLp`,
  `PaperLib.NormedSpace.AsymptoticConvexity.IsRelativelyCompactInMeasure`: Ky Fan extended
  metrization of convergence in measure on `Lp E p μ` and relative compactness in measure.

## Main results

* `PaperLib.NormedSpace.AsymptoticConvexity.half_mul_le_amucModulus_of_isSpiderRoot`: if every
  `ε`-spider root (`ε > 0`) has norm at most `1 - ε / 2`, then
  `(1 / 2 : ℝ) * t ≤ amucModulus ℝ E t` for all `t ≥ 0`.
* `isAsymptoticallySprawlingUniformlyConvex_iff_isAsymptoticallyMidpointUniformlyConvex`:
  equivalence (`ASUC ↔ AMUC`) between asymptotic sprawling and midpoint uniform convexity.
* `PaperLib.NormedSpace.AsymptoticConvexity.Lp.tendsto_norm_sub_norm_sub_of_tendsto_ae`:
  almost-everywhere norm-splitting identity `‖f n‖ - ‖f n - g‖ → ‖g‖` in `Lp E 1 μ` without
  requiring $L^1$-boundedness.
* `isRelativelyCompactInMeasure_iff_forall_seq_exists_subseq_tendstoInMeasure`,
  `PaperLib.NormedSpace.AsymptoticConvexity.isRelativelyCompactInMeasure_iff_kyFanInMeasure`:
  sequential and `KyFanInMeasure` characterizations of relative compactness in measure on
  $L^p$-bounded subsets.

## References

* S. J. Dilworth, D. Kutzarova, N. L. Randrianarivony, J. P. Revalski, and N. V. Zhivkov,
  *Lenses and asymptotic midpoint uniform convexity*, J. Math. Anal. Appl. (2015),
  `doi:10.1016/j.jmaa.2015.11.061`.
* E. Odell and Th. Schlumprecht, *Asymptotic properties of Banach spaces under renormings*,
  J. Amer. Math. Soc. **11** (1998), no. 1, 175–188, `doi:10.1090/s0894-0347-98-00251-3`.
* H. Brézis and E. Lieb, *A relation between pointwise convergence of functions and convergence of
  functionals*, Proc. Amer. Math. Soc. **88** (1983), no. 3, 486–490,
  `doi:10.1090/s0002-9939-1983-0699419-3`.
* V. I. Bogachev, *Measure Theory*, Springer, 2007, `doi:10.1007/978-3-540-34514-5`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Graduate Texts in
  Mathematics **233**, Springer, 2016, `doi:10.1007/978-3-319-31557-7`.
* Florent P. Baudier, *The Kadets--Werner modification of Bourgain--Rosenthal space is
  asymptotically midpoint uniformly convex*, arXiv:2609.21283 (2026) (source licensed under CC
  BY 4.0).
-/

public section

open Filter Metric Set Submodule Topology
open scoped ENNReal NNReal

namespace PaperLib.NormedSpace.AsymptoticConvexity

section SprawlingDefs

/-- An element `x` in the closed unit ball of a real normed space `E` is the root of an
`ε`-spider if there exist sequences `(y n)` and `(z n)` in `Metric.closedBall (0 : E) 1` such that
`x = ((1 / 2 : ℝ)) • (y n + z n)` for all `n` and `ε ≤ ‖y m - y n‖` for all `m ≠ n`. -/
@[expose] def IsSpiderRoot (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (x : E) : Prop :=
  x ∈ Metric.closedBall (0 : E) 1 ∧
    ∃ y z : ℕ → E, (∀ n, y n ∈ Metric.closedBall (0 : E) 1) ∧
      (∀ n, z n ∈ Metric.closedBall (0 : E) 1) ∧
      (∀ n, x = ((1 / 2 : ℝ)) • (y n + z n)) ∧
      (∀ ⦃m n : ℕ⦄, m ≠ n → ε ≤ ‖y m - y n‖)

/-- Definitional formula for `PaperLib.NormedSpace.AsymptoticConvexity.IsSpiderRoot`. -/
theorem isSpiderRoot_def (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (x : E) :
    IsSpiderRoot E ε x =
      (x ∈ Metric.closedBall (0 : E) 1 ∧
        ∃ y z : ℕ → E, (∀ n, y n ∈ Metric.closedBall (0 : E) 1) ∧
          (∀ n, z n ∈ Metric.closedBall (0 : E) 1) ∧
          (∀ n, x = ((1 / 2 : ℝ)) • (y n + z n)) ∧
          (∀ ⦃m n : ℕ⦄, m ≠ n → ε ≤ ‖y m - y n‖)) :=
  rfl

/-- Characterization of `PaperLib.NormedSpace.AsymptoticConvexity.IsSpiderRoot`. -/
@[grind =]
theorem isSpiderRoot_iff (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (x : E) :
    IsSpiderRoot E ε x ↔
      x ∈ Metric.closedBall (0 : E) 1 ∧
        ∃ y z : ℕ → E, (∀ n, y n ∈ Metric.closedBall (0 : E) 1) ∧
          (∀ n, z n ∈ Metric.closedBall (0 : E) 1) ∧
          (∀ n, x = ((1 / 2 : ℝ)) • (y n + z n)) ∧
          (∀ ⦃m n : ℕ⦄, m ≠ n → ε ≤ ‖y m - y n‖) :=
  Iff.rfl

/-- Every root of an `ε`-spider lies in the closed unit ball (`‖x‖ ≤ 1`). -/
theorem IsSpiderRoot.norm_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} {x : E} (h : IsSpiderRoot E ε x) : ‖x‖ ≤ 1 := by
  simpa only [mem_closedBall_zero_iff] using h.1

/-- Monotonicity of `PaperLib.NormedSpace.AsymptoticConvexity.IsSpiderRoot` in the separation
parameter `ε`: any `ε₁`-spider root is also an `ε₂`-spider root whenever `ε₂ ≤ ε₁`. -/
theorem IsSpiderRoot.mono {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ε₁ ε₂ : ℝ} {x : E} (h : IsSpiderRoot E ε₁ x) (hε : ε₂ ≤ ε₁) :
    IsSpiderRoot E ε₂ x := by
  rcases h with ⟨hx, y, z, hy, hz, hmid, hsep⟩
  exact ⟨hx, y, z, hy, hz, hmid, fun m n hmn ↦ hε.trans (hsep hmn)⟩

/-- A real normed space `E` is *asymptotically sprawling uniformly convex* (`ASUC`) if for every
`ε > 0` there exists `δ > 0` such that every `x ∈ Metric.closedBall (0 : E) 1` that is the root of
an `ε`-spider satisfies `‖x‖ ≤ 1 - δ`. -/
class IsAsymptoticallySprawlingUniformlyConvex (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Prop where
  /-- Uniform separation of `ε`-spider roots from the unit sphere for every `ε > 0`. -/
  sprawling_pos :
    ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ > 0, ∀ ⦃x : E⦄, IsSpiderRoot E ε x → ‖x‖ ≤ 1 - δ

/-- Characterization of
`PaperLib.NormedSpace.AsymptoticConvexity.IsAsymptoticallySprawlingUniformlyConvex`. -/
@[grind =]
theorem isAsymptoticallySprawlingUniformlyConvex_iff (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsAsymptoticallySprawlingUniformlyConvex E ↔
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ > 0, ∀ ⦃x : E⦄, IsSpiderRoot E ε x → ‖x‖ ≤ 1 - δ :=
  ⟨fun h ↦ h.sprawling_pos, fun h ↦ ⟨h⟩⟩

/-- Propositional equality characterizing
`PaperLib.NormedSpace.AsymptoticConvexity.IsAsymptoticallySprawlingUniformlyConvex`. -/
theorem isAsymptoticallySprawlingUniformlyConvex_def (E : Type*)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsAsymptoticallySprawlingUniformlyConvex E =
      (∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ > 0, ∀ ⦃x : E⦄, IsSpiderRoot E ε x → ‖x‖ ≤ 1 - δ) :=
  propext (isAsymptoticallySprawlingUniformlyConvex_iff E)

end SprawlingDefs

namespace LinearIsometryEquiv

/-- Linear isometric equivalences preserve `ε`-spider roots. -/
theorem isSpiderRoot {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    {ε : ℝ} {x : E} (h : IsSpiderRoot E ε x) :
    IsSpiderRoot F ε (e x) := by
  rcases h with ⟨hx, y, z, hy, hz, hmid, hsep⟩
  refine ⟨by simpa using hx, fun n ↦ e (y n), fun n ↦ e (z n),
    fun n ↦ by simpa using hy n, fun n ↦ by simpa using hz n, fun n ↦ ?_,
    fun m n hmn ↦ ?_⟩
  · calc e x = e (((1 / 2 : ℝ)) • (y n + z n)) := by rw [hmid n]
      _ = ((1 / 2 : ℝ)) • (e (y n) + e (z n)) := by rw [map_smul, map_add]
  · rw [← e.map_sub, e.norm_map]
    exact hsep hmn

/-- Linear isometric equivalences preserve
`PaperLib.NormedSpace.AsymptoticConvexity.IsSpiderRoot`. -/
theorem isSpiderRoot_iff {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    {ε : ℝ} {x : E} :
    IsSpiderRoot F ε (e x) ↔ IsSpiderRoot E ε x :=
  ⟨fun h ↦ by simpa using isSpiderRoot e.symm h, fun h ↦ isSpiderRoot e h⟩

/-- Linear isometric equivalences preserve asymptotic sprawling uniform convexity. -/
theorem isAsymptoticallySprawlingUniformlyConvex_iff {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    IsAsymptoticallySprawlingUniformlyConvex E ↔ IsAsymptoticallySprawlingUniformlyConvex F := by
  simp only [AsymptoticConvexity.isAsymptoticallySprawlingUniformlyConvex_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, hx⟩ := h hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hy' : IsSpiderRoot E ε (e.symm y) := isSpiderRoot e.symm hy
    simpa using hx hy'
  · obtain ⟨δ, hδ, hy⟩ := h hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    simpa using hy (isSpiderRoot e hx)

end LinearIsometryEquiv

section BLPEquivalence

private lemma amucModulus_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ amucModulus ℝ E t := by
  rw [amucModulus_def]
  have hinner_nn (x : Metric.sphere (0 : E) 1) (Y : Submodule ℝ E) :
      0 ≤ sInf (insert t (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
        max ‖(x : E) + t • (y : E)‖ ‖(x : E) - t • (y : E)‖ - 1)) := by
    refine le_csInf (Set.insert_nonempty _ _) ?_
    rintro r (rfl | ⟨y, rfl⟩)
    · exact ht
    · have hx1 : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
      have htri : ‖((x : E) + t • (y : E)) + ((x : E) - t • (y : E))‖ ≤
          ‖(x : E) + t • (y : E)‖ + ‖(x : E) - t • (y : E)‖ := norm_add_le _ _
      have hsum : ((x : E) + t • (y : E)) + ((x : E) - t • (y : E)) = (2 : ℝ) • (x : E) := by
        rw [two_smul]; abel
      rw [hsum, norm_smul, Real.norm_ofNat, hx1, mul_one] at htri
      linarith [le_max_left ‖(x : E) + t • (y : E)‖ ‖(x : E) - t • (y : E)‖,
        le_max_right ‖(x : E) + t • (y : E)‖ ‖(x : E) - t • (y : E)‖]
  refine le_csInf (Set.insert_nonempty _ _) ?_
  rintro r (rfl | ⟨x, rfl⟩)
  · exact ht
  · let Y₀ : {Y : Submodule ℝ E // IsClosedFiniteCodim ℝ Y} := ⟨⊤, isClosedFiniteCodim_top⟩
    refine le_csSup_of_le ⟨t, ?_⟩ (Set.mem_range_self Y₀) (hinner_nn x Y₀.val)
    rintro _ ⟨Y, rfl⟩
    refine csInf_le ⟨-1, ?_⟩ (Or.inl rfl)
    rintro s (rfl | ⟨y, rfl⟩)
    · linarith
    · dsimp only
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      have hnn1 : 0 ≤ ‖(x : E) + t • (y : E)‖ := norm_nonneg _
      have hle1 : ‖(x : E) + t • (y : E)‖ ≤
          max ‖(x : E) + t • (y : E)‖ ‖(x : E) - t • (y : E)‖ := le_max_left _ _
      linarith

private lemma exists_forall_exists_lt_of_amucModulus_lt_of_le
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {t r : ℝ} (ht : 0 ≤ t) (hlt : amucModulus ℝ E t < r) (hrt : r ≤ t) :
    ∃ x : Metric.sphere (0 : E) 1,
      ∀ Y : Submodule ℝ E, IsClosedFiniteCodim ℝ Y →
        ∃ y : Metric.sphere (0 : Y) 1,
          max ‖(x : E) + t • (y : E)‖ ‖(x : E) - t • (y : E)‖ - 1 < r := by
  rw [amucModulus_def] at hlt
  have hinner_bdd (x : Metric.sphere (0 : E) 1) (Y : Submodule ℝ E) :
      BddBelow (insert t (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
        max ‖(x : E) + t • (y : E)‖ ‖(x : E) - t • (y : E)‖ - 1)) := by
    refine ⟨-1, ?_⟩
    rintro s (rfl | ⟨y, rfl⟩)
    · linarith
    · dsimp only
      have hnn1 : 0 ≤ ‖(x : E) + t • (y : E)‖ := norm_nonneg _
      have hle1 : ‖(x : E) + t • (y : E)‖ ≤
          max ‖(x : E) + t • (y : E)‖ ‖(x : E) - t • (y : E)‖ := le_max_left _ _
      linarith
  have houter_bdd : BddBelow (insert t (Set.range fun x : Metric.sphere (0 : E) 1 ↦
      sSup (Set.range fun Y : {Y : Submodule ℝ E // IsClosedFiniteCodim ℝ Y} ↦
        sInf (insert t (Set.range fun y : Metric.sphere (0 : Y.val) 1 ↦
          max ‖(x : E) + t • (y : E)‖ ‖(x : E) - t • (y : E)‖ - 1))))) := by
    refine ⟨-1, ?_⟩
    rintro s (rfl | ⟨x, rfl⟩)
    · linarith
    · let Y₀ : {Y : Submodule ℝ E // IsClosedFiniteCodim ℝ Y} := ⟨⊤, isClosedFiniteCodim_top⟩
      refine le_csSup_of_le ⟨t, ?_⟩ (Set.mem_range_self Y₀)
        (le_csInf (Set.insert_nonempty _ _) fun u hu ↦ ?_)
      · rintro _ ⟨Y, rfl⟩
        exact csInf_le (hinner_bdd x Y.val) (Or.inl rfl)
      · rcases hu with (rfl | ⟨y, rfl⟩)
        · linarith
        · dsimp only
          have hnn1 : 0 ≤ ‖(x : E) + t • (y : E)‖ := norm_nonneg _
          have hle1 : ‖(x : E) + t • (y : E)‖ ≤
              max ‖(x : E) + t • (y : E)‖ ‖(x : E) - t • (y : E)‖ := le_max_left _ _
          linarith
  obtain ⟨s, hs_mem, hs_lt⟩ := (csInf_lt_iff houter_bdd (Set.insert_nonempty _ _)).1 hlt
  rcases hs_mem with hst | ⟨x, rfl⟩
  · rw [hst] at hs_lt
    exact absurd hs_lt (not_lt_of_ge hrt)
  · refine ⟨x, fun Y hY ↦ ?_⟩
    have hmid_bdd :
        BddAbove (Set.range fun Y' : {Y' : Submodule ℝ E // IsClosedFiniteCodim ℝ Y'} ↦
          sInf (insert t (Set.range fun y : Metric.sphere (0 : Y'.val) 1 ↦
            max ‖(x : E) + t • (y : E)‖ ‖(x : E) - t • (y : E)‖ - 1))) := by
      refine ⟨t, ?_⟩
      rintro _ ⟨Y', rfl⟩
      exact csInf_le (hinner_bdd x Y'.val) (Or.inl rfl)
    have hmem_Y : sInf (insert t (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
        max ‖(x : E) + t • (y : E)‖ ‖(x : E) - t • (y : E)‖ - 1)) ∈
        Set.range (fun Y' : {Y' : Submodule ℝ E // IsClosedFiniteCodim ℝ Y'} ↦
          sInf (insert t (Set.range fun y : Metric.sphere (0 : Y'.val) 1 ↦
            max ‖(x : E) + t • (y : E)‖ ‖(x : E) - t • (y : E)‖ - 1))) :=
      ⟨⟨Y, hY⟩, rfl⟩
    have hinf_lt : sInf (insert t (Set.range fun y : Metric.sphere (0 : Y) 1 ↦
        max ‖(x : E) + t • (y : E)‖ ‖(x : E) - t • (y : E)‖ - 1)) < r :=
      (le_csSup hmid_bdd hmem_Y).trans_lt hs_lt
    obtain ⟨u, hu_mem, hu_lt⟩ :=
      (csInf_lt_iff (hinner_bdd x Y) (Set.insert_nonempty _ _)).1 hinf_lt
    rcases hu_mem with hut | ⟨y, rfl⟩
    · rw [hut] at hu_lt
      exact absurd hu_lt (not_lt_of_ge hrt)
    · exact ⟨y, hu_lt⟩

private structure SpiderPrefix (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (t η : ℝ) (n : ℕ) where
  w : Fin n → E
  f : Fin n → StrongDual ℝ E
  w_norm : ∀ j, ‖w j‖ = 1
  f_norm : ∀ j, ‖f j‖ = 1
  f_self : ∀ j, f j (w j) = 1
  f_orth : ∀ ⦃j k : Fin n⦄, j < k → f j (w k) = 0
  max_lt : ∀ j, max ‖x + t • w j‖ ‖x - t • w j‖ < 1 + η

private noncomputable def spiderPrefixZero (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (t η : ℝ) : SpiderPrefix E x t η 0 where
  w := Fin.elim0
  f := Fin.elim0
  w_norm j := Fin.elim0 j
  f_norm j := Fin.elim0 j
  f_self j := Fin.elim0 j
  f_orth j := Fin.elim0 j
  max_lt j := Fin.elim0 j

private noncomputable def spiderPrefixSucc {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {t η : ℝ}
    (hxY : ∀ Y : Submodule ℝ E, IsClosedFiniteCodim ℝ Y →
      ∃ y : Metric.sphere (0 : Y) 1,
        max ‖x + t • (y : E)‖ ‖x - t • (y : E)‖ < 1 + η)
    {n : ℕ} (p : SpiderPrefix E x t η n) :
    SpiderPrefix E x t η (n + 1) := by
  classical
  let Y : Submodule ℝ E := ⨅ j : Fin n, LinearMap.ker (p.f j : E →ₗ[ℝ] ℝ)
  have hY : IsClosedFiniteCodim ℝ Y :=
    isClosedFiniteCodim_iInf fun j ↦ isClosedFiniteCodim_ker (p.f j)
  let y : Metric.sphere (0 : Y) 1 := Classical.choose (hxY Y hY)
  have hy_lt : max ‖x + t • (y : E)‖ ‖x - t • (y : E)‖ < 1 + η :=
    Classical.choose_spec (hxY Y hY)
  have hy_norm : ‖(y : E)‖ = 1 := mem_sphere_zero_iff_norm.1 y.property
  have hy_ne : ‖(y : E)‖ ≠ 0 := by rw [hy_norm]; exact one_ne_zero
  let fNew : StrongDual ℝ E := Classical.choose (exists_dual_vector ℝ (y : E) hy_ne)
  have hfNew_spec := Classical.choose_spec (exists_dual_vector ℝ (y : E) hy_ne)
  have hfNew_norm : ‖fNew‖ = 1 := hfNew_spec.1
  have hfNew_self : fNew (y : E) = 1 := by rw [hfNew_spec.2, hy_norm]; simp
  refine
    { w := Fin.snoc p.w (y : E)
      f := Fin.snoc p.f fNew
      w_norm := ?_
      f_norm := ?_
      f_self := ?_
      f_orth := ?_
      max_lt := ?_ }
  · refine Fin.lastCases ?_ fun j ↦ ?_
    · simpa using hy_norm
    · simpa using p.w_norm j
  · refine Fin.lastCases ?_ fun j ↦ ?_
    · simpa using hfNew_norm
    · simpa using p.f_norm j
  · refine Fin.lastCases ?_ fun j ↦ ?_
    · simpa using hfNew_self
    · simpa using p.f_self j
  · intro j
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro k hjk
      exact absurd hjk (Fin.le_last k).not_gt
    · refine Fin.lastCases ?_ (fun k' hjk ↦ ?_)
      · intro _
        have hy_mem : (y : E) ∈ Y := y.val.property
        rw [Submodule.mem_iInf] at hy_mem
        simpa using LinearMap.mem_ker.1 (hy_mem j')
      · simpa using p.f_orth (Fin.castSucc_lt_castSucc_iff.1 hjk)
  · refine Fin.lastCases ?_ fun j ↦ ?_
    · simpa using hy_lt
    · simpa using p.max_lt j

private noncomputable def spiderPrefixSeq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {t η : ℝ}
    (hxY : ∀ Y : Submodule ℝ E, IsClosedFiniteCodim ℝ Y →
      ∃ y : Metric.sphere (0 : Y) 1,
        max ‖x + t • (y : E)‖ ‖x - t • (y : E)‖ < 1 + η) :
    ∀ n : ℕ, SpiderPrefix E x t η n
  | 0 => spiderPrefixZero E x t η
  | n + 1 => spiderPrefixSucc hxY (spiderPrefixSeq hxY n)

private lemma spiderPrefixSeq_f_castSucc {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {t η : ℝ}
    (hxY : ∀ Y : Submodule ℝ E, IsClosedFiniteCodim ℝ Y →
      ∃ y : Metric.sphere (0 : Y) 1,
        max ‖x + t • (y : E)‖ ‖x - t • (y : E)‖ < 1 + η)
    (n : ℕ) (j : Fin n) :
    (spiderPrefixSeq hxY (n + 1)).f j.castSucc = (spiderPrefixSeq hxY n).f j := by
  simp [spiderPrefixSeq, spiderPrefixSucc]

private lemma spiderPrefixSeq_f_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {t η : ℝ}
    (hxY : ∀ Y : Submodule ℝ E, IsClosedFiniteCodim ℝ Y →
      ∃ y : Metric.sphere (0 : Y) 1,
        max ‖x + t • (y : E)‖ ‖x - t • (y : E)‖ < 1 + η)
    {m n : ℕ} (hmn : m ≤ n) (j : Fin m) :
    (spiderPrefixSeq hxY n).f ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩ = (spiderPrefixSeq hxY m).f j := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    have hcast : (⟨j.val, Nat.lt_succ_of_lt (lt_of_lt_of_le j.isLt hmk)⟩ : Fin (k + 1)) =
        (⟨j.val, lt_of_lt_of_le j.isLt hmk⟩ : Fin k).castSucc := rfl
    rw [hcast, spiderPrefixSeq_f_castSucc hxY k, ih]

private lemma exists_isSpiderRoot_of_forall_isClosedFiniteCodim
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {t η : ℝ} (ht : 0 < t) (hη : 0 < η)
    (hx : ∃ x : Metric.sphere (0 : E) 1,
      ∀ Y : Submodule ℝ E, IsClosedFiniteCodim ℝ Y →
        ∃ y : Metric.sphere (0 : Y) 1,
          max ‖(x : E) + t • (y : E)‖ ‖(x : E) - t • (y : E)‖ < 1 + η) :
    ∃ x₀ : E, ‖x₀‖ = (1 + η)⁻¹ ∧ IsSpiderRoot E (t / (1 + η)) x₀ := by
  obtain ⟨x, hxY⟩ := hx
  let P := spiderPrefixSeq hxY
  let w : ℕ → E := fun n ↦ (P (n + 1)).w ⟨n, Nat.lt_succ_self n⟩
  let f : ℕ → StrongDual ℝ E := fun n ↦ (P (n + 1)).f ⟨n, Nat.lt_succ_self n⟩
  have hf_norm : ∀ n, ‖f n‖ = 1 := fun n ↦ (P (n + 1)).f_norm ⟨n, Nat.lt_succ_self n⟩
  have hf_self : ∀ n, f n (w n) = 1 := fun n ↦ (P (n + 1)).f_self ⟨n, Nat.lt_succ_self n⟩
  have hf_orth : ∀ ⦃j k : ℕ⦄, j < k → f j (w k) = 0 := by
    intro j k hjk
    have hj_eq : f j = (P (k + 1)).f ⟨j, Nat.lt_succ_of_lt hjk⟩ :=
      (spiderPrefixSeq_f_le hxY (Nat.succ_le_succ hjk.le) ⟨j, Nat.lt_succ_self j⟩).symm
    rw [hj_eq]
    exact (P (k + 1)).f_orth (Fin.mk_lt_mk.2 hjk)
  have hw_sep : ∀ ⦃m n : ℕ⦄, m ≠ n → 1 ≤ ‖w m - w n‖ := by
    have hlt_sep : ∀ ⦃j k : ℕ⦄, j < k → 1 ≤ ‖w j - w k‖ := by
      intro j k hjk
      have hval : f j (w j - w k) = 1 := by
        rw [map_sub, hf_self j, hf_orth hjk, sub_zero]
      have hle : ‖f j (w j - w k)‖ ≤ ‖f j‖ * ‖w j - w k‖ := (f j).le_opNorm _
      rw [hval, norm_one, hf_norm j, one_mul] at hle
      exact hle
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hlt_sep h
    · rw [norm_sub_rev]
      exact hlt_sep h
  have h1η_pos : 0 < 1 + η := by linarith
  have h1η_ge : 1 ≤ 1 + η := by linarith
  let x₀ : E := (1 + η)⁻¹ • (x : E)
  let y : ℕ → E := fun n ↦ (1 + η)⁻¹ • ((x : E) + t • w n)
  let z : ℕ → E := fun n ↦ (1 + η)⁻¹ • ((x : E) - t • w n)
  have hx1 : ‖(x : E)‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
  have hx₀_norm : ‖x₀‖ = (1 + η)⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1η_pos.le), hx1, mul_one]
  refine ⟨x₀, hx₀_norm, mem_closedBall_zero_iff.2 ?_, y, z, ?_, ?_, ?_, ?_⟩
  · rw [hx₀_norm]
    exact inv_le_one_of_one_le₀ h1η_ge
  · intro n
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1η_pos.le)]
    have hlt1 : ‖(x : E) + t • w n‖ < 1 + η :=
      (le_max_left _ _).trans_lt ((P (n + 1)).max_lt ⟨n, Nat.lt_succ_self n⟩)
    calc (1 + η)⁻¹ * ‖(x : E) + t • w n‖
        ≤ (1 + η)⁻¹ * (1 + η) := mul_le_mul_of_nonneg_left hlt1.le (inv_nonneg.2 h1η_pos.le)
      _ = 1 := inv_mul_cancel₀ h1η_pos.ne'
  · intro n
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1η_pos.le)]
    have hlt2 : ‖(x : E) - t • w n‖ < 1 + η :=
      (le_max_right _ _).trans_lt ((P (n + 1)).max_lt ⟨n, Nat.lt_succ_self n⟩)
    calc (1 + η)⁻¹ * ‖(x : E) - t • w n‖
        ≤ (1 + η)⁻¹ * (1 + η) := mul_le_mul_of_nonneg_left hlt2.le (inv_nonneg.2 h1η_pos.le)
      _ = 1 := inv_mul_cancel₀ h1η_pos.ne'
  · intro n
    dsimp only [x₀, y, z]
    rw [← smul_add, smul_comm]
    have hsum : ((x : E) + t • w n) + ((x : E) - t • w n) = (2 : ℝ) • (x : E) := by
      module
    rw [hsum]
    module
  · intro m n hmn
    have hdiff : y m - y n = ((1 + η)⁻¹ * t) • (w m - w n) := by
      dsimp only [y]
      rw [← smul_sub, ← smul_smul]
      congr 1
      rw [smul_sub]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 h1η_pos.le) ht.le),
      div_eq_inv_mul]
    exact le_mul_of_one_le_right (mul_nonneg (inv_nonneg.2 h1η_pos.le) ht.le) (hw_sep hmn)

/-- If every `ε`-spider root (`ε > 0`) in a real normed space `E` satisfies `‖x‖ ≤ 1 - ε / 2`,
then `(1 / 2 : ℝ) * t ≤ PaperLib.NormedSpace.AsymptoticConvexity.amucModulus ℝ E t` for all
`t ≥ 0`. -/
theorem half_mul_le_amucModulus_of_isSpiderRoot {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃x : E⦄, IsSpiderRoot E ε x → ‖x‖ ≤ 1 - ε / 2)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * t ≤ amucModulus ℝ E t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  rw [one_div_mul_eq_div]
  by_contra! hlt
  have hnn : 0 ≤ amucModulus ℝ E t := amucModulus_nonneg ht
  set η : ℝ := (amucModulus ℝ E t + t / 2) / 2
  have hη_def : η = (amucModulus ℝ E t + t / 2) / 2 := rfl
  have hη_pos : 0 < η := by linarith [hη_def]
  have hlt_η : amucModulus ℝ E t < η := by linarith [hη_def]
  have hη_le_t : η ≤ t := by linarith [hη_def]
  have hx := exists_forall_exists_lt_of_amucModulus_lt_of_le ht hlt_η hη_le_t
  obtain ⟨x₀, hx₀_norm, hx₀⟩ := exists_isSpiderRoot_of_forall_isClosedFiniteCodim ht_pos hη_pos
    (by obtain ⟨x, hxY⟩ := hx
        exact ⟨x, fun Y hY ↦ by obtain ⟨y, hy⟩ := hxY Y hY; exact ⟨y, by linarith⟩⟩)
  have h1η_pos : 0 < 1 + η := by linarith
  have hε_pos : 0 < t / (1 + η) := div_pos ht_pos h1η_pos
  have hle := h hε_pos hx₀
  rw [hx₀_norm] at hle
  have hmul : (1 + η)⁻¹ * (1 + η) ≤ (1 - t / (1 + η) / 2) * (1 + η) :=
    mul_le_mul_of_nonneg_right hle h1η_pos.le
  rw [inv_mul_cancel₀ h1η_pos.ne', sub_mul, one_mul, div_right_comm,
    div_mul_cancel₀ _ h1η_pos.ne'] at hmul
  linarith [hη_def]

/-- Every asymptotically sprawling uniformly convex real normed space (`ASUC`) is asymptotically
midpoint uniformly convex (`AMUC`). -/
instance (priority := 80)
    IsAsymptoticallySprawlingUniformlyConvex.toIsAsymptoticallyMidpointUniformlyConvex
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [IsAsymptoticallySprawlingUniformlyConvex E] :
    IsAsymptoticallyMidpointUniformlyConvex ℝ E where
  amucModulus_pos := by
    intro t ht
    have hε_pos : 0 < t / (1 + t / 2) := div_pos ht (by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      IsAsymptoticallySprawlingUniformlyConvex.sprawling_pos (E := E) hε_pos
    set η : ℝ := min (t / 2) (min δ (1 / 2) / 2)
    have hη_pos : 0 < η := lt_min (half_pos ht) (half_pos (lt_min hδ_pos (by norm_num)))
    have hη_half_t : η ≤ t / 2 := min_le_left _ _
    have hη_le_t : η ≤ t := hη_half_t.trans (half_le_self ht.le)
    refine hη_pos.trans_le ?_
    by_contra! hlt
    have hx := exists_forall_exists_lt_of_amucModulus_lt_of_le ht.le hlt hη_le_t
    obtain ⟨x₀, hx₀_norm, hx₀⟩ := exists_isSpiderRoot_of_forall_isClosedFiniteCodim ht hη_pos
      (by obtain ⟨x, hxY⟩ := hx
          exact ⟨x, fun Y hY ↦ by obtain ⟨y, hy⟩ := hxY Y hY; exact ⟨y, by linarith⟩⟩)
    have h1η_pos : 0 < 1 + η := by linarith
    have hε_le : t / (1 + t / 2) ≤ t / (1 + η) :=
      div_le_div_of_nonneg_left ht.le h1η_pos (by linarith)
    have hle := hδ (hx₀.mono hε_le)
    rw [hx₀_norm] at hle
    have hη_delta : η ≤ δ / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have hη_quarter : η ≤ 1 / 4 :=
      (min_le_right _ _).trans (by linarith [min_le_right δ (1 / 2)])
    have hinv_ge : 1 - η ≤ (1 + η)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ h1η_pos]
      nlinarith [sq_nonneg η]
    linarith

/-- Every asymptotically midpoint uniformly convex real normed space (`AMUC`) is asymptotically
sprawling uniformly convex (`ASUC`). -/
theorem IsAsymptoticallyMidpointUniformlyConvex.toIsAsymptoticallySprawlingUniformlyConvex
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [IsAsymptoticallyMidpointUniformlyConvex ℝ E] :
    IsAsymptoticallySprawlingUniformlyConvex E where
  sprawling_pos := by
    intro ε hε
    set t : ℝ := ε / 4
    have ht_pos : 0 < t := by positivity
    set d : ℝ := amucModulus ℝ E t
    have hd_pos : 0 < d :=
      IsAsymptoticallyMidpointUniformlyConvex.amucModulus_pos (𝕜 := ℝ) (E := E) ht_pos
    set δ : ℝ := min (1 / 4) (d / 3)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    refine ⟨δ, hδ_pos, fun x hx ↦ ?_⟩
    by_contra! hx_gt
    have hδ_quarter : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_third : δ ≤ d / 3 := min_le_right _ _
    have hx_pos : 0 < ‖x‖ := by linarith
    have hx_le : ‖x‖ ≤ 1 := hx.norm_le
    let xHat : Metric.sphere (0 : E) 1 :=
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx_pos.le), inv_mul_cancel₀ hx_pos.ne'])⟩
    have hxHat_dist : ‖(xHat : E) - x‖ = 1 - ‖x‖ := by
      have hsub : (xHat : E) - x = (‖x‖⁻¹ - 1) • x := by
        dsimp only [xHat]
        rw [sub_smul, one_smul]
      have hnonneg : 0 ≤ ‖x‖⁻¹ - 1 := sub_nonneg.2 (one_le_inv₀ hx_pos |>.2 hx_le)
      rw [hsub, norm_smul, Real.norm_of_nonneg hnonneg, sub_mul, inv_mul_cancel₀ hx_pos.ne',
        one_mul]
    obtain ⟨Y, hY, hy_gt⟩ := exists_isClosedFiniteCodim_lt_of_lt_amucModulus ht_pos.le
      (show (2 / 3 : ℝ) * d < d by linarith) xHat
    rcases hx with ⟨_, y, z, hy, hz, hmid, hsep⟩
    have hY_closed : IsClosed (Y : Set E) := hY.1
    let : NormedAddCommGroup (E ⧸ Y) := Submodule.Quotient.normedAddCommGroup Y
    let : NormedSpace ℝ (E ⧸ Y) := inferInstance
    have : FiniteDimensional ℝ (E ⧸ Y) := hY.2
    let q : ℕ → E ⧸ Y := fun n ↦ Submodule.Quotient.mk (y n)
    have hq_mem : ∀ n, q n ∈ Metric.closedBall (0 : E ⧸ Y) 1 := fun n ↦
      mem_closedBall_zero_iff.2
        ((Submodule.Quotient.norm_mk_le Y (y n)).trans (mem_closedBall_zero_iff.1 (hy n)))
    obtain ⟨w₀, _, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_closedBall (0 : E ⧸ Y) 1).tendsto_subseq hq_mem
    set η : ℝ := min (ε / 4) ((2 / 3 : ℝ) * d)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hφ_tend.cauchySeq (η / 2) (half_pos hη_pos)
    have hq_diff : ‖q (φ K) - q (φ (K + 1))‖ < η / 2 := by
      simpa only [dist_eq_norm, Function.comp_apply] using hK K le_rfl (K + 1) (Nat.le_succ K)
    obtain ⟨w, hw_mk, hw_norm⟩ :=
      Submodule.Quotient.norm_mk_lt (q (φ K) - q (φ (K + 1))) (half_pos hη_pos)
    have hw_lt : ‖w‖ < η := by linarith
    let v : E := (y (φ K) - y (φ (K + 1))) - w
    have hv_mem : v ∈ Y := by
      rw [← Submodule.Quotient.mk_eq_zero]
      have hmk : (Submodule.Quotient.mk (y (φ K) - y (φ (K + 1))) : E ⧸ Y) =
          q (φ K) - q (φ (K + 1)) := rfl
      rw [Submodule.Quotient.mk_sub, hmk, hw_mk, sub_self]
    let u : Y := ⟨(1 / 2 : ℝ) • v, Y.smul_mem (1 / 2 : ℝ) hv_mem⟩
    set s : ℝ := ‖u‖
    have hsep_K : ε ≤ ‖y (φ K) - y (φ (K + 1))‖ :=
      hsep (hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self K)))
    have hs_gt : t < s := by
      have h2s : 2 * s = ‖v‖ := by
        change 2 * ‖(u : E)‖ = ‖v‖
        rw [show (u : E) = (1 / 2 : ℝ) • v from rfl, norm_smul, Real.norm_of_nonneg (by norm_num)]
        ring
      have htri : ‖y (φ K) - y (φ (K + 1))‖ ≤ ‖v‖ + ‖w‖ := by
        simpa only [v, sub_add_cancel] using norm_add_le v w
      have hη_quarter_eps : η ≤ ε / 4 := min_le_left _ _
      linarith [show t = ε / 4 from rfl]
    have hs_pos : 0 < s := ht_pos.trans hs_gt
    let uHat : Metric.sphere (0 : Y) 1 :=
      ⟨s⁻¹ • u, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs_pos.le), inv_mul_cancel₀ hs_pos.ne'])⟩
    have hxu_add : ‖x + (u : E)‖ < 1 + η / 2 := by
      have hmid_eq : x + (1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1))) =
          (1 / 2 : ℝ) • (y (φ K) + z (φ (K + 1))) := by
        rw [hmid (φ (K + 1)), ← smul_add]
        congr 1
        abel
      have hmid_le : ‖x + (1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1)))‖ ≤ 1 := by
        rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
        have h1 : ‖y (φ K)‖ ≤ 1 := mem_closedBall_zero_iff.1 (hy (φ K))
        have h2 : ‖z (φ (K + 1))‖ ≤ 1 := mem_closedBall_zero_iff.1 (hz (φ (K + 1)))
        linarith [norm_add_le (y (φ K)) (z (φ (K + 1)))]
      have hdiff_u : (u : E) - (1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1))) = -((1 / 2 : ℝ) • w) := by
        change (1 / 2 : ℝ) • ((y (φ K) - y (φ (K + 1))) - w) -
          (1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1))) = -((1 / 2 : ℝ) • w)
        rw [smul_sub]
        abel
      have htri : ‖x + (u : E)‖ ≤
          ‖x + (1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1)))‖ +
            ‖(u : E) - (1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1)))‖ := by
        have heq : x + (u : E) =
            (x + (1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1)))) +
              ((u : E) - (1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1)))) := by abel
        rw [heq]
        exact norm_add_le _ _
      rw [hdiff_u, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
      linarith
    have hxu_sub : ‖x - (u : E)‖ < 1 + η / 2 := by
      have hmid_eq : x - (1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1))) =
          (1 / 2 : ℝ) • (z (φ K) + y (φ (K + 1))) := by
        rw [hmid (φ K), ← smul_sub]
        congr 1
        abel
      have hmid_le : ‖x - (1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1)))‖ ≤ 1 := by
        rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
        have h1 : ‖z (φ K)‖ ≤ 1 := mem_closedBall_zero_iff.1 (hz (φ K))
        have h2 : ‖y (φ (K + 1))‖ ≤ 1 := mem_closedBall_zero_iff.1 (hy (φ (K + 1)))
        linarith [norm_add_le (z (φ K)) (y (φ (K + 1)))]
      have hdiff_u : (1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1))) - (u : E) = (1 / 2 : ℝ) • w := by
        change (1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1))) -
          (1 / 2 : ℝ) • ((y (φ K) - y (φ (K + 1))) - w) = (1 / 2 : ℝ) • w
        module
      have htri : ‖x - (u : E)‖ ≤
          ‖x - (1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1)))‖ +
            ‖(1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1))) - (u : E)‖ := by
        have heq : x - (u : E) =
            (x - (1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1)))) +
              ((1 / 2 : ℝ) • (y (φ K) - y (φ (K + 1))) - (u : E)) := by abel
        rw [heq]
        exact norm_add_le _ _
      rw [hdiff_u, norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
      linarith
    have hts_pos : 0 < t / s := div_pos ht_pos hs_pos
    have hts_lt : t / s < 1 := (div_lt_one hs_pos).2 hs_gt
    have h_conv_add : x + t • (uHat : E) = (1 - t / s) • x + (t / s) • (x + (u : E)) := by
      have huhat : (uHat : E) = s⁻¹ • (u : E) := rfl
      rw [huhat, smul_smul, ← div_eq_mul_inv]
      module
    have h_conv_sub : x - t • (uHat : E) = (1 - t / s) • x + (t / s) • (x - (u : E)) := by
      have huhat : (uHat : E) = s⁻¹ • (u : E) := rfl
      rw [huhat, smul_smul, ← div_eq_mul_inv]
      module
    have hxtu_add : ‖x + t • (uHat : E)‖ < 1 + η / 2 := by
      rw [h_conv_add]
      have htri : ‖(1 - t / s) • x + (t / s) • (x + (u : E))‖ ≤
          (1 - t / s) * ‖x‖ + (t / s) * ‖x + (u : E)‖ := by
        calc ‖(1 - t / s) • x + (t / s) • (x + (u : E))‖
            ≤ ‖(1 - t / s) • x‖ + ‖(t / s) • (x + (u : E))‖ := norm_add_le _ _
          _ = (1 - t / s) * ‖x‖ + (t / s) * ‖x + (u : E)‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hts_pos.le]
      have hterm1 : (1 - t / s) * ‖x‖ ≤ (1 - t / s) * 1 :=
        mul_le_mul_of_nonneg_left hx_le (by linarith)
      have hterm2 : (t / s) * ‖x + (u : E)‖ < (t / s) * (1 + η / 2) :=
        mul_lt_mul_of_pos_left hxu_add hts_pos
      have hterm3 : (t / s) * (η / 2) ≤ 1 * (η / 2) :=
        mul_le_mul_of_nonneg_right hts_lt.le (by positivity)
      linarith
    have hxtu_sub : ‖x - t • (uHat : E)‖ < 1 + η / 2 := by
      rw [h_conv_sub]
      have htri : ‖(1 - t / s) • x + (t / s) • (x - (u : E))‖ ≤
          (1 - t / s) * ‖x‖ + (t / s) * ‖x - (u : E)‖ := by
        calc ‖(1 - t / s) • x + (t / s) • (x - (u : E))‖
            ≤ ‖(1 - t / s) • x‖ + ‖(t / s) • (x - (u : E))‖ := norm_add_le _ _
          _ = (1 - t / s) * ‖x‖ + (t / s) * ‖x - (u : E)‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                Real.norm_of_nonneg hts_pos.le]
      have hterm1 : (1 - t / s) * ‖x‖ ≤ (1 - t / s) * 1 :=
        mul_le_mul_of_nonneg_left hx_le (by linarith)
      have hterm2 : (t / s) * ‖x - (u : E)‖ < (t / s) * (1 + η / 2) :=
        mul_lt_mul_of_pos_left hxu_sub hts_pos
      have hterm3 : (t / s) * (η / 2) ≤ 1 * (η / 2) :=
        mul_le_mul_of_nonneg_right hts_lt.le (by positivity)
      linarith
    have hη_two_thirds : η ≤ (2 / 3 : ℝ) * d := min_le_right _ _
    have hxHat_add : ‖(xHat : E) + t • (uHat : E)‖ < 1 + (2 / 3 : ℝ) * d := by
      have heq : (xHat : E) + t • (uHat : E) =
          (x + t • (uHat : E)) + ((xHat : E) - x) := by abel
      rw [heq]
      have htri := norm_add_le (x + t • (uHat : E)) ((xHat : E) - x)
      rw [hxHat_dist] at htri
      linarith
    have hxHat_sub : ‖(xHat : E) - t • (uHat : E)‖ < 1 + (2 / 3 : ℝ) * d := by
      have heq : (xHat : E) - t • (uHat : E) =
          (x - t • (uHat : E)) + ((xHat : E) - x) := by abel
      rw [heq]
      have htri := norm_add_le (x - t • (uHat : E)) ((xHat : E) - x)
      rw [hxHat_dist] at htri
      linarith
    have hmax_lt : max ‖(xHat : E) + t • (uHat : E)‖ ‖(xHat : E) - t • (uHat : E)‖ - 1 <
        (2 / 3 : ℝ) * d := by
      linarith [max_lt hxHat_add hxHat_sub]
    exact absurd hmax_lt (not_lt_of_ge (hy_gt uHat).le)

/-- Equivalence between asymptotic sprawling uniform convexity (`ASUC`) and asymptotic midpoint
uniform convexity (`AMUC`) on every real normed space. -/
theorem isAsymptoticallySprawlingUniformlyConvex_iff_isAsymptoticallyMidpointUniformlyConvex
    (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    IsAsymptoticallySprawlingUniformlyConvex E ↔ IsAsymptoticallyMidpointUniformlyConvex ℝ E :=
  ⟨fun _ ↦ inferInstance,
   fun _ ↦ IsAsymptoticallyMidpointUniformlyConvex.toIsAsymptoticallySprawlingUniformlyConvex⟩

end BLPEquivalence

/-- Every finite-dimensional real normed space is asymptotically sprawling uniformly convex
(`ASUC`). -/
instance (priority := 80) FiniteDimensional.toIsAsymptoticallySprawlingUniformlyConvex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsAsymptoticallySprawlingUniformlyConvex E :=
  IsAsymptoticallyMidpointUniformlyConvex.toIsAsymptoticallySprawlingUniformlyConvex

section MeasureSpaceResults

open MeasureTheory

section AENormSplitting

/-- Almost-everywhere norm-splitting identity in $L^1(\mu; E)$ without $L^1$-boundedness:
if `f : ℕ → Lp E 1 μ` converges `μ`-almost everywhere to `g : Lp E 1 μ`, then
`‖f n‖ - ‖f n - g‖ → ‖g‖` as `n → ∞`. -/
theorem Lp.tendsto_norm_sub_norm_sub_of_tendsto_ae {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {f : ℕ → Lp E 1 μ} {g : Lp E 1 μ}
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ ‖f n‖ - ‖f n - g‖) atTop (𝓝 ‖g‖) := by
  have hdiff_eq : ∀ n, ‖f n‖ - ‖f n - g‖ = ∫ x, (‖f n x‖ - ‖f n x - g x‖) ∂μ := by
    intro n
    rw [L1.norm_eq_integral_norm (f n), L1.norm_eq_integral_norm (f n - g)]
    have hsub_ae : (fun x ↦ ‖(f n - g) x‖) =ᵐ[μ] fun x ↦ ‖f n x - g x‖ :=
      (Lp.coeFn_sub (f n) g).fun_comp norm
    rw [integral_congr_ae hsub_ae]
    exact (integral_sub (L1.integrable_coeFn (f n)).norm
      ((L1.integrable_coeFn (f n)).sub (L1.integrable_coeFn g)).norm).symm
  simp_rw [hdiff_eq]
  rw [L1.norm_eq_integral_norm g]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖) ?_
    (L1.integrable_coeFn g).norm ?_ ?_
  · intro n
    exact (Lp.aestronglyMeasurable (f n)).norm.sub
      ((Lp.aestronglyMeasurable (f n)).sub (Lp.aestronglyMeasurable g)).norm
  · intro n
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs]
    simpa only [sub_sub_cancel] using abs_norm_sub_norm_le (f n x) (f n x - g x)
  · filter_upwards [hae] with x hx
    have hlim : Tendsto (fun n ↦ ‖f n x‖ - ‖f n x - g x‖) atTop
        (𝓝 (‖g x‖ - ‖g x - g x‖)) :=
      hx.norm.sub (hx.sub_const (g x)).norm
    convert hlim using 2
    simp

end AENormSplitting

section RelativeCompactnessInMeasure

/-- Wrapper around `Lp E p μ` equipping it with the Ky Fan extended metric of convergence in
`μ`-measure. -/
structure InMeasureLp (E : Type*) [NormedAddCommGroup E] (p : ℝ≥0∞)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) where
  /-- Wrap an element of `Lp E p μ` in `InMeasureLp E p μ`. -/
  ofLp ::
  /-- Extract the underlying element of `Lp E p μ`. -/
  toLp : Lp E p μ

namespace InMeasureLp

/-- Extensionality for `InMeasureLp E p μ`: two elements are equal if their underlying `Lp`
classes are equal. -/
@[ext (iff := false)]
theorem ext {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {α : Type*} {inst : MeasurableSpace α} {μ : Measure α}
    {x y : InMeasureLp E p μ} (h : x.toLp = y.toLp) : x = y := by
  cases x; cases y; congr

/-- Equality in `InMeasureLp E p μ` is equivalent to equality of the underlying `Lp` classes. -/
theorem ext_iff {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {α : Type*} {inst : MeasurableSpace α} {μ : Measure α}
    {x y : InMeasureLp E p μ} : x = y ↔ x.toLp = y.toLp :=
  ⟨congr_arg toLp, ext⟩

/-- Canonical bijection between `InMeasureLp E p μ` and `Lp E p μ`. -/
@[expose] def equivLp (E : Type*) [NormedAddCommGroup E] (p : ℝ≥0∞)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    InMeasureLp E p μ ≃ Lp E p μ where
  toFun := toLp
  invFun := ofLp
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `InMeasureLp.equivLp` returns the underlying `Lp` class. -/
@[simp, grind =]
theorem equivLp_apply {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : InMeasureLp E p μ) :
    equivLp E p μ u = u.toLp := rfl

/-- Applying the inverse of `InMeasureLp.equivLp` wraps an `Lp` class via `ofLp`. -/
@[simp, grind =]
theorem equivLp_symm_apply {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp E p μ) :
    (equivLp E p μ).symm f = ofLp f := rfl

/-- Extracting the underlying `Lp` class of `ofLp f` recovers `f`. -/
@[simp]
theorem toLp_ofLp {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp E p μ) :
    (ofLp f).toLp = f := rfl

/-- Wrapping `u.toLp` with `ofLp` recovers `u`. -/
@[simp]
theorem ofLp_toLp {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (u : InMeasureLp E p μ) :
    ofLp u.toLp = u := rfl

/-- For `0 < p < ∞`, the Ky Fan extended distance between any two elements of `InMeasureLp E p μ`
is finite. -/
theorem kyFanEDist_ne_top {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) (u v : InMeasureLp E p μ) :
    kyFanEDist μ u.toLp v.toLp ≠ ∞ := by
  have hle := kyFanEDist_rpow_add_one_le_eLpNorm_rpow
    (μ := μ) (f := (u.toLp : α → E)) (g := (v.toLp : α → E)) hp₀ hp_top
  have hcongr : eLpNorm ((u.toLp : α → E) - (v.toLp : α → E)) p μ =
      eLpNorm (u.toLp - v.toLp) p μ :=
    eLpNorm_congr_ae (Lp.coeFn_sub u.toLp v.toLp).symm
  rw [hcongr] at hle
  have hrhs_ne_top : eLpNorm (u.toLp - v.toLp) p μ ^ p.toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (Lp.eLpNorm_ne_top (u.toLp - v.toLp))
  have hp1_pos : 0 < p.toReal + 1 :=
    add_pos_of_pos_of_nonneg (ENNReal.toReal_pos hp₀ hp_top) zero_le_one
  by_contra htop
  rw [htop, ENNReal.top_rpow_of_pos hp1_pos] at hle
  exact hrhs_ne_top (top_unique hle)

/-- `InMeasureLp E p μ` forms a genuine `EMetricSpace` under the Ky Fan extended distance
`edist u v = kyFanEDist μ u.toLp v.toLp` for all `p : ℝ≥0∞` on arbitrary measure spaces. -/
noncomputable instance instEMetricSpace {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} :
    EMetricSpace (InMeasureLp E p μ) where
  edist u v := kyFanEDist μ u.toLp v.toLp
  edist_self u := kyFanEDist_self μ u.toLp
  edist_comm u v := kyFanEDist_comm μ u.toLp v.toLp
  edist_triangle u v w := kyFanEDist_triangle μ u.toLp v.toLp w.toLp
  eq_of_edist_eq_zero {u v} h := by
    ext1
    apply Lp.ext
    exact kyFanEDist_eq_zero_iff_ae_eq.mp h

/-- Formula for the Ky Fan extended distance `edist` on `InMeasureLp E p μ`. -/
@[grind =]
theorem edist_eq {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (u v : InMeasureLp E p μ) :
    edist u v = kyFanEDist μ u.toLp v.toLp := rfl

/-- Convergence in `InMeasureLp E p μ` along any filter `l` coincides with
`MeasureTheory.TendstoInMeasure` of the underlying `Lp` function representatives. -/
theorem tendsto_iff_tendstoInMeasure {ι E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {u : ι → InMeasureLp E p μ}
    {l : Filter ι} {v : InMeasureLp E p μ} :
    Tendsto u l (𝓝 v) ↔ TendstoInMeasure μ (fun i ↦ (u i).toLp) l v.toLp := by
  rw [tendstoInMeasure_iff_tendsto_kyFanEDist]
  refine ⟨fun h ↦ ?_, fun h ↦ EMetric.tendsto_nhds.mpr fun ε hε ↦ h.eventually (gt_mem_nhds hε)⟩
  simpa only [edist_eq, edist_self] using h.edist (tendsto_const_nhds (x := v))

/-- Every convergent sequence in `InMeasureLp E p μ` admits a strictly increasing subsequence
whose `Lp` representatives converge `μ`-almost everywhere to the limit's representative. -/
theorem exists_tendsto_ae_subseq_of_tendsto {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : ℕ → InMeasureLp E p μ} {v : InMeasureLp E p μ}
    (hu : Tendsto u atTop (𝓝 v)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂μ, Tendsto (fun k ↦ (u (ns k)).toLp x) atTop (𝓝 (v.toLp x)) :=
  (tendsto_iff_tendstoInMeasure.mp hu).exists_seq_tendsto_ae

end InMeasureLp

/-- A subset `S ⊆ Lp E p μ` is *relatively compact in measure* if its closure in the Ky Fan
extended metric topology of convergence in `μ`-measure is compact. -/
@[expose] def IsRelativelyCompactInMeasure (E : Type*) [NormedAddCommGroup E] (p : ℝ≥0∞)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set (Lp E p μ)) : Prop :=
  IsCompact (closure (InMeasureLp.ofLp '' S))

/-- Definitional formula for
`PaperLib.NormedSpace.AsymptoticConvexity.IsRelativelyCompactInMeasure`. -/
theorem isRelativelyCompactInMeasure_def (E : Type*) [NormedAddCommGroup E] (p : ℝ≥0∞)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set (Lp E p μ)) :
    IsRelativelyCompactInMeasure E p μ S = IsCompact (closure (InMeasureLp.ofLp '' S)) :=
  rfl

/-- Characterization of
`PaperLib.NormedSpace.AsymptoticConvexity.IsRelativelyCompactInMeasure`. -/
@[simp, grind =]
theorem isRelativelyCompactInMeasure_iff (E : Type*) [NormedAddCommGroup E] (p : ℝ≥0∞)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set (Lp E p μ)) :
    IsRelativelyCompactInMeasure E p μ S ↔ IsCompact (closure (InMeasureLp.ofLp '' S)) :=
  Iff.rfl

private lemma isCompact_closure_iff_forall_seq_exists_subseq {X : Type*} [EMetricSpace X]
    (T : Set X) :
    IsCompact (closure T) ↔
      ∀ u : ℕ → X, (∀ n, u n ∈ T) →
        ∃ v : X, ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (u ∘ ns) atTop (𝓝 v) := by
  refine ⟨fun hK u hu ↦ ?_, fun hseq ↦ isCompact_iff_isSeqCompact.mpr fun w hw ↦ ?_⟩
  · obtain ⟨v, _, ns, hns, hv⟩ := hK.tendsto_subseq fun n ↦ subset_closure (hu n)
    exact ⟨v, ns, hns, hv⟩
  · have hpos : ∀ n : ℕ, (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n ↦
      ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1))
    have hu_exists : ∀ n : ℕ, ∃ y ∈ T, edist (w n) y < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      fun n ↦ EMetric.mem_closure_iff.mp (hw n) (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) (hpos n)
    let u : ℕ → X := fun n ↦ Classical.choose (hu_exists n)
    have hu_mem : ∀ n, u n ∈ T := fun n ↦ (Classical.choose_spec (hu_exists n)).1
    have hu_edist : ∀ n, edist (w n) (u n) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
      fun n ↦ (Classical.choose_spec (hu_exists n)).2
    obtain ⟨v, ns, hns, hv⟩ := hseq u hu_mem
    have hw_edist : Tendsto (fun k ↦ edist (w (ns k)) v) atTop (𝓝 0) := by
      have h_inv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      have hv_edist : Tendsto (fun k ↦ edist (u (ns k)) v) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, edist_self] using hv.edist (tendsto_const_nhds (x := v))
      have h_sum :
          Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ + edist (u (ns k)) v) atTop (𝓝 0) := by
        simpa only [zero_add] using h_inv.add hv_edist
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum
        (fun _ ↦ zero_le) (fun k ↦ ?_)
      have hns_le : ((ns k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        gcongr
        exact hns.id_le k
      exact (edist_triangle (w (ns k)) (u (ns k)) v).trans
        (add_le_add ((hu_edist (ns k)).le.trans hns_le) le_rfl)
    have hw_tend : Tendsto (w ∘ ns) atTop (𝓝 v) :=
      EMetric.tendsto_nhds.mpr fun ε hε ↦ hw_edist.eventually (gt_mem_nhds hε)
    exact ⟨v, isClosed_closure.mem_of_tendsto hw_tend (Eventually.of_forall fun k ↦ hw (ns k)),
      ns, hns, hw_tend⟩

/-- If `S : Set (Lp E p μ)` is relatively compact in measure, every sequence in `S` admits a
strictly increasing subsequence converging in `μ`-measure to some element of `Lp E p μ`. -/
theorem IsRelativelyCompactInMeasure.exists_subseq_tendstoInMeasure
    {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set (Lp E p μ)}
    (hS : IsRelativelyCompactInMeasure E p μ S)
    {f : ℕ → Lp E p μ} (hf : ∀ n, f n ∈ S) :
    ∃ g : Lp E p μ, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      TendstoInMeasure μ (fun k ↦ f (ns k)) atTop g := by
  obtain ⟨v, ns, hns, hv⟩ :=
    (isCompact_closure_iff_forall_seq_exists_subseq (InMeasureLp.ofLp '' S)).mp hS
      (fun n ↦ InMeasureLp.ofLp (f n)) (fun n ↦ ⟨f n, hf n, rfl⟩)
  exact ⟨v.toLp, ns, hns, InMeasureLp.tendsto_iff_tendstoInMeasure.mp hv⟩

/-- Sequential characterization of relative compactness in measure on `L^p`-bounded subsets:
for `1 ≤ p ≤ ∞` and a norm-bounded subset `S ⊆ Lp E p μ`, `S` is relatively compact in measure
if and only if every sequence in `S` has a subsequence converging in `μ`-measure. -/
theorem isRelativelyCompactInMeasure_iff_forall_seq_exists_subseq_tendstoInMeasure
    {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [Fact (1 ≤ p)]
    {S : Set (Lp E p μ)} (hS : Bornology.IsBounded S) :
    IsRelativelyCompactInMeasure E p μ S ↔
      ∀ f : ℕ → Lp E p μ, (∀ n, f n ∈ S) →
        ∃ g : α → E, ∃ ns : ℕ → ℕ, StrictMono ns ∧
          TendstoInMeasure μ (fun k ↦ f (ns k)) atTop g := by
  refine ⟨fun hcomp f hf ↦ ?_, fun hseq ↦ ?_⟩
  · obtain ⟨g, ns, hns, hg⟩ := hcomp.exists_subseq_tendstoInMeasure hf
    exact ⟨g, ns, hns, hg⟩
  · rw [isRelativelyCompactInMeasure_iff, isCompact_closure_iff_forall_seq_exists_subseq]
    intro u hu
    have hu_mem : ∀ n, (u n).toLp ∈ S := by
      intro n
      obtain ⟨f₀, hf₀, hEq⟩ := hu n
      simpa [← hEq] using hf₀
    obtain ⟨g, ns, hns, hg⟩ := hseq (fun n ↦ (u n).toLp) hu_mem
    obtain ⟨ms, _, hae⟩ := hg.exists_seq_tendsto_ae
    have hg_meas : AEStronglyMeasurable g μ :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun j ↦ Lp.aestronglyMeasurable (u (ns (ms j))).toLp) hae
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hS
    set C' : ℝ := max C 0
    have hbound : ∀ j : ℕ,
        eLpNorm ((u (ns (ms j))).toLp : α → E) p μ ≤ ENNReal.ofReal C' := by
      intro j
      set w : Lp E p μ := (u (ns (ms j))).toLp
      have hw_le : ‖w‖ ≤ C' := (hC w (hu_mem (ns (ms j)))).trans (le_max_left C 0)
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top w), ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal hw_le
    have hg_eLp : eLpNorm g p μ ≤ ENNReal.ofReal C' :=
      Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hbound)
        (fun j ↦ Lp.aestronglyMeasurable (u (ns (ms j))).toLp) hg_meas hae
    have hg_memLp : MemLp g p μ :=
      (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).mpr
        (hg_eLp.trans_lt ENNReal.ofReal_lt_top)
    let gLp : Lp E p μ := hg_memLp.toLp g
    have hg_inm : TendstoInMeasure μ (fun k ↦ ((u (ns k)).toLp : α → E)) atTop gLp :=
      hg.congr_right hg_memLp.coeFn_toLp.symm
    exact ⟨InMeasureLp.ofLp gLp, ns, hns, InMeasureLp.tendsto_iff_tendstoInMeasure.mpr hg_inm⟩

/-- On a finite measure space, relative compactness in measure of an `L^p`-bounded subset
`S ⊆ Lp E p μ` (`1 ≤ p ≤ ∞`) coincides with relative compactness of its image in
`KyFanInMeasure α E μ`. -/
theorem isRelativelyCompactInMeasure_iff_kyFanInMeasure
    {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fact (1 ≤ p)] [IsFiniteMeasure μ]
    {S : Set (Lp E p μ)} (hS : Bornology.IsBounded S) :
    IsRelativelyCompactInMeasure E p μ S ↔
      IsCompact (closure ((fun f : Lp E p μ ↦
        KyFanInMeasure.ofAEEqFun (f : α →ₘ[μ] E)) '' S)) := by
  refine ⟨fun hcomp ↦ ?_, fun hcompK ↦ ?_⟩
  · let φ : InMeasureLp E p μ → KyFanInMeasure α E μ :=
      fun u ↦ KyFanInMeasure.ofAEEqFun (u.toLp : α →ₘ[μ] E)
    have hφ_iso : Isometry φ := fun u v ↦ by
      simp [φ, KyFanInMeasure.edist_eq, InMeasureLp.edist_eq]
    have himg : φ '' (InMeasureLp.ofLp '' S) =
        (fun f : Lp E p μ ↦ KyFanInMeasure.ofAEEqFun (f : α →ₘ[μ] E)) '' S := by
      ext w
      simp [φ]
    have hK_img : IsCompact (φ '' closure (InMeasureLp.ofLp '' S)) :=
      hcomp.image hφ_iso.continuous
    have hcl_eq : closure ((fun f : Lp E p μ ↦
        KyFanInMeasure.ofAEEqFun (f : α →ₘ[μ] E)) '' S) =
        φ '' closure (InMeasureLp.ofLp '' S) := by
      rw [← himg]
      exact subset_antisymm
        (closure_minimal (Set.image_mono subset_closure) hK_img.isClosed)
        (image_closure_subset_closure_image hφ_iso.continuous)
    rwa [hcl_eq]
  · rw [isRelativelyCompactInMeasure_iff_forall_seq_exists_subseq_tendstoInMeasure hS]
    intro f hf
    obtain ⟨w, _, ns, hns, hw⟩ := hcompK.tendsto_subseq fun n ↦
      subset_closure ⟨f n, hf n, rfl⟩
    exact ⟨w, ns, hns, KyFanInMeasure.tendsto_kyFanInMeasure_iff_tendstoInMeasure.mp hw⟩

end RelativeCompactnessInMeasure

end MeasureSpaceResults

end PaperLib.NormedSpace.AsymptoticConvexity
