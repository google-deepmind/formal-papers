module

public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Dual
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Reflexive
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Demi Dunford–Pettis, Weakly Dunford–Pettis, and Weakly Demi Dunford–Pettis Operators

This module develops the general Banach-space theory of demi Dunford–Pettis, weakly Dunford–Pettis,
and weakly demi Dunford–Pettis operators alongside the Schur property, proved under standard Lean
axioms:

1. **Schur property (`PaperLib.NormedSpace.HasSchurProperty`)**:
   - Defined as `(ContinuousLinearMap.id 𝕜 E).IsDunfordPettis`, with sequential
     characterizations, implications for `TauCeti.HasDunfordPettisProperty` on `E` and
     `StrongDual 𝕜 E`, equivalence with `HasDunfordPettisProperty` on reflexive spaces, `ℓ¹`
     (`PaperLib.lp.hasSchurProperty_one`), finite dimensionality
     (`PaperLib.NormedSpace.hasSchurProperty_of_finiteDimensional`), and non-Schur witnesses on
     `c₀` and `ℓ²`.
2. **Operator classes (`PaperLib.ContinuousLinearMap.IsWeaklyDunfordPettis`,
   `PaperLib.ContinuousLinearMap.IsDemiDunfordPettis`,
   `PaperLib.ContinuousLinearMap.IsWeaklyDemiDunfordPettis`)**:
   - Definitions, `_iff` unfolding lemmas, affine shift equivalence
     (`PaperLib.ContinuousLinearMap.isWeaklyDemiDunfordPettis_iff_tendsto`), and class inclusions
     (`DP → WDP`, `DP → DDP`, `WDP → WDDP`, `DDP → WDDP`), alongside explicit counterexamples on
     `ℓ²` showing `Id` and `-Id` fail `IsWeaklyDunfordPettis`.
   - Characterization of `TauCeti.HasDunfordPettisProperty` via `IsWeaklyDemiDunfordPettis`
     (`PaperLib.ContinuousLinearMap.isWeaklyDemiDunfordPettis_tfae`).
   - Coincidence of `IsWeaklyDemiDunfordPettis` and `IsDemiDunfordPettis` on reflexive spaces
     (`PaperLib.ContinuousLinearMap.isWeaklyDemiDunfordPettis_iff_isDemiDunfordPettis_of_reflexive`
     ).
   - Additive Dunford–Pettis perturbations, conjugation invariance under continuous linear
     equivalences, block operator matrices on `E × F`, and power/square theorems (`of_pow`,
     `neg_of_neg_pow`, `pow_two_of_neg_isDemiDunfordPettis`,
     `pow_two_of_isWeaklyDunfordPettis`).

## Main definitions

- `PaperLib.NormedSpace.HasSchurProperty`
- `PaperLib.ContinuousLinearMap.IsWeaklyDunfordPettis`
- `PaperLib.ContinuousLinearMap.IsDemiDunfordPettis`
- `PaperLib.ContinuousLinearMap.IsWeaklyDemiDunfordPettis`

## Main results

- `PaperLib.NormedSpace.hasSchurProperty_iff_tendsto`,
  `PaperLib.NormedSpace.hasSchurProperty_iff_tendsto_zero`,
  `PaperLib.NormedSpace.HasSchurProperty.hasDunfordPettisProperty`,
  `PaperLib.NormedSpace.hasDunfordPettisProperty_of_hasSchurProperty_dual`,
  `PaperLib.NormedSpace.hasSchurProperty_of_finiteDimensional`,
  `PaperLib.NormedSpace.hasSchurProperty_iff_hasDunfordPettisProperty_of_reflexive`
- `PaperLib.lp.hasSchurProperty_one`, `PaperLib.lp.tendsto_toWeakSpace_single_two_zero`,
  `PaperLib.lp.surjective_inclusionInDoubleDual_two`,
  `PaperLib.lp.not_hasDunfordPettisProperty_two`,
  `PaperLib.lp.not_isWeaklyDunfordPettis_id_two`,
  `PaperLib.lp.not_isWeaklyDunfordPettis_neg_id_two`,
  `PaperLib.ZeroAtInftyContinuousMap.not_hasSchurProperty_nat`
- `PaperLib.ContinuousLinearMap.isWeaklyDemiDunfordPettis_iff_tendsto`,
  `PaperLib.ContinuousLinearMap.IsWeaklyDunfordPettis.isWeaklyDemiDunfordPettis`,
  `PaperLib.ContinuousLinearMap.IsDemiDunfordPettis.isWeaklyDemiDunfordPettis`,
  `PaperLib.ContinuousLinearMap.isDemiDunfordPettis_neg_id`,
  `PaperLib.ContinuousLinearMap.isWeaklyDemiDunfordPettis_neg_id`,
  `PaperLib.ContinuousLinearMap.isWeaklyDemiDunfordPettis_id_iff`,
  `PaperLib.ContinuousLinearMap.isWeaklyDemiDunfordPettis_tfae`,
  `PaperLib.ContinuousLinearMap.IsWeaklyDemiDunfordPettis.isDemiDunfordPettis_of_reflexive`,
  `PaperLib.ContinuousLinearMap.isWeaklyDemiDunfordPettis_iff_isDemiDunfordPettis_of_reflexive`,
  `PaperLib.ContinuousLinearMap.IsWeaklyDemiDunfordPettis.add_isDunfordPettis`,
  `PaperLib.ContinuousLinearEquiv.isWeaklyDemiDunfordPettis_conj`,
  `PaperLib.ContinuousLinearMap.prodMap_isWeaklyDemiDunfordPettis`,
  `PaperLib.ContinuousLinearMap.IsWeaklyDemiDunfordPettis.of_pow`,
  `PaperLib.ContinuousLinearMap.IsWeaklyDemiDunfordPettis.neg_of_neg_pow`,
  `PaperLib.ContinuousLinearMap.IsWeaklyDemiDunfordPettis.pow_two_of_neg_isDemiDunfordPettis`,
  `PaperLib.ContinuousLinearMap.IsWeaklyDemiDunfordPettis.pow_two_of_isWeaklyDunfordPettis`

## References

- C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, 2006,
  `doi:10.1007/978-1-4020-5008-4`.
- C. D. Aliprantis and O. Burkinshaw, *Dunford-Pettis Operators on Banach Lattices*,
  Trans. Amer. Math. Soc., 1982, `doi:10.1090/s0002-9947-1982-0670929-1`.
- J. Diestel, *Sequences and Series in Banach Spaces*, Springer, 1984,
  `doi:10.1007/978-1-4612-5200-9`.
- P. G. Dodds and D. H. Fremlin, *Compact operators in Banach lattices*, Israel J. Math., 1979,
  `doi:10.1007/bf02760610`.
- A. Kamińska and M. Mastyło, *The Schur and (weak) Dunford-Pettis properties in Banach lattices*,
  J. Aust. Math. Soc., 2002, `doi:10.1017/s144678870000882x`.
* Joilson Ribeiro, Fabricio Santos, *Demi Weak Dunford-Pettis Operators*, arXiv:2603.08922
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Filter Function Metric Set Topology
open scoped ENNReal ZeroAtInfty

private lemma tendsto_toWeakSpace_zero_comp_clm {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (S : E →L[𝕜] F) {x : ℕ → E}
    (hx : Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ toWeakSpace 𝕜 F (S (x n))) atTop (𝓝 0) := by
  rw [← map_zero (toWeakSpace 𝕜 F), TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro g
  rw [← map_zero (toWeakSpace 𝕜 E), TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx
  simpa using hx (g.comp S)

/-! ### Schur Property and Concrete Sequence Space Witnesses -/

namespace NormedSpace

open TauCeti

section Schur

variable (𝕜 : Type*) (E : Type*) [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A normed space `E` has the *Schur property* if its identity operator is Dunford–Pettis, i.e.,
every weakly convergent sequence in `E` converges in norm. -/
def HasSchurProperty : Prop :=
  (ContinuousLinearMap.id 𝕜 E).IsDunfordPettis

variable {𝕜 E}

/-- Sequential characterization of `HasSchurProperty` for arbitrary weak limits. -/
theorem hasSchurProperty_iff_tendsto :
    HasSchurProperty 𝕜 E ↔
      ∀ ⦃x : ℕ → E⦄ ⦃a : E⦄,
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E a)) →
          Tendsto x atTop (𝓝 a) :=
  ContinuousLinearMap.isDunfordPettis_def

/-- Sequential characterization of `HasSchurProperty` at zero. -/
theorem hasSchurProperty_iff_tendsto_zero :
    HasSchurProperty 𝕜 E ↔
      ∀ ⦃x : ℕ → E⦄,
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0) →
          Tendsto x atTop (𝓝 0) :=
  ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero

/-- Weak convergence in a space with the Schur property implies norm convergence. -/
theorem HasSchurProperty.tendsto (h : HasSchurProperty 𝕜 E) {x : ℕ → E} {a : E}
    (hx : Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E a))) :
    Tendsto x atTop (𝓝 a) :=
  (hasSchurProperty_iff_tendsto.1 h) hx

/-- Weak null convergence in a space with the Schur property implies norm null convergence. -/
theorem HasSchurProperty.tendsto_zero (h : HasSchurProperty 𝕜 E) {x : ℕ → E}
    (hx : Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) :=
  (hasSchurProperty_iff_tendsto_zero.1 h) hx

end Schur

section SchurDuality

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every normed space with the Schur property has the Dunford–Pettis property. -/
theorem HasSchurProperty.hasDunfordPettisProperty (h : HasSchurProperty 𝕜 E) :
    HasDunfordPettisProperty 𝕜 E := by
  refine hasDunfordPettisProperty_iff.2 fun x f hx hf ↦ ?_
  rw [← map_zero (toWeakSpace 𝕜 (StrongDual 𝕜 E))] at hf
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hf.isBounded_range_of_toWeakSpace
  refine squeeze_zero_norm (fun n ↦ (f n).le_opNorm (x n) |>.trans ?_)
    (by simpa using (h.tendsto_zero hx).norm.const_mul C)
  exact mul_le_mul_of_nonneg_right (hC _ ⟨n, rfl⟩) (norm_nonneg _)

/-- If the continuous dual `StrongDual 𝕜 E` has the Schur property, then `E` has the
Dunford–Pettis property. -/
theorem hasDunfordPettisProperty_of_hasSchurProperty_dual
    (h : HasSchurProperty 𝕜 (StrongDual 𝕜 E)) :
    HasDunfordPettisProperty 𝕜 E :=
  hasDunfordPettisProperty_of_tendsto_dual fun _ hf ↦ h.tendsto_zero hf

/-- Every finite-dimensional normed space over `ℝ` or `ℂ` has the Schur property. -/
theorem hasSchurProperty_of_finiteDimensional [FiniteDimensional 𝕜 E] :
    HasSchurProperty 𝕜 E := by
  have := FiniteDimensional.proper_rclike 𝕜 E
  refine hasSchurProperty_iff_tendsto.2 fun x a hx ↦ ?_
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hx.isBounded_range_of_toWeakSpace
  exact tendsto_of_tendsto_toWeakSpace_of_isCompact
    (isCompact_closedBall (0 : E) C)
    (Eventually.of_forall fun n ↦ mem_closedBall_zero_iff.2 (hC _ ⟨n, rfl⟩)) hx

/-- A reflexive normed space has the Schur property if and only if it has the Dunford–Pettis
property. -/
theorem hasSchurProperty_iff_hasDunfordPettisProperty_of_reflexive
    (hE : Surjective (_root_.NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    HasSchurProperty 𝕜 E ↔ HasDunfordPettisProperty 𝕜 E := by
  refine ⟨HasSchurProperty.hasDunfordPettisProperty, fun hdpp ↦ ?_⟩
  have : FiniteDimensional 𝕜 E := (hasDunfordPettisProperty_iff_finiteDimensional hE).1 hdpp
  exact hasSchurProperty_of_finiteDimensional

end SchurDuality

end NormedSpace

namespace lp

section SequenceWitnesses

variable {𝕜 ι : Type*} [RCLike 𝕜]

/-- `ℓ¹` has the Schur property over `ℝ` or `ℂ` for any index type `ι`. -/
theorem hasSchurProperty_one :
    PaperLib.NormedSpace.HasSchurProperty 𝕜 (_root_.lp (fun _ : ι ↦ 𝕜) 1) := by
  rw [PaperLib.NormedSpace.hasSchurProperty_iff_tendsto]
  intro x a hx
  simpa using _root_.lp.tendsto_of_tendsto_toWeakSpace_one hx

/-- The standard unit basis vectors `lp.single 2 n 1` converge weakly to `0` in `ℓ²`. -/
theorem tendsto_toWeakSpace_single_two_zero :
    Tendsto (fun n : ℕ ↦
      toWeakSpace 𝕜 (_root_.lp (fun _ : ℕ ↦ 𝕜) 2) (_root_.lp.single 2 n 1))
      atTop (𝓝 0) := by
  rw [← map_zero (toWeakSpace 𝕜 (_root_.lp (fun _ : ℕ ↦ 𝕜) 2)),
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  have h2ne : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let a := (_root_.lp.dualEquiv 𝕜 ℕ 2 2 h2ne).symm f
  have hsumm : Summable (fun n : ℕ ↦ ‖a n‖ ^ (2 : ℝ≥0∞).toReal) :=
    (_root_.lp.memℓp a).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hnorm2 : Tendsto (fun n : ℕ ↦ ‖a n‖ ^ (2 : ℝ)) atTop (𝓝 0) := by
    simpa using hsumm.tendsto_atTop_zero
  have hnorm : Tendsto (fun n : ℕ ↦ ‖a n‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (‖a n‖ ^ (2 : ℝ))) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.tendsto 0 |>.comp hnorm2
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq
  have ha : ∀ n : ℕ, f (_root_.lp.single 2 n 1) = a n := fun n ↦
    (_root_.lp.dualEquiv_symm_apply h2ne f n).symm
  simpa [ha, map_zero] using tendsto_zero_iff_norm_tendsto_zero.2 hnorm

/-- `ℓ²` is reflexive. -/
theorem surjective_inclusionInDoubleDual_two :
    Surjective (_root_.NormedSpace.inclusionInDoubleDual 𝕜 (_root_.lp (fun _ : ℕ ↦ 𝕜) 2)) :=
  _root_.lp.surjective_inclusionInDoubleDual (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)

private lemma exists_weak_null_pair_two :
    ∃ (x : ℕ → _root_.lp (fun _ : ℕ ↦ 𝕜) 2)
      (f : ℕ → StrongDual 𝕜 (_root_.lp (fun _ : ℕ ↦ 𝕜) 2)),
      Tendsto (fun n ↦ toWeakSpace 𝕜 (_root_.lp (fun _ : ℕ ↦ 𝕜) 2) (x n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦
          toWeakSpace 𝕜 (StrongDual 𝕜 (_root_.lp (fun _ : ℕ ↦ 𝕜) 2)) (f n)) atTop (𝓝 0) ∧
        ∀ n : ℕ, f n (x n) = 1 := by
  have h2ne : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let e := _root_.lp.dualEquiv 𝕜 ℕ 2 2 h2ne
  let x : ℕ → _root_.lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦ _root_.lp.single 2 n 1
  let f : ℕ → StrongDual 𝕜 (_root_.lp (fun _ : ℕ ↦ 𝕜) 2) := fun n ↦ e (x n)
  have hx : Tendsto (fun n ↦ toWeakSpace 𝕜 (_root_.lp (fun _ : ℕ ↦ 𝕜) 2) (x n)) atTop (𝓝 0) :=
    tendsto_toWeakSpace_single_two_zero
  have hf : Tendsto (fun n ↦
      toWeakSpace 𝕜 (StrongDual 𝕜 (_root_.lp (fun _ : ℕ ↦ 𝕜) 2)) (f n)) atTop (𝓝 0) :=
    tendsto_toWeakSpace_zero_comp_clm e.toContinuousLinearEquiv.toContinuousLinearMap hx
  exact ⟨x, f, hx, hf, fun n ↦ by simp [f, x, e, _root_.lp.dualEquiv_apply_single]⟩

/-- `ℓ²` does not have the Dunford–Pettis property. -/
theorem not_hasDunfordPettisProperty_two :
    ¬ TauCeti.HasDunfordPettisProperty 𝕜 (_root_.lp (fun _ : ℕ ↦ 𝕜) 2) := by
  intro hdpp
  obtain ⟨x, f, hx, hf, hone⟩ := exists_weak_null_pair_two (𝕜 := 𝕜)
  have hpair := TauCeti.HasDunfordPettisProperty.tendsto_apply hdpp hx hf
  simp only [hone] at hpair
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hpair)

end SequenceWitnesses

end lp

namespace ZeroAtInftyContinuousMap

/-- `c₀` (`C₀(ℕ, 𝕜)`) does not have the Schur property. -/
theorem not_hasSchurProperty_nat {𝕜 : Type*} [RCLike 𝕜] :
    ¬ PaperLib.NormedSpace.HasSchurProperty 𝕜 C₀(ℕ, 𝕜) := by
  intro hschur
  have hx : Tendsto (fun n : ℕ ↦
      toWeakSpace 𝕜 C₀(ℕ, 𝕜) (_root_.ZeroAtInftyContinuousMap.single n 1))
      atTop (𝓝 0) := by
    rw [← map_zero (toWeakSpace 𝕜 C₀(ℕ, 𝕜)),
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro Λ
    simpa [map_zero] using tendsto_zero_iff_norm_tendsto_zero.2
      (_root_.ZeroAtInftyContinuousMap.summable_norm_apply_single_one Λ).tendsto_atTop_zero
  have hnorm : Tendsto (fun n : ℕ ↦
      ‖(_root_.ZeroAtInftyContinuousMap.single n (1 : 𝕜) : C₀(ℕ, 𝕜))‖) atTop (𝓝 0) := by
    simpa using (hschur.tendsto_zero hx).norm
  simp only [_root_.ZeroAtInftyContinuousMap.norm_single, norm_one] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

end ZeroAtInftyContinuousMap

/-! ### Weakly Dunford–Pettis, Demi Dunford–Pettis, and Weakly Demi Dunford–Pettis Operators -/

namespace ContinuousLinearMap

section Definitions

variable {𝕜 E F : Type*} [NormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A bounded operator `T : E →L[𝕜] F` is *weakly Dunford–Pettis* if `f n (T (x n)) → 0` whenever
`x` is weakly null in `E` and `f` is weakly null in `StrongDual 𝕜 F`. -/
def IsWeaklyDunfordPettis (T : E →L[𝕜] F) : Prop :=
  ∀ ⦃x : ℕ → E⦄ ⦃f : ℕ → StrongDual 𝕜 F⦄,
    Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 F) (f n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ f n (T (x n))) atTop (𝓝 0)

/-- Sequential characterization of `IsWeaklyDunfordPettis`. -/
theorem isWeaklyDunfordPettis_iff {T : E →L[𝕜] F} :
    IsWeaklyDunfordPettis T ↔
      ∀ ⦃x : ℕ → E⦄ ⦃f : ℕ → StrongDual 𝕜 F⦄,
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0) →
          Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 F) (f n)) atTop (𝓝 0) →
            Tendsto (fun n ↦ f n (T (x n))) atTop (𝓝 0) :=
  Iff.rfl

/-- A bounded endomorphism `T : E →L[𝕜] E` is *demi Dunford–Pettis* if `x n → 0` in norm whenever
`x` is weakly null in `E` and `x n - T (x n) → 0` in norm. -/
def IsDemiDunfordPettis (T : E →L[𝕜] E) : Prop :=
  ∀ ⦃x : ℕ → E⦄,
    Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ x n - T (x n)) atTop (𝓝 0) →
        Tendsto x atTop (𝓝 0)

/-- Sequential characterization of `IsDemiDunfordPettis`. -/
theorem isDemiDunfordPettis_iff {T : E →L[𝕜] E} :
    IsDemiDunfordPettis T ↔
      ∀ ⦃x : ℕ → E⦄,
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0) →
          Tendsto (fun n ↦ x n - T (x n)) atTop (𝓝 0) →
            Tendsto x atTop (𝓝 0) :=
  Iff.rfl

/-- A bounded endomorphism `T : E →L[𝕜] E` is *weakly demi Dunford–Pettis* if `f n (x n) → 0`
whenever `x` is weakly null in `E`, `f` is weakly null in `StrongDual 𝕜 E`, and
`x n - T (x n) → 0` in norm. -/
def IsWeaklyDemiDunfordPettis (T : E →L[𝕜] E) : Prop :=
  ∀ ⦃x : ℕ → E⦄ ⦃f : ℕ → StrongDual 𝕜 E⦄,
    Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0) →
      Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (f n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ x n - T (x n)) atTop (𝓝 0) →
          Tendsto (fun n ↦ f n (x n)) atTop (𝓝 0)

/-- Sequential characterization of `IsWeaklyDemiDunfordPettis`. -/
theorem isWeaklyDemiDunfordPettis_iff {T : E →L[𝕜] E} :
    IsWeaklyDemiDunfordPettis T ↔
      ∀ ⦃x : ℕ → E⦄ ⦃f : ℕ → StrongDual 𝕜 E⦄,
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0) →
          Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (f n)) atTop (𝓝 0) →
            Tendsto (fun n ↦ x n - T (x n)) atTop (𝓝 0) →
              Tendsto (fun n ↦ f n (x n)) atTop (𝓝 0) :=
  Iff.rfl

/-- Norm-scalar formulation of `IsWeaklyDemiDunfordPettis`. -/
theorem isWeaklyDemiDunfordPettis_iff_norm {T : E →L[𝕜] E} :
    IsWeaklyDemiDunfordPettis T ↔
      ∀ ⦃x : ℕ → E⦄ ⦃f : ℕ → StrongDual 𝕜 E⦄,
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 0) →
          Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (f n)) atTop (𝓝 0) →
            Tendsto (fun n ↦ ‖x n - T (x n)‖) atTop (𝓝 0) →
              Tendsto (fun n ↦ ‖f n (x n)‖) atTop (𝓝 0) := by
  rw [isWeaklyDemiDunfordPettis_iff]
  refine ⟨fun h x f hx hf hdiff ↦ ?_, fun h x f hx hf hdiff ↦ ?_⟩
  · exact tendsto_zero_iff_norm_tendsto_zero.1
      (h hx hf (tendsto_zero_iff_norm_tendsto_zero.2 hdiff))
  · exact tendsto_zero_iff_norm_tendsto_zero.2
      (h hx hf (tendsto_zero_iff_norm_tendsto_zero.1 hdiff))

end Definitions

section AffineShift

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Affine shift equivalence**: `T` is weakly demi Dunford–Pettis if and only if
`f n (x n) → f a` whenever `x n → a` weakly, `f n → f` weakly, and
`x n - T (x n) → a - T a` in norm. -/
theorem isWeaklyDemiDunfordPettis_iff_tendsto {T : E →L[𝕜] E} :
    IsWeaklyDemiDunfordPettis T ↔
      ∀ ⦃x : ℕ → E⦄ ⦃a : E⦄ ⦃f : ℕ → StrongDual 𝕜 E⦄ ⦃g : StrongDual 𝕜 E⦄,
        Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E a)) →
          Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (f n)) atTop
            (𝓝 (toWeakSpace 𝕜 (StrongDual 𝕜 E) g)) →
            Tendsto (fun n ↦ x n - T (x n)) atTop (𝓝 (a - T a)) →
              Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (g a)) := by
  refine ⟨fun hT x a f g hx hf hdiff ↦ ?_, fun h x f hx hf hdiff ↦ ?_⟩
  · have hy : Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n - a)) atTop (𝓝 0) := by
      simpa using hx.sub_const (toWeakSpace 𝕜 E a)
    have hψ : Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (f n - g)) atTop (𝓝 0) := by
      simpa using hf.sub_const (toWeakSpace 𝕜 (StrongDual 𝕜 E) g)
    have hsub : Tendsto (fun n ↦ (x n - a) - T (x n - a)) atTop (𝓝 0) := by
      have heq : (fun n ↦ (x n - a) - T (x n - a)) =
          fun n ↦ (x n - T (x n)) - (a - T a) := by
        ext n; simp [map_sub]; abel
      rw [heq]
      exact tendsto_sub_nhds_zero_iff.2 hdiff
    have h1 := hT hy hψ hsub
    have h2 : Tendsto (fun n ↦ f n a) atTop (𝓝 (g a)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hf
        (_root_.NormedSpace.inclusionInDoubleDual 𝕜 E a)
    have h3 : Tendsto (fun n ↦ g (x n)) atTop (𝓝 (g a)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hx g
    have hid : (fun n ↦ f n (x n)) =
        fun n ↦ (f n - g) (x n - a) + f n a + g (x n) - g a := by
      ext n
      simp only [FunLike.coe_sub, Pi.sub_apply, map_sub]
      ring
    have h4 : Tendsto (fun n ↦ (f n - g) (x n - a) + f n a + g (x n) - g a) atTop
        (𝓝 (0 + g a + g a - g a)) :=
      ((h1.add h2).add h3).sub tendsto_const_nhds
    rw [hid]
    simpa using h4
  · simpa using h (a := 0) (g := 0) (by simpa using hx) (by simpa using hf) (by simpa using hdiff)

/-- Forward direction of the affine shift equivalence in dot notation. -/
theorem IsWeaklyDemiDunfordPettis.tendsto_of_tendsto {T : E →L[𝕜] E}
    (hT : IsWeaklyDemiDunfordPettis T)
    {x : ℕ → E} {a : E} {f : ℕ → StrongDual 𝕜 E} {g : StrongDual 𝕜 E}
    (hx : Tendsto (fun n ↦ toWeakSpace 𝕜 E (x n)) atTop (𝓝 (toWeakSpace 𝕜 E a)))
    (hf : Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (f n)) atTop
      (𝓝 (toWeakSpace 𝕜 (StrongDual 𝕜 E) g)))
    (hdiff : Tendsto (fun n ↦ x n - T (x n)) atTop (𝓝 (a - T a))) :
    Tendsto (fun n ↦ f n (x n)) atTop (𝓝 (g a)) :=
  (isWeaklyDemiDunfordPettis_iff_tendsto.1 hT) hx hf hdiff

end AffineShift

section InclusionsAndPerturbations

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Every Dunford–Pettis operator is weakly Dunford–Pettis. -/
theorem IsDunfordPettis.isWeaklyDunfordPettis {T : E →L[𝕜] F}
    (hT : _root_.ContinuousLinearMap.IsDunfordPettis T) :
    IsWeaklyDunfordPettis T := by
  intro x f hx hf
  rw [← map_zero (toWeakSpace 𝕜 (StrongDual 𝕜 F))] at hf
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hf.isBounded_range_of_toWeakSpace
  have hTx : Tendsto (fun n ↦ T (x n)) atTop (𝓝 0) :=
    _root_.ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero.1 hT hx
  refine squeeze_zero_norm (fun n ↦ (f n).le_opNorm (T (x n)) |>.trans ?_)
    (by simpa using hTx.norm.const_mul C)
  exact mul_le_mul_of_nonneg_right (hC _ ⟨n, rfl⟩) (norm_nonneg _)

/-- Every Dunford–Pettis endomorphism is demi Dunford–Pettis. -/
theorem IsDunfordPettis.isDemiDunfordPettis {T : E →L[𝕜] E}
    (hT : _root_.ContinuousLinearMap.IsDunfordPettis T) :
    IsDemiDunfordPettis T := by
  intro x hx hdiff
  have hTx := _root_.ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero.1 hT hx
  simpa using hdiff.add hTx

/-- Every weakly Dunford–Pettis endomorphism is weakly demi Dunford–Pettis. -/
theorem IsWeaklyDunfordPettis.isWeaklyDemiDunfordPettis {T : E →L[𝕜] E}
    (hT : IsWeaklyDunfordPettis T) : IsWeaklyDemiDunfordPettis T := by
  intro x f hx hf hdiff
  rw [← map_zero (toWeakSpace 𝕜 (StrongDual 𝕜 E))] at hf
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hf.isBounded_range_of_toWeakSpace
  have h1 : Tendsto (fun n ↦ f n (x n - T (x n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ (f n).le_opNorm (x n - T (x n)) |>.trans ?_)
      (by simpa using hdiff.norm.const_mul C)
    exact mul_le_mul_of_nonneg_right (hC _ ⟨n, rfl⟩) (norm_nonneg _)
  have h2 := hT hx (by simpa using hf)
  have hid : (fun n ↦ f n (x n)) = fun n ↦ f n (x n - T (x n)) + f n (T (x n)) := by
    ext n; simp [map_sub]
  rw [hid]
  simpa using h1.add h2

/-- Every demi Dunford–Pettis endomorphism is weakly demi Dunford–Pettis. -/
theorem IsDemiDunfordPettis.isWeaklyDemiDunfordPettis {T : E →L[𝕜] E}
    (hT : IsDemiDunfordPettis T) : IsWeaklyDemiDunfordPettis T := by
  intro x f hx hf hdiff
  rw [← map_zero (toWeakSpace 𝕜 (StrongDual 𝕜 E))] at hf
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hf.isBounded_range_of_toWeakSpace
  refine squeeze_zero_norm (fun n ↦ (f n).le_opNorm (x n) |>.trans ?_)
    (by simpa using (hT hx hdiff).norm.const_mul C)
  exact mul_le_mul_of_nonneg_right (hC _ ⟨n, rfl⟩) (norm_nonneg _)

/-- For any normed space `E` over `ℝ` or `ℂ`, `-Id_E` is demi Dunford–Pettis. -/
@[simp]
theorem isDemiDunfordPettis_neg_id :
    IsDemiDunfordPettis (-_root_.ContinuousLinearMap.id 𝕜 E) := by
  intro x _ hdiff
  have h2 : (fun n ↦ (2 : 𝕜) • x n) =
      fun n ↦ x n - (-_root_.ContinuousLinearMap.id 𝕜 E) (x n) := by
    ext n; simp [two_smul]
  have hlim : Tendsto (fun n ↦ ((2 : 𝕜)⁻¹ : 𝕜) • ((2 : 𝕜) • x n)) atTop
      (𝓝 (((2 : 𝕜)⁻¹ : 𝕜) • 0)) :=
    tendsto_const_nhds.smul (h2 ▸ hdiff)
  simpa [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0)] using hlim

/-- For any normed space `E` over `ℝ` or `ℂ`, `-Id_E` is weakly demi Dunford–Pettis. -/
@[simp]
theorem isWeaklyDemiDunfordPettis_neg_id :
    IsWeaklyDemiDunfordPettis (-_root_.ContinuousLinearMap.id 𝕜 E) :=
  IsDemiDunfordPettis.isWeaklyDemiDunfordPettis (isDemiDunfordPettis_neg_id (𝕜 := 𝕜) (E := E))

/-- `Id_E` is weakly demi Dunford–Pettis if and only if `E` has the Dunford–Pettis property. -/
theorem isWeaklyDemiDunfordPettis_id_iff :
    IsWeaklyDemiDunfordPettis (_root_.ContinuousLinearMap.id 𝕜 E) ↔
      TauCeti.HasDunfordPettisProperty 𝕜 E := by
  rw [TauCeti.hasDunfordPettisProperty_iff]
  refine ⟨fun hid x f hx hf ↦ hid hx hf (by simp), fun hdpp x f hx hf _ ↦ hdpp hx hf⟩

/-- **Characterization of the Dunford–Pettis property**: for any normed space `E` over `ℝ` or `ℂ`,
the following are equivalent:
(a) every bounded endomorphism `T : E →L[𝕜] E` is weakly Dunford–Pettis;
(b) every bounded endomorphism `T : E →L[𝕜] E` is weakly demi Dunford–Pettis;
(c) `ContinuousLinearMap.id 𝕜 E` is weakly demi Dunford–Pettis;
(d) `E` has the Dunford–Pettis property. -/
theorem isWeaklyDemiDunfordPettis_tfae :
    List.TFAE
      [ ∀ T : E →L[𝕜] E, IsWeaklyDunfordPettis T,
        ∀ T : E →L[𝕜] E, IsWeaklyDemiDunfordPettis T,
        IsWeaklyDemiDunfordPettis (_root_.ContinuousLinearMap.id 𝕜 E),
        TauCeti.HasDunfordPettisProperty 𝕜 E ] := by
  tfae_have 1 → 2 := fun h T ↦ IsWeaklyDunfordPettis.isWeaklyDemiDunfordPettis (h T)
  tfae_have 2 → 3 := fun h ↦ h (_root_.ContinuousLinearMap.id 𝕜 E)
  tfae_have 3 → 4 := isWeaklyDemiDunfordPettis_id_iff.1
  tfae_have 4 → 1 := by
    intro hdpp T x f hx hf
    rw [← map_zero (toWeakSpace 𝕜 (StrongDual 𝕜 E))] at hf
    have hTf : Tendsto
        (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E)
          ((_root_.ContinuousLinearMap.precomp 𝕜 T) (f n)))
        atTop (𝓝 0) :=
      tendsto_toWeakSpace_zero_comp_clm
        (_root_.ContinuousLinearMap.precomp 𝕜 T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) hf
    simpa [_root_.ContinuousLinearMap.precomp_apply] using hdpp.tendsto_apply hx hTf
  tfae_finish

/-- On a reflexive normed space, every weakly demi Dunford–Pettis operator is demi
Dunford–Pettis. -/
theorem IsWeaklyDemiDunfordPettis.isDemiDunfordPettis_of_reflexive
    (hE : Surjective (_root_.NormedSpace.inclusionInDoubleDual 𝕜 E)) {T : E →L[𝕜] E}
    (hT : IsWeaklyDemiDunfordPettis T) : IsDemiDunfordPettis T := by
  intro x hx hdiff
  by_contra hnot
  obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hnot
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hs
  have hlarge : ∃ᶠ n in atTop, ε ≤ ‖x n‖ := hfreq.mono fun n hn ↦ by
    by_contra hlt
    exact hn (hball (by simpa using hlt))
  obtain ⟨φ, hφ, hφ_norm⟩ := extraction_of_frequently_atTop hlarge
  choose f hf_norm hfx using fun n ↦ exists_dual_vector'' 𝕜 (x (φ n))
  have hdual_ref : Surjective (_root_.NormedSpace.inclusionInDoubleDual 𝕜 (StrongDual 𝕜 E)) :=
    TauCeti.surjective_inclusionInDoubleDual_strongDual hE
  have hcompact : IsCompact
      (toWeakSpace 𝕜 (StrongDual 𝕜 E) '' closedBall (0 : StrongDual 𝕜 E) 1) :=
    TauCeti.surjective_inclusionInDoubleDual_iff_isCompact_toWeakSpace_closedBall.1 hdual_ref
  obtain ⟨-, ⟨g, -, rfl⟩, ψ, hψ, hlim⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcompact
    (x := fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E) (f n))
    fun n ↦ mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hf_norm n))
  have hsub2 : Tendsto (φ ∘ ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hx_sub : Tendsto (fun n ↦ toWeakSpace 𝕜 E (x (φ (ψ n)))) atTop
      (𝓝 (toWeakSpace 𝕜 E 0)) := by
    rw [map_zero]
    exact hx.comp hsub2
  have hdiff_sub : Tendsto (fun n ↦ x (φ (ψ n)) - T (x (φ (ψ n)))) atTop (𝓝 (0 - T 0)) := by
    rw [map_zero, sub_zero]
    exact hdiff.comp hsub2
  have hpair := IsWeaklyDemiDunfordPettis.tendsto_of_tendsto hT hx_sub hlim hdiff_sub
  simp only [map_zero] at hpair
  have hnorm_lim : Tendsto (fun n ↦ ‖x (φ (ψ n))‖) atTop (𝓝 0) := by
    have hnorm := hpair.norm
    simpa [hfx, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] using hnorm
  obtain ⟨n, hn⟩ := (hnorm_lim.eventually (gt_mem_nhds hε)).exists
  exact (hφ_norm (ψ n)).not_gt hn

/-- On a reflexive normed space, `IsWeaklyDemiDunfordPettis` and `IsDemiDunfordPettis` coincide. -/
theorem isWeaklyDemiDunfordPettis_iff_isDemiDunfordPettis_of_reflexive
    (hE : Surjective (_root_.NormedSpace.inclusionInDoubleDual 𝕜 E)) {T : E →L[𝕜] E} :
    IsWeaklyDemiDunfordPettis T ↔ IsDemiDunfordPettis T :=
  ⟨IsWeaklyDemiDunfordPettis.isDemiDunfordPettis_of_reflexive hE,
    IsDemiDunfordPettis.isWeaklyDemiDunfordPettis⟩

/-- Adding a Dunford–Pettis operator preserves `IsWeaklyDemiDunfordPettis`. -/
theorem IsWeaklyDemiDunfordPettis.add_isDunfordPettis {T S : E →L[𝕜] E}
    (hT : IsWeaklyDemiDunfordPettis T) (hS : _root_.ContinuousLinearMap.IsDunfordPettis S) :
    IsWeaklyDemiDunfordPettis (T + S) := by
  intro x f hx hf hdiff
  have hSx := _root_.ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero.1 hS hx
  have hTdiff : Tendsto (fun n ↦ x n - T (x n)) atTop (𝓝 0) := by
    have heq : (fun n ↦ x n - T (x n)) = fun n ↦ (x n - (T + S) (x n)) + S (x n) := by
      ext n; simp; abel
    rw [heq]
    simpa using hdiff.add hSx
  exact hT hx hf hTdiff

/-- Subtracting a Dunford–Pettis operator preserves `IsWeaklyDemiDunfordPettis`. -/
theorem IsWeaklyDemiDunfordPettis.sub_isDunfordPettis {T S : E →L[𝕜] E}
    (hT : IsWeaklyDemiDunfordPettis T) (hS : _root_.ContinuousLinearMap.IsDunfordPettis S) :
    IsWeaklyDemiDunfordPettis (T - S) := by
  simpa [sub_eq_add_neg] using IsWeaklyDemiDunfordPettis.add_isDunfordPettis hT hS.neg

end InclusionsAndPerturbations

section BlockMatricesAndPowers

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Block operator matrix theorem** on `E × F`: if `T₁ : E →L[𝕜] E` and `T₄ : F →L[𝕜] F` are
weakly demi Dunford–Pettis and `T₂ : F →L[𝕜] E`, `T₃ : E →L[𝕜] F` are Dunford–Pettis, then the
block operator `(x, y) ↦ (T₁ x + T₂ y, T₃ x + T₄ y)` is weakly demi Dunford–Pettis. -/
theorem prodMap_isWeaklyDemiDunfordPettis
    {T₁ : E →L[𝕜] E} {T₂ : F →L[𝕜] E} {T₃ : E →L[𝕜] F} {T₄ : F →L[𝕜] F}
    (hT₁ : IsWeaklyDemiDunfordPettis T₁)
    (hT₂ : _root_.ContinuousLinearMap.IsDunfordPettis T₂)
    (hT₃ : _root_.ContinuousLinearMap.IsDunfordPettis T₃)
    (hT₄ : IsWeaklyDemiDunfordPettis T₄) :
    IsWeaklyDemiDunfordPettis ((T₁.coprod T₂).prod (T₃.coprod T₄)) := by
  intro z h hz hh hdiff
  have hx : Tendsto (fun n ↦ toWeakSpace 𝕜 E (z n).1) atTop (𝓝 0) :=
    tendsto_toWeakSpace_zero_comp_clm (_root_.ContinuousLinearMap.fst 𝕜 E F) hz
  have hy : Tendsto (fun n ↦ toWeakSpace 𝕜 F (z n).2) atTop (𝓝 0) :=
    tendsto_toWeakSpace_zero_comp_clm (_root_.ContinuousLinearMap.snd 𝕜 E F) hz
  have hf : Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E)
      ((_root_.ContinuousLinearMap.precomp 𝕜 (_root_.ContinuousLinearMap.inl 𝕜 E F)) (h n)))
      atTop (𝓝 0) :=
    tendsto_toWeakSpace_zero_comp_clm
      (_root_.ContinuousLinearMap.precomp 𝕜 (_root_.ContinuousLinearMap.inl 𝕜 E F) :
        StrongDual 𝕜 (E × F) →L[𝕜] StrongDual 𝕜 E) hh
  have hg : Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 F)
      ((_root_.ContinuousLinearMap.precomp 𝕜 (_root_.ContinuousLinearMap.inr 𝕜 E F)) (h n)))
      atTop (𝓝 0) :=
    tendsto_toWeakSpace_zero_comp_clm
      (_root_.ContinuousLinearMap.precomp 𝕜 (_root_.ContinuousLinearMap.inr 𝕜 E F) :
        StrongDual 𝕜 (E × F) →L[𝕜] StrongDual 𝕜 F) hh
  have hdiff1 : Tendsto (fun n ↦ (z n).1 - T₁ (z n).1 - T₂ (z n).2) atTop (𝓝 0) := by
    have hc := (continuous_fst.tendsto (0 : E × F)).comp hdiff
    simpa [Function.comp_def, sub_sub] using hc
  have hdiff2 : Tendsto (fun n ↦ (z n).2 - T₃ (z n).1 - T₄ (z n).2) atTop (𝓝 0) := by
    have hc := (continuous_snd.tendsto (0 : E × F)).comp hdiff
    simpa [Function.comp_def, sub_sub] using hc
  have hT₂y := _root_.ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero.1 hT₂ hy
  have hT₃x := _root_.ContinuousLinearMap.isDunfordPettis_iff_tendsto_zero.1 hT₃ hx
  have hx1 : Tendsto (fun n ↦ (z n).1 - T₁ (z n).1) atTop (𝓝 0) := by
    have heq : (fun n ↦ (z n).1 - T₁ (z n).1) =
        fun n ↦ ((z n).1 - T₁ (z n).1 - T₂ (z n).2) + T₂ (z n).2 := by
      ext n; abel
    rw [heq]
    simpa using hdiff1.add hT₂y
  have hy2 : Tendsto (fun n ↦ (z n).2 - T₄ (z n).2) atTop (𝓝 0) := by
    have heq : (fun n ↦ (z n).2 - T₄ (z n).2) =
        fun n ↦ ((z n).2 - T₃ (z n).1 - T₄ (z n).2) + T₃ (z n).1 := by
      ext n; abel
    rw [heq]
    simpa using hdiff2.add hT₃x
  have hpair1 := hT₁ hx hf hx1
  have hpair2 := hT₄ hy hg hy2
  have hsplit : (fun n ↦ h n (z n)) =
      fun n ↦ (_root_.ContinuousLinearMap.precomp 𝕜 (_root_.ContinuousLinearMap.inl 𝕜 E F))
          (h n) (z n).1 +
        (_root_.ContinuousLinearMap.precomp 𝕜 (_root_.ContinuousLinearMap.inr 𝕜 E F))
          (h n) (z n).2 := by
    ext n
    change h n (z n) = h n ((z n).1, 0) + h n (0, (z n).2)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit]
  simpa using hpair1.add hpair2

/-- Block operator matrix variant where `F` has the Schur property: `T₁` being weakly demi
Dunford–Pettis suffices for any bounded operators `T₂`, `T₃`, `T₄`. -/
theorem prodMap_isWeaklyDemiDunfordPettis_of_hasSchurProperty
    (hF : PaperLib.NormedSpace.HasSchurProperty 𝕜 F)
    {T₁ : E →L[𝕜] E} (T₂ : F →L[𝕜] E) (T₃ : E →L[𝕜] F) (T₄ : F →L[𝕜] F)
    (hT₁ : IsWeaklyDemiDunfordPettis T₁) :
    IsWeaklyDemiDunfordPettis ((T₁.coprod T₂).prod (T₃.coprod T₄)) := by
  intro z h hz hh hdiff
  have hx : Tendsto (fun n ↦ toWeakSpace 𝕜 E (z n).1) atTop (𝓝 0) :=
    tendsto_toWeakSpace_zero_comp_clm (_root_.ContinuousLinearMap.fst 𝕜 E F) hz
  have hy : Tendsto (fun n ↦ toWeakSpace 𝕜 F (z n).2) atTop (𝓝 0) :=
    tendsto_toWeakSpace_zero_comp_clm (_root_.ContinuousLinearMap.snd 𝕜 E F) hz
  have hf : Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 E)
      ((_root_.ContinuousLinearMap.precomp 𝕜 (_root_.ContinuousLinearMap.inl 𝕜 E F)) (h n)))
      atTop (𝓝 0) :=
    tendsto_toWeakSpace_zero_comp_clm
      (_root_.ContinuousLinearMap.precomp 𝕜 (_root_.ContinuousLinearMap.inl 𝕜 E F) :
        StrongDual 𝕜 (E × F) →L[𝕜] StrongDual 𝕜 E) hh
  have hdiff1 : Tendsto (fun n ↦ (z n).1 - T₁ (z n).1 - T₂ (z n).2) atTop (𝓝 0) := by
    have hc := (continuous_fst.tendsto (0 : E × F)).comp hdiff
    simpa [Function.comp_def, sub_sub] using hc
  have hy_norm : Tendsto (fun n ↦ (z n).2) atTop (𝓝 0) := hF.tendsto_zero hy
  have hT₂y : Tendsto (fun n ↦ T₂ (z n).2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (T₂.continuous.tendsto 0).comp hy_norm
  have hx1 : Tendsto (fun n ↦ (z n).1 - T₁ (z n).1) atTop (𝓝 0) := by
    have heq : (fun n ↦ (z n).1 - T₁ (z n).1) =
        fun n ↦ ((z n).1 - T₁ (z n).1 - T₂ (z n).2) + T₂ (z n).2 := by
      ext n; abel
    rw [heq]
    simpa using hdiff1.add hT₂y
  have hpair1 := hT₁ hx hf hx1
  rw [← map_zero (toWeakSpace 𝕜 (StrongDual 𝕜 (E × F)))] at hh
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hh.isBounded_range_of_toWeakSpace
  have hpair2 : Tendsto (fun n ↦ h n ((0 : E), (z n).2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.1 hy_norm).const_mul C)
    calc ‖h n ((0 : E), (z n).2)‖
        ≤ ‖h n‖ * ‖((0 : E), (z n).2)‖ := (h n).le_opNorm _
      _ = ‖h n‖ * ‖(z n).2‖ := by rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
      _ ≤ C * ‖(z n).2‖ := mul_le_mul_of_nonneg_right (hC _ ⟨n, rfl⟩) (norm_nonneg _)
  have hsplit : (fun n ↦ h n (z n)) =
      fun n ↦ (_root_.ContinuousLinearMap.precomp 𝕜 (_root_.ContinuousLinearMap.inl 𝕜 E F))
          (h n) (z n).1 + h n (0, (z n).2) := by
    ext n
    change h n (z n) = h n ((z n).1, 0) + h n (0, (z n).2)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit]
  simpa using hpair1.add hpair2

private lemma id_sub_pow_eq (T : E →L[𝕜] E) (m : ℕ) (x : E) :
    (∑ i ∈ Finset.range m, (T ^ i) (x - T x)) = x - (T ^ m) x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ, map_sub]
    change x - (T ^ m) x + ((T ^ m) x - (T ^ m) (T x)) = x - (T ^ m) (T x)
    abel

/-- If `T ^ m` is weakly demi Dunford–Pettis for some `m : ℕ`, then `T` is weakly demi
Dunford–Pettis. -/
theorem IsWeaklyDemiDunfordPettis.of_pow {T : E →L[𝕜] E} {m : ℕ}
    (hTm : IsWeaklyDemiDunfordPettis (T ^ m)) : IsWeaklyDemiDunfordPettis T := by
  intro x f hx hf hdiff
  let P : E →L[𝕜] E := ∑ i ∈ Finset.range m, T ^ i
  have hP : Tendsto (fun n ↦ P (x n - T (x n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using (P.continuous.tendsto 0).comp hdiff
  have heq : (fun n ↦ x n - (T ^ m) (x n)) = fun n ↦ P (x n - T (x n)) := by
    ext n
    simp only [P, FunLike.coe_sum, Finset.sum_apply, id_sub_pow_eq]
  exact hTm hx hf (heq ▸ hP)

/-- If `-T ^ m` is weakly demi Dunford–Pettis for an odd natural number `m`, then `-T` is weakly
demi Dunford–Pettis. -/
theorem IsWeaklyDemiDunfordPettis.neg_of_neg_pow {T : E →L[𝕜] E} {m : ℕ} (hm : Odd m)
    (hTm : IsWeaklyDemiDunfordPettis (-(T ^ m))) : IsWeaklyDemiDunfordPettis (-T) := by
  have hpow : (-T) ^ m = -(T ^ m) := by
    obtain ⟨k, rfl⟩ := hm
    simp [pow_add, pow_mul]
  exact IsWeaklyDemiDunfordPettis.of_pow (hpow ▸ hTm)

private lemma sub_neg_self_sq_apply (T : E →L[𝕜] E) (x : E) :
    (x - T x) - (-T) (x - T x) = x - (T ^ 2) x := by
  simp only [sq, FunLike.coe_neg, Pi.neg_apply, sub_neg_eq_add, map_sub]
  change x - T x - (-T x + T (T x)) = x - T (T x)
  abel

/-- If `T` is weakly demi Dunford–Pettis and `-T` is demi Dunford–Pettis, then `T ^ 2` is weakly
demi Dunford–Pettis. -/
theorem IsWeaklyDemiDunfordPettis.pow_two_of_neg_isDemiDunfordPettis {T : E →L[𝕜] E}
    (hT : IsWeaklyDemiDunfordPettis T) (hnegT : IsDemiDunfordPettis (-T)) :
    IsWeaklyDemiDunfordPettis (T ^ 2) := by
  intro x f hx hf hdiff
  let z : ℕ → E := fun n ↦ x n - T (x n)
  have hz_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 E (z n)) atTop (𝓝 0) := by
    simpa [z] using tendsto_toWeakSpace_zero_comp_clm
      (_root_.ContinuousLinearMap.id 𝕜 E - T) hx
  have hz_diff : Tendsto (fun n ↦ z n - (-T) (z n)) atTop (𝓝 0) := by
    simpa only [z, sub_neg_self_sq_apply] using hdiff
  exact hT hx hf (hnegT hz_weak hz_diff)

/-- If `T` is weakly Dunford–Pettis and `-T` is weakly demi Dunford–Pettis, then `T ^ 2` is weakly
demi Dunford–Pettis. -/
theorem IsWeaklyDemiDunfordPettis.pow_two_of_isWeaklyDunfordPettis {T : E →L[𝕜] E}
    (hT : IsWeaklyDunfordPettis T) (hnegT : IsWeaklyDemiDunfordPettis (-T)) :
    IsWeaklyDemiDunfordPettis (T ^ 2) := by
  intro x f hx hf hdiff
  let z : ℕ → E := fun n ↦ x n - T (x n)
  have hz_weak : Tendsto (fun n ↦ toWeakSpace 𝕜 E (z n)) atTop (𝓝 0) := by
    simpa [z] using tendsto_toWeakSpace_zero_comp_clm
      (_root_.ContinuousLinearMap.id 𝕜 E - T) hx
  have hz_diff : Tendsto (fun n ↦ z n - (-T) (z n)) atTop (𝓝 0) := by
    simpa only [z, sub_neg_self_sq_apply] using hdiff
  have hf_z : Tendsto (fun n ↦ f n (z n)) atTop (𝓝 0) := hnegT hz_weak hf hz_diff
  have hf_Tx : Tendsto (fun n ↦ f n (T (x n))) atTop (𝓝 0) := hT hx hf
  have heq : (fun n ↦ f n (x n)) = fun n ↦ f n (z n) + f n (T (x n)) := by
    ext n; simp [z, map_sub]
  rw [heq]
  simpa using hf_z.add hf_Tx

end BlockMatricesAndPowers

end ContinuousLinearMap

namespace lp

section WeaklyDunfordPettisWitnesses

variable {𝕜 : Type*} [RCLike 𝕜]

/-- On `ℓ²`, the identity operator `Id_{ℓ²}` is not weakly Dunford–Pettis. -/
theorem not_isWeaklyDunfordPettis_id_two :
    ¬ PaperLib.ContinuousLinearMap.IsWeaklyDunfordPettis
      (_root_.ContinuousLinearMap.id 𝕜 (_root_.lp (fun _ : ℕ ↦ 𝕜) 2)) := by
  intro hwdp
  obtain ⟨x, f, hx, hf, hone⟩ := exists_weak_null_pair_two (𝕜 := 𝕜)
  have hpair := hwdp hx hf
  simp only [_root_.ContinuousLinearMap.id_apply, hone] at hpair
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hpair)

/-- On `ℓ²`, `-Id_{ℓ²}` is not weakly Dunford–Pettis. -/
theorem not_isWeaklyDunfordPettis_neg_id_two :
    ¬ PaperLib.ContinuousLinearMap.IsWeaklyDunfordPettis
      (-_root_.ContinuousLinearMap.id 𝕜 (_root_.lp (fun _ : ℕ ↦ 𝕜) 2)) := by
  intro hwdp
  obtain ⟨x, f, hx, hf, hone⟩ := exists_weak_null_pair_two (𝕜 := 𝕜)
  have hpair := hwdp hx hf
  simp only [neg_apply, _root_.ContinuousLinearMap.id_apply,
    map_neg, hone] at hpair
  exact (neg_ne_zero.mpr one_ne_zero) (tendsto_nhds_unique tendsto_const_nhds hpair)

end WeaklyDunfordPettisWitnesses

end lp

namespace ContinuousLinearEquiv

private lemma isWeaklyDemiDunfordPettis_conj_mp {𝕜 A B : Type*} [RCLike 𝕜]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    (φ : A ≃L[𝕜] B) (U : A →L[𝕜] A)
    (hU : PaperLib.ContinuousLinearMap.IsWeaklyDemiDunfordPettis U) :
    PaperLib.ContinuousLinearMap.IsWeaklyDemiDunfordPettis
      ((φ : A →L[𝕜] B).comp (U.comp (φ.symm : B →L[𝕜] A))) := by
  intro y g hy hg hdiff
  have hx : Tendsto (fun n ↦ toWeakSpace 𝕜 A (φ.symm (y n))) atTop (𝓝 0) :=
    tendsto_toWeakSpace_zero_comp_clm (φ.symm : B →L[𝕜] A) hy
  have hf : Tendsto (fun n ↦ toWeakSpace 𝕜 (StrongDual 𝕜 A)
      ((_root_.ContinuousLinearMap.precomp 𝕜 (φ : A →L[𝕜] B)) (g n))) atTop (𝓝 0) :=
    tendsto_toWeakSpace_zero_comp_clm
      (_root_.ContinuousLinearMap.precomp 𝕜 (φ : A →L[𝕜] B) :
        StrongDual 𝕜 B →L[𝕜] StrongDual 𝕜 A) hg
  have hUdiff : Tendsto (fun n ↦ φ.symm (y n) - U (φ.symm (y n))) atTop (𝓝 0) := by
    have heq : (fun n ↦ φ.symm (y n) - U (φ.symm (y n))) =
        fun n ↦ φ.symm (y n - ((φ : A →L[𝕜] B).comp (U.comp (φ.symm : B →L[𝕜] A))) (y n)) := by
      ext n; simp [map_sub]
    rw [heq]
    simpa only [Function.comp_def, map_zero] using (φ.symm.continuous.tendsto 0).comp hdiff
  have hpair := hU hx hf hUdiff
  simpa [_root_.ContinuousLinearMap.precomp_apply] using hpair

/-- Conjugation by a continuous linear equivalence preserves `IsWeaklyDemiDunfordPettis`. -/
theorem isWeaklyDemiDunfordPettis_conj {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) :
    PaperLib.ContinuousLinearMap.IsWeaklyDemiDunfordPettis
        ((e : E →L[𝕜] F).comp (T.comp (e.symm : F →L[𝕜] E))) ↔
      PaperLib.ContinuousLinearMap.IsWeaklyDemiDunfordPettis T := by
  refine ⟨fun hS ↦ ?_, isWeaklyDemiDunfordPettis_conj_mp e T⟩
  let S : F →L[𝕜] F := (e : E →L[𝕜] F).comp (T.comp (e.symm : F →L[𝕜] E))
  have hT_eq : T = (e.symm : F →L[𝕜] E).comp (S.comp (e : E →L[𝕜] F)) := by
    ext x; simp [S]
  rw [hT_eq]
  exact isWeaklyDemiDunfordPettis_conj_mp e.symm S hS

end ContinuousLinearEquiv

end PaperLib

end
