module

public import PaperLib.Probability.CentralLimitTheorem.LeonovShiryaev
public import PaperLib.Statistics.TimeSeries.BeveridgeNelson
public import PaperLib.Statistics.TimeSeries.FourierGrid
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Order.Partition.Finpartition

/-!
# Higher-Order Stationarity, Polyspectral Densities, and Two-Sided Linear Processes

Higher-order moment/cumulant stationarity, polyspectral densities, Brillinger–Rosenblatt DFT
cumulant asymptotics, and two-sided linear process factorization, under standard Lean axioms.

## References

* Dhrubajyoti Ghosh, Tucker McElroy, Soumendra Lahiri, *Polyspectral Mean Estimation of General
  Nonlinear Processes*, arXiv:2410.15187 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Complex ComplexConjugate Filter Finset MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory Topology
namespace ProbabilityTheory
private lemma map_equiv_eq {α : Type*} {m : ℕ} {S : Finset α} (e : Fin m ≃ S) :
    (univ : Finset (Fin m)).map (e.toEmbedding.trans (Function.Embedding.subtype _)) = S := by
  ext u; simp only [Finset.mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
  exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).property, fun hu ↦ ⟨e.symm ⟨u, hu⟩, by simp⟩⟩
section HigherOrderStationarity
variable {Ω : Type*} [MeasurableSpace Ω] {r r₁ r₂ k : ℕ} {X : ℤ → Ω → ℝ} {μ : Measure Ω}
/-- Moment stationarity up to order `r`: each `X t ∈ L^r(μ)` and all joint moments of orders
`1 ≤ m ≤ r` are invariant under integer time shifts. -/
def IsMomentStationaryUpTo (r : ℕ) (X : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop := (∀ t : ℤ, MemLp (X t)
    (r : ℝ≥0∞) μ) ∧ ∀ (m : ℕ), 1 ≤ m → m ≤ r → ∀ (h : Fin m → ℤ) (t : ℤ), ∫ ω, (∏ j : Fin m, X (t
    + h j) ω) ∂μ = ∫ ω, (∏ j : Fin m, X (h j) ω) ∂μ

theorem isMomentStationaryUpTo_def (r : ℕ) (X : ℤ → Ω → ℝ) (μ : Measure Ω) : IsMomentStationaryUpTo
    r X μ = ((∀ t : ℤ, MemLp (X t) (r : ℝ≥0∞) μ) ∧ ∀ (m : ℕ), 1 ≤ m → m ≤ r → ∀ (h : Fin m → ℤ) (t
    : ℤ), ∫ ω, (∏ j, X (t + h j) ω) ∂μ = ∫ ω, (∏ j, X (h j) ω) ∂μ) := rfl

theorem isMomentStationaryUpTo_iff : IsMomentStationaryUpTo r X μ ↔ (∀ t : ℤ, MemLp
    (X t) (r : ℝ≥0∞) μ) ∧ ∀ (m : ℕ), 1 ≤ m → m ≤ r → ∀ (h : Fin m → ℤ) (t : ℤ), ∫ ω, (∏ j, X (t + h
    j) ω) ∂μ = ∫ ω, (∏ j, X (h j) ω) ∂μ := Iff.rfl

theorem IsMomentStationaryUpTo.memLp (hX : IsMomentStationaryUpTo r X μ) (t : ℤ) : MemLp (X t) (r
    : ℝ≥0∞) μ := hX.1 t

theorem IsMomentStationaryUpTo.integral_prod_shift (hX : IsMomentStationaryUpTo r X μ) {m : ℕ}
    (hm1 : 1 ≤ m) (hmr : m ≤ r) (h : Fin m → ℤ) (t : ℤ) : ∫ ω, (∏ j, X (t + h j) ω) ∂μ = ∫ ω, (∏
    j, X (h j) ω) ∂μ := hX.2 m hm1 hmr h t

theorem IsMomentStationaryUpTo.integral_eq (hX : IsMomentStationaryUpTo r X μ) (hr : 1 ≤ r)
    (t : ℤ) : ∫ ω, X t ω ∂μ = ∫ ω, X 0 ω ∂μ := by
  simpa using hX.integral_prod_shift le_rfl hr (fun _ : Fin 1 ↦ 0) t

theorem IsMomentStationaryUpTo.mono [IsFiniteMeasure μ] (hX : IsMomentStationaryUpTo r₂ X μ)
    (hr : r₁ ≤ r₂) : IsMomentStationaryUpTo r₁ X μ := ⟨fun t ↦ (hX.memLp t).mono_exponent
    (Nat.cast_le.mpr hr), fun m hm1 hmr₁ ↦ hX.2 m hm1 (hmr₁.trans hr)⟩

/-- Cumulant stationarity up to order `r`: each `X t ∈ L^r(μ)` and all joint cumulants of orders
`1 ≤ m ≤ r` are invariant under integer time shifts. -/
def IsCumulantStationaryUpTo (r : ℕ) (X : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop := (∀ t : ℤ, MemLp
    (X t) (r : ℝ≥0∞) μ) ∧ ∀ (m : ℕ), 1 ≤ m → m ≤ r → ∀ (h : Fin m → ℤ) (t : ℤ), jointCumulant univ
    (fun j : Fin m ↦ X (t + h j)) μ = jointCumulant univ (fun j ↦ X (h j)) μ

theorem isCumulantStationaryUpTo_iff : IsCumulantStationaryUpTo r X μ ↔ (∀ t : ℤ,
    MemLp (X t) (r : ℝ≥0∞) μ) ∧ ∀ (m : ℕ), 1 ≤ m → m ≤ r → ∀ (h : Fin m → ℤ) (t : ℤ), jointCumulant
    univ (fun j ↦ X (t + h j)) μ = jointCumulant univ (fun j ↦ X (h j)) μ := Iff.rfl

private lemma jointCumulant_eq_univ {ι : Type*} [DecidableEq ι] (B : Finset ι) (f : ι → Ω → ℝ)
    (μ : Measure Ω) : jointCumulant B f μ = jointCumulant univ (fun i : Fin B.card ↦ f
    (B.equivFin.symm i).val) μ := by
  conv_lhs => rw [jointCumulant_def, ← map_equiv_eq B.equivFin.symm, setCumulant_map]
  rw [jointCumulant_def]
  exact setCumulant_congr fun _ _ _ ↦ by simp only [jointMomentSetFun_def, prod_map]; rfl

/-- Partition-lattice Möbius inversion identifies `IsMomentStationaryUpTo` with
`IsCumulantStationaryUpTo` at every order `r`. -/
theorem isMomentStationaryUpTo_iff_isCumulantStationaryUpTo : IsMomentStationaryUpTo r X μ ↔
    IsCumulantStationaryUpTo r X μ := by
  refine ⟨fun ⟨hLp, hmom⟩ ↦ ⟨hLp, fun m _ hmr h t ↦ ?_⟩, fun ⟨hLp, hcum⟩ ↦ ⟨hLp, fun m hm1 hmr h
    t ↦ ?_⟩⟩
  · simp only [jointCumulant_eq_sum_finpartition]
    refine sum_congr rfl fun P _ ↦ congrArg _ <| prod_congr rfl fun B hB ↦ ?_
    have hrew (g : Fin m → Ω → ℝ) : ∫ ω, (∏ i ∈ B, g i ω) ∂μ = ∫ ω, (∏ i, g (B.equivFin.symm
        i).val ω) ∂μ := by conv_lhs => rw [← map_equiv_eq B.equivFin.symm]; simp
    rw [hrew, hrew]; exact hmom B.card (one_le_card.mpr (P.nonempty_of_mem_parts hB))
      ((card_le_univ B).trans (by simpa using hmr)) (fun i ↦ h (B.equivFin.symm i).val) t
  · have hm (g : Fin m → Ω → ℝ) : ∫ ω, (∏ j, g j ω) ∂μ = ∑ P : Finpartition (univ : Finset
        (Fin m)), ∏ B ∈ P.parts, jointCumulant univ (fun i : Fin B.card ↦ g
        (B.equivFin.symm i).val) μ := by
      have h := eq_sum_finpartition_prod_setCumulant (⟨⟨0, hm1⟩, mem_univ _⟩ :
        (univ : Finset (Fin m)).Nonempty) (jointMomentSetFun g μ)
      rw [jointMomentSetFun_def] at h; rw [h]; refine sum_congr rfl fun P _ ↦ prod_congr rfl
        fun B _ ↦ by rw [← jointCumulant_def, jointCumulant_eq_univ B]
    rw [hm, hm]; exact sum_congr rfl fun P _ ↦ prod_congr rfl fun B hB ↦ hcum B.card
      (one_le_card.mpr (P.nonempty_of_mem_parts hB)) ((card_le_univ B).trans (by simpa using hmr))
      (fun i ↦ h (B.equivFin.symm i).val) t

/-- Order-`2` moment stationarity on a probability space is equivalent to `IsWeaklyStationary`. -/
theorem isMomentStationaryUpTo_two_iff_isWeaklyStationary [IsProbabilityMeasure μ] :
    IsMomentStationaryUpTo 2 X μ ↔ IsWeaklyStationary X μ := by
  rw [isMomentStationaryUpTo_iff_isCumulantStationaryUpTo]
  have u2 : (univ : Finset (Fin 2)) = {0, 1} := by decide
  refine ⟨fun ⟨hLp, hcum⟩ ↦ ⟨fun t ↦ by simpa using hLp t, fun t ↦ by
      simpa using hcum 1 le_rfl (by omega) (fun _ ↦ 0) t, fun t s ↦ ?_⟩, fun hW ↦ ⟨fun t ↦ by
      simpa using hW.memLp t, fun m hm1 hm2 h t ↦ ?_⟩⟩
  · have hp := hcum 2 (by omega) le_rfl ![t - s, 0] s
    rw [u2, jointCumulant_pair (by decide), jointCumulant_pair (by decide)] at hp
    rw [covariance_eq_sub (by simpa using hLp t) (by simpa using hLp s),
      covariance_eq_sub (by simpa using hLp (t - s)) (by simpa using hLp 0)]
    simpa [Pi.mul_apply] using hp
  · rcases (by omega : m = 1 ∨ m = 2) with rfl | rfl
    · simpa [show (univ : Finset (Fin 1)) = {0} from rfl, jointCumulant_singleton] using
        (hW.integral_eq (t + h 0)).trans (hW.integral_eq (h 0)).symm
    · have hc1 := covariance_eq_sub (hW.memLp (t + h 0)) (hW.memLp (t + h 1))
      have hc2 := covariance_eq_sub (hW.memLp (h 0)) (hW.memLp (h 1))
      simp only [Pi.mul_apply] at hc1 hc2; rw [u2, jointCumulant_pair (by decide),
        jointCumulant_pair (by decide), ← hc1, ← hc2, hW.cov_eq (t + h 0) (t + h 1),
        hW.cov_eq (h 0) (h 1), add_sub_add_left_eq_sub]

/-- Reindexing invariance of `jointCumulant` under a bijection `e : ι' ≃ ι`. -/
theorem jointCumulant_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (e : ι' ≃ ι) (f : ι → Ω → ℝ) (μ : Measure Ω) : jointCumulant univ (fun i ↦ f (e i)) μ =
    jointCumulant univ f μ := ofReal_injective <| by
  simpa only [← complexJointCumulant_ofReal_eq_jointCumulant] using
    complexJointCumulant_equiv e (fun i ω ↦ (f i ω : ℂ)) μ

/-- The `(k + 1)`-th order lag-indexed autocumulant `γ_k(h) = Cum(X_0, X_{h_1}, ..., X_{h_k})`. -/
noncomputable def autocumulant (X : ℤ → Ω → ℝ) (μ : Measure Ω) (h : Fin k → ℤ) : ℝ := jointCumulant
    univ (fun j : Fin (k + 1) ↦ X ((Fin.cons 0 h : Fin (k + 1) → ℤ) j)) μ

theorem autocumulant_def (X : ℤ → Ω → ℝ) (μ : Measure Ω) (h : Fin k → ℤ) : autocumulant X μ h =
    jointCumulant univ (fun j : Fin (k + 1) ↦ X ((Fin.cons 0 h : Fin (k + 1) → ℤ) j)) μ := rfl

@[simp, grind =] theorem autocumulant_zero (X : ℤ → Ω → ℝ) (μ : Measure Ω) (h : Fin 0 → ℤ) :
    autocumulant X μ h = ∫ ω, X 0 ω ∂μ := by rw [autocumulant_def,
  show (univ : Finset (Fin 1)) = {0} from rfl, jointCumulant_singleton, Fin.cons_zero]

/-- At `k = 1` on a probability space, `autocumulant` agrees with `autocovariance`. -/
theorem autocumulant_one_eq_autocovariance [IsProbabilityMeasure μ] (hX : ∀ t : ℤ, MemLp (X t) 2 μ)
    (h : Fin 1 → ℤ) : autocumulant X μ h = autocovariance X μ (h 0) := by
  rw [autocumulant_def, show (univ : Finset (Fin 2)) = {0, 1} by decide,
    jointCumulant_pair (by decide), Fin.cons_zero, Fin.cons_one, autocovariance_apply,
    covariance_eq_sub (hX (h 0)) (hX 0)]; simp only [Pi.mul_apply, mul_comm]

/-- Shift identity identifying `Cum(X_t, X_{t + h_1}, ..., X_{t + h_k})` with `autocumulant`. -/
theorem jointCumulant_shift_eq_autocumulant (hX : IsMomentStationaryUpTo (k + 1) X μ) (t : ℤ) (h :
    Fin k → ℤ) : jointCumulant univ (fun j : Fin (k + 1) ↦ X (t + (Fin.cons 0 h : Fin (k + 1) → ℤ)
    j)) μ = autocumulant X μ h := (isMomentStationaryUpTo_iff_isCumulantStationaryUpTo.mp hX).2
    (k + 1) (by omega) le_rfl (Fin.cons 0 h) t

/-- Difference-lag reduction `Cum(X_{u_0}, ..., X_{u_k}) = γ_k(u_1 - u_0, ..., u_k - u_0)`. -/
theorem jointCumulant_eq_autocumulant_sub (hX : IsMomentStationaryUpTo (k + 1) X μ) (u : Fin (k + 1)
    → ℤ) : jointCumulant univ (fun j : Fin (k + 1) ↦ X (u j)) μ = autocumulant X μ (fun i : Fin k ↦
    u i.succ - u 0) := by
  rw [show (fun j : Fin (k + 1) ↦ X (u j)) = fun j ↦ X (u 0 + (Fin.cons 0 (fun i : Fin k ↦
      u i.succ - u 0) : Fin (k + 1) → ℤ) j) from funext fun j ↦ funext fun _ ↦
        Fin.cases (by simp) (fun _ ↦ by simp) j, jointCumulant_shift_eq_autocumulant hX]

theorem complexJointCumulant_eq_autocumulant_sub_last (hX : IsMomentStationaryUpTo (k + 1) X μ)
    (u : Fin (k + 1) → ℤ) : complexJointCumulant univ (fun j : Fin (k + 1) ↦ fun ω ↦ (X (u j) ω :
    ℂ)) μ = (autocumulant X μ (fun i : Fin k ↦ u i.castSucc - u (Fin.last k)) : ℂ) := by
  let e : Fin (k + 1) ≃ Fin (k + 1) := ⟨Fin.cases (Fin.last k) Fin.castSucc,
    Fin.lastCases 0 Fin.succ, fun j ↦ Fin.cases (by simp) (fun _ ↦ by simp) j,
    fun j ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) j⟩
  rw [← complexJointCumulant_equiv e, complexJointCumulant_ofReal_eq_jointCumulant,
    jointCumulant_eq_autocumulant_sub hX]; rfl

/-- Permutation symmetry of `autocumulant` across its `k` lag arguments. -/
theorem autocumulant_perm (X : ℤ → Ω → ℝ) (μ : Measure Ω) (σ : Equiv.Perm (Fin k)) (h : Fin k → ℤ)
    : autocumulant X μ (h ∘ σ) = autocumulant X μ h := by
  let e : Equiv.Perm (Fin (k + 1)) := ⟨Fin.cases 0 (fun i ↦ (σ i).succ),
    Fin.cases 0 (fun i ↦ (σ.symm i).succ), fun j ↦ Fin.cases rfl (fun _ ↦ by simp) j,
    fun j ↦ Fin.cases rfl (fun _ ↦ by simp) j⟩
  rw [autocumulant_def, autocumulant_def, show (fun j : Fin (k + 1) ↦
    X ((Fin.cons 0 (h ∘ σ) : Fin (k + 1) → ℤ) j)) = fun j ↦
      X ((Fin.cons 0 h : Fin (k + 1) → ℤ) (e j)) from funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j]
  exact jointCumulant_equiv e (fun j ↦ X ((Fin.cons 0 h : Fin (k + 1) → ℤ) j)) μ

/-- Anchor-shift involution symmetry of `autocumulant` under `IsMomentStationaryUpTo (k + 1)`. -/
theorem autocumulant_anchor_shift (hX : IsMomentStationaryUpTo (k + 1) X μ) (m : Fin k) (h : Fin k →
    ℤ) : autocumulant X μ (Function.update (fun i ↦ h i - h m) m (-h m)) = autocumulant X μ h := by
  let u : Fin (k + 1) → ℤ := Fin.cons 0 h; let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 m.succ
  rw [show autocumulant X μ h = jointCumulant univ (fun j ↦ X (u (τ j))) μ from by
      rw [autocumulant_def]; exact (jointCumulant_equiv τ (fun j ↦ X (u j)) μ).symm,
    jointCumulant_eq_autocumulant_sub hX]; refine congrArg (autocumulant X μ) (funext fun i ↦ ?_)
  by_cases him : i = m; · subst him; simp [τ, u]
  · rw [Function.update_of_ne him, show u (τ 0) = h m by simp [τ, u],
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i)
        (fun hEq ↦ him (Fin.succ_injective _ hEq))]; rfl

/-- Brillinger's first-moment lag summability condition at order `k`. -/
def HasCumulantFirstMoment (k : ℕ) (X : ℤ → Ω → ℝ) (μ : Measure Ω) : Prop := ∀ j : Fin k, Summable
    fun h : Fin k → ℤ ↦ |(h j : ℝ) * autocumulant X μ h|

theorem hasCumulantFirstMoment_iff : HasCumulantFirstMoment k X μ ↔ ∀ j : Fin k, Summable
    fun h : Fin k → ℤ ↦ |(h j : ℝ) * autocumulant X μ h| := Iff.rfl

theorem summable_sum_abs_mul_autocumulant_of_hasCumulantFirstMoment (hh : HasCumulantFirstMoment k
    X μ) : Summable fun h : Fin k → ℤ ↦ (∑ j : Fin k, |(h j : ℝ)|) * |autocumulant X μ h| := by
  rw [show (fun h : Fin k → ℤ ↦ (∑ j, |(h j : ℝ)|) * |autocumulant X μ h|) = fun h ↦
    ∑ j, |(h j : ℝ) * autocumulant X μ h| from funext fun _ ↦ by rw [sum_mul]; simp_rw [abs_mul]]
  exact summable_sum fun j _ ↦ hh j

/-- First-moment lag summability implies absolute summability of `autocumulant X μ`. -/
theorem summable_abs_autocumulant_of_hasCumulantFirstMoment (hh : HasCumulantFirstMoment k X μ) :
    Summable fun h : Fin k → ℤ ↦ |autocumulant X μ h| := by
  have h0 : Summable fun h : Fin k → ℤ ↦ if h = 0 then |autocumulant (k := k) X μ 0| else (0 : ℝ) :=
    summable_of_ne_finset_zero (s := {(0 : Fin k → ℤ)}) fun _ h ↦
      ite_eq_right (mt mem_singleton.mpr h)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun h ↦ ?_)
    (h0.add (summable_sum_abs_mul_autocumulant_of_hasCumulantFirstMoment hh))
  by_cases hzero : h = 0; · subst hzero; simp
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hzero; rw [ite_eq_right hzero, zero_add]
    exact le_mul_of_one_le_left (abs_nonneg _) ((by exact_mod_cast Int.one_le_abs hj₀ :
      (1 : ℝ) ≤ |(h j₀ : ℝ)|).trans (single_le_sum (fun j _ ↦ abs_nonneg (h j : ℝ))
        (mem_univ j₀)))

/-- Total absolute lag sum `C_{k,0}(X) = ∑' h : Fin k → ℤ, |autocumulant X μ h|`. -/
noncomputable def cumulantZeroNorm (k : ℕ) (X : ℤ → Ω → ℝ) (μ : Measure Ω) : ℝ := ∑' h : Fin k → ℤ,
    |autocumulant X μ h|

theorem cumulantZeroNorm_def (k : ℕ) (X : ℤ → Ω → ℝ) (μ : Measure Ω) : cumulantZeroNorm k X μ = ∑'
    h : Fin k → ℤ, |autocumulant X μ h| := rfl

theorem cumulantZeroNorm_nonneg (k : ℕ) (X : ℤ → Ω → ℝ) (μ : Measure Ω) : 0 ≤ cumulantZeroNorm k X
    μ := tsum_nonneg fun _ ↦ abs_nonneg _

/-- First-moment weighted lag sum `C_{k,1}(X) = ∑' h, (∑ j, |h j|) * |autocumulant X μ h|`. -/
noncomputable def cumulantFirstMomentNorm (k : ℕ) (X : ℤ → Ω → ℝ) (μ : Measure Ω) : ℝ := ∑' h :
    Fin k → ℤ, (∑ j : Fin k, |(h j : ℝ)|) * |autocumulant X μ h|

theorem cumulantFirstMomentNorm_def (k : ℕ) (X : ℤ → Ω → ℝ) (μ : Measure Ω) :
    cumulantFirstMomentNorm k X μ = ∑' h : Fin k → ℤ, (∑ j : Fin k, |(h j : ℝ)|) * |autocumulant X
    μ h| := rfl

theorem cumulantFirstMomentNorm_nonneg (k : ℕ) (X : ℤ → Ω → ℝ) (μ : Measure Ω) : 0 ≤
    cumulantFirstMomentNorm k X μ := tsum_nonneg fun _ ↦ mul_nonneg (sum_nonneg fun _ _ ↦
    abs_nonneg _) (abs_nonneg _)

@[simp, grind =] theorem cumulantFirstMomentNorm_zero (X : ℤ → Ω → ℝ) (μ : Measure Ω) :
    cumulantFirstMomentNorm 0 X μ = 0 := by simp [cumulantFirstMomentNorm_def]

theorem cumulantFirstMomentNorm_eq_sum_tsum (hh : HasCumulantFirstMoment k X μ) :
    cumulantFirstMomentNorm k X μ = ∑ j : Fin k, ∑' h : Fin k → ℤ, |(h j : ℝ) * autocumulant X μ
    h| := by rw [cumulantFirstMomentNorm_def, ← Summable.tsum_finsetSum (fun j _ ↦ hh j)]; exact
    tsum_congr fun _ ↦ by rw [sum_mul]; simp_rw [abs_mul]

/-- The `k`-th order polyspectral density
`f_k(θ) = ∑' h : Fin k → ℤ, autocumulant X μ h * exp(-i ∑ j, h j * θ j)`. -/
noncomputable def polyspectralDensity (X : ℤ → Ω → ℝ) (μ : Measure Ω) (θ : Fin k → ℝ) : ℂ := ∑' h :
    Fin k → ℤ, (autocumulant X μ h : ℂ) * cexp (-I * ∑ j : Fin k, (h j : ℂ) * (θ j : ℂ))

theorem polyspectralDensity_def (X : ℤ → Ω → ℝ) (μ : Measure Ω) (θ : Fin k → ℝ) :
    polyspectralDensity X μ θ = ∑' h : Fin k → ℤ, (autocumulant X μ h : ℂ) * cexp (-I * ∑ j, (h j
    : ℂ) * (θ j : ℂ)) := rfl

@[simp, grind =] theorem polyspectralDensity_zero_order (X : ℤ → Ω → ℝ) (μ : Measure Ω) (θ : Fin 0
    → ℝ) : polyspectralDensity X μ θ = ((∫ ω, X 0 ω ∂μ : ℝ) : ℂ) := by
  rw [polyspectralDensity_def, tsum_fintype, univ_unique, sum_singleton]
  simp only [Fin.sum_univ_zero, mul_zero, exp_zero, mul_one, autocumulant_zero]

private lemma norm_cexp_neg_I_real (x : ℝ) : ‖cexp (-I * ↑x)‖ = 1 := by
  rw [show -I * (x : ℂ) = ↑(-x) * I by push_cast; ring, norm_exp_ofReal_mul_I]

private lemma norm_polyspectralTerm (X : ℤ → Ω → ℝ) (μ : Measure Ω) (h : Fin k → ℤ) (θ : Fin k → ℝ)
    : ‖(autocumulant X μ h : ℂ) * cexp (-I * ∑ j, (h j : ℂ) * (θ j : ℂ))‖ = |autocumulant X μ h| :=
  by rw [norm_mul, norm_real, Real.norm_eq_abs, show -I * ∑ j, (h j : ℂ) * (θ j : ℂ) =
    -I * ↑(∑ j, (h j : ℝ) * θ j) by push_cast; rfl, norm_cexp_neg_I_real, mul_one]

theorem summable_polyspectralDensity_term (hsum : Summable fun h : Fin k → ℤ ↦ |autocumulant X μ h|)
    (θ : Fin k → ℝ) : Summable fun h : Fin k → ℤ ↦ (autocumulant X μ h : ℂ) * cexp (-I * ∑ j, (h j
    : ℂ) * (θ j : ℂ)) := Summable.of_norm <| by simpa only [norm_polyspectralTerm] using hsum

/-- Uniform sup-norm bound `‖polyspectralDensity X μ θ‖ ≤ cumulantZeroNorm k X μ`. -/
theorem norm_polyspectralDensity_le (hsum : Summable fun h : Fin k → ℤ ↦ |autocumulant X μ h|) (θ :
    Fin k → ℝ) : ‖polyspectralDensity X μ θ‖ ≤ cumulantZeroNorm k X μ := by
  rw [polyspectralDensity_def, cumulantZeroNorm_def]
  exact (norm_tsum_le_tsum_norm (by simpa only [norm_polyspectralTerm] using hsum)).trans_eq
    (tsum_congr fun h ↦ norm_polyspectralTerm X μ h θ)

/-- Continuity of `polyspectralDensity` under absolute lag summability. -/
theorem continuous_polyspectralDensity (hsum : Summable fun h : Fin k → ℤ ↦ |autocumulant X μ h|) :
    Continuous (polyspectralDensity X μ : (Fin k → ℝ) → ℂ) :=
  continuous_tsum (fun _ ↦ by fun_prop) hsum fun h θ ↦ (norm_polyspectralTerm X μ h θ).le

/-- Coordinatewise `2πℤ`-periodicity of `polyspectralDensity`. -/
@[simp] theorem polyspectralDensity_add_two_pi_int (X : ℤ → Ω → ℝ) (μ : Measure Ω) (θ : Fin k → ℝ)
    (m : Fin k → ℤ) : polyspectralDensity X μ (fun j ↦ θ j + 2 * Real.pi * (m j : ℝ)) =
    polyspectralDensity X μ θ := by
  simp only [polyspectralDensity_def]; refine tsum_congr fun h ↦ congrArg _ ?_
  rw [show -I * ∑ j, (h j : ℂ) * ↑(θ j + 2 * Real.pi * ↑(m j)) = (-I * ∑ j, ↑(h j) * ↑(θ j)) +
      ↑(-(∑ j, h j * m j)) * (2 * Real.pi * I) by
    push_cast; simp only [mul_add, sum_add_distrib]
    rw [show ∑ j, (h j : ℂ) * (2 * ↑Real.pi * ↑(m j)) = (2 * ↑Real.pi) * ∑ j, ↑(h j) * ↑(m j) by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]; ring,
    exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- Invariance of `polyspectralDensity` under coordinatewise reduction `torusMod2Pi`. -/
@[simp] theorem polyspectralDensity_torusMod2Pi (X : ℤ → Ω → ℝ) (μ : Measure Ω) (θ : Fin k → ℝ) :
    polyspectralDensity X μ (fun j ↦ torusMod2Pi (θ j)) = polyspectralDensity X μ θ := by
  conv_rhs => rw [show θ = fun j ↦ torusMod2Pi (θ j) +
    2 * Real.pi * ((exists_int_sub_torusMod2Pi (θ j)).choose : ℝ) from
      funext fun j ↦ by linarith [(exists_int_sub_torusMod2Pi (θ j)).choose_spec]]
  exact (polyspectralDensity_add_two_pi_int X μ _ _).symm

/-- Hermitian conjugation symmetry `conj (f_k(θ)) = f_k(-θ)` for real-valued processes. -/
@[simp, grind =] theorem conj_polyspectralDensity (X : ℤ → Ω → ℝ) (μ : Measure Ω) (θ : Fin k → ℝ) :
    conj (polyspectralDensity X μ θ) = polyspectralDensity X μ (-θ) := by
  rw [polyspectralDensity_def, polyspectralDensity_def, ← conjCLE_apply, conjCLE.map_tsum]
  refine tsum_congr fun _ ↦ ?_; simp only [conjCLE_apply, map_mul, conj_ofReal, ← exp_conj,
    map_neg, conj_I, neg_neg, map_sum, map_intCast, Pi.neg_apply, ofReal_neg, mul_neg,
    sum_neg_distrib]; congr 2; ring

theorem polyspectralDensity_perm (X : ℤ → Ω → ℝ) (μ : Measure Ω) (σ : Equiv.Perm (Fin k)) (θ : Fin k
    → ℝ) : polyspectralDensity X μ (θ ∘ σ) = polyspectralDensity X μ θ := by
  rw [polyspectralDensity_def, polyspectralDensity_def, ← (Equiv.arrowCongr σ.symm
    (Equiv.refl ℤ)).tsum_eq]; refine tsum_congr fun h ↦ ?_
  rw [show Equiv.arrowCongr σ.symm (Equiv.refl ℤ) h = h ∘ σ by ext i; simp [Equiv.arrowCongr],
    autocumulant_perm X μ σ h]; congr 2; congr 1
  exact Equiv.sum_comp σ fun j ↦ (h j : ℂ) * (θ j : ℂ)

theorem polyspectralDensity_anchor_swap (hX : IsMomentStationaryUpTo (k + 1) X μ) (m : Fin k) (θ :
    Fin k → ℝ) : polyspectralDensity X μ (Function.update θ m (-∑ j : Fin k, θ j)) =
    polyspectralDensity X μ θ := by
  let Tm (h : Fin k → ℤ) : Fin k → ℤ := Function.update (fun i ↦ h i - h m) m (-h m)
  have hinv : Function.Involutive Tm := fun h ↦ by ext i; by_cases him : i = m <;> simp [Tm, him]
  rw [polyspectralDensity_def, polyspectralDensity_def, ← hinv.toPerm.tsum_eq]
  refine tsum_congr fun h ↦ ?_; simp only [Function.Involutive.coe_toPerm]
  rw [autocumulant_anchor_shift hX m h]; congr 2; congr 1
  have her : ∑ j ∈ univ.erase m, (Tm h j : ℂ) * (Function.update θ m (-∑ i, θ i) j : ℂ) =
      ∑ j ∈ univ.erase m, ((h j - h m : ℤ) : ℂ) * (θ j : ℂ) :=
    sum_congr rfl fun j hj ↦ by simp [Tm, ne_of_mem_erase hj]
  rw [← add_sum_erase univ _ (mem_univ m), ← add_sum_erase univ (fun j ↦ (h j : ℂ) * (θ j : ℂ))
      (mem_univ m), her, Function.update_self, show Tm h m = -h m by simp [Tm], ofReal_neg,
    ofReal_sum, ← add_sum_erase univ (fun i ↦ (θ i : ℂ)) (mem_univ m)]
  simp only [Int.cast_neg, Int.cast_sub, sub_mul, sum_sub_distrib, ← mul_sum]; ring

/-- Full `Equiv.Perm (Fin (k + 1))` hyperplane invariance of `polyspectralDensity` when
`∑ j, ξ j ∈ 2πℤ`. -/
theorem polyspectralDensity_perm_hyperplane (hX : IsMomentStationaryUpTo (k + 1) X μ) {ξ : Fin (k +
    1) → ℝ} (hm : ∃ m : ℤ, ∑ j : Fin (k + 1), ξ j = 2 * Real.pi * (m : ℝ)) (σ : Equiv.Perm (Fin (k +
    1))) : polyspectralDensity X μ (fun i : Fin k ↦ ξ (σ i.castSucc)) = polyspectralDensity X μ (fun
    i : Fin k ↦ ξ i.castSucc) := by
  have hlt {ρ : Equiv.Perm (Fin (k + 1))} (hρ : ρ (Fin.last k) = Fin.last k) (i : Fin k) :
      (ρ i.castSucc).val < k :=
    Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (ρ i.castSucc).isLt) fun hEq ↦
      (Fin.castSucc_lt_last i).ne <| ρ.injective (hρ.symm ▸ Fin.ext hEq)
  have hfix (ν : Fin (k + 1) → ℝ) (π : Equiv.Perm (Fin (k + 1))) (hπ : π (Fin.last k) = Fin.last k)
      : polyspectralDensity X μ (fun i ↦ ν (π i.castSucc)) = polyspectralDensity X μ (fun i ↦ ν
        i.castSucc) := by
    let π₀ : Equiv.Perm (Fin k) := ⟨fun i ↦ ⟨(π i.castSucc).val, hlt hπ i⟩,
      fun i ↦ ⟨(π.symm i.castSucc).val, hlt (π.symm_apply_eq.mpr hπ.symm) i⟩,
      fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
    rw [show (fun i : Fin k ↦ ν (π i.castSucc)) = (fun i ↦ ν i.castSucc) ∘ π₀ from
      funext fun _ ↦ congrArg ν (Fin.ext rfl), polyspectralDensity_perm]
  rcases Fin.eq_castSucc_or_eq_last (σ (Fin.last k)) with ⟨m₀, hm₀⟩ | hlast
  · let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap m₀.castSucc (Fin.last k)
    have hstep := hfix (ξ ∘ τ) (τ * σ) (by simp [τ, Equiv.Perm.mul_apply, hm₀])
    rw [show (fun i : Fin k ↦ (ξ ∘ τ) ((τ * σ) i.castSucc)) = fun i ↦ ξ (σ i.castSucc) from
      funext fun _ ↦ by simp [τ, Equiv.Perm.mul_apply]] at hstep
    rw [hstep]; obtain ⟨m_int, hm_sum⟩ := hm; rw [Fin.sum_univ_castSucc] at hm_sum
    have hrhs : (fun i : Fin k ↦ (ξ ∘ τ) i.castSucc) = fun i ↦ Function.update
        (fun j ↦ ξ j.castSucc) m₀ (-∑ j : Fin k, ξ j.castSucc) i +
        2 * Real.pi * ((if i = m₀ then m_int else 0 : ℤ) : ℝ) := by
      ext i; dsimp only [Function.comp_apply, τ]; by_cases hi : i = m₀
      · subst hi; simp only [Equiv.swap_apply_left, Function.update_self, ↓reduceIte]; linarith
      · rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hi (Fin.castSucc_injective k h))
          (Fin.castSucc_lt_last i).ne, Function.update_of_ne hi, ite_eq_right hi]; simp
    rw [hrhs, polyspectralDensity_add_two_pi_int, polyspectralDensity_anchor_swap hX]
  · exact hfix ξ σ hlast

private lemma norm_cexp_neg_I_sub_le (u v : ℝ) : ‖cexp (-I * ↑u) - cexp (-I * ↑v)‖ ≤ |u - v| := by
  let d : ℝ := (u - v) / 2
  have hsin : cexp (-I * ↑d) - cexp (I * ↑d) = -2 * I * ↑(Real.sin d) := by
    rw [show -I * (d : ℂ) = ↑(-d) * I by push_cast; ring, show I * (d : ℂ) = ↑d * I by ring,
      exp_mul_I, exp_mul_I]; simp only [ofReal_neg, cos_neg, sin_neg, ofReal_sin]; ring
  rw [show cexp (-I * ↑u) - cexp (-I * ↑v) = cexp (-I * ↑(v + d)) * (-2 * I * ↑(Real.sin d)) by
      rw [← hsin, mul_sub, ← exp_add, ← exp_add]; congr 1 <;> (congr 1; dsimp [d]; push_cast; ring),
    norm_mul, norm_cexp_neg_I_real, one_mul, norm_mul, norm_mul, norm_neg, norm_ofNat, norm_I,
    mul_one, norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)).trans_eq
    (by dsimp [d]; rw [abs_div, Nat.abs_ofNat]; ring)

/-- Coordinatewise Lipschitz bound for `polyspectralDensity` under `HasCumulantFirstMoment`. -/
theorem norm_polyspectralDensity_sub_le (hh : HasCumulantFirstMoment k X μ) (θ₁ θ₂ : Fin k → ℝ) :
    ‖polyspectralDensity X μ θ₁ - polyspectralDensity X μ θ₂‖ ≤ ∑ j : Fin k, (∑' h : Fin k → ℤ, |(h
    j : ℝ) * autocumulant X μ h|) * |θ₁ j - θ₂ j| := by
  have hs₁ := summable_polyspectralDensity_term
    (summable_abs_autocumulant_of_hasCumulantFirstMoment hh) θ₁
  have hs₂ := summable_polyspectralDensity_term
    (summable_abs_autocumulant_of_hasCumulantFirstMoment hh) θ₂
  rw [polyspectralDensity_def, polyspectralDensity_def, ← hs₁.tsum_sub hs₂]
  have hpt (h : Fin k → ℤ) : ‖(autocumulant X μ h : ℂ) * cexp (-I * ∑ j, (h j : ℂ) * (θ₁ j : ℂ)) -
      (autocumulant X μ h : ℂ) * cexp (-I * ∑ j, (h j : ℂ) * (θ₂ j : ℂ))‖ ≤ ∑ j, |(h j : ℝ) *
        autocumulant X μ h| * |θ₁ j - θ₂ j| := by
    rw [← mul_sub, norm_mul, norm_real, Real.norm_eq_abs]
    have h1 := norm_cexp_neg_I_sub_le (∑ j, (h j : ℝ) * θ₁ j) (∑ j, (h j : ℝ) * θ₂ j)
    simp only [ofReal_sum, ofReal_mul, ofReal_intCast] at h1
    refine (mul_le_mul_of_nonneg_left (h1.trans <| (abs_sum_le_sum_abs _ _).trans_eq' <| by
      rw [← sum_sub_distrib]) (abs_nonneg _)).trans_eq (by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by rw [← mul_sub, abs_mul, abs_mul]; ring)
  exact ((norm_tsum_le_tsum_norm (hs₁.sub hs₂).norm).trans (Summable.tsum_le_tsum hpt
    (hs₁.sub hs₂).norm (summable_sum fun j _ ↦ (hh j).mul_right |θ₁ j - θ₂ j|))).trans_eq <| by
      rw [Summable.tsum_finsetSum fun j _ ↦ (hh j).mul_right _]
      exact sum_congr rfl fun _ _ ↦ tsum_mul_right

/-- `ℓ¹`-Lipschitz bound for `polyspectralDensity` in terms of `cumulantFirstMomentNorm`. -/
theorem norm_polyspectralDensity_sub_le_firstMomentNorm (hh : HasCumulantFirstMoment k X μ) (θ₁ θ₂ :
    Fin k → ℝ) : ‖polyspectralDensity X μ θ₁ - polyspectralDensity X μ θ₂‖ ≤ cumulantFirstMomentNorm
    k X μ * ∑ j : Fin k, |θ₁ j - θ₂ j| := by
  refine (norm_polyspectralDensity_sub_le hh θ₁ θ₂).trans ?_; rw [mul_sum,
    cumulantFirstMomentNorm_eq_sum_tsum hh]
  exact sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (single_le_sum (f := fun i : Fin k ↦ ∑'
    h : Fin k → ℤ, |(h i : ℝ) * autocumulant X μ h|) (fun _ _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _)
    hj) (abs_nonneg _)

/-- Multivariable Fourier inversion recovering `autocumulant X μ h` from `polyspectralDensity`. -/
theorem setIntegral_polyspectralDensity_mul_cexp (hsum : Summable fun h : Fin k → ℤ ↦ |autocumulant
    X μ h|) (h : Fin k → ℤ) : ∫ θ in Set.pi Set.univ (fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi),
    polyspectralDensity X μ θ * cexp (I * ∑ j : Fin k, (h j : ℂ) * (θ j : ℂ)) ∂(Measure.pi fun _ :
    Fin k ↦ (volume : Measure ℝ)) = ((2 * Real.pi : ℂ) ^ k) * (autocumulant X μ h : ℂ) := by
  let ν : Measure (Fin k → ℝ) := (Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ)).restrict
    (Set.pi Set.univ fun _ : Fin k ↦ Set.Icc (-Real.pi) Real.pi)
  have hν_fin : IsFiniteMeasure ν := by
    rw [show ν = Measure.pi fun _ : Fin k ↦ (volume : Measure ℝ).restrict
      (Set.Icc (-Real.pi) Real.pi) from Measure.restrict_pi_pi _ _]
    have inst : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc (-Real.pi) Real.pi)) :=
      ⟨by simp [Real.volume_Icc]⟩; infer_instance
  have hint1 (m : ℤ) : ∫ x in Set.Icc (-Real.pi) Real.pi, cexp (I * ↑m * ↑x) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
    by_cases hm : m = 0
    · subst hm; simp [Real.volume_real_Icc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      ring
    · rw [ite_eq_right hm, ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le
        (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      let c : ℂ := I * ↑m; have hc : c ≠ 0 := mul_ne_zero I_ne_zero (Int.cast_ne_zero.mpr hm)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun x : ℝ ↦ cexp (c * ↑x))
        (fun x _ ↦ by simpa [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hc] using
          (((ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp).div_const c)
        ((by fun_prop : Continuous fun x : ℝ ↦ cexp (c * ↑x)).intervalIntegrable _ _),
        show cexp (c * ↑Real.pi) = cexp (c * ↑(-Real.pi)) by rw [show c * ↑Real.pi =
          c * ↑(-Real.pi) + ↑m * (2 * Real.pi * I) by dsimp [c]; push_cast; ring,
          exp_add, exp_int_mul_two_pi_mul_I, mul_one], sub_self]
  let g (u : Fin k → ℤ) (θ : Fin k → ℝ) : ℂ :=
    (autocumulant X μ u : ℂ) * cexp (I * ∑ j, (((h - u) j : ℤ) : ℂ) * (θ j : ℂ))
  have hl_sum : ∑' u : Fin k → ℤ, ∫⁻ θ, ‖g u θ‖ₑ ∂ν ≠ ⊤ := by
    simp_rw [← ofReal_norm, show ∀ u θ, ‖g u θ‖ = |autocumulant X μ u| from fun u θ ↦ by
        dsimp only [g]; rw [norm_mul, norm_real, Real.norm_eq_abs, show I * ∑ j, (((h - u) j : ℤ) :
          ℂ) * (θ j : ℂ) = -I * ↑(-∑ j, ((h - u) j : ℝ) * θ j) by push_cast; ring,
          norm_cexp_neg_I_real, mul_one], lintegral_const, ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsum]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν Set.univ)
  change ∫ θ, _ ∂ν = _; simp_rw [show ∀ θ, polyspectralDensity X μ θ * cexp (I * ∑ j, (h j : ℂ) *
      (θ j : ℂ)) = ∑' u, g u θ from fun θ ↦ by
    rw [polyspectralDensity_def, ← tsum_mul_right]; refine tsum_congr fun u ↦ ?_
    dsimp only [g, Pi.sub_apply]; rw [mul_assoc, ← exp_add]; congr 2; push_cast
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by ring]
  rw [integral_tsum (fun u ↦ (by fun_prop : Continuous (g u)).aestronglyMeasurable) hl_sum]
  simp_rw [show ∀ u, ∫ θ, g u θ ∂ν = if u = h then ((2 * Real.pi : ℂ) ^ k) * (autocumulant X μ h :
      ℂ) else 0 from fun u ↦ by
    dsimp only [g, ν]; rw [integral_const_mul, Measure.restrict_pi_pi (fun _ ↦ volume) _,
      show (fun θ : Fin k → ℝ ↦ cexp (I * ∑ j, (((h - u) j : ℤ) : ℂ) * (θ j : ℂ))) = fun θ ↦
        ∏ j, cexp (I * (((h - u) j : ℤ) : ℂ) * (θ j : ℂ)) from funext fun _ ↦ by
          rw [mul_sum, exp_sum]; exact prod_congr rfl fun _ _ ↦ by ring_nf,
      integral_fintype_prod_eq_prod
        (f := fun j (x : ℝ) ↦ cexp (I * (((h - u) j : ℤ) : ℂ) * (x : ℂ)))]
    simp_rw [hint1]; by_cases huh : u = h; · subst huh; simp [mul_comm]
    · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (sub_ne_zero.mpr (Ne.symm huh))
      rw [ite_eq_right huh, prod_eq_zero (mem_univ j₀) (ite_eq_right hj₀), mul_zero]]
  simp
end HigherOrderStationarity

section BrillingerRosenblattDFT
variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} {X : ℤ → Ω → ℝ} {P : Measure Ω}
theorem integral_sampleDFT (hX : IsMomentStationaryUpTo 1 X P) (T : ℕ) (θ : ℝ) : ∫ ω, sampleDFT T
    X θ ω ∂P = ((∫ ω, X 0 ω ∂P : ℝ) : ℂ) * oneSidedDirichlet T θ := by
  simp only [sampleDFT_def, oneSidedDirichlet_def, mul_sum]
  rw [integral_finsetSum _ fun n _ ↦ ((memLp_one_iff_integrable.mp
    (by simpa using hX.memLp (n : ℤ))).ofReal).mul_const _]
  exact sum_congr rfl fun n _ ↦ by
    rw [integral_mul_const, integral_complex_ofReal, hX.integral_eq le_rfl (n : ℤ)]

/-- Singleton complex joint cumulant of `sampleDFT`. -/
theorem complexJointCumulant_singleton_sampleDFT {α : Type*} [DecidableEq α] (hX :
    IsMomentStationaryUpTo 1 X P) (T : ℕ) (i₀ : α) (ξ : α → ℝ) : complexJointCumulant ({i₀} :
    Finset α) (fun i ↦ sampleDFT T X (ξ i)) P = ↑(∫ ω, X 0 ω ∂P) * oneSidedDirichlet T (ξ i₀) := by
  rw [complexJointCumulant_singleton, integral_sampleDFT hX]

theorem complexJointCumulant_finset_sampleDFT_eq_zero_of_card_eq_one_of_mean_zero {α : Type*}
    [DecidableEq α] {S : Finset α} (hcard : S.card = 1) (hX : IsMomentStationaryUpTo 1 X P)
    (hmean : ∫ ω, X 0 ω ∂P = 0) (T : ℕ) (ξ : α → ℝ) : complexJointCumulant S (fun i ↦ sampleDFT T X
    (ξ i)) P = 0 := by obtain ⟨_, rfl⟩ := card_eq_one.mp hcard; simp [
  complexJointCumulant_singleton_sampleDFT hX, hmean]

private lemma dirichlet_grid_eq_zero {T : ℕ} (hT : 1 ≤ T) {θ : ℝ} (hgrid : ∃ ℓ : ℤ, θ =
    angularFourierFreq T ℓ) (hnot : ¬ ∃ m : ℤ, θ = 2 * Real.pi * (m : ℝ)) : oneSidedDirichlet T θ =
    0 := by
  obtain ⟨ℓ, rfl⟩ := hgrid; rw [oneSidedDirichlet_angularFourierFreq hT]
  refine ite_eq_right_iff.mpr fun ⟨m, hm⟩ ↦ absurd ⟨m, ?_⟩ hnot
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [angularFourierFreq_def, hm]; push_cast; field_simp [hT_ne]

theorem complexJointCumulant_finset_sampleDFT_eq_zero_of_card_eq_one_of_grid {α : Type*}
    [DecidableEq α] {T : ℕ} (hT : 1 ≤ T) {S : Finset α} (hcard : S.card = 1) (hX :
    IsMomentStationaryUpTo 1 X P) {ξ : α → ℝ} (hgrid : ∀ i ∈ S, ∃ ℓ : ℤ, ξ i = angularFourierFreq
    T ℓ) (hnot : ¬ ∃ m : ℤ, ∑ i ∈ S, ξ i = 2 * Real.pi * (m : ℝ)) : complexJointCumulant S (fun i ↦
    sampleDFT T X (ξ i)) P = 0 := by
  obtain ⟨i₀, rfl⟩ := card_eq_one.mp hcard; rw [sum_singleton] at hnot
  rw [complexJointCumulant_singleton_sampleDFT hX,
    dirichlet_grid_eq_zero hT (hgrid i₀ (mem_singleton_self i₀)) hnot, mul_zero]

/-- Base-time index set `ℐ_T(h) = {t ∈ {1, ..., T} : ∀ i, 1 ≤ t + h i ≤ T}`. -/
def lagSampleInterval (T : ℕ) (h : Fin k → ℤ) : Finset ℤ := (Icc (1 : ℤ) (T : ℤ)).filter fun t ↦ ∀
    i : Fin k, 1 ≤ t + h i ∧ t + h i ≤ (T : ℤ)

theorem lagSampleInterval_def (T : ℕ) (h : Fin k → ℤ) : lagSampleInterval T h = (Icc (1 : ℤ) (T :
    ℤ)).filter fun t ↦ ∀ i : Fin k, 1 ≤ t + h i ∧ t + h i ≤ (T : ℤ) := rfl

private lemma lagSampleInterval_eq_empty_of_notMem {T : ℕ} {h : Fin k → ℤ} (hh : h ∉
    Fintype.piFinset fun _ : Fin k ↦ Icc (-(T : ℤ)) (T : ℤ)) : lagSampleInterval T h = ∅ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin k, T ≤ (h i).natAbs := by
    by_contra hall; push Not at hall
    exact hh <| Fintype.mem_piFinset.mpr fun i ↦ mem_Icc.mpr (by have := hall i; omega)
  rw [lagSampleInterval_def, filter_eq_empty_iff]
  intro t ht hall; have htI := mem_Icc.mp ht; have hiI := hall i₀; omega

theorem card_sdiff_lagSampleInterval_le (T : ℕ) (h : Fin k → ℤ) : ((Icc (1 : ℤ) (T : ℤ)) \
    lagSampleInterval T h).card ≤ 2 * ∑ i : Fin k, (h i).natAbs := by
  have hbad (a : ℤ) : ((Icc (1 : ℤ) (T : ℤ)).filter fun t ↦ ¬ (1 ≤ t + a ∧ t + a ≤ (T :
      ℤ))).card ≤ a.natAbs := by
    rcases le_or_gt 0 a with ha | ha
    · exact (card_le_card (t := Icc ((T : ℤ) - a + 1) (T : ℤ)) fun t ht ↦ by
        have := mem_filter.mp ht; have := mem_Icc.mp this.1; rw [mem_Icc]; omega).trans
        (by rw [Int.card_Icc]; omega)
    · exact (card_le_card (t := Icc (1 : ℤ) (-a)) fun t ht ↦ by
        have := mem_filter.mp ht; have := mem_Icc.mp this.1; rw [mem_Icc]; omega).trans
        (by rw [Int.card_Icc]; omega)
  have hsub : (Icc (1 : ℤ) (T : ℤ)) \ lagSampleInterval T h ⊆ univ.biUnion fun i : Fin k ↦
      (Icc (1 : ℤ) (T : ℤ)).filter fun t ↦ ¬ (1 ≤ t + h i ∧ t + h i ≤ (T : ℤ)) := fun t ht ↦ by
    rw [Finset.mem_sdiff, lagSampleInterval_def, mem_filter] at ht
    obtain ⟨i, hi⟩ : ∃ i : Fin k, ¬ (1 ≤ t + h i ∧ t + h i ≤ (T : ℤ)) := by
      by_contra hall; exact ht.2 ⟨ht.1, fun i ↦ by_contra fun hi ↦ hall ⟨i, hi⟩⟩
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨ht.1, hi⟩⟩
  exact (((card_le_card hsub).trans card_biUnion_le).trans
    (sum_le_sum fun i _ ↦ hbad (h i))).trans (by omega)

private lemma dirichlet_eq_sum_int (T : ℕ) (θ : ℝ) : oneSidedDirichlet T θ = ∑ t ∈ Icc (1 : ℤ) (T :
    ℤ), cexp (-I * ↑θ * ↑t) := by
  rw [oneSidedDirichlet_def]; exact sum_bij (fun (n : ℕ) _ ↦ (n : ℤ))
    (fun _ hn ↦ by rw [mem_Icc] at hn ⊢; omega) (fun _ _ _ _ hab ↦ Int.ofNat.inj hab)
    (fun t ht ↦ ⟨t.toNat, mem_Icc.mpr (by rw [mem_Icc] at ht; omega),
      by rw [mem_Icc] at ht; omega⟩) (fun _ _ ↦ by simp)

/-- Exact finite-sample lag-interval expansion for joint cumulants of `sampleDFT`. -/
theorem complexJointCumulant_sampleDFT_eq_tsum [IsProbabilityMeasure P] (hX :
    IsMomentStationaryUpTo (k + 1) X P) (T : ℕ) (ξ : Fin (k + 1) → ℝ) : complexJointCumulant univ
    (fun j : Fin (k + 1) ↦ sampleDFT T X (ξ j)) P = ∑' h : Fin k → ℤ, (autocumulant X P h : ℂ) *
    cexp (-I * ∑ i : Fin k, (h i : ℂ) * (ξ i.castSucc : ℂ)) * ∑ t ∈ lagSampleInterval T h, cexp
    (-I * ((∑ j, ξ j : ℝ) : ℂ) * (t : ℂ)) := by
  rw [show (fun (j : Fin (k + 1)) (ω : Ω) ↦ sampleDFT T X (ξ j) ω) = fun j ω ↦ ∑ n ∈ Icc 1 T,
      cexp (-I * ↑(ξ j) * ↑n) * (X ↑n ω : ℂ) by
      ext; simp only [sampleDFT_def]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _,
    complexJointCumulant_finsetSum_of_memLp _ _ _ fun _ n _ ↦ by
      rw [Fintype.card_fin]; exact (hX.memLp (n : ℤ)).ofReal (K := ℂ)]
  let box : Finset (Fin k → ℤ) := Fintype.piFinset fun _ : Fin k ↦ Icc (-(T : ℤ)) (T : ℤ)
  have hbij : (∑ f ∈ Fintype.piFinset (fun _ : Fin (k + 1) ↦ Icc 1 T), (∏ j, cexp (-I * ↑(ξ j) *
      ↑(f j))) * complexJointCumulant univ (fun j ω ↦ (X ↑(f j) ω : ℂ)) P) =
      ∑ p ∈ box.sigma (lagSampleInterval T), (autocumulant X P p.1 : ℂ) *
        cexp (-I * ∑ i : Fin k, (p.1 i : ℂ) * (ξ i.castSucc : ℂ)) *
        cexp (-I * ((∑ j, ξ j : ℝ) : ℂ) * p.2) := by
    refine sum_bij (fun f _ ↦ ⟨fun i : Fin k ↦ (f i.castSucc : ℤ) - (f (Fin.last k) : ℤ),
      (f (Fin.last k) : ℤ)⟩) (fun f hf ↦ ?_) (fun f₁ _ f₂ _ hEq ↦ ?_) (fun p hp ↦ ?_) (fun f _ ↦ ?_)
    · rw [mem_sigma, Fintype.mem_piFinset, lagSampleInterval_def, mem_filter]; dsimp only
      have hlast := mem_Icc.mp (Fintype.mem_piFinset.mp hf (Fin.last k))
      refine ⟨fun i ↦ mem_Icc.mpr ?_, mem_Icc.mpr (by omega), fun i ↦ ?_⟩ <;>
        (have hi := mem_Icc.mp (Fintype.mem_piFinset.mp hf i.castSucc); omega)
    · obtain ⟨hh, ht⟩ := Sigma.mk.inj_iff.mp hEq
      ext j; refine Fin.lastCases (Int.ofNat.inj (eq_of_heq ht)) (fun i ↦ ?_) j
      have := congrFun hh i; have := Int.ofNat.inj (eq_of_heq ht); omega
    · rw [mem_sigma, lagSampleInterval_def, mem_filter] at hp; obtain ⟨_, htI, hall⟩ := hp
      rw [mem_Icc] at htI
      refine ⟨Fin.snoc (fun i : Fin k ↦ (p.2 + p.1 i).toNat) p.2.toNat,
        Fintype.mem_piFinset.mpr fun j ↦ Fin.lastCases (by simp [mem_Icc]; omega)
          (fun i ↦ by have := hall i; simp [mem_Icc]; omega) j,
        Sigma.ext (funext fun i ↦ by have := hall i; simp; omega) (heq_of_eq (by simp; omega))⟩
    · rw [complexJointCumulant_eq_autocumulant_sub_last hX (fun j ↦ (f j : ℤ)), ← exp_sum,
        mul_comm _ (autocumulant X P _ : ℂ), mul_assoc, ← exp_add]
      congr 1; rw [Fin.sum_univ_castSucc]; congr 1; push_cast
      simp only [mul_add, add_mul, sum_mul, mul_sum, Fin.sum_univ_castSucc, ← add_assoc,
        ← sum_add_distrib]; congr 1; exact sum_congr rfl fun _ _ ↦ by ring
  rw [hbij, sum_sigma, tsum_eq_sum (s := box) fun h hh ↦ by
    rw [lagSampleInterval_eq_empty_of_notMem hh, sum_empty, mul_zero]]
  exact sum_congr rfl fun _ _ ↦ by dsimp only; rw [← mul_sum]

/-- Brillinger–Rosenblatt uniform Dirichlet resonance approximation for joint cumulants of
`sampleDFT`. -/
theorem norm_complexJointCumulant_sampleDFT_sub_le [IsProbabilityMeasure P] (hX :
    IsMomentStationaryUpTo (k + 1) X P) (hh : HasCumulantFirstMoment k X P) (T : ℕ) (ξ : Fin (k + 1)
    → ℝ) : ‖complexJointCumulant univ (fun j : Fin (k + 1) ↦ sampleDFT T X (ξ j)) P -
    oneSidedDirichlet T (∑ j : Fin (k + 1), ξ j) * polyspectralDensity X P (fun i : Fin k ↦ ξ
    i.castSucc)‖ ≤ 2 * cumulantFirstMomentNorm k X P := by
  let Λ : ℝ := ∑ j, ξ j; let θ₀ : Fin k → ℝ := fun i ↦ ξ i.castSucc
  let φ (h : Fin k → ℤ) : ℂ := (autocumulant X P h : ℂ) * cexp (-I * ∑ i, (h i : ℂ) * (θ₀ i : ℂ))
  let a (h : Fin k → ℤ) : ℂ := φ h * ∑ t ∈ lagSampleInterval T h, cexp (-I * ↑Λ * t)
  let b (h : Fin k → ℤ) : ℂ := oneSidedDirichlet T Λ * φ h
  have hb_sum : Summable b := (summable_polyspectralDensity_term
    (summable_abs_autocumulant_of_hasCumulantFirstMoment hh) θ₀).mul_left _
  have ha_sum : Summable a := summable_of_ne_finset_zero
    (s := Fintype.piFinset fun _ : Fin k ↦ Icc (-(T : ℤ)) (T : ℤ)) fun h hh_not ↦ by
      dsimp only [a]; rw [lagSampleInterval_eq_empty_of_notMem hh_not, sum_empty, mul_zero]
  rw [complexJointCumulant_sampleDFT_eq_tsum hX T ξ, polyspectralDensity_def, ← tsum_mul_left]
  change ‖(∑' h, a h) - ∑' h, b h‖ ≤ _; rw [← ha_sum.tsum_sub hb_sum]
  have hpt (h : Fin k → ℤ) : ‖a h - b h‖ ≤ 2 * ((∑ i : Fin k, |(h i : ℝ)|) * |autocumulant X P
      h|) := by
    have hsub : lagSampleInterval T h ⊆ Icc (1 : ℤ) (T : ℤ) := by
      rw [lagSampleInterval_def]; exact filter_subset _ _
    rw [show a h - b h = -(φ h * ∑ t ∈ (Icc (1 : ℤ) (T : ℤ)) \ lagSampleInterval T h,
        cexp (-I * ↑Λ * ↑t)) by
        dsimp only [a, b]; rw [dirichlet_eq_sum_int T Λ, ← sum_sdiff hsub]; ring,
      norm_neg, norm_mul, norm_polyspectralTerm]
    have hcard_le : ‖∑ t ∈ (Icc (1 : ℤ) (T : ℤ)) \ lagSampleInterval T h, cexp (-I * ↑Λ * ↑t)‖ ≤
        2 * ∑ i : Fin k, |(h i : ℝ)| := by
      refine (norm_sum_le _ _).trans ?_
      rw [sum_congr rfl fun t _ ↦ by rw [show -I * (Λ : ℂ) * ↑t = -I * ↑(Λ * ↑t) by
        push_cast; ring, norm_cexp_neg_I_real], sum_const, nsmul_eq_mul, mul_one]
      exact (Nat.cast_le.mpr (card_sdiff_lagSampleInterval_le T h)).trans_eq <| by
        push_cast; congr 1; exact sum_congr rfl fun _ _ ↦ by
          rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact (mul_le_mul_of_nonneg_left hcard_le (abs_nonneg _)).trans_eq (by ring)
  exact ((norm_tsum_le_tsum_norm (ha_sum.sub hb_sum).norm).trans (Summable.tsum_le_tsum hpt
    (ha_sum.sub hb_sum).norm ((summable_sum_abs_mul_autocumulant_of_hasCumulantFirstMoment
      hh).mul_left 2))).trans_eq (by rw [tsum_mul_left, cumulantFirstMomentNorm_def])

/-- Resonant DFT cumulant bound when `∑ j, ξ j ∈ 2πℤ`. -/
theorem norm_complexJointCumulant_sampleDFT_resonant_le [IsProbabilityMeasure P] (hX :
    IsMomentStationaryUpTo (k + 1) X P) (hh : HasCumulantFirstMoment k X P) (T : ℕ) {ξ : Fin (k +
    1) → ℝ} (hm : ∃ m : ℤ, ∑ j : Fin (k + 1), ξ j = 2 * Real.pi * (m : ℝ)) : ‖complexJointCumulant
    univ (fun j : Fin (k + 1) ↦ sampleDFT T X (ξ j)) P - (T : ℂ) * polyspectralDensity X P (fun i
    : Fin k ↦ ξ i.castSucc)‖ ≤ 2 * cumulantFirstMomentNorm k X P :=
  oneSidedDirichlet_of_mem_two_pi_int T hm ▸ norm_complexJointCumulant_sampleDFT_sub_le hX hh T ξ

/-- Non-resonant Fourier-grid `O(1)` bound for joint cumulants of `sampleDFT`. -/
theorem norm_complexJointCumulant_sampleDFT_nonresonant_grid_le {T : ℕ} (hT : 1 ≤ T)
    [IsProbabilityMeasure P] (hX : IsMomentStationaryUpTo (k + 1) X P) (hh : HasCumulantFirstMoment
    k X P) {ξ : Fin (k + 1) → ℝ} (hgrid : ∀ j, ∃ ℓ : ℤ, ξ j = angularFourierFreq T ℓ) (hnot : ¬ ∃
    m : ℤ, ∑ j : Fin (k + 1), ξ j = 2 * Real.pi * (m : ℝ)) : ‖complexJointCumulant univ (fun j :
    Fin (k + 1) ↦ sampleDFT T X (ξ j)) P‖ ≤ 2 * cumulantFirstMomentNorm k X P := by
  have hzero := dirichlet_grid_eq_zero hT
    ⟨∑ j, (hgrid j).choose, by rw [sum_congr rfl fun j _ ↦ (hgrid j).choose_spec]
                               simp [angularFourierFreq_def, ← sum_div, ← mul_sum]⟩ hnot
  simpa [hzero] using norm_complexJointCumulant_sampleDFT_sub_le hX hh T ξ

private lemma cjc_finset_sampleDFT_eq {α : Type*} [DecidableEq α] {m : ℕ} {S : Finset α}
    (e : Fin m ≃ S) (X : ℤ → Ω → ℝ) (P : Measure Ω) (T : ℕ) (ξ : α → ℝ) :
    (∑ u ∈ S, ξ u) = (∑ j : Fin m, ξ (e j).val) ∧
      complexJointCumulant S (fun u ↦ sampleDFT T X (ξ u)) P =
        complexJointCumulant univ (fun j : Fin m ↦ sampleDFT T X (ξ (e j).val)) P :=
  ⟨by (conv_lhs => rw [← map_equiv_eq e]); rw [sum_map]; rfl,
   by (conv_lhs => rw [← map_equiv_eq e]); rw [complexJointCumulant_map]; rfl⟩

theorem norm_complexJointCumulant_finset_sampleDFT_sub_le_of_equiv {α : Type*} [DecidableEq α] {S :
    Finset α} (e : Fin (k + 1) ≃ S) [IsProbabilityMeasure P] (hX : IsMomentStationaryUpTo (k + 1) X
    P) (hh : HasCumulantFirstMoment k X P) (T : ℕ) (ξ : α → ℝ) : ‖complexJointCumulant S (fun u ↦
    sampleDFT T X (ξ u)) P - oneSidedDirichlet T (∑ u ∈ S, ξ u) * polyspectralDensity X P (fun i :
    Fin k ↦ ξ (e i.castSucc).val)‖ ≤ 2 * cumulantFirstMomentNorm k X P := by
  obtain ⟨hsum, hcum⟩ := cjc_finset_sampleDFT_eq e X P T ξ
  rw [hcum, hsum]
  exact norm_complexJointCumulant_sampleDFT_sub_le hX hh T (fun j ↦ ξ (e j).val)

theorem norm_complexJointCumulant_finset_sampleDFT_resonant_le_of_equiv {α : Type*} [DecidableEq α]
    {S : Finset α} (e : Fin (k + 1) ≃ S) [IsProbabilityMeasure P] (hX : IsMomentStationaryUpTo (k +
    1) X P) (hh : HasCumulantFirstMoment k X P) (T : ℕ) {ξ : α → ℝ} (hm : ∃ m : ℤ, ∑ u ∈ S, ξ u =
    2 * Real.pi * (m : ℝ)) : ‖complexJointCumulant S (fun u ↦ sampleDFT T X (ξ u)) P - (T : ℂ) *
    polyspectralDensity X P (fun i : Fin k ↦ ξ (e i.castSucc).val)‖ ≤
    2 * cumulantFirstMomentNorm k X P :=
  oneSidedDirichlet_of_mem_two_pi_int T hm ▸
    norm_complexJointCumulant_finset_sampleDFT_sub_le_of_equiv e hX hh T ξ

/-- Resonant `Finset` cumulant bound for `sampleDFT` over any nonempty `S : Finset α`. -/
theorem norm_complexJointCumulant_finset_sampleDFT_resonant_le {α : Type*} [DecidableEq α] {S :
    Finset α} (hS : S.Nonempty) [IsProbabilityMeasure P] (hX : IsMomentStationaryUpTo S.card X P)
    (hh : HasCumulantFirstMoment (S.card - 1) X P) (T : ℕ) {ξ : α → ℝ} (hm : ∃ m : ℤ, ∑ u ∈ S, ξ u
    = 2 * Real.pi * (m : ℝ)) : ‖complexJointCumulant S (fun u ↦ sampleDFT T X (ξ u)) P - (T : ℂ) *
    polyspectralDensity X P (fun i : Fin (S.card - 1) ↦ ξ (S.equivFin.symm ⟨i.val,
    Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩).val)‖ ≤
    2 * cumulantFirstMomentNorm (S.card - 1) X P :=
  have hk : S.card - 1 + 1 = S.card := Nat.sub_add_cancel (one_le_card.mpr hS)
  norm_complexJointCumulant_finset_sampleDFT_resonant_le_of_equiv
    ((Fin.castOrderIso hk).toEquiv.trans S.equivFin.symm) (hk.symm ▸ hX) hh T hm

/-- Non-resonant Fourier-grid `O(1)` bound for `sampleDFT` cumulants over any nonempty `Finset`. -/
theorem norm_complexJointCumulant_finset_sampleDFT_nonresonant_grid_le {α : Type*} [DecidableEq α]
    {T : ℕ} (hT : 1 ≤ T) {S : Finset α} (hS : S.Nonempty) [IsProbabilityMeasure P] (hX :
    IsMomentStationaryUpTo S.card X P) (hh : HasCumulantFirstMoment (S.card - 1) X P) {ξ : α → ℝ}
    (hgrid : ∀ u ∈ S, ∃ ℓ : ℤ, ξ u = angularFourierFreq T ℓ) (hnot : ¬ ∃ m : ℤ, ∑ u ∈ S, ξ u = 2
    * Real.pi * (m : ℝ)) : ‖complexJointCumulant S (fun u ↦ sampleDFT T X (ξ u)) P‖ ≤ 2 *
    cumulantFirstMomentNorm (S.card - 1) X P := by
  have hk : S.card - 1 + 1 = S.card := Nat.sub_add_cancel (one_le_card.mpr hS)
  let e : Fin (S.card - 1 + 1) ≃ S := (Fin.castOrderIso hk).toEquiv.trans S.equivFin.symm
  obtain ⟨hsum, hcum⟩ := cjc_finset_sampleDFT_eq e X P T ξ
  rw [hcum]; exact norm_complexJointCumulant_sampleDFT_nonresonant_grid_le hT (hk.symm ▸ hX) hh
    (fun j ↦ hgrid (e j).val (e j).property) (hsum ▸ hnot)

/-- Process-dependent `O(T⁻¹)` bias constant `K_k(X)` for `higherPeriodogram` on non-resonant
Fourier grids. -/
noncomputable def periodogramBiasBound (k : ℕ) (X : ℤ → Ω → ℝ) (P : Measure Ω) : ℝ := 2 *
    cumulantFirstMomentNorm k X P + ∑ π ∈ ((univ : Finset (Finpartition (univ : Finset (Fin (k +
    1))))).filter fun π ↦ 2 ≤ π.parts.card ∧ ∀ B ∈ π.parts, 2 ≤ B.card), ∏ B ∈ π.parts, (2 *
    cumulantFirstMomentNorm (B.card - 1) X P)

theorem periodogramBiasBound_def (k : ℕ) (X : ℤ → Ω → ℝ) (P : Measure Ω) : periodogramBiasBound k X
    P = 2 * cumulantFirstMomentNorm k X P + ∑ π ∈ ((univ : Finset (Finpartition (univ : Finset (Fin
    (k + 1))))).filter fun π ↦ 2 ≤ π.parts.card ∧ ∀ B ∈ π.parts, 2 ≤ B.card), ∏ B ∈ π.parts, (2 *
    cumulantFirstMomentNorm (B.card - 1) X P) := rfl

theorem periodogramBiasBound_nonneg (k : ℕ) (X : ℤ → Ω → ℝ) (P : Measure Ω) : 0 ≤
    periodogramBiasBound k X P :=
  add_nonneg (mul_nonneg zero_le_two (cumulantFirstMomentNorm_nonneg k X P))
    (sum_nonneg fun _ _ ↦ prod_nonneg fun B _ ↦
      mul_nonneg zero_le_two (cumulantFirstMomentNorm_nonneg (B.card - 1) X P))

/-- Uniform `O(T⁻¹)` non-resonant expectation bound for `higherPeriodogram` on Fourier grids. -/
theorem norm_integral_higherPeriodogram_sub_le {T : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T)
    [IsProbabilityMeasure P] (hX : IsMomentStationaryUpTo (k + 1) X P) (hh : ∀ m : ℕ, 1 ≤ m → m ≤ k
    → HasCumulantFirstMoment m X P) {θ : Fin k → ℝ} (hθ_grid : θ ∈ Fintype.piFinset fun _ : Fin k ↦
    angularFourierGrid T) (hθ_nr : isNonResonantFreq θ) : ‖(∫ ω, higherPeriodogram T k X θ ω ∂P) -
    polyspectralDensity X P θ‖ ≤ periodogramBiasBound k X P / (T : ℝ) := by
  let Z : Fin (k + 1) → Ω → ℂ := fun j ↦ sampleDFT T X (zeroSumAugment θ j)
  have hi (i : Fin k) : ∃ ℓ : ℤ, θ i = angularFourierFreq T ℓ :=
    ((mem_angularFourierGrid_iff hT).mp (Fintype.mem_piFinset.mp hθ_grid i)).2
  have haug_grid (j : Fin (k + 1)) : ∃ ℓ : ℤ, zeroSumAugment θ j = angularFourierFreq T ℓ := by
    refine Fin.lastCases ?_ (fun i ↦ by rw [zeroSumAugment_castSucc]; exact hi i) j
    rw [zeroSumAugment_last]; refine ⟨-∑ i, (hi i).choose, ?_⟩
    rw [sum_congr rfl fun i _ ↦ (hi i).choose_spec]
    simp only [angularFourierFreq_def, ← sum_div, ← mul_sum, Int.cast_neg, Int.cast_sum]; ring
  have hnr := (isNonResonantFreq_iff_forall_proper_zeroSumAugment θ).mp hθ_nr
  let topP : Finpartition (univ : Finset (Fin (k + 1))) := ⊤
  have htop : topP.parts = {univ} := Finpartition.parts_top univ_nonempty.ne_empty
  have hexp_int : (T : ℂ) * (∫ ω, higherPeriodogram T k X θ ω ∂P) = complexJointCumulant univ Z P +
      ∑ π ∈ univ.erase topP, ∏ B ∈ π.parts, complexJointCumulant B Z P := by
    simp only [higherPeriodogram_def]
    rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
      one_mul, integral_prod_eq_sum_finpartition_complexJointCumulant univ_nonempty Z P,
      ← add_sum_erase univ _ (mem_univ topP), htop, prod_singleton]
  rw [le_div_iff₀ (by exact_mod_cast hT : (0 : ℝ) < T), mul_comm _ (T : ℝ), show (T : ℝ) *
      ‖(∫ ω, higherPeriodogram T k X θ ω ∂P) - polyspectralDensity X P θ‖ =
      ‖(complexJointCumulant univ Z P - (T : ℂ) * polyspectralDensity X P θ) +
        ∑ π ∈ univ.erase topP, ∏ B ∈ π.parts, complexJointCumulant B Z P‖ by
    rw [← norm_natCast T, ← norm_mul, mul_sub, hexp_int]; congr 1; ring, periodogramBiasBound_def]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa [Z, zeroSumAugment_castSucc] using norm_complexJointCumulant_sampleDFT_resonant_le
      hX (hh k hk le_rfl) T (ξ := zeroSumAugment θ) ⟨0, by simp⟩
  · have herase : ∑ π ∈ univ.erase topP, ∏ B ∈ π.parts, complexJointCumulant B Z P = ∑ π ∈
        (univ.filter fun π : Finpartition (univ : Finset (Fin (k + 1))) ↦ 2 ≤ π.parts.card ∧ ∀ B ∈
          π.parts, 2 ≤ B.card), ∏ B ∈ π.parts, complexJointCumulant B Z P := by
      symm; refine sum_subset (fun π hπ ↦ mem_erase.mpr ⟨fun hEq ↦ by
        subst hEq; have h2 := (mem_filter.mp hπ).2.1; rw [htop, card_singleton] at h2; omega,
        mem_univ _⟩) fun π hπ hn ↦ ?_
      have hcard2 : 2 ≤ π.parts.card := by
        have := one_le_card.mpr (π.parts_nonempty univ_nonempty.ne_empty); by_contra hlt
        exact (mem_erase.mp hπ).1
          ((Finpartition.card_parts_eq_one_iff univ_nonempty.ne_empty).mp (by omega))
      obtain ⟨B, hB, hB1⟩ : ∃ B ∈ π.parts, B.card = 1 := by
        by_contra hall; push Not at hall; refine hn (mem_filter.mpr ⟨mem_univ _, hcard2, fun B hB ↦
          by have := one_le_card.mpr (π.nonempty_of_mem_parts hB); have := hall B hB; omega⟩)
      exact prod_eq_zero hB <| complexJointCumulant_finset_sampleDFT_eq_zero_of_card_eq_one_of_grid
        hT hB1 (hX.mono (by omega)) (fun j _ ↦ haug_grid j) (hnr B (π.nonempty_of_mem_parts hB)
          fun hBu ↦ by rw [hBu, card_univ, Fintype.card_fin] at hB1; omega)
    rw [herase]; refine (norm_sum_le _ _).trans (sum_le_sum fun π hπ ↦ ?_)
    obtain ⟨_, _, hall2⟩ := mem_filter.mp hπ; rw [norm_prod]
    refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun B hB ↦ ?_
    have hB2 : 2 ≤ B.card := hall2 B hB
    have hBu : B ≠ univ := fun h ↦ by
      obtain ⟨B', hB'er⟩ := card_pos.mp (by rw [card_erase_of_mem hB]; omega :
        0 < (π.parts.erase B).card)
      obtain ⟨hne, hB'⟩ := mem_erase.mp hB'er
      exact (π.nonempty_of_mem_parts hB').ne_empty <| eq_empty_of_forall_notMem fun x hx ↦
        disjoint_left.mp (π.disjoint hB hB' hne.symm) (h ▸ mem_univ x) hx
    have := card_lt_card (ssubset_univ_iff.mpr hBu); rw [card_univ, Fintype.card_fin] at this
    exact norm_complexJointCumulant_finset_sampleDFT_nonresonant_grid_le hT
      (π.nonempty_of_mem_parts hB) (hX.mono (by omega)) (hh (B.card - 1) (by omega) (by omega))
      (fun j _ ↦ haug_grid j) (hnr B (π.nonempty_of_mem_parts hB) hBu)
end BrillingerRosenblattDFT

section TwoSidedLinearProcess
/-- Two-sided linear process `X_t(ω) = ∑' j : ℤ, ψ j * ε (t - j) ω`. -/
noncomputable def twoSidedLinearProcess {Ω : Type*} (ψ : ℤ → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    ℝ := ∑' j : ℤ, ψ j * ε (t - j) ω

theorem twoSidedLinearProcess_def {Ω : Type*} (ψ : ℤ → ℝ) (ε : ℤ → Ω → ℝ) :
    twoSidedLinearProcess ψ ε = fun t ω ↦ ∑' j : ℤ, ψ j * ε (t - j) ω := rfl

@[simp, grind =] theorem twoSidedLinearProcess_apply {Ω : Type*} (ψ : ℤ → ℝ) (ε : ℤ → Ω → ℝ)
    (t : ℤ) (ω : Ω) : twoSidedLinearProcess ψ ε t ω = ∑' j : ℤ, ψ j * ε (t - j) ω := rfl

/-- When `ψ j = 0` for `j < 0`, `twoSidedLinearProcess` coincides with `causalLinearProcess`. -/
theorem twoSidedLinearProcess_eq_causalLinearProcess {Ω : Type*} {ψ : ℤ → ℝ} (hψ : ∀ j : ℤ, j < 0
    → ψ j = 0) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : twoSidedLinearProcess ψ ε t ω = causalLinearProcess
    (fun k : ℕ ↦ ψ k) ε t ω := (Nat.cast_injective.tsum_eq fun j hj ↦ by
  rw [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hj; refine ⟨j.toNat, Int.toNat_of_nonneg
    (by by_contra hlt; push Not at hlt; exact hj.1 (hψ j hlt))⟩).symm

/-- Frequency response / transfer function `Ψ(θ) = ∑' j : ℤ, ψ j * exp(-i j θ)`. -/
noncomputable def filterTransferFun (ψ : ℤ → ℝ) (θ : ℝ) : ℂ := ∑' j : ℤ, (ψ j : ℂ) * cexp (-I *
    (j : ℂ) * (θ : ℂ))

theorem filterTransferFun_def (ψ : ℤ → ℝ) (θ : ℝ) : filterTransferFun ψ θ = ∑' j : ℤ, (ψ j : ℂ) *
    cexp (-I * (j : ℂ) * (θ : ℂ)) := rfl

@[simp, grind =] theorem filterTransferFun_zero (ψ : ℤ → ℝ) : filterTransferFun ψ 0 = ((∑' j : ℤ, ψ
    j : ℝ) : ℂ) := by simp [filterTransferFun_def, ofReal_tsum]

@[simp] theorem filterTransferFun_add_two_pi_int (ψ : ℤ → ℝ) (θ : ℝ) (m : ℤ) : filterTransferFun ψ
    (θ + 2 * Real.pi * (m : ℝ)) = filterTransferFun ψ θ := by
  simp only [filterTransferFun_def]; refine tsum_congr fun j ↦ congrArg _ ?_
  rw [show -I * ↑j * ↑(θ + 2 * Real.pi * ↑m) = (-I * ↑j * ↑θ) + ↑(-(j * m)) * (2 * Real.pi * I) by
    push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- Conjugation symmetry `conj (filterTransferFun ψ θ) = filterTransferFun ψ (-θ)`. -/
@[simp, grind =] theorem conj_filterTransferFun (ψ : ℤ → ℝ) (θ : ℝ) : conj (filterTransferFun ψ θ) =
    filterTransferFun ψ (-θ) := by
  rw [filterTransferFun_def, filterTransferFun_def, ← conjCLE_apply, conjCLE.map_tsum]
  refine tsum_congr fun _ ↦ ?_
  simp only [conjCLE_apply, map_mul, conj_ofReal, ← exp_conj, map_neg, conj_I, neg_neg, map_intCast,
    ofReal_neg, mul_neg]; congr 2; ring

private lemma norm_transfer_term (ψ : ℤ → ℝ) (j : ℤ) (θ : ℝ) : ‖(ψ j : ℂ) * cexp (-I * ↑j * ↑θ)‖ =
    |ψ j| := by rw [norm_mul, norm_real, Real.norm_eq_abs, show -I * (j : ℂ) * ↑θ = -I * ↑((j : ℝ) *
    θ) by push_cast; ring, norm_cexp_neg_I_real, mul_one]

theorem norm_filterTransferFun_le {ψ : ℤ → ℝ} (hψ : Summable fun j : ℤ ↦ |ψ j|) (θ : ℝ) :
    ‖filterTransferFun ψ θ‖ ≤ ∑' j : ℤ, |ψ j| := (norm_tsum_le_tsum_norm (by
  simpa only [norm_transfer_term] using hψ)).trans_eq (tsum_congr fun j ↦ norm_transfer_term ψ j θ)

theorem continuous_filterTransferFun {ψ : ℤ → ℝ} (hψ : Summable fun j : ℤ ↦ |ψ j|) :
    Continuous (filterTransferFun ψ) :=
  continuous_tsum (fun _ ↦ by fun_prop) hψ fun j θ ↦ (norm_transfer_term ψ j θ).le

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
/-- Two-sided independent and identically distributed innovation sequence `(ε_s)_{s ∈ ℤ}` into a
measurable space `E`. -/
def IsTwoSidedIID (ε : ℤ → Ω → E) (P : Measure Ω) : Prop :=
  iIndepFun ε P ∧ ∀ t : ℤ, IdentDistrib (ε t) (ε 0) P P

@[grind =] theorem isTwoSidedIID_iff {ε : ℤ → Ω → E} {P : Measure Ω} : IsTwoSidedIID ε P ↔
    iIndepFun ε P ∧ ∀ t : ℤ, IdentDistrib (ε t) (ε 0) P P := Iff.rfl

theorem IsTwoSidedIID.iIndepFun {ε : ℤ → Ω → E} {P : Measure Ω} (hε : IsTwoSidedIID ε P) :
    iIndepFun ε P := hε.1

theorem IsTwoSidedIID.identDistrib {ε : ℤ → Ω → E} {P : Measure Ω} (hε : IsTwoSidedIID ε P)
    (t : ℤ) : IdentDistrib (ε t) (ε 0) P P := hε.2 t

theorem IsTwoSidedIID.comp {F : Type*} [MeasurableSpace F] {ε : ℤ → Ω → E} {P : Measure Ω}
    (hε : IsTwoSidedIID ε P) {η : E → F} (hη : Measurable η) : IsTwoSidedIID (fun t ↦ η ∘ ε t) P :=
  ⟨Kernel.iIndepFun.comp hε.1 (fun _ ↦ η) (fun _ ↦ hη), fun t ↦ (hε.2 t).comp hη⟩

variable {k : ℕ} {ε : ℤ → Ω → ℝ} {P : Measure Ω} {ψ : ℤ → ℝ}
private abbrev symmIcc (M : ℕ) : Finset ℤ := Icc (-(M : ℤ)) (M : ℤ)

private lemma tsum_abs_ne_top (hψ : Summable fun j : ℤ ↦ |ψ j|) : (∑' j : ℤ, ENNReal.ofReal |ψ j|)
    ≠ ⊤ := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hψ ▸ ENNReal.ofReal_ne_top

private lemma eLpNorm_sum_lag_le {p M : ℝ≥0∞} (hp : 1 ≤ p) (hmeas : ∀ t : ℤ, AEStronglyMeasurable
    (ε t) P) (hbound : ∀ t : ℤ, eLpNorm (ε t) p P ≤ M) (t : ℤ) (F : Finset ℤ) : eLpNorm (fun ω ↦ ∑
    j ∈ F, |ψ j * ε (t - j) ω|) p P ≤ (∑ j ∈ F, ENNReal.ofReal |ψ j|) * M := by
  rw [show (fun ω ↦ ∑ j ∈ F, |ψ j * ε (t - j) ω|) = ∑ j ∈ F, fun ω ↦ |ψ j * ε (t - j) ω| by
    ext; simp]
  refine (eLpNorm_sum_le hp).trans ?_; rw [sum_mul]; refine sum_le_sum fun j _ ↦ ?_
  rw [show (fun ω ↦ |ψ j * ε (t - j) ω|) = |ψ j| • (fun ω ↦ |ε (t - j) ω|) by
    ext; simp [abs_mul, smul_eq_mul]]
  exact eLpNorm_const_smul_le.trans <| by
    rw [Real.eNorm_of_nonneg (abs_nonneg _), eLpNorm_congr_norm_ae
      (continuous_abs.comp_aestronglyMeasurable (hmeas (t - j))) (hmeas (t - j))
      (ae_of_all _ fun _ ↦ by simp [Real.norm_eq_abs])]
    gcongr; exact hbound (t - j)

/-- Almost-sure absolute summability of `j ↦ ψ j * ε (t - j) ω` under `ε 0 ∈ L^p` (`1 ≤ p`). -/
theorem ae_summable_twoSidedLinearProcess {p : ℝ≥0∞} (hp : 1 ≤ p) (hε : IsTwoSidedIID ε P)
    (hεLp : MemLp (ε 0) p P) (hψ : Summable fun j : ℤ ↦ |ψ j|) (t : ℤ) : ∀ᵐ ω ∂P, Summable fun j :
    ℤ ↦ |ψ j * ε (t - j) ω| := by
  have hmeas (s : ℤ) : AEStronglyMeasurable (ε s) P :=
    (hε.identDistrib s).symm.aestronglyMeasurable_snd hεLp.aestronglyMeasurable
  let R : ℝ≥0∞ := (∑' j : ℤ, ENNReal.ofReal |ψ j|) * eLpNorm (ε 0) p P
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ j ∈ symmIcc N, |ψ j * ε (t - j) ω|
  have hS_bdd (N : ℕ) : eLpNorm (S N) p P ≤ (R.toNNReal : ℝ≥0∞) := by
    rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (tsum_abs_ne_top hψ) hεLp.eLpNorm_lt_top.ne)]
    exact (eLpNorm_sum_lag_le hp hmeas (fun s ↦ ((hε.identDistrib s).eLpNorm_eq p).le) t _).trans
      (by gcongr; exact sum_le_tsum _)
  filter_upwards [ae_bdd_liminf_atTop_of_eLpNorm_bdd
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hp))
    ((iSup_le hS_bdd).trans_lt ENNReal.coe_lt_top)] with ω hω
  have hS_en (N : ℕ) : ‖S N ω‖ₑ = ∑ j ∈ symmIcc N, ENNReal.ofReal |ψ j * ε (t - j) ω| := by
    rw [Real.eNorm_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
  have hmono : Monotone (fun N : ℕ ↦ ‖S N ω‖ₑ) := fun a b hab ↦ by
    dsimp only; rw [hS_en a, hS_en b]
    exact sum_le_sum_of_subset (Icc_subset_Icc (by omega) (by omega))
  rw [show liminf (fun N : ℕ ↦ ‖S N ω‖ₑ) atTop = ∑' j : ℤ, ENNReal.ofReal |ψ j * ε (t - j) ω| by
    rw [(tendsto_atTop_iSup hmono).liminf_eq]; simp_rw [hS_en]
    refine le_antisymm (iSup_le fun _ ↦ sum_le_tsum _) ?_; rw [tsum_eq_iSup_sum]
    exact iSup_le fun K ↦ (sum_le_sum_of_subset fun j hj ↦ mem_Icc.mpr <| by
      have := le_sup (f := Int.natAbs) hj; omega).trans
      (le_iSup (fun N : ℕ ↦ ∑ j ∈ symmIcc N, ENNReal.ofReal |ψ j * ε (t - j) ω|)
        (K.sup Int.natAbs))] at hω
  exact (show (fun j : ℤ ↦ ((Real.toNNReal |ψ j * ε (t - j) ω| : ℝ≥0) : ℝ)) =
    fun j : ℤ ↦ |ψ j * ε (t - j) ω| from funext fun _ ↦ Real.coe_toNNReal _ (abs_nonneg _)) ▸
    NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne)

/-- Minkowski `L^p` norm inequality for `twoSidedLinearProcess`. -/
theorem eLpNorm_twoSidedLinearProcess_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hε : IsTwoSidedIID ε P) (hεLp :
    MemLp (ε 0) p P) (hψ : Summable fun j : ℤ ↦ |ψ j|) (t : ℤ) : eLpNorm (twoSidedLinearProcess ψ ε
    t) p P ≤ (∑' j : ℤ, ENNReal.ofReal |ψ j|) * eLpNorm (ε 0) p P := by
  have hmeas (s : ℤ) : AEStronglyMeasurable (ε s) P :=
    (hε.identDistrib s).symm.aestronglyMeasurable_snd hεLp.aestronglyMeasurable
  let Q : ℕ → Ω → ℝ := fun N ω ↦ ∑ j ∈ symmIcc N, ψ j * ε (t - j) ω
  have hQ_meas (N : ℕ) : AEStronglyMeasurable (Q N) P :=
    aestronglyMeasurable_fun_sum _ fun j _ ↦ (hmeas (t - j)).const_mul (ψ j)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ Q N ω) atTop (nhds (twoSidedLinearProcess ψ ε t ω)) := by
    filter_upwards [ae_summable_twoSidedLinearProcess hp hε hεLp hψ t] with ω hω
    exact hω.of_abs.hasSum.comp (tendsto_atTop.mpr fun K ↦ eventually_atTop.mpr
      ⟨K.sup Int.natAbs, fun N hN _ hj ↦ mem_Icc.mpr <| by
        have := (le_sup (f := Int.natAbs) hj).trans hN; omega⟩)
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm hQ_meas _
    (aestronglyMeasurable_of_tendsto_ae atTop hQ_meas hlim) hlim).trans <|
    (liminf_le_liminf (Eventually.of_forall fun N ↦
      (eLpNorm_mono_real (hQ_meas N) fun _ ↦ abs_sum_le_sum_abs _ _).trans <|
        (eLpNorm_sum_lag_le hp hmeas (fun s ↦ ((hε.identDistrib s).eLpNorm_eq p).le) t _).trans
          (by gcongr; exact sum_le_tsum _))).trans_eq (liminf_const _)

/-- `L^p` integrability of `twoSidedLinearProcess` for `1 ≤ p` under `Summable |ψ|`. -/
theorem memLp_twoSidedLinearProcess {p : ℝ≥0∞} (hp : 1 ≤ p) (hε : IsTwoSidedIID ε P) (hεLp : MemLp
    (ε 0) p P) (hψ : Summable fun j : ℤ ↦ |ψ j|) (t : ℤ) : MemLp (twoSidedLinearProcess ψ ε t) p P
    :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).mpr <|
    lt_of_le_of_lt (eLpNorm_twoSidedLinearProcess_le hp hε hεLp hψ t)
      (ENNReal.mul_lt_top (tsum_abs_ne_top hψ).lt_top hεLp.eLpNorm_lt_top)

/-- `L^p` convergence of symmetric partial sums `∑_{|j| ≤ M} ψ j * ε (t - j)` to
`twoSidedLinearProcess`. -/
theorem tendsto_eLpNorm_twoSidedLinearProcess_sub_sum_Icc {p : ℝ≥0∞} (hp : 1 ≤ p) (hε :
    IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) p P) (hψ : Summable fun j : ℤ ↦ |ψ j|) (t : ℤ) :
    Tendsto (fun M : ℕ ↦ eLpNorm (fun ω ↦ twoSidedLinearProcess ψ ε t ω - ∑ j ∈ Icc (-(M : ℤ)) (M :
    ℤ), ψ j * ε (t - j) ω) p P) atTop (nhds 0) := by
  let ψ_tail (M : ℕ) (j : ℤ) : ℝ := if j ∈ symmIcc M then 0 else ψ j
  have hψ_tail (M : ℕ) : Summable fun j : ℤ ↦ |ψ_tail M j| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun j ↦ by dsimp only [ψ_tail]; split_ifs <;> simp) hψ
  have hbound (M : ℕ) : eLpNorm (fun ω ↦ twoSidedLinearProcess ψ ε t ω - ∑ j ∈ symmIcc M, ψ j * ε
      (t - j) ω) p P ≤ (∑' j : ℤ, ENNReal.ofReal |ψ_tail M j|) * eLpNorm (ε 0) p P := by
    have hae : (fun ω ↦ twoSidedLinearProcess ψ ε t ω - ∑ j ∈ symmIcc M, ψ j * ε (t - j) ω)
        =ᵐ[P] twoSidedLinearProcess (ψ_tail M) ε t := by
      filter_upwards [ae_summable_twoSidedLinearProcess hp hε hεLp hψ t] with ω hω
      rw [twoSidedLinearProcess_apply, twoSidedLinearProcess_apply,
        ← hω.of_abs.sum_add_tsum_compl (s := symmIcc M), add_sub_cancel_left,
        tsum_subtype (symmIcc M : Set ℤ)ᶜ (fun j : ℤ ↦ ψ j * ε (t - j) ω)]
      refine tsum_congr fun j ↦ ?_; simp only [ψ_tail, Set.indicator, Set.mem_compl_iff, mem_coe]
      by_cases hj : j ∈ symmIcc M <;> simp [hj]
    rw [eLpNorm_congr_ae hae]; exact eLpNorm_twoSidedLinearProcess_le hp hε hεLp (hψ_tail M) t
  have htend_real : Tendsto (fun M : ℕ ↦ ∑' j : ℤ, |ψ_tail M j|) atTop (nhds 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun M j ↦ |ψ_tail M j|) (g := fun _ : ℤ ↦ (0 : ℝ)) hψ
      (fun j ↦ tendsto_atTop_nhds.mpr fun U _ _ ↦ ⟨j.natAbs, fun M hM ↦ by
        rwa [show |ψ_tail M j| = 0 by
          dsimp only [ψ_tail]; rw [ite_eq_left (mem_Icc.mpr (by omega)), abs_zero]]⟩)
      (Eventually.of_forall fun M j ↦ by
        rw [Real.norm_eq_abs, abs_abs]; dsimp only [ψ_tail]; split_ifs <;> simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) hbound
  simp_rw [show ∀ M, (∑' j : ℤ, ENNReal.ofReal |ψ_tail M j|) =
    ENNReal.ofReal (∑' j : ℤ, |ψ_tail M j|) from fun M ↦
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) (hψ_tail M)).symm]
  rw [← zero_mul (eLpNorm (ε 0) p P), ← ENNReal.ofReal_zero]
  exact ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real)
    (Or.inr hεLp.eLpNorm_lt_top.ne)

private lemma tendsto_integral_prod {m : ℕ} (hm : 1 ≤ m) [IsProbabilityMeasure P] {U : ℕ → Fin m →
    Ω → ℂ} {V : Fin m → Ω → ℂ} (hU : ∀ M a, MemLp (U M a) (m : ℝ≥0∞) P) (hV : ∀ a, MemLp (V a) (m
    : ℝ≥0∞) P) (ht : ∀ a, Tendsto (fun M ↦ eLpNorm (U M a - V a) (m : ℝ≥0∞) P) atTop (nhds 0)) {B :
    Finset (Fin m)} (hB : B.Nonempty) : Tendsto (fun M ↦ ∫ ω, (∏ c ∈ B, U M c ω) ∂P) atTop (nhds
    (∫ ω, (∏ c ∈ B, V c ω) ∂P)) := by
  let G (r M : ℕ) (c : Fin m) : Ω → ℂ := if c.val < r then U M c else V c
  have hG (r M : ℕ) (c : Fin m) : MemLp (G r M c) (m : ℝ≥0∞) P := by
    by_cases hlt : c.val < r <;> [simpa [G, hlt] using hU M c; simpa [G, hlt] using hV c]
  suffices ∀ r ≤ m, Tendsto (fun M ↦ ∫ ω, (∏ c ∈ B, G r M c ω) ∂P) atTop
      (nhds (∫ ω, (∏ c ∈ B, V c ω) ∂P)) by simpa [G, Fin.is_lt] using this m le_rfl
  intro r hr; induction r with | zero => simp [G] | succ r ih =>
    have ih' := ih (Nat.le_of_succ_le hr); let j : Fin m := ⟨r, hr⟩
    by_cases hjB : j ∈ B
    · let W (M : ℕ) (c : Fin m) : Ω → ℂ := if c = j then U M j - V j else G r M c
      have hW (M : ℕ) (c : Fin m) : MemLp (W M c) (m : ℝ≥0∞) P := by
        by_cases hc : c = j; · subst hc; simpa [W] using (hU M j).sub (hV j)
        · simpa [W, hc] using hG r M c
      have hint (s M : ℕ) : Integrable (fun ω ↦ ∏ c ∈ B, G s M c ω) P := integrable_prod_of_memLp
        (S := univ) (fun c _ ↦ by rw [card_univ, Fintype.card_fin]; exact hG s M c)
        (subset_univ B) hB
      have heq (M : ℕ) : (∫ ω, (∏ c ∈ B, G (r + 1) M c ω) ∂P) -
          (∫ ω, (∏ c ∈ B, G r M c ω) ∂P) = ∫ ω, (∏ c ∈ B, W M c ω) ∂P := by
        rw [← integral_sub (hint (r + 1) M) (hint r M)]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only
        rw [← mul_prod_erase B _ hjB, ← mul_prod_erase B (fun c ↦ G r M c ω) hjB,
          ← mul_prod_erase B (fun c ↦ W M c ω) hjB,
          show ∏ c ∈ B.erase j, G (r + 1) M c ω = ∏ c ∈ B.erase j, G r M c ω from
            prod_congr rfl fun c hc ↦ by
              have : c.val ≠ r := fun h ↦ (ne_of_mem_erase hc) (Fin.ext h)
              by_cases hlt : c.val < r <;>
                simp [G, hlt, show c.val < r + 1 ↔ c.val < r by omega],
          show ∏ c ∈ B.erase j, W M c ω = ∏ c ∈ B.erase j, G r M c ω from
            prod_congr rfl fun c hc ↦ by simp [W, ne_of_mem_erase hc]]
        simp [G, W, j, sub_mul]
      let ub (M : ℕ) (c : Fin m) : ℝ := if c = j then (eLpNorm (U M j - V j) (m : ℝ≥0∞) P).toReal
        else (eLpNorm (V c) (m : ℝ≥0∞) P).toReal + (eLpNorm (U M c - V c) (m : ℝ≥0∞) P).toReal
      have hdiff : Tendsto (fun M ↦ (∫ ω, (∏ c ∈ B, G (r + 1) M c ω) ∂P) -
          ∫ ω, (∏ c ∈ B, G r M c ω) ∂P) atTop (nhds 0) := by
        simp_rw [heq]; refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero
          (g := fun M ↦ ∏ c ∈ B, ub M c) (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) ?_
        · have hle : ‖∫ ω, (∏ c ∈ B, W M c ω) ∂P‖ ≤ ∏ c ∈ B, (eLpNorm (W M c) (m : ℝ≥0∞)
              P).toReal := by simpa [card_univ, Fintype.card_fin] using
            norm_integral_prod_le_of_memLp (S := univ) (fun c _ ↦ by
              rw [card_univ, Fintype.card_fin]; exact hW M c) (subset_univ B) hB
          refine hle.trans (prod_le_prod₀ (fun _ _ ↦ ENNReal.toReal_nonneg) fun c _ ↦ ?_)
          by_cases hcj : c = j; · subst hcj; simp [W, ub]
          · simp only [W, G, ub, hcj, ↓reduceIte]; split_ifs with hlt
            · have hadd : eLpNorm (U M c) (m : ℝ≥0∞) P ≤
                  eLpNorm (V c) (m : ℝ≥0∞) P + eLpNorm (U M c - V c) (m : ℝ≥0∞) P := by
                simpa [sub_add_cancel] using
                  eLpNorm_add_le (μ := P) (f := V c) (g := U M c - V c) (Nat.one_le_cast.mpr hm)
              exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(hV c).eLpNorm_lt_top.ne,
                ((hU M c).sub (hV c)).eLpNorm_lt_top.ne⟩) hadd).trans_eq <| ENNReal.toReal_add
                (hV c).eLpNorm_lt_top.ne ((hU M c).sub (hV c)).eLpNorm_lt_top.ne
            · simp only [le_add_iff_nonneg_right, ENNReal.toReal_nonneg]
        · rw [show (0 : ℝ) = ∏ c ∈ B, if c = j then 0 else (eLpNorm (V c) (m : ℝ≥0∞) P).toReal + 0
            from (prod_eq_zero hjB (by simp)).symm]
          refine tendsto_finsetProd B fun c _ ↦ ?_; by_cases hcj : c = j
          · subst hcj; simp only [ub, ↓reduceIte]
            exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ht j)
          · simp only [ub, hcj, ↓reduceIte]
            exact tendsto_const_nhds.add ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (ht c))
      simpa using hdiff.add ih'
    · refine ih'.congr fun M ↦ integral_congr_ae (ae_of_all _ fun ω ↦ prod_congr rfl fun c hc ↦
        ?_)
      have : c.val ≠ r := fun h ↦ hjB ((Fin.ext h : c = j) ▸ hc)
      by_cases hlt : c.val < r <;> simp [G, hlt, show c.val < r + 1 ↔ c.val < r by omega]

private lemma tendsto_jointCumulant {m : ℕ} (hm : 1 ≤ m) [IsProbabilityMeasure P] {U : ℕ → Fin m →
    Ω → ℝ} {V : Fin m → Ω → ℝ} (hU_lp : ∀ M a, MemLp (U M a) (m : ℝ≥0∞) P) (hV_lp : ∀ a, MemLp (V
    a) (m : ℝ≥0∞) P) (htend : ∀ a, Tendsto (fun M ↦ eLpNorm (fun ω ↦ U M a ω - V a ω) (m : ℝ≥0∞)
    P) atTop (nhds 0)) : Tendsto (fun M ↦ jointCumulant univ (U M) P) atTop (nhds (jointCumulant
    univ V P)) := by
  have htC (a : Fin m) :
      Tendsto (fun M ↦ eLpNorm ((fun ω ↦ (U M a ω : ℂ)) - fun ω ↦ (V a ω : ℂ)) (m : ℝ≥0∞) P)
        atTop (nhds 0) := (htend a).congr fun M ↦ (eLpNorm_congr_norm_ae
    ((hU_lp M a).ofReal.aestronglyMeasurable.sub (hV_lp a).ofReal.aestronglyMeasurable)
    ((hU_lp M a).aestronglyMeasurable.sub (hV_lp a).aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
      rw [Pi.sub_apply, Pi.sub_apply, ← ofReal_sub, norm_real, Real.norm_eq_abs])).symm
  have hcum_c : Tendsto (fun M ↦ complexJointCumulant univ (fun a ω ↦ (U M a ω : ℂ)) P) atTop
      (nhds (complexJointCumulant univ (fun a ω ↦ (V a ω : ℂ)) P)) := by
    simp_rw [complexJointCumulant_eq_sum_finpartition]
    exact tendsto_finsetSum univ fun π _ ↦ Tendsto.const_mul _ <| tendsto_finsetProd π.parts
      fun B hB ↦ tendsto_integral_prod hm (fun M a ↦ (hU_lp M a).ofReal)
        (fun a ↦ (hV_lp a).ofReal) htC (π.nonempty_of_mem_parts hB)
  simp_rw [complexJointCumulant_ofReal_eq_jointCumulant] at hcum_c
  exact continuous_re.continuousAt.tendsto.comp hcum_c

/-- Joint multilinear cumulant convolution across a finite family of two-sided linear processes
driven by measurable transformations `η_a ∘ ε_s` of a common i.i.d. innovation sequence. -/
theorem jointCumulant_twoSidedLinearProcess_comp {m : ℕ} (hm : 1 ≤ m) {ε : ℤ → Ω → E}
    [IsProbabilityMeasure P] (hε : IsTwoSidedIID ε P) {η : Fin m → E → ℝ} (hη_meas : ∀ a : Fin m,
    Measurable (η a)) (hη_lp : ∀ a : Fin m, MemLp (fun ω ↦ η a (ε 0 ω)) (m : ℝ≥0∞) P) {ψ : Fin m →
    ℤ → ℝ} (hψ : ∀ a : Fin m, Summable fun j : ℤ ↦ |ψ a j|) (t : Fin m → ℤ) : jointCumulant univ
    (fun a : Fin m ↦ twoSidedLinearProcess (ψ a) (fun s ω ↦ η a (ε s ω)) (t a)) P = jointCumulant
    univ (fun a : Fin m ↦ fun ω ↦ η a (ε 0 ω)) P * ∑' v : ℤ, ∏ a : Fin m, ψ a (t a - v) := by
  have hm_lp : (1 : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hm
  let ηε (a : Fin m) (s : ℤ) (ω : Ω) : ℝ := η a (ε s ω)
  have hε_c (a : Fin m) : IsTwoSidedIID (ηε a) P := hε.comp (hη_meas a)
  have hlp (a : Fin m) (j : ℤ) : MemLp (ηε a (t a - j)) (m : ℝ≥0∞) P :=
    ((hε_c a).identDistrib (t a - j)).symm.memLp_snd (hη_lp a)
  let U (M : ℕ) (a : Fin m) (ω : Ω) : ℝ := ∑ j ∈ symmIcc M, ψ a j * ηε a (t a - j) ω
  have hlim_lhs := tendsto_jointCumulant hm (fun M a ↦ memLp_finsetSum _ fun j _ ↦
      (hlp a j).const_mul (ψ a j)) (fun a ↦ memLp_twoSidedLinearProcess hm_lp (hε_c a)
      (hη_lp a) (hψ a) (t a)) (fun a ↦ (tendsto_eLpNorm_twoSidedLinearProcess_sub_sum_Icc hm_lp
      (hε_c a) (hη_lp a) (hψ a) (t a)).congr fun M ↦ by
        rw [← eLpNorm_neg]; congr 1; funext _; exact neg_sub _ _)
  let ψM (M : ℕ) (a : Fin m) (j : ℤ) : ℝ := if j ∈ symmIcc M then ψ a j else 0
  let a0 : Fin m := ⟨0, hm⟩
  have hUM_eq (M : ℕ) : jointCumulant univ (U M) P = jointCumulant univ (fun a : Fin m ↦ ηε a 0) P
      * ∑' v : ℤ, ∏ a : Fin m, ψM M a (t a - v) := by
    classical
    apply ofReal_injective
    rw [← complexJointCumulant_ofReal_eq_jointCumulant, ofReal_mul,
      ← complexJointCumulant_ofReal_eq_jointCumulant, show (fun a ω ↦ (U M a ω : ℂ)) = fun a ω ↦
        ∑ j ∈ symmIcc M, (ψ a j : ℂ) * (ηε a (t a - j) ω : ℂ) by ext; simp [U, ofReal_sum],
      complexJointCumulant_finsetSum_of_memLp _ _ _ fun a j _ ↦ by
        rw [Fintype.card_fin]; exact (hlp a j).ofReal (K := ℂ)]
    let box : Finset (Fin m → ℤ) := Fintype.piFinset fun _ : Fin m ↦ symmIcc M
    let C₀ : ℂ := complexJointCumulant univ (fun a ω ↦ (ηε a 0 ω : ℂ)) P
    have hdiag (v : ℤ) : complexJointCumulant univ (fun a ω ↦ (ηε a v ω : ℂ)) P = C₀ := by
      dsimp only [C₀, ηε]; simp_rw [complexJointCumulant_ofReal_eq_jointCumulant]; congr 1
      simp only [jointCumulant_eq_sum_finpartition]
      exact sum_congr rfl fun _ _ ↦ congrArg _ <| prod_congr rfl fun B _ ↦
        ((hε.2 v).comp (measurable_prod B fun a _ ↦ hη_meas a)).integral_eq
    let vIcc : Finset ℤ := Icc (t a0 - (M : ℤ)) (t a0 + (M : ℤ))
    have hbij : (∑ f ∈ box, (∏ a, (ψ a (f a) : ℂ)) *
        complexJointCumulant univ (fun a ω ↦ (ηε a (t a - f a) ω : ℂ)) P) =
        ∑ v ∈ vIcc, (∏ a, (ψM M a (t a - v) : ℂ)) * C₀ := by
      rw [← sum_subset (filter_subset (fun f : Fin m → ℤ ↦ ∀ a b, t a - f a = t b - f b) box)
        fun f hf hnot ↦ ?_]
      · refine (sum_bij (fun f _ ↦ t a0 - f a0) (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ hEq ↦ ?_)
          (fun v hv ↦ ?_) (fun f hf ↦ ?_)).trans (sum_subset
          (filter_subset (fun v : ℤ ↦ ∀ a, t a - v ∈ symmIcc M) vIcc) fun v hv hnotV ↦ ?_)
        · obtain ⟨hfbox, hall⟩ := mem_filter.mp hf
          have ha0 := mem_Icc.mp (Fintype.mem_piFinset.mp hfbox a0)
          refine mem_filter.mpr ⟨mem_Icc.mpr (by omega), fun a ↦ ?_⟩
          have := hall a a0; rw [show t a - (t a0 - f a0) = f a by omega]
          exact Fintype.mem_piFinset.mp hfbox a
        · ext a; have := (mem_filter.mp hf₁).2 a a0; have := (mem_filter.mp hf₂).2 a a0; omega
        · exact ⟨fun a ↦ t a - v, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (mem_filter.mp hv).2,
            fun _ _ ↦ by ring⟩, by ring⟩
        · obtain ⟨hfbox, hall⟩ := mem_filter.mp hf
          rw [show (∏ a, (ψ a (f a) : ℂ)) = ∏ a, (ψM M a (t a - (t a0 - f a0)) : ℂ) from
              prod_congr rfl fun a _ ↦ by
                have := hall a a0; rw [show t a - (t a0 - f a0) = f a by omega]
                dsimp only [ψM]; rw [ite_eq_left (Fintype.mem_piFinset.mp hfbox a)],
            show (fun a ω ↦ (ηε a (t a - f a) ω : ℂ)) = fun a ω ↦ (ηε a (t a0 - f a0) ω : ℂ) from
              funext fun a ↦ funext fun _ ↦ by rw [hall a a0], hdiag]
        · obtain ⟨a, ha⟩ : ∃ a, t a - v ∉ symmIcc M := by
            by_contra hall; push Not at hall; exact hnotV (mem_filter.mpr ⟨hv, hall⟩)
          rw [prod_eq_zero (mem_univ a)
            (by dsimp only [ψM]; rw [ite_eq_right ha, ofReal_zero]), zero_mul]
      · obtain ⟨a, b, hab⟩ : ∃ a b, t a - f a ≠ t b - f b := by
          by_contra hall; push Not at hall; exact hnot (mem_filter.mpr ⟨hf, hall⟩)
        exact mul_eq_zero_of_right _ (complexJointCumulant_eq_zero_of_iIndepFun hε.1
          (fun s ↦ (hε.2 s).aemeasurable_fst) (fun c ↦ t c - f c)
          (fun c _ ↦ measurable_ofReal.comp (hη_meas c)) ⟨a, mem_univ a, b, mem_univ b, hab⟩)
    rw [hbij, ← sum_mul, mul_comm, ofReal_tsum]; congr 1
    rw [tsum_eq_sum (s := vIcc) fun v hv ↦ ?_]
    · exact sum_congr rfl fun _ _ ↦ by push_cast; rfl
    · rw [ofReal_eq_zero]; exact prod_eq_zero (mem_univ a0) <| by
        dsimp only [ψM]; exact ite_eq_right fun hmem ↦ hv (mem_Icc.mpr <| by
          have := mem_Icc.mp hmem; omega)
  have hmaj : Summable fun v : ℤ ↦ ∏ a : Fin m, |ψ a (t a - v)| := by
    refine Summable.of_nonneg_of_le (fun _ ↦ prod_nonneg fun _ _ ↦ abs_nonneg _) (fun v ↦ ?_)
      (((Equiv.subLeft (t a0)).summable_iff.mpr (hψ a0)).mul_left
        (∏ a ∈ univ.erase a0, ∑' j : ℤ, |ψ a j|))
    rw [← mul_prod_erase univ _ (mem_univ a0), mul_comm]
    exact mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun a _ ↦
      (hψ a).le_tsum (t a - v) fun _ _ ↦ abs_nonneg _) (abs_nonneg _)
  exact tendsto_nhds_unique (hlim_lhs.congr hUM_eq) <| Tendsto.const_mul _ (
    tendsto_tsum_of_dominated_convergence hmaj (fun v ↦ tendsto_atTop_nhds.mpr fun _ _ _ ↦
      ⟨univ.sup fun a : Fin m ↦ (t a - v).natAbs, fun M hM ↦ by
        rwa [show (∏ a : Fin m, ψM M a (t a - v)) = ∏ a : Fin m, ψ a (t a - v) from
          prod_congr rfl fun a _ ↦ ite_eq_left (mem_Icc.mpr <| by
            have := (le_sup (f := fun a : Fin m ↦ (t a - v).natAbs) (mem_univ a)).trans hM
            omega)]⟩) (Eventually.of_forall fun M v ↦ by
        rw [Real.norm_eq_abs, abs_prod]; exact prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun a _ ↦
          by dsimp only [ψM]; split_ifs <;> simp))

theorem complexJointCumulant_twoSidedLinearProcess_comp {m : ℕ} (hm : 1 ≤ m) {ε : ℤ → Ω → E}
    [IsProbabilityMeasure P] (hε : IsTwoSidedIID ε P) {η : Fin m → E → ℝ} (hη_meas : ∀ a : Fin m,
    Measurable (η a)) (hη_lp : ∀ a : Fin m, MemLp (fun ω ↦ η a (ε 0 ω)) (m : ℝ≥0∞) P) {ψ : Fin m →
    ℤ → ℝ} (hψ : ∀ a : Fin m, Summable fun j : ℤ ↦ |ψ a j|) (t : Fin m → ℤ) : complexJointCumulant
    univ (fun a : Fin m ↦ fun ω ↦ (twoSidedLinearProcess (ψ a) (fun s ω ↦ η a (ε s ω)) (t a) ω :
    ℂ)) P = complexJointCumulant univ (fun a : Fin m ↦ fun ω ↦ (η a (ε 0 ω) : ℂ)) P * ((∑' v : ℤ,
    ∏ a : Fin m, ψ a (t a - v) : ℝ) : ℂ) := by
  simp_rw [complexJointCumulant_ofReal_eq_jointCumulant]
  rw [← ofReal_mul, jointCumulant_twoSidedLinearProcess_comp hm hε hη_meas hη_lp hψ t]

theorem jointCumulant_finset_twoSidedLinearProcess_comp {ι : Type*} [DecidableEq ι] {S : Finset ι}
    (hS : S.Nonempty) {ε : ℤ → Ω → E} [IsProbabilityMeasure P] (hε : IsTwoSidedIID ε P) {η : ι → E
    → ℝ} (hη_meas : ∀ a ∈ S, Measurable (η a)) (hη_lp : ∀ a ∈ S, MemLp (fun ω ↦ η a (ε 0 ω))
    (S.card : ℝ≥0∞) P) {ψ : ι → ℤ → ℝ} (hψ : ∀ a ∈ S, Summable fun j : ℤ ↦ |ψ a j|) (t : ι → ℤ) :
    jointCumulant S (fun a : ι ↦ twoSidedLinearProcess (ψ a) (fun s ω ↦ η a (ε s ω)) (t a)) P =
    jointCumulant S (fun a : ι ↦ fun ω ↦ η a (ε 0 ω)) P * ∑' v : ℤ, ∏ a ∈ S, ψ a (t a - v) := by
  rw [jointCumulant_eq_univ S, jointCumulant_eq_univ S, jointCumulant_twoSidedLinearProcess_comp
    (one_le_card.mpr hS) hε (fun i ↦ hη_meas _ (S.equivFin.symm i).property)
    (fun i ↦ hη_lp _ (S.equivFin.symm i).property) (fun i ↦ hψ _ (S.equivFin.symm i).property)]
  congr 1; refine tsum_congr fun _ ↦ ?_; conv_rhs => rw [← map_equiv_eq S.equivFin.symm]; simp

theorem complexJointCumulant_finset_twoSidedLinearProcess_comp {ι : Type*} [DecidableEq ι] {S :
    Finset ι} (hS : S.Nonempty) {ε : ℤ → Ω → E} [IsProbabilityMeasure P] (hε : IsTwoSidedIID ε P)
    {η : ι → E → ℝ} (hη_meas : ∀ a ∈ S, Measurable (η a)) (hη_lp : ∀ a ∈ S, MemLp (fun ω ↦ η a (ε
    0 ω)) (S.card : ℝ≥0∞) P) {ψ : ι → ℤ → ℝ} (hψ : ∀ a ∈ S, Summable fun j : ℤ ↦ |ψ a j|) (t : ι →
    ℤ) : complexJointCumulant S (fun a : ι ↦ fun ω ↦ (twoSidedLinearProcess (ψ a) (fun s ω ↦ η a (ε
    s ω)) (t a) ω : ℂ)) P = complexJointCumulant S (fun a : ι ↦ fun ω ↦ (η a (ε 0 ω) : ℂ)) P *
    ((∑' v : ℤ, ∏ a ∈ S, ψ a (t a - v) : ℝ) : ℂ) := by
  simp_rw [complexJointCumulant_ofReal_eq_jointCumulant]
  rw [← ofReal_mul, jointCumulant_finset_twoSidedLinearProcess_comp hS hε hη_meas hη_lp hψ t]

/-- Moment stationarity up to order `r` for `twoSidedLinearProcess` with `ε 0 ∈ L^r(P)`. -/
theorem isMomentStationaryUpTo_twoSidedLinearProcess {r : ℕ} (hr : 1 ≤ r) [IsProbabilityMeasure P]
    (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) (r : ℝ≥0∞) P) (hψ : Summable fun j : ℤ ↦ |ψ j|) :
    IsMomentStationaryUpTo r (twoSidedLinearProcess ψ ε) P := by
  rw [isMomentStationaryUpTo_iff_isCumulantStationaryUpTo]
  refine ⟨fun t ↦ memLp_twoSidedLinearProcess (by exact_mod_cast hr) hε hεLp hψ t,
    fun m hm1 hmr h s ↦ ?_⟩
  have hεm : MemLp (ε 0) (m : ℝ≥0∞) P := hεLp.mono_exponent (Nat.cast_le.mpr hmr)
  change jointCumulant univ (fun j : Fin m ↦ twoSidedLinearProcess ψ (fun s ω ↦ id (ε s ω)) (s + h
    j)) P = jointCumulant univ (fun j : Fin m ↦ twoSidedLinearProcess ψ (fun s ω ↦ id (ε s ω)) (h
    j)) P
  rw [jointCumulant_twoSidedLinearProcess_comp hm1 hε (fun _ ↦ measurable_id) (fun _ ↦ hεm)
      (fun _ ↦ hψ) (fun j ↦ s + h j), jointCumulant_twoSidedLinearProcess_comp hm1 hε
      (fun _ ↦ measurable_id) (fun _ ↦ hεm) (fun _ ↦ hψ) h]
  congr 1; rw [← (Equiv.addLeft s).tsum_eq (fun v ↦ ∏ j : Fin m, ψ (s + h j - v))]
  exact tsum_congr fun _ ↦ prod_congr rfl fun _ _ ↦ by simp only [Equiv.coe_addLeft]; congr 1; ring

/-- Mean identity `∫ twoSidedLinearProcess ψ ε t = (∫ ε 0) * ∑' j, ψ j`. -/
theorem integral_twoSidedLinearProcess [IsProbabilityMeasure P] (hε : IsTwoSidedIID ε P) (hεLp :
    MemLp (ε 0) 1 P) (hψ : Summable fun j : ℤ ↦ |ψ j|) (t : ℤ) : ∫ ω, twoSidedLinearProcess ψ ε t
    ω ∂P = (∫ ω, ε 0 ω ∂P) * ∑' j : ℤ, ψ j := by
  have h1 := jointCumulant_twoSidedLinearProcess_comp (m := 1) le_rfl hε (fun _ ↦ measurable_id)
    (fun _ ↦ by simpa using hεLp) (fun _ ↦ hψ) (fun _ ↦ t)
  rw [show (univ : Finset (Fin 1)) = {0} from rfl, jointCumulant_singleton,
    jointCumulant_singleton] at h1
  simp only [id_eq, prod_singleton] at h1; rwa [← (Equiv.subLeft t).tsum_eq ψ]

/-- Autocumulant convolution identity for `twoSidedLinearProcess`. -/
theorem autocumulant_twoSidedLinearProcess [IsProbabilityMeasure P] (hε : IsTwoSidedIID ε P) (hεLp
    : MemLp (ε 0) ((k + 1 : ℕ) : ℝ≥0∞) P) (hψ : Summable fun j : ℤ ↦ |ψ j|) (h : Fin k → ℤ) :
    autocumulant (twoSidedLinearProcess ψ ε) P h = diagCumulant (k + 1) (ε 0) P * ∑' u : ℤ, ψ u *
    ∏ i : Fin k, ψ (u + h i) := by
  rw [autocumulant_def]; change jointCumulant univ (fun j : Fin (k + 1) ↦
    twoSidedLinearProcess ψ (fun s ω ↦ id (ε s ω)) ((Fin.cons 0 h : Fin (k + 1) → ℤ) j)) P = _
  rw [jointCumulant_twoSidedLinearProcess_comp (by omega) hε (fun _ ↦ measurable_id)
      (fun _ ↦ hεLp) (fun _ ↦ hψ) (Fin.cons 0 h), jointCumulant_const_eq_diagCumulant, card_univ,
    Fintype.card_fin]
  refine congrArg (diagCumulant (k + 1) (ε 0) P * ·) ?_; rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun _ ↦ ?_; rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Equiv.neg_apply, sub_neg_eq_add, add_comm, add_zero]

private lemma summable_pi_norm_prod {R : Type*} [NormedCommRing R] [CompleteSpace R] :
    ∀ {k : ℕ} (g : Fin k → ℤ → R), (∀ i : Fin k, Summable fun j : ℤ ↦ ‖g i j‖) →
      (Summable fun x : Fin k → ℤ ↦ ‖∏ i : Fin k, g i (x i)‖) ∧
        (∑' x : Fin k → ℤ, ∏ i : Fin k, g i (x i)) = ∏ i : Fin k, ∑' j : ℤ, g i j
  | 0, _, _ => ⟨summable_of_ne_finset_zero (s := univ) fun x hx ↦ absurd (mem_univ x) hx,
      by rw [tsum_fintype, univ_unique, sum_singleton]; simp⟩
  | k + 1, g, hg => by
    obtain ⟨ih_s, ih_eq⟩ := summable_pi_norm_prod (fun i : Fin k ↦ g i.succ) (fun i ↦ hg i.succ)
    let e : (Fin (k + 1) → ℤ) ≃ ℤ × (Fin k → ℤ) := ⟨fun x ↦ (x 0, fun i ↦ x i.succ),
      fun p ↦ Fin.cons p.1 p.2, fun _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j, fun _ ↦ rfl⟩
    refine ⟨e.symm.summable_iff.mp (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun p ↦ by dsimp only [Function.comp_apply, e]; rw [Fin.prod_univ_succ]
                    exact norm_mul_le _ _) ((hg 0).mul_of_nonneg ih_s (fun _ ↦ norm_nonneg _)
        (fun _ ↦ norm_nonneg _))), ?_⟩
    rw [← e.symm.tsum_eq, show (fun p : ℤ × (Fin k → ℤ) ↦ ∏ i : Fin (k + 1), g i (e.symm p i)) =
        fun p ↦ g 0 p.1 * ∏ i : Fin k, g i.succ (p.2 i) from funext fun _ ↦ by
        rw [Fin.prod_univ_succ]; rfl, ← tsum_mul_tsum_of_summable_norm (hg 0) ih_s, ih_eq,
      Fin.prod_univ_succ]

private def lagProdEquiv (k : ℕ) : ℤ × (Fin k → ℤ) ≃ ℤ × (Fin k → ℤ) where
  toFun p := (p.1, fun i : Fin k ↦ p.1 + p.2 i); invFun q := (q.1, fun i : Fin k ↦ q.2 i - q.1)
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp

private lemma summable_lag_prod {g₀ : ℤ → ℝ} {g : Fin k → ℤ → ℝ} (hg₀_nn : ∀ u : ℤ, 0 ≤ g₀ u)
    (hg_nn : ∀ (i : Fin k) (j : ℤ), 0 ≤ g i j) (hg₀ : Summable g₀) (hg : ∀ i : Fin k, Summable (g
    i)) : (Summable fun p : ℤ × (Fin k → ℤ) ↦ g₀ p.1 * ∏ i : Fin k, g i (p.1 + p.2 i)) ∧ (∑' p :
    ℤ × (Fin k → ℤ), g₀ p.1 * ∏ i : Fin k, g i (p.1 + p.2 i)) = (∑' u : ℤ, g₀ u) * ∏ i : Fin k, ∑'
    j : ℤ, g i j := by
  obtain ⟨hpi_s, hpi_eq⟩ := summable_pi_norm_prod (R := ℝ) g fun i ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hg_nn i _)] using hg i
  have hg₀n : Summable fun u : ℤ ↦ ‖g₀ u‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hg₀_nn _)] using hg₀
  refine ⟨(lagProdEquiv k).symm.summable_iff.mp ?_, ?_⟩
  · convert hg₀n.mul_of_nonneg hpi_s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) using 1
    ext p; dsimp only [Function.comp_apply, lagProdEquiv]
    rw [Real.norm_eq_abs, abs_of_nonneg (hg₀_nn p.1), Real.norm_eq_abs,
      abs_of_nonneg (prod_nonneg fun i _ ↦ hg_nn i _)]; simp
  · have hrew := (lagProdEquiv k).tsum_eq (fun p ↦ g₀ p.1 * ∏ i : Fin k, g i (p.2 i))
    dsimp only [lagProdEquiv, Equiv.coe_fn_mk] at hrew
    rw [hrew, ← tsum_mul_tsum_of_summable_norm hg₀n hpi_s, hpi_eq]

private lemma summable_tsum_snd {α β : Type*} {f : α × β → ℝ} (hf : Summable f) : (Summable fun
    b : β ↦ ∑' a : α, f (a, b)) ∧ (∑' b : β, ∑' a : α, f (a, b)) = ∑' p : α × β, f p :=
  have hfib := hf.prod_symm.hasSum.prod_fiberwise fun b : β ↦
    (hf.comp_injective (Prod.mk_left_injective b)).hasSum
  ⟨hfib.summable, hfib.tsum_eq.trans ((Equiv.prodComm β α).tsum_eq f)⟩

private lemma summable_lag_abs (hψ : Summable fun j : ℤ ↦ |ψ j|) : (Summable fun p : ℤ × (Fin k →
    ℤ) ↦ |ψ p.1| * ∏ i : Fin k, |ψ (p.1 + p.2 i)|) ∧ (∑' p : ℤ × (Fin k → ℤ), |ψ p.1| * ∏ i : Fin
    k, |ψ (p.1 + p.2 i)|) = (∑' j : ℤ, |ψ j|) ^ (k + 1) := by
  obtain ⟨hs, heq⟩ := summable_lag_prod (g₀ := fun u ↦ |ψ u|) (g := fun _ u ↦ |ψ u|)
    (fun _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _) hψ (fun _ : Fin k ↦ hψ)
  exact ⟨hs, by simpa only [prod_const, card_univ, Fintype.card_fin, pow_succ'] using heq⟩

private lemma abs_autocumulant_le [IsProbabilityMeasure P] (hε : IsTwoSidedIID ε P) (hεLp : MemLp
    (ε 0) ((k + 1 : ℕ) : ℝ≥0∞) P) (hψ : Summable fun j : ℤ ↦ |ψ j|) (h : Fin k → ℤ) : |autocumulant
    (twoSidedLinearProcess ψ ε) P h| ≤ |diagCumulant (k + 1) (ε 0) P| * ∑' u : ℤ, |ψ u| * ∏ i : Fin
    k, |ψ (u + h i)| := by
  rw [autocumulant_twoSidedLinearProcess hε hεLp hψ h, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hinner : Summable fun u : ℤ ↦ |ψ u| * ∏ i : Fin k, |ψ (u + h i)| :=
    ((summable_lag_abs hψ).1.comp_injective (Prod.mk_left_injective h)).congr fun _ ↦ rfl
  rw [← Real.norm_eq_abs]
  exact ((norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs, abs_mul, abs_prod] using
    hinner)).trans_eq (tsum_congr fun _ ↦ by simp only [Real.norm_eq_abs, abs_mul, abs_prod]))

theorem summable_abs_autocumulant_twoSidedLinearProcess [IsProbabilityMeasure P] (hε :
    IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) ((k + 1 : ℕ) : ℝ≥0∞) P) (hψ : Summable fun j : ℤ ↦ |ψ
    j|) : Summable fun h : Fin k → ℤ ↦ |autocumulant (twoSidedLinearProcess ψ ε) P h| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_autocumulant_le hε hεLp hψ)
    ((summable_tsum_snd (summable_lag_abs hψ).1).1.mul_left _)

theorem cumulantZeroNorm_twoSidedLinearProcess_le [IsProbabilityMeasure P] (hε : IsTwoSidedIID ε P)
    (hεLp : MemLp (ε 0) ((k + 1 : ℕ) : ℝ≥0∞) P) (hψ : Summable fun j : ℤ ↦ |ψ j|) :
    cumulantZeroNorm k (twoSidedLinearProcess ψ ε) P ≤ |diagCumulant (k + 1) (ε 0) P| * (∑' j : ℤ,
    |ψ j|) ^ (k + 1) := by
  obtain ⟨hlag_s, hlag_eq⟩ := summable_lag_abs (k := k) hψ
  obtain ⟨hfib_s, hfib_eq⟩ := summable_tsum_snd hlag_s; rw [cumulantZeroNorm_def]
  exact (Summable.tsum_le_tsum (abs_autocumulant_le hε hεLp hψ)
    (summable_abs_autocumulant_twoSidedLinearProcess hε hεLp hψ) (hfib_s.mul_left _)).trans_eq
    (by rw [tsum_mul_left, hfib_eq, hlag_eq])

/-- Transfer-function factorization of `polyspectralDensity` for `twoSidedLinearProcess`. -/
theorem polyspectralDensity_twoSidedLinearProcess [IsProbabilityMeasure P] (hε : IsTwoSidedIID ε P)
    (hεLp : MemLp (ε 0) ((k + 1 : ℕ) : ℝ≥0∞) P) (hψ : Summable fun j : ℤ ↦ |ψ j|) (θ : Fin k → ℝ) :
    polyspectralDensity (twoSidedLinearProcess ψ ε) P θ = (diagCumulant (k + 1) (ε 0) P : ℂ) *
    filterTransferFun ψ (-∑ j : Fin k, θ j) * ∏ j : Fin k, filterTransferFun ψ (θ j) := by
  let g₀ (u : ℤ) : ℂ := (ψ u : ℂ) * cexp (-I * ↑u * ↑(-∑ j : Fin k, θ j))
  let g (i : Fin k) (j : ℤ) : ℂ := (ψ j : ℂ) * cexp (-I * ↑j * ↑(θ i))
  obtain ⟨hpi_s, hpi_eq⟩ := summable_pi_norm_prod (R := ℂ) g fun i ↦ by
    simpa only [g, norm_transfer_term] using hψ
  have hg₀_s : Summable fun u : ℤ ↦ ‖g₀ u‖ := by simpa only [g₀, norm_transfer_term] using hψ
  let F (p : ℤ × (Fin k → ℤ)) : ℂ := (ψ p.1 : ℂ) * (∏ i : Fin k, (ψ (p.1 + p.2 i) : ℂ)) *
    cexp (-I * ∑ i : Fin k, (p.2 i : ℂ) * (θ i : ℂ))
  have hF_eq : (fun p : ℤ × (Fin k → ℤ) ↦
      g₀ (lagProdEquiv k p).1 * ∏ i : Fin k, g i ((lagProdEquiv k p).2 i)) = F := by
    ext p; dsimp only [g₀, g, lagProdEquiv, Equiv.coe_fn_mk, F]
    rw [prod_mul_distrib, ← exp_sum, mul_mul_mul_comm, ← exp_add]; congr 2; push_cast
    rw [← sum_neg_distrib, mul_sum, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hF_norm : Summable fun p : ℤ × (Fin k → ℤ) ↦ ‖F p‖ :=
    (lagProdEquiv k).symm.summable_iff.mp <| by
      convert hg₀_s.mul_of_nonneg hpi_s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) using 1
      ext p; simp only [Function.comp_apply, ← hF_eq, Equiv.apply_symm_apply, norm_mul, norm_prod,
        g₀, g]
  have hrew := (lagProdEquiv k).tsum_eq (fun p ↦ g₀ p.1 * ∏ i : Fin k, g i (p.2 i))
  dsimp only [lagProdEquiv, Equiv.coe_fn_mk] at hrew
  rw [polyspectralDensity_def, mul_assoc, filterTransferFun_def]; simp_rw [filterTransferFun_def]
  change _ = (diagCumulant (k + 1) (ε 0) P : ℂ) * ((∑' u : ℤ, g₀ u) * ∏ i : Fin k, ∑' j : ℤ, g i j)
  have hprod_eq : (∑' p : ℤ × (Fin k → ℤ), g₀ p.1 * ∏ i : Fin k, g i (p.2 i)) =
      (∑' u : ℤ, g₀ u) * ∏ i : Fin k, ∑' j : ℤ, g i j := by
    rw [← hpi_eq, ← tsum_mul_tsum_of_summable_norm hg₀_s hpi_s]
  rw [← hprod_eq, hrew.symm.trans (tsum_congr fun p ↦ congrFun hF_eq p),
    ← ((hF_norm.prod_symm.of_norm.hasSum.prod_fiberwise fun b ↦
      (hF_norm.of_norm.comp_injective (Prod.mk_left_injective b)).hasSum).tsum_eq.trans
      ((Equiv.prodComm (Fin k → ℤ) ℤ).tsum_eq F)), ← tsum_mul_left]
  refine tsum_congr fun h ↦ ?_
  rw [autocumulant_twoSidedLinearProcess hε hεLp hψ h, ofReal_mul, ofReal_tsum, mul_assoc,
    ← tsum_mul_right]; refine congrArg _ (tsum_congr fun _ ↦ ?_); dsimp only [F]; push_cast; rfl

theorem summable_abs_of_summable_int_abs_mul (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|) :
    Summable fun j : ℤ ↦ |ψ j| := by
  have h0 : Summable fun j : ℤ ↦ if j = 0 then |ψ 0| else (0 : ℝ) :=
    summable_of_ne_finset_zero (s := {0}) fun _ hj ↦ ite_eq_right (mt mem_singleton.mpr hj)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun j ↦ ?_) (h0.add hψ1)
  by_cases hj : j = 0; · subst hj; simp
  · rw [ite_eq_right hj, zero_add]; exact le_mul_of_one_le_left (abs_nonneg _)
      (by exact_mod_cast Int.one_le_abs hj)

private lemma coord_autocumulant_le [IsProbabilityMeasure P] (hε : IsTwoSidedIID ε P) (hεLp :
    MemLp (ε 0) ((k + 1 : ℕ) : ℝ≥0∞) P) (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j|) (m₀ : Fin k)
    : (Summable fun h : Fin k → ℤ ↦ |(h m₀ : ℝ) * autocumulant (twoSidedLinearProcess ψ ε) P h|) ∧
    (∑' h : Fin k → ℤ, |(h m₀ : ℝ) * autocumulant (twoSidedLinearProcess ψ ε) P h|) ≤ 2 *
    |diagCumulant (k + 1) (ε 0) P| * (∑' j : ℤ, |ψ j|) ^ k * (∑' j : ℤ, |(j : ℝ)| * |ψ j|) := by
  have hψ := summable_abs_of_summable_int_abs_mul hψ1; let κ := |diagCumulant (k + 1) (ε 0) P|
  let g (i : Fin k) (j : ℤ) : ℝ := if i = m₀ then |(j : ℝ)| * |ψ j| else |ψ j|
  obtain ⟨hlag1, heq1⟩ := summable_lag_prod (g₀ := fun u ↦ |ψ u|) (g := g) (fun _ ↦ abs_nonneg _)
    (fun _ _ ↦ by dsimp only [g]; split_ifs <;> positivity) hψ
    (fun _ ↦ by dsimp only [g]; split_ifs; exacts [hψ1, hψ])
  obtain ⟨hlag2, heq2⟩ := summable_lag_prod (g₀ := fun u ↦ |(u : ℝ)| * |ψ u|)
    (g := fun _ u ↦ |ψ u|) (fun _ ↦ by positivity) (fun _ _ ↦ abs_nonneg _) hψ1 (fun _ ↦ hψ)
  obtain ⟨hfib1_s, hfib1_eq⟩ := summable_tsum_snd hlag1
  obtain ⟨hfib2_s, hfib2_eq⟩ := summable_tsum_snd hlag2
  have hpt (h : Fin k → ℤ) : |(h m₀ : ℝ) * autocumulant (twoSidedLinearProcess ψ ε) P h| ≤ κ *
      ((∑' u : ℤ, |ψ u| * ∏ i, g i (u + h i)) +
        ∑' u : ℤ, (|(u : ℝ)| * |ψ u|) * ∏ i : Fin k, |ψ (u + h i)|) := by
    have hin1 : Summable fun u : ℤ ↦ |ψ u| * ∏ i : Fin k, g i (u + h i) :=
      (hlag1.comp_injective (Prod.mk_left_injective h)).congr fun _ ↦ rfl
    have hin2 : Summable fun u : ℤ ↦ (|(u : ℝ)| * |ψ u|) * ∏ i : Fin k, |ψ (u + h i)| :=
      (hlag2.comp_injective (Prod.mk_left_injective h)).congr fun _ ↦ rfl
    rw [abs_mul, mul_comm]
    refine (mul_le_mul_of_nonneg_right (abs_autocumulant_le hε hεLp hψ h) (abs_nonneg _)).trans ?_
    rw [mul_assoc, ← tsum_mul_right, ← hin1.tsum_add hin2]
    refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun u ↦ ?_)
      (((summable_lag_abs hψ).1.comp_injective (Prod.mk_left_injective h)).mul_right _)
      (hin1.add hin2)) (abs_nonneg _)
    have htri : |(h m₀ : ℝ)| ≤ |((u + h m₀ : ℤ) : ℝ)| + |(u : ℝ)| := by
      rw [show (h m₀ : ℝ) = ↑(u + h m₀) - ↑u by push_cast; ring]; exact abs_sub _ _
    refine (mul_le_mul_of_nonneg_left htri (by positivity)).trans_eq ?_
    rw [← mul_prod_erase univ (fun i ↦ |ψ (u + h i)|) (mem_univ m₀),
      ← mul_prod_erase univ (fun i ↦ g i (u + h i)) (mem_univ m₀),
      show (∏ i ∈ univ.erase m₀, g i (u + h i)) = ∏ i ∈ univ.erase m₀, |ψ (u + h i)| from
        prod_congr rfl fun _ hi ↦ by simp [g, ne_of_mem_erase hi]]
    simp only [g, ↓reduceIte]; ring
  have hsum_f := (hfib1_s.add hfib2_s).mul_left κ
  have hsumm := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hpt hsum_f
  refine ⟨hsumm, (Summable.tsum_le_tsum hpt hsumm hsum_f).trans_eq ?_⟩
  rw [tsum_mul_left, hfib1_s.tsum_add hfib2_s, hfib1_eq, hfib2_eq, heq1,
    ← mul_prod_erase univ _ (mem_univ m₀),
    show (∏ i ∈ univ.erase m₀, ∑' j : ℤ, g i j) = ∏ _ ∈ univ.erase m₀, ∑' j : ℤ, |ψ j| from
      prod_congr rfl fun _ hi ↦ by simp [g, ne_of_mem_erase hi],
    prod_const, card_erase_of_mem (mem_univ m₀), heq2, prod_const, card_univ, Fintype.card_fin]
  simp only [g, κ, ↓reduceIte]; rcases k with _ | _; · exact Fin.elim0 m₀
  simp only [Nat.add_sub_cancel, pow_succ]; ring

/-- Brillinger first-moment lag summability for `twoSidedLinearProcess` under
`Summable (fun j ↦ |j| * |ψ j|)`. -/
theorem hasCumulantFirstMoment_twoSidedLinearProcess [IsProbabilityMeasure P] (hε : IsTwoSidedIID
    ε P) (hεLp : MemLp (ε 0) ((k + 1 : ℕ) : ℝ≥0∞) P) (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ
    j|) : HasCumulantFirstMoment k (twoSidedLinearProcess ψ ε) P := fun m₀ ↦ (coord_autocumulant_le
    hε hεLp hψ1 m₀).1

theorem cumulantFirstMomentNorm_twoSidedLinearProcess_le [IsProbabilityMeasure P] (hε :
    IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) ((k + 1 : ℕ) : ℝ≥0∞) P) (hψ1 : Summable fun j : ℤ ↦ |(j
    : ℝ)| * |ψ j|) : cumulantFirstMomentNorm k (twoSidedLinearProcess ψ ε) P ≤ 2 * (k : ℝ) *
    |diagCumulant (k + 1) (ε 0) P| * (∑' j : ℤ, |ψ j|) ^ k * (∑' j : ℤ, |(j : ℝ)| * |ψ j|) := by
  rw [cumulantFirstMomentNorm_eq_sum_tsum (hasCumulantFirstMoment_twoSidedLinearProcess hε hεLp
    hψ1)]; exact (sum_le_sum fun m₀ _ ↦ (coord_autocumulant_le hε hεLp hψ1 m₀).2).trans_eq
    (by simp [mul_assoc, mul_comm])
end TwoSidedLinearProcess
end ProbabilityTheory
