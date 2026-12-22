/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Basic.Real.Pointwise
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Liao's Semicontinuity Criterion and Real-Valued Essential Extrema

Real-valued essential infimum, supremum, and oscillation on measurable subsets (`essInfOnReal`,
`essSupOnReal`, `essOscOn`), local essential boundedness (`LocallyEssBddBelowOn`,
`LocallyEssBddAboveOn`), lower and upper semicontinuous regularizations (`lscReg`, `uscReg`),
Lebesgue points (`lebesguePointSet`), Liao's Property $(\mathcal{D})$ (`SatisfiesPropertyD`),
and Liao's semicontinuity theorem recovering $u = u_*$ at every Lebesgue point and almost
everywhere on open domains.

## Main declarations

* `TauCeti.PDE.essInfOnReal`, `TauCeti.PDE.essSupOnReal`, `TauCeti.PDE.essOscOn`,
  `TauCeti.PDE.LocallyEssBddBelowOn`, `TauCeti.PDE.LocallyEssBddAboveOn`: real-valued essential
  extrema, oscillation, and local essential boundedness predicates with guarded calculus API.
* `TauCeti.PDE.lscReg`, `TauCeti.PDE.uscReg`, `TauCeti.PDE.lebesguePointSet`: semicontinuous
  regularizations, radial convergence, semicontinuity, and almost-everywhere Lebesgue points.
* `TauCeti.PDE.SatisfiesPropertyD`,
  `TauCeti.PDE.eq_lscReg_on_lebesguePointSet_of_satisfiesPropertyD`,
  `TauCeti.PDE.lscReg_ae_eq_of_satisfiesPropertyD`,
  `TauCeti.PDE.eq_uscReg_on_lebesguePointSet_of_satisfiesPropertyD_neg`,
  `TauCeti.PDE.uscReg_ae_eq_of_satisfiesPropertyD_neg`: Liao's Property $(\mathcal{D})$ and
  lower/upper semicontinuity representation theorems.
* `TauCeti.PDE.satisfiesPropertyD_of_uniformContinuousOn`,
  `TauCeti.PDE.lscReg_eq_self_of_continuousOn`, `TauCeti.PDE.not_locallyEssBddAboveOn_inv_norm`,
  `TauCeti.PDE.not_locallyEssBddBelowOn_neg_inv_norm`, `TauCeti.PDE.liaoContinuousWitness`,
  `TauCeti.PDE.liaoStepWitness`, `TauCeti.PDE.liaoNonPropertyDWitness`: general and concrete
  positive and negative witnesses.

## References

* Prashanta Garain, Juha Kinnunen, *On the regularity theory for mixed local and nonlocal
  quasilinear elliptic equations*, arXiv:2102.13365 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Pointwise Topology

namespace TauCeti.PDE

/-! ### Real-Valued Essential Infimum, Supremum, and Oscillation -/

section EssInfSupReal

variable {E : Type*} [MeasureSpace E]

/-- Real-valued essential infimum of `u : E → ℝ` on `S : Set E` with respect to `volume`. -/
def essInfOnReal (S : Set E) (u : E → ℝ) : ℝ :=
  sSup {c : ℝ | ∀ᵐ x ∂volume.restrict S, c ≤ u x}

/-- Definitional unfolding of `essInfOnReal`. -/
theorem essInfOnReal_def (S : Set E) (u : E → ℝ) :
    essInfOnReal S u = sSup {c : ℝ | ∀ᵐ x ∂volume.restrict S, c ≤ u x} := by rfl

/-- Real-valued essential supremum of `u : E → ℝ` on `S : Set E` with respect to `volume`. -/
def essSupOnReal (S : Set E) (u : E → ℝ) : ℝ :=
  sInf {c : ℝ | ∀ᵐ x ∂volume.restrict S, u x ≤ c}

/-- Definitional unfolding of `essSupOnReal`. -/
theorem essSupOnReal_def (S : Set E) (u : E → ℝ) :
    essSupOnReal S u = sInf {c : ℝ | ∀ᵐ x ∂volume.restrict S, u x ≤ c} := by rfl

/-- Real-valued essential oscillation `essSupOnReal S u - essInfOnReal S u` on `S`. -/
def essOscOn (S : Set E) (u : E → ℝ) : ℝ :=
  essSupOnReal S u - essInfOnReal S u

/-- Definitional unfolding of `essOscOn`. -/
theorem essOscOn_def (S : Set E) (u : E → ℝ) :
    essOscOn S u = essSupOnReal S u - essInfOnReal S u := by rfl

private lemma bddAbove_essInfSet {S : Set E} (hS : volume S ≠ 0) (u : E → ℝ) :
    BddAbove {c : ℝ | ∀ᵐ x ∂volume.restrict S, c ≤ u x} := by
  have : (ae (volume.restrict S)).NeBot := ae_restrict_neBot.mpr hS
  by_contra hnot
  have hall : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict S, (n : ℝ) ≤ u x := fun n ↦ by
    obtain ⟨c, hc, hnc⟩ := not_bddAbove_iff.mp hnot n
    exact hc.mono fun _ hx ↦ hnc.le.trans hx
  obtain ⟨x, hx⟩ := (ae_all_iff.mpr hall).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (u x)
  exact (hn.trans_le (hx n)).false

private lemma bddBelow_essSupSet {S : Set E} (hS : volume S ≠ 0) (u : E → ℝ) :
    BddBelow {c : ℝ | ∀ᵐ x ∂volume.restrict S, u x ≤ c} := by
  have : (ae (volume.restrict S)).NeBot := ae_restrict_neBot.mpr hS
  by_contra hnot
  have hall : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict S, u x ≤ -(n : ℝ) := fun n ↦ by
    obtain ⟨c, hc, hcn⟩ := not_bddBelow_iff.mp hnot (-(n : ℝ))
    exact hc.mono fun _ hx ↦ hx.trans hcn.le
  obtain ⟨x, hx⟩ := (ae_all_iff.mpr hall).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (-u x)
  linarith [hx n]

/-- If `u` is essentially bounded below on `S`, then `essInfOnReal S u ≤ u x` almost everywhere
on `S`. -/
theorem essInfOnReal_ae_le {S : Set E} {u : E → ℝ}
    (hlo : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict S, m ≤ u x) :
    ∀ᵐ x ∂volume.restrict S, essInfOnReal S u ≤ u x := by
  by_cases hS : volume S = 0
  · rw [Measure.restrict_eq_zero.mpr hS]; simp
  · let A : Set ℝ := {c : ℝ | ∀ᵐ x ∂volume.restrict S, c ≤ u x}
    have hne : A.Nonempty := hlo
    have hseq : ∀ k : ℕ, ∀ᵐ x ∂volume.restrict S,
        essInfOnReal S u - 1 / ((k : ℝ) + 1) ≤ u x := fun k ↦ by
      have hlt : essInfOnReal S u - 1 / ((k : ℝ) + 1) < sSup A := by
        rw [essInfOnReal_def]
        linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
      obtain ⟨c, hc, hltc⟩ := exists_lt_of_lt_csSup hne hlt
      exact hc.mono fun _ hx ↦ hltc.le.trans hx
    filter_upwards [ae_all_iff.mpr hseq] with x hx
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    linarith [hx k]

/-- An almost-everywhere lower bound on a non-null set `S` bounds `essInfOnReal S u` below. -/
theorem le_essInfOnReal_of_ae_le {S : Set E} {u : E → ℝ} {c : ℝ}
    (hS : volume S ≠ 0) (hc : ∀ᵐ x ∂volume.restrict S, c ≤ u x) :
    c ≤ essInfOnReal S u :=
  le_csSup (bddAbove_essInfSet hS u) hc

/-- Characterization of lower bounds on `essInfOnReal S u` for non-null `S` when `u` is
essentially bounded below on `S`. -/
theorem le_essInfOnReal_iff {S : Set E} {u : E → ℝ} {c : ℝ}
    (hS : volume S ≠ 0) (hlo : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict S, m ≤ u x) :
    c ≤ essInfOnReal S u ↔ ∀ᵐ x ∂volume.restrict S, c ≤ u x :=
  ⟨fun hc ↦ (essInfOnReal_ae_le hlo).mono fun _ hx ↦ hc.trans hx,
    le_essInfOnReal_of_ae_le hS⟩

/-- Negation duality between `essInfOnReal` and `essSupOnReal`. -/
@[simp] theorem essInfOnReal_neg_eq_neg_essSupOnReal (S : Set E) (u : E → ℝ) :
    essInfOnReal S (-u) = -essSupOnReal S u := by
  have hset : {c : ℝ | ∀ᵐ x ∂volume.restrict S, c ≤ (-u) x} =
      -{c : ℝ | ∀ᵐ x ∂volume.restrict S, u x ≤ c} := by
    ext c; simp only [Set.mem_neg, Set.mem_ofPred_eq, Pi.neg_apply, le_neg]
  rw [essInfOnReal_def, essSupOnReal_def, hset, Real.sSup_neg]

/-- Negation duality between `essSupOnReal` and `essInfOnReal`. -/
@[simp] theorem essSupOnReal_neg_eq_neg_essInfOnReal (S : Set E) (u : E → ℝ) :
    essSupOnReal S (-u) = -essInfOnReal S u := by
  have h := essInfOnReal_neg_eq_neg_essSupOnReal S (-u)
  rw [neg_neg] at h; linarith

/-- If `u` is essentially bounded above on `S`, then `u x ≤ essSupOnReal S u` almost everywhere
on `S`. -/
theorem ae_le_essSupOnReal {S : Set E} {u : E → ℝ}
    (hup : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict S, u x ≤ M) :
    ∀ᵐ x ∂volume.restrict S, u x ≤ essSupOnReal S u := by
  have hlo : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict S, m ≤ (-u) x :=
    ⟨-hup.choose, hup.choose_spec.mono fun _ hx ↦ neg_le_neg hx⟩
  filter_upwards [essInfOnReal_ae_le hlo] with x hx
  rw [essInfOnReal_neg_eq_neg_essSupOnReal] at hx
  exact le_of_neg_le_neg hx

/-- An almost-everywhere upper bound on a non-null set `S` bounds `essSupOnReal S u` above. -/
theorem essSupOnReal_le_of_ae_le {S : Set E} {u : E → ℝ} {c : ℝ}
    (hS : volume S ≠ 0) (hc : ∀ᵐ x ∂volume.restrict S, u x ≤ c) :
    essSupOnReal S u ≤ c :=
  csInf_le (bddBelow_essSupSet hS u) hc

/-- Characterization of upper bounds on `essSupOnReal S u` for non-null `S` when `u` is
essentially bounded above on `S`. -/
theorem essSupOnReal_le_iff {S : Set E} {u : E → ℝ} {c : ℝ}
    (hS : volume S ≠ 0) (hup : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict S, u x ≤ M) :
    essSupOnReal S u ≤ c ↔ ∀ᵐ x ∂volume.restrict S, u x ≤ c :=
  ⟨fun hc ↦ (ae_le_essSupOnReal hup).mono fun _ hx ↦ hx.trans hc,
    essSupOnReal_le_of_ae_le hS⟩

/-- Ordering `essInfOnReal S u ≤ essSupOnReal S u` on a positive-measure set `S` when `u` is
essentially bounded on `S`. -/
theorem essInfOnReal_le_essSupOnReal {S : Set E} {u : E → ℝ}
    (hS : 0 < volume S)
    (hlo : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict S, m ≤ u x)
    (hup : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict S, u x ≤ M) :
    essInfOnReal S u ≤ essSupOnReal S u := by
  have : (ae (volume.restrict S)).NeBot := ae_restrict_neBot.mpr hS.ne'
  obtain ⟨x, h1, h2⟩ := ((essInfOnReal_ae_le hlo).and (ae_le_essSupOnReal hup)).exists
  exact h1.trans h2

/-- Nonnegativity of `essOscOn S u` on a positive-measure set `S` for essentially bounded `u`. -/
theorem essOscOn_nonneg {S : Set E} {u : E → ℝ}
    (hS : 0 < volume S)
    (hlo : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict S, m ≤ u x)
    (hup : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict S, u x ≤ M) :
    0 ≤ essOscOn S u :=
  sub_nonneg.mpr (essInfOnReal_le_essSupOnReal hS hlo hup)

/-- Essential infimum of a constant function on a non-null set. -/
theorem essInfOnReal_const {S : Set E} (hS : volume S ≠ 0) (c : ℝ) :
    essInfOnReal S (fun _ ↦ c) = c := by
  refine le_antisymm ?_ (le_essInfOnReal_of_ae_le hS (Eventually.of_forall fun _ ↦ le_rfl))
  have : (ae (volume.restrict S)).NeBot := ae_restrict_neBot.mpr hS
  obtain ⟨_, hx⟩ := (essInfOnReal_ae_le (S := S) (u := fun _ ↦ c)
    ⟨c, Eventually.of_forall fun _ ↦ le_rfl⟩).exists
  exact hx

/-- Essential supremum of a constant function on a non-null set. -/
theorem essSupOnReal_const {S : Set E} (hS : volume S ≠ 0) (c : ℝ) :
    essSupOnReal S (fun _ ↦ c) = c := by
  have h := essInfOnReal_const hS (-c)
  have hneg := essInfOnReal_neg_eq_neg_essSupOnReal S (fun _ ↦ c)
  change essInfOnReal S (fun _ ↦ -c) = -essSupOnReal S (fun _ ↦ c) at hneg
  linarith

/-- Essential oscillation of a constant function vanishes. -/
@[simp] theorem essOscOn_const (S : Set E) (c : ℝ) :
    essOscOn S (fun _ ↦ c) = 0 := by
  by_cases hS : volume S = 0
  · simp [essOscOn_def, essSupOnReal_def, essInfOnReal_def, Measure.restrict_eq_zero.mpr hS]
  · rw [essOscOn_def, essSupOnReal_const hS, essInfOnReal_const hS, sub_self]

/-- Congruence of `essInfOnReal` under almost-everywhere equality on `S`. -/
theorem essInfOnReal_congr_ae {S : Set E} {u₁ u₂ : E → ℝ}
    (h : u₁ =ᵐ[volume.restrict S] u₂) : essInfOnReal S u₁ = essInfOnReal S u₂ := by
  refine congrArg sSup (Set.ext fun c ↦ ?_)
  exact ⟨fun hc ↦ (hc.and h).mono fun _ ⟨h1, h2⟩ ↦ h2 ▸ h1,
    fun hc ↦ (hc.and h.symm).mono fun _ ⟨h1, h2⟩ ↦ h2 ▸ h1⟩

/-- Congruence of `essSupOnReal` under almost-everywhere equality on `S`. -/
theorem essSupOnReal_congr_ae {S : Set E} {u₁ u₂ : E → ℝ}
    (h : u₁ =ᵐ[volume.restrict S] u₂) : essSupOnReal S u₁ = essSupOnReal S u₂ := by
  have h1 := essInfOnReal_congr_ae h.neg
  rw [essInfOnReal_neg_eq_neg_essSupOnReal, essInfOnReal_neg_eq_neg_essSupOnReal] at h1
  linarith

/-- Congruence of `essOscOn` under almost-everywhere equality on `S`. -/
theorem essOscOn_congr_ae {S : Set E} {u₁ u₂ : E → ℝ}
    (h : u₁ =ᵐ[volume.restrict S] u₂) : essOscOn S u₁ = essOscOn S u₂ := by
  rw [essOscOn_def, essSupOnReal_congr_ae h, essInfOnReal_congr_ae h, essOscOn_def]

/-- Subset monotonicity of `essInfOnReal`: shrinking `S ⊆ T` increases `essInfOnReal`. -/
theorem essInfOnReal_mono_subset {S T : Set E} {u : E → ℝ}
    (hST : S ⊆ T) (hS : 0 < volume S)
    (hlo : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict T, m ≤ u x) :
    essInfOnReal T u ≤ essInfOnReal S u :=
  le_essInfOnReal_of_ae_le hS.ne'
    (ae_mono (Measure.restrict_mono hST le_rfl) (essInfOnReal_ae_le hlo))

/-- Subset monotonicity of `essSupOnReal`: shrinking `S ⊆ T` decreases `essSupOnReal`. -/
theorem essSupOnReal_mono_subset {S T : Set E} {u : E → ℝ}
    (hST : S ⊆ T) (hS : 0 < volume S)
    (hup : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict T, u x ≤ M) :
    essSupOnReal S u ≤ essSupOnReal T u :=
  essSupOnReal_le_of_ae_le hS.ne'
    (ae_mono (Measure.restrict_mono hST le_rfl) (ae_le_essSupOnReal hup))

/-- Subset monotonicity of `essOscOn`: shrinking `S ⊆ T` does not increase `essOscOn`. -/
theorem essOscOn_mono_subset {S T : Set E} {u : E → ℝ}
    (hST : S ⊆ T) (hS : 0 < volume S)
    (hlo : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict T, m ≤ u x)
    (hup : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict T, u x ≤ M) :
    essOscOn S u ≤ essOscOn T u :=
  sub_le_sub (essSupOnReal_mono_subset hST hS hup) (essInfOnReal_mono_subset hST hS hlo)

/-- Essential oscillation is invariant under negation. -/
@[simp] theorem essOscOn_neg (S : Set E) (u : E → ℝ) :
    essOscOn S (-u) = essOscOn S u := by
  rw [essOscOn_def, essSupOnReal_neg_eq_neg_essInfOnReal,
    essInfOnReal_neg_eq_neg_essSupOnReal, essOscOn_def]
  ring

/-- Constant shift invariance of `essInfOnReal` on a non-null set for functions bounded below. -/
theorem essInfOnReal_add_const {S : Set E} {u : E → ℝ} (a : ℝ)
    (hS : volume S ≠ 0) (hlo : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict S, m ≤ u x) :
    essInfOnReal S (fun x ↦ u x + a) = essInfOnReal S u + a := by
  have hlo' : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict S, m ≤ u x + a :=
    ⟨hlo.choose + a, hlo.choose_spec.mono fun _ hx ↦ by linarith⟩
  refine le_antisymm ?_ (le_essInfOnReal_of_ae_le hS
    ((essInfOnReal_ae_le hlo).mono fun _ hx ↦ by linarith))
  have h1 : ∀ᵐ x ∂volume.restrict S, essInfOnReal S (fun x ↦ u x + a) - a ≤ u x :=
    (essInfOnReal_ae_le hlo').mono fun _ hx ↦ by linarith
  linarith [le_essInfOnReal_of_ae_le hS h1]

/-- Constant shift invariance of `essSupOnReal` on a non-null set for functions bounded above. -/
theorem essSupOnReal_add_const {S : Set E} {u : E → ℝ} (a : ℝ)
    (hS : volume S ≠ 0) (hup : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict S, u x ≤ M) :
    essSupOnReal S (fun x ↦ u x + a) = essSupOnReal S u + a := by
  have hlo : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict S, m ≤ (-u) x :=
    ⟨-hup.choose, hup.choose_spec.mono fun _ hx ↦ neg_le_neg hx⟩
  have h1 := essInfOnReal_add_const (-a) hS hlo
  have h2 : (fun x ↦ (-u) x + (-a)) = -(fun x ↦ u x + a) := by
    ext x; simp only [Pi.neg_apply]; ring
  rw [h2, essInfOnReal_neg_eq_neg_essSupOnReal, essInfOnReal_neg_eq_neg_essSupOnReal] at h1
  linarith

/-- Constant shift invariance of `essOscOn` on a non-null set for bounded functions. -/
theorem essOscOn_add_const {S : Set E} {u : E → ℝ} (a : ℝ)
    (hS : volume S ≠ 0)
    (hlo : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict S, m ≤ u x)
    (hup : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict S, u x ≤ M) :
    essOscOn S (fun x ↦ u x + a) = essOscOn S u := by
  rw [essOscOn_def, essSupOnReal_add_const a hS hup, essInfOnReal_add_const a hS hlo,
    essOscOn_def]
  ring

/-- Positive homogeneity of `essInfOnReal` for `c ≥ 0`. -/
theorem essInfOnReal_const_mul {S : Set E} {u : E → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    essInfOnReal S (fun x ↦ c * u x) = c * essInfOnReal S u := by
  rcases hc.eq_or_lt with rfl | hcpos
  · have h0 : (fun x ↦ (0 : ℝ) * u x) = fun _ ↦ 0 := by ext; simp
    rw [h0, zero_mul]
    by_cases hS : volume S = 0
    · simp [essInfOnReal_def, Measure.restrict_eq_zero.mpr hS]
    · exact essInfOnReal_const hS 0
  · have hset : {d : ℝ | ∀ᵐ x ∂volume.restrict S, d ≤ c * u x} =
        c • {a : ℝ | ∀ᵐ x ∂volume.restrict S, a ≤ u x} := by
      ext d
      constructor
      · intro hd
        refine ⟨d / c, ?_, ?_⟩
        · change ∀ᵐ x ∂volume.restrict S, d / c ≤ u x
          exact hd.mono fun _ hx ↦ (div_le_iff₀' hcpos).mpr hx
        · simp [smul_eq_mul, mul_div_cancel₀ _ hcpos.ne']
      · rintro ⟨a, ha, rfl⟩
        change ∀ᵐ x ∂volume.restrict S, a ≤ u x at ha
        exact ha.mono fun _ hx ↦ mul_le_mul_of_nonneg_left hx hcpos.le
    rw [essInfOnReal_def, essInfOnReal_def, hset, Real.sSup_smul_of_nonneg hcpos.le, smul_eq_mul]

/-- Positive homogeneity of `essSupOnReal` for `c ≥ 0`. -/
theorem essSupOnReal_const_mul {S : Set E} {u : E → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    essSupOnReal S (fun x ↦ c * u x) = c * essSupOnReal S u := by
  have h := essInfOnReal_const_mul (S := S) (u := -u) hc
  have hfun : (fun x ↦ c * (-u) x) = -(fun x ↦ c * u x) := by ext x; simp [mul_neg]
  rw [hfun, essInfOnReal_neg_eq_neg_essSupOnReal, essInfOnReal_neg_eq_neg_essSupOnReal] at h
  linarith

/-- Positive homogeneity of `essOscOn` for `c ≥ 0`. -/
theorem essOscOn_const_mul {S : Set E} {u : E → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    essOscOn S (fun x ↦ c * u x) = c * essOscOn S u := by
  rw [essOscOn_def, essSupOnReal_const_mul hc, essInfOnReal_const_mul hc, essOscOn_def]
  ring

end EssInfSupReal

section LocallyEssBdd

variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]

/-- Predicate asserting that `u` is locally essentially bounded below on `Ω`: every `x ∈ Ω`
admits a ball `Metric.ball x r ⊆ Ω` (`r > 0`) on which `u` is bounded below almost everywhere. -/
def LocallyEssBddBelowOn (Ω : Set E) (u : E → ℝ) : Prop :=
  ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧
    ∃ m : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x r), m ≤ u y

/-- Definitional unfolding of `LocallyEssBddBelowOn`. -/
theorem locallyEssBddBelowOn_def (Ω : Set E) (u : E → ℝ) :
    LocallyEssBddBelowOn Ω u ↔ ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∃ m : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x r), m ≤ u y := by rfl

/-- Characterization of `LocallyEssBddBelowOn`. -/
@[grind =] theorem locallyEssBddBelowOn_iff (Ω : Set E) (u : E → ℝ) :
    LocallyEssBddBelowOn Ω u ↔ ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∃ m : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x r), m ≤ u y := by rfl

/-- Predicate asserting that `u` is locally essentially bounded above on `Ω`: every `x ∈ Ω`
admits a ball `Metric.ball x r ⊆ Ω` (`r > 0`) on which `u` is bounded above almost everywhere. -/
def LocallyEssBddAboveOn (Ω : Set E) (u : E → ℝ) : Prop :=
  ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧
    ∃ M : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x r), u y ≤ M

/-- Definitional unfolding of `LocallyEssBddAboveOn`. -/
theorem locallyEssBddAboveOn_def (Ω : Set E) (u : E → ℝ) :
    LocallyEssBddAboveOn Ω u ↔ ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∃ M : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x r), u y ≤ M := by rfl

/-- Characterization of `LocallyEssBddAboveOn`. -/
@[grind =] theorem locallyEssBddAboveOn_iff (Ω : Set E) (u : E → ℝ) :
    LocallyEssBddAboveOn Ω u ↔ ∀ x ∈ Ω, ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∃ M : ℝ, ∀ᵐ y ∂volume.restrict (Metric.ball x r), u y ≤ M := by rfl

/-- Negation swaps `LocallyEssBddBelowOn` and `LocallyEssBddAboveOn`. -/
@[simp] theorem locallyEssBddBelowOn_neg_iff (Ω : Set E) (u : E → ℝ) :
    LocallyEssBddBelowOn Ω (-u) ↔ LocallyEssBddAboveOn Ω u := by
  simp only [locallyEssBddBelowOn_iff, locallyEssBddAboveOn_iff, Pi.neg_apply]
  refine forall₂_congr fun _ _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨-m, hm.mono fun _ h ↦ le_neg.mp h⟩,
    fun ⟨M, hM⟩ ↦ ⟨-M, hM.mono fun _ h ↦ neg_le_neg h⟩⟩

/-- Negation swaps `LocallyEssBddAboveOn` and `LocallyEssBddBelowOn`. -/
@[simp] theorem locallyEssBddAboveOn_neg_iff (Ω : Set E) (u : E → ℝ) :
    LocallyEssBddAboveOn Ω (-u) ↔ LocallyEssBddBelowOn Ω u := by
  rw [← locallyEssBddBelowOn_neg_iff, neg_neg]

/-- Every `L^∞` function is locally essentially bounded below on any open set `Ω`. -/
theorem locallyEssBddBelowOn_of_memLp_top {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hu : MemLp u ⊤ volume) : LocallyEssBddBelowOn Ω u := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ x hx
  refine ⟨r, hr, hsub, -(eLpNormEssSup u volume).toReal, ?_⟩
  have hlt : eLpNormEssSup u volume ≠ ⊤ :=
    (eLpNorm_exponent_top hu.aestronglyMeasurable ▸ hu.eLpNorm_lt_top).ne
  filter_upwards [ae_restrict_of_ae (ae_le_eLpNormEssSup (f := u) (μ := volume))] with y hy
  have hy' : |u y| ≤ (eLpNormEssSup u volume).toReal := by
    have h1 : ENNReal.ofReal |u y| ≤ eLpNormEssSup u volume := by
      simpa [Real.eNorm_eq_ofReal_abs] using hy
    exact (ENNReal.ofReal_le_iff_le_toReal hlt).mp h1
  linarith [neg_abs_le (u y)]

/-- Every `L^∞` function is locally essentially bounded above on any open set `Ω`. -/
theorem locallyEssBddAboveOn_of_memLp_top {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hu : MemLp u ⊤ volume) : LocallyEssBddAboveOn Ω u := by
  rw [← locallyEssBddBelowOn_neg_iff]
  exact locallyEssBddBelowOn_of_memLp_top hΩ hu.neg

/-- Constant functions are locally essentially bounded below on any open set `Ω`. -/
theorem locallyEssBddBelowOn_const {Ω : Set E} (hΩ : IsOpen Ω) (c : ℝ) :
    LocallyEssBddBelowOn Ω (fun _ ↦ c) := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ x hx
  exact ⟨r, hr, hsub, c, Eventually.of_forall fun _ ↦ le_rfl⟩

/-- Constant functions are locally essentially bounded above on any open set `Ω`. -/
theorem locallyEssBddAboveOn_const {Ω : Set E} (hΩ : IsOpen Ω) (c : ℝ) :
    LocallyEssBddAboveOn Ω (fun _ ↦ c) := by
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ x hx
  exact ⟨r, hr, hsub, c, Eventually.of_forall fun _ ↦ le_rfl⟩

end LocallyEssBdd

/-! ### Semicontinuous Regularizations and Lebesgue Points -/

section Regularization

variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]

/-- Liao's lower semicontinuous regularization `u_*` of `u : E → ℝ` on `Ω`. -/
def lscReg (Ω : Set E) (u : E → ℝ) (x : E) : ℝ :=
  sSup {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
    ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y}

/-- Definitional unfolding of `lscReg`. -/
theorem lscReg_def (Ω : Set E) (u : E → ℝ) (x : E) :
    lscReg Ω u x = sSup {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y} := by rfl

/-- Liao's upper semicontinuous regularization `u^*` of `u : E → ℝ` on `Ω`. -/
def uscReg (Ω : Set E) (u : E → ℝ) (x : E) : ℝ :=
  -lscReg Ω (-u) x

/-- Definitional unfolding of `uscReg`. -/
theorem uscReg_def (Ω : Set E) (u : E → ℝ) (x : E) :
    uscReg Ω u x = -lscReg Ω (-u) x := by rfl

/-- `uscReg` expressed directly as an infimum of essential upper bounds on balls inside `Ω`. -/
theorem uscReg_eq_sInf (Ω : Set E) (u : E → ℝ) (x : E) :
    uscReg Ω u x = sInf {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), u y ≤ c} := by
  have hset : {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ (-u) y} =
      -{c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
        ∀ᵐ y ∂volume.restrict (Metric.ball x r), u y ≤ c} := by
    ext c; simp only [Set.mem_neg, Set.mem_ofPred_eq, Pi.neg_apply, le_neg]
  rw [uscReg_def, lscReg_def, hset, Real.sSup_neg, neg_neg]

/-- Congruence of `lscReg` under almost-everywhere equality on `Ω`. -/
theorem lscReg_congr_ae {Ω : Set E} {u₁ u₂ : E → ℝ}
    (h : u₁ =ᵐ[volume.restrict Ω] u₂) : lscReg Ω u₁ = lscReg Ω u₂ := by
  ext x
  refine congrArg sSup (Set.ext fun c ↦ exists_congr fun r ↦
    and_congr_right fun _ ↦ and_congr_right fun hsub ↦ ?_)
  have hs : u₁ =ᵐ[volume.restrict (Metric.ball x r)] u₂ :=
    ae_mono (Measure.restrict_mono hsub le_rfl) h
  exact ⟨fun hc ↦ (hc.and hs).mono fun _ ⟨h1, h2⟩ ↦ h2 ▸ h1,
    fun hc ↦ (hc.and hs.symm).mono fun _ ⟨h1, h2⟩ ↦ h2 ▸ h1⟩

/-- Congruence of `uscReg` under almost-everywhere equality on `Ω`. -/
theorem uscReg_congr_ae {Ω : Set E} {u₁ u₂ : E → ℝ}
    (h : u₁ =ᵐ[volume.restrict Ω] u₂) : uscReg Ω u₁ = uscReg Ω u₂ := by
  ext x; simp only [uscReg_def, lscReg_congr_ae h.neg]

private lemma bddAbove_lscRegSet_of_locallyEssBddAboveOn {Ω : Set E} {u : E → ℝ}
    [(volume : Measure E).IsOpenPosMeasure] (hup : LocallyEssBddAboveOn Ω u)
    {x : E} (hx : x ∈ Ω) :
    BddAbove {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y} := by
  obtain ⟨r₀, hr₀, _, M, hM⟩ := hup x hx
  refine ⟨M, fun c ⟨r, hr, _, hc⟩ ↦ ?_⟩
  set ρ := min r r₀
  have hρ : 0 < ρ := lt_min hr hr₀
  have hpos : volume (Metric.ball x ρ) ≠ 0 := (Metric.measure_ball_pos volume x hρ).ne'
  have : (ae (volume.restrict (Metric.ball x ρ))).NeBot := ae_restrict_neBot.mpr hpos
  have hc' : ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), c ≤ u y :=
    ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (min_le_left _ _)) le_rfl) hc
  have hM' : ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), u y ≤ M :=
    ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (min_le_right _ _)) le_rfl) hM
  obtain ⟨y, hy1, hy2⟩ := (Filter.Eventually.and hc' hM').exists
  exact hy1.trans hy2

private lemma bddBelow_uscRegSet_of_locallyEssBddBelowOn {Ω : Set E} {u : E → ℝ}
    [(volume : Measure E).IsOpenPosMeasure] (hlo : LocallyEssBddBelowOn Ω u)
    {x : E} (hx : x ∈ Ω) :
    BddBelow {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), u y ≤ c} := by
  have hup : LocallyEssBddAboveOn Ω (-u) := (locallyEssBddAboveOn_neg_iff Ω u).mpr hlo
  obtain ⟨M, hM⟩ := bddAbove_lscRegSet_of_locallyEssBddAboveOn hup hx
  refine ⟨-M, fun c ⟨r, hr, hsub, hc⟩ ↦ ?_⟩
  have hc' : -c ∈ {d : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), d ≤ (-u) y} :=
    ⟨r, hr, hsub, hc.mono fun _ hy ↦ neg_le_neg hy⟩
  linarith [hM hc']

/-- Radial convergence `essInfOnReal (Metric.ball x r) u → lscReg Ω u x` as `r → 0⁺` at any
`x ∈ Ω` where `u` is locally essentially bounded below and the `lscReg` defining set is bounded
above. -/
theorem tendsto_essInfOnReal_ball_lscReg [(volume : Measure E).IsOpenPosMeasure]
    {Ω : Set E} {u : E → ℝ} {x : E} (hx : x ∈ Ω) (hlo : LocallyEssBddBelowOn Ω u)
    (hup : BddAbove {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y}) :
    Tendsto (fun r ↦ essInfOnReal (Metric.ball x r) u) (𝓝[>] 0) (𝓝 (lscReg Ω u x)) := by
  let Sx : Set ℝ := {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
    ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y}
  obtain ⟨r₀, hr₀, hB₀, m₀, hm₀⟩ := hlo x hx
  have hne : Sx.Nonempty := ⟨m₀, r₀, hr₀, hB₀, hm₀⟩
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨c, ⟨r₁, hr₁, _, hc⟩, hac⟩ :=
      exists_lt_of_lt_csSup hne (lscReg_def Ω u x ▸ ha)
    filter_upwards [Ioo_mem_nhdsGT hr₁] with r ⟨hrpos, hrr₁⟩
    have hsub : Metric.ball x r ⊆ Metric.ball x r₁ := Metric.ball_subset_ball hrr₁.le
    have hc' : ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hc
    exact hac.trans_le (le_essInfOnReal_of_ae_le (Metric.measure_ball_pos volume x hrpos).ne' hc')
  · filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨hrpos, hrr₀⟩
    have hsub : Metric.ball x r ⊆ Metric.ball x r₀ := Metric.ball_subset_ball hrr₀.le
    have hm' : ∀ᵐ y ∂volume.restrict (Metric.ball x r), m₀ ≤ u y :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hm₀
    have hmem : essInfOnReal (Metric.ball x r) u ∈ Sx :=
      ⟨r, hrpos, hsub.trans hB₀, essInfOnReal_ae_le ⟨m₀, hm'⟩⟩
    exact (le_csSup hup hmem).trans_lt (lscReg_def Ω u x ▸ hb)

/-- Specialization of `tendsto_essInfOnReal_ball_lscReg` under `LocallyEssBddAboveOn Ω u`. -/
theorem tendsto_essInfOnReal_ball_lscReg_of_locallyEssBdd [(volume : Measure E).IsOpenPosMeasure]
    {Ω : Set E} {u : E → ℝ} {x : E} (hx : x ∈ Ω)
    (hlo : LocallyEssBddBelowOn Ω u) (hup : LocallyEssBddAboveOn Ω u) :
    Tendsto (fun r ↦ essInfOnReal (Metric.ball x r) u) (𝓝[>] 0) (𝓝 (lscReg Ω u x)) :=
  tendsto_essInfOnReal_ball_lscReg hx hlo (bddAbove_lscRegSet_of_locallyEssBddAboveOn hup hx)

/-- Radial convergence `essSupOnReal (Metric.ball x r) u → uscReg Ω u x` as `r → 0⁺`. -/
theorem tendsto_essSupOnReal_ball_uscReg [(volume : Measure E).IsOpenPosMeasure]
    {Ω : Set E} {u : E → ℝ} {x : E} (hx : x ∈ Ω) (hup : LocallyEssBddAboveOn Ω u)
    (hlo : BddBelow {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), u y ≤ c}) :
    Tendsto (fun r ↦ essSupOnReal (Metric.ball x r) u) (𝓝[>] 0) (𝓝 (uscReg Ω u x)) := by
  have hup' : BddAbove {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ (-u) y} := by
    obtain ⟨m, hm⟩ := hlo
    refine ⟨-m, fun c ⟨r, hr, hsub, hc⟩ ↦ ?_⟩
    have hc' : -c ∈ {d : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
        ∀ᵐ y ∂volume.restrict (Metric.ball x r), u y ≤ d} :=
      ⟨r, hr, hsub, hc.mono fun _ hy ↦ le_neg.mp hy⟩
    linarith [hm hc']
  have ht := (tendsto_essInfOnReal_ball_lscReg hx ((locallyEssBddBelowOn_neg_iff Ω u).mpr hup)
    hup').neg
  simpa [essInfOnReal_neg_eq_neg_essSupOnReal, uscReg_def] using ht

/-- Lower semicontinuity of `lscReg Ω u` on `Ω` under local lower boundedness and upper
boundedness of the defining sets. -/
theorem lowerSemicontinuousOn_lscReg {Ω : Set E} {u : E → ℝ}
    (hlo : LocallyEssBddBelowOn Ω u)
    (hup : ∀ x ∈ Ω, BddAbove {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y}) :
    LowerSemicontinuousOn (lscReg Ω u) Ω := by
  intro x hx b hb
  obtain ⟨r₀, hr₀, hB₀, m₀, hm₀⟩ := hlo x hx
  have hne : {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y}.Nonempty :=
    ⟨m₀, r₀, hr₀, hB₀, hm₀⟩
  obtain ⟨c, ⟨r, hr, hB, hc⟩, hbc⟩ := exists_lt_of_lt_csSup hne (lscReg_def Ω u x ▸ hb)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x (half_pos hr)),
    self_mem_nhdsWithin] with x' hx' hx'Ω
  have hsub : Metric.ball x' (r / 2) ⊆ Metric.ball x r := fun y hy ↦ by
    rw [Metric.mem_ball] at hy hx' ⊢; linarith [dist_triangle y x' x]
  have hmem : c ∈ {d : ℝ | ∃ s > 0, Metric.ball x' s ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x' s), d ≤ u y} :=
    ⟨r / 2, half_pos hr, hsub.trans hB, ae_mono (Measure.restrict_mono hsub le_rfl) hc⟩
  exact hbc.trans_le (le_csSup (hup x' hx'Ω) hmem)

/-- Lower semicontinuity of `lscReg Ω u` on `Ω` when `u` is locally essentially bounded above and
below on `Ω`. -/
theorem lowerSemicontinuousOn_lscReg_of_locallyEssBdd [(volume : Measure E).IsOpenPosMeasure]
    {Ω : Set E} {u : E → ℝ}
    (hlo : LocallyEssBddBelowOn Ω u) (hup : LocallyEssBddAboveOn Ω u) :
    LowerSemicontinuousOn (lscReg Ω u) Ω :=
  lowerSemicontinuousOn_lscReg hlo fun _ hx ↦ bddAbove_lscRegSet_of_locallyEssBddAboveOn hup hx

/-- Upper semicontinuity of `uscReg Ω u` on `Ω` under local upper boundedness and lower
boundedness of the defining sets. -/
theorem upperSemicontinuousOn_uscReg {Ω : Set E} {u : E → ℝ}
    (hup : LocallyEssBddAboveOn Ω u)
    (hlo : ∀ x ∈ Ω, BddBelow {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), u y ≤ c}) :
    UpperSemicontinuousOn (uscReg Ω u) Ω := by
  have hlo' : LocallyEssBddBelowOn Ω (-u) := (locallyEssBddBelowOn_neg_iff Ω u).mpr hup
  have hup' : ∀ x ∈ Ω, BddAbove {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ (-u) y} := fun x hx ↦ by
    obtain ⟨m, hm⟩ := hlo x hx
    refine ⟨-m, fun c ⟨r, hr, hsub, hc⟩ ↦ ?_⟩
    have hc' : -c ∈ {d : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
        ∀ᵐ y ∂volume.restrict (Metric.ball x r), u y ≤ d} :=
      ⟨r, hr, hsub, hc.mono fun _ hy ↦ le_neg.mp hy⟩
    linarith [hm hc']
  have hlsc := lowerSemicontinuousOn_lscReg hlo' hup'
  intro x hx b hb
  have h1 : -lscReg Ω (-u) x < b := uscReg_def Ω u x ▸ hb
  filter_upwards [hlsc x hx (-b) (by linarith)] with x' hx'
  change -lscReg Ω (-u) x' < b
  linarith

/-- Upper semicontinuity of `uscReg Ω u` on `Ω` when `u` is locally essentially bounded above and
below on `Ω`. -/
theorem upperSemicontinuousOn_uscReg_of_locallyEssBdd [(volume : Measure E).IsOpenPosMeasure]
    {Ω : Set E} {u : E → ℝ}
    (hlo : LocallyEssBddBelowOn Ω u) (hup : LocallyEssBddAboveOn Ω u) :
    UpperSemicontinuousOn (uscReg Ω u) Ω :=
  upperSemicontinuousOn_uscReg hup fun _ hx ↦ bddBelow_uscRegSet_of_locallyEssBddBelowOn hlo hx

/-- The set of Lebesgue points of `u : E → ℝ` in `Ω`. -/
def lebesguePointSet (Ω : Set E) (u : E → ℝ) : Set E :=
  {x ∈ Ω |
    Tendsto (fun r ↦ ⨍ y in Metric.ball x r, |u x - u y| ∂volume) (𝓝[>] 0) (𝓝 0)}

/-- Definitional unfolding of `lebesguePointSet`. -/
theorem lebesguePointSet_def (Ω : Set E) (u : E → ℝ) :
    lebesguePointSet Ω u = {x ∈ Ω |
      Tendsto (fun r ↦ ⨍ y in Metric.ball x r, |u x - u y| ∂volume) (𝓝[>] 0) (𝓝 0)} :=
  by rfl

/-- Membership characterization for `lebesguePointSet`. -/
@[simp, grind =] theorem mem_lebesguePointSet_iff {Ω : Set E} {u : E → ℝ} {x : E} :
    x ∈ lebesguePointSet Ω u ↔ x ∈ Ω ∧
      Tendsto (fun r ↦ ⨍ y in Metric.ball x r, |u x - u y| ∂volume) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-- Negation preserves the Lebesgue point set `lebesguePointSet`. -/
theorem mem_lebesguePointSet_neg {Ω : Set E} {u : E → ℝ} {x : E} :
    x ∈ lebesguePointSet Ω (-u) ↔ x ∈ lebesguePointSet Ω u := by
  have hfun : (fun r ↦ ⨍ y in Metric.ball x r, |(-u) x - (-u) y| ∂volume) =
      fun r ↦ ⨍ y in Metric.ball x r, |u x - u y| ∂volume := by
    ext r; congr 2; ext y; simp only [Pi.neg_apply]; rw [neg_sub_neg, abs_sub_comm]
  simp only [mem_lebesguePointSet_iff, hfun]

private lemma integrableOn_ball_of_locallyIntegrableOn [ProperSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu : LocallyIntegrableOn u Ω volume)
    {x : E} (hx : x ∈ Ω) :
    ∃ r₀ > 0, Metric.closedBall x r₀ ⊆ Ω ∧
      ∀ r ∈ Set.Ioc 0 r₀, IntegrableOn u (Metric.ball x r) volume := by
  obtain ⟨R, hR, hBR⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hcb : Metric.closedBall x (R / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hBR
  have hint : IntegrableOn u (Metric.closedBall x (R / 2)) volume :=
    hu.integrableOn_compact_subset hcb (isCompact_closedBall x (R / 2))
  exact ⟨R / 2, half_pos hR, hcb, fun r hr ↦ hint.mono_set
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr.2))⟩

private lemma le_of_mem_lscRegSet_of_mem_lebesguePointSet
    [(volume : Measure E).IsOpenPosMeasure] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) {x : E} (hx : x ∈ lebesguePointSet Ω u)
    {c r₁ : ℝ} (hr₁ : 0 < r₁)
    (hc : ∀ᵐ y ∂volume.restrict (Metric.ball x r₁), c ≤ u y) :
    c ≤ u x := by
  obtain ⟨hxΩ, hleb⟩ := mem_lebesguePointSet_iff.mp hx
  obtain ⟨r₀, hr₀, _, hint⟩ := integrableOn_ball_of_locallyIntegrableOn hΩ hu hxΩ
  have hle : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      c - u x ≤ ⨍ y in Metric.ball x r, |u x - u y| ∂volume := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ hr₁)] with r ⟨hrpos, hrr⟩
    have hsub₁ : Metric.ball x r ⊆ Metric.ball x r₁ :=
      Metric.ball_subset_ball (hrr.le.trans (min_le_right _ _))
    have hc' : ∀ᵐ y ∂volume.restrict (Metric.ball x r), c - u x ≤ |u x - u y| :=
      Filter.Eventually.mono (ae_mono (Measure.restrict_mono hsub₁ le_rfl) hc) fun y hy ↦ by
        linarith [neg_abs_le (u x - u y)]
    have hpos : volume (Metric.ball x r) ≠ 0 := (Metric.measure_ball_pos volume x hrpos).ne'
    have hfin : volume (Metric.ball x r) ≠ ⊤ := measure_ball_lt_top.ne
    have hint_r : IntegrableOn (fun y ↦ |u x - u y|) (Metric.ball x r) volume := by
      have hi := hint r ⟨hrpos, hrr.le.trans (min_le_left _ _)⟩
      exact ((integrableOn_const (C := u x) hfin).sub hi).norm
    have hconst : ⨍ _ in Metric.ball x r, (c - u x) ∂volume = c - u x :=
      setAverage_const hpos hfin _
    rw [← hconst, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (integral_mono_ae (integrableOn_const (C := c - u x) hfin) hint_r hc')
      (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have hlim : c - u x ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hleb hle
  linarith

/-- At every Lebesgue point `x ∈ lebesguePointSet Ω u` of a locally integrable, locally
essentially bounded below function on an open set `Ω`, we have `lscReg Ω u x ≤ u x`. -/
theorem lscReg_le_of_mem_lebesguePointSet
    [(volume : Measure E).IsOpenPosMeasure] [IsFiniteMeasureOnCompacts (volume : Measure E)]
    [ProperSpace E] {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hlo : LocallyEssBddBelowOn Ω u)
    {x : E} (hx : x ∈ lebesguePointSet Ω u) :
    lscReg Ω u x ≤ u x := by
  obtain ⟨hxΩ, _⟩ := mem_lebesguePointSet_iff.mp hx
  obtain ⟨r₀, hr₀, hB₀, m₀, hm₀⟩ := hlo x hxΩ
  refine csSup_le ⟨m₀, r₀, hr₀, hB₀, hm₀⟩ fun c ⟨r₁, hr₁, _, hc⟩ ↦ ?_
  exact le_of_mem_lscRegSet_of_mem_lebesguePointSet hΩ hu hx hr₁ hc

end Regularization

section LebesgueDifferentiation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- Almost every point of an open set `Ω` is a Lebesgue point of a locally integrable function
`u` on `Ω`. -/
theorem ae_mem_lebesguePointSet {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) :
    volume.restrict Ω (Ω \ lebesguePointSet Ω u) = 0 := by
  obtain ⟨U, hUopen, hΩU, hUint⟩ := hu.exists_nat_integrableOn
  have hpiece : ∀ n : ℕ, volume ((U n ∩ Ω) \ lebesguePointSet Ω u) = 0 := fun n ↦ by
    let V := U n ∩ Ω
    have hVopen : IsOpen V := (hUopen n).inter hΩ
    let u_n : E → ℝ := V.indicator u
    have hu_n_int : Integrable u_n volume :=
      (integrable_indicator_iff hVopen.measurableSet).mpr (hUint n)
    have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub
      (μ := volume) hu_n_int.locallyIntegrable
    rw [ae_iff] at hleb
    refine measure_mono_null (fun x ⟨hxV, hxnot⟩ ↦ ?_) hleb
    intro hxtend
    apply hxnot
    refine mem_lebesguePointSet_iff.mpr ⟨hxV.2, ?_⟩
    obtain ⟨r₀, hr₀, hB₀⟩ := Metric.isOpen_iff.mp hVopen x hxV
    refine hxtend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨hrpos, hrr₀⟩
    have hsub : Metric.ball x r ⊆ V := (Metric.ball_subset_ball hrr₀.le).trans hB₀
    have hxV' : x ∈ V := hxV
    have hae_ball : Metric.closedBall x r =ᵐ[volume] Metric.ball x r :=
      volume.addHaar_closedBall_ae_eq_ball_of_ne_zero x r hrpos.ne'
    simp only [setAverage_eq, smul_eq_mul, Measure.real]
    rw [Measure.restrict_congr_set hae_ball, measure_congr hae_ball]
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
    simp only [u_n, indicator_of_mem (hsub hy), indicator_of_mem hxV', Real.norm_eq_abs,
      abs_sub_comm]
  have hsub : Ω \ lebesguePointSet Ω u ⊆ ⋃ n : ℕ, (U n ∩ Ω) \ lebesguePointSet Ω u := by
    intro x ⟨hxΩ, hxnot⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hΩU hxΩ)
    exact mem_iUnion.mpr ⟨n, ⟨hn, hxΩ⟩, hxnot⟩
  have hnull : volume (Ω \ lebesguePointSet Ω u) = 0 :=
    measure_mono_null hsub (measure_iUnion_null hpiece)
  rw [Measure.restrict_apply' hΩ.measurableSet]
  exact measure_mono_null inter_subset_left hnull

/-- Almost-everywhere formulation of `ae_mem_lebesguePointSet`. -/
theorem ae_eventually_mem_lebesguePointSet {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) :
    ∀ᵐ x ∂volume.restrict Ω, x ∈ lebesguePointSet Ω u := by
  have hnull : volume.restrict Ω (Ω \ lebesguePointSet Ω u) = 0 := ae_mem_lebesguePointSet hΩ hu
  rw [ae_iff]
  have hsub : {x | x ∉ lebesguePointSet Ω u} ∩ Ω ⊆ Ω \ lebesguePointSet Ω u :=
    fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  have h1 : (volume.restrict Ω) {x | x ∉ lebesguePointSet Ω u} =
      (volume.restrict Ω) ({x | x ∉ lebesguePointSet Ω u} ∩ Ω) := by
    rw [Measure.restrict_apply' hΩ.measurableSet, Measure.restrict_apply' hΩ.measurableSet,
      inter_assoc, inter_self]
  rw [h1]
  exact measure_mono_null hsub hnull

end LebesgueDifferentiation

/-! ### Liao's Property $(\mathcal{D})$ and Semicontinuity Theorem -/

section PropertyD

variable {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]

/-- Liao's Property $(\mathcal{D})$ on `Ω`: local lower boundedness together with the uniform
measure-to-pointwise lower-bound propagation condition across balls `Metric.ball y ρ ⊆ Ω` with
`ρ ∈ Set.Ioc 0 1`. -/
def SatisfiesPropertyD (Ω : Set E) (u : E → ℝ) : Prop :=
  LocallyEssBddBelowOn Ω u ∧
    ∃ c ∈ Ioo (0 : ℝ) 1,
      ∀ (a : ℝ), a ∈ Ioo 0 1 → ∀ (M : ℝ), 0 < M → ∀ (μMinus : ℝ),
        ∃ τ ∈ Ioo (0 : ℝ) 1,
          ∀ (y : E) (ρ : ℝ), ρ ∈ Ioc 0 1 → Metric.ball y ρ ⊆ Ω →
            μMinus ≤ essInfOnReal (Metric.ball y ρ) u →
            volume ({x ∈ Metric.ball y ρ | u x ≤ μMinus + M}) ≤
              ENNReal.ofReal τ * volume (Metric.ball y ρ) →
            ∀ᵐ x ∂volume.restrict (Metric.ball y (c * ρ)), μMinus + a * M ≤ u x

/-- Definitional unfolding of `SatisfiesPropertyD`. -/
theorem satisfiesPropertyD_def (Ω : Set E) (u : E → ℝ) :
    SatisfiesPropertyD Ω u ↔
      LocallyEssBddBelowOn Ω u ∧
        ∃ c ∈ Ioo (0 : ℝ) 1,
          ∀ (a : ℝ), a ∈ Ioo 0 1 → ∀ (M : ℝ), 0 < M → ∀ (μMinus : ℝ),
            ∃ τ ∈ Ioo (0 : ℝ) 1,
              ∀ (y : E) (ρ : ℝ), ρ ∈ Ioc 0 1 → Metric.ball y ρ ⊆ Ω →
                μMinus ≤ essInfOnReal (Metric.ball y ρ) u →
                volume ({x ∈ Metric.ball y ρ | u x ≤ μMinus + M}) ≤
                  ENNReal.ofReal τ * volume (Metric.ball y ρ) →
                ∀ᵐ x ∂volume.restrict (Metric.ball y (c * ρ)),
                  μMinus + a * M ≤ u x := by rfl

/-- Characterization of `SatisfiesPropertyD`. -/
@[grind =] theorem satisfiesPropertyD_iff (Ω : Set E) (u : E → ℝ) :
    SatisfiesPropertyD Ω u ↔
      LocallyEssBddBelowOn Ω u ∧
        ∃ c ∈ Ioo (0 : ℝ) 1,
          ∀ (a : ℝ), a ∈ Ioo 0 1 → ∀ (M : ℝ), 0 < M → ∀ (μMinus : ℝ),
            ∃ τ ∈ Ioo (0 : ℝ) 1,
              ∀ (y : E) (ρ : ℝ), ρ ∈ Ioc 0 1 → Metric.ball y ρ ⊆ Ω →
                μMinus ≤ essInfOnReal (Metric.ball y ρ) u →
                volume ({x ∈ Metric.ball y ρ | u x ≤ μMinus + M}) ≤
                  ENNReal.ofReal τ * volume (Metric.ball y ρ) →
                ∀ᵐ x ∂volume.restrict (Metric.ball y (c * ρ)),
                  μMinus + a * M ≤ u x := by rfl

end PropertyD

section LiaoTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

private lemma sublevel_measure_le_of_integrableOn {x : E} {ρ ε level : ℝ}
    {u : E → ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hlevel : level ≤ u x - ε)
    (hint : IntegrableOn u (Metric.ball x ρ) volume) :
    volume ({z ∈ Metric.ball x ρ | u z ≤ level}) ≤
      ENNReal.ofReal ((⨍ z in Metric.ball x ρ, |u x - u z| ∂volume) / ε) *
        volume (Metric.ball x ρ) := by
  let B := Metric.ball x ρ
  have hBm : MeasurableSet B := measurableSet_ball
  have hae_m : AEStronglyMeasurable u (volume.restrict B) := hint.aestronglyMeasurable
  let g := hae_m.mk u
  have hg_m : Measurable g := hae_m.stronglyMeasurable_mk.measurable
  have hueq : u =ᵐ[volume.restrict B] g := hae_m.ae_eq_mk
  let A' := {z ∈ B | g z ≤ level}
  have hA'm : MeasurableSet A' := hBm.inter (hg_m measurableSet_Iic)
  have hnull : volume {z ∈ B | u z ≠ g z} = 0 := by
    have h1 := ae_iff.mp hueq
    rw [Measure.restrict_apply' hBm] at h1
    convert h1 using 2
    ext z; simp [and_comm]
  have hA_le : volume ({z ∈ B | u z ≤ level}) ≤ volume A' := by
    have hsub : {z ∈ B | u z ≤ level} ⊆ A' ∪ {z ∈ B | u z ≠ g z} :=
      fun z ⟨hzB, hzu⟩ ↦ by
        by_cases hzg : u z = g z
        · exact Or.inl ⟨hzB, hzg ▸ hzu⟩
        · exact Or.inr ⟨hzB, hzg⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
  have hint_abs : IntegrableOn (fun z ↦ |u x - u z|) B volume :=
    ((integrableOn_const (C := u x) measure_ball_lt_top.ne).sub hint).norm
  have hmarkov : ENNReal.ofReal ε * volume A' ≤
      ∫⁻ z in B, ENNReal.ofReal |u x - u z| ∂volume := by
    rw [← setLIntegral_const]
    have hpt : ∀ᵐ z ∂volume.restrict A',
        ENNReal.ofReal ε ≤ ENNReal.ofReal |u x - u z| := by
      have hueq_A' : u =ᵐ[volume.restrict A'] g :=
        ae_mono (Measure.restrict_mono (fun _ (hz : _ ∈ A') ↦ hz.1) le_rfl) hueq
      filter_upwards [ae_restrict_mem hA'm, hueq_A'] with z ⟨_, hgz⟩ hzg
      refine ENNReal.ofReal_le_ofReal ?_
      have huz : u z ≤ u x - ε := (hzg ▸ hgz).trans hlevel
      linarith [le_abs_self (u x - u z)]
    exact (lintegral_mono_ae hpt).trans (lintegral_mono_set fun _ hz ↦ hz.1)
  have hint_eq : ∫⁻ z in B, ENNReal.ofReal |u x - u z| ∂volume =
      ENNReal.ofReal (⨍ z in B, |u x - u z| ∂volume) * volume B := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_abs
      (Eventually.of_forall fun _ ↦ abs_nonneg _), setAverage_eq, smul_eq_mul, Measure.real]
    have hBpos : 0 < volume B := Metric.measure_ball_pos volume x hρ
    have hBfin : volume B ≠ ⊤ := measure_ball_lt_top.ne
    have hBreal_pos : 0 < (volume B).toReal := ENNReal.toReal_pos hBpos.ne' hBfin
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hBreal_pos.le),
      ENNReal.ofReal_inv_of_pos hBreal_pos, ENNReal.ofReal_toReal hBfin, mul_right_comm,
      ENNReal.inv_mul_cancel hBpos.ne' hBfin, one_mul]
  have hfin_ε : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have htop_ε : ENNReal.ofReal ε ≠ ⊤ := ENNReal.ofReal_ne_top
  calc volume ({z ∈ B | u z ≤ level}) ≤ volume A' := hA_le
    _ ≤ (∫⁻ z in B, ENNReal.ofReal |u x - u z| ∂volume) / ENNReal.ofReal ε := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hfin_ε) (Or.inl htop_ε), mul_comm]
        exact hmarkov
    _ = (ENNReal.ofReal (⨍ z in B, |u x - u z| ∂volume) / ENNReal.ofReal ε) * volume B := by
        rw [hint_eq, ENNReal.mul_div_right_comm]
    _ = ENNReal.ofReal ((⨍ z in B, |u x - u z| ∂volume) / ε) * volume B := by
        rw [ENNReal.ofReal_div_of_pos hε]

/-- **Liao's semicontinuity theorem (pointwise at Lebesgue points).** If `Ω` is open, `u` is
locally integrable on `Ω`, and `u` satisfies Property $(\mathcal{D})$ on `Ω`, then
`u x = lscReg Ω u x` for every Lebesgue point `x ∈ lebesguePointSet Ω u`. -/
theorem eq_lscReg_on_lebesguePointSet_of_satisfiesPropertyD
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hD : SatisfiesPropertyD Ω u) :
    ∀ x ∈ lebesguePointSet Ω u, u x = lscReg Ω u x := by
  intro x hx
  rcases hD with ⟨hlo, c, hcIoo, hpropD⟩
  refine le_antisymm ?_ (lscReg_le_of_mem_lebesguePointSet hΩ hu hlo hx)
  have hbound : ∀ δ : ℝ, 0 < δ → u x - δ ≤ lscReg Ω u x := fun δ hδ ↦ by
    obtain ⟨hxΩ, hleb⟩ := mem_lebesguePointSet_iff.mp hx
    obtain ⟨r₀, hr₀, hB₀, m₀, hm₀⟩ := hlo x hxΩ
    obtain ⟨r₁, hr₁, _, hint⟩ := integrableOn_ball_of_locallyIntegrableOn hΩ hu hxΩ
    let R₀ := min (min r₀ r₁) 1
    have hR₀ : 0 < R₀ := lt_min (lt_min hr₀ hr₁) one_pos
    have hBR₀ : Metric.ball x R₀ ⊆ Ω :=
      (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hB₀
    have hmR₀ : ∀ᵐ y ∂volume.restrict (Metric.ball x R₀), m₀ ≤ u y :=
      ae_mono (Measure.restrict_mono
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))) le_rfl) hm₀
    have hbdd : BddAbove {d : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
        ∀ᵐ y ∂volume.restrict (Metric.ball x r), d ≤ u y} :=
      ⟨u x, fun _ ⟨r, hr, _, hd⟩ ↦
        le_of_mem_lscRegSet_of_mem_lebesguePointSet hΩ hu hx hr hd⟩
    by_cases hcase : u x - δ ≤ m₀
    · exact le_csSup hbdd ⟨R₀, hR₀, hBR₀, hmR₀.mono fun _ hy ↦ hcase.trans hy⟩
    · push Not at hcase
      let M : ℝ := u x - δ / 2 - m₀
      have hM : 0 < M := by dsimp only [M]; linarith
      let a : ℝ := 1 - min (1 / 2) (δ / (2 * M))
      have haIoo : a ∈ Ioo 0 1 := by
        refine ⟨?_, ?_⟩
        · have : min (1 / 2 : ℝ) (δ / (2 * M)) ≤ 1 / 2 := min_le_left _ _
          dsimp only [a]; linarith
        · have : 0 < min (1 / 2 : ℝ) (δ / (2 * M)) := lt_min (by norm_num) (by positivity)
          dsimp only [a]; linarith
      have haM : u x - δ ≤ m₀ + a * M := by
        have hmin : min (1 / 2 : ℝ) (δ / (2 * M)) ≤ δ / (2 * M) := min_le_right _ _
        have hmul : min (1 / 2 : ℝ) (δ / (2 * M)) * M ≤ δ / 2 :=
          (mul_le_mul_of_nonneg_right hmin hM.le).trans_eq (by field_simp [hM.ne'])
        have haM' : m₀ + M - δ / 2 ≤ m₀ + a * M := by
          dsimp only [a]; rw [sub_mul, one_mul]; linarith [hmul]
        dsimp only [M] at haM' ⊢; linarith
      obtain ⟨τ, hτIoo, hτ⟩ := hpropD a haIoo M hM m₀
      have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
          (⨍ z in Metric.ball x ρ, |u x - u z| ∂volume) < (δ / 2 * τ : ℝ) :=
        hleb.eventually (gt_mem_nhds (mul_pos (half_pos hδ) hτIoo.1))
      obtain ⟨ρ, hρ_small, hρpos, hρR₀⟩ := (hsmall.and (Ioo_mem_nhdsGT hR₀)).exists
      have hρIoc : ρ ∈ Ioc 0 1 := ⟨hρpos, hρR₀.le.trans (min_le_right _ _)⟩
      have hBρ : Metric.ball x ρ ⊆ Ω := (Metric.ball_subset_ball hρR₀.le).trans hBR₀
      have hmρ : ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), m₀ ≤ u y :=
        ae_mono (Measure.restrict_mono (Metric.ball_subset_ball hρR₀.le) le_rfl) hmR₀
      have hess : m₀ ≤ essInfOnReal (Metric.ball x ρ) u :=
        le_essInfOnReal_of_ae_le (Metric.measure_ball_pos volume x hρpos).ne' hmρ
      have hint_ρ : IntegrableOn u (Metric.ball x ρ) volume :=
        hint ρ ⟨hρpos, hρR₀.le.trans ((min_le_left _ _).trans (min_le_right _ _))⟩
      have hmeas_le : volume ({z ∈ Metric.ball x ρ | u z ≤ m₀ + M}) ≤
          ENNReal.ofReal τ * volume (Metric.ball x ρ) := by
        have h1 := sublevel_measure_le_of_integrableOn hρpos (half_pos hδ)
          (show m₀ + M ≤ u x - δ / 2 by dsimp only [M]; linarith) hint_ρ
        refine h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
        exact (div_le_iff₀ (half_pos hδ)).mpr (by linarith)
      have hae_cρ := hτ x ρ hρIoc hBρ hess hmeas_le
      have hcρ_sub : Metric.ball x (c * ρ) ⊆ Ω :=
        (Metric.ball_subset_ball (mul_le_of_le_one_left hρpos.le hcIoo.2.le)).trans hBρ
      exact le_csSup hbdd ⟨c * ρ, mul_pos hcIoo.1 hρpos, hcρ_sub,
        hae_cρ.mono fun _ hy ↦ haM.trans hy⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  linarith [hbound (ε / 2) (half_pos hε)]

/-- **Liao's semicontinuity theorem (almost-everywhere equality).** Under `IsOpen Ω`,
`LocallyIntegrableOn u Ω volume`, and `SatisfiesPropertyD Ω u`, we have
`lscReg Ω u =ᵐ[volume.restrict Ω] u`. -/
theorem lscReg_ae_eq_of_satisfiesPropertyD
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hD : SatisfiesPropertyD Ω u) :
    lscReg Ω u =ᵐ[volume.restrict Ω] u := by
  filter_upwards [ae_eventually_mem_lebesguePointSet hΩ hu] with x hx
  exact (eq_lscReg_on_lebesguePointSet_of_satisfiesPropertyD hΩ hu hD x hx).symm

/-- Combined statement of Liao's semicontinuity theorem: `lscReg Ω u =ᵐ[volume.restrict Ω] u`
and `LowerSemicontinuousOn (lscReg Ω u) Ω` when the defining sets of `lscReg` are bounded above
on `Ω` (in particular whenever `LocallyEssBddAboveOn Ω u`). -/
theorem lscReg_ae_eq_and_lowerSemicontinuousOn_of_satisfiesPropertyD
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hD : SatisfiesPropertyD Ω u)
    (hup : ∀ x ∈ Ω, BddAbove {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y}) :
    lscReg Ω u =ᵐ[volume.restrict Ω] u ∧ LowerSemicontinuousOn (lscReg Ω u) Ω :=
  ⟨lscReg_ae_eq_of_satisfiesPropertyD hΩ hu hD, lowerSemicontinuousOn_lscReg hD.1 hup⟩

/-- Dual upper semicontinuity theorem: if `-u` satisfies Property $(\mathcal{D})$ on an open
set `Ω` and `u` is locally integrable on `Ω`, then `u x = uscReg Ω u x` at every Lebesgue point
`x ∈ lebesguePointSet Ω u`. -/
theorem eq_uscReg_on_lebesguePointSet_of_satisfiesPropertyD_neg
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hD : SatisfiesPropertyD Ω (-u)) :
    ∀ x ∈ lebesguePointSet Ω u, u x = uscReg Ω u x := by
  intro x hx
  have h1 := eq_lscReg_on_lebesguePointSet_of_satisfiesPropertyD hΩ hu.neg hD x
    (mem_lebesguePointSet_neg.mpr hx)
  rw [uscReg_def]
  change -u x = lscReg Ω (-u) x at h1
  linarith

/-- Dual almost-everywhere equality: if `-u` satisfies Property $(\mathcal{D})$ on open `Ω` and
`u` is locally integrable on `Ω`, then `uscReg Ω u =ᵐ[volume.restrict Ω] u`. -/
theorem uscReg_ae_eq_of_satisfiesPropertyD_neg
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω volume) (hD : SatisfiesPropertyD Ω (-u)) :
    uscReg Ω u =ᵐ[volume.restrict Ω] u := by
  filter_upwards [ae_eventually_mem_lebesguePointSet hΩ hu] with x hx
  exact (eq_uscReg_on_lebesguePointSet_of_satisfiesPropertyD_neg hΩ hu hD x hx).symm

end LiaoTheorem

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- `fun x ↦ ‖x - x₀‖⁻¹` is not locally essentially bounded above on any `Ω` containing `x₀`. -/
theorem not_locallyEssBddAboveOn_inv_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {Ω : Set E} {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ¬ LocallyEssBddAboveOn Ω (fun x ↦ ‖x - x₀‖⁻¹) := fun hup ↦ by
  obtain ⟨r, hr, _, M, hM⟩ := hup x₀ hx₀
  have hM1 : 0 < max M 0 + 1 := by positivity
  set δ := min r (max M 0 + 1)⁻¹
  have : (ae (volume.restrict (Metric.ball x₀ δ))).NeBot :=
    ae_restrict_neBot.mpr (Metric.measure_ball_pos volume x₀ (lt_min hr (inv_pos.mpr hM1))).ne'
  have hM' : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ δ), ‖y - x₀‖⁻¹ ≤ M :=
    ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (min_le_left _ _)) le_rfl) hM
  have hne : ∀ᵐ y ∂volume, y ≠ x₀ := ae_iff.mpr (by simp)
  obtain ⟨y, ⟨hyM, hyB⟩, hyne⟩ :=
    ((hM'.and (ae_restrict_mem measurableSet_ball)).and (ae_restrict_of_ae hne)).exists
  linarith [le_max_left M 0, (lt_inv_comm₀ hM1 (norm_pos_iff.mpr (sub_ne_zero.mpr hyne))).mpr
    ((dist_eq_norm y x₀ ▸ Metric.mem_ball.mp hyB).trans_le (min_le_right _ _))]

/-- `fun x ↦ -‖x - x₀‖⁻¹` is not locally essentially bounded below on any `Ω` containing `x₀`. -/
theorem not_locallyEssBddBelowOn_neg_inv_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] {Ω : Set E} {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ¬ LocallyEssBddBelowOn Ω (fun x ↦ -‖x - x₀‖⁻¹) :=
  (locallyEssBddBelowOn_neg_iff Ω _).not.mpr (not_locallyEssBddAboveOn_inv_norm hx₀)

/-- Every function that is continuous on an open set `Ω` coincides everywhere on `Ω` with its
lower semicontinuous regularization `lscReg Ω u`. -/
theorem lscReg_eq_self_of_continuousOn {E : Type*} [PseudoMetricSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] [(volume : Measure E).IsOpenPosMeasure] {Ω : Set E}
    (hΩ : IsOpen Ω) {u : E → ℝ} (hu : ContinuousOn u Ω) :
    ∀ x ∈ Ω, lscReg Ω u x = u x := by
  intro x hx
  have hle : ∀ c, (∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y) → c ≤ u x := by
    rintro c ⟨r, hr, hB, hc⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuousOn_iff.mp hu x hx ε hε
    set ρ := min r δ
    have hρ : 0 < ρ := lt_min hr hδ
    have : (ae (volume.restrict (Metric.ball x ρ))).NeBot :=
      ae_restrict_neBot.mpr (Metric.measure_ball_pos volume x hρ).ne'
    have hc' : ∀ᵐ y ∂volume.restrict (Metric.ball x ρ), c ≤ u y :=
      ae_mono (Measure.restrict_mono (Metric.ball_subset_ball (min_le_left _ _)) le_rfl) hc
    obtain ⟨y, hcy, hyρ⟩ :=
      (Filter.Eventually.and hc' (ae_restrict_mem measurableSet_ball)).exists
    have hdist : dist (u y) (u x) < ε := hδball y
      (hB (Metric.ball_subset_ball (min_le_left _ _) hyρ))
      (Metric.ball_subset_ball (min_le_right _ _) hyρ)
    rw [Real.dist_eq] at hdist
    linarith [le_abs_self (u y - u x)]
  have hmem_of_lt : ∀ b < u x, b ∈ {c : ℝ | ∃ r > 0, Metric.ball x r ⊆ Ω ∧
      ∀ᵐ y ∂volume.restrict (Metric.ball x r), c ≤ u y} := fun b hb ↦ by
    obtain ⟨r₀, hr₀, hB₀⟩ := Metric.isOpen_iff.mp hΩ x hx
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuousOn_iff.mp hu x hx (u x - b) (sub_pos.mpr hb)
    set ρ := min r₀ δ
    refine ⟨ρ, lt_min hr₀ hδ, (Metric.ball_subset_ball (min_le_left _ _)).trans hB₀, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hdist : dist (u y) (u x) < u x - b := hδball y
      (hB₀ (Metric.ball_subset_ball (min_le_left _ _) hy))
      (Metric.ball_subset_ball (min_le_right _ _) hy)
    rw [Real.dist_eq] at hdist
    linarith [neg_le_abs (u y - u x)]
  exact le_antisymm
    (csSup_le ⟨u x - 1, hmem_of_lt (u x - 1) (by linarith)⟩ hle)
    (le_of_forall_lt_imp_le_of_dense fun b hb ↦ le_csSup ⟨u x, hle⟩ (hmem_of_lt b hb))

/-- Every function that is uniformly continuous on `Ω` and locally essentially bounded below on
`Ω` satisfies Liao's Property $(\mathcal{D})$ on `Ω`. -/
theorem satisfiesPropertyD_of_uniformContinuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {Ω : Set E} {u : E → ℝ}
    (huc : UniformContinuousOn u Ω) (hlo : LocallyEssBddBelowOn Ω u) :
    SatisfiesPropertyD Ω u := by
  refine ⟨hlo, 1 / 2, ⟨by norm_num, by norm_num⟩, fun a ha M hM μMinus ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc ((1 - a) * M)
    (mul_pos (sub_pos.mpr ha.2) hM)
  let d := Module.finrank ℝ E
  let η : ℝ := min (1 / 2) δ₀
  have hη : 0 < η := lt_min (by norm_num) hδ₀
  let τ : ℝ := (1 / 2) * η ^ d
  have hτ_lt : τ < 1 := by
    have hpow : η ^ d ≤ (1 / 2 : ℝ) ^ d := pow_le_pow_left₀ hη.le (min_le_left _ _) d
    have hpow1 : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [τ]; linarith
  refine ⟨τ, ⟨mul_pos (by norm_num) (pow_pos hη d), hτ_lt⟩,
    fun y ρ hρ hB _ hvol ↦ ?_⟩
  refine ae_restrict_of_forall_mem measurableSet_ball fun x₀ hx₀ ↦ ?_
  by_contra hlt; push Not at hlt
  let δ : ℝ := min (ρ / 2) δ₀
  have hδ : 0 < δ := lt_min (half_pos hρ.1) hδ₀
  have hδ_sub : Metric.ball x₀ δ ⊆ {z ∈ Metric.ball y ρ | u z ≤ μMinus + M} :=
    fun z hz ↦ by
      have hz_ball : z ∈ Metric.ball y ρ := by
        rw [Metric.mem_ball] at hz hx₀ ⊢
        linarith [dist_triangle z x₀ y, hz.trans_le (min_le_left _ _)]
      have hdist : dist z x₀ < δ₀ := (Metric.mem_ball.mp hz).trans_le (min_le_right _ _)
      have hudist : dist (u z) (u x₀) < (1 - a) * M := hmod z (hB hz_ball) x₀
        (hB (Metric.ball_subset_ball (mul_le_of_le_one_left hρ.1.le (by norm_num)) hx₀)) hdist
      rw [Real.dist_eq] at hudist
      exact ⟨hz_ball, by linarith [le_abs_self (u z - u x₀)]⟩
  have hvol_ball : ENNReal.ofReal (η ^ d) * volume (Metric.ball y ρ) ≤
      volume (Metric.ball x₀ δ) := by
    have hηρ : η * ρ ≤ δ := le_min
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.1.le).trans_eq (by ring))
      ((mul_le_mul_of_nonneg_left hρ.2 hη.le).trans_eq (mul_one η) |>.trans (min_le_right _ _))
    rw [volume.addHaar_ball_of_pos x₀ hδ, volume.addHaar_ball_of_pos y hρ.1, ← mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg hη.le d), ← mul_pow]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
      (mul_nonneg hη.le hρ.1.le) hηρ d)) zero_le
  have hlt_vol : ENNReal.ofReal τ * volume (Metric.ball y ρ) < volume (Metric.ball x₀ δ) := by
    have hstrict : ENNReal.ofReal τ < ENNReal.ofReal (η ^ d) :=
      (ENNReal.ofReal_lt_ofReal_iff (pow_pos hη d)).mpr
        (by dsimp only [τ]; linarith [pow_pos hη d])
    calc ENNReal.ofReal τ * volume (Metric.ball y ρ)
        = volume (Metric.ball y ρ) * ENNReal.ofReal τ := mul_comm _ _
      _ < volume (Metric.ball y ρ) * ENNReal.ofReal (η ^ d) :=
          ENNReal.mul_lt_mul_right (Metric.measure_ball_pos volume y hρ.1).ne'
            measure_ball_lt_top.ne hstrict
      _ = ENNReal.ofReal (η ^ d) * volume (Metric.ball y ρ) := mul_comm _ _
      _ ≤ volume (Metric.ball x₀ δ) := hvol_ball
  exact (hlt_vol.trans_le ((measure_mono hδ_sub).trans hvol)).false

/-- Positive witness: nonconstant bounded Lipschitz ramp on `EuclideanSpace ℝ (Fin 1)`. -/
def liaoContinuousWitness (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  max 0 (min 1 (x 0))

/-- Positive witness `liaoContinuousWitness` satisfies `SatisfiesPropertyD` on `Set.univ`. -/
theorem liaoContinuousWitness_satisfiesPropertyD :
    SatisfiesPropertyD (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) liaoContinuousWitness := by
  have hclip1 : ∀ s t : ℝ, max 0 (min 1 s) - max 0 (min 1 t) ≤ |s - t| := fun s t ↦ by
    have hmin : min 1 s ≤ min 1 t + |s - t| := by
      rw [← min_add_add_right]
      exact le_min (min_le_of_left_le (le_add_of_nonneg_right (abs_nonneg _)))
        (min_le_of_right_le (by linarith [le_abs_self (s - t)]))
    have h0 : 0 ≤ max 0 (min 1 t) + |s - t| :=
      add_nonneg (le_max_left 0 (min 1 t)) (abs_nonneg _)
    have hmax : min 1 t + |s - t| ≤ max 0 (min 1 t) + |s - t| :=
      add_le_add (le_max_right 0 (min 1 t)) le_rfl
    linarith [max_le h0 (hmin.trans hmax)]
  have hclip : ∀ s t : ℝ, |max 0 (min 1 s) - max 0 (min 1 t)| ≤ |s - t| := fun s t ↦
    abs_sub_le_iff.mpr ⟨hclip1 s t, abs_sub_comm s t ▸ hclip1 t s⟩
  have huc : UniformContinuous liaoContinuousWitness :=
    Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε, hε, fun x y hxy ↦
      (Real.dist_eq _ _).symm ▸ (hclip (x 0) (y 0)).trans_lt
        ((PiLp.norm_apply_le (x - y) 0).trans_lt (dist_eq_norm x y ▸ hxy))⟩
  have hlo : LocallyEssBddBelowOn (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      liaoContinuousWitness := fun x _ ↦
    ⟨1, one_pos, subset_univ _, 0, Eventually.of_forall fun _ ↦ le_max_left _ _⟩
  exact satisfiesPropertyD_of_uniformContinuousOn huc.uniformContinuousOn hlo

/-- Positive witness `liaoContinuousWitness` agrees everywhere with `lscReg Set.univ`. -/
theorem liaoContinuousWitness_lscReg_eq (x : EuclideanSpace ℝ (Fin 1)) :
    lscReg Set.univ liaoContinuousWitness x = liaoContinuousWitness x :=
  lscReg_eq_self_of_continuousOn isOpen_univ
    (continuous_const.max (continuous_const.min
      (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0))).continuousOn x (mem_univ x)

/-- Negative witness 1: step function `fun x ↦ if 0 ≤ x 0 then 1 else 0` on
`EuclideanSpace ℝ (Fin 1)`. -/
def liaoStepWitness (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if 0 ≤ x 0 then 1 else 0

/-- The step function `liaoStepWitness` fails
`lscReg Set.univ liaoStepWitness 0 = liaoStepWitness 0` and `0` is not a Lebesgue point. -/
theorem liaoStepWitness_lscReg_zero_ne :
    lscReg Set.univ liaoStepWitness 0 ≠ liaoStepWitness 0 ∧
      0 ∉ lebesguePointSet Set.univ liaoStepWitness := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0 : ‖e₀‖ = 1 := by simp [e₀]
  have hsub_half : ∀ r : ℝ, 0 < r →
      Metric.ball ((-(r / 2)) • e₀) (r / 2) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r := fun r hr y hy ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [Metric.mem_ball, dist_zero_right]
    have hz : ‖(-(r / 2)) • e₀‖ = r / 2 := by
      rw [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]
    calc ‖y‖ = ‖(y - (-(r / 2)) • e₀) + (-(r / 2)) • e₀‖ := by abel_nf
      _ ≤ ‖y - (-(r / 2)) • e₀‖ + ‖(-(r / 2)) • e₀‖ := norm_add_le _ _
      _ < r / 2 + r / 2 := add_lt_add_of_lt_of_le hy hz.le
      _ = r := add_halves r
  have hneg_half : ∀ r : ℝ, 0 < r →
      ∀ y ∈ Metric.ball ((-(r / 2)) • e₀) (r / 2), y 0 < 0 := fun r hr y hy ↦ by
    have hcoord : |y 0 - ((-(r / 2)) • e₀) 0| < r / 2 :=
      (PiLp.norm_apply_le (y - (-(r / 2)) • e₀) 0).trans_lt (Metric.mem_ball.mp hy)
    have hz0 : ((-(r / 2)) • e₀) 0 = -(r / 2) := by simp [e₀]
    rw [hz0] at hcoord
    linarith [(abs_lt.mp hcoord).2]
  have hneg_ball : ∀ r : ℝ, 0 < r → ∀ c : ℝ,
      (∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r),
        c ≤ liaoStepWitness y) → c ≤ 0 := fun r hr c hc ↦ by
    let z := (-(r / 2)) • e₀
    have : (ae (volume.restrict (Metric.ball z (r / 2)))).NeBot :=
      ae_restrict_neBot.mpr (Metric.measure_ball_pos volume z (half_pos hr)).ne'
    have hc' : ∀ᵐ y ∂volume.restrict (Metric.ball z (r / 2)), c ≤ liaoStepWitness y :=
      ae_mono (Measure.restrict_mono (hsub_half r hr) le_rfl) hc
    obtain ⟨y, hyc, hyz⟩ :=
      (Filter.Eventually.and hc' (ae_restrict_mem measurableSet_ball)).exists
    have hy0 : liaoStepWitness y = 0 := by
      simp [liaoStepWitness, not_le.mpr (hneg_half r hr y hyz)]
    exact hy0 ▸ hyc
  have hlsc0 : lscReg Set.univ liaoStepWitness 0 = 0 :=
    le_antisymm (Real.sSup_le (fun c ⟨r, hr, _, hc⟩ ↦ hneg_ball r hr c hc) le_rfl)
      (le_csSup ⟨0, fun c ⟨r, hr, _, hc⟩ ↦ hneg_ball r hr c hc⟩
        ⟨1, one_pos, subset_univ _, Eventually.of_forall fun y ↦ by
          by_cases hy : 0 ≤ y 0 <;> simp [liaoStepWitness, hy]⟩)
  have hnot_leb :
      (0 : EuclideanSpace ℝ (Fin 1)) ∉ lebesguePointSet Set.univ liaoStepWitness := by
    intro hmem
    obtain ⟨_, hleb⟩ := mem_lebesguePointSet_iff.mp hmem
    have hconst : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        1 / 2 ≤ ⨍ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r,
          |liaoStepWitness 0 - liaoStepWitness y| ∂volume := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      let z := (-(r / 2)) • e₀
      have hint : IntegrableOn (fun y ↦ |liaoStepWitness 0 - liaoStepWitness y|)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r) volume := by
        refine (integrableOn_const (C := 1) measure_ball_lt_top.ne).mono' ?_ ?_
        · have h0m : AEStronglyMeasurable
              (fun _ : EuclideanSpace ℝ (Fin 1) ↦ liaoStepWitness 0)
              (volume.restrict (Metric.ball 0 r)) := aestronglyMeasurable_const
          refine (h0m.sub ?_).norm
          exact (Measurable.ite (measurableSet_le measurable_const
            (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable)
            measurable_const measurable_const).aestronglyMeasurable
        · exact Eventually.of_forall fun y ↦ by
            by_cases hy : 0 ≤ y 0 <;> simp [liaoStepWitness, hy]
      have hge_half : (volume (Metric.ball z (r / 2))).toReal =
          (1 / 2) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal := by
        have hvol : volume (Metric.ball z (r / 2)) =
            ENNReal.ofReal (1 / 2) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r) := by
          rw [volume.addHaar_ball_of_pos z (half_pos hr), volume.addHaar_ball_of_pos 0 hr,
            finrank_euclideanSpace_fin, pow_one, pow_one, ← mul_assoc,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 2; ring
        rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
      have hint_sub := setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hsub_half r hr).eventuallySubset
      have hlow_sub : (volume (Metric.ball z (r / 2))).toReal ≤
          ∫ y in Metric.ball z (r / 2), |liaoStepWitness 0 - liaoStepWitness y| ∂volume := by
        have hconst_le : ∫ _ in Metric.ball z (r / 2), (1 : ℝ) ∂volume ≤
            ∫ y in Metric.ball z (r / 2), |liaoStepWitness 0 - liaoStepWitness y| ∂volume :=
          setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            (hint.mono_set (hsub_half r hr)) measurableSet_ball fun y hy ↦ by
            simp [liaoStepWitness, not_le.mpr (hneg_half r hr y hy)]
        simpa [setIntegral_const, smul_eq_mul, Measure.real] using hconst_le
      have hVpos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
      rw [setAverage_eq, smul_eq_mul, Measure.real]
      calc (1 / 2 : ℝ) = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal⁻¹ *
            ((1 / 2) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) r)).toReal) := by
            rw [mul_left_comm, inv_mul_cancel₀ hVpos.ne', mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hge_half ▸ hlow_sub.trans hint_sub)
            (inv_nonneg.mpr hVpos.le)
    have hlim : (1 / 2 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hleb hconst
    norm_num at hlim
  exact ⟨by rw [hlsc0]; simp [liaoStepWitness], hnot_leb⟩

private def liaoDipSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  ⋃ n : ℕ, {x | |x 0 - (2 : ℝ)⁻¹ ^ (n + 1)| < (8 : ℝ)⁻¹ ^ (n + 1)}

/-- Negative witness 2: bounded measurable function with shrinking dips around `2 ^ (-(n + 1))`
that fails Liao's Property $(\mathcal{D})$. -/
def liaoNonPropertyDWitness (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  liaoDipSetᶜ.indicator (fun _ ↦ (1 : ℝ)) x

private lemma liaoDip_disjoint {n k : ℕ} (hn1 : 1 ≤ n) (hkn : k ≠ n) :
    Disjoint (Metric.ball
      (((2 : ℝ)⁻¹ ^ (n + 1)) •
        (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)))
      ((4 : ℝ)⁻¹ ^ (n + 1)))
      {z : EuclideanSpace ℝ (Fin 1) |
        |z 0 - (2 : ℝ)⁻¹ ^ (k + 1)| < (8 : ℝ)⁻¹ ^ (k + 1)} := by
  rw [Set.disjoint_left]
  intro z hzB hzk
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let y : EuclideanSpace ℝ (Fin 1) := ((2 : ℝ)⁻¹ ^ (n + 1)) • e₀
  have hsub0 : (z - y) 0 = z 0 - (2 : ℝ)⁻¹ ^ (n + 1) := by
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    simp [e₀]
  have hz_dist : |z 0 - (2 : ℝ)⁻¹ ^ (n + 1)| < (4 : ℝ)⁻¹ ^ (n + 1) := by
    rw [← hsub0]
    exact (PiLp.norm_apply_le (z - y) 0).trans_lt (Metric.mem_ball.mp hzB)
  have htri : |(2 : ℝ)⁻¹ ^ (n + 1) - (2 : ℝ)⁻¹ ^ (k + 1)| <
      (4 : ℝ)⁻¹ ^ (n + 1) + (8 : ℝ)⁻¹ ^ (k + 1) := by
    calc |(2 : ℝ)⁻¹ ^ (n + 1) - (2 : ℝ)⁻¹ ^ (k + 1)|
        ≤ |(2 : ℝ)⁻¹ ^ (n + 1) - z 0| + |z 0 - (2 : ℝ)⁻¹ ^ (k + 1)| :=
          abs_sub_le ((2 : ℝ)⁻¹ ^ (n + 1)) (z 0) ((2 : ℝ)⁻¹ ^ (k + 1))
      _ = |z 0 - (2 : ℝ)⁻¹ ^ (n + 1)| + |z 0 - (2 : ℝ)⁻¹ ^ (k + 1)| := by
          rw [abs_sub_comm (z 0) ((2 : ℝ)⁻¹ ^ (n + 1))]
      _ < (4 : ℝ)⁻¹ ^ (n + 1) + (8 : ℝ)⁻¹ ^ (k + 1) := add_lt_add hz_dist hzk
  have hle_half : ∀ m : ℕ,
      (4 : ℝ)⁻¹ ^ (m + 1) ≤ (1 / 2) * (2 : ℝ)⁻¹ ^ (m + 1) := fun m ↦ by
    have h42 : (4 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ)⁻¹ ^ (m + 1) * (2 : ℝ)⁻¹ ^ (m + 1) := by
      rw [← mul_pow]; norm_num
    have hpow1 : (2 : ℝ)⁻¹ ^ (m + 1) ≤ (1 / 2 : ℝ) := by
      have h := pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
        (by omega : 1 ≤ m + 1)
      simpa using h
    rw [h42]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (m + 1)]
  have h8_le : ∀ m : ℕ,
      (8 : ℝ)⁻¹ ^ (m + 1) ≤ (1 / 4) * (2 : ℝ)⁻¹ ^ (m + 1) := fun m ↦ by
    have h84 : (8 : ℝ)⁻¹ ^ (m + 1) = (2 : ℝ)⁻¹ ^ (m + 1) * (4 : ℝ)⁻¹ ^ (m + 1) := by
      rw [← mul_pow]; norm_num
    have hpow1 : (4 : ℝ)⁻¹ ^ (m + 1) ≤ (1 / 4 : ℝ) := by
      have h := pow_le_pow_of_le_one (a := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)
        (by omega : 1 ≤ m + 1)
      simpa using h
    rw [h84]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (m + 1)]
  rcases lt_or_gt_of_ne hkn with hlt | hgt
  · have hpos_k : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (k + 1) := pow_nonneg (by norm_num) _
    have h2n : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (2 : ℝ)⁻¹ ^ (k + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow2 : (2 : ℝ)⁻¹ ^ (k + 2) = (1 / 2) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      rw [pow_succ]; ring
    have h4n : (4 : ℝ)⁻¹ ^ (n + 1) ≤ (1 / 8) * (2 : ℝ)⁻¹ ^ (k + 1) := by
      have h4k : (4 : ℝ)⁻¹ ^ (n + 1) ≤ (4 : ℝ)⁻¹ ^ (k + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h42 : (4 : ℝ)⁻¹ ^ (k + 2) ≤ (1 / 8) * (2 : ℝ)⁻¹ ^ (k + 1) := by
        calc (4 : ℝ)⁻¹ ^ (k + 2) = (1 / 4) * (4 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_succ]; ring
          _ ≤ (1 / 4) * ((1 / 2) * (2 : ℝ)⁻¹ ^ (k + 1)) := by linarith [hle_half k]
          _ = (1 / 8) * (2 : ℝ)⁻¹ ^ (k + 1) := by ring
      exact h4k.trans h42
    have hdiff : (1 / 2) * (2 : ℝ)⁻¹ ^ (k + 1) ≤
        |(2 : ℝ)⁻¹ ^ (n + 1) - (2 : ℝ)⁻¹ ^ (k + 1)| := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [h2n, hpow2, hpos_k])]; linarith [h2n, hpow2]
    linarith [h8_le k]
  · have hpos_n : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1) := pow_nonneg (by norm_num) _
    have h2k : (2 : ℝ)⁻¹ ^ (k + 1) ≤ (2 : ℝ)⁻¹ ^ (n + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hpow2 : (2 : ℝ)⁻¹ ^ (n + 2) = (1 / 2) * (2 : ℝ)⁻¹ ^ (n + 1) := by
      rw [pow_succ]; ring
    have h4n : (4 : ℝ)⁻¹ ^ (n + 1) ≤ (1 / 4) * (2 : ℝ)⁻¹ ^ (n + 1) := by
      have h42 : (4 : ℝ)⁻¹ ^ (n + 1) =
          (2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) := by
        rw [← mul_pow]; norm_num
      have hpow1 : (2 : ℝ)⁻¹ ^ (n + 1) ≤ (1 / 4 : ℝ) :=
        (pow_le_pow_of_le_one (a := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
          (by omega : 2 ≤ n + 1)).trans_eq (by norm_num)
      rw [h42]
      nlinarith [hpos_n]
    have h8k : (8 : ℝ)⁻¹ ^ (k + 1) ≤ (1 / 8) * (2 : ℝ)⁻¹ ^ (n + 1) := by
      calc (8 : ℝ)⁻¹ ^ (k + 1) ≤ (1 / 4) * (2 : ℝ)⁻¹ ^ (k + 1) := h8_le k
        _ ≤ (1 / 4) * ((1 / 2) * (2 : ℝ)⁻¹ ^ (n + 1)) := by linarith [h2k, hpow2]
        _ = (1 / 8) * (2 : ℝ)⁻¹ ^ (n + 1) := by ring
    have hdiff : (1 / 2) * (2 : ℝ)⁻¹ ^ (n + 1) ≤
        |(2 : ℝ)⁻¹ ^ (n + 1) - (2 : ℝ)⁻¹ ^ (k + 1)| := by
      rw [abs_of_nonneg (by linarith [h2k, hpow2, hpos_n])]; linarith [h2k, hpow2]
    linarith

/-- The bounded measurable function `liaoNonPropertyDWitness` fails `SatisfiesPropertyD`. -/
theorem liaoNonPropertyDWitness_not_satisfiesPropertyD :
    ¬ SatisfiesPropertyD (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))
      liaoNonPropertyDWitness := by
  intro ⟨_, c, hc, hpropD⟩
  obtain ⟨τ, hτ, hτ_ball⟩ := hpropD (1 / 2) (by norm_num) (1 / 2) (by norm_num) 0
  have ht : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ (n + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (ht.eventually
    (gt_mem_nhds (lt_min (lt_min hc.1 hτ.1) (by norm_num : (0 : ℝ) < 1 / 2)))).exists
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have : (2 : ℝ)⁻¹ ^ (0 + 1) < 1 / 2 := hn.trans_le (min_le_right _ _)
    norm_num at this
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0 : ‖e₀‖ = 1 := by simp [e₀]
  let y : EuclideanSpace ℝ (Fin 1) := ((2 : ℝ)⁻¹ ^ (n + 1)) • e₀
  have hy0 : y 0 = (2 : ℝ)⁻¹ ^ (n + 1) := by simp [y, e₀]
  let ρ : ℝ := (4 : ℝ)⁻¹ ^ (n + 1)
  let r_dip : ℝ := (8 : ℝ)⁻¹ ^ (n + 1)
  have hρ_pos : 0 < ρ := pow_pos (by norm_num) _
  have hr_dip : 0 < r_dip := pow_pos (by norm_num) _
  have hr_eq : r_dip = (2 : ℝ)⁻¹ ^ (n + 1) * ρ := by
    dsimp only [r_dip, ρ]; rw [← mul_pow]; norm_num
  have hess0 : (0 : ℝ) ≤ essInfOnReal (Metric.ball y ρ) liaoNonPropertyDWitness :=
    le_essInfOnReal_of_ae_le (Metric.measure_ball_pos volume y hρ_pos).ne'
      (Eventually.of_forall fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z)
  have hsub_dip_eq : {z ∈ Metric.ball y ρ | liaoNonPropertyDWitness z ≤ 0 + 1 / 2} ⊆
      Metric.ball y r_dip := fun z ⟨hzB, hzu⟩ ↦ by
    have hz_mem : z ∈ liaoDipSet := by
      by_contra hnot
      have hz1 : liaoNonPropertyDWitness z = 1 := Set.indicator_of_mem hnot _
      linarith
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz_mem
    by_cases hkn : k = n
    · subst hkn
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : z - y = (z 0 - y 0) • e₀ := by ext i; fin_cases i; simp [e₀]
      rw [h1, norm_smul, he0, mul_one, Real.norm_eq_abs, hy0]
      exact hk
    · exact False.elim ((Set.disjoint_left.mp (liaoDip_disjoint hn1 hkn) hzB) hk)
  have hvol_le : volume ({z ∈ Metric.ball y ρ | liaoNonPropertyDWitness z ≤ 0 + 1 / 2}) ≤
      ENNReal.ofReal τ * volume (Metric.ball y ρ) := by
    refine (measure_mono hsub_dip_eq).trans ?_
    rw [volume.addHaar_ball_of_pos y hr_dip, volume.addHaar_ball_of_pos y hρ_pos,
      finrank_euclideanSpace_fin, pow_one, pow_one, ← mul_assoc, ← ENNReal.ofReal_mul hτ.1.le]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
      (hr_eq ▸ mul_le_mul_of_nonneg_right
        (hn.le.trans ((min_le_left _ _).trans (min_le_right _ _))) hρ_pos.le))
      zero_le
  have hae := hτ_ball y ρ ⟨hρ_pos, pow_le_one₀ (by norm_num) (by norm_num)⟩ (subset_univ _)
    hess0 hvol_le
  have hdip_in_cρ : Metric.ball y r_dip ⊆ Metric.ball y (c * ρ) := Metric.ball_subset_ball
    (hr_eq ▸ mul_le_mul_of_nonneg_right
      (hn.le.trans ((min_le_left _ _).trans (min_le_left _ _))) hρ_pos.le)
  have : (ae (volume.restrict (Metric.ball y r_dip))).NeBot :=
    ae_restrict_neBot.mpr (Metric.measure_ball_pos volume y hr_dip).ne'
  have hae' : ∀ᵐ z ∂volume.restrict (Metric.ball y r_dip), 0 + 1 / 2 * (1 / 2) ≤
      liaoNonPropertyDWitness z :=
    ae_mono (Measure.restrict_mono hdip_in_cρ le_rfl) hae
  obtain ⟨z, hz_ge, hz_dip⟩ :=
    (Filter.Eventually.and hae' (ae_restrict_mem measurableSet_ball)).exists
  have hsub0 : (z - y) 0 = z 0 - (2 : ℝ)⁻¹ ^ (n + 1) := by rw [PiLp.sub_apply, hy0]
  have hz_in : |z 0 - (2 : ℝ)⁻¹ ^ (n + 1)| < (8 : ℝ)⁻¹ ^ (n + 1) := by
    rw [← hsub0]
    exact (PiLp.norm_apply_le (z - y) 0).trans_lt (Metric.mem_ball.mp hz_dip)
  have hz0 : liaoNonPropertyDWitness z = 0 :=
    Set.indicator_of_notMem (notMem_compl_iff.mpr (Set.mem_iUnion.mpr ⟨n, hz_in⟩)) _
  rw [hz0] at hz_ge
  norm_num at hz_ge

end Witnesses

end TauCeti.PDE
