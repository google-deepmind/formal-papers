module

public import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import PaperLib.Analysis.Analytic.Complexification
import PaperLib.Analysis.Analytic.GermRing
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.Complexification.Germ
import TauCeti.Analysis.Analytic.Germ
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Analytic.SingularDirection
import TauCeti.Analysis.Complex.Weierstrass
import TauCeti.Analysis.MvPolynomial.DirectionalOrder
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.Order
import TauCeti.Geometry.RealAlgebraic.Stack.Discriminant.Global
import TauCeti.RingTheory.MvPolynomial.DirectionalOrder
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Discriminant
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Residues
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.ZMod
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Ambient Analytic Order, Principal-Ideal Rückert Nullstellensatz, and Variety Delineability

Local and global analytic-algebraic foundations for equational cylindrical algebraic decomposition
and analytic variety delineability:

1. **Ambient multivariable analytic order and McCallum's propagation lemma**:
   `AlgebraicGeometry.analyticAmbientOrderAt` measures the least order of a nonvanishing iterated
   Fréchet derivative at a point `a ∈ ℝ^d`. Using symmetry of iterated derivatives of analytic
   functions and radial power-series expansions, `analyticAmbientOrderAt` equals the infimum of
   directional one-variable analytic orders and agrees with `MvPolynomial.orderAt` on polynomials,
   is additive under multiplication, upper semicontinuous, and satisfies McCallum's order-constancy
   propagation (`eventually_analyticAmbientOrderAt_eq_of_pow_eq_mul`).
2. **Principal-ideal Rückert analytic Nullstellensatz**:
   Over `ℂ`, if `g z = 0 → f z = 0` near `a` for holomorphic germs `f, g`, then `g ∣ f ^ n` in
   `TauCeti.analyticGerms ℂ a` for some `n > 0` (`exists_pow_eq_mul_of_zero_subset_complex`),
   proved via unique factorization in `analyticGerms ℂ a`, linear change of coordinates to a
   regular direction, Weierstrass preparation and division, squarefree discriminant nonvanishing,
   and Fujiwara's root bound. By real symmetrization (`PaperLib.AnalyticGerms.analyticAt_re_comp`),
   the real factorization follows when the zero-inclusion holds on complexifications
   (`exists_pow_eq_mul_of_zero_subset_real`).
3. **Analytic variety delineability and the equational delineability conjecture**:
   `AlgebraicGeometry.IsAnalyticVarietyDelineable`,
   `AlgebraicGeometry.EquationalVarietyDelineabilityConjecture`, and the unconditional one-fiber
   base case `AlgebraicGeometry.isAnalyticVarietyDelineable_fin_one_of_orderAt_discr_eq`.

## Main declarations

- `AlgebraicGeometry.analyticAmbientOrderAt`, `AlgebraicGeometry.analyticAmbientOrderAt_mul`,
  `AlgebraicGeometry.analyticAmbientOrderAt_pow`,
  `AlgebraicGeometry.eventually_analyticAmbientOrderAt_le`,
  `AlgebraicGeometry.analyticAmbientOrderAt_eval_mvPolynomial`,
  `AlgebraicGeometry.eventually_analyticAmbientOrderAt_eq_of_pow_eq_mul`,
  `AlgebraicGeometry.eventually_eq_zero_of_pow_eq_mul_of_mvPolynomial_orderAt_eq`.
- `AlgebraicGeometry.exists_pow_eq_mul_of_zero_subset_complex`,
  `AlgebraicGeometry.exists_pow_eq_mul_of_zero_subset_real`.
- `AlgebraicGeometry.IsAnalyticVarietyDelineable`,
  `AlgebraicGeometry.EquationalVarietyDelineabilityConjecture`,
  `AlgebraicGeometry.fiberUnivariate`,
  `AlgebraicGeometry.isAnalyticVarietyDelineable_fin_one_of_orderAt_discr_eq`.

## References

* James H. Davenport, Matthew England, Scott McCallum, Ali K. Uncu, *Iterated Resultants and
  Rational Functions in Real Quantifier Elimination*, arXiv:2312.16210 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Function Metric Polynomial Set Topology

namespace AlgebraicGeometry

/-! ### 1. Ambient Multivariable Analytic Order & McCallum's Propagation Lemma -/

section AmbientAnalyticOrder

/-- The ambient analytic vanishing order of `f : (Fin d → ℝ) → ℝ` at `a : Fin d → ℝ`, defined as
the least `n : ℕ` with `iteratedFDeriv ℝ n f a ≠ 0` (and `⊤` if all iterated Fréchet
derivatives vanish at `a`). -/
noncomputable def analyticAmbientOrderAt {d : ℕ} (f : (Fin d → ℝ) → ℝ) (a : Fin d → ℝ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ n : ℕ, k = n ∧ iteratedFDeriv ℝ n f a ≠ 0}

/-- Unfolding lemma for `analyticAmbientOrderAt`. -/
theorem analyticAmbientOrderAt_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) (a : Fin d → ℝ) :
    analyticAmbientOrderAt f a =
      sInf {k : ℕ∞ | ∃ n : ℕ, k = n ∧ iteratedFDeriv ℝ n f a ≠ 0} := by rfl

/-- Functions that agree in a neighborhood of `a` have the same ambient analytic order at `a`. -/
theorem analyticAmbientOrderAt_congr {d : ℕ} {f g : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ}
    (h : f =ᶠ[𝓝 a] g) :
    analyticAmbientOrderAt f a = analyticAmbientOrderAt g a := by
  have hder (n : ℕ) : iteratedFDeriv ℝ n f a = iteratedFDeriv ℝ n g a :=
    (Filter.EventuallyEq.iteratedFDeriv ℝ h n).eq_of_nhds
  simp only [analyticAmbientOrderAt_def, hder]

/-- `analyticAmbientOrderAt f a` is at least `k : ℕ` iff every iterated Fréchet derivative of
order `j < k` vanishes at `a`. -/
theorem le_analyticAmbientOrderAt_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ} {k : ℕ} :
    (k : ℕ∞) ≤ analyticAmbientOrderAt f a ↔ ∀ j < k, iteratedFDeriv ℝ j f a = 0 := by
  rw [analyticAmbientOrderAt_def, le_sInf_iff]
  refine ⟨fun h j hj ↦ ?_, fun h b ⟨n, hb, hn⟩ ↦ ?_⟩
  · by_contra hne
    have hle := h (j : ℕ∞) ⟨j, rfl, hne⟩
    exact absurd (Nat.cast_le.1 hle) (not_le_of_gt hj)
  · rw [hb, Nat.cast_le]
    exact not_lt.1 fun hlt ↦ hn (h n hlt)

/-- `analyticAmbientOrderAt f a = ⊤` iff all iterated Fréchet derivatives of `f` at `a` vanish. -/
theorem analyticAmbientOrderAt_eq_top_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ} :
    analyticAmbientOrderAt f a = ⊤ ↔ ∀ n : ℕ, iteratedFDeriv ℝ n f a = 0 := by
  rw [ENat.eq_top_iff_forall_ge]
  refine ⟨fun h n ↦ (le_analyticAmbientOrderAt_iff.1 (h (n + 1))) n (Nat.lt_succ_self n),
    fun h n ↦ le_analyticAmbientOrderAt_iff.2 fun j _ ↦ h j⟩

/-- `analyticAmbientOrderAt f a` equals `(n : ℕ∞)` iff `iteratedFDeriv ℝ n f a ≠ 0` and all lower
iterated Fréchet derivatives vanish at `a`. -/
theorem analyticAmbientOrderAt_eq_natCast_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ}
    {n : ℕ} :
    analyticAmbientOrderAt f a = (n : ℕ∞) ↔
      iteratedFDeriv ℝ n f a ≠ 0 ∧ ∀ j < n, iteratedFDeriv ℝ j f a = 0 := by
  refine ⟨fun h ↦ ⟨fun hn ↦ ?_, le_analyticAmbientOrderAt_iff.1 h.ge⟩, fun ⟨hn, hlt⟩ ↦ ?_⟩
  · have hsucc : ((n + 1 : ℕ) : ℕ∞) ≤ analyticAmbientOrderAt f a :=
      le_analyticAmbientOrderAt_iff.2 fun j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
        · exact le_analyticAmbientOrderAt_iff.1 h.ge j hj'
        · exact hn
    rw [h, Nat.cast_le] at hsucc
    omega
  · refine le_antisymm ?_ (le_analyticAmbientOrderAt_iff.2 hlt)
    rw [analyticAmbientOrderAt_def]
    exact sInf_le ⟨n, rfl, hn⟩

/-- An analytic function has infinite ambient order at `a` iff it vanishes in a neighborhood of
`a`. -/
theorem analyticAmbientOrderAt_eq_top_iff_eventuallyEq_zero {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {a : Fin d → ℝ} (hf : AnalyticAt ℝ f a) :
    analyticAmbientOrderAt f a = ⊤ ↔ f =ᶠ[𝓝 a] 0 := by
  rw [analyticAmbientOrderAt_eq_top_iff]
  refine ⟨fun h ↦ ?_, fun h n ↦ ?_⟩
  · obtain ⟨p, r, hp⟩ := hf
    filter_upwards [Metric.eball_mem_nhds a hp.r_pos] with x hx
    have hxa : x - a ∈ Metric.eball (0 : Fin d → ℝ) r := by
      rwa [Metric.mem_eball, edist_zero_right, ← eDist_eq_eNorm_sub]
    have hsum := hp.hasSum hxa
    have hp0 (n : ℕ) : p n (fun _ ↦ x - a) = 0 := by
      have hfac := hp.factorial_smul (x - a) n
      rw [h n] at hfac
      simp only [zero_apply, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at hfac
      exact hfac.resolve_left (Nat.cast_ne_zero.2 n.factorial_ne_zero)
    rw [add_sub_cancel] at hsum
    simp only [hp0] at hsum
    exact hsum.unique hasSum_zero
  · rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h n).eq_of_nhds]
    simp

/-- `analyticAmbientOrderAt f a = 0` iff `f a ≠ 0`. -/
@[simp] theorem analyticAmbientOrderAt_eq_zero_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {a : Fin d → ℝ} :
    analyticAmbientOrderAt f a = 0 ↔ f a ≠ 0 := by
  have h0 : iteratedFDeriv ℝ 0 f a = 0 ↔ f a = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by ext m; rw [iteratedFDeriv_zero_apply]; exact h⟩
    have := congrArg (fun M : (Fin d → ℝ) [×0]→L[ℝ] ℝ ↦ M Fin.elim0) h
    simpa [iteratedFDeriv_zero_apply] using this
  constructor
  · intro hz hfa
    have h1 : (1 : ℕ∞) ≤ analyticAmbientOrderAt f a := by
      rw [← Nat.cast_one, le_analyticAmbientOrderAt_iff]
      intro j hj
      obtain rfl : j = 0 := by omega
      exact h0.2 hfa
    rw [hz] at h1
    exact absurd h1 (by decide)
  · intro hne
    rw [← Nat.cast_zero, analyticAmbientOrderAt_eq_natCast_iff]
    exact ⟨fun hz ↦ hne (h0.1 hz), fun j hj ↦ by omega⟩

/-- `0 < analyticAmbientOrderAt f a` iff `f a = 0`. -/
@[simp] theorem analyticAmbientOrderAt_pos_iff {d : ℕ} {f : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ} :
    0 < analyticAmbientOrderAt f a ↔ f a = 0 := by
  rw [pos_iff_ne_zero, Ne, analyticAmbientOrderAt_eq_zero_iff, not_not]

private lemma iteratedFDeriv_eq_zero_of_forall_diag {d : ℕ} {f : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ}
    (hf : AnalyticAt ℝ f a) (j : ℕ)
    (hdiag : ∀ v : Fin d → ℝ, iteratedFDeriv ℝ j f a (fun _ ↦ v) = 0) :
    iteratedFDeriv ℝ j f a = 0 := by
  ext v
  let M : (Fin d → ℝ) [×j]→L[ℝ] ℝ := iteratedFDeriv ℝ j f a
  have hM0 : (fun x : Fin d → ℝ ↦ M (fun _ ↦ x)) = 0 := funext fun x ↦ hdiag x
  have hLHS : iteratedFDeriv ℝ j (fun x : Fin d → ℝ ↦ M (fun _ ↦ x)) 0 v = 0 := by
    rw [hM0]; simp
  rw [M.iteratedFDeriv_comp_diagonal 0 v] at hLHS
  have hsymm (σ : Equiv.Perm (Fin j)) : M (fun i ↦ v (σ i)) = M v :=
    hf.contDiffAt.iteratedFDeriv_comp_perm v σ
  simp only [hsymm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul] at hLHS
  exact (mul_eq_zero.1 hLHS).resolve_left (Nat.cast_ne_zero.2 j.factorial_ne_zero)

private lemma iteratedDeriv_line_eq_iteratedFDeriv {d : ℕ} {f : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ}
    (hf : AnalyticAt ℝ f a) (v : Fin d → ℝ) (j : ℕ) :
    iteratedDeriv j (fun t : ℝ ↦ f (a + t • v)) 0 = iteratedFDeriv ℝ j f a (fun _ ↦ v) := by
  obtain ⟨p, r, hp⟩ := hf
  let u : ℝ →L[ℝ] (Fin d → ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have h0 : HasFPowerSeriesAt (fun z ↦ f (a + z)) p (u 0) := by
    rw [map_zero]
    convert hp.hasFPowerSeriesAt.comp_sub (-a) using 1
    · ext z; rw [sub_neg_eq_add, add_comm]
    · rw [add_neg_cancel]
  obtain ⟨r', hline⟩ := h0.compContinuousLinearMap
  have hq : (p.compContinuousLinearMap u) j (fun _ ↦ 1) = p j (fun _ ↦ v) := by
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
    congr 1; ext; simp [u]
  have h1 := hline.factorial_smul (1 : ℝ) j
  have h2 := hp.factorial_smul v j
  rw [hq, h2, ← iteratedDeriv_eq_iteratedFDeriv] at h1
  exact h1.symm

private lemma analyticAt_line {d : ℕ} {f : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ}
    (hf : AnalyticAt ℝ f a) (v : Fin d → ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ f (a + t • v)) 0 :=
  hf.comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) (by simp)

/-- For `f` analytic at `a`, `analyticAmbientOrderAt f a` equals the infimum of the one-variable
analytic vanishing orders along all affine lines through `a`. -/
theorem analyticAmbientOrderAt_eq_iInf_analyticOrderAt {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {a : Fin d → ℝ} (hf : AnalyticAt ℝ f a) :
    analyticAmbientOrderAt f a =
      ⨅ v : Fin d → ℝ, analyticOrderAt (fun t : ℝ ↦ f (a + t • v)) 0 := by
  refine ENat.eq_of_forall_natCast_le_iff fun k ↦ ?_
  rw [le_analyticAmbientOrderAt_iff, le_iInf_iff]
  constructor
  · intro h v
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticAt_line hf v)]
    intro j hj
    rw [iteratedDeriv_line_eq_iteratedFDeriv hf v j, h j hj]; rfl
  · intro h j hj
    refine iteratedFDeriv_eq_zero_of_forall_diag hf j fun v ↦ ?_
    have hv := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
      (analyticAt_line hf v)).1 (h v) j hj
    rwa [iteratedDeriv_line_eq_iteratedFDeriv hf v j] at hv

/-- Ambient analytic vanishing order is additive under multiplication of analytic functions. -/
theorem analyticAmbientOrderAt_mul {d : ℕ} {f g : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ}
    (hf : AnalyticAt ℝ f a) (hg : AnalyticAt ℝ g a) :
    analyticAmbientOrderAt (f * g) a =
      analyticAmbientOrderAt f a + analyticAmbientOrderAt g a := by
  by_cases hftop : analyticAmbientOrderAt f a = ⊤
  · have hf0 : f =ᶠ[𝓝 a] 0 := (analyticAmbientOrderAt_eq_top_iff_eventuallyEq_zero hf).1 hftop
    have hfg0 : f * g =ᶠ[𝓝 a] 0 := hf0.mono fun x hx ↦ by simp [hx]
    rw [hftop, top_add,
      (analyticAmbientOrderAt_eq_top_iff_eventuallyEq_zero (hf.mul hg)).2 hfg0]
  by_cases hgtop : analyticAmbientOrderAt g a = ⊤
  · have hg0 : g =ᶠ[𝓝 a] 0 := (analyticAmbientOrderAt_eq_top_iff_eventuallyEq_zero hg).1 hgtop
    have hfg0 : f * g =ᶠ[𝓝 a] 0 := hg0.mono fun x hx ↦ by simp [hx]
    rw [hgtop, add_top,
      (analyticAmbientOrderAt_eq_top_iff_eventuallyEq_zero (hf.mul hg)).2 hfg0]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hftop
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hgtop
  have hm' : analyticAmbientOrderAt f a = m := hm.symm
  have hn' : analyticAmbientOrderAt g a = n := hn.symm
  have hle : analyticAmbientOrderAt f a + analyticAmbientOrderAt g a ≤
      analyticAmbientOrderAt (f * g) a := by
    rw [analyticAmbientOrderAt_eq_iInf_analyticOrderAt (hf.mul hg)]
    refine le_iInf fun v ↦ ?_
    have hmul_line : (fun t : ℝ ↦ (f * g) (a + t • v)) =
        (fun t : ℝ ↦ f (a + t • v)) * (fun t : ℝ ↦ g (a + t • v)) := rfl
    rw [hmul_line, analyticOrderAt_mul (analyticAt_line hf v) (analyticAt_line hg v),
      analyticAmbientOrderAt_eq_iInf_analyticOrderAt hf,
      analyticAmbientOrderAt_eq_iInf_analyticOrderAt hg]
    exact add_le_add (iInf_le _ v) (iInf_le _ v)
  refine le_antisymm ?_ hle
  obtain ⟨v₁, hv₁⟩ : ∃ v : Fin d → ℝ, iteratedFDeriv ℝ m f a (fun _ ↦ v) ≠ 0 := by
    by_contra! hall
    exact (analyticAmbientOrderAt_eq_natCast_iff.1 hm').1
      (iteratedFDeriv_eq_zero_of_forall_diag hf m hall)
  obtain ⟨v₂, hv₂⟩ : ∃ v : Fin d → ℝ, iteratedFDeriv ℝ n g a (fun _ ↦ v) ≠ 0 := by
    by_contra! hall
    exact (analyticAmbientOrderAt_eq_natCast_iff.1 hn').1
      (iteratedFDeriv_eq_zero_of_forall_diag hg n hall)
  let Mf := iteratedFDeriv ℝ m f a
  let Mg := iteratedFDeriv ℝ n g a
  let h₁ : ℝ → ℝ := fun t ↦ Mf (fun _ ↦ v₁ + t • v₂)
  let h₂ : ℝ → ℝ := fun t ↦ Mg (fun _ ↦ v₁ + t • v₂)
  have hline_an : ∀ t₀ : ℝ, AnalyticAt ℝ (fun t : ℝ ↦ fun _ : Fin n ↦ v₁ + t • v₂) t₀ :=
    fun t₀ ↦ analyticAt_pi_iff.2 fun _ ↦ analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have h₁_cont : ContinuousAt h₁ 0 :=
    (Mf.coe_continuous.comp (continuous_pi fun _ ↦ continuous_const.add
      (continuous_id.smul continuous_const))).continuousAt
  have h₁_ne : ∀ᶠ t in 𝓝 (0 : ℝ), h₁ t ≠ 0 := h₁_cont.eventually_ne (by simpa [h₁] using hv₁)
  have h₂_an : ∀ t₀ : ℝ, AnalyticAt ℝ h₂ t₀ := fun t₀ ↦ Mg.analyticAt.comp (hline_an t₀)
  have h₂_ne_zero : h₂ ≠ 0 := by
    let ψ : ℝ → ℝ := fun s ↦ Mg (fun _ ↦ s • v₁ + v₂)
    have hψ_cont : ContinuousAt ψ 0 :=
      (Mg.coe_continuous.comp (continuous_pi fun _ ↦ (continuous_id.smul continuous_const).add
        continuous_const)).continuousAt
    obtain ⟨s, hs0, hsψ⟩ : ∃ s : ℝ, s ≠ 0 ∧ ψ s ≠ 0 := by
      have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ψ s ≠ 0 :=
        (hψ_cont.eventually_ne (by simpa [ψ] using hv₂)).filter_mono nhdsWithin_le_nhds
      obtain ⟨s, hs, hs0⟩ := (hev.and (self_mem_nhdsWithin (s := ({(0 : ℝ)}ᶜ : Set ℝ)))).exists
      exact ⟨s, hs0, hs⟩
    intro hz
    have hval := congrFun hz s⁻¹
    have hscale : v₁ + s⁻¹ • v₂ = s⁻¹ • (s • v₁ + v₂) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hs0, one_smul]
    have hpow : h₂ s⁻¹ = (s⁻¹) ^ n * ψ s := by
      change Mg (fun _ ↦ v₁ + s⁻¹ • v₂) = (s⁻¹) ^ n * Mg (fun _ ↦ s • v₁ + v₂)
      rw [hscale, Mg.map_smul_univ (fun _ ↦ s⁻¹) (fun _ ↦ s • v₁ + v₂)]
      simp [smul_eq_mul, Finset.prod_const]
    rw [hval] at hpow
    exact absurd hpow.symm (mul_ne_zero (pow_ne_zero n (inv_ne_zero hs0)) hsψ)
  have h₂_ord_ne_top : analyticOrderAt h₂ 0 ≠ ⊤ :=
    (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 h₂_an).not.2 h₂_ne_zero
  have h₂_ev_ne : ∀ᶠ t in 𝓝[≠] (0 : ℝ), h₂ t ≠ 0 :=
    (h₂_an 0).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h0 ↦ h₂_ord_ne_top (analyticOrderAt_eq_top.2 h0))
  obtain ⟨t, ht₁, ht₂⟩ := ((h₁_ne.filter_mono nhdsWithin_le_nhds).and h₂_ev_ne).exists
  set v : Fin d → ℝ := v₁ + t • v₂
  have hfv_ord : analyticOrderAt (fun s : ℝ ↦ f (a + s • v)) 0 = m := by
    refine (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analyticAt_line hf v)).2 ⟨?_, ?_⟩
    · intro j hj
      rw [iteratedDeriv_line_eq_iteratedFDeriv hf v j,
        (analyticAmbientOrderAt_eq_natCast_iff.1 hm').2 j hj]
      rfl
    · rw [iteratedDeriv_line_eq_iteratedFDeriv hf v m]; exact ht₁
  have hgv_ord : analyticOrderAt (fun s : ℝ ↦ g (a + s • v)) 0 = n := by
    refine (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (analyticAt_line hg v)).2 ⟨?_, ?_⟩
    · intro j hj
      rw [iteratedDeriv_line_eq_iteratedFDeriv hg v j,
        (analyticAmbientOrderAt_eq_natCast_iff.1 hn').2 j hj]
      rfl
    · rw [iteratedDeriv_line_eq_iteratedFDeriv hg v n]; exact ht₂
  rw [hm', hn', analyticAmbientOrderAt_eq_iInf_analyticOrderAt (hf.mul hg)]
  refine (iInf_le _ v).trans_eq ?_
  have hmul_line : (fun s : ℝ ↦ (f * g) (a + s • v)) =
      (fun s : ℝ ↦ f (a + s • v)) * (fun s : ℝ ↦ g (a + s • v)) := rfl
  rw [hmul_line, analyticOrderAt_mul (analyticAt_line hf v) (analyticAt_line hg v),
    hfv_ord, hgv_ord]

/-- Ambient analytic vanishing order scales by `n` under taking `n`-th powers of analytic
functions. -/
theorem analyticAmbientOrderAt_pow {d : ℕ} {f : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ}
    (hf : AnalyticAt ℝ f a) (n : ℕ) :
    analyticAmbientOrderAt (f ^ n) a = n • analyticAmbientOrderAt f a := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih =>
    rw [pow_succ, analyticAmbientOrderAt_mul (hf.pow n) hf, ih, succ_nsmul]

/-- **Upper semicontinuity of ambient analytic order**: for `f` analytic at `a`,
`analyticAmbientOrderAt f x ≤ analyticAmbientOrderAt f a` for all `x` near `a`. -/
theorem eventually_analyticAmbientOrderAt_le {d : ℕ} {f : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ}
    (hf : AnalyticAt ℝ f a) :
    ∀ᶠ x in 𝓝 a, analyticAmbientOrderAt f x ≤ analyticAmbientOrderAt f a := by
  by_cases htop : analyticAmbientOrderAt f a = ⊤
  · exact .of_forall fun _ ↦ htop ▸ le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  have hna : iteratedFDeriv ℝ n f a ≠ 0 := (analyticAmbientOrderAt_eq_natCast_iff.1 hn.symm).1
  have hcont : ContinuousAt (iteratedFDeriv ℝ n f) a := by
    obtain ⟨r, hr, hball⟩ := hf.exists_ball_analyticOnNhd
    exact ((hball.iteratedFDeriv n) a (Metric.mem_ball_self hr)).continuousAt
  filter_upwards [hcont.eventually_ne hna] with x hx
  rw [← hn, analyticAmbientOrderAt_def]
  exact sInf_le ⟨n, rfl, hx⟩

/-- **Bridge to `MvPolynomial.orderAt`**: the ambient analytic order of a multivariate polynomial
evaluation equals its algebraic `MvPolynomial.orderAt`. -/
theorem analyticAmbientOrderAt_eval_mvPolynomial {d : ℕ} (p : MvPolynomial (Fin d) ℝ)
    (a : Fin d → ℝ) :
    analyticAmbientOrderAt (fun x ↦ MvPolynomial.eval x p) a = p.orderAt a := by
  have han : AnalyticAt ℝ (fun x ↦ MvPolynomial.eval x p) a :=
    (AnalyticOnNhd.eval_mvPolynomial p) a (Set.mem_univ a)
  rw [analyticAmbientOrderAt_eq_iInf_analyticOrderAt han]
  have hline (v : Fin d → ℝ) :
      analyticOrderAt (fun t : ℝ ↦ MvPolynomial.eval (a + t • v) p) 0 =
        (MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X)
          p).trailingDegree := by
    have heq : (fun t : ℝ ↦ MvPolynomial.eval (a + t • v) p) = fun t ↦
        (MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X)
          p).eval t :=
      funext fun t ↦ (p.eval_aeval_C_add_C_mul_X a v t).symm
    rw [heq, Polynomial.analyticOrderAt_eval_zero]
  simp_rw [hline]
  by_cases hp : p = 0
  · subst hp; simp
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1
    (fun htop ↦ hp (MvPolynomial.orderAt_eq_top_iff.1 htop) : p.orderAt a ≠ ⊤)
  refine le_antisymm ?_ (le_iInf fun v ↦ MvPolynomial.orderAt_le_trailingDegree_aeval_C_add_C_mul_X
    p a v)
  obtain ⟨v, hv_ne, hv_deg⟩ := MvPolynomial.exists_natTrailingDegree_aeval_C_add_C_mul_X_eq p a
    hm.symm
  refine (iInf_le _ v).trans_eq ?_
  rw [Polynomial.trailingDegree_eq_natTrailingDegree hv_ne, hv_deg, hm]

/-- **McCallum's order-constancy propagation lemma**: if `f ^ n = g * h` near `a` (`n > 0`) for
analytic functions `f, g, h` with `f` not locally zero at `a`, and `f` has constant ambient
analytic order near `a` on `S`, then `g` also has constant ambient analytic order near `a` on
`S`. -/
theorem eventually_analyticAmbientOrderAt_eq_of_pow_eq_mul {d : ℕ}
    {f g h : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ} {S : Set (Fin d → ℝ)} {n : ℕ} (_hn : 0 < n)
    (hf : AnalyticAt ℝ f a) (hg : AnalyticAt ℝ g a) (hh : AnalyticAt ℝ h a)
    (hpow : ∀ᶠ x in 𝓝 a, f x ^ n = g x * h x) (hf_ne : analyticAmbientOrderAt f a ≠ ⊤)
    (hf_ord : ∀ᶠ x in 𝓝[S] a, analyticAmbientOrderAt f x = analyticAmbientOrderAt f a) :
    ∀ᶠ x in 𝓝[S] a, analyticAmbientOrderAt g x = analyticAmbientOrderAt g a := by
  have heq_a : n • analyticAmbientOrderAt f a =
      analyticAmbientOrderAt g a + analyticAmbientOrderAt h a := by
    rw [← analyticAmbientOrderAt_pow hf n, ← analyticAmbientOrderAt_mul hg hh]
    exact analyticAmbientOrderAt_congr hpow
  have hprod_ne : analyticAmbientOrderAt g a + analyticAmbientOrderAt h a ≠ ⊤ := by
    rw [← heq_a]
    intro htop
    obtain ⟨kf, hkf⟩ := ENat.ne_top_iff_exists.1 hf_ne
    rw [← hkf, ← Nat.cast_smul_eq_nsmul ENat, smul_eq_mul, ← Nat.cast_mul] at htop
    exact absurd htop (ENat.natCast_ne_top _)
  have hg_ne : analyticAmbientOrderAt g a ≠ ⊤ := fun htop ↦ hprod_ne (by simp [htop])
  have hh_ne : analyticAmbientOrderAt h a ≠ ⊤ := fun htop ↦ hprod_ne (by simp [htop])
  obtain ⟨kg, hkg⟩ := ENat.ne_top_iff_exists.1 hg_ne
  obtain ⟨kh, hkh⟩ := ENat.ne_top_iff_exists.1 hh_ne
  have hev_nhds : ∀ᶠ x in 𝓝 a,
      AnalyticAt ℝ f x ∧ AnalyticAt ℝ g x ∧ AnalyticAt ℝ h x ∧
      (f ^ n =ᶠ[𝓝 x] g * h) ∧
      analyticAmbientOrderAt g x ≤ analyticAmbientOrderAt g a ∧
      analyticAmbientOrderAt h x ≤ analyticAmbientOrderAt h a :=
    hf.eventually_analyticAt.and (hg.eventually_analyticAt.and (hh.eventually_analyticAt.and
      ((eventually_eventually_nhds.2 hpow).and
        ((eventually_analyticAmbientOrderAt_le hg).and
          (eventually_analyticAmbientOrderAt_le hh)))))
  filter_upwards [nhdsWithin_le_nhds hev_nhds, hf_ord] with x
    ⟨hfx, hgx, hhx, hpow_x, hgle, hhle⟩ hfx_eq
  have heq_x : analyticAmbientOrderAt g x + analyticAmbientOrderAt h x =
      analyticAmbientOrderAt g a + analyticAmbientOrderAt h a := by
    rw [← analyticAmbientOrderAt_mul hgx hhx, ← analyticAmbientOrderAt_congr hpow_x,
      analyticAmbientOrderAt_pow hfx n, hfx_eq, heq_a]
  have hg_top : analyticAmbientOrderAt g x ≠ ⊤ := ne_top_of_le_ne_top hg_ne hgle
  have hh_top : analyticAmbientOrderAt h x ≠ ⊤ := ne_top_of_le_ne_top hh_ne hhle
  obtain ⟨mg, hmg⟩ := ENat.ne_top_iff_exists.1 hg_top
  obtain ⟨mh, hmh⟩ := ENat.ne_top_iff_exists.1 hh_top
  simp only [← hmg, ← hmh, ← hkg, ← hkh] at hgle hhle heq_x ⊢
  norm_cast at hgle hhle heq_x ⊢
  omega

/-- Corollary of McCallum's order-constancy propagation lemma: under `f ^ n = g * h` with `f`
order-invariant on `S` and `g a = 0`, `g` vanishes identically on `S` near `a`. -/
theorem eventually_eq_zero_of_pow_eq_mul_of_analyticAmbientOrderAt_eq {d : ℕ}
    {f g h : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ} {S : Set (Fin d → ℝ)} {n : ℕ} (hn : 0 < n)
    (hf : AnalyticAt ℝ f a) (hg : AnalyticAt ℝ g a) (hh : AnalyticAt ℝ h a)
    (hpow : ∀ᶠ x in 𝓝 a, f x ^ n = g x * h x) (hf_ne : analyticAmbientOrderAt f a ≠ ⊤)
    (hf_ord : ∀ᶠ x in 𝓝[S] a, analyticAmbientOrderAt f x = analyticAmbientOrderAt f a)
    (hga : g a = 0) :
    ∀ᶠ x in 𝓝[S] a, g x = 0 := by
  have hpos : 0 < analyticAmbientOrderAt g a := analyticAmbientOrderAt_pos_iff.2 hga
  filter_upwards [eventually_analyticAmbientOrderAt_eq_of_pow_eq_mul hn hf hg hh hpow hf_ne
    hf_ord] with x hx
  exact analyticAmbientOrderAt_pos_iff.1 (hx ▸ hpos)

/-- Polynomial specialization of McCallum's order-constancy propagation lemma: if `R ^ n = g * h`
near `a` for a nonzero polynomial `R : MvPolynomial (Fin d) ℝ` whose `R.orderAt` is invariant near
`a` on `S`, and `g a = 0`, then `g` vanishes on `S` near `a`. -/
theorem eventually_eq_zero_of_pow_eq_mul_of_mvPolynomial_orderAt_eq {d : ℕ}
    {R : MvPolynomial (Fin d) ℝ} (hR : R ≠ 0) {g h : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ}
    {S : Set (Fin d → ℝ)} {n : ℕ} (hn : 0 < n)
    (hg : AnalyticAt ℝ g a) (hh : AnalyticAt ℝ h a)
    (hpow : ∀ᶠ x in 𝓝 a, MvPolynomial.eval x R ^ n = g x * h x)
    (hR_ord : ∀ᶠ x in 𝓝[S] a, R.orderAt x = R.orderAt a) (hga : g a = 0) :
    ∀ᶠ x in 𝓝[S] a, g x = 0 := by
  have hRf : AnalyticAt ℝ (fun x ↦ MvPolynomial.eval x R) a :=
    (AnalyticOnNhd.eval_mvPolynomial R) a (Set.mem_univ a)
  have hR_ne : analyticAmbientOrderAt (fun x ↦ MvPolynomial.eval x R) a ≠ ⊤ := by
    rw [analyticAmbientOrderAt_eval_mvPolynomial]
    exact MvPolynomial.orderAt_eq_top_iff.not.2 hR
  have hRf_ord : ∀ᶠ x in 𝓝[S] a,
      analyticAmbientOrderAt (fun y ↦ MvPolynomial.eval y R) x =
        analyticAmbientOrderAt (fun y ↦ MvPolynomial.eval y R) a := by
    filter_upwards [hR_ord] with x hx
    rw [analyticAmbientOrderAt_eval_mvPolynomial, analyticAmbientOrderAt_eval_mvPolynomial, hx]
  exact eventually_eq_zero_of_pow_eq_mul_of_analyticAmbientOrderAt_eq hn hRf hg hh hpow hR_ne
    hRf_ord hga

end AmbientAnalyticOrder

/-! ### 2. Principal-Ideal Rückert Analytic Nullstellensatz -/

section RuckertNullstellensatz

open TauCeti TauCeti.analyticGerms

private noncomputable def basisAlignCLE {n : ℕ} (v : Fin (n + 1) → ℂ) (i₀ : Fin (n + 1))
    (hv : v i₀ ≠ 0) : ((Fin n → ℂ) × ℂ) ≃L[ℂ] (Fin (n + 1) → ℂ) :=
  let toLin : ((Fin n → ℂ) × ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
    { toFun q := i₀.insertNth (0 : ℂ) q.1 + q.2 • v
      map_add' q₁ q₂ := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases Fin.eq_self_or_eq_succAbove i₀ j with rfl | ⟨k, rfl⟩
        · simp [add_mul]
        · simp [Fin.insertNth_apply_succAbove, add_mul]; ring
      map_smul' c q := by
        ext j; simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        rcases Fin.eq_self_or_eq_succAbove i₀ j with rfl | ⟨k, rfl⟩
        · simp [mul_assoc]
        · simp [Fin.insertNth_apply_succAbove]; ring }
  let invLin : (Fin (n + 1) → ℂ) →ₗ[ℂ] ((Fin n → ℂ) × ℂ) :=
    { toFun y := (fun k ↦ (y - (y i₀ / v i₀) • v) (i₀.succAbove k), y i₀ / v i₀)
      map_add' y₁ y₂ := by
        ext <;> simp [add_div, sub_add_sub_comm, add_smul]
      map_smul' c y := by
        ext <;> simp [mul_div_assoc]; ring }
  let e : ((Fin n → ℂ) × ℂ) ≃ₗ[ℂ] (Fin (n + 1) → ℂ) :=
    LinearEquiv.ofLinearMap toLin invLin
      (LinearMap.ext fun y ↦ funext fun j ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, toLin, invLin, LinearMap.coe_mk,
          AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases Fin.eq_self_or_eq_succAbove i₀ j with rfl | ⟨k, rfl⟩
        · simp [div_mul_cancel₀ _ hv]
        · simp [Fin.insertNth_apply_succAbove])
      (LinearMap.ext fun q ↦ Prod.ext
        (funext fun k ↦ by
          simp only [LinearMap.comp_apply, LinearMap.id_apply, toLin, invLin, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Fin.insertNth_apply_same, zero_add, mul_div_cancel_right₀ _ hv,
            Fin.insertNth_apply_succAbove, add_sub_cancel_right])
        (by simp [toLin, invLin, hv]))
  e.toContinuousLinearEquiv

private lemma basisAlignCLE_zero_right {n : ℕ} (v : Fin (n + 1) → ℂ) (i₀ : Fin (n + 1))
    (hv : v i₀ ≠ 0) (w : ℂ) :
    basisAlignCLE v i₀ hv (0, w) = w • v := by
  ext j
  have h0 : (Fin.insertNth (α := fun _ ↦ ℂ) i₀ 0 0 + w • v) j = (w • v) j := by
    rcases Fin.eq_self_or_eq_succAbove i₀ j with rfl | ⟨k, rfl⟩ <;> simp
  exact h0

private lemma analyticAt_mvPoly_eval {n k : ℕ} {c : Fin k → (Fin n → ℂ) → ℂ}
    (hc : ∀ i, AnalyticAt ℂ (c i) 0) (q : MvPolynomial (Fin k) ℂ) :
    AnalyticAt ℂ (fun x ↦ MvPolynomial.eval (fun i ↦ c i x) q) 0 := by
  induction q using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using analyticAt_const
  | add p₁ p₂ hp₁ hp₂ => simpa only [MvPolynomial.eval_add] using hp₁.fun_add hp₂
  | mul_X p i hp => simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp.fun_mul (hc i)

private lemma ofAnalyticAt_mvPoly_eval {n k : ℕ} {c : Fin k → (Fin n → ℂ) → ℂ}
    (hc : ∀ i, AnalyticAt ℂ (c i) 0) (q : MvPolynomial (Fin k) ℂ) :
    ofAnalyticAt (fun x' ↦ MvPolynomial.eval (fun i ↦ c i x') q)
        (analyticAt_mvPoly_eval hc q) =
      MvPolynomial.aeval (fun i ↦ ofAnalyticAt (c i) (hc i)) q := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.eval_C, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [← Algebra.algebraMap_eq_smul_one]
    exact ofAnalyticAt_const r
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [map_add]
    exact (ofAnalyticAt_add _ _ _ _).trans (congrArg₂ (· + ·) hp₁ hp₂)
  | mul_X p i hp =>
    simp only [MvPolynomial.eval_X, map_mul, MvPolynomial.aeval_X]
    exact (ofAnalyticAt_mul _ _ _ _).trans (congrArg₂ (· * ·) hp rfl)

private lemma ofAnalyticAt_pow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a : E} (f : E → ℂ) (hf : AnalyticAt ℂ f a) (m : ℕ) :
    ofAnalyticAt f hf ^ m = ofAnalyticAt (fun x ↦ f x ^ m) (hf.pow m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, ← ofAnalyticAt_mul]
    exact ofAnalyticAt_congr (.of_forall fun x ↦ (pow_succ (f x) m).symm)

private lemma prod_dvd_pow_card_of_forall_dvd {R : Type*} [CommMonoid R] (s : Multiset R)
    {x : R} (hx : ∀ p ∈ s, p ∣ x) :
    s.prod ∣ x ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul (hx a (Multiset.mem_cons_self a s))
      (ih fun p hp ↦ hx p (Multiset.mem_cons_of_mem hp))

private lemma dvd_of_irreducible_zero_subset {d : ℕ} {a : Fin d → ℂ} {f p_fn : (Fin d → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f a) (hp : AnalyticAt ℂ p_fn a)
    (hp_irr : Irreducible (ofAnalyticAt p_fn hp))
    (hsub : ∀ᶠ z in 𝓝 a, p_fn z = 0 → f z = 0) :
    ofAnalyticAt p_fn hp ∣ ofAnalyticAt f hf := by
  rcases d with _ | n
  · exfalso
    have hconst : p_fn =ᶠ[𝓝 a] fun _ ↦ p_fn a := .of_forall fun z ↦ by
      rw [Subsingleton.elim z a]
    by_cases hpa : p_fn a = 0
    · have hp0 : ofAnalyticAt p_fn hp = 0 := by
        rw [← ofAnalyticAt_zero]
        exact ofAnalyticAt_congr (hconst.mono fun z hz ↦ by dsimp; rw [hz, hpa])
      exact hp_irr.ne_zero hp0
    · exact hp_irr.not_isUnit (isUnit_iff.2 (by rwa [eval_ofAnalyticAt]))
  · have hp_ne_zero : ¬ p_fn =ᶠ[𝓝 a] 0 := fun h0 ↦ hp_irr.ne_zero <| by
      rw [← ofAnalyticAt_zero]
      exact ofAnalyticAt_congr h0
    have hpa : p_fn a = 0 := by
      by_contra hne
      exact hp_irr.not_isUnit (isUnit_iff.2 (by rwa [eval_ofAnalyticAt]))
    obtain ⟨v, hv⟩ : ∃ v : Fin (n + 1) → ℂ, ¬ (fun t : ℂ ↦ p_fn (a + t • v)) =ᶠ[𝓝 0] 0 := by
      by_contra! hall
      exact hp_ne_zero (hp.eventuallyEq_zero_iff_forall_line.2 hall)
    have hv_ne : v ≠ 0 := fun hv0 ↦ hv <| by
      simp only [hv0, smul_zero, add_zero, hpa]
      exact .of_forall fun _ ↦ rfl
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 1), v i₀ ≠ 0 := by
      by_contra! hall
      exact hv_ne (funext hall)
    let L := basisAlignCLE v i₀ hi₀
    let Φ : ((Fin n → ℂ) × ℂ) → (Fin (n + 1) → ℂ) := fun q ↦ a + L q
    let Ψ : (Fin (n + 1) → ℂ) → ((Fin n → ℂ) × ℂ) := fun z ↦ L.symm (z - a)
    have hΦ_an : AnalyticAt ℂ Φ (0, 0) :=
      analyticAt_const.add (L.toContinuousLinearMap.analyticAt (0, 0))
    have hsub_a : AnalyticAt ℂ (fun z : Fin (n + 1) → ℂ ↦ z - a) a :=
      analyticAt_id.fun_sub analyticAt_const
    have hΨ_an : AnalyticAt ℂ Ψ a :=
      (L.symm.toContinuousLinearMap.analyticAt (a - a)).comp_of_eq hsub_a rfl
    have hΦ0 : Φ (0, 0) = a := by simp [Φ]
    have hleft : Ψ ∘ Φ =ᶠ[𝓝 ((0 : Fin n → ℂ), (0 : ℂ))] id := .of_forall fun q ↦ by
      simp [Φ, Ψ]
    have hright : Φ ∘ Ψ =ᶠ[𝓝 a] id := .of_forall fun z ↦ by
      simp [Φ, Ψ]
    let e_germ : analyticGerms ℂ a ≃+* analyticGerms ℂ ((0 : Fin n → ℂ), (0 : ℂ)) :=
      equivOfInverse Φ Ψ hΦ_an hΨ_an hΦ0 hleft hright
    let p₁ : ((Fin n → ℂ) × ℂ) → ℂ := p_fn ∘ Φ
    let f₁ : ((Fin n → ℂ) × ℂ) → ℂ := f ∘ Φ
    have hp₁ : AnalyticAt ℂ p₁ (0, 0) := hp.comp_of_eq hΦ_an hΦ0
    have hf₁ : AnalyticAt ℂ f₁ (0, 0) := hf.comp_of_eq hΦ_an hΦ0
    have he_p : e_germ (ofAnalyticAt p_fn hp) = ofAnalyticAt p₁ hp₁ :=
      (equivOfInverse_apply _ _ _ _ _ _ _ _).trans (pullback_ofAnalyticAt _ _ _ _ _)
    have he_f : e_germ (ofAnalyticAt f hf) = ofAnalyticAt f₁ hf₁ :=
      (equivOfInverse_apply _ _ _ _ _ _ _ _).trans (pullback_ofAnalyticAt _ _ _ _ _)
    have hp₁_irr : Irreducible (ofAnalyticAt p₁ hp₁) := he_p ▸ hp_irr.map e_germ.toMulEquiv
    have hsub₁ : ∀ᶠ q in 𝓝 ((0 : Fin n → ℂ), (0 : ℂ)), p₁ q = 0 → f₁ q = 0 :=
      (hΦ0 ▸ hΦ_an.continuousAt.tendsto).eventually hsub
    have hline_ne_top : analyticOrderAt (fun w : ℂ ↦ p₁ (0, w)) 0 ≠ ⊤ := by
      rw [ne_eq, analyticOrderAt_eq_top]
      intro h0
      apply hv
      filter_upwards [h0] with w hw
      simpa [p₁, Φ, L, basisAlignCLE_zero_right] using hw
    set k := analyticOrderNatAt (fun w : ℂ ↦ p₁ (0, w)) 0
    have hk_eq : analyticOrderAt (fun w : ℂ ↦ p₁ (0, w)) 0 = (k : ℕ∞) :=
      (Nat.cast_analyticOrderNatAt hline_ne_top).symm
    have hk_pos : 0 < k := by
      rw [Nat.pos_iff_ne_zero]
      intro hk0
      have hz : analyticOrderAt (fun w : ℂ ↦ p₁ (0, w)) 0 = 0 := by rw [hk_eq, hk0]; rfl
      have hne0 : p₁ (0, 0) ≠ 0 :=
        ((hp₁.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl).analyticOrderAt_eq_zero).1 hz
      exact hne0 (by
        change p_fn (a + L (0, 0)) = 0
        rw [show L (0, 0) = 0 from L.map_zero, add_zero, hpa])
    obtain ⟨c, u, hc, hc0, hu, hu0, hprep⟩ := hp₁.exists_weierstrassPreparation hk_eq
    let W_fn : ((Fin n → ℂ) × ℂ) → ℂ := fun q ↦
      (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i q.1)).eval q.2
    have hW_an : AnalyticAt ℂ W_fn (0, 0) := by
      have heq : W_fn = fun q ↦ q.2 ^ k + ∑ i : Fin k, c i q.1 * q.2 ^ (i : ℕ) :=
        funext fun q ↦ TauCeti.Polynomial.eval_monicOfCoeff _ _
      rw [heq]
      exact (analyticAt_snd.pow k).fun_add (Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
        ((hc i).comp_of_eq analyticAt_fst rfl).fun_mul (analyticAt_snd.pow (i : ℕ)))
    have hprep' : p₁ =ᶠ[𝓝 (0, 0)] fun q ↦ W_fn q * u q := by
      filter_upwards [hprep] with q hq
      simpa [W_fn, sub_zero] using hq
    have hu_unit : IsUnit (ofAnalyticAt u hu) := isUnit_iff.2 (by simpa using hu0)
    have hW_assoc : Associated (ofAnalyticAt W_fn hW_an) (ofAnalyticAt p₁ hp₁) :=
      ⟨hu_unit.unit,
        (ofAnalyticAt_mul W_fn u hW_an hu).symm.trans (ofAnalyticAt_congr hprep'.symm)⟩
    have hW_irr : Irreducible (ofAnalyticAt W_fn hW_an) := hW_assoc.symm.irreducible hp₁_irr
    have hsub_W : ∀ᶠ q in 𝓝 ((0 : Fin n → ℂ), (0 : ℂ)), W_fn q = 0 → f₁ q = 0 := by
      filter_upwards [hsub₁, hprep'] with q hq hpq hWq
      exact hq (by rw [hpq, hWq, zero_mul])
    let O_n := analyticGerms ℂ (0 : Fin n → ℂ)
    let c_germ : Fin k → O_n := fun i ↦ ofAnalyticAt (c i) (hc i)
    let W_poly : O_n[X] := TauCeti.Polynomial.monicOfCoeff c_germ
    have hW_monic : W_poly.Monic := TauCeti.Polynomial.monic_monicOfCoeff c_germ
    have hW_deg : W_poly.natDegree = k := TauCeti.Polynomial.natDegree_monicOfCoeff c_germ
    have hfst : AnalyticAt ℂ (Prod.fst : (Fin n → ℂ) × ℂ → Fin n → ℂ) (0, 0) :=
      analyticAt_fst
    let pb : O_n →+* analyticGerms ℂ ((0 : Fin n → ℂ), (0 : ℂ)) :=
      pullback Prod.fst hfst rfl
    let z_germ : analyticGerms ℂ ((0 : Fin n → ℂ), (0 : ℂ)) :=
      ofAnalyticAt Prod.snd analyticAt_snd
    let ev_germ : O_n[X] →+* analyticGerms ℂ ((0 : Fin n → ℂ), (0 : ℂ)) :=
      Polynomial.eval₂RingHom pb z_germ
    have hev_W : ev_germ W_poly = ofAnalyticAt W_fn hW_an := by
      have heq_fn : W_fn = (fun q : (Fin n → ℂ) × ℂ ↦ q.2 ^ k) +
          ∑ i : Fin k, (fun q : (Fin n → ℂ) × ℂ ↦ c i q.1 * q.2 ^ (i : ℕ)) := by
        ext q; simp [W_fn, TauCeti.Polynomial.eval_monicOfCoeff]
      have hW_poly_eq : W_poly = Polynomial.X ^ k +
          ∑ i : Fin k, Polynomial.C (c_germ i) * Polynomial.X ^ (i : ℕ) := by
        ext m : 2
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
        change W_poly.coeff m = _ + (Polynomial.lcoeff O_n m)
          (∑ i : Fin k, Polynomial.C (c_germ i) * Polynomial.X ^ (i : ℕ))
        rw [map_sum]
        simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rcases lt_or_ge m k with hm | hm
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne), zero_add,
            TauCeti.Polynomial.coeff_monicOfCoeff c_germ ⟨m, hm⟩,
            Finset.sum_eq_single ⟨m, hm⟩]
          · simp
          · intro i _ hi
            exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hi
          · simp
        · rw [Finset.sum_eq_zero (fun i _ ↦ ite_eq_right_iff.mpr (fun h ↦ by omega)), add_zero]
          rcases eq_or_lt_of_le hm with rfl | hgt
          · rw [TauCeti.Polynomial.coeff_monicOfCoeff_self,
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'),
              Polynomial.coeff_eq_zero_of_natDegree_lt (hW_deg ▸ hgt)]
      rw [hW_poly_eq, map_add, map_pow, map_sum, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
        show z_germ ^ k = ofAnalyticAt (fun q ↦ q.2 ^ k) (analyticAt_snd.pow k) from
          Subtype.ext (by
            rw [SubmonoidClass.coe_pow, coe_ofAnalyticAt, coe_ofAnalyticAt, ← Germ.coe_pow]
            rfl)]
      have hsum_germ : ∑ i : Fin k, ev_germ (Polynomial.C (c_germ i) * Polynomial.X ^ (i : ℕ)) =
          ofAnalyticAt (∑ i : Fin k, fun q : (Fin n → ℂ) × ℂ ↦ c i q.1 * q.2 ^ (i : ℕ))
            (Finset.analyticAt_sum Finset.univ fun i _ ↦
              ((hc i).comp_of_eq hfst rfl).mul (analyticAt_snd.pow (i : ℕ))) := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum, coe_ofAnalyticAt,
          ← Germ.coe_coeRingHom (l := 𝓝 (0, 0)), map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
        have hpb : pb (c_germ i) =
            ofAnalyticAt (fun q : (Fin n → ℂ) × ℂ ↦ c i q.1)
              ((hc i).comp_of_eq hfst rfl) :=
          pullback_ofAnalyticAt _ _ _ _ _
        rw [hpb]
        dsimp only [z_germ]
        rw [Subring.coe_mul, SubmonoidClass.coe_pow, coe_ofAnalyticAt, coe_ofAnalyticAt,
          ← Germ.coe_pow, ← Germ.coe_mul]
        rfl
      change ofAnalyticAt (fun q ↦ q.2 ^ k) (analyticAt_snd.pow k) +
        ∑ i : Fin k, ev_germ (Polynomial.C (c_germ i) * Polynomial.X ^ (i : ℕ)) =
        ofAnalyticAt W_fn hW_an
      rw [hsum_germ, ← ofAnalyticAt_add]
      exact ofAnalyticAt_congr (.of_forall fun q ↦ by simp [heq_fn])
    have hW_poly_irr : Irreducible W_poly := by
      refine ⟨fun hunit ↦ hW_irr.not_isUnit (hev_W ▸ hunit.map ev_germ), fun A B hAB ↦ ?_⟩
      let ev₀ : O_n →+* ℂ := (analyticGerms.eval (0 : Fin n → ℂ)).toRingHom
      have hW_map0 : W_poly.map ev₀ = Polynomial.X ^ k := by
        ext m
        simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow]
        rcases lt_or_ge m k with hm | hm
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm.ne)]
          change ev₀ (W_poly.coeff ((⟨m, hm⟩ : Fin k) : ℕ)) = 0
          rw [TauCeti.Polynomial.coeff_monicOfCoeff]
          change analyticGerms.eval (0 : Fin n → ℂ) (ofAnalyticAt (c ⟨m, hm⟩) _) = 0
          rw [eval_ofAnalyticAt, hc0 ⟨m, hm⟩]
        · rcases eq_or_lt_of_le hm with rfl | hgt
          · simp [← hW_deg, hW_monic.leadingCoeff]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'),
              Polynomial.coeff_eq_zero_of_natDegree_lt (hW_deg ▸ hgt), map_zero]
      have hev_eval (P : O_n[X]) :
          analyticGerms.eval ((0 : Fin n → ℂ), (0 : ℂ)) (ev_germ P) = (P.map ev₀).eval 0 := by
        induction P using Polynomial.induction_on' with
        | add P₁ P₂ h₁ h₂ => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, h₁, h₂]
        | monomial m g =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
          dsimp only [ev_germ]
          rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
          simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul,
            map_pow]
          have hpb : analyticGerms.eval ((0 : Fin n → ℂ), (0 : ℂ)) (pb g) = ev₀ g := by
            dsimp [pb, ev₀]
            exact eval_pullback _ _ _ _
          rw [hpb]
          cases m with
          | zero => simp
          | succ m =>
            have hz0 : analyticGerms.eval ((0 : Fin n → ℂ), (0 : ℂ)) z_germ = 0 := by
              simp [z_germ, eval_ofAnalyticAt]
            simp [hz0]
      have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← hAB, hW_monic.leadingCoeff]
      have hA_unit : IsUnit A.leadingCoeff := IsUnit.of_mul_eq_one _ hlc
      have hB_unit : IsUnit B.leadingCoeff :=
        IsUnit.of_mul_eq_one A.leadingCoeff (by rw [mul_comm, hlc])
      by_cases hA_deg : A.natDegree = 0
      · left
        obtain ⟨a₀, rfl⟩ := Polynomial.natDegree_eq_zero.1 hA_deg
        simpa using isUnit_C.2 hA_unit
      by_cases hB_deg : B.natDegree = 0
      · right
        obtain ⟨b₀, rfl⟩ := Polynomial.natDegree_eq_zero.1 hB_deg
        simpa using isUnit_C.2 hB_unit
      exfalso
      have hmap_AB : A.map ev₀ * B.map ev₀ = Polynomial.X ^ k := by
        rw [← Polynomial.map_mul, ← hAB, hW_map0]
      have hA_map_deg : (A.map ev₀).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_leadingCoeff_ne_zero _ (hA_unit.map ev₀).ne_zero]
        exact (Polynomial.natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero hA_deg)).ne'
      have hB_map_deg : (B.map ev₀).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_leadingCoeff_ne_zero _ (hB_unit.map ev₀).ne_zero]
        exact (Polynomial.natDegree_pos_iff_degree_pos.1 (Nat.pos_of_ne_zero hB_deg)).ne'
      obtain ⟨rA, hrA⟩ := IsAlgClosed.exists_root (A.map ev₀) hA_map_deg
      obtain ⟨rB, hrB⟩ := IsAlgClosed.exists_root (B.map ev₀) hB_map_deg
      have hrA0 : rA = 0 := by
        have h := congrArg (Polynomial.eval rA) hmap_AB
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          hrA.eq_zero, zero_mul] at h
        exact eq_zero_of_pow_eq_zero h.symm
      have hrB0 : rB = 0 := by
        have h := congrArg (Polynomial.eval rB) hmap_AB
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
          hrB.eq_zero, mul_zero] at h
        exact eq_zero_of_pow_eq_zero h.symm
      rw [hrA0] at hrA
      rw [hrB0] at hrB
      have hnotA : ¬ IsUnit (ev_germ A) :=
        isUnit_iff.not.2 (not_not.2 (by rw [hev_eval]; exact hrA.eq_zero))
      have hnotB : ¬ IsUnit (ev_germ B) :=
        isUnit_iff.not.2 (not_not.2 (by rw [hev_eval]; exact hrB.eq_zero))
      have hmul_germ : ofAnalyticAt W_fn hW_an = ev_germ A * ev_germ B := by
        rw [← hev_W, hAB, map_mul]
      exact (hW_irr.isUnit_or_isUnit hmul_germ).elim hnotA hnotB
    have : CharZero O_n := charZero_of_injective_algebraMap (R := ℂ) fun x y hxy ↦ by
      have hev := congrArg (analyticGerms.eval (0 : Fin n → ℂ)) hxy
      dsimp only [O_n] at hev
      rwa [eval_algebraMap, eval_algebraMap] at hev
    have hW_discr_ne : W_poly.discr ≠ 0 := hW_poly_irr.squarefree.discr_ne_zero
    let freeW : (MvPolynomial (Fin k) ℂ)[X] :=
      TauCeti.Polynomial.monicOfCoeff (fun i : Fin k ↦ MvPolynomial.X i)
    let δ_poly : MvPolynomial (Fin k) ℂ := freeW.discr
    let Δ_fn : (Fin n → ℂ) → ℂ :=
      fun x ↦ (TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x)).discr
    have hΔ_eval (x : Fin n → ℂ) : Δ_fn x = MvPolynomial.eval (fun i ↦ c i x) δ_poly := by
      dsimp [Δ_fn, δ_poly]
      rw [← (TauCeti.Polynomial.monic_monicOfCoeff (fun i : Fin k ↦ MvPolynomial.X i)).discr_map
        (MvPolynomial.eval (fun i ↦ c i x)), TauCeti.Polynomial.map_monicOfCoeff]
      simp
    have hΔ_an : AnalyticAt ℂ Δ_fn 0 :=
      (analyticAt_mvPoly_eval hc δ_poly).congr (.of_forall fun x ↦ (hΔ_eval x).symm)
    have hΔ_germ : ofAnalyticAt Δ_fn hΔ_an = W_poly.discr := by
      have h1 : ofAnalyticAt Δ_fn hΔ_an =
          ofAnalyticAt (fun x ↦ MvPolynomial.eval (fun i ↦ c i x) δ_poly)
            (analyticAt_mvPoly_eval hc δ_poly) :=
        ofAnalyticAt_congr (.of_forall hΔ_eval)
      rw [h1, ofAnalyticAt_mvPoly_eval hc δ_poly]
      let φ : MvPolynomial (Fin k) ℂ →+* O_n := (MvPolynomial.aeval (R := ℂ) c_germ).toRingHom
      have hfree_monic : freeW.Monic := TauCeti.Polynomial.monic_monicOfCoeff _
      change φ freeW.discr = W_poly.discr
      rw [← hfree_monic.discr_map φ, show freeW.map φ = W_poly from by
        simp only [freeW, W_poly, TauCeti.Polynomial.map_monicOfCoeff]
        exact congrArg TauCeti.Polynomial.monicOfCoeff (funext fun i ↦ by simp [φ, c_germ])]
    obtain ⟨q₁, r₁, hq₁, hr₁, hdiv⟩ := hf₁.exists_weierstrassDivision_monicOfCoeff hc hc0
    have hboth : ∀ᶠ q in 𝓝 ((0 : Fin n → ℂ), (0 : ℂ)),
        (W_fn q = 0 → f₁ q = 0) ∧
        f₁ q = W_fn q * q₁ q + ∑ i : Fin k, r₁ i q.1 * q.2 ^ (i : ℕ) :=
      hsub_W.and (hdiv.mono fun q hq ↦ by simpa [W_fn, sub_zero] using hq)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hboth
    let C₀ : ℝ := min (δ / 4) 1
    have hC₀_pos : 0 < C₀ := lt_min (by linarith) one_pos
    have hC₀_le : C₀ ≤ 1 := min_le_right _ _
    have hC₀_lt : 2 * C₀ < δ := by
      have : C₀ ≤ δ / 4 := min_le_left _ _
      linarith
    have hci_le (i : Fin k) : ∀ᶠ x in 𝓝 (0 : Fin n → ℂ), ‖c i x‖ ≤ C₀ ^ k := by
      have hmem : closedBall (0 : ℂ) (C₀ ^ k) ∈ 𝓝 (c i 0) := by
        rw [hc0 i]
        exact closedBall_mem_nhds 0 (pow_pos hC₀_pos k)
      filter_upwards [(hc i).continuousAt.eventually hmem] with x hx
      exact mem_closedBall_zero_iff.1 hx
    have hr_vanish : ∀ᶠ x in 𝓝 (0 : Fin n → ℂ), Δ_fn x ≠ 0 → ∀ i : Fin k, r₁ i x = 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℂ) hδ_pos,
        Filter.eventually_all.2 hci_le] with x hx_ball hx_c hΔx
      let P_x : ℂ[X] := TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x)
      have hPx_monic : P_x.Monic := TauCeti.Polynomial.monic_monicOfCoeff _
      have hPx_deg : P_x.natDegree = k := TauCeti.Polynomial.natDegree_monicOfCoeff _
      have hPx_sep : P_x.Separable := hPx_monic.discr_ne_zero_iff.1 hΔx
      have hPx_nodup : P_x.roots.Nodup := Polynomial.nodup_roots hPx_sep
      have hPx_card : P_x.roots.card = k := by
        rw [IsAlgClosed.card_roots_eq_natDegree, hPx_deg]
      let R_x : ℂ[X] := ∑ i : Fin k, Polynomial.C (r₁ i x) * Polynomial.X ^ (i : ℕ)
      have hRx_zero : R_x = 0 := by
        by_contra hRx_ne
        have hRx_deg : R_x.natDegree < k := by
          have hdeg : R_x.degree < (k : WithBot ℕ) := by
            simpa only [R_x, Polynomial.C_mul_X_pow_eq_monomial] using
              Polynomial.degree_sum_fin_lt (fun i : Fin k ↦ r₁ i x)
          rw [Polynomial.degree_eq_natDegree hRx_ne, Nat.cast_lt] at hdeg
          exact hdeg
        have hsub_roots : P_x.roots ⊆ R_x.roots := by
          intro w hw
          rw [Polynomial.mem_roots hRx_ne]
          have hw_root : P_x.IsRoot w := (Polynomial.mem_roots hPx_monic.ne_zero).1 hw
          have hw_bound : ‖w‖ ≤ 2 * C₀ := by
            refine Polynomial.IsRoot.norm_le_two_mul hPx_monic (fun m hm ↦ ?_) hw_root
            rw [hPx_deg] at hm ⊢
            rw [TauCeti.Polynomial.coeff_monicOfCoeff _ ⟨m, hm⟩]
            exact (hx_c ⟨m, hm⟩).trans
              (pow_le_pow_of_le_one hC₀_pos.le hC₀_le (Nat.sub_le k m))
          have hxw_ball : ((x, w) : (Fin n → ℂ) × ℂ) ∈ ball (0, 0) δ := by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            exact ⟨hx_ball, by simpa [dist_zero_right] using hw_bound.trans_lt hC₀_lt⟩
          have hw_div := hδ hxw_ball
          have hW0 : W_fn (x, w) = 0 := hw_root
          have hf0 := hw_div.1 hW0
          rw [hf0, hW0, zero_mul, zero_add] at hw_div
          simpa only [R_x, Polynomial.IsRoot.def, Polynomial.eval_finsetSum, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using hw_div.2.symm
        have hle_card : P_x.roots.card ≤ R_x.roots.card :=
          Multiset.card_le_card ((Multiset.le_iff_subset hPx_nodup).2 hsub_roots)
        have := hle_card.trans (Polynomial.card_roots' R_x)
        omega
      intro i
      have hcoeff := congrArg (Polynomial.lcoeff ℂ (i : ℕ)) hRx_zero
      dsimp only [R_x] at hcoeff
      rw [map_sum, map_zero] at hcoeff
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
      rw [Finset.sum_eq_single i] at hcoeff
      · simpa using hcoeff
      · intro j _ hj
        exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj.symm
      · simp
    have hr_eq_zero (i : Fin k) : r₁ i =ᶠ[𝓝 (0 : Fin n → ℂ)] 0 := by
      have hmul0 : ∀ᶠ x in 𝓝 (0 : Fin n → ℂ), Δ_fn x * r₁ i x = 0 := by
        filter_upwards [hr_vanish] with x hx
        by_cases hΔx : Δ_fn x = 0
        · simp [hΔx]
        · simp [hx hΔx i]
      have hgerm0 : ofAnalyticAt Δ_fn hΔ_an * ofAnalyticAt (r₁ i) (hr₁ i) = 0 := by
        rw [← ofAnalyticAt_mul, ← ofAnalyticAt_zero]
        exact ofAnalyticAt_congr hmul0
      have hΔ_germ_ne : ofAnalyticAt Δ_fn hΔ_an ≠ 0 := hΔ_germ ▸ hW_discr_ne
      have hr_germ0 : ofAnalyticAt (r₁ i) (hr₁ i) = 0 :=
        (mul_eq_zero.1 hgerm0).resolve_left hΔ_germ_ne
      rw [← ofAnalyticAt_zero, ofAnalyticAt_eq_ofAnalyticAt_iff] at hr_germ0
      exact hr_germ0
    have hr_ev : ∀ᶠ q in 𝓝 ((0 : Fin n → ℂ), (0 : ℂ)), ∀ i : Fin k, r₁ i q.1 = 0 := by
      have hev_all : ∀ᶠ x in 𝓝 (0 : Fin n → ℂ), ∀ i : Fin k, r₁ i x = 0 :=
        Filter.eventually_all.2 hr_eq_zero
      exact hfst.continuousAt.tendsto.eventually hev_all
    have hfW_div : f₁ =ᶠ[𝓝 (0, 0)] fun q ↦ W_fn q * q₁ q := by
      filter_upwards [hdiv, hr_ev] with q hq hqr
      simp only [sub_zero, hqr, zero_mul, Finset.sum_const_zero, add_zero] at hq
      exact hq
    have hdvd_W : ofAnalyticAt W_fn hW_an ∣ ofAnalyticAt f₁ hf₁ := by
      refine ⟨ofAnalyticAt q₁ hq₁, ?_⟩
      rw [← ofAnalyticAt_mul]
      exact ofAnalyticAt_congr hfW_div
    have hdvd_p₁ : ofAnalyticAt p₁ hp₁ ∣ ofAnalyticAt f₁ hf₁ :=
      (hW_assoc.dvd_iff_dvd_left).1 hdvd_W
    rw [← he_p, ← he_f] at hdvd_p₁
    obtain ⟨ψ, hψ⟩ := hdvd_p₁
    exact ⟨e_germ.symm ψ, by
      have := congrArg e_germ.symm hψ
      simpa only [map_mul, RingEquiv.symm_apply_apply] using this⟩

/-- **Principal-ideal Rückert analytic Nullstellensatz**: for complex analytic functions
`f, g : (Fin d → ℂ) → ℂ` at `a`, if `g z = 0 → f z = 0` on a neighborhood of `a`, then there
exist `n > 0` and a complex analytic function `h` at `a` such that `f z ^ n = g z * h z` near
`a`. -/
theorem exists_pow_eq_mul_of_zero_subset_complex {d : ℕ} {f g : (Fin d → ℂ) → ℂ}
    {a : Fin d → ℂ} (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (hsub : ∀ᶠ z in 𝓝 a, g z = 0 → f z = 0) :
    ∃ (n : ℕ) (h : (Fin d → ℂ) → ℂ), 0 < n ∧ AnalyticAt ℂ h a ∧
      ∀ᶠ z in 𝓝 a, f z ^ n = g z * h z := by
  by_cases hg0 : g =ᶠ[𝓝 a] 0
  · refine ⟨1, fun _ ↦ 0, Nat.one_pos, analyticAt_const, ?_⟩
    filter_upwards [hg0, hsub] with z hgz hz
    have hgz' : g z = 0 := hgz
    rw [pow_one, hgz', zero_mul, hz hgz']
  · let φ_g : analyticGerms ℂ a := ofAnalyticAt g hg
    let φ_f : analyticGerms ℂ a := ofAnalyticAt f hf
    have hφg0 : φ_g ≠ 0 := fun h0 ↦ hg0 <| by
      rw [← ofAnalyticAt_zero, ofAnalyticAt_eq_ofAnalyticAt_iff] at h0
      exact h0
    obtain ⟨factors, hfac_irr, hfac_prod⟩ := WfDvdMonoid.exists_factors φ_g hφg0
    have hdvd_each : ∀ p ∈ factors, p ∣ φ_f := by
      intro p hp
      obtain ⟨p_fn, hp_fn, rfl⟩ := exists_ofAnalyticAt p
      have hp_dvd_g : ofAnalyticAt p_fn hp_fn ∣ φ_g :=
        (Multiset.dvd_prod hp).trans hfac_prod.dvd
      obtain ⟨q, hq⟩ := hp_dvd_g
      obtain ⟨q_fn, hq_fn, rfl⟩ := exists_ofAnalyticAt q
      have hgq : g =ᶠ[𝓝 a] fun z ↦ p_fn z * q_fn z :=
        ofAnalyticAt_eq_ofAnalyticAt_iff.1 (hq.trans (ofAnalyticAt_mul p_fn q_fn hp_fn hq_fn).symm)
      have hsub_p : ∀ᶠ z in 𝓝 a, p_fn z = 0 → f z = 0 := by
        filter_upwards [hgq, hsub] with z hgz hz hpz
        exact hz (by rw [hgz, hpz, zero_mul])
      exact dvd_of_irreducible_zero_subset hf hp_fn (hfac_irr _ hp) hsub_p
    have hprod_dvd : factors.prod ∣ φ_f ^ factors.card :=
      prod_dvd_pow_card_of_forall_dvd factors hdvd_each
    have hg_dvd : φ_g ∣ φ_f ^ (factors.card + 1) :=
      hfac_prod.symm.dvd.trans (hprod_dvd.trans (pow_dvd_pow φ_f (Nat.le_succ _)))
    obtain ⟨ψ, hψ⟩ := hg_dvd
    obtain ⟨h, hh, rfl⟩ := exists_ofAnalyticAt ψ
    refine ⟨factors.card + 1, h, Nat.succ_pos _, hh, ?_⟩
    exact ofAnalyticAt_eq_ofAnalyticAt_iff.1
      ((ofAnalyticAt_pow f hf (factors.card + 1)).symm.trans
        (hψ.trans (ofAnalyticAt_mul g h hg hh).symm))

/-- **Brown–McCallum real symmetrization of the principal-ideal analytic Nullstellensatz**: if real
analytic functions `f, g : (Fin d → ℝ) → ℝ` at `a` admit holomorphic extensions `F, G` near the
real point `fun i ↦ (a i : ℂ)` satisfying `G z = 0 → F z = 0` near `a`, then there exist `n > 0`
and a real analytic function `h` at `a` such that `f x ^ n = g x * h x` near `a`. -/
theorem exists_pow_eq_mul_of_zero_subset_real {d : ℕ} {f g : (Fin d → ℝ) → ℝ} {a : Fin d → ℝ}
    {F G : (Fin d → ℂ) → ℂ} (hf : AnalyticAt ℝ f a) (hg : AnalyticAt ℝ g a)
    (hF : AnalyticAt ℂ F (fun i ↦ (a i : ℂ))) (hG : AnalyticAt ℂ G (fun i ↦ (a i : ℂ)))
    (hFr : ∀ᶠ x in 𝓝 a, F (fun i ↦ (x i : ℂ)) = (f x : ℂ))
    (hGr : ∀ᶠ x in 𝓝 a, G (fun i ↦ (x i : ℂ)) = (g x : ℂ))
    (hsub : ∀ᶠ z in 𝓝 (fun i ↦ (a i : ℂ)), G z = 0 → F z = 0) :
    ∃ (n : ℕ) (h : (Fin d → ℝ) → ℝ), 0 < n ∧ AnalyticAt ℝ h a ∧
      ∀ᶠ x in 𝓝 a, f x ^ n = g x * h x := by
  obtain ⟨n, H, hn, hH, hpow⟩ := exists_pow_eq_mul_of_zero_subset_complex hF hG hsub
  have _ : complexify a (ofAnalyticAt f hf) = ofAnalyticAt F hF :=
    complexify_ofAnalyticAt f hf F hF hFr
  have _ : complexify a (ofAnalyticAt g hg) = ofAnalyticAt G hG :=
    complexify_ofAnalyticAt g hg G hG hGr
  let h : (Fin d → ℝ) → ℝ := fun x ↦ (H (fun i ↦ (x i : ℂ))).re
  have hh : AnalyticAt ℝ h a := PaperLib.AnalyticGerms.analyticAt_re_comp hH
  have hreal_tend : Tendsto (fun (x : Fin d → ℝ) i ↦ (x i : ℂ)) (𝓝 a)
      (𝓝 (fun i ↦ (a i : ℂ))) :=
    (by fun_prop : Continuous (fun (x : Fin d → ℝ) i ↦ (x i : ℂ))).continuousAt.tendsto
  refine ⟨n, h, hn, hh, ?_⟩
  filter_upwards [hFr, hGr, hreal_tend.eventually hpow] with x hxF hxG hxpow
  have hc_eq : ((f x : ℂ) ^ n) = (g x : ℂ) * H (fun i ↦ (x i : ℂ)) := by
    rw [← hxF, ← hxG, hxpow]
  have hre := congrArg Complex.re hc_eq
  simpa only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.re_ofReal_mul, h] using hre

end RuckertNullstellensatz

/-! ### 3. Analytic Variety Delineability and Equational Delineability Conjecture -/

section VarietyDelineability

/-- A polynomial system `F : Fin t → MvPolynomial (Fin d ⊕ Fin t) ℝ` is *analytic variety
delineable* over a `dim`-dimensional submanifold `S ⊆ ℝ^d` if the real common zero locus of `F`
over `S` is a finite disjoint union of graphs of analytic maps `θ_j : S → ℝ^t`, along each of
which the local complex intersection multiplicity is a positive constant `m_j`. -/
def IsAnalyticVarietyDelineable {d t : ℕ} (dim : ℕ)
    (F : Fin t → MvPolynomial (Fin d ⊕ Fin t) ℝ) (S : Set (Fin d → ℝ)) : Prop :=
  ∃ (k : ℕ) (θ : Fin k → (Fin d → ℝ) → (Fin t → ℝ)) (m : Fin k → ℕ),
    (∀ j, TauCeti.AnalyticOnSubmanifold dim (θ j) S) ∧
    (∀ i j, i ≠ j → ∀ x ∈ S, θ i x ≠ θ j x) ∧
    (∀ x ∈ S, ∀ y : Fin t → ℝ,
      (∀ l, MvPolynomial.eval (Sum.elim x y) (F l) = 0) ↔ ∃ j, θ j x = y) ∧
    (∀ j, 0 < m j) ∧
    (∀ j, ∀ x ∈ S,
      complexIntersectionMult
        (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (F l))
        (fun i ↦ (θ j x i : ℂ)) = (m j : ℕ∞))

@[simp, grind =] theorem isAnalyticVarietyDelineable_iff {d t : ℕ} {dim : ℕ}
    {F : Fin t → MvPolynomial (Fin d ⊕ Fin t) ℝ} {S : Set (Fin d → ℝ)} :
    IsAnalyticVarietyDelineable dim F S ↔
      ∃ (k : ℕ) (θ : Fin k → (Fin d → ℝ) → (Fin t → ℝ)) (m : Fin k → ℕ),
        (∀ j, TauCeti.AnalyticOnSubmanifold dim (θ j) S) ∧
        (∀ i j, i ≠ j → ∀ x ∈ S, θ i x ≠ θ j x) ∧
        (∀ x ∈ S, ∀ y : Fin t → ℝ,
          (∀ l, MvPolynomial.eval (Sum.elim x y) (F l) = 0) ↔ ∃ j, θ j x = y) ∧
        (∀ j, 0 < m j) ∧
        (∀ j, ∀ x ∈ S,
          complexIntersectionMult
            (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (F l))
            (fun i ↦ (θ j x i : ℂ)) = (m j : ℕ∞)) :=
  Iff.rfl

/-- **Equational variety delineability conjecture** (Davenport, England, McCallum, and Uncu,
*Mathematics in Computer Science* 19, 12, 2025; generalizing McCallum and Brown, ISSAC 2009 from
`t = 2` to arbitrary `t ≥ 1`).

Let `F = (F_0, …, F_{t-1}) ∈ ℝ[x_0, …, x_{d-1}, y_0, …, y_{t-1}]` be pairwise coprime polynomials
of positive fiber total degree, let `D ∈ ℝ[x]` be a nonzero generalized discriminant of `F`, and let
`S ⊆ ℝ^d` be a simply connected `dim`-dimensional real analytic submanifold over which `F` has
constant total complex multiplicity `N`, `D` has constant ambient order of vanishing, and at every
common real zero `(x, y) ∈ S × ℝ^t` of `F` at least one fiber partial derivative
`∂F_i/∂y_j (x, y)` does not vanish. Then `F` is analytic variety delineable over `S`. -/
def EquationalVarietyDelineabilityConjecture : Prop :=
  ∀ (d t dim : ℕ) (_ht : 0 < t)
    (F : Fin t → MvPolynomial (Fin d ⊕ Fin t) ℝ)
    (D : MvPolynomial (Fin d) ℝ) (S : Set (Fin d → ℝ)) (N : ℕ),
    (∀ i, 0 < fiberTotalDegree (F i)) →
    (∀ i j, i ≠ j → IsRelPrime (F i) (F j)) →
    IsGeneralizedDiscriminant F D →
    D ≠ 0 →
    TauCeti.IsAnalyticSubmanifold dim S →
    SimplyConnectedSpace S →
    HasConstantTotalComplexMultiplicity F S N →
    (∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y) →
    (∀ x ∈ S, ∀ y : Fin t → ℝ,
      (∀ i, MvPolynomial.eval (Sum.elim x y) (F i) = 0) →
      ∃ i j, MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr j) (F i)) ≠ 0) →
    IsAnalyticVarietyDelineable dim F S

theorem equationalVarietyDelineabilityConjecture_iff :
    EquationalVarietyDelineabilityConjecture ↔
      ∀ (d t dim : ℕ) (_ht : 0 < t)
        (F : Fin t → MvPolynomial (Fin d ⊕ Fin t) ℝ)
        (D : MvPolynomial (Fin d) ℝ) (S : Set (Fin d → ℝ)) (N : ℕ),
        (∀ i, 0 < fiberTotalDegree (F i)) →
        (∀ i j, i ≠ j → IsRelPrime (F i) (F j)) →
        IsGeneralizedDiscriminant F D →
        D ≠ 0 →
        TauCeti.IsAnalyticSubmanifold dim S →
        SimplyConnectedSpace S →
        HasConstantTotalComplexMultiplicity F S N →
        (∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y) →
        (∀ x ∈ S, ∀ y : Fin t → ℝ,
          (∀ i, MvPolynomial.eval (Sum.elim x y) (F i) = 0) →
          ∃ i j, MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr j) (F i)) ≠ 0) →
        IsAnalyticVarietyDelineable dim F S :=
  Iff.rfl

/-- View a polynomial `f ∈ R[x_0, …, x_{d-1}, y_0]` with one fiber variable as a univariate
polynomial in `y_0` over `R[x_0, …, x_{d-1}]`. -/
noncomputable def fiberUnivariate {d : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin d ⊕ Fin 1) R) : Polynomial (MvPolynomial (Fin d) R) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Sum.elim (Polynomial.C ∘ MvPolynomial.X) (fun _ ↦ Polynomial.X)) f

theorem fiberUnivariate_def {d : ℕ} {R : Type*} [CommSemiring R]
    (f : MvPolynomial (Fin d ⊕ Fin 1) R) :
    fiberUnivariate f =
      MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
        (Sum.elim (Polynomial.C ∘ MvPolynomial.X) (fun _ ↦ Polynomial.X)) f := by rfl

@[simp, grind =] theorem fiberUnivariate_C {d : ℕ} {R : Type*} [CommSemiring R] (c : R) :
    fiberUnivariate (MvPolynomial.C c : MvPolynomial (Fin d ⊕ Fin 1) R) =
      Polynomial.C (MvPolynomial.C c) := by simp [fiberUnivariate]

@[simp, grind =] theorem fiberUnivariate_zero {d : ℕ} {R : Type*} [CommSemiring R] :
    fiberUnivariate (0 : MvPolynomial (Fin d ⊕ Fin 1) R) = 0 := by simp [fiberUnivariate]

@[simp, grind =] theorem fiberUnivariate_one {d : ℕ} {R : Type*} [CommSemiring R] :
    fiberUnivariate (1 : MvPolynomial (Fin d ⊕ Fin 1) R) = 1 := by simp [fiberUnivariate]

@[simp, grind =] theorem fiberUnivariate_add {d : ℕ} {R : Type*} [CommSemiring R]
    (f g : MvPolynomial (Fin d ⊕ Fin 1) R) :
    fiberUnivariate (f + g) = fiberUnivariate f + fiberUnivariate g := by simp [fiberUnivariate]

@[simp, grind =] theorem fiberUnivariate_mul {d : ℕ} {R : Type*} [CommSemiring R]
    (f g : MvPolynomial (Fin d ⊕ Fin 1) R) :
    fiberUnivariate (f * g) = fiberUnivariate f * fiberUnivariate g := by simp [fiberUnivariate]

@[simp, grind =] theorem fiberUnivariate_X_inl {d : ℕ} {R : Type*} [CommSemiring R] (i : Fin d) :
    fiberUnivariate (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin d ⊕ Fin 1) R) =
      Polynomial.C (MvPolynomial.X i) := by simp [fiberUnivariate]

@[simp, grind =] theorem fiberUnivariate_X_inr {d : ℕ} {R : Type*} [CommSemiring R] (j : Fin 1) :
    fiberUnivariate (MvPolynomial.X (Sum.inr j) : MvPolynomial (Fin d ⊕ Fin 1) R) =
      Polynomial.X := by simp [fiberUnivariate]

@[simp, grind =] theorem eval_map_eval_fiberUnivariate {d : ℕ} {R : Type*} [CommRing R]
    (x : Fin d → R) (y : R) (f : MvPolynomial (Fin d ⊕ Fin 1) R) :
    ((fiberUnivariate f).map (MvPolynomial.eval x)).eval y =
      MvPolynomial.eval (Sum.elim x fun _ ↦ y) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => cases k <;> simp [hp]

theorem specializeBase_ofReal_eq_aeval_fiberUnivariate {d : ℕ}
    (x : Fin d → ℝ) (f : MvPolynomial (Fin d ⊕ Fin 1) ℝ) :
    specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f =
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ)
        (((fiberUnivariate f).map (MvPolynomial.eval x)).map (algebraMap ℝ ℂ)) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    cases k with
    | inl i => simp [hp]
    | inr j =>
      rw [Subsingleton.elim j 0]
      simp [hp]

/-- **Unconditional `t = 1` analytic variety delineability**: a polynomial `f ∈ ℝ[x_0, …, x_{d-1},
y_0]` with nonzero fibers of constant degree over a preconnected `dim`-dimensional real analytic
submanifold `S`, whose univariate discriminant `discr_y(f)` is nonzero and has constant ambient
order along `S`, is analytic variety delineable over `S`. -/
theorem isAnalyticVarietyDelineable_fin_one_of_orderAt_discr_eq {d dim : ℕ}
    {f : MvPolynomial (Fin d ⊕ Fin 1) ℝ} {S : Set (Fin d → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold dim S) (hconn : IsPreconnected S)
    (hf : ∀ x ∈ S, (fiberUnivariate f).map (MvPolynomial.eval x) ≠ 0)
    (hdegree : ∀ x ∈ S, ∀ y ∈ S,
      ((fiberUnivariate f).map (MvPolynomial.eval x)).natDegree =
        ((fiberUnivariate f).map (MvPolynomial.eval y)).natDegree)
    (hdiscr : (fiberUnivariate f).discr ≠ 0)
    (horder : ∀ x ∈ S, ∀ y ∈ S,
      (fiberUnivariate f).discr.orderAt x = (fiberUnivariate f).discr.orderAt y) :
    IsAnalyticVarietyDelineable dim ![f] S := by
  obtain ⟨D, hr, _⟩ :=
    TauCeti.exists_analytic_delineation_of_orderAt_discr_eq hS hconn hf hdegree hdiscr horder
  let r : Fin D.count → (Fin d → ℝ) → ℝ := fun j ↦ (hr j).choose
  have hr_an (j : Fin D.count) : TauCeti.AnalyticOnSubmanifold dim (r j) S := (hr j).choose_spec.1
  have hr_eq (j : Fin D.count) (x : S) : r j x = D.root j x := (hr j).choose_spec.2 x
  let θ : Fin D.count → (Fin d → ℝ) → (Fin 1 → ℝ) := fun j x _ ↦ r j x
  let m : Fin D.count → ℕ := fun j ↦ D.multiplicity () j
  refine ⟨D.count, θ, m, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [TauCeti.analyticOnSubmanifold_iff]
    intro x hx
    obtain ⟨e, hxe, he, ha⟩ := TauCeti.analyticOnSubmanifold_iff.1 (hr_an j) x hx
    exact ⟨e, hxe, he, AnalyticAt.pi fun _ ↦ ha⟩
  · intro i j hij x hx heq
    have hxy : D.root i ⟨x, hx⟩ = D.root j ⟨x, hx⟩ := by
      simpa only [θ, ← hr_eq] using congrFun heq 0
    exact hij ((D.strictMono_root ⟨x, hx⟩).injective hxy)
  · intro x hx y
    have hy : y = fun _ ↦ y 0 := funext fun l ↦ by rw [Subsingleton.elim l 0]
    have hzero : (∀ l : Fin 1, MvPolynomial.eval (Sum.elim x y) (![f] l) = 0) ↔
        ((fiberUnivariate f).map (MvPolynomial.eval x)).IsRoot (y 0) := by
      conv_lhs => rw [hy]
      rw [Fin.forall_fin_one, Matrix.cons_val_zero, Polynomial.IsRoot.def,
        eval_map_eval_fiberUnivariate]
    rw [hzero, D.isRoot_iff (k := ()) (x := ⟨x, hx⟩) (hf x hx) (y 0)]
    refine ⟨fun ⟨j, hj, _⟩ ↦ ⟨j, funext fun l ↦ ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j, ?_, ?_⟩⟩
    · dsimp only [θ]
      rw [hr_eq j ⟨x, hx⟩, hj]
      exact (congrFun hy l).symm
    · simpa [θ, hr_eq j ⟨x, hx⟩] using (congrFun hj 0)
    · obtain ⟨⟨⟩, hpos⟩ := D.exists_multiplicity_pos j
      exact hpos
  · intro j
    obtain ⟨⟨⟩, hpos⟩ := D.exists_multiplicity_pos j
    exact hpos
  · intro j x hx
    let q_x : ℝ[X] := (fiberUnivariate f).map (MvPolynomial.eval x)
    have hq_ne : q_x.map (algebraMap ℝ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff Complex.ofReal_injective).2 (hf x hx)
    have hG : (fun l : Fin 1 ↦
          specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f] l)) =
        fun _ : Fin 1 ↦ Polynomial.aeval (MvPolynomial.X 0) (q_x.map (algebraMap ℝ ℂ)) := by
      ext l
      rw [Subsingleton.elim l 0, Matrix.cons_val_zero,
        specializeBase_ofReal_eq_aeval_fiberUnivariate]
    have hθ0 : (θ j x 0 : ℂ) = algebraMap ℝ ℂ (r j x) := rfl
    rw [hG, complexIntersectionMult_fin_one_eq_rootMultiplicity hq_ne, hθ0,
      ← Polynomial.eq_rootMultiplicity_map (FaithfulSMul.algebraMap_injective ℝ ℂ),
      hr_eq j ⟨x, hx⟩, D.rootMultiplicity_root () j ⟨x, hx⟩]

end VarietyDelineability

end AlgebraicGeometry
