module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.CalderonVaillancourt
public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import PaperLib.Meta.Megatheorem
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Comp
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.ConicLift
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Continuity
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Deriv
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Elliptic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.ExternalProduct
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.HomogeneousAbove
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Map
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Remainder
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.SmulLeft
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Topology
public import TauCeti.Analysis.Pseudodifferential.Symbol.Elliptic
public import TauCeti.Analysis.Pseudodifferential.Symbol.Map
public import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp

import PaperLib.Analysis.PseudodifferentialHyperbolic.KohnNirenbergProof
import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication

/-!
# The Global Uniform Kohn–Nirenberg Symbolic Calculus and Elliptic Parametrices

This module develops the global uniform Kohn–Nirenberg symbolic calculus on `ℝⁿ` for uniform
Hörmander symbols `a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, V))` (`TauCeti.Symbol.IsUniform`) acting on
Bessel-potential Sobolev spaces `H^s(ℝⁿ, V)`.

We first establish (under standard Lean axioms) pointwise adjoint API
(`TauCeti.Symbol.pointwiseAdjoint`), inclusion
compatibility of Sobolev extensions, and the four predicates characterizing a global uniform
Kohn–Nirenberg Sobolev calculus (`TauCeti.Symbol.HasKohnNirenbergComposition`,
`TauCeti.Symbol.HasKohnNirenbergAdjoint`, `TauCeti.Symbol.HasGlobalEllipticParametrix`, and
`TauCeti.Symbol.IsKohnNirenbergSobolevCalculus`). We then prove base cases in Lean with standard
axioms (exact Bessel
potentials and invertible constant symbols, together with constant-symbol formal adjoints) and
(under standard Lean axioms) non-tautology and sharpness counterexamples (failure of the identically
zero family and
failure of elliptic a priori bounds for the zero symbol when `-N < s`). Finally, we prove the
canonical Kohn–Nirenberg global uniform calculus theorem
(`TauCeti.Symbol.kohnNirenberg_uniform_calculus`) and derive its standard consequences in Lean with
standard axioms
(alongside the `@[megatheorem_corollary]` full-range `0 ≤ δ ≤ ρ`, `δ < 1` Calderón–Vaillancourt
theorem closing `ρ = 1, 0 ≤ δ < 1`): unique `H^s → H^{s - m}` Sobolev mapping, Bessel-shift
conjugation to `H⁰ → H⁰`, uniform sharp composition and classical principal-symbol multiplication,
commutator order reduction (both general commuting-principal systems and scalar symbols), formal
`L²` adjoints, and global elliptic a priori Sobolev regularity estimates.

## Main declarations

* `TauCeti.Symbol.pointwiseAdjoint`, `TauCeti.Symbol.pointwiseAdjoint_def`,
  `TauCeti.Symbol.coefficient_pointwiseAdjoint`, `TauCeti.Symbol.IsUniform.pointwiseAdjoint`,
  `TauCeti.Symbol.pointwiseAdjoint_pointwiseAdjoint`, `TauCeti.Symbol.pointwiseAdjoint_const`
* `TauCeti.Symbol.inclusion_comp_eq_comp_inclusion_of_isSobolevExtension`,
  `TauCeti.Symbol.isSobolevExtension_postcomp_const`
* `TauCeti.Symbol.HasKohnNirenbergComposition`,
  `TauCeti.Symbol.hasKohnNirenbergComposition_def`,
  `TauCeti.Symbol.hasKohnNirenbergComposition_iff`,
  `TauCeti.Symbol.HasKohnNirenbergAdjoint`,
  `TauCeti.Symbol.hasKohnNirenbergAdjoint_def`,
  `TauCeti.Symbol.hasKohnNirenbergAdjoint_iff`,
  `TauCeti.Symbol.HasGlobalEllipticParametrix`,
  `TauCeti.Symbol.hasGlobalEllipticParametrix_def`,
  `TauCeti.Symbol.hasGlobalEllipticParametrix_iff`,
  `TauCeti.Symbol.IsKohnNirenbergSobolevCalculus`,
  `TauCeti.Symbol.isKohnNirenbergSobolevCalculus_def`,
  `TauCeti.Symbol.isKohnNirenbergSobolevCalculus_iff`,
  `TauCeti.Symbol.IsKohnNirenbergSobolevCalculus.inclusion_comm`
* `TauCeti.Symbol.besselPotential_exact_parametrix_and_elliptic_bound`,
  `TauCeti.Symbol.const_equiv_exact_parametrix_and_elliptic_bound`,
  `TauCeti.Symbol.hasKohnNirenbergAdjoint_const`,
  `TauCeti.Symbol.not_hasKohnNirenbergAdjoint_const_id_zero`,
  `TauCeti.Symbol.not_hasKohnNirenbergComposition_two_smul_besselShiftCLM`,
  `TauCeti.Symbol.not_hasGlobalEllipticParametrix_zero`,
  `TauCeti.Symbol.not_isKohnNirenbergSobolevCalculus_zero`,
  `TauCeti.Symbol.not_elliptic_apriori_bound_zero_symbol`
* `TauCeti.Symbol.kohnNirenberg_uniform_calculus`
* `TauCeti.calderonVaillancourt_le_one_Lp`,
  `TauCeti.Symbol.existsUnique_sobolevMapping_of_isUniform`,
  `TauCeti.Symbol.exists_sobolevMapping_bessel_conjugate`,
  `TauCeti.Symbol.exists_uniform_sharp_symbol`,
  `TauCeti.Symbol.exists_classical_sharp_symbol`,
  `TauCeti.Symbol.commutator_mem_lowerOrder`,
  `TauCeti.Symbol.scalar_commutator_mem_lowerOrder`,
  `TauCeti.Symbol.exists_uniform_adjoint`,
  `TauCeti.Symbol.elliptic_apriori_sobolev_bound`
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform TemperedDistribution Metric
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace InnerProductSpace
  ContDiff

namespace TauCeti

/-! ### Full-range Calderón–Vaillancourt `L²` continuity (`0 ≤ δ ≤ ρ`, `δ < 1`) -/

/-- **Calderón–Vaillancourt `L²` continuity for `0 ≤ δ ≤ ρ` and `δ < 1`** (in particular closing
the boundary case `ρ = 1`, `0 ≤ δ < 1` via symbol-class monotonicity `S^0_{ρ, δ} ⊆ S^0_{δ, δ}`):
for complex Hilbert spaces `V` and `W`, every uniform symbol `a ∈ S^0_{ρ, δ}(ℝⁿ; 𝓛(V, W))` with
`0 ≤ δ ≤ ρ` and `δ < 1` extends from Schwartz space to a bounded linear operator
`L²(ℝⁿ; V) →L[ℂ] L²(ℝⁿ; W)`. -/
theorem calderonVaillancourt_le_one_Lp {n : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {ρ δ : ℝ} (hδ0 : 0 ≤ δ) (hδρ : δ ≤ ρ) (hδ1 : δ < 1)
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (ha : IsUniformSymbol 0 ρ δ a) :
    ∃ T : Lp V 2 (volume : Measure (CoordinateSpace n)) →L[ℂ]
        Lp W 2 (volume : Measure (CoordinateSpace n)),
      ∀ u : 𝓢(CoordinateSpace n, V),
        T (u.toLp 2 volume) =ᵐ[volume] quantizeSchwartzValue a u := by
  exact calderonVaillancourt_rhoDelta_Lp hδ0 le_rfl hδ1 (ha.mono le_rfl hδρ le_rfl)

namespace Symbol

/-! ### Pointwise Hilbert-space adjoint symbols -/

section PointwiseAdjoint

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m : ℝ}

/-- The pointwise Hilbert-space adjoint symbol `a†(x, ξ) = a(x, ξ)†` of a symbol
`a ∈ S^m_{1,0}(ℝⁿ; 𝓛(V, W))`, a symbol of the same order `m` with values in `𝓛(W, V)`. -/
def pointwiseAdjoint (a : Symbol n V W m) : Symbol n W V m :=
  a.map ContinuousLinearMap.adjointRealCLM

/-- Definitional unfolding of `TauCeti.Symbol.pointwiseAdjoint`. -/
theorem pointwiseAdjoint_def (a : Symbol n V W m) :
    a.pointwiseAdjoint = a.map ContinuousLinearMap.adjointRealCLM := by
  rfl

/-- Pointwise coefficient of `a.pointwiseAdjoint`: the Hilbert-space adjoint `(a(x, ξ))†`. -/
@[simp, grind =]
theorem coefficient_pointwiseAdjoint (a : Symbol n V W m)
    (z : CoordinateSpace n × CoordinateSpace n) :
    a.pointwiseAdjoint.coefficient z = (a.coefficient z).adjoint := by
  simp [pointwiseAdjoint]

/-- Taking the pointwise Hilbert-space adjoint preserves uniform symbol estimates. -/
theorem IsUniform.pointwiseAdjoint {a : Symbol n V W m} (ha : a.IsUniform) :
    a.pointwiseAdjoint.IsUniform :=
  ha.map ContinuousLinearMap.adjointRealCLM

/-- Pointwise Hilbert-space adjoint is an involution on symbols. -/
@[simp]
theorem pointwiseAdjoint_pointwiseAdjoint (a : Symbol n V W m) :
    a.pointwiseAdjoint.pointwiseAdjoint = a := by
  ext1
  funext z
  simp [ContinuousLinearMap.adjoint_adjoint]

/-- Pointwise adjoint of a constant symbol `Symbol.const T` is `Symbol.const T.adjoint`. -/
@[simp]
theorem pointwiseAdjoint_const (T : V →L[ℂ] W) :
    (const (n := n) T).pointwiseAdjoint = const (n := n) T.adjoint := by
  ext1
  funext z
  simp

end PointwiseAdjoint

/-! ### standard Lean axioms Sobolev extension compatibility lemmas -/

section SobolevExtensionHelpers

variable {n : ℕ} {m : ℝ}

/-- Any two Sobolev extensions of the same symbol `a` across nested Bessel-potential orders
`s₂ ≤ s₁` and `r₂ ≤ r₁` commute with the canonical Sobolev inclusions. -/
theorem inclusion_comp_eq_comp_inclusion_of_isSobolevExtension {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {s₁ s₂ r₁ r₂ : ℝ} (hs : s₂ ≤ s₁) (hr : r₂ ≤ r₁) {a : Symbol n V W m}
    {L₁ : H^{s₁}(CoordinateSpace n, V) →L[ℂ] H^{r₁}(CoordinateSpace n, W)}
    {L₂ : H^{s₂}(CoordinateSpace n, V) →L[ℂ] H^{r₂}(CoordinateSpace n, W)}
    (h₁ : IsSobolevExtension s₁ r₁ a L₁) (h₂ : IsSobolevExtension s₂ r₂ a L₂) :
    BesselPotentialSpace.inclusion hr ∘L L₁ = L₂ ∘L BesselPotentialSpace.inclusion hs :=
  eq_of_isSobolevExtension (isSobolevExtension_inclusion_comp hr h₁)
    (isSobolevExtension_comp_inclusion hs h₂)

/-- For any continuous linear operator `T : V →L[ℂ] W` between complex Banach spaces,
postcomposition on `H^s(ℝⁿ, V)` is a Sobolev extension of the order-`0` constant symbol
`Symbol.const T`. -/
theorem isSobolevExtension_postcomp_const {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (s : ℝ) (T : V →L[ℂ] W) :
    IsSobolevExtension s s (const (n := n) T)
      (BesselPotentialSpace.postcomp (CoordinateSpace n) s 2 T) := by
  rw [isSobolevExtension_iff]
  intro u φ
  rw [← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hq : quantizeSchwartzValue (const (n := n) T).coefficient u x = T (u x) := by
    rw [← quantizeUniformCLM_apply _ (isUniform_const T), quantizeUniformCLM_const,
      SchwartzMap.postcompCLM_apply]
  rw [hq, SchwartzMap.postcompCLM_apply]

end SobolevExtensionHelpers

/-! ### Predicates for the global uniform Kohn–Nirenberg symbolic calculus -/

section CalculusPredicates

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Symbolic composition relation `c = a # b` for uniform symbols `a ∈ S^{m₁}_{\mathrm{unif}}` and
`b ∈ S^{m₂}_{\mathrm{unif}}` relative to a Sobolev quantization family `OpSob`: there exist a
uniform composition symbol `c ∈ S^{m₁ + m₂}_{\mathrm{unif}}` and a uniform lower-order remainder
`r ∈ S^{m₁ + m₂ - 1}_{\mathrm{unif}}` such that `OpSob(a) ∘ OpSob(b) = OpSob(c)` as tempered
distributions on every `H^s(ℝⁿ, V)`, `c - a ∘ b = r` pointwise, and if `a` and `b` are classical
symbols then `c` is classical with principal symbol `a_{m₁} ∘ b_{m₂}`. -/
def HasKohnNirenbergComposition
    (OpSob : ∀ (m s : ℝ) (a : Symbol n V V m), a.IsUniform →
      H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V))
    {m₁ m₂ : ℝ} {a : Symbol n V V m₁} {b : Symbol n V V m₂}
    (ha : a.IsUniform) (hb : b.IsUniform) : Prop :=
  ∃ (c : Symbol n V V (m₁ + m₂)) (hc : c.IsUniform)
    (r : Symbol n V V (m₁ + m₂ - 1)) (_ : r.IsUniform),
    (∀ (s : ℝ) (u : H^{s}(CoordinateSpace n, V)),
      (OpSob m₁ (s - m₂) a ha (OpSob m₂ s b hb u)).toDistr =
        (OpSob (m₁ + m₂) s c hc u).toDistr) ∧
    (∀ z, c.coefficient z - (a.comp b).coefficient z = r.coefficient z) ∧
    (∀ (aCl : ClassicalSymbol n V V m₁) (bCl : ClassicalSymbol n V V m₂),
      aCl.toSymbol = a → bCl.toSymbol = b →
      ∃ cCl : ClassicalSymbol n V V (m₁ + m₂),
        cCl.toSymbol = c ∧ cCl.principal = aCl.principal.comp bCl.principal)

/-- Definitional unfolding of `TauCeti.Symbol.HasKohnNirenbergComposition`. -/
theorem hasKohnNirenbergComposition_def
    {OpSob : ∀ (m s : ℝ) (a : Symbol n V V m), a.IsUniform →
      H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V)}
    {m₁ m₂ : ℝ} {a : Symbol n V V m₁} {b : Symbol n V V m₂}
    {ha : a.IsUniform} {hb : b.IsUniform} :
    HasKohnNirenbergComposition OpSob ha hb ↔
      ∃ (c : Symbol n V V (m₁ + m₂)) (hc : c.IsUniform)
        (r : Symbol n V V (m₁ + m₂ - 1)) (_ : r.IsUniform),
        (∀ (s : ℝ) (u : H^{s}(CoordinateSpace n, V)),
          (OpSob m₁ (s - m₂) a ha (OpSob m₂ s b hb u)).toDistr =
            (OpSob (m₁ + m₂) s c hc u).toDistr) ∧
        (∀ z, c.coefficient z - (a.comp b).coefficient z = r.coefficient z) ∧
        (∀ (aCl : ClassicalSymbol n V V m₁) (bCl : ClassicalSymbol n V V m₂),
          aCl.toSymbol = a → bCl.toSymbol = b →
          ∃ cCl : ClassicalSymbol n V V (m₁ + m₂),
            cCl.toSymbol = c ∧ cCl.principal = aCl.principal.comp bCl.principal) :=
  Iff.rfl

/-- Characterization of `TauCeti.Symbol.HasKohnNirenbergComposition`. -/
@[simp, grind =]
theorem hasKohnNirenbergComposition_iff
    {OpSob : ∀ (m s : ℝ) (a : Symbol n V V m), a.IsUniform →
      H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V)}
    {m₁ m₂ : ℝ} {a : Symbol n V V m₁} {b : Symbol n V V m₂}
    {ha : a.IsUniform} {hb : b.IsUniform} :
    HasKohnNirenbergComposition OpSob ha hb ↔
      ∃ (c : Symbol n V V (m₁ + m₂)) (hc : c.IsUniform)
        (r : Symbol n V V (m₁ + m₂ - 1)) (_ : r.IsUniform),
        (∀ (s : ℝ) (u : H^{s}(CoordinateSpace n, V)),
          (OpSob m₁ (s - m₂) a ha (OpSob m₂ s b hb u)).toDistr =
            (OpSob (m₁ + m₂) s c hc u).toDistr) ∧
        (∀ z, c.coefficient z - (a.comp b).coefficient z = r.coefficient z) ∧
        (∀ (aCl : ClassicalSymbol n V V m₁) (bCl : ClassicalSymbol n V V m₂),
          aCl.toSymbol = a → bCl.toSymbol = b →
          ∃ cCl : ClassicalSymbol n V V (m₁ + m₂),
            cCl.toSymbol = c ∧ cCl.principal = aCl.principal.comp bCl.principal) :=
  Iff.rfl

/-- Formal `L²` adjoint symbol relation for `a, aStar ∈ S^m(ℝⁿ; 𝓛(V, V))`: `aStar` is uniform,
`∫ ⟪Op(a) u, v⟫ = ∫ ⟪u, Op(aStar) v⟫` for all Schwartz functions `u, v ∈ 𝓢(ℝⁿ, V)`, and
`aStar - a†` agrees with a uniform symbol of order `m - 1`. -/
def HasKohnNirenbergAdjoint {m : ℝ} (a aStar : Symbol n V V m) : Prop :=
  aStar.IsUniform ∧
  (∀ u v : 𝓢(CoordinateSpace n, V),
    ∫ x, ⟪quantizeSchwartzValue a.coefficient u x, v x⟫_ℂ =
      ∫ x, ⟪u x, quantizeSchwartzValue aStar.coefficient v x⟫_ℂ) ∧
  ∃ r : Symbol n V V (m - 1), r.IsUniform ∧
    ∀ z, aStar.coefficient z - (a.coefficient z).adjoint = r.coefficient z

/-- Definitional unfolding of `TauCeti.Symbol.HasKohnNirenbergAdjoint`. -/
theorem hasKohnNirenbergAdjoint_def {m : ℝ} {a aStar : Symbol n V V m} :
    HasKohnNirenbergAdjoint a aStar ↔
      aStar.IsUniform ∧
      (∀ u v : 𝓢(CoordinateSpace n, V),
        ∫ x, ⟪quantizeSchwartzValue a.coefficient u x, v x⟫_ℂ =
          ∫ x, ⟪u x, quantizeSchwartzValue aStar.coefficient v x⟫_ℂ) ∧
      ∃ r : Symbol n V V (m - 1), r.IsUniform ∧
        ∀ z, aStar.coefficient z - (a.coefficient z).adjoint = r.coefficient z :=
  Iff.rfl

/-- Characterization of `TauCeti.Symbol.HasKohnNirenbergAdjoint`. -/
@[simp, grind =]
theorem hasKohnNirenbergAdjoint_iff {m : ℝ} {a aStar : Symbol n V V m} :
    HasKohnNirenbergAdjoint a aStar ↔
      aStar.IsUniform ∧
      (∀ u v : 𝓢(CoordinateSpace n, V),
        ∫ x, ⟪quantizeSchwartzValue a.coefficient u x, v x⟫_ℂ =
          ∫ x, ⟪u x, quantizeSchwartzValue aStar.coefficient v x⟫_ℂ) ∧
      ∃ r : Symbol n V V (m - 1), r.IsUniform ∧
        ∀ z, aStar.coefficient z - (a.coefficient z).adjoint = r.coefficient z :=
  Iff.rfl

/-- Global elliptic parametrix relation of smoothing order `K` for a uniform symbol
`p ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, V))` relative to a Sobolev quantization family `OpSob`: there
exist a uniform symbol `q ∈ S^{-m}_{\mathrm{unif}}` and uniform remainders
`rL, rR ∈ S^{-K}_{\mathrm{unif}}` such that `OpSob(q) ∘ OpSob(p) = I + OpSob(rL)` and
`OpSob(p) ∘ OpSob(q) = I + OpSob(rR)` as tempered distributions on every `H^s(ℝⁿ, V)`. -/
def HasGlobalEllipticParametrix
    (OpSob : ∀ (m s : ℝ) (a : Symbol n V V m), a.IsUniform →
      H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V))
    {m : ℝ} {p : Symbol n V V m} (hp : p.IsUniform) (K : ℝ) : Prop :=
  ∃ (q : Symbol n V V (-m)) (hq : q.IsUniform)
    (rL rR : Symbol n V V (-K)) (hrL : rL.IsUniform) (hrR : rR.IsUniform),
    (∀ (s : ℝ) (u : H^{s}(CoordinateSpace n, V)),
      (OpSob (-m) (s - m) q hq (OpSob m s p hp u)).toDistr =
        u.toDistr + (OpSob (-K) s rL hrL u).toDistr) ∧
    (∀ (s : ℝ) (u : H^{s}(CoordinateSpace n, V)),
      (OpSob m (s - (-m)) p hp (OpSob (-m) s q hq u)).toDistr =
        u.toDistr + (OpSob (-K) s rR hrR u).toDistr)

/-- Definitional unfolding of `TauCeti.Symbol.HasGlobalEllipticParametrix`. -/
theorem hasGlobalEllipticParametrix_def
    {OpSob : ∀ (m s : ℝ) (a : Symbol n V V m), a.IsUniform →
      H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V)}
    {m : ℝ} {p : Symbol n V V m} {hp : p.IsUniform} {K : ℝ} :
    HasGlobalEllipticParametrix OpSob hp K ↔
      ∃ (q : Symbol n V V (-m)) (hq : q.IsUniform)
        (rL rR : Symbol n V V (-K)) (hrL : rL.IsUniform) (hrR : rR.IsUniform),
        (∀ (s : ℝ) (u : H^{s}(CoordinateSpace n, V)),
          (OpSob (-m) (s - m) q hq (OpSob m s p hp u)).toDistr =
            u.toDistr + (OpSob (-K) s rL hrL u).toDistr) ∧
        (∀ (s : ℝ) (u : H^{s}(CoordinateSpace n, V)),
          (OpSob m (s - (-m)) p hp (OpSob (-m) s q hq u)).toDistr =
            u.toDistr + (OpSob (-K) s rR hrR u).toDistr) :=
  Iff.rfl

/-- Characterization of `TauCeti.Symbol.HasGlobalEllipticParametrix`. -/
@[simp, grind =]
theorem hasGlobalEllipticParametrix_iff
    {OpSob : ∀ (m s : ℝ) (a : Symbol n V V m), a.IsUniform →
      H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V)}
    {m : ℝ} {p : Symbol n V V m} {hp : p.IsUniform} {K : ℝ} :
    HasGlobalEllipticParametrix OpSob hp K ↔
      ∃ (q : Symbol n V V (-m)) (hq : q.IsUniform)
        (rL rR : Symbol n V V (-K)) (hrL : rL.IsUniform) (hrR : rR.IsUniform),
        (∀ (s : ℝ) (u : H^{s}(CoordinateSpace n, V)),
          (OpSob (-m) (s - m) q hq (OpSob m s p hp u)).toDistr =
            u.toDistr + (OpSob (-K) s rL hrL u).toDistr) ∧
        (∀ (s : ℝ) (u : H^{s}(CoordinateSpace n, V)),
          (OpSob m (s - (-m)) p hp (OpSob (-m) s q hq u)).toDistr =
            u.toDistr + (OpSob (-K) s rR hrR u).toDistr) :=
  Iff.rfl

/-- Characterization of a global uniform Kohn–Nirenberg Sobolev quantization family
`OpSob : ∀ m s a, a.IsUniform → H^s(ℝⁿ, V) →L[ℂ] H^{s - m}(ℝⁿ, V)`:
1. Sobolev extension compatibility with `Op(a)` on Schwartz functions;
2. Symbolic composition with lower-order remainder and classical principal-symbol preservation;
3. Formal `L²` adjoint symbols with lower-order remainder;
4. Arbitrary-order global elliptic parametrices for uniformly elliptic symbols. -/
def IsKohnNirenbergSobolevCalculus
    (OpSob : ∀ (m s : ℝ) (a : Symbol n V V m), a.IsUniform →
      H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V)) : Prop :=
  (∀ (m s : ℝ) (a : Symbol n V V m) (ha : a.IsUniform),
    IsSobolevExtension s (s - m) a (OpSob m s a ha)) ∧
  (∀ (m₁ m₂ : ℝ) (a : Symbol n V V m₁) (b : Symbol n V V m₂)
      (ha : a.IsUniform) (hb : b.IsUniform),
    HasKohnNirenbergComposition OpSob ha hb) ∧
  (∀ (m : ℝ) (a : Symbol n V V m), a.IsUniform →
    ∃ aStar : Symbol n V V m, HasKohnNirenbergAdjoint a aStar) ∧
  (∀ (m R K : ℝ) (p : Symbol n V V m) (hp : p.IsUniform),
    0 ≤ R → 0 ≤ K → p.IsUniformlyEllipticAbove R →
    HasGlobalEllipticParametrix OpSob hp K)

/-- Definitional unfolding of `TauCeti.Symbol.IsKohnNirenbergSobolevCalculus`. -/
theorem isKohnNirenbergSobolevCalculus_def
    {OpSob : ∀ (m s : ℝ) (a : Symbol n V V m), a.IsUniform →
      H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V)} :
    IsKohnNirenbergSobolevCalculus OpSob ↔
      (∀ (m s : ℝ) (a : Symbol n V V m) (ha : a.IsUniform),
        IsSobolevExtension s (s - m) a (OpSob m s a ha)) ∧
      (∀ (m₁ m₂ : ℝ) (a : Symbol n V V m₁) (b : Symbol n V V m₂)
          (ha : a.IsUniform) (hb : b.IsUniform),
        HasKohnNirenbergComposition OpSob ha hb) ∧
      (∀ (m : ℝ) (a : Symbol n V V m), a.IsUniform →
        ∃ aStar : Symbol n V V m, HasKohnNirenbergAdjoint a aStar) ∧
      (∀ (m R K : ℝ) (p : Symbol n V V m) (hp : p.IsUniform),
        0 ≤ R → 0 ≤ K → p.IsUniformlyEllipticAbove R →
        HasGlobalEllipticParametrix OpSob hp K) :=
  Iff.rfl

/-- Characterization of `TauCeti.Symbol.IsKohnNirenbergSobolevCalculus`. -/
@[simp, grind =]
theorem isKohnNirenbergSobolevCalculus_iff
    {OpSob : ∀ (m s : ℝ) (a : Symbol n V V m), a.IsUniform →
      H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V)} :
    IsKohnNirenbergSobolevCalculus OpSob ↔
      (∀ (m s : ℝ) (a : Symbol n V V m) (ha : a.IsUniform),
        IsSobolevExtension s (s - m) a (OpSob m s a ha)) ∧
      (∀ (m₁ m₂ : ℝ) (a : Symbol n V V m₁) (b : Symbol n V V m₂)
          (ha : a.IsUniform) (hb : b.IsUniform),
        HasKohnNirenbergComposition OpSob ha hb) ∧
      (∀ (m : ℝ) (a : Symbol n V V m), a.IsUniform →
        ∃ aStar : Symbol n V V m, HasKohnNirenbergAdjoint a aStar) ∧
      (∀ (m R K : ℝ) (p : Symbol n V V m) (hp : p.IsUniform),
        0 ≤ R → 0 ≤ K → p.IsUniformlyEllipticAbove R →
        HasGlobalEllipticParametrix OpSob hp K) :=
  Iff.rfl

/-- Any Kohn–Nirenberg Sobolev calculus family automatically commutes with the canonical Sobolev
inclusions `H^{s₁} ↪ H^{s₂}` (`s₂ ≤ s₁`). -/
theorem IsKohnNirenbergSobolevCalculus.inclusion_comm
    {OpSob : ∀ (m s : ℝ) (a : Symbol n V V m), a.IsUniform →
      H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V)}
    (hCalc : IsKohnNirenbergSobolevCalculus OpSob)
    {m s₁ s₂ : ℝ} (hs : s₂ ≤ s₁) (a : Symbol n V V m) (ha : a.IsUniform) :
    BesselPotentialSpace.inclusion (sub_le_sub_right hs m) ∘L OpSob m s₁ a ha =
      OpSob m s₂ a ha ∘L BesselPotentialSpace.inclusion hs :=
  inclusion_comp_eq_comp_inclusion_of_isSobolevExtension hs (sub_le_sub_right hs m)
    (hCalc.1 m s₁ a ha) (hCalc.1 m s₂ a ha)

end CalculusPredicates

/-! ### Base cases (under standard Lean axioms) and hypothesis-sharpness counterexamples -/

section BaseCasesAndSharpness

/-- **Base Case (under standard Lean axioms) 1 (exact Bessel potential)**: for any complex Banach
space `V` and real
orders `m, s`, the Bessel-potential symbol `Symbol.besselPotential m` is uniform and uniformly
elliptic above `0`, its Sobolev extension `besselShiftCLM s m` has exact two-sided inverse
`besselShiftCLM (s - m) (-m)` with zero remainder, and it satisfies the exact isometric elliptic
a priori identity `‖u‖ = ‖besselShiftCLM s m u‖`. -/
theorem besselPotential_exact_parametrix_and_elliptic_bound
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (m s : ℝ) :
    (besselPotential m : Symbol n V V m).IsUniform ∧
    (besselPotential m : Symbol n V V m).IsUniformlyEllipticAbove 0 ∧
    IsSobolevExtension s (s - m) (besselPotential m : Symbol n V V m) (besselShiftCLM s m) ∧
    IsSobolevExtension (s - m) (s - m - (-m)) (besselPotential (-m) : Symbol n V V (-m))
      (besselShiftCLM (s - m) (-m)) ∧
    (∀ u : H^{s}(CoordinateSpace n, V),
      (besselShiftCLM (s - m) (-m) (besselShiftCLM s m u)).toDistr = u.toDistr) ∧
    (∀ v : H^{s - m}(CoordinateSpace n, V),
      (besselShiftCLM (s - m - (-m)) m (besselShiftCLM (s - m) (-m) v)).toDistr = v.toDistr) ∧
    (∀ u : H^{s}(CoordinateSpace n, V), ‖u‖ = ‖besselShiftCLM s m u‖) := by
  refine ⟨isUniform_besselPotential m, isUniformlyEllipticAbove_besselPotential m 0,
    isSobolevExtension_besselShiftCLM s m, isSobolevExtension_besselShiftCLM (s - m) (-m),
    fun u ↦ ?_, fun v ↦ ?_, fun u ↦ (norm_besselShiftCLM_apply s m u).symm⟩
  · rw [toDistr_besselShiftCLM, toDistr_besselShiftCLM,
      TemperedDistribution.besselPotential_besselPotential_apply, add_neg_cancel,
      TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply]
  · rw [toDistr_besselShiftCLM, toDistr_besselShiftCLM,
      TemperedDistribution.besselPotential_besselPotential_apply, neg_add_cancel,
      TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply]

/-- **Base Case (under standard Lean axioms) 2 (invertible constant symbol)**: for any continuous
linear equivalence
`T : V ≃L[ℂ] V` on a complex Banach space `V` and any real order `s`, the constant symbol
`Symbol.const (T : V →L[ℂ] V)` is uniform and uniformly elliptic above `0`, its Sobolev extension
`BesselPotentialSpace.postcomp _ s 2 T` has exact two-sided inverse
`BesselPotentialSpace.postcomp _ s 2 T.symm`, and every `u ∈ H^s(ℝⁿ, V)` satisfies the exact
elliptic a priori bound `‖u‖ ≤ ‖(T.symm : V →L[ℂ] V)‖ * ‖postcomp _ s 2 T u‖`. -/
theorem const_equiv_exact_parametrix_and_elliptic_bound
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (T : V ≃L[ℂ] V) (s : ℝ) :
    (const (n := n) (T : V →L[ℂ] V)).IsUniform ∧
    (const (n := n) (T : V →L[ℂ] V)).IsUniformlyEllipticAbove 0 ∧
    IsSobolevExtension s s (const (n := n) (T : V →L[ℂ] V))
      (BesselPotentialSpace.postcomp (CoordinateSpace n) s 2 (T : V →L[ℂ] V)) ∧
    IsSobolevExtension s s (const (n := n) (T.symm : V →L[ℂ] V))
      (BesselPotentialSpace.postcomp (CoordinateSpace n) s 2 (T.symm : V →L[ℂ] V)) ∧
    (∀ u : H^{s}(CoordinateSpace n, V),
      BesselPotentialSpace.postcomp (CoordinateSpace n) s 2 (T.symm : V →L[ℂ] V)
        (BesselPotentialSpace.postcomp (CoordinateSpace n) s 2 (T : V →L[ℂ] V) u) = u) ∧
    (∀ v : H^{s}(CoordinateSpace n, V),
      BesselPotentialSpace.postcomp (CoordinateSpace n) s 2 (T : V →L[ℂ] V)
        (BesselPotentialSpace.postcomp (CoordinateSpace n) s 2 (T.symm : V →L[ℂ] V) v) = v) ∧
    (∀ u : H^{s}(CoordinateSpace n, V),
      ‖u‖ ≤ ‖(T.symm : V →L[ℂ] V)‖ *
        ‖BesselPotentialSpace.postcomp (CoordinateSpace n) s 2 (T : V →L[ℂ] V) u‖) := by
  have hinv : (T : V →L[ℂ] V).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse (g := (T.symm : V →L[ℂ] V))
      (ContinuousLinearMap.ext fun v ↦ T.apply_symm_apply v)
      (ContinuousLinearMap.ext fun v ↦ T.symm_apply_apply v)
  have hleft : ∀ u : H^{s}(CoordinateSpace n, V),
      BesselPotentialSpace.postcomp (CoordinateSpace n) s 2 (T.symm : V →L[ℂ] V)
        (BesselPotentialSpace.postcomp (CoordinateSpace n) s 2 (T : V →L[ℂ] V) u) = u := by
    intro u
    apply BesselPotentialSpace.ext
    ext φ
    simp [T.symm_apply_apply]
  have hright : ∀ v : H^{s}(CoordinateSpace n, V),
      BesselPotentialSpace.postcomp (CoordinateSpace n) s 2 (T : V →L[ℂ] V)
        (BesselPotentialSpace.postcomp (CoordinateSpace n) s 2 (T.symm : V →L[ℂ] V) v) = v := by
    intro v
    apply BesselPotentialSpace.ext
    ext φ
    simp [T.apply_symm_apply]
  refine ⟨isUniform_const _, isUniformlyEllipticAbove_const hinv 0,
    isSobolevExtension_postcomp_const s (T : V →L[ℂ] V),
    isSobolevExtension_postcomp_const s (T.symm : V →L[ℂ] V),
    hleft, hright, fun u ↦ ?_⟩
  conv_lhs => rw [← hleft u]
  rw [← BesselPotentialSpace.norm_toLp_eq, BesselPotentialSpace.toLp_postcomp,
    ← BesselPotentialSpace.norm_toLp_eq]
  exact (T.symm : V →L[ℂ] V).norm_compLp_le _

/-- **Base Case (under standard Lean axioms) 3 (constant-symbol formal adjoint and non-vacuity
witness)**: for any
bounded linear operator `T : V →L[ℂ] V` on a complex Hilbert space `V`, `Symbol.const T.adjoint`
is the exact formal `L²` adjoint symbol of `Symbol.const T` with zero remainder. -/
theorem hasKohnNirenbergAdjoint_const
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (T : V →L[ℂ] V) :
    HasKohnNirenbergAdjoint (const (n := n) T) (const (n := n) T.adjoint) := by
  refine ⟨isUniform_const T.adjoint, fun u v ↦ ?_, 0, isUniform_zero, fun z ↦ by simp⟩
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hT : quantizeSchwartzValue (const (n := n) T).coefficient u x = T (u x) := by
    rw [← quantizeUniformCLM_apply _ (isUniform_const T), quantizeUniformCLM_const,
      SchwartzMap.postcompCLM_apply]
  have hTs :
      quantizeSchwartzValue (const (n := n) T.adjoint).coefficient v x = T.adjoint (v x) := by
    rw [← quantizeUniformCLM_apply _ (isUniform_const T.adjoint), quantizeUniformCLM_const,
      SchwartzMap.postcompCLM_apply]
  rw [hT, hTs, ContinuousLinearMap.adjoint_inner_right]

/-- A smooth compactly supported scalar bump centered at the origin with value `1` at `0` and
support inside the open unit ball. -/
private def originBump (n : ℕ) : ContDiffBump (0 : CoordinateSpace n) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The complex Schwartz function obtained from `originBump n`. -/
private def originBumpSchwartz (n : ℕ) : 𝓢(CoordinateSpace n, ℂ) :=
  ((originBump n).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (originBump n).contDiff)

private lemma originBumpSchwartz_zero (n : ℕ) : originBumpSchwartz n 0 = 1 := by
  change ((originBump n 0 : ℝ) : ℂ) = 1
  rw [(originBump n).one_of_mem_closedBall (mem_closedBall_self (by norm_num [originBump]))]
  simp

private lemma norm_lt_one_of_originBumpSchwartz_ne_zero {n : ℕ} {ζ : CoordinateSpace n}
    (hζ : originBumpSchwartz n ζ ≠ 0) : ‖ζ‖ < 1 := by
  by_contra hge
  apply hζ
  change ((originBump n ζ : ℝ) : ℂ) = 0
  rw [Complex.ofReal_eq_zero]
  exact (originBump n).zero_of_le_dist (by simpa [originBump, dist_eq_norm] using not_lt.1 hge)

private lemma integrable_originBump_sq (n : ℕ) :
    Integrable (fun x : CoordinateSpace n ↦ originBump n x ^ 2) :=
  ((originBump n).continuous.pow 2).integrable_of_hasCompactSupport
    (by
      simpa only [sq] using
        (originBump n).hasCompactSupport.mul_right (f := fun x ↦ originBump n x))

private lemma integral_originBump_sq_pos (n : ℕ) :
    0 < ∫ x : CoordinateSpace n, originBump n x ^ 2 := by
  refine integral_pos_of_integrable_nonneg_ne_zero (x := 0) ((originBump n).continuous.pow 2)
    (integrable_originBump_sq n) (fun x ↦ sq_nonneg (originBump n x)) ?_
  rw [(originBump n).one_of_mem_closedBall (mem_closedBall_self (by norm_num [originBump]))]
  norm_num

/-- Non-tautology witness for `HasKohnNirenbergAdjoint`: on any nontrivial complex Hilbert space
`V`, the zero symbol is not a formal `L²` adjoint of the constant identity symbol. -/
theorem not_hasKohnNirenbergAdjoint_const_id_zero
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [Nontrivial V] :
    ¬ HasKohnNirenbergAdjoint
        (const (n := n) (ContinuousLinearMap.id ℂ V)) (0 : Symbol n V V 0) := by
  rintro ⟨-, hadj, -⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let b := originBump n
  let u : 𝓢(CoordinateSpace n, V) :=
    (b.hasCompactSupport.smul_right : HasCompactSupport fun x ↦ b x • v₀).toSchwartzMap
      (b.contDiff.smul contDiff_const)
  have h0 := hadj u u
  have hlhs : (∫ x, ⟪quantizeSchwartzValue
      (const (n := n) (ContinuousLinearMap.id ℂ V)).coefficient u x, u x⟫_ℂ) =
      ((∫ x : CoordinateSpace n, b x ^ 2 : ℝ) : ℂ) * ⟪v₀, v₀⟫_ℂ := by
    rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm
      (integrable_originBump_sq n), ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hq : quantizeSchwartzValue
        (const (n := n) (ContinuousLinearMap.id ℂ V)).coefficient u x = u x := by
      rw [← quantizeUniformCLM_apply _ (isUniform_const _), quantizeUniformCLM_const,
        SchwartzMap.postcompCLM_apply, ContinuousLinearMap.id_apply]
    rw [hq]
    change ⟪b x • v₀, b x • v₀⟫_ℂ = ((b x ^ 2 : ℝ) : ℂ) * ⟪v₀, v₀⟫_ℂ
    rw [← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, sq]
  have hrhs : (∫ x, ⟪u x, quantizeSchwartzValue (0 : Symbol n V V 0).coefficient u x⟫_ℂ) = 0 := by
    simp [Symbol.coefficient_zero]
  rw [hlhs, hrhs, mul_eq_zero, Complex.ofReal_eq_zero, inner_self_eq_zero] at h0
  exact hv₀ (h0.resolve_left (integral_originBump_sq_pos n).ne')

/-- Non-tautology witness for `HasKohnNirenbergComposition`: on any nontrivial complex Hilbert
space `V`, the rescaled family `(m, s, a, _) ↦ (2 : ℂ) • besselShiftCLM s m` fails symbolic
composition on `(Symbol.const id, Symbol.const id)`. -/
theorem not_hasKohnNirenbergComposition_two_smul_besselShiftCLM
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [Nontrivial V] :
    ¬ HasKohnNirenbergComposition
        (fun m s (_ : Symbol n V V m) _ ↦ (2 : ℂ) • besselShiftCLM (n := n) (V := V) s m)
        (isUniform_const (ContinuousLinearMap.id ℂ V))
        (isUniform_const (ContinuousLinearMap.id ℂ V)) := by
  rintro ⟨_, _, _, _, hcomp, -, -⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let b := originBump n
  let u₀ : 𝓢(CoordinateSpace n, V) :=
    (b.hasCompactSupport.smul_right : HasCompactSupport fun x ↦ b x • v₀).toSchwartzMap
      (b.contDiff.smul contDiff_const)
  let φ : 𝓢(CoordinateSpace n, ℂ) := originBumpSchwartz n
  have hu := congrArg (fun T : 𝓢'(CoordinateSpace n, V) ↦ T φ)
    (hcomp 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u₀))
  simp only [smul_apply, BesselPotentialSpace.toDistr_smul,
    toDistr_besselShiftCLM, add_zero, TemperedDistribution.besselPotential_zero,
    ContinuousLinearMap.id_apply, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume] at hu
  have hint_eq : (∫ x : CoordinateSpace n, φ x • u₀ x) =
      (∫ x : CoordinateSpace n, b x ^ 2) • v₀ := by
    rw [← integral_smul_const]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (b x : ℂ) • (b x • v₀) = b x ^ 2 • v₀
    rw [Complex.coe_smul, smul_smul, sq]
  rw [hint_eq] at hu
  have hsub : (2 : ℂ) • ((∫ x : CoordinateSpace n, b x ^ 2) • v₀) = 0 := by
    have h1 : (2 : ℂ) • ((2 : ℂ) • ((∫ x : CoordinateSpace n, b x ^ 2) • v₀)) -
        (2 : ℂ) • ((∫ x : CoordinateSpace n, b x ^ 2) • v₀) = 0 := sub_eq_zero.mpr hu
    rw [smul_smul, ← sub_smul] at h1
    simpa [show (2 : ℂ) * 2 - 2 = 2 by norm_num] using h1
  have hv : (∫ x : CoordinateSpace n, b x ^ 2) • v₀ = 0 :=
    (smul_eq_zero.mp hsub).resolve_left two_ne_zero
  exact hv₀ ((smul_eq_zero.mp hv).resolve_left (integral_originBump_sq_pos n).ne')

/-- Non-tautology witness for `HasGlobalEllipticParametrix`: on any nontrivial complex Hilbert
space `V`, the identically zero operator family has no global elliptic parametrix for any uniform
symbol `p` and smoothing order `K`. -/
theorem not_hasGlobalEllipticParametrix_zero
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [Nontrivial V] {m K : ℝ} {p : Symbol n V V m} (hp : p.IsUniform) :
    ¬ HasGlobalEllipticParametrix (n := n) (V := V) (fun _ _ _ _ ↦ 0) hp K := by
  rintro ⟨_, _, _, _, _, _, hleft, -⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let b := originBump n
  let u₀ : 𝓢(CoordinateSpace n, V) :=
    (b.hasCompactSupport.smul_right : HasCompactSupport fun x ↦ b x • v₀).toSchwartzMap
      (b.contDiff.smul contDiff_const)
  let φ : 𝓢(CoordinateSpace n, ℂ) := originBumpSchwartz n
  have hu := congrArg (fun T : 𝓢'(CoordinateSpace n, V) ↦ T φ)
    (hleft 0 (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u₀))
  simp only [zero_apply, BesselPotentialSpace.toDistr_zero, add_zero,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toTemperedDistributionCLM_apply_apply volume] at hu
  have hint_eq : (∫ x : CoordinateSpace n, φ x • u₀ x) =
      (∫ x : CoordinateSpace n, b x ^ 2) • v₀ := by
    rw [← integral_smul_const]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change (b x : ℂ) • (b x • v₀) = b x ^ 2 • v₀
    rw [Complex.coe_smul, smul_smul, sq]
  rw [hint_eq, eq_comm, smul_eq_zero] at hu
  exact hv₀ (hu.resolve_left (integral_originBump_sq_pos n).ne')

/-- **Sharpness / non-tautology witness 1**: on any nontrivial complex Hilbert space `V`, the
identically zero operator family fails `TauCeti.Symbol.IsKohnNirenbergSobolevCalculus` (violating
both Sobolev extension compatibility and the elliptic parametrix axiom on `Symbol.const id`). -/
theorem not_isKohnNirenbergSobolevCalculus_zero
    {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [Nontrivial V] :
    ¬ IsKohnNirenbergSobolevCalculus (n := n) (V := V) (fun _ _ _ _ ↦ 0) := by
  rintro ⟨-, -, -, hParam⟩
  have hinv : (ContinuousLinearMap.id ℂ V).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse (ContinuousLinearMap.id_comp _)
      (ContinuousLinearMap.id_comp _)
  exact not_hasGlobalEllipticParametrix_zero (isUniform_const (ContinuousLinearMap.id ℂ V))
    (hParam 0 0 0 (const (ContinuousLinearMap.id ℂ V)) (isUniform_const _) le_rfl le_rfl
      (isUniformlyEllipticAbove_const hinv 0))

/-- **Sharpness counterexample 2 (necessity of ellipticity in a priori Sobolev bounds)**: in
positive dimension `n ≥ 1`, on any nontrivial complex Hilbert space `V`, and for any real orders
`m, s, N` with `-N < s`, the zero symbol `0 : Symbol n V V m` violates the elliptic a priori
Sobolev estimate `‖u‖_{H^s} ≤ C (‖L u‖_{H^{s - m}} + ‖u‖_{H^{-N}})`. -/
theorem not_elliptic_apriori_bound_zero_symbol
    {n : ℕ} (hn : 0 < n) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] [Nontrivial V] {m s N : ℝ} (hNs : -N < s)
    {L : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V)}
    (hL : IsSobolevExtension s (s - m) (0 : Symbol n V V m) L) :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H^{s}(CoordinateSpace n, V),
      ‖u‖ ≤ C * (‖L u‖ + ‖BesselPotentialSpace.inclusion hNs.le u‖) := by
  rintro ⟨C, hC0, hbound⟩
  have hL0 : L = 0 := eq_of_isSobolevExtension hL (isSobolevExtension_zero s (s - m))
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  set d : ℝ := s - (-N)
  have hd : 0 < d := sub_pos.2 hNs
  let R : ℝ := max 1 ((C + 1) ^ (1 / d))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hRd : C + 1 ≤ R ^ d := by
    calc C + 1 = ((C + 1) ^ (1 / d)) ^ d := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel hd.ne', Real.rpow_one]
      _ ≤ R ^ d := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hd.le
  let ξ₀ : CoordinateSpace n := (R + 1) • EuclideanSpace.single ⟨0, hn⟩ 1
  have hξ₀ : ‖ξ₀‖ = R + 1 := by
    simp [ξ₀, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R + 1)]
  let ψ : 𝓢(CoordinateSpace n, ℂ) := originBumpSchwartz n
  let u : 𝓢(CoordinateSpace n, V) := (𝓕⁻ ψ).cutoffExponential 1 ((2 * π) • ξ₀) v₀
  have hu_f (ζ : CoordinateSpace n) : 𝓕 u ζ = ψ (ζ - ξ₀) • v₀ := by
    have hf := SchwartzMap.fourier_cutoffExponential (𝓕⁻ ψ) one_ne_zero ((2 * π) • ξ₀) v₀ ζ
    rw [inv_smul_smul₀ Real.two_pi_pos.ne', FourierInvPair.fourier_fourierInv_eq ψ] at hf
    simpa [u] using hf
  have hne : SchwartzMap.toBesselPotentialSpaceCLM (-N) 2 u ≠ 0 := by
    intro h0
    have hlp : (SchwartzMap.fourierMultiplierCLM V
        (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ ((-N) / 2) : ℝ) : ℂ)) u).toLp 2 volume =
        0 := by
      simpa using congrArg BesselPotentialSpace.toLp h0
    have hfm : SchwartzMap.fourierMultiplierCLM V
        (fun ζ : CoordinateSpace n ↦ (((1 + ‖ζ‖ ^ 2) ^ ((-N) / 2) : ℝ) : ℂ)) u = 0 :=
      SchwartzMap.injective_toLp two_ne_zero volume
        (hlp.trans (map_zero (SchwartzMap.toLpCLM ℂ V 2 volume)).symm)
    have hu0 : u = 0 := by
      simpa [hfm] using
        (SchwartzMap.fourierMultiplierCLM_one_add_norm_sq_rpow_fourierMultiplierCLM_neg N u).symm
    have hval := congrArg (fun f : 𝓢(CoordinateSpace n, V) ↦ 𝓕 f ξ₀) hu0
    rw [hu_f, sub_self, show ψ 0 = 1 from originBumpSchwartz_zero n, one_smul,
      FourierTransform.fourier_zero, zero_apply] at hval
    exact hv₀ hval
  have hpos : 0 < ‖SchwartzMap.toBesselPotentialSpaceCLM (-N) 2 u‖ := norm_pos_iff.2 hne
  have hratio : R ^ d * ‖SchwartzMap.toBesselPotentialSpaceCLM (-N) 2 u‖ ≤
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
    rw [SchwartzMap.norm_toBesselPotentialSpaceCLM, SchwartzMap.norm_toBesselPotentialSpaceCLM]
    set fN : CoordinateSpace n → V :=
      fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ ((-N) / 2) : ℝ) : ℂ) • 𝓕 u ζ
    set fs : CoordinateSpace n → V :=
      fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 u ζ
    have hfs_lt : eLpNorm fs 2 volume ≠ (⊤ : ℝ≥0∞) :=
      (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier s u 2 two_ne_zero).eLpNorm_lt_top.ne
    have hsmul : ENNReal.ofReal (R ^ d) * eLpNorm fN 2 volume =
        eLpNorm ((R ^ d : ℝ) • fN) 2 volume := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
    have hmono : eLpNorm ((R ^ d : ℝ) • fN) 2 volume ≤ eLpNorm fs 2 volume := by
      have hfN_meas : AEStronglyMeasurable ((R ^ d : ℝ) • fN) volume :=
        (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier (-N) u 2 two_ne_zero
          |>.aestronglyMeasurable).const_smul (R ^ d)
      refine eLpNorm_mono hfN_meas fun ζ ↦ ?_
      simp only [Pi.smul_apply, fN, fs, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ R ^ d),
        Real.norm_of_nonneg (rpow_weight_pos ζ (-N)).le,
        Real.norm_of_nonneg (rpow_weight_pos ζ s).le, ← mul_assoc]
      by_cases hψ : ψ (ζ - ξ₀) = 0
      · simp [hu_f ζ, hψ]
      · have hdist : ‖ζ - ξ₀‖ < 1 := norm_lt_one_of_originBumpSchwartz_ne_zero hψ
        have hζ : R ≤ ‖ζ‖ := by
          have htri := norm_sub_norm_le ξ₀ ζ
          rw [norm_sub_rev] at htri
          linarith [hξ₀]
        have hpow : R ^ d ≤ (1 + ‖ζ‖ ^ 2) ^ (d / 2) := by
          calc R ^ d = (R ^ 2) ^ (d / 2) := by
                rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le]
                ring_nf
            _ ≤ (1 + ‖ζ‖ ^ 2) ^ (d / 2) :=
                Real.rpow_le_rpow (sq_nonneg R) (by nlinarith) (by positivity)
        have hsplit : (1 + ‖ζ‖ ^ 2) ^ (d / 2) * (1 + ‖ζ‖ ^ 2) ^ ((-N) / 2) =
            (1 + ‖ζ‖ ^ 2) ^ (s / 2) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖ζ‖ ^ 2)]
          congr 1
          dsimp [d]
          ring
        rw [← hsplit]
        gcongr
    have htoReal := ENNReal.toReal_mono hfs_lt (hsmul.trans_le hmono)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
  have hup := hbound (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)
  rw [hL0, zero_apply, norm_zero, zero_add,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM] at hup
  nlinarith

end BaseCasesAndSharpness

/-! ### Canonical Kohn–Nirenberg global uniform calculus theorem -/

section MainTheorem

/-- **Kohn–Nirenberg global uniform symbolic calculus** (Kohn–Nirenberg 1965, *Comm. Pure Appl.
Math.* **18**, 269–305; Hörmander, *The Analysis of Linear Partial Differential Operators III*,
Theorems 18.1.8, 18.1.13, and 18.1.24).

For every dimension `n : ℕ` and finite-dimensional complex Hilbert space `V`, there exists a
Sobolev quantization family
`OpSob : ∀ (m s : ℝ) (a : Symbol n V V m), a.IsUniform → H^s(ℝⁿ, V) →L[ℂ] H^{s - m}(ℝⁿ, V)`
satisfying `TauCeti.Symbol.IsKohnNirenbergSobolevCalculus`: Sobolev extension compatibility on
Schwartz space, global uniform symbolic composition with lower-order remainder and classical
principal-symbol preservation, global uniform formal `L²` adjoints, and arbitrary-order global
elliptic parametrices for uniformly elliptic symbols. -/
theorem kohnNirenberg_uniform_calculus
    (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    [FiniteDimensional ℂ V] :
    ∃ OpSob : ∀ (m s : ℝ) (a : Symbol n V V m), a.IsUniform →
        H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V),
      IsKohnNirenbergSobolevCalculus OpSob := by
  refine ⟨fun m s a ha ↦ a.quantizeUniformBesselPotentialSpace ha s 2,
    isSobolevExtension_quantizeUniformBesselPotentialSpace,
    fun m₁ m₂ a b ha hb ↦ ?_, fun m a ha ↦ ?_,
    fun m R K p hp _hR _hK hell ↦
      exists_globalEllipticParametrix_quantizeUniformBesselPotentialSpace p hp hell⟩
  · refine ⟨a.uniformSharp b hb, ha.uniformSharp hb,
      Symbol.inclusion (by norm_num) (uniformSharpRemainder a ha b hb 1),
      (isUniform_uniformSharpRemainder a ha b hb 1).inclusion (by norm_num),
      fun s u ↦
        (HasBesselPotentialSpaceExtension.toDistr_quantizeUniformBesselPotentialSpace_uniformSharp
          (ha.hasBesselPotentialSpaceExtension (p := (2 : ℝ≥0∞))
            (by norm_num) ENNReal.ofNat_ne_top)
          (hb.hasBesselPotentialSpaceExtension (p := (2 : ℝ≥0∞))
            (by norm_num) ENNReal.ofNat_ne_top)
          s ENNReal.ofNat_ne_top u).symm,
      fun z ↦ by
        simpa only [coefficient_inclusion] using coefficient_uniformSharp_sub_comp a ha b hb z,
      ?_⟩
    rintro aCl bCl rfl rfl
    exact ClassicalSymbol.exists_classicalSymbol_uniformSharp aCl ha bCl hb
  · refine ⟨uniformAdjoint a ha, isUniform_uniformAdjoint a ha,
      integral_inner_quantizeSchwartzValue_uniformAdjoint a ha,
      Symbol.inclusion (by norm_num) (uniformAdjointRemainder a ha 1),
      (isUniform_uniformAdjointRemainder a ha 1).inclusion (by norm_num),
      fun z ↦ by
        simpa only [coefficient_inclusion] using coefficient_uniformAdjoint_sub_adjoint a ha z⟩

end MainTheorem

/-! ### Standard consequences -/

/-- Equal-order Bessel-potential inclusions are isometric. -/
private lemma norm_inclusion_eq_of_eq {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {r s : ℝ} (h : r = s)
    (u : H^{s}(CoordinateSpace n, V)) :
    ‖BesselPotentialSpace.inclusion h.le u‖ = ‖u‖ := by
  apply le_antisymm (BesselPotentialSpace.norm_inclusion_apply_le h.le u)
  have hback : BesselPotentialSpace.inclusion h.ge (BesselPotentialSpace.inclusion h.le u) = u := by
    apply BesselPotentialSpace.ext
    simp
  simpa only [hback] using
    BesselPotentialSpace.norm_inclusion_apply_le h.ge (BesselPotentialSpace.inclusion h.le u)

section Corollaries

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]

/-- **Global `H^s → H^{s - m}` Sobolev mapping theorem**: for every uniform symbol
`a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, V))` on a finite-dimensional complex Hilbert space `V` and every
`s ∈ ℝ`, there exists a unique continuous linear Sobolev extension
`L : H^s(ℝⁿ, V) →L[ℂ] H^{s - m}(ℝⁿ, V)` of `Op(a)`. -/
theorem existsUnique_sobolevMapping_of_isUniform
    {m : ℝ} (a : Symbol n V V m) (ha : a.IsUniform) (s : ℝ) :
    ∃! L : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V),
      IsSobolevExtension s (s - m) a L := by
  obtain ⟨OpSob, hExt, -, -, -⟩ := kohnNirenberg_uniform_calculus n V
  exact ⟨OpSob m s a ha, hExt m s a ha, fun L' hL' ↦ eq_of_isSobolevExtension hL' (hExt m s a ha)⟩

/-- **Bessel-shift conjugation to `H⁰ → H⁰`**: for any uniform symbol `a ∈ S^m_{\mathrm{unif}}`
and any Sobolev extension `L : H^s(ℝⁿ, V) →L[ℂ] H^{s - m}(ℝⁿ, V)` of `Op(a)`, conjugating `L` by
the isometric Bessel shifts `Λ^{s - m} : H^{s - m} → H⁰` and `Λ^{-s} : H⁰ → H^s` produces a
bounded operator `H⁰ → H⁰` of the exact same operator norm that is a Sobolev extension of a uniform
order-`0` symbol `b₀ ∈ S^0_{\mathrm{unif}}`. -/
theorem exists_sobolevMapping_bessel_conjugate
    {m : ℝ} (a : Symbol n V V m) (ha : a.IsUniform) (s : ℝ)
    {L : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V)}
    (hL : IsSobolevExtension s (s - m) a L) :
    ∃ b₀ : Symbol n V V 0, b₀.IsUniform ∧
      IsSobolevExtension 0 0 b₀
        (BesselPotentialSpace.inclusion (sub_self (s - m)).ge ∘L
          besselShiftCLM (s - m) (s - m) ∘L L ∘L
          BesselPotentialSpace.inclusion (by linarith : s ≤ 0 - (-s)) ∘L
          besselShiftCLM 0 (-s)) ∧
      ‖BesselPotentialSpace.inclusion (sub_self (s - m)).ge ∘L
          besselShiftCLM (s - m) (s - m) ∘L L ∘L
          BesselPotentialSpace.inclusion (by linarith : s ≤ 0 - (-s)) ∘L
          besselShiftCLM 0 (-s)‖ = ‖L‖ := by
  obtain ⟨OpSob, hExt, hComp, -, -⟩ := kohnNirenberg_uniform_calculus n V
  have hCalc_inc := fun {m' s₁ s₂ : ℝ} (hs : s₂ ≤ s₁) (p : Symbol n V V m') (hp : p.IsUniform) ↦
    inclusion_comp_eq_comp_inclusion_of_isSobolevExtension hs (sub_le_sub_right hs m')
      (hExt m' s₁ p hp) (hExt m' s₂ p hp)
  have hL_eq : L = OpSob m s a ha := eq_of_isSobolevExtension hL (hExt m s a ha)
  have hOp_ns : OpSob (-s) 0 (besselPotential (-s)) (isUniform_besselPotential (-s)) =
      besselShiftCLM 0 (-s) :=
    eq_of_isSobolevExtension (hExt (-s) 0 _ _) (isSobolevExtension_besselShiftCLM 0 (-s))
  have hOp_sm : OpSob (s - m) (s - m) (besselPotential (s - m))
      (isUniform_besselPotential (s - m)) = besselShiftCLM (s - m) (s - m) :=
    eq_of_isSobolevExtension (hExt (s - m) (s - m) _ _)
      (isSobolevExtension_besselShiftCLM (s - m) (s - m))
  obtain ⟨b₁, hb₁, -, -, hcomp₁, -, -⟩ :=
    hComp m (-s) a (besselPotential (-s)) ha (isUniform_besselPotential (-s))
  obtain ⟨b₀_raw, hb₀_raw, -, -, hcomp₀, -, -⟩ :=
    hComp (s - m) (m + (-s)) (besselPotential (s - m)) b₁ (isUniform_besselPotential (s - m)) hb₁
  have hord : (s - m) + (m + (-s)) ≤ 0 := by linarith
  let b₀ : Symbol n V V 0 := Symbol.inclusion hord b₀_raw
  let Λsm : H^{s - m}(CoordinateSpace n, V) →L[ℂ] H^{0}(CoordinateSpace n, V) :=
    BesselPotentialSpace.inclusion (sub_self (s - m)).ge ∘L besselShiftCLM (s - m) (s - m)
  let Λns : H^{0}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V) :=
    BesselPotentialSpace.inclusion (by linarith : s ≤ 0 - (-s)) ∘L besselShiftCLM 0 (-s)
  have hconj_eq : Λsm ∘L L ∘L Λns =
      BesselPotentialSpace.inclusion (by linarith : 0 ≤ 0 - ((s - m) + (m + (-s)))) ∘L
        OpSob ((s - m) + (m + (-s))) 0 b₀_raw hb₀_raw := by
    ext1 v
    apply BesselPotentialSpace.ext
    have hv₁ : L (Λns v) =
        BesselPotentialSpace.inclusion (by linarith : s - m ≤ 0 - (m + (-s)))
          (OpSob (m + (-s)) 0 b₁ hb₁ v) := by
      apply BesselPotentialSpace.ext
      have hc1 := congrArg (fun T ↦ (T (besselShiftCLM 0 (-s) v)).toDistr)
        (hCalc_inc (by linarith : s ≤ 0 - (-s)) a ha)
      simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hc1
      rw [hL_eq]
      change (OpSob m s a ha
        (BesselPotentialSpace.inclusion (by linarith : s ≤ 0 - (-s))
          (besselShiftCLM 0 (-s) v))).toDistr = _
      rw [← hc1, ← hOp_ns, hcomp₁ 0 v, BesselPotentialSpace.toDistr_inclusion]
    have hc2 := congrArg (fun T ↦ (T (OpSob (m + (-s)) 0 b₁ hb₁ v)).toDistr)
      (hCalc_inc (by linarith : s - m ≤ 0 - (m + (-s)))
        (besselPotential (s - m)) (isUniform_besselPotential (s - m)))
    simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hc2
    simp only [Λsm, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      hv₁, ← hOp_sm, ← hc2, hcomp₀ 0 v]
  have hconj_ext : IsSobolevExtension 0 0 b₀ (Λsm ∘L L ∘L Λns) := by
    rw [hconj_eq, isSobolevExtension_inclusion_symbol]
    exact isSobolevExtension_inclusion_comp _ (hExt _ 0 b₀_raw hb₀_raw)
  have hnorm_Λsm (w : H^{s - m}(CoordinateSpace n, V)) : ‖Λsm w‖ = ‖w‖ := by
    dsimp [Λsm]
    rw [norm_inclusion_eq_of_eq (sub_self (s - m)).symm, norm_besselShiftCLM_apply]
  have hnorm_Λns (v : H^{0}(CoordinateSpace n, V)) : ‖Λns v‖ = ‖v‖ := by
    dsimp [Λns]
    rw [norm_inclusion_eq_of_eq (by ring : s = 0 - (-s)), norm_besselShiftCLM_apply]
  have hΛns_surj : Function.Surjective Λns := by
    intro u
    refine ⟨BesselPotentialSpace.inclusion (sub_self s).ge (besselShiftCLM s s u), ?_⟩
    apply BesselPotentialSpace.ext
    simp [Λns, toDistr_besselShiftCLM, TemperedDistribution.besselPotential_besselPotential_apply]
  have hnorm_eq : ‖Λsm ∘L L ∘L Λns‖ = ‖L‖ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg L) fun v ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, hnorm_Λsm]
      simpa only [hnorm_Λns] using L.le_opNorm (Λns v)
    · refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg _) fun u ↦ ?_
      obtain ⟨v, rfl⟩ := hΛns_surj u
      have h1 := (Λsm ∘L L ∘L Λns).le_opNorm v
      simpa only [ContinuousLinearMap.comp_apply, hnorm_Λsm, hnorm_Λns] using h1
  exact ⟨b₀, hb₀_raw.inclusion hord, hconj_ext, hnorm_eq⟩

/-- **Global uniform sharp composition**: for any uniform symbols `a ∈ S^{m₁}_{\mathrm{unif}}` and
`b ∈ S^{m₂}_{\mathrm{unif}}` on a finite-dimensional complex Hilbert space `V`, there exist a
uniform composition symbol `c ∈ S^{m₁ + m₂}_{\mathrm{unif}}` and a uniform lower-order remainder
`r ∈ S^{m₁ + m₂ - 1}_{\mathrm{unif}}` such that `c - a ∘ b = r` pointwise and every triple of
Sobolev extensions `(La, Lb, Lc)` satisfies `(La (Lb u)).toDistr = (Lc u).toDistr` across all
`s ∈ ℝ`. -/
theorem exists_uniform_sharp_symbol
    {m₁ m₂ : ℝ} (a : Symbol n V V m₁) (ha : a.IsUniform)
    (b : Symbol n V V m₂) (hb : b.IsUniform) :
    ∃ c : Symbol n V V (m₁ + m₂), c.IsUniform ∧
      (∃ r : Symbol n V V (m₁ + m₂ - 1), r.IsUniform ∧
        ∀ z, c.coefficient z - (a.comp b).coefficient z = r.coefficient z) ∧
      (∀ (s : ℝ)
          {La : H^{s - m₂}(CoordinateSpace n, V) →L[ℂ] H^{s - m₂ - m₁}(CoordinateSpace n, V)}
          {Lb : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m₂}(CoordinateSpace n, V)}
          {Lc : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - (m₁ + m₂)}(CoordinateSpace n, V)},
        IsSobolevExtension (s - m₂) (s - m₂ - m₁) a La →
        IsSobolevExtension s (s - m₂) b Lb →
        IsSobolevExtension s (s - (m₁ + m₂)) c Lc →
        ∀ u : H^{s}(CoordinateSpace n, V), (La (Lb u)).toDistr = (Lc u).toDistr) := by
  obtain ⟨OpSob, hExt, hComp, -, -⟩ := kohnNirenberg_uniform_calculus n V
  obtain ⟨c, hc, r, hr, hcomp, hrem, -⟩ := hComp m₁ m₂ a b ha hb
  refine ⟨c, hc, ⟨r, hr, hrem⟩, fun s La Lb Lc hLa hLb hLc u ↦ ?_⟩
  rw [eq_of_isSobolevExtension hLa (hExt m₁ (s - m₂) a ha),
    eq_of_isSobolevExtension hLb (hExt m₂ s b hb),
    eq_of_isSobolevExtension hLc (hExt (m₁ + m₂) s c hc)]
  exact hcomp s u

/-- **Classical uniform composition**: if `aCl` and `bCl` are classical symbols with uniform full
symbols of orders `m₁` and `m₂`, then their Kohn–Nirenberg operator composition is represented by
a uniform classical symbol `cCl` of order `m₁ + m₂` whose principal symbol is
`aCl.principal.comp bCl.principal`. -/
theorem exists_classical_sharp_symbol
    {m₁ m₂ : ℝ} (aCl : ClassicalSymbol n V V m₁) (ha : aCl.toSymbol.IsUniform)
    (bCl : ClassicalSymbol n V V m₂) (hb : bCl.toSymbol.IsUniform) :
    ∃ cCl : ClassicalSymbol n V V (m₁ + m₂),
      cCl.toSymbol.IsUniform ∧
      cCl.principal = aCl.principal.comp bCl.principal ∧
      (∀ (s : ℝ)
          {La : H^{s - m₂}(CoordinateSpace n, V) →L[ℂ] H^{s - m₂ - m₁}(CoordinateSpace n, V)}
          {Lb : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m₂}(CoordinateSpace n, V)}
          {Lc : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - (m₁ + m₂)}(CoordinateSpace n, V)},
        IsSobolevExtension (s - m₂) (s - m₂ - m₁) aCl.toSymbol La →
        IsSobolevExtension s (s - m₂) bCl.toSymbol Lb →
        IsSobolevExtension s (s - (m₁ + m₂)) cCl.toSymbol Lc →
        ∀ u : H^{s}(CoordinateSpace n, V), (La (Lb u)).toDistr = (Lc u).toDistr) := by
  obtain ⟨OpSob, hExt, hComp, -, -⟩ := kohnNirenberg_uniform_calculus n V
  obtain ⟨c, hc, -, -, hcomp, -, hcl⟩ := hComp m₁ m₂ aCl.toSymbol bCl.toSymbol ha hb
  obtain ⟨cCl, hcCl_sym, hcCl_prin⟩ := hcl aCl bCl rfl rfl
  refine ⟨cCl, hcCl_sym.symm ▸ hc, hcCl_prin, fun s La Lb Lc hLa hLb hLc u ↦ ?_⟩
  have hLc' : IsSobolevExtension s (s - (m₁ + m₂)) c Lc := hcCl_sym ▸ hLc
  rw [eq_of_isSobolevExtension hLa (hExt m₁ (s - m₂) aCl.toSymbol ha),
    eq_of_isSobolevExtension hLb (hExt m₂ s bCl.toSymbol hb),
    eq_of_isSobolevExtension hLc' (hExt (m₁ + m₂) s c hc)]
  exact hcomp s u

/-- **Principal commutator order reduction**: for uniform symbols `a ∈ S^{m₁}_{\mathrm{unif}}` and
`b ∈ S^{m₂}_{\mathrm{unif}}` whose coefficients commute pointwise (`a ∘ b = b ∘ a`), there exists
a uniform symbol `d ∈ S^{m₁ + m₂ - 1}_{\mathrm{unif}}` whose Sobolev extension agrees with the
operator commutator `[Op(a), Op(b)]` on tempered distributions across every Sobolev space
`H^s(ℝⁿ, V)`. -/
theorem commutator_mem_lowerOrder
    {m₁ m₂ : ℝ} (a : Symbol n V V m₁) (ha : a.IsUniform)
    (b : Symbol n V V m₂) (hb : b.IsUniform)
    (hcomm : ∀ z, (a.comp b).coefficient z = (b.comp a).coefficient z) :
    ∃ d : Symbol n V V (m₁ + m₂ - 1), d.IsUniform ∧
      ∀ (s : ℝ)
        {La₁ : H^{s - m₂}(CoordinateSpace n, V) →L[ℂ] H^{s - m₂ - m₁}(CoordinateSpace n, V)}
        {Lb₁ : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m₂}(CoordinateSpace n, V)}
        {Lb₂ : H^{s - m₁}(CoordinateSpace n, V) →L[ℂ] H^{s - m₁ - m₂}(CoordinateSpace n, V)}
        {La₂ : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m₁}(CoordinateSpace n, V)}
        {Ld : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - (m₁ + m₂ - 1)}(CoordinateSpace n, V)},
        IsSobolevExtension (s - m₂) (s - m₂ - m₁) a La₁ →
        IsSobolevExtension s (s - m₂) b Lb₁ →
        IsSobolevExtension (s - m₁) (s - m₁ - m₂) b Lb₂ →
        IsSobolevExtension s (s - m₁) a La₂ →
        IsSobolevExtension s (s - (m₁ + m₂ - 1)) d Ld →
        ∀ u : H^{s}(CoordinateSpace n, V),
          (La₁ (Lb₁ u)).toDistr - (Lb₂ (La₂ u)).toDistr = (Ld u).toDistr := by
  obtain ⟨OpSob, hExt, hComp, -, -⟩ := kohnNirenberg_uniform_calculus n V
  obtain ⟨c₁, hc₁, r₁, hr₁, hcomp₁, hrem₁, -⟩ := hComp m₁ m₂ a b ha hb
  obtain ⟨c₂, hc₂, r₂, hr₂, hcomp₂, hrem₂, -⟩ := hComp m₂ m₁ b a hb ha
  let r₂' : Symbol n V V (m₁ + m₂ - 1) := Symbol.inclusion (by linarith) r₂
  have hr₂' : r₂'.IsUniform := hr₂.inclusion (by linarith)
  let d : Symbol n V V (m₁ + m₂ - 1) := r₁ - r₂'
  have hd : d.IsUniform := by
    have hd_eq : d = r₁ + (-1 : ℂ) • r₂' := by
      simp [d, sub_eq_add_neg]
    rw [hd_eq]
    exact hr₁.add (hr₂'.smul (-1))
  let c₂' : Symbol n V V (m₁ + m₂) := Symbol.inclusion (by linarith) c₂
  have hdiff : c₁ - c₂' = Symbol.inclusion (by linarith) d := by
    ext1
    funext z
    simp only [coefficient_sub, Pi.sub_apply, coefficient_inclusion, d, r₂', c₂',
      ← hrem₁ z, ← hrem₂ z, hcomm z]
    abel
  refine ⟨d, hd, fun s La₁ Lb₁ Lb₂ La₂ Ld hLa₁ hLb₁ hLb₂ hLa₂ hLd u ↦ ?_⟩
  rw [eq_of_isSobolevExtension hLa₁ (hExt m₁ (s - m₂) a ha),
    eq_of_isSobolevExtension hLb₁ (hExt m₂ s b hb),
    eq_of_isSobolevExtension hLb₂ (hExt m₂ (s - m₁) b hb),
    eq_of_isSobolevExtension hLa₂ (hExt m₁ s a ha),
    hcomp₁ s u, hcomp₂ s u]
  let L₁ : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - (m₁ + m₂)}(CoordinateSpace n, V) :=
    OpSob (m₁ + m₂) s c₁ hc₁
  let L₂ : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - (m₁ + m₂)}(CoordinateSpace n, V) :=
    BesselPotentialSpace.inclusion (by linarith : s - (m₁ + m₂) ≤ s - (m₂ + m₁)) ∘L
      OpSob (m₂ + m₁) s c₂ hc₂
  let Ld' : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - (m₁ + m₂)}(CoordinateSpace n, V) :=
    BesselPotentialSpace.inclusion (by linarith : s - (m₁ + m₂) ≤ s - (m₁ + m₂ - 1)) ∘L Ld
  have hL₂_ext : IsSobolevExtension s (s - (m₁ + m₂)) c₂' L₂ :=
    (isSobolevExtension_inclusion_symbol (by linarith)).2
      (isSobolevExtension_inclusion_comp _ (hExt (m₂ + m₁) s c₂ hc₂))
  have hsub_ext : IsSobolevExtension s (s - (m₁ + m₂)) (c₁ - c₂') (L₁ - L₂) :=
    isSobolevExtension_sub (hExt (m₁ + m₂) s c₁ hc₁) hL₂_ext
  have hLd'_ext : IsSobolevExtension s (s - (m₁ + m₂)) (c₁ - c₂') Ld' := by
    rw [hdiff, isSobolevExtension_inclusion_symbol]
    exact isSobolevExtension_inclusion_comp _ hLd
  have heq : L₁ - L₂ = Ld' := eq_of_isSobolevExtension hsub_ext hLd'_ext
  have hu := congrArg (fun T : H^{s}(CoordinateSpace n, V) →L[ℂ]
      H^{s - (m₁ + m₂)}(CoordinateSpace n, V) ↦ (T u).toDistr) heq
  simpa [L₁, L₂, Ld'] using hu

/-- **Scalar commutator order reduction**: for any two uniform scalar symbols
`a ∈ S^{m₁}_{\mathrm{unif}}(ℝⁿ; 𝓛(ℂ, ℂ))` and `b ∈ S^{m₂}_{\mathrm{unif}}(ℝⁿ; 𝓛(ℂ, ℂ))`,
pointwise commutativity holds automatically and their operator commutator `[Op(a), Op(b)]` agrees
with a uniform symbol `d ∈ S^{m₁ + m₂ - 1}_{\mathrm{unif}}` across every Sobolev space `H^s`. -/
theorem scalar_commutator_mem_lowerOrder
    {m₁ m₂ : ℝ} (a : Symbol n ℂ ℂ m₁) (ha : a.IsUniform)
    (b : Symbol n ℂ ℂ m₂) (hb : b.IsUniform) :
    ∃ d : Symbol n ℂ ℂ (m₁ + m₂ - 1), d.IsUniform ∧
      ∀ (s : ℝ)
        {La₁ : H^{s - m₂}(CoordinateSpace n, ℂ) →L[ℂ] H^{s - m₂ - m₁}(CoordinateSpace n, ℂ)}
        {Lb₁ : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{s - m₂}(CoordinateSpace n, ℂ)}
        {Lb₂ : H^{s - m₁}(CoordinateSpace n, ℂ) →L[ℂ] H^{s - m₁ - m₂}(CoordinateSpace n, ℂ)}
        {La₂ : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{s - m₁}(CoordinateSpace n, ℂ)}
        {Ld : H^{s}(CoordinateSpace n, ℂ) →L[ℂ] H^{s - (m₁ + m₂ - 1)}(CoordinateSpace n, ℂ)},
        IsSobolevExtension (s - m₂) (s - m₂ - m₁) a La₁ →
        IsSobolevExtension s (s - m₂) b Lb₁ →
        IsSobolevExtension (s - m₁) (s - m₁ - m₂) b Lb₂ →
        IsSobolevExtension s (s - m₁) a La₂ →
        IsSobolevExtension s (s - (m₁ + m₂ - 1)) d Ld →
        ∀ u : H^{s}(CoordinateSpace n, ℂ),
          (La₁ (Lb₁ u)).toDistr - (Lb₂ (La₂ u)).toDistr = (Ld u).toDistr := by
  refine commutator_mem_lowerOrder a ha b hb fun z ↦ ?_
  ext
  have hlin (T : ℂ →L[ℂ] ℂ) (x : ℂ) : T x = x * T 1 := by
    simpa [smul_eq_mul] using T.map_smul x (1 : ℂ)
  simp only [coefficient_comp, ContinuousLinearMap.comp_apply]
  rw [hlin (a.coefficient z), hlin (b.coefficient z) ((a.coefficient z) 1)]
  ring

/-- **Existence of global uniform formal `L²` adjoints**: every uniform symbol
`a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, V))` on a finite-dimensional complex Hilbert space `V` admits a
uniform formal `L²` adjoint symbol `aStar ∈ S^m_{\mathrm{unif}}` differing from `a†` by a uniform
symbol of order `m - 1`. -/
theorem exists_uniform_adjoint
    {m : ℝ} (a : Symbol n V V m) (ha : a.IsUniform) :
    ∃ aStar : Symbol n V V m, HasKohnNirenbergAdjoint a aStar := by
  obtain ⟨_, _, -, hAdj, -⟩ := kohnNirenberg_uniform_calculus n V
  exact hAdj m a ha

/-- **Global elliptic a priori Sobolev regularity estimate**: if `p ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V,
V))` is uniformly elliptic above `R ≥ 0` on a finite-dimensional complex Hilbert space `V`, then
for every `s, N ∈ ℝ` with `-N ≤ s` and every Sobolev extension
`Lp : H^s(ℝⁿ, V) →L[ℂ] H^{s - m}(ℝⁿ, V)` of `Op(p)`, there exists `C > 0` such that
`‖u‖_{H^s} ≤ C (‖Lp u‖_{H^{s - m}} + ‖u‖_{H^{-N}})` for all `u ∈ H^s(ℝⁿ, V)`. -/
theorem elliptic_apriori_sobolev_bound
    {m R : ℝ} (p : Symbol n V V m) (hp : p.IsUniform) (hR : 0 ≤ R)
    (hell : p.IsUniformlyEllipticAbove R) {s N : ℝ} (hNs : -N ≤ s)
    {Lp : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m}(CoordinateSpace n, V)}
    (hLp : IsSobolevExtension s (s - m) p Lp) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H^{s}(CoordinateSpace n, V),
      ‖u‖ ≤ C * (‖Lp u‖ + ‖BesselPotentialSpace.inclusion hNs u‖) := by
  obtain ⟨OpSob, hExt, -, -, hParam⟩ := kohnNirenberg_uniform_calculus n V
  set K : ℝ := s + N
  have hK : 0 ≤ K := by linarith
  obtain ⟨q, hq, rL, -, hrL, -, hleft, -⟩ := hParam m R K p hp hR hK hell
  have hLp_eq : Lp = OpSob m s p hp := eq_of_isSobolevExtension hLp (hExt m s p hp)
  let Qop : H^{s - m}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V) :=
    BesselPotentialSpace.inclusion (by linarith : s ≤ s - m - (-m)) ∘L OpSob (-m) (s - m) q hq
  let Rop : H^{-N}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V) :=
    BesselPotentialSpace.inclusion (by linarith : s ≤ -N - (-K)) ∘L OpSob (-K) (-N) rL hrL
  refine ⟨max ‖Qop‖ ‖Rop‖ + 1, by positivity, fun u ↦ ?_⟩
  have hu_eq : u = Qop (Lp u) - Rop (BesselPotentialSpace.inclusion hNs u) := by
    apply BesselPotentialSpace.ext
    have hcomp := congrArg (fun T ↦ (T u).toDistr)
      (inclusion_comp_eq_comp_inclusion_of_isSobolevExtension hNs (sub_le_sub_right hNs (-K))
        (hExt (-K) s rL hrL) (hExt (-K) (-N) rL hrL))
    simp only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] at hcomp
    simp only [BesselPotentialSpace.toDistr_sub, Qop, Rop, ContinuousLinearMap.comp_apply,
      BesselPotentialSpace.toDistr_inclusion, hLp_eq, hleft s u, ← hcomp, add_sub_cancel_right]
  calc ‖u‖ = ‖Qop (Lp u) - Rop (BesselPotentialSpace.inclusion hNs u)‖ := congrArg norm hu_eq
    _ ≤ ‖Qop (Lp u)‖ + ‖Rop (BesselPotentialSpace.inclusion hNs u)‖ := norm_sub_le _ _
    _ ≤ ‖Qop‖ * ‖Lp u‖ + ‖Rop‖ * ‖BesselPotentialSpace.inclusion hNs u‖ :=
        add_le_add (Qop.le_opNorm _) (Rop.le_opNorm _)
    _ ≤ (max ‖Qop‖ ‖Rop‖ + 1) * ‖Lp u‖ +
          (max ‖Qop‖ ‖Rop‖ + 1) * ‖BesselPotentialSpace.inclusion hNs u‖ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (by linarith [le_max_left ‖Qop‖ ‖Rop‖]) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (by linarith [le_max_right ‖Qop‖ ‖Rop‖]) (norm_nonneg _))
    _ = (max ‖Qop‖ ‖Rop‖ + 1) * (‖Lp u‖ + ‖BesselPotentialSpace.inclusion hNs u‖) :=
        (mul_add _ _ _).symm

end Corollaries

end Symbol

end TauCeti
