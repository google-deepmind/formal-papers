module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import PaperLib.Analysis.PseudodifferentialHyperbolic.UniformAdjoint
public import PaperLib.Analysis.PseudodifferentialHyperbolic.UniformSharp
public import TauCeti.Analysis.Pseudodifferential.BesselPotentialSpace
public import TauCeti.Analysis.Pseudodifferential.Lp.BesselPotentialSpace
public import TauCeti.Analysis.Pseudodifferential.Symbol.Elliptic

import TauCeti.Analysis.Pseudodifferential.Composition.Parametrix

/-!
# Proof of the Global Uniform Kohn–Nirenberg Sobolev Calculus

This module bridges TauCeti's canonical global uniform Bessel-potential quantization
`TauCeti.Symbol.quantizeUniformBesselPotentialSpace` (at `p = 2`, on `H^s(ℝⁿ, V)`) to the
`IsSobolevExtension` and arbitrary-order global elliptic parametrix interfaces used by
`PaperLib.Analysis.PseudodifferentialHyperbolic.KohnNirenbergCalculus`:

1. **Sobolev mapping (`isSobolevExtension_quantizeUniformBesselPotentialSpace`)**: for any complex
   Hilbert spaces `V, W` and any uniform symbol `a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, W))`,
   `a.quantizeUniformBesselPotentialSpace ha s 2` satisfies `IsSobolevExtension s (s - m) a`.
2. **Arbitrary-order global elliptic parametrices
   (`exists_globalEllipticParametrix_quantizeUniformBesselPotentialSpace`)**: for any complex
   Hilbert spaces `V, W` and every uniform symbol `p ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, W))` uniformly
   elliptic above `R`, lifting TauCeti's two-sided uniform parametrix modulo uniformly smoothing
   remainders (`IsUniformlyEllipticAbove.exists_quantizeUniformCLM_comp_eq_id_add`) to `H^s` yields
   `q ∈ S^{-m}_{\mathrm{unif}}` and `rL, rR ∈ S^{-K}_{\mathrm{unif}}` for every `K : ℝ`.
-/

public section

noncomputable section

open scoped SchwartzMap BesselPotentialSpace

namespace TauCeti

namespace Symbol

section SobolevCalculus

variable {n : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- TauCeti's `quantizeUniformBesselPotentialSpace` at `p = 2` intertwines the Schwartz embedding
with `quantizeUniformCLM` for every uniform symbol between complex Hilbert spaces. -/
private lemma quantizeUniformBesselPotentialSpace_comp_toBesselPotentialSpaceCLM
    {m : ℝ} (a : Symbol n V W m) (ha : a.IsUniform) (s : ℝ) :
    a.quantizeUniformBesselPotentialSpace ha s 2 ∘L
        SchwartzMap.toBesselPotentialSpaceCLM s 2 =
      SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 ∘L quantizeUniformCLM a ha := by
  ext1 u
  exact quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM ha s
    ENNReal.one_lt_two ENNReal.ofNat_ne_top u

/-- `a.quantizeUniformBesselPotentialSpace ha s 2` is a Sobolev extension of `Op(a)` on
`H^s(ℝⁿ, V) → H^{s - m}(ℝⁿ, W)` for every uniform symbol `a` between complex Hilbert spaces. -/
theorem isSobolevExtension_quantizeUniformBesselPotentialSpace (m s : ℝ)
    (a : Symbol n V W m) (ha : a.IsUniform) :
    IsSobolevExtension s (s - m) a (a.quantizeUniformBesselPotentialSpace ha s 2) := by
  rw [isSobolevExtension_iff_quantizeUniformCLM (ha := ha)]
  intro u
  rw [quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM ha s
      ENNReal.one_lt_two ENNReal.ofNat_ne_top u,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM]

/-- **Arbitrary-order global elliptic parametrices**: every uniform symbol
`p ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, W))` uniformly elliptic above `R` admits a two-sided uniform
parametrix `q ∈ S^{-m}_{\mathrm{unif}}(ℝⁿ; 𝓛(W, V))` with remainders
`rL, rR ∈ S^{-K}_{\mathrm{unif}}` for every `K : ℝ`. -/
theorem exists_globalEllipticParametrix_quantizeUniformBesselPotentialSpace {m R K : ℝ}
    (p : Symbol n V W m) (hp : p.IsUniform) (hell : p.IsUniformlyEllipticAbove R) :
    ∃ (q : Symbol n W V (-m)) (hq : q.IsUniform)
      (rL : Symbol n V V (-K)) (rR : Symbol n W W (-K))
      (hrL : rL.IsUniform) (hrR : rR.IsUniform),
      (∀ (s : ℝ) (u : H^{s}(CoordinateSpace n, V)),
        (q.quantizeUniformBesselPotentialSpace hq (s - m) 2
          (p.quantizeUniformBesselPotentialSpace hp s 2 u)).toDistr =
          u.toDistr + (rL.quantizeUniformBesselPotentialSpace hrL s 2 u).toDistr) ∧
      (∀ (s : ℝ) (u : H^{s}(CoordinateSpace n, W)),
        (p.quantizeUniformBesselPotentialSpace hp (s - (-m)) 2
          (q.quantizeUniformBesselPotentialSpace hq s 2 u)).toDistr =
          u.toDistr + (rR.quantizeUniformBesselPotentialSpace hrR s 2 u).toDistr) := by
  obtain ⟨q, hq, ⟨rL₀, hrL₀, hL₀⟩, ⟨rR₀, hrR₀, hR₀⟩⟩ :=
    hell.exists_quantizeUniformCLM_comp_eq_id_add hp
  obtain ⟨rL, hrL, hcoeffL⟩ := isUniformlySmoothing_iff.1 hrL₀ (-K)
  obtain ⟨rR, hrR, hcoeffR⟩ := isUniformlySmoothing_iff.1 hrR₀ (-K)
  have hL : quantizeUniformCLM q hq ∘L quantizeUniformCLM p hp =
      ContinuousLinearMap.id ℂ _ + quantizeUniformCLM rL hrL := by
    rwa [quantizeUniformCLM_congr hrL hrL₀.isUniform hcoeffL]
  have hR : quantizeUniformCLM p hp ∘L quantizeUniformCLM q hq =
      ContinuousLinearMap.id ℂ _ + quantizeUniformCLM rR hrR := by
    rwa [quantizeUniformCLM_congr hrR hrR₀.isUniform hcoeffR]
  refine ⟨q, hq, rL, rR, hrL, hrR, fun s u ↦ ?_, fun s u ↦ ?_⟩
  · exact toDistr_apply_apply_eq_add_of_comp_eq_id_add ENNReal.ofNat_ne_top hL
      (quantizeUniformBesselPotentialSpace_comp_toBesselPotentialSpaceCLM p hp s)
      (quantizeUniformBesselPotentialSpace_comp_toBesselPotentialSpaceCLM q hq (s - m))
      (quantizeUniformBesselPotentialSpace_comp_toBesselPotentialSpaceCLM rL hrL s) u
  · exact toDistr_apply_apply_eq_add_of_comp_eq_id_add ENNReal.ofNat_ne_top hR
      (quantizeUniformBesselPotentialSpace_comp_toBesselPotentialSpaceCLM q hq s)
      (quantizeUniformBesselPotentialSpace_comp_toBesselPotentialSpaceCLM p hp (s - (-m)))
      (quantizeUniformBesselPotentialSpace_comp_toBesselPotentialSpaceCLM rR hrR s) u

end SobolevCalculus

end Symbol

end TauCeti
