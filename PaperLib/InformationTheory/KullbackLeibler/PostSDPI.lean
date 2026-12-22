module

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Channel Composition, Markov Triples, and Post-Processing SDPI Coefficients

This module develops the general discrete-channel framework for the input-free post-processing
strong data-processing inequality (Polyanskiy and Wu 2025, *Information Theory: From Coding to
Learning*, Cambridge University Press):

1. **Serial channel composition and Markov triples**: given discrete channels
   `W : DiscreteChannel X Y` and `V : DiscreteChannel Y U` and an input distribution `p : PMF X`,
   we define the composite channel `channelComp W V` and the three-stage Markov-chain joint
   distribution `markovTriplePMF p W V` on $X \times Y \times U$, establishing associativity of
   output distributions, pointwise finite-sum transition formulas, equivariance under deterministic
   post-processing, and exact pairwise marginals on $(X, Y)$, $(X, U)$, and $(Y, U)$.
2. **Input-free post-processing contraction coefficients**: for finite alphabets `X`, `Y`, `U`,
   we define the fixed-alphabet contraction coefficient
   $$\eta_{\mathrm{KL}}^{(p)}(W; U) =
     \sup_{p_X, V_{U \mid Y} : I(p_X W, V) > 0} \frac{I(p_X, W \circ V)}{I(p_X W, V)}$$
   (`postSDPICoeff W U`) and the supremum over all finite auxiliary alphabets
   $$\eta_{\mathrm{KL}}^{(p)}(W) =
     \sup_{k \in \mathbb{N}} \eta_{\mathrm{KL}}^{(p)}(W; \mathrm{Fin}\,k)$$
   (`postSDPICoeffSup W`), proving invariance of mutual information under injective deterministic
   post-processing, equivalence invariance of `postSDPICoeff W U`, and domination of every finite
   auxiliary alphabet by `postSDPICoeffSup W`.

All results are proved under standard Lean axioms.

## Main declarations

* `InformationTheory.channelComp`, `InformationTheory.channelComp_def`,
  `InformationTheory.channelComp_apply`, `InformationTheory.channelComp_apply_fintype`,
  `InformationTheory.toReal_channelComp_apply`, `InformationTheory.channelOutputPMF_channelComp`,
  `InformationTheory.channelComp_map_right`.
* `InformationTheory.markovTriplePMF`, `InformationTheory.markovTriplePMF_def`,
  `InformationTheory.markovTriplePMF_apply`, `InformationTheory.map_fst_snd_markovTriplePMF`,
  `InformationTheory.map_fst_trd_markovTriplePMF`, `InformationTheory.map_snd_trd_markovTriplePMF`.
* `InformationTheory.channelMutualInfo_map_of_injective`, `InformationTheory.postSDPICoeff`,
  `InformationTheory.postSDPICoeff_def`, `InformationTheory.postSDPICoeff_congr_equiv`,
  `InformationTheory.postSDPICoeffSup`, `InformationTheory.postSDPICoeffSup_def`,
  `InformationTheory.postSDPICoeff_le_postSDPICoeffSup`.

## References

* Chun Hei Michael Shiu, *Counterexample to a Proposed Capacity Characterization of the Relay
  Channel*, arXiv:2609.18727 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators
open ProbabilityTheory

namespace InformationTheory

/-! ### Channel composition and Markov triples -/

section ChannelCompositionAndMarkovTriples

variable {X Y U : Type*}

/-- Serial composition `(W ∘ V)(u | x) = ∑_y W(y | x) V(u | y)` of discrete channels
`W : DiscreteChannel X Y` and `V : DiscreteChannel Y U`. -/
def channelComp (W : DiscreteChannel X Y) (V : DiscreteChannel Y U) : DiscreteChannel X U :=
  fun x ↦ (W x).bind V

/-- Definitional unfolding of `channelComp`. -/
theorem channelComp_def (W : DiscreteChannel X Y) (V : DiscreteChannel Y U) :
    channelComp W V = fun x ↦ (W x).bind V := by rfl

/-- Evaluating `channelComp W V` at input `x` yields `(W x).bind V`. -/
@[simp, grind =]
theorem channelComp_apply (W : DiscreteChannel X Y) (V : DiscreteChannel Y U) (x : X) :
    channelComp W V x = (W x).bind V := by rfl

/-- On a finite intermediate alphabet `Y`, `channelComp W V x u = ∑ y : Y, W x y * V y u`. -/
theorem channelComp_apply_fintype [Fintype Y] (W : DiscreteChannel X Y) (V : DiscreteChannel Y U)
    (x : X) (u : U) : channelComp W V x u = ∑ y : Y, W x y * V y u := by
  rw [channelComp_apply, PMF.bind_apply, tsum_fintype]

/-- Real-valued transition probability formula for `(channelComp W V x u).toReal` across a finite
intermediate alphabet `Y`. -/
theorem toReal_channelComp_apply [Fintype Y] (W : DiscreteChannel X Y) (V : DiscreteChannel Y U)
    (x : X) (u : U) :
    (channelComp W V x u).toReal = ∑ y : Y, (W x y).toReal * (V y u).toReal := by
  rw [channelComp_apply_fintype,
    ENNReal.toReal_sum fun y _ ↦ ENNReal.mul_ne_top ((W x).apply_ne_top y) ((V y).apply_ne_top u)]
  exact Finset.sum_congr rfl fun y _ ↦ ENNReal.toReal_mul

/-- Associativity of output distributions under channel composition:
`channelOutputPMF p (channelComp W V) = channelOutputPMF (channelOutputPMF p W) V`. -/
theorem channelOutputPMF_channelComp (p : PMF X) (W : DiscreteChannel X Y)
    (V : DiscreteChannel Y U) :
    channelOutputPMF p (channelComp W V) = channelOutputPMF (channelOutputPMF p W) V := by
  rw [channelOutputPMF_def, channelOutputPMF_def, channelOutputPMF_def, channelComp_def,
    PMF.bind_bind]

/-- Equivariance of serial channel composition under deterministic post-processing of the output
alphabet. -/
theorem channelComp_map_right {U' : Type*} (W : DiscreteChannel X Y)
    (V : DiscreteChannel Y U) (f : U → U') :
    channelComp W (fun y ↦ (V y).map f) = fun x ↦ (channelComp W V x).map f := by
  funext x
  rw [channelComp_apply, channelComp_apply, PMF.map_bind]

/-- Joint probability mass function $P_{X, Y, U}(x, y, u) = p(x) W(y \mid x) V(u \mid y)$ of a
three-stage Markov chain $X \to Y \to U$ with input distribution `p : PMF X`, forward channel
`W : DiscreteChannel X Y`, and post-processing channel `V : DiscreteChannel Y U`. -/
def markovTriplePMF (p : PMF X) (W : DiscreteChannel X Y) (V : DiscreteChannel Y U) :
    PMF (X × Y × U) :=
  p.bind fun x ↦ (W x).bind fun y ↦ (V y).map fun u ↦ (x, y, u)

/-- Definitional unfolding of `markovTriplePMF`. -/
theorem markovTriplePMF_def (p : PMF X) (W : DiscreteChannel X Y) (V : DiscreteChannel Y U) :
    markovTriplePMF p W V =
      p.bind fun x ↦ (W x).bind fun y ↦ (V y).map fun u ↦ (x, y, u) := by rfl

/-- Pointwise evaluation of `markovTriplePMF p W V` at `(x, y, u)` equals
`p x * W x y * V y u`. -/
@[simp, grind =]
theorem markovTriplePMF_apply (p : PMF X) (W : DiscreteChannel X Y) (V : DiscreteChannel Y U)
    (x : X) (y : Y) (u : U) :
    markovTriplePMF p W V (x, y, u) = p x * W x y * V y u := by
  classical
  rw [markovTriplePMF_def, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.bind_apply, tsum_eq_single y, mul_assoc]
    · congr 2
      rw [PMF.map_apply, tsum_eq_single u] <;> [simp; (intro u' hu'; simp [hu'.symm])]
    · intro y' hy'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun u' ↦ by simp [hy'.symm], mul_zero]
  · intro x' hx'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun y' ↦ ?_, mul_zero]
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun u' ↦ by simp [hx'.symm], mul_zero]

/-- Marginal of `markovTriplePMF p W V` on `(X, Y)` equals `channelJointPMF p W`. -/
@[simp, grind =]
theorem map_fst_snd_markovTriplePMF (p : PMF X) (W : DiscreteChannel X Y)
    (V : DiscreteChannel Y U) :
    (markovTriplePMF p W V).map (fun z ↦ (z.1, z.2.1)) = channelJointPMF p W := by
  rw [markovTriplePMF_def, channelJointPMF_def, PMF.map_bind]
  congr 1; funext x
  rw [PMF.map_bind]
  have hrow : (fun y : Y ↦ ((V y).map fun u ↦ (x, y, u)).map fun z ↦ (z.1, z.2.1)) =
      fun y : Y ↦ PMF.pure (x, y) := funext fun y ↦ by
    rw [PMF.map_comp,
      show ((fun z : X × Y × U ↦ (z.1, z.2.1)) ∘ fun u : U ↦ (x, y, u)) =
        Function.const U (x, y) from rfl,
      PMF.map_const]
  rw [hrow]; rfl

/-- Marginal of `markovTriplePMF p W V` on `(X, U)` equals
`channelJointPMF p (channelComp W V)`. -/
@[simp, grind =]
theorem map_fst_trd_markovTriplePMF (p : PMF X) (W : DiscreteChannel X Y)
    (V : DiscreteChannel Y U) :
    (markovTriplePMF p W V).map (fun z ↦ (z.1, z.2.2)) =
      channelJointPMF p (channelComp W V) := by
  rw [markovTriplePMF_def, channelJointPMF_def, PMF.map_bind]
  congr 1; funext x
  rw [channelComp_apply, PMF.map_bind, PMF.map_bind]
  congr 1; funext y
  rw [PMF.map_comp]; rfl

/-- Marginal of `markovTriplePMF p W V` on `(Y, U)` equals
`channelJointPMF (channelOutputPMF p W) V`. -/
@[simp, grind =]
theorem map_snd_trd_markovTriplePMF (p : PMF X) (W : DiscreteChannel X Y)
    (V : DiscreteChannel Y U) :
    (markovTriplePMF p W V).map (fun z ↦ (z.2.1, z.2.2)) =
      channelJointPMF (channelOutputPMF p W) V := by
  rw [markovTriplePMF_def, channelJointPMF_def, channelOutputPMF_def, PMF.bind_bind, PMF.map_bind]
  congr 1; funext x
  rw [PMF.map_bind]
  congr 1; funext y
  rw [PMF.map_comp]; rfl

end ChannelCompositionAndMarkovTriples

/-! ### Injective post-processing invariance and post-processing contraction coefficients -/

section PostSDPICoefficients

variable {X Y U : Type*}

/-- Post-composing a discrete channel with an injective deterministic map preserves
`channelMutualInfo`. -/
theorem channelMutualInfo_map_of_injective {U' : Type*} [Fintype X] [Fintype Y] [Fintype U']
    (p : PMF X) (W : DiscreteChannel X Y) {f : Y → U'} (hf : Function.Injective f) :
    channelMutualInfo p (fun x ↦ (W x).map f) = channelMutualInfo p W := by
  have hout : channelOutputPMF p (fun x ↦ (W x).map f) = (channelOutputPMF p W).map f := by
    rw [channelOutputPMF_def, channelOutputPMF_def, PMF.map_bind]
  simp only [channelMutualInfo_def, hout, pmfShannonEntropyReal_map_of_injective _ hf]

/-- Input-free post-processing contraction coefficient
$$\eta_{\mathrm{KL}}^{(p)}(W; U) =
  \sup_{P_X, P_{U \mid Y} : I(U; Y) > 0}
    \left\{\frac{I(U; X)}{I(U; Y)} : X \to Y \to U \text{ is a Markov chain}\right\}$$
of a discrete channel `W : DiscreteChannel X Y` over a finite auxiliary alphabet `U`
(Polyanskiy and Wu 2025, *Information Theory: From Coding to Learning*). -/
def postSDPICoeff [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (U : Type*) [Fintype U] : ℝ :=
  sSup {r : ℝ | ∃ (p : PMF X) (V : DiscreteChannel Y U),
    0 < channelMutualInfo (channelOutputPMF p W) V ∧
      r = channelMutualInfo p (channelComp W V) /
        channelMutualInfo (channelOutputPMF p W) V}

/-- Definitional unfolding of `postSDPICoeff`. -/
theorem postSDPICoeff_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y)
    (U : Type*) [Fintype U] :
    postSDPICoeff W U =
      sSup {r : ℝ | ∃ (p : PMF X) (V : DiscreteChannel Y U),
        0 < channelMutualInfo (channelOutputPMF p W) V ∧
          r = channelMutualInfo p (channelComp W V) /
            channelMutualInfo (channelOutputPMF p W) V} := by rfl

/-- The fixed-alphabet post-processing contraction coefficient `postSDPICoeff W U` depends on the
auxiliary alphabet `U` only up to bijection. -/
theorem postSDPICoeff_congr_equiv {U' : Type*} [Fintype X] [Fintype Y] [Fintype U] [Fintype U']
    (W : DiscreteChannel X Y) (e : U ≃ U') :
    postSDPICoeff W U = postSDPICoeff W U' := by
  rw [postSDPICoeff_def, postSDPICoeff_def]
  congr 1
  ext r
  constructor
  · rintro ⟨p, V, hpos, rfl⟩
    refine ⟨p, fun y ↦ (V y).map e, ?_, ?_⟩
    · rwa [channelMutualInfo_map_of_injective _ V e.injective]
    · rw [channelComp_map_right, channelMutualInfo_map_of_injective _ _ e.injective,
        channelMutualInfo_map_of_injective _ V e.injective]
  · rintro ⟨p, V', hpos, rfl⟩
    refine ⟨p, fun y ↦ (V' y).map e.symm, ?_, ?_⟩
    · rwa [channelMutualInfo_map_of_injective _ V' e.symm.injective]
    · rw [channelComp_map_right, channelMutualInfo_map_of_injective _ _ e.symm.injective,
        channelMutualInfo_map_of_injective _ V' e.symm.injective]

/-- Alphabet-independent input-free post-processing contraction coefficient
$$\eta_{\mathrm{KL}}^{(p)}(W) =
  \sup_{k \in \mathbb{N}} \eta_{\mathrm{KL}}^{(p)}(W; \mathrm{Fin}\,k)$$
obtained by taking the supremum over all finite auxiliary alphabets (Polyanskiy and Wu 2025,
*Information Theory: From Coding to Learning*). -/
def postSDPICoeffSup [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) : ℝ :=
  sSup (Set.range fun k : ℕ ↦ postSDPICoeff W (Fin k))

/-- Definitional unfolding of `postSDPICoeffSup`. -/
theorem postSDPICoeffSup_def [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) :
    postSDPICoeffSup W = sSup (Set.range fun k : ℕ ↦ postSDPICoeff W (Fin k)) := by rfl

/-- For every finite auxiliary alphabet `U`, `postSDPICoeff W U` is bounded above by
`postSDPICoeffSup W` whenever the family `k ↦ postSDPICoeff W (Fin k)` is bounded above. -/
theorem postSDPICoeff_le_postSDPICoeffSup [Fintype X] [Fintype Y] [Fintype U]
    (W : DiscreteChannel X Y)
    (hbdd : BddAbove (Set.range fun k : ℕ ↦ postSDPICoeff W (Fin k))) :
    postSDPICoeff W U ≤ postSDPICoeffSup W := by
  rw [postSDPICoeff_congr_equiv W (Fintype.equivFin U), postSDPICoeffSup_def]
  exact le_csSup hbdd ⟨Fintype.card U, rfl⟩

end PostSDPICoefficients

end InformationTheory

end
