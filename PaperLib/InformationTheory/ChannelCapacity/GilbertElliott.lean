module

public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Kernel.Defs

public import TauCeti.Probability.MarkovChain.Stationary
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Gilbert–Elliott Channels: Matrix Product Law and Joint State–Erasure Process

Classical two-state Markov-modulated erasure channel model of Gilbert (1960) and Elliott (1963),
with the Yee–Weldon (1995) $n$-step transition matrix power formula, matrix-product erasure
window probabilities, and the joint Markov chain construction on path space (Norris, 1997):

- **Channel parameters and erasure kernel**: `GilbertElliottChannel` stores the transition
  probabilities $\alpha = \mathbb{P}(S_{t+1} = 1 \mid S_t = 0)$ and
  $\beta = \mathbb{P}(S_{t+1} = 0 \mid S_t = 1)$ together with state-dependent erasure rates
  $\varepsilon_0, \varepsilon_1 \in [0, 1]$, state erasure rate `erasureProb`, and canonical bridge
  `stateOutputChannel` to `InformationTheory.inputDepErasureChannel`.
- **Transition, erasure, and step matrices**: column-stochastic state transition matrix
  `transMatrix`, diagonal erasure matrix `erasureMatrix`, conditional step matrices
  `stepMatrix`, stationary state distribution `stationaryGoodProb` / `stationaryVec`, and the
  closed-form $i$-step transition matrix `transMatrix_pow`.
- **Joint Markov chain and erasure window laws**: one-step joint transition PMF `jointStepPMF`,
  Markov kernel `jointKernel`, initial joint law `initJointPMF`, path law `processLaw`,
  shift-invariant stationary path law `stationaryProcessLaw` (`stationaryProcessLaw_map_shift`),
  finite erasure window measures `erasureWindowMeasure` and `stationaryErasureWindowMeasure`,
  matrix-product law `erasureWindowMeasure_singleton_toReal`, prefix and contiguous-slice
  marginals (`erasureWindowMeasure_map_castAdd`, `stationaryErasureWindowMeasure_map_slice`),
  and the factorized joint state–erasure cylinder probability `processLaw_real_state_erasure`.

## Main declarations

- `InformationTheory.GilbertElliottChannel`,
  `InformationTheory.GilbertElliottChannel.erasureProb`,
  `InformationTheory.GilbertElliottChannel.stateOutputChannel`.
- `InformationTheory.stateVec`,
  `InformationTheory.GilbertElliottChannel.transMatrix`,
  `InformationTheory.GilbertElliottChannel.erasureMatrix`,
  `InformationTheory.GilbertElliottChannel.stepMatrix`,
  `InformationTheory.GilbertElliottChannel.stationaryGoodProb`,
  `InformationTheory.GilbertElliottChannel.stationaryVec`,
  `InformationTheory.GilbertElliottChannel.transMatrix_mulVec_stationaryVec`,
  `InformationTheory.GilbertElliottChannel.transMatrix_pow`.
- `InformationTheory.GilbertElliottChannel.jointStepPMF`,
  `InformationTheory.GilbertElliottChannel.jointKernel`,
  `InformationTheory.GilbertElliottChannel.initJointPMF`,
  `InformationTheory.GilbertElliottChannel.processLaw`,
  `InformationTheory.GilbertElliottChannel.stationaryProcessLaw`,
  `InformationTheory.GilbertElliottChannel.stationaryProcessLaw_map_shift`,
  `InformationTheory.GilbertElliottChannel.erasureWindowMeasure`,
  `InformationTheory.GilbertElliottChannel.stationaryErasureWindowMeasure`,
  `InformationTheory.GilbertElliottChannel.stepProd`,
  `InformationTheory.GilbertElliottChannel.erasurePatternProb`,
  `InformationTheory.GilbertElliottChannel.erasureWindowMeasure_singleton_toReal`,
  `InformationTheory.GilbertElliottChannel.erasureWindowMeasure_real_eq_sum`,
  `InformationTheory.GilbertElliottChannel.erasureWindowMeasure_map_castAdd`,
  `InformationTheory.GilbertElliottChannel.stationaryErasureWindowMeasure_map_slice`,
  `InformationTheory.GilbertElliottChannel.statePathWeight`,
  `InformationTheory.GilbertElliottChannel.erasureCondWeight`,
  `InformationTheory.GilbertElliottChannel.processLaw_real_state_erasure`.
- `InformationTheory.exampleGilbertElliottChannel`.

## References

- E. N. Gilbert, *Capacity of a burst-noise channel*, Bell System Technical Journal 39 (1960),
  1253–1265.
- E. O. Elliott, *Estimates of error rates for codes on burst-noise channels*, Bell System
  Technical Journal 42 (1963), 1977–1997.
- J. R. Yee and E. J. Weldon, Jr., *Evaluation of the performance of error-correcting codes on a
  Gilbert channel*, IEEE Transactions on Communications 43 (1995), 2316–2323.
- J. R. Norris, *Markov Chains*, Cambridge University Press (1997).
* Myna Vajha, Vinayak Ramkumar, Mayank Jhamtani, P. Vijay Kumar, *On the Performance Analysis of
  Streaming Codes over the Gilbert-Elliott Channel*, arXiv:2005.06921 (2020) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Gilbert–Elliott channel parameters and memoryless state-output bridge -/

section ChannelDef

/-- A two-state Gilbert–Elliott erasure channel with state transition probabilities
$\alpha = \mathbb{P}(S_{t+1} = 1 \mid S_t = 0)$ and $\beta = \mathbb{P}(S_{t+1} = 0 \mid S_t = 1)$
and state-dependent erasure probabilities $\varepsilon_0, \varepsilon_1 \in [0, 1]$. -/
@[ext]
structure GilbertElliottChannel where
  /-- Transition probability from the good state `0` to the bad state `1`. -/
  alpha : ℝ
  /-- Transition probability from the bad state `1` to the good state `0`. -/
  beta : ℝ
  /-- Erasure probability in the good state `0`. -/
  eps0 : ℝ
  /-- Erasure probability in the bad state `1`. -/
  eps1 : ℝ
  /-- Nonnegativity of `alpha`. -/
  alpha_nonneg : 0 ≤ alpha
  /-- Upper bound `alpha ≤ 1`. -/
  alpha_le_one : alpha ≤ 1
  /-- Nonnegativity of `beta`. -/
  beta_nonneg : 0 ≤ beta
  /-- Upper bound `beta ≤ 1`. -/
  beta_le_one : beta ≤ 1
  /-- Nonnegativity of `eps0`. -/
  eps0_nonneg : 0 ≤ eps0
  /-- Upper bound `eps0 ≤ 1`. -/
  eps0_le_one : eps0 ≤ 1
  /-- Nonnegativity of `eps1`. -/
  eps1_nonneg : 0 ≤ eps1
  /-- Upper bound `eps1 ≤ 1`. -/
  eps1_le_one : eps1 ≤ 1

namespace GilbertElliottChannel

/-- State-dependent erasure probability $\varepsilon(s) \in [0, 1]$ for $s \in \{0, 1\}$. -/
def erasureProb (ch : GilbertElliottChannel) (s : Fin 2) : ℝ :=
  if s = 0 then ch.eps0 else ch.eps1

/-- Definitional unfolding of `erasureProb`. -/
lemma erasureProb_def (ch : GilbertElliottChannel) (s : Fin 2) :
    ch.erasureProb s = if s = 0 then ch.eps0 else ch.eps1 := rfl

/-- Erasure probability in state `0` is `ch.eps0`. -/
@[simp, grind =]
theorem erasureProb_zero (ch : GilbertElliottChannel) : ch.erasureProb 0 = ch.eps0 := rfl

/-- Erasure probability in state `1` is `ch.eps1`. -/
@[simp, grind =]
theorem erasureProb_one (ch : GilbertElliottChannel) : ch.erasureProb 1 = ch.eps1 := rfl

/-- Nonnegativity of `ch.erasureProb s`. -/
theorem erasureProb_nonneg (ch : GilbertElliottChannel) (s : Fin 2) : 0 ≤ ch.erasureProb s := by
  fin_cases s <;> simp [ch.eps0_nonneg, ch.eps1_nonneg]

/-- Upper bound `ch.erasureProb s ≤ 1`. -/
theorem erasureProb_le_one (ch : GilbertElliottChannel) (s : Fin 2) : ch.erasureProb s ≤ 1 := by
  fin_cases s <;> simp [ch.eps0_le_one, ch.eps1_le_one]

/-- Canonical bridge viewing the instantaneous state-to-erasure observation of a Gilbert–Elliott
channel as an input-dependent erasure channel `inputDepErasureChannel` on `Fin 2` with trivial
payload `Unit` (`none` represents an erasure and `some ()` represents non-erasure). -/
def stateOutputChannel (ch : GilbertElliottChannel) :
    DiscreteChannel (Fin 2) (Option Unit) :=
  inputDepErasureChannel ch.erasureProb ch.erasureProb_nonneg ch.erasureProb_le_one
    (fun _ ↦ PMF.pure ())

/-- Definitional unfolding of `stateOutputChannel`. -/
lemma stateOutputChannel_def (ch : GilbertElliottChannel) :
    ch.stateOutputChannel =
      inputDepErasureChannel ch.erasureProb ch.erasureProb_nonneg ch.erasureProb_le_one
        (fun _ ↦ PMF.pure ()) := rfl

/-- Non-erased output probability of `ch.stateOutputChannel` in state `s`. -/
@[simp, grind =]
theorem stateOutputChannel_apply_some (ch : GilbertElliottChannel) (s : Fin 2) (u : Unit) :
    ch.stateOutputChannel s (some u) = ENNReal.ofReal (1 - ch.erasureProb s) := by
  cases u
  simp [stateOutputChannel_def]

/-- Erased output probability of `ch.stateOutputChannel` in state `s`. -/
@[simp, grind =]
theorem stateOutputChannel_apply_none (ch : GilbertElliottChannel) (s : Fin 2) :
    ch.stateOutputChannel s none = ENNReal.ofReal (ch.erasureProb s) := by
  simp [stateOutputChannel_def]

end GilbertElliottChannel

end ChannelDef

/-! ### State vectors, transition and step matrices, and Yee–Weldon power formula -/

section Matrices

/-- Two-state probability vector `![π, 1 - π]` on `Fin 2`. -/
def stateVec (π : ℝ) : Fin 2 → ℝ := ![π, 1 - π]

/-- Definitional unfolding of `stateVec`. -/
lemma stateVec_def (π : ℝ) : stateVec π = ![π, 1 - π] := rfl

/-- Coordinate `0` of `stateVec π` is `π`. -/
@[simp, grind =]
theorem stateVec_zero (π : ℝ) : stateVec π 0 = π := rfl

/-- Coordinate `1` of `stateVec π` is `1 - π`. -/
@[simp, grind =]
theorem stateVec_one (π : ℝ) : stateVec π 1 = 1 - π := rfl

/-- The entries of `stateVec π` sum to `1`. -/
theorem sum_stateVec (π : ℝ) : ∑ s : Fin 2, stateVec π s = 1 := by
  simp [Fin.sum_univ_two]

/-- Nonnegativity of `stateVec π` for `π ∈ [0, 1]`. -/
theorem stateVec_nonneg {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (s : Fin 2) :
    0 ≤ stateVec π s := by
  fin_cases s <;> simp [hπ0, sub_nonneg.mpr hπ1]

/-- Upper bound `stateVec π s ≤ 1` for `π ∈ [0, 1]`. -/
theorem stateVec_le_one {π : ℝ} (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (s : Fin 2) :
    stateVec π s ≤ 1 := by
  fin_cases s <;> simp [hπ1, sub_le_self _ hπ0]

namespace GilbertElliottChannel

/-- Column-stochastic Markov state transition matrix
$$P = \begin{pmatrix} 1 - \alpha & \beta \\ \alpha & 1 - \beta \end{pmatrix}$$
with entry $P(s', s) = \mathbb{P}(S_{t+1} = s' \mid S_t = s)$. -/
def transMatrix (ch : GilbertElliottChannel) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 - ch.alpha, ch.beta], ![ch.alpha, 1 - ch.beta]]

/-- Definitional unfolding of `transMatrix`. -/
lemma transMatrix_def (ch : GilbertElliottChannel) :
    ch.transMatrix = Matrix.of ![![1 - ch.alpha, ch.beta], ![ch.alpha, 1 - ch.beta]] := rfl

/-- Entry `(0, 0)` of `transMatrix` is `1 - ch.alpha`. -/
@[simp, grind =]
theorem transMatrix_zero_zero (ch : GilbertElliottChannel) :
    ch.transMatrix 0 0 = 1 - ch.alpha := rfl

/-- Entry `(0, 1)` of `transMatrix` is `ch.beta`. -/
@[simp, grind =]
theorem transMatrix_zero_one (ch : GilbertElliottChannel) :
    ch.transMatrix 0 1 = ch.beta := rfl

/-- Entry `(1, 0)` of `transMatrix` is `ch.alpha`. -/
@[simp, grind =]
theorem transMatrix_one_zero (ch : GilbertElliottChannel) :
    ch.transMatrix 1 0 = ch.alpha := rfl

/-- Entry `(1, 1)` of `transMatrix` is `1 - ch.beta`. -/
@[simp, grind =]
theorem transMatrix_one_one (ch : GilbertElliottChannel) :
    ch.transMatrix 1 1 = 1 - ch.beta := rfl

/-- Entrywise nonnegativity of `transMatrix`. -/
theorem transMatrix_nonneg (ch : GilbertElliottChannel) (s' s : Fin 2) :
    0 ≤ ch.transMatrix s' s := by
  fin_cases s' <;> fin_cases s <;>
    simp [ch.alpha_nonneg, ch.beta_nonneg, sub_nonneg.mpr ch.alpha_le_one,
      sub_nonneg.mpr ch.beta_le_one]

/-- Each column of `transMatrix` sums to `1`. -/
theorem sum_col_transMatrix (ch : GilbertElliottChannel) (s : Fin 2) :
    ∑ s' : Fin 2, ch.transMatrix s' s = 1 := by
  fin_cases s <;> simp [Fin.sum_univ_two]

/-- Left multiplication of `transMatrix` by the all-ones row vector `![1, 1]` leaves `![1, 1]`
invariant (`![1, 1] ᵥ* ch.transMatrix = ![1, 1]`). -/
theorem ones_vecMul_transMatrix (ch : GilbertElliottChannel) :
    (![1, 1] : Fin 2 → ℝ) ᵥ* ch.transMatrix = ![1, 1] := by
  ext s
  fin_cases s <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Diagonal erasure-probability matrix $\mathrm{diag}(\varepsilon_0, \varepsilon_1)$. -/
def erasureMatrix (ch : GilbertElliottChannel) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![ch.eps0, ch.eps1]

/-- Definitional unfolding of `erasureMatrix`. -/
lemma erasureMatrix_def (ch : GilbertElliottChannel) :
    ch.erasureMatrix = Matrix.diagonal ![ch.eps0, ch.eps1] := rfl

/-- Entry `(0, 0)` of `erasureMatrix` is `ch.eps0`. -/
@[simp, grind =]
theorem erasureMatrix_zero_zero (ch : GilbertElliottChannel) :
    ch.erasureMatrix 0 0 = ch.eps0 := rfl

/-- Entry `(0, 1)` of `erasureMatrix` is `0`. -/
@[simp, grind =]
theorem erasureMatrix_zero_one (ch : GilbertElliottChannel) :
    ch.erasureMatrix 0 1 = 0 := rfl

/-- Entry `(1, 0)` of `erasureMatrix` is `0`. -/
@[simp, grind =]
theorem erasureMatrix_one_zero (ch : GilbertElliottChannel) :
    ch.erasureMatrix 1 0 = 0 := rfl

/-- Entry `(1, 1)` of `erasureMatrix` is `ch.eps1`. -/
@[simp, grind =]
theorem erasureMatrix_one_one (ch : GilbertElliottChannel) :
    ch.erasureMatrix 1 1 = ch.eps1 := rfl

/-- General entry formula for `erasureMatrix`. -/
theorem erasureMatrix_apply (ch : GilbertElliottChannel) (s' s : Fin 2) :
    ch.erasureMatrix s' s = if s' = s then ch.erasureProb s else 0 := by
  fin_cases s' <;> fin_cases s <;> rfl

/-- Observation-conditioned state transition matrix $\Psi_e$: $\Psi_0 = (I - E) P$ for
non-erasure (`e = 0`) and $\Psi_1 = E P$ for erasure (`e = 1`). -/
def stepMatrix (ch : GilbertElliottChannel) (e : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if e = 0 then (1 - ch.erasureMatrix) * ch.transMatrix else ch.erasureMatrix * ch.transMatrix

/-- Definitional unfolding of `stepMatrix`. -/
lemma stepMatrix_def (ch : GilbertElliottChannel) (e : Fin 2) :
    ch.stepMatrix e =
      if e = 0 then (1 - ch.erasureMatrix) * ch.transMatrix
      else ch.erasureMatrix * ch.transMatrix := rfl

/-- Non-erasure step matrix `ch.stepMatrix 0 = (1 - ch.erasureMatrix) * ch.transMatrix`. -/
@[simp, grind =]
theorem stepMatrix_zero (ch : GilbertElliottChannel) :
    ch.stepMatrix 0 = (1 - ch.erasureMatrix) * ch.transMatrix := rfl

/-- Erasure step matrix `ch.stepMatrix 1 = ch.erasureMatrix * ch.transMatrix`. -/
@[simp, grind =]
theorem stepMatrix_one (ch : GilbertElliottChannel) :
    ch.stepMatrix 1 = ch.erasureMatrix * ch.transMatrix := rfl

/-- Decomposition of the state transition matrix: $\Psi_0 + \Psi_1 = P$. -/
theorem stepMatrix_zero_add_one (ch : GilbertElliottChannel) :
    ch.stepMatrix 0 + ch.stepMatrix 1 = ch.transMatrix := by
  rw [stepMatrix_zero, stepMatrix_one, ← add_mul, sub_add_cancel, one_mul]

/-- Entrywise formula $\Psi_e(s', s) = \mathbb{P}(E_t = e \mid S_t = s')\,P(s', s)$. -/
theorem stepMatrix_apply (ch : GilbertElliottChannel) (e s' s : Fin 2) :
    ch.stepMatrix e s' s =
      (if e = 1 then ch.erasureProb s' else 1 - ch.erasureProb s') * ch.transMatrix s' s := by
  fin_cases e <;> fin_cases s' <;> fin_cases s <;>
    simp [stepMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise nonnegativity of `stepMatrix`. -/
theorem stepMatrix_nonneg (ch : GilbertElliottChannel) (e s' s : Fin 2) :
    0 ≤ ch.stepMatrix e s' s := by
  rw [stepMatrix_apply]
  refine mul_nonneg ?_ (ch.transMatrix_nonneg s' s)
  split_ifs
  · exact ch.erasureProb_nonneg s'
  · exact sub_nonneg.mpr (ch.erasureProb_le_one s')

/-- Each column of `stepMatrix` summed over both outcomes and next states equals `1`. -/
theorem sum_col_stepMatrix (ch : GilbertElliottChannel) (s : Fin 2) :
    ∑ e : Fin 2, ∑ s' : Fin 2, ch.stepMatrix e s' s = 1 := by
  rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  have h : ∀ s' : Fin 2, ch.stepMatrix 0 s' s + ch.stepMatrix 1 s' s = ch.transMatrix s' s :=
    fun s' ↦ by rw [← Matrix.add_apply, ch.stepMatrix_zero_add_one]
  simp_rw [h]
  exact ch.sum_col_transMatrix s

/-- Stationary probability $\pi_0 = \beta / (\alpha + \beta)$ of the good state `0`. -/
def stationaryGoodProb (ch : GilbertElliottChannel) : ℝ :=
  ch.beta / (ch.alpha + ch.beta)

/-- Definitional unfolding of `stationaryGoodProb`. -/
lemma stationaryGoodProb_def (ch : GilbertElliottChannel) :
    ch.stationaryGoodProb = ch.beta / (ch.alpha + ch.beta) := rfl

/-- Nonnegativity of `stationaryGoodProb` when `0 < ch.alpha + ch.beta`. -/
theorem stationaryGoodProb_nonneg (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta) :
    0 ≤ ch.stationaryGoodProb :=
  div_nonneg ch.beta_nonneg hαβ.le

/-- Upper bound `stationaryGoodProb ≤ 1` when `0 < ch.alpha + ch.beta`. -/
theorem stationaryGoodProb_le_one (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta) :
    ch.stationaryGoodProb ≤ 1 := by
  rw [stationaryGoodProb_def, div_le_one hαβ]
  linarith [ch.alpha_nonneg]

/-- Stationary probability of the bad state `1` is
$\pi_1 = 1 - \pi_0 = \alpha / (\alpha + \beta)$. -/
theorem one_sub_stationaryGoodProb (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta) :
    1 - ch.stationaryGoodProb = ch.alpha / (ch.alpha + ch.beta) := by
  have hne : ch.alpha + ch.beta ≠ 0 := hαβ.ne'
  rw [stationaryGoodProb_def]
  field_simp
  ring

/-- Stationary state probability vector $\pi^* = [\pi_0, 1 - \pi_0]^{\mathsf{T}}$. -/
def stationaryVec (ch : GilbertElliottChannel) : Fin 2 → ℝ :=
  stateVec ch.stationaryGoodProb

/-- Definitional unfolding of `stationaryVec`. -/
lemma stationaryVec_def (ch : GilbertElliottChannel) :
    ch.stationaryVec = stateVec ch.stationaryGoodProb := rfl

/-- Invariance of `stationaryVec` under the transition matrix: $P \pi^* = \pi^*$. -/
theorem transMatrix_mulVec_stationaryVec (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) :
    ch.transMatrix *ᵥ ch.stationaryVec = ch.stationaryVec := by
  have hne : ch.alpha + ch.beta ≠ 0 := hαβ.ne'
  ext s
  fin_cases s <;>
    simp only [stationaryVec_def, stateVec_def, stationaryGoodProb_def, transMatrix_def,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one] <;>
    · field_simp; ring

/-- **Yee–Weldon closed-form $i$-step transition matrix**: for $\alpha + \beta > 0$, setting
$\rho = 1 - \alpha - \beta$ and $\mu = \alpha / (\alpha + \beta)$,
$$P^i = \begin{pmatrix} 1 - \mu(1 - \rho^i) & (1 - \mu)(1 - \rho^i) \\
\mu(1 - \rho^i) & 1 - (1 - \mu)(1 - \rho^i) \end{pmatrix}.$$ -/
theorem transMatrix_pow (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta) (i : ℕ) :
    let ρ := 1 - ch.alpha - ch.beta
    let μ := ch.alpha / (ch.alpha + ch.beta)
    ch.transMatrix ^ i =
      Matrix.of ![![1 - μ * (1 - ρ ^ i), (1 - μ) * (1 - ρ ^ i)],
        ![μ * (1 - ρ ^ i), 1 - (1 - μ) * (1 - ρ ^ i)]] := by
  have hne : ch.alpha + ch.beta ≠ 0 := hαβ.ne'
  dsimp only
  induction i with
  | zero =>
    ext r c
    fin_cases r <;> fin_cases c <;> simp
  | succ i ih =>
    rw [pow_succ, ih]
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, transMatrix_def, pow_succ] <;>
      · field_simp; ring

end GilbertElliottChannel

end Matrices

/-! ### Joint Markov chain, shift invariance, and finite erasure window laws -/

section ProcessAndWindows

namespace GilbertElliottChannel

/-- One-step joint transition probability mass function on $(S_{t+1}, E_{t+1}) \in \{0, 1\}^2$
given the current channel state $S_t = s$, assigning mass $\Psi_{e'}(s', s)$ to $(s', e')$. -/
def jointStepPMF (ch : GilbertElliottChannel) (s : Fin 2) : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun p : Fin 2 × Fin 2 ↦ ENNReal.ofReal (ch.stepMatrix p.2 p.1 s)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ ch.stepMatrix_nonneg p.2 p.1 s),
      Fintype.sum_prod_type_right, ch.sum_col_stepMatrix s, ENNReal.ofReal_one])

/-- Definitional unfolding of `jointStepPMF`. -/
lemma jointStepPMF_def (ch : GilbertElliottChannel) (s : Fin 2) :
    ch.jointStepPMF s =
      PMF.ofFintype (fun p : Fin 2 × Fin 2 ↦ ENNReal.ofReal (ch.stepMatrix p.2 p.1 s)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ ch.stepMatrix_nonneg p.2 p.1 s),
          Fintype.sum_prod_type_right, ch.sum_col_stepMatrix s, ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `ch.jointStepPMF s` at `(s', e')`. -/
@[simp, grind =]
theorem jointStepPMF_apply (ch : GilbertElliottChannel) (s s' e' : Fin 2) :
    ch.jointStepPMF s (s', e') = ENNReal.ofReal (ch.stepMatrix e' s' s) := by
  simp [jointStepPMF_def]

/-- Product-pair evaluation of `ch.jointStepPMF s` at `p : Fin 2 × Fin 2`. -/
theorem jointStepPMF_apply_prod (ch : GilbertElliottChannel) (s : Fin 2) (p : Fin 2 × Fin 2) :
    ch.jointStepPMF s p = ENNReal.ofReal (ch.stepMatrix p.2 p.1 s) :=
  ch.jointStepPMF_apply s p.1 p.2

/-- Markov transition kernel on state–erasure pairs `(s, e) : Fin 2 × Fin 2`, depending only on
the current channel state `s`. -/
def jointKernel (ch : GilbertElliottChannel) :
    ProbabilityTheory.Kernel (Fin 2 × Fin 2) (Fin 2 × Fin 2) where
  toFun p := (ch.jointStepPMF p.1).toMeasure
  measurable' := Measurable.of_discrete

/-- Definitional unfolding of `jointKernel`. -/
lemma jointKernel_def (ch : GilbertElliottChannel) :
    ch.jointKernel = ⟨fun p ↦ (ch.jointStepPMF p.1).toMeasure, Measurable.of_discrete⟩ := rfl

/-- Evaluation of `ch.jointKernel` at a pair `p : Fin 2 × Fin 2`. -/
@[simp, grind =]
theorem jointKernel_apply (ch : GilbertElliottChannel) (p : Fin 2 × Fin 2) :
    ch.jointKernel p = (ch.jointStepPMF p.1).toMeasure := rfl

/-- Singleton probability under `ch.jointKernel p`. -/
@[grind =]
theorem jointKernel_apply_singleton (ch : GilbertElliottChannel) (p : Fin 2 × Fin 2)
    (s' e' : Fin 2) :
    ch.jointKernel p {(s', e')} = ENNReal.ofReal (ch.stepMatrix e' s' p.1) := by
  rw [jointKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    jointStepPMF_apply]

/-- `ch.jointKernel` is a Markov kernel. -/
instance instIsMarkovKernelJointKernel (ch : GilbertElliottChannel) :
    ProbabilityTheory.IsMarkovKernel ch.jointKernel :=
  ⟨fun p ↦ by rw [jointKernel_apply]; infer_instance⟩

private lemma initJoint_weight_nonneg (ch : GilbertElliottChannel) {π : ℝ}
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (p : Fin 2 × Fin 2) :
    0 ≤ stateVec π p.1 * (if p.2 = 1 then ch.erasureProb p.1 else 1 - ch.erasureProb p.1) := by
  refine mul_nonneg (stateVec_nonneg hπ0 hπ1 p.1) ?_
  split_ifs
  · exact ch.erasureProb_nonneg p.1
  · exact sub_nonneg.mpr (ch.erasureProb_le_one p.1)

private lemma sum_initJoint_weight (ch : GilbertElliottChannel) (π : ℝ) :
    ∑ p : Fin 2 × Fin 2,
      stateVec π p.1 * (if p.2 = 1 then ch.erasureProb p.1 else 1 - ch.erasureProb p.1) = 1 := by
  rw [Fintype.sum_prod_type]
  have hrow : ∀ s₀ : Fin 2,
      (∑ e₀ : Fin 2,
        stateVec π s₀ * (if e₀ = 1 then ch.erasureProb s₀ else 1 - ch.erasureProb s₀)) =
      stateVec π s₀ := fun s₀ ↦ by
    simp [Fin.sum_univ_two]
    ring
  simp_rw [hrow]
  exact sum_stateVec π

/-- Initial joint probability mass function of $(S_0, E_0)$ when $S_0 \sim [\pi, 1 - \pi]$ and
$\mathbb{P}(E_0 = 1 \mid S_0 = s_0) = \varepsilon(s_0)$. -/
def initJointPMF (ch : GilbertElliottChannel) (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype
    (fun p : Fin 2 × Fin 2 ↦
      ENNReal.ofReal
        (stateVec π p.1 * (if p.2 = 1 then ch.erasureProb p.1 else 1 - ch.erasureProb p.1)))
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ ch.initJoint_weight_nonneg hπ0 hπ1 p),
        ch.sum_initJoint_weight π, ENNReal.ofReal_one])

/-- Definitional unfolding of `initJointPMF`. -/
lemma initJointPMF_def (ch : GilbertElliottChannel) (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    ch.initJointPMF π hπ0 hπ1 =
      PMF.ofFintype
        (fun p : Fin 2 × Fin 2 ↦
          ENNReal.ofReal
            (stateVec π p.1 * (if p.2 = 1 then ch.erasureProb p.1 else 1 - ch.erasureProb p.1)))
        (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ ch.initJoint_weight_nonneg hπ0 hπ1 p),
            ch.sum_initJoint_weight π, ENNReal.ofReal_one]) := rfl

/-- Pointwise evaluation of `ch.initJointPMF π hπ0 hπ1` at `(s₀, e₀)`. -/
@[simp, grind =]
theorem initJointPMF_apply (ch : GilbertElliottChannel) (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (s₀ e₀ : Fin 2) :
    ch.initJointPMF π hπ0 hπ1 (s₀, e₀) =
      ENNReal.ofReal
        (stateVec π s₀ * (if e₀ = 1 then ch.erasureProb s₀ else 1 - ch.erasureProb s₀)) := by
  simp [initJointPMF_def]

/-- Product-pair evaluation of `ch.initJointPMF π hπ0 hπ1` at `p : Fin 2 × Fin 2`. -/
theorem initJointPMF_apply_prod (ch : GilbertElliottChannel) (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (p : Fin 2 × Fin 2) :
    ch.initJointPMF π hπ0 hπ1 p =
      ENNReal.ofReal
        (stateVec π p.1 * (if p.2 = 1 then ch.erasureProb p.1 else 1 - ch.erasureProb p.1)) :=
  ch.initJointPMF_apply π hπ0 hπ1 p.1 p.2

/-- Path law of the joint state–erasure Markov chain $((S_t, E_t))_{t \ge 0}$ started from initial
good-state probability $\pi \in [0, 1]$. -/
def processLaw (ch : GilbertElliottChannel) (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    MeasureTheory.Measure (ℕ → Fin 2 × Fin 2) :=
  TauCeti.Probability.markovChainLaw (ch.initJointPMF π hπ0 hπ1).toMeasure ch.jointKernel

/-- Definitional unfolding of `processLaw`. -/
lemma processLaw_def (ch : GilbertElliottChannel) (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    ch.processLaw π hπ0 hπ1 =
      TauCeti.Probability.markovChainLaw (ch.initJointPMF π hπ0 hπ1).toMeasure ch.jointKernel :=
  rfl

/-- `ch.processLaw π hπ0 hπ1` is a probability measure. -/
instance instIsProbabilityMeasureProcessLaw (ch : GilbertElliottChannel) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) :
    MeasureTheory.IsProbabilityMeasure (ch.processLaw π hπ0 hπ1) := by
  rw [processLaw_def]
  infer_instance

/-- Stationary path law of the joint state–erasure Markov chain when $\alpha + \beta > 0$. -/
def stationaryProcessLaw (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta) :
    MeasureTheory.Measure (ℕ → Fin 2 × Fin 2) :=
  ch.processLaw ch.stationaryGoodProb
    (ch.stationaryGoodProb_nonneg hαβ) (ch.stationaryGoodProb_le_one hαβ)

/-- Definitional unfolding of `stationaryProcessLaw`. -/
lemma stationaryProcessLaw_def (ch : GilbertElliottChannel) (hαβ : 0 < ch.alpha + ch.beta) :
    ch.stationaryProcessLaw hαβ =
      ch.processLaw ch.stationaryGoodProb
        (ch.stationaryGoodProb_nonneg hαβ) (ch.stationaryGoodProb_le_one hαβ) := rfl

/-- `ch.stationaryProcessLaw hαβ` is a probability measure. -/
instance instIsProbabilityMeasureStationaryProcessLaw (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) :
    MeasureTheory.IsProbabilityMeasure (ch.stationaryProcessLaw hαβ) := by
  rw [stationaryProcessLaw_def]
  infer_instance

private lemma jointKernel_invariant_stationaryInit (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) :
    ch.jointKernel.Invariant
      (ch.initJointPMF ch.stationaryGoodProb
        (ch.stationaryGoodProb_nonneg hαβ) (ch.stationaryGoodProb_le_one hαβ)).toMeasure := by
  set ν := (ch.initJointPMF ch.stationaryGoodProb
    (ch.stationaryGoodProb_nonneg hαβ) (ch.stationaryGoodProb_le_one hαβ)).toMeasure
  rw [ProbabilityTheory.Kernel.Invariant]
  refine Measure.ext_of_singleton fun p ↦ ?_
  rcases p with ⟨s', e'⟩
  rw [Measure.bind_apply (measurableSet_singleton _) ch.jointKernel.aemeasurable,
    lintegral_fintype]
  have hterm : ∀ q : Fin 2 × Fin 2,
      ch.jointKernel q {(s', e')} * ν {q} =
        ENNReal.ofReal
          (stateVec ch.stationaryGoodProb q.1 *
            (if q.2 = 1 then ch.erasureProb q.1 else 1 - ch.erasureProb q.1) *
            ch.stepMatrix e' s' q.1) := fun q ↦ by
    rw [mul_comm, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      initJointPMF_apply_prod, jointKernel_apply_singleton,
      ← ENNReal.ofReal_mul (ch.initJoint_weight_nonneg
        (ch.stationaryGoodProb_nonneg hαβ) (ch.stationaryGoodProb_le_one hαβ) q)]
  have hsum_eq :
      (∑ q : Fin 2 × Fin 2, ch.jointKernel q {(s', e')} * ν {q}) =
        ∑ q : Fin 2 × Fin 2,
          ENNReal.ofReal
            (stateVec ch.stationaryGoodProb q.1 *
              (if q.2 = 1 then ch.erasureProb q.1 else 1 - ch.erasureProb q.1) *
              ch.stepMatrix e' s' q.1) :=
    Finset.sum_congr rfl fun q _ ↦ hterm q
  rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg (fun q _ ↦
    mul_nonneg (ch.initJoint_weight_nonneg (ch.stationaryGoodProb_nonneg hαβ)
      (ch.stationaryGoodProb_le_one hαβ) q) (ch.stepMatrix_nonneg e' s' q.1))]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), initJointPMF_apply]
  congr 1
  rw [Fintype.sum_prod_type]
  have hinner : ∀ s₀ : Fin 2,
      (∑ e₀ : Fin 2,
        stateVec ch.stationaryGoodProb s₀ *
          (if e₀ = 1 then ch.erasureProb s₀ else 1 - ch.erasureProb s₀) *
          ch.stepMatrix e' s' s₀) =
      ch.stepMatrix e' s' s₀ * stateVec ch.stationaryGoodProb s₀ := fun s₀ ↦ by
    simp [Fin.sum_univ_two]
    ring
  simp_rw [hinner, stepMatrix_apply, mul_assoc, ← Finset.mul_sum]
  have hstat := congrFun (ch.transMatrix_mulVec_stationaryVec hαβ) s'
  simp only [Matrix.mulVec, dotProduct, stationaryVec_def] at hstat
  rw [hstat]
  ring

/-- **Strict stationarity of the Gilbert–Elliott joint process**: shifting paths by any `m : ℕ`
preserves `ch.stationaryProcessLaw hαβ`. -/
theorem stationaryProcessLaw_map_shift (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (m : ℕ) :
    (ch.stationaryProcessLaw hαβ).map (fun ω k ↦ ω (k + m)) = ch.stationaryProcessLaw hαβ := by
  have hmp : MeasurePreserving (TauCeti.Probability.shift (Fin 2 × Fin 2))
      (ch.stationaryProcessLaw hαβ) (ch.stationaryProcessLaw hαβ) := by
    rw [stationaryProcessLaw_def, processLaw_def]
    exact (ch.jointKernel_invariant_stationaryInit hαβ).measurePreserving_shift_markovChainLaw
  have hm := (hmp.iterate m).map_eq
  have hshift : ((TauCeti.Probability.shift (Fin 2 × Fin 2))^[m]) =
      fun ω : ℕ → Fin 2 × Fin 2 ↦ fun k ↦ ω (k + m) := by
    funext ω k
    simp [TauCeti.Probability.shift_iterate_apply]
  rwa [hshift] at hm

/-- Finite-window erasure law on `Fin n → Fin 2`, obtained by pushing `ch.processLaw π hπ0 hπ1`
forward along the erasure coordinates $(E_1, \dots, E_n)$. -/
def erasureWindowMeasure (ch : GilbertElliottChannel) (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (n : ℕ) : MeasureTheory.Measure (Fin n → Fin 2) :=
  (ch.processLaw π hπ0 hπ1).map (fun ω (i : Fin n) ↦ (ω (i.val + 1)).2)

/-- Definitional unfolding of `erasureWindowMeasure`. -/
lemma erasureWindowMeasure_def (ch : GilbertElliottChannel) (π : ℝ) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1)
    (n : ℕ) :
    ch.erasureWindowMeasure π hπ0 hπ1 n =
      (ch.processLaw π hπ0 hπ1).map (fun ω (i : Fin n) ↦ (ω (i.val + 1)).2) := rfl

/-- `ch.erasureWindowMeasure π hπ0 hπ1 n` is a probability measure. -/
instance instIsProbabilityMeasureErasureWindowMeasure (ch : GilbertElliottChannel) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (ch.erasureWindowMeasure π hπ0 hπ1 n) := by
  rw [erasureWindowMeasure_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

/-- Stationary finite-window erasure law on `Fin n → Fin 2`. -/
def stationaryErasureWindowMeasure (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (n : ℕ) : MeasureTheory.Measure (Fin n → Fin 2) :=
  ch.erasureWindowMeasure ch.stationaryGoodProb
    (ch.stationaryGoodProb_nonneg hαβ) (ch.stationaryGoodProb_le_one hαβ) n

/-- Definitional unfolding of `stationaryErasureWindowMeasure`. -/
lemma stationaryErasureWindowMeasure_def (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (n : ℕ) :
    ch.stationaryErasureWindowMeasure hαβ n =
      ch.erasureWindowMeasure ch.stationaryGoodProb
        (ch.stationaryGoodProb_nonneg hαβ) (ch.stationaryGoodProb_le_one hαβ) n := rfl

/-- `ch.stationaryErasureWindowMeasure hαβ n` is a probability measure. -/
instance instIsProbabilityMeasureStationaryErasureWindowMeasure (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (ch.stationaryErasureWindowMeasure hαβ n) := by
  rw [stationaryErasureWindowMeasure_def]
  infer_instance

end GilbertElliottChannel

end ProcessAndWindows

/-! ### Matrix products, erasure pattern probabilities, and cylinder factorizations -/

section MatrixProductLaw

namespace GilbertElliottChannel

/-- Matrix product $\Psi_{e_{n-1}} \cdots \Psi_{e_0}$ along an erasure word `e : Fin n → Fin 2`,
defined by left fold `Fin.foldl n (fun acc i ↦ ch.stepMatrix (e i) * acc) 1`. -/
def stepProd (ch : GilbertElliottChannel) {n : ℕ} (e : Fin n → Fin 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Fin.foldl n (fun acc i ↦ ch.stepMatrix (e i) * acc) 1

/-- Definitional unfolding of `stepProd`. -/
lemma stepProd_def (ch : GilbertElliottChannel) {n : ℕ} (e : Fin n → Fin 2) :
    ch.stepProd e = Fin.foldl n (fun acc i ↦ ch.stepMatrix (e i) * acc) 1 := rfl

/-- Empty-word matrix product is the identity matrix. -/
@[simp, grind =]
theorem stepProd_zero (ch : GilbertElliottChannel) (e : Fin 0 → Fin 2) :
    ch.stepProd e = 1 := by
  simp [stepProd_def]

/-- Appending one erasure symbol `b` on the right left-multiplies `stepProd` by
`ch.stepMatrix b`. -/
theorem stepProd_snoc (ch : GilbertElliottChannel) {n : ℕ} (e : Fin n → Fin 2) (b : Fin 2) :
    ch.stepProd (Fin.snoc e b) = ch.stepMatrix b * ch.stepProd e := by
  rw [stepProd_def, Fin.foldl_succ_last]
  simp [stepProd_def]

/-- Decomposition of `ch.stepProd e` at the last coordinate `Fin.last n`. -/
theorem stepProd_succ_last (ch : GilbertElliottChannel) {n : ℕ} (e : Fin (n + 1) → Fin 2) :
    ch.stepProd e = ch.stepMatrix (e (Fin.last n)) * ch.stepProd (Fin.init e) := by
  simpa using ch.stepProd_snoc (Fin.init e) (e (Fin.last n))

private lemma foldl_mul_init {n : ℕ} (g : Fin n → Matrix (Fin 2) (Fin 2) ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Fin.foldl n (fun acc i ↦ g i * acc) M = Fin.foldl n (fun acc i ↦ g i * acc) 1 * M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, ih, mul_assoc]

/-- Prepending one erasure symbol `b` on the left right-multiplies `stepProd` by
`ch.stepMatrix b`. -/
theorem stepProd_cons (ch : GilbertElliottChannel) {n : ℕ} (b : Fin 2) (e : Fin n → Fin 2) :
    ch.stepProd (Fin.cons b e) = ch.stepProd e * ch.stepMatrix b := by
  rw [stepProd_def, Fin.foldl_succ]
  simp only [Fin.cons_zero, mul_one, Fin.cons_succ]
  exact foldl_mul_init (fun i ↦ ch.stepMatrix (e i)) (ch.stepMatrix b)

/-- Concatenation law: `ch.stepProd (Fin.append e₁ e₂) = ch.stepProd e₂ * ch.stepProd e₁`. -/
theorem stepProd_append (ch : GilbertElliottChannel) {m n : ℕ}
    (e₁ : Fin m → Fin 2) (e₂ : Fin n → Fin 2) :
    ch.stepProd (Fin.append e₁ e₂) = ch.stepProd e₂ * ch.stepProd e₁ := by
  induction n with
  | zero =>
    have happ : Fin.append e₁ e₂ = e₁ := by
      funext i
      cases i using Fin.addCases with
      | left j =>
        rw [Fin.append_left]
        rfl
      | right j => exact Fin.elim0 j
    rw [happ, ch.stepProd_zero e₂, one_mul]
  | succ n ih =>
    have happ : Fin.append e₁ e₂ =
        (Fin.snoc (Fin.append e₁ (Fin.init e₂)) (e₂ (Fin.last n)) : Fin (m + n + 1) → Fin 2) := by
      funext i
      cases i using Fin.addCases with
      | left j =>
        change (Fin.append e₁ e₂) (Fin.castAdd (n + 1) j) =
          (Fin.snoc (Fin.append e₁ (Fin.init e₂)) (e₂ (Fin.last n)) : Fin (m + n + 1) → Fin 2)
            (Fin.castAdd n j).castSucc
        rw [Fin.append_left, Fin.snoc_castSucc, Fin.append_left]
      | right j =>
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · change (Fin.append e₁ e₂) (Fin.natAdd m (Fin.last n)) =
            (Fin.snoc (Fin.append e₁ (Fin.init e₂)) (e₂ (Fin.last n)) : Fin (m + n + 1) → Fin 2)
              (Fin.last (m + n))
          rw [Fin.append_right, Fin.snoc_last]
        · change (Fin.append e₁ e₂) (Fin.natAdd m k.castSucc) =
            (Fin.snoc (Fin.append e₁ (Fin.init e₂)) (e₂ (Fin.last n)) : Fin (m + n + 1) → Fin 2)
              (Fin.natAdd m k).castSucc
          rw [Fin.append_right, Fin.snoc_castSucc, Fin.append_right, Fin.init_def]
    rw [happ, ch.stepProd_snoc, ih (Fin.init e₂), ch.stepProd_succ_last e₂, mul_assoc]

/-- Entrywise nonnegativity of `ch.stepProd e`. -/
theorem stepProd_nonneg (ch : GilbertElliottChannel) {n : ℕ} (e : Fin n → Fin 2)
    (s' s : Fin 2) : 0 ≤ ch.stepProd e s' s := by
  induction n generalizing s' s with
  | zero =>
    rw [stepProd_zero]
    fin_cases s' <;> fin_cases s <;> simp
  | succ n ih =>
    rw [stepProd_succ_last, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (ch.stepMatrix_nonneg (e (Fin.last n)) s' k) (ih (Fin.init e) k s)

/-- Summing `ch.stepProd e` over all length-`n` erasure words `e` yields `ch.transMatrix ^ n`. -/
theorem sum_stepProd_eq_transMatrix_pow (ch : GilbertElliottChannel) (n : ℕ) :
    ∑ e : Fin n → Fin 2, ch.stepProd e = ch.transMatrix ^ n := by
  induction n with
  | zero =>
    simp [pow_zero]
  | succ n ih =>
    have hsplit : ∑ e : Fin (n + 1) → Fin 2, ch.stepProd e =
        ∑ p : Fin 2 × (Fin n → Fin 2), ch.stepProd (Fin.snoc p.2 p.1 : Fin (n + 1) → Fin 2) := by
      refine (Fintype.sum_bijective
        (fun p : Fin 2 × (Fin n → Fin 2) ↦ (Fin.snoc p.2 p.1 : Fin (n + 1) → Fin 2))
        ⟨fun p q h ↦ ?_,
          fun (e : Fin (n + 1) → Fin 2) ↦ ⟨(e (Fin.last n), Fin.init e), Fin.snoc_init_self e⟩⟩
        (fun p ↦ ch.stepProd (Fin.snoc p.2 p.1 : Fin (n + 1) → Fin 2))
        (fun e ↦ ch.stepProd e)
        (fun _ ↦ rfl)).symm
      have hb : p.1 = q.1 := by
        simpa using congrFun h (Fin.last n)
      have he : p.2 = q.2 := funext fun i ↦ by
        simpa using congrFun h i.castSucc
      exact Prod.ext hb he
    rw [hsplit, Fintype.sum_prod_type]
    simp_rw [ch.stepProd_snoc, ← Finset.mul_sum, ih, ← Finset.sum_mul, Fin.sum_univ_two,
      ch.stepMatrix_zero_add_one, pow_succ']

/-- Matrix-product probability $\mathbf{1}^{\mathsf{T}} \Psi_{e_{n-1}} \cdots \Psi_{e_0}
[\pi, 1 - \pi]^{\mathsf{T}}$ of an erasure pattern `e : Fin n → Fin 2`. -/
def erasurePatternProb (ch : GilbertElliottChannel) (π : ℝ) {n : ℕ}
    (e : Fin n → Fin 2) : ℝ :=
  dotProduct ![1, 1] (ch.stepProd e *ᵥ stateVec π)

/-- Definitional unfolding of `erasurePatternProb`. -/
lemma erasurePatternProb_def (ch : GilbertElliottChannel) (π : ℝ) {n : ℕ}
    (e : Fin n → Fin 2) :
    ch.erasurePatternProb π e = dotProduct ![1, 1] (ch.stepProd e *ᵥ stateVec π) := rfl

/-- State-trajectory transition weight $\pi(s_0) \prod_{i=0}^{n-1} P(s_{i+1}, s_i)$. -/
def statePathWeight (ch : GilbertElliottChannel) (π : ℝ) {n : ℕ}
    (s : Fin (n + 1) → Fin 2) : ℝ :=
  stateVec π (s 0) * ∏ i : Fin n, ch.transMatrix (s i.succ) (s i.castSucc)

/-- Definitional unfolding of `statePathWeight`. -/
lemma statePathWeight_def (ch : GilbertElliottChannel) (π : ℝ) {n : ℕ}
    (s : Fin (n + 1) → Fin 2) :
    ch.statePathWeight π s =
      stateVec π (s 0) * ∏ i : Fin n, ch.transMatrix (s i.succ) (s i.castSucc) := rfl

/-- Conditional erasure-pattern weight $\prod_{i=0}^{n-1} \mathbb{P}(E_{i+1} = e_i \mid
S_{i+1} = s_{i+1})$ given a state trajectory `s : Fin (n + 1) → Fin 2`. -/
def erasureCondWeight (ch : GilbertElliottChannel) {n : ℕ}
    (s : Fin (n + 1) → Fin 2) (e : Fin n → Fin 2) : ℝ :=
  ∏ i : Fin n, (if e i = 1 then ch.erasureProb (s i.succ) else 1 - ch.erasureProb (s i.succ))

/-- Definitional unfolding of `erasureCondWeight`. -/
lemma erasureCondWeight_def (ch : GilbertElliottChannel) {n : ℕ}
    (s : Fin (n + 1) → Fin 2) (e : Fin n → Fin 2) :
    ch.erasureCondWeight s e =
      ∏ i : Fin n,
        (if e i = 1 then ch.erasureProb (s i.succ) else 1 - ch.erasureProb (s i.succ)) := rfl

private def stateErasurePath {n : ℕ} (s : Fin (n + 1) → Fin 2) (e : Fin n → Fin 2)
    (e₀ : Fin 2) : Fin (n + 1) → Fin 2 × Fin 2 :=
  Fin.cons (s 0, e₀) (fun i : Fin n ↦ (s i.succ, e i))

private lemma stateErasurePath_fst {n : ℕ} (s : Fin (n + 1) → Fin 2) (e : Fin n → Fin 2)
    (e₀ : Fin 2) (i : Fin (n + 1)) :
    (stateErasurePath s e e₀ i).1 = s i := by
  refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

private lemma stateErasurePath_succ_snd {n : ℕ} (s : Fin (n + 1) → Fin 2) (e : Fin n → Fin 2)
    (e₀ : Fin 2) (i : Fin n) :
    (stateErasurePath s e e₀ i.succ).2 = e i := rfl

private lemma stateErasurePath_inj {n : ℕ} (s : Fin (n + 1) → Fin 2) (e : Fin n → Fin 2) :
    Function.Injective (stateErasurePath s e) := by
  intro e₀ e₀' h
  have h0 := congrFun h 0
  exact (Prod.mk.inj h0).2

private lemma sum_initJoint_weight_fixed_state (ch : GilbertElliottChannel) (π : ℝ) (s₀ : Fin 2) :
    (∑ e₀ : Fin 2,
      stateVec π s₀ * (if e₀ = 1 then ch.erasureProb s₀ else 1 - ch.erasureProb s₀)) =
    stateVec π s₀ := by
  simp [Fin.sum_univ_two]
  ring

/-- **Factorized joint state–erasure cylinder probability**: under `ch.processLaw π hπ0 hπ1`,
the joint event $\{S_0 = s_0, \dots, S_n = s_n, E_1 = e_0, \dots, E_n = e_{n-1}\}$ has real
probability `ch.statePathWeight π s * ch.erasureCondWeight s e`. -/
theorem processLaw_real_state_erasure (ch : GilbertElliottChannel) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) {n : ℕ}
    (s : Fin (n + 1) → Fin 2) (e : Fin n → Fin 2) :
    (ch.processLaw π hπ0 hπ1).real
        {ω | (∀ i : Fin (n + 1), (ω i.val).1 = s i) ∧ (∀ i : Fin n, (ω (i.val + 1)).2 = e i)} =
      ch.statePathWeight π s * ch.erasureCondWeight s e := by
  let proj : (ℕ → Fin 2 × Fin 2) → (Fin (n + 1) → Fin 2 × Fin 2) := fun ω i ↦ ω i.val
  have hproj : Measurable proj := by fun_prop
  have hpre :
      {ω : ℕ → Fin 2 × Fin 2 |
        (∀ i : Fin (n + 1), (ω i.val).1 = s i) ∧ (∀ i : Fin n, (ω (i.val + 1)).2 = e i)} =
      proj ⁻¹' ((Finset.univ.image (stateErasurePath s e) : Finset _) : Set _) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, Set.mem_range, proj]
    refine ⟨fun ⟨hs, he⟩ ↦ ⟨(ω 0).2, ?_⟩, fun ⟨e₀, hω⟩ ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
    · funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact Prod.ext (hs 0).symm rfl
      · exact Prod.ext (hs j.succ).symm (he j).symm
    · have hi := congrFun hω i
      rw [← hi, stateErasurePath_fst]
    · have hi := congrFun hω i.succ
      exact (congrArg Prod.snd hi).symm
  have hmeas :
      ((ch.processLaw π hπ0 hπ1).map proj)
        ((Finset.univ.image (stateErasurePath s e) : Finset _) : Set _) =
      ∑ e₀ : Fin 2, ((ch.processLaw π hπ0 hπ1).map proj) {stateErasurePath s e e₀} := by
    rw [← MeasureTheory.sum_measure_singleton,
      Finset.sum_image (fun _ _ _ _ h ↦ stateErasurePath_inj s e h)]
  have hterm : ∀ e₀ : Fin 2,
      ((ch.processLaw π hπ0 hπ1).map proj) {stateErasurePath s e e₀} =
        ENNReal.ofReal
          (stateVec π (s 0) * (if e₀ = 1 then ch.erasureProb (s 0) else 1 - ch.erasureProb (s 0)) *
            ∏ i : Fin n, ch.stepMatrix (e i) (s i.succ) (s i.castSucc)) := fun e₀ ↦ by
    rw [processLaw_def, TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have h0 : stateErasurePath s e e₀ 0 = (s 0, e₀) := rfl
    rw [h0, initJointPMF_apply]
    have hprod : ∀ i : Fin n,
        ch.jointKernel (stateErasurePath s e e₀ i.castSucc) {stateErasurePath s e e₀ i.succ} =
          ENNReal.ofReal (ch.stepMatrix (e i) (s i.succ) (s i.castSucc)) := fun i ↦ by
      have hsucc : stateErasurePath s e e₀ i.succ = (s i.succ, e i) := rfl
      rw [hsucc, jointKernel_apply_singleton, stateErasurePath_fst]
    simp_rw [hprod]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
        ch.stepMatrix_nonneg (e i) (s i.succ) (s i.castSucc)),
      ← ENNReal.ofReal_mul (ch.initJoint_weight_nonneg hπ0 hπ1 (s 0, e₀))]
  rw [Measure.real, hpre, ← Measure.map_apply hproj (Finset.measurableSet _), hmeas]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e₀ _ ↦
    mul_nonneg (ch.initJoint_weight_nonneg hπ0 hπ1 (s 0, e₀))
      (Finset.prod_nonneg fun i _ ↦ ch.stepMatrix_nonneg (e i) (s i.succ) (s i.castSucc)))]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun e₀ _ ↦
    mul_nonneg (ch.initJoint_weight_nonneg hπ0 hπ1 (s 0, e₀))
      (Finset.prod_nonneg fun i _ ↦ ch.stepMatrix_nonneg (e i) (s i.succ) (s i.castSucc)))]
  rw [← Finset.sum_mul, ch.sum_initJoint_weight_fixed_state π (s 0), statePathWeight_def,
    erasureCondWeight_def, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [stepMatrix_apply]
  ring

private def endpointPathWeight (ch : GilbertElliottChannel) (π : ℝ) {n : ℕ}
    (e : Fin n → Fin 2) (s_last : Fin 2) : ℝ :=
  ∑ s : Fin (n + 1) → Fin 2,
    if s (Fin.last n) = s_last then ch.statePathWeight π s * ch.erasureCondWeight s e else 0

private lemma endpointPathWeight_eq_stepProd_mulVec (ch : GilbertElliottChannel) (π : ℝ) :
    ∀ {n : ℕ} (e : Fin n → Fin 2) (s_last : Fin 2),
      ch.endpointPathWeight π e s_last = (ch.stepProd e *ᵥ stateVec π) s_last
  | 0, e, s_last => by
    simp only [endpointPathWeight, statePathWeight_def, erasureCondWeight_def, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one, Fin.last_zero, stepProd_zero, Matrix.one_mulVec]
    rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ s_last)]
    · simp
    · intro s _ hs
      have hs0 : s 0 ≠ s_last := fun h ↦ hs (funext fun i ↦ by rw [Fin.fin_one_eq_zero i, h])
      simp [hs0]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | n + 1, e, s_last => by
    have hsplit :
        ch.endpointPathWeight π e s_last =
          ∑ p : (Fin (n + 1) → Fin 2) × Fin 2,
            if p.2 = s_last then
              ch.statePathWeight π (Fin.snoc p.1 p.2 : Fin (n + 2) → Fin 2) *
                ch.erasureCondWeight (Fin.snoc p.1 p.2 : Fin (n + 2) → Fin 2) e
            else 0 := by
      rw [endpointPathWeight]
      refine (Fintype.sum_bijective
        (fun p : (Fin (n + 1) → Fin 2) × Fin 2 ↦ (Fin.snoc p.1 p.2 : Fin (n + 2) → Fin 2))
        ⟨fun p q h ↦ ?_,
          fun s ↦ ⟨(Fin.init s, s (Fin.last (n + 1))), Fin.snoc_init_self s⟩⟩
        (fun p ↦ if p.2 = s_last then
          ch.statePathWeight π (Fin.snoc p.1 p.2 : Fin (n + 2) → Fin 2) *
            ch.erasureCondWeight (Fin.snoc p.1 p.2 : Fin (n + 2) → Fin 2) e else 0)
        (fun s ↦ if s (Fin.last (n + 1)) = s_last then
          ch.statePathWeight π s * ch.erasureCondWeight s e else 0)
        (fun p ↦ by simp)).symm
      have hb : p.2 = q.2 := by simpa using congrFun h (Fin.last (n + 1))
      have hs : p.1 = q.1 := funext fun i ↦ by
        simpa using congrFun h i.castSucc
      exact Prod.ext hs hb
    rw [hsplit, Fintype.sum_prod_type]
    have hinner : ∀ s' : Fin (n + 1) → Fin 2,
        (∑ b : Fin 2,
          if b = s_last then
            ch.statePathWeight π (Fin.snoc s' b : Fin (n + 2) → Fin 2) *
              ch.erasureCondWeight (Fin.snoc s' b : Fin (n + 2) → Fin 2) e
          else 0) =
        ch.stepMatrix (e (Fin.last n)) s_last (s' (Fin.last n)) *
          (ch.statePathWeight π s' * ch.erasureCondWeight s' (Fin.init e)) := fun s' ↦ by
      rw [Finset.sum_ite_eq' Finset.univ s_last]
      have h0 : (Fin.snoc s' s_last : Fin (n + 2) → Fin 2) 0 = s' 0 := by
        change (Fin.snoc s' s_last : Fin (n + 2) → Fin 2) (0 : Fin (n + 1)).castSucc = s' 0
        exact Fin.snoc_castSucc _ _ _
      simp only [Finset.mem_univ, ↓reduceIte, statePathWeight_def, erasureCondWeight_def,
        Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, h0,
        Fin.succ_last, Fin.succ_castSucc, Fin.init_def, stepMatrix_apply]
      ring
    simp_rw [hinner]
    have hgroup :
        (∑ s' : Fin (n + 1) → Fin 2,
          ch.stepMatrix (e (Fin.last n)) s_last (s' (Fin.last n)) *
            (ch.statePathWeight π s' * ch.erasureCondWeight s' (Fin.init e))) =
        ∑ k : Fin 2,
          ch.stepMatrix (e (Fin.last n)) s_last k * ch.endpointPathWeight π (Fin.init e) k := by
      simp only [endpointPathWeight, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.sum_ite_eq Finset.univ (s' (Fin.last n))]
      simp
    rw [hgroup, stepProd_succ_last, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ch.endpointPathWeight_eq_stepProd_mulVec π (Fin.init e) k]
    simp [Matrix.mulVec, dotProduct]

/-- **Matrix-product erasure pattern probability**: the probability of observing the length-`n`
erasure pattern `e : Fin n → Fin 2` under `ch.erasureWindowMeasure π hπ0 hπ1 n` equals
`ch.erasurePatternProb π e = ![1, 1] ⬝ᵥ (ch.stepProd e *ᵥ stateVec π)`. -/
theorem erasureWindowMeasure_singleton_toReal (ch : GilbertElliottChannel) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) {n : ℕ} (e : Fin n → Fin 2) :
    ((ch.erasureWindowMeasure π hπ0 hπ1 n) {e}).toReal = ch.erasurePatternProb π e := by
  let stateProj : (ℕ → Fin 2 × Fin 2) → (Fin (n + 1) → Fin 2) := fun ω i ↦ (ω i.val).1
  let erasProj : (ℕ → Fin 2 × Fin 2) → (Fin n → Fin 2) := fun ω i ↦ (ω (i.val + 1)).2
  have hpre : erasProj ⁻¹' {e} =
      ⋃ s : Fin (n + 1) → Fin 2,
        {ω | (∀ i : Fin (n + 1), (ω i.val).1 = s i) ∧ (∀ i : Fin n, (ω (i.val + 1)).2 = e i)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      funext_iff, erasProj]
    exact ⟨fun he ↦ ⟨fun i ↦ (ω i.val).1, fun _ ↦ rfl, he⟩, fun ⟨_, _, he⟩ ↦ he⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun s : Fin (n + 1) → Fin 2 ↦
      {ω : ℕ → Fin 2 × Fin 2 |
        (∀ i : Fin (n + 1), (ω i.val).1 = s i) ∧ (∀ i : Fin n, (ω (i.val + 1)).2 = e i)}) := by
    intro s₁ s₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro ω ⟨h₁, _⟩ ⟨h₂, _⟩
    exact hne (funext fun i ↦ (h₁ i).symm.trans (h₂ i))
  have hm : ∀ s : Fin (n + 1) → Fin 2, MeasurableSet
      {ω : ℕ → Fin 2 × Fin 2 |
        (∀ i : Fin (n + 1), (ω i.val).1 = s i) ∧ (∀ i : Fin n, (ω (i.val + 1)).2 = e i)} := by
    intro s
    have hset :
        {ω : ℕ → Fin 2 × Fin 2 |
          (∀ i : Fin (n + 1), (ω i.val).1 = s i) ∧ (∀ i : Fin n, (ω (i.val + 1)).2 = e i)} =
        (⋂ i : Fin (n + 1), (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω i.val).1) ⁻¹' {s i}) ∩
          (⋂ i : Fin n, (fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω (i.val + 1)).2) ⁻¹' {e i}) := by
      ext ω
      simp [Set.mem_iInter]
    rw [hset]
    refine MeasurableSet.inter ?_ ?_
    · exact MeasurableSet.iInter fun i ↦
        (by fun_prop : Measurable fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω i.val).1)
          (measurableSet_singleton (s i))
    · exact MeasurableSet.iInter fun i ↦
        (by fun_prop : Measurable fun ω : ℕ → Fin 2 × Fin 2 ↦ (ω (i.val + 1)).2)
          (measurableSet_singleton (e i))
  rw [erasureWindowMeasure_def, Measure.map_apply (by fun_prop) (measurableSet_singleton e),
    hpre, measure_iUnion hdisj hm, tsum_fintype,
    ENNReal.toReal_sum (fun s _ ↦ measure_ne_top _ _)]
  have hsum :
      (∑ s : Fin (n + 1) → Fin 2,
        ((ch.processLaw π hπ0 hπ1)
          {ω | (∀ i : Fin (n + 1), (ω i.val).1 = s i) ∧
            (∀ i : Fin n, (ω (i.val + 1)).2 = e i)}).toReal) =
      ∑ s_last : Fin 2, ch.endpointPathWeight π e s_last := by
    change (∑ s : Fin (n + 1) → Fin 2,
      (ch.processLaw π hπ0 hπ1).real
        {ω | (∀ i : Fin (n + 1), (ω i.val).1 = s i) ∧
          (∀ i : Fin n, (ω (i.val + 1)).2 = e i)}) =
      ∑ s_last : Fin 2, ch.endpointPathWeight π e s_last
    simp_rw [ch.processLaw_real_state_erasure π hπ0 hπ1, endpointPathWeight]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ (s (Fin.last n))]
    simp
  rw [hsum]
  simp_rw [ch.endpointPathWeight_eq_stepProd_mulVec π e]
  simp [erasurePatternProb_def, dotProduct, Fin.sum_univ_two]

/-- Event probability under `ch.erasureWindowMeasure π hπ0 hπ1 n` expressed as a sum of
`erasurePatternProb` over `Fin n → Fin 2`. -/
theorem erasureWindowMeasure_real_eq_sum (ch : GilbertElliottChannel) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) {n : ℕ} (S : Set (Fin n → Fin 2)) :
    (ch.erasureWindowMeasure π hπ0 hπ1 n).real S =
      ∑ e : Fin n → Fin 2, S.indicator (ch.erasurePatternProb π) e := by
  classical
  have hS : S = ((S.toFinset : Finset (Fin n → Fin 2)) : Set (Fin n → Fin 2)) := by simp
  rw [Measure.real, hS, ← MeasureTheory.sum_measure_singleton,
    ENNReal.toReal_sum (fun e _ ↦ measure_ne_top _ _)]
  have hsum :
      (∑ e ∈ S.toFinset, ((ch.erasureWindowMeasure π hπ0 hπ1 n) {e}).toReal) =
      ∑ e : Fin n → Fin 2,
        (if e ∈ S then ch.erasurePatternProb π e else 0) := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun e : Fin n → Fin 2 ↦ e ∈ S) = S.toFinset := by
      ext e
      simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    exact ch.erasureWindowMeasure_singleton_toReal π hπ0 hπ1 e
  rw [hsum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e ∈ S <;> simp [he]

/-- Event probability under `ch.erasureWindowMeasure π hπ0 hπ1 n` for a `Finset` of patterns. -/
theorem erasureWindowMeasure_real_finset (ch : GilbertElliottChannel) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) {n : ℕ} (S : Finset (Fin n → Fin 2)) :
    (ch.erasureWindowMeasure π hπ0 hπ1 n).real (S : Set (Fin n → Fin 2)) =
      ∑ e ∈ S, ch.erasurePatternProb π e := by
  rw [ch.erasureWindowMeasure_real_eq_sum π hπ0 hπ1 (S : Set (Fin n → Fin 2)),
    Finset.sum_indicator_subset (ch.erasurePatternProb π) (Finset.subset_univ S)]

/-- **Prefix marginal consistency**: projecting `ch.erasureWindowMeasure π hπ0 hπ1 (m + n)` onto
the first `m` coordinates recovers `ch.erasureWindowMeasure π hπ0 hπ1 m`. -/
theorem erasureWindowMeasure_map_castAdd (ch : GilbertElliottChannel) (π : ℝ)
    (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (m n : ℕ) :
    (ch.erasureWindowMeasure π hπ0 hπ1 (m + n)).map
        (fun e (i : Fin m) ↦ e (Fin.castAdd n i)) =
      ch.erasureWindowMeasure π hπ0 hπ1 m := by
  rw [erasureWindowMeasure_def, erasureWindowMeasure_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- **Contiguous-slice stationarity of erasure windows**: projecting `m` coordinates starting at
offset `s` (`s + m ≤ n`) from `ch.stationaryErasureWindowMeasure hαβ n` yields
`ch.stationaryErasureWindowMeasure hαβ m`. -/
theorem stationaryErasureWindowMeasure_map_slice (ch : GilbertElliottChannel)
    (hαβ : 0 < ch.alpha + ch.beta) {n s m : ℕ} (hsm : s + m ≤ n) :
    (ch.stationaryErasureWindowMeasure hαβ n).map
        (fun e (i : Fin m) ↦
          e ⟨s + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt s) hsm⟩) =
      ch.stationaryErasureWindowMeasure hαβ m := by
  have hstat := ch.stationaryProcessLaw_map_shift hαβ s
  rw [stationaryProcessLaw_def] at hstat
  rw [stationaryErasureWindowMeasure_def, stationaryErasureWindowMeasure_def,
    erasureWindowMeasure_def, erasureWindowMeasure_def,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp :
      ((fun (e : Fin n → Fin 2) (i : Fin m) ↦
          e ⟨s + i.val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt s) hsm⟩) ∘
          fun (ω : ℕ → Fin 2 × Fin 2) (j : Fin n) ↦ (ω (j.val + 1)).2) =
        (fun (ω : ℕ → Fin 2 × Fin 2) (i : Fin m) ↦ (ω (i.val + 1)).2) ∘
          (fun (ω : ℕ → Fin 2 × Fin 2) (k : ℕ) ↦ ω (k + s)) := by
    funext ω i
    simp only [Function.comp_apply]
    congr 2
    omega
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hstat]

end GilbertElliottChannel

end MatrixProductLaw

/-! ### Concrete non-vacuity witness -/

section ConcreteWitness

/-- Concrete non-degenerate Gilbert–Elliott channel with $\alpha = 1/4$, $\beta = 1/2$,
$\varepsilon_0 = 1/10$, and $\varepsilon_1 = 4/5$. -/
def exampleGilbertElliottChannel : GilbertElliottChannel where
  alpha := 1 / 4
  beta := 1 / 2
  eps0 := 1 / 10
  eps1 := 4 / 5
  alpha_nonneg := by norm_num
  alpha_le_one := by norm_num
  beta_nonneg := by norm_num
  beta_le_one := by norm_num
  eps0_nonneg := by norm_num
  eps0_le_one := by norm_num
  eps1_nonneg := by norm_num
  eps1_le_one := by norm_num

/-- Strict positivity of $\alpha + \beta = 3/4$ for `exampleGilbertElliottChannel`. -/
theorem exampleGilbertElliottChannel_alpha_add_beta_pos :
    0 < exampleGilbertElliottChannel.alpha + exampleGilbertElliottChannel.beta := by
  dsimp [exampleGilbertElliottChannel]
  norm_num

/-- Stationary good-state probability $\pi_0 = 2/3$ for `exampleGilbertElliottChannel`. -/
theorem exampleGilbertElliottChannel_stationaryGoodProb :
    exampleGilbertElliottChannel.stationaryGoodProb = 2 / 3 := by
  dsimp [GilbertElliottChannel.stationaryGoodProb, exampleGilbertElliottChannel]
  norm_num

/-- Stationary single-step erasure probability equals $(2/3)(1/10) + (1/3)(4/5) = 1/3$. -/
theorem exampleGilbertElliottChannel_erasurePatternProb_single :
    exampleGilbertElliottChannel.erasurePatternProb
        exampleGilbertElliottChannel.stationaryGoodProb ![1] = 1 / 3 := by
  simp only [GilbertElliottChannel.erasurePatternProb_def, GilbertElliottChannel.stepProd_def,
    Fin.foldl_succ_last, Fin.foldl_zero, Fin.last_zero, Matrix.cons_val_zero,
    GilbertElliottChannel.stepMatrix_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.mul_apply, GilbertElliottChannel.erasureMatrix_zero_zero,
    GilbertElliottChannel.erasureMatrix_zero_one, GilbertElliottChannel.erasureMatrix_one_zero,
    GilbertElliottChannel.erasureMatrix_one_one, GilbertElliottChannel.transMatrix_zero_zero,
    GilbertElliottChannel.transMatrix_zero_one, GilbertElliottChannel.transMatrix_one_zero,
    GilbertElliottChannel.transMatrix_one_one, GilbertElliottChannel.stationaryGoodProb_def,
    stateVec_def, Matrix.cons_val_one, exampleGilbertElliottChannel]
  norm_num

/-- Stationary double-erasure burst probability equals $83/600 > (1/3)^2 = 1/9$. -/
theorem exampleGilbertElliottChannel_erasurePatternProb_double :
    exampleGilbertElliottChannel.erasurePatternProb
        exampleGilbertElliottChannel.stationaryGoodProb ![1, 1] = 83 / 600 := by
  have he1 : (![1, 1] : Fin 2 → Fin 2) (Fin.last 1) = 1 := rfl
  have he0 : Fin.init (![1, 1] : Fin 2 → Fin 2) (Fin.last 0) = 1 := rfl
  rw [GilbertElliottChannel.erasurePatternProb_def, GilbertElliottChannel.stepProd_succ_last,
    GilbertElliottChannel.stepProd_succ_last, GilbertElliottChannel.stepProd_zero, he1, he0]
  simp only [mul_one, GilbertElliottChannel.stepMatrix_one, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.mul_apply, GilbertElliottChannel.erasureMatrix_zero_zero,
    GilbertElliottChannel.erasureMatrix_zero_one, GilbertElliottChannel.erasureMatrix_one_zero,
    GilbertElliottChannel.erasureMatrix_one_one, GilbertElliottChannel.transMatrix_zero_zero,
    GilbertElliottChannel.transMatrix_zero_one, GilbertElliottChannel.transMatrix_one_zero,
    GilbertElliottChannel.transMatrix_one_one, GilbertElliottChannel.stationaryGoodProb_def,
    stateVec_def, Matrix.cons_val_zero, Matrix.cons_val_one, exampleGilbertElliottChannel]
  norm_num

end ConcreteWitness

end InformationTheory
