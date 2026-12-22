module

public import PaperLib.Probability.MonteCarlo.Leapfrog.Hamiltonian

/-!
# Momentum Flip and Störmer–Verlet Leapfrog Integrator

Momentum negation `ProbabilityTheory.momentumFlip`, momentum kicks `ProbabilityTheory.momentumKick`,
position drifts `ProbabilityTheory.positionDrift`, single-step and $L$-step Störmer–Verlet leapfrog
maps `ProbabilityTheory.leapfrogStep` and `ProbabilityTheory.leapfrogTrajectory`, the
momentum-flipped involution `ProbabilityTheory.flippedLeapfrog`, time-reversal conjugation, bundled
measurable equivalences, and Lebesgue volume preservation on Euclidean phase space.

## Main declarations

* `ProbabilityTheory.momentumFlip`, `ProbabilityTheory.momentumKick`,
  `ProbabilityTheory.positionDrift`, `ProbabilityTheory.leapfrogStep`,
  `ProbabilityTheory.leapfrogTrajectory`, `ProbabilityTheory.flippedLeapfrog`,
  `ProbabilityTheory.separableHamiltonian_momentumFlip`,
  `ProbabilityTheory.flippedLeapfrog_involutive`.
* `ProbabilityTheory.momentumFlipMeasurableEquiv`, `ProbabilityTheory.positionDriftMeasurableEquiv`,
  `ProbabilityTheory.momentumKickMeasurableEquiv`, `ProbabilityTheory.leapfrogStepMeasurableEquiv`,
  `ProbabilityTheory.leapfrogTrajectoryMeasurableEquiv`,
  `ProbabilityTheory.flippedLeapfrogMeasurableEquiv`.
* `ProbabilityTheory.measurePreserving_momentumFlip`,
  `ProbabilityTheory.measurePreserving_positionDrift`,
  `ProbabilityTheory.measurePreserving_momentumKick`,
  `ProbabilityTheory.measurePreserving_leapfrogStep`,
  `ProbabilityTheory.measurePreserving_leapfrogTrajectory`,
  `ProbabilityTheory.measurePreserving_flippedLeapfrog`.

## References

* Geoffrey McGregor, Andy T. S. Wan, *Improving sampling efficacy on high dimensional
  distributions with thin high density regions using Conservative Hamiltonian Monte Carlo*,
  arXiv:2206.06901 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

section MomentumFlipAndKick

/-- Momentum flip $R(\theta, p) = (\theta, -p)$ on $E \times E$. -/
def momentumFlip {E : Type*} [Neg E] (z : E × E) : E × E := (z.1, -z.2)

/-- Definitional unfolding of `ProbabilityTheory.momentumFlip`. -/
theorem momentumFlip_def {E : Type*} [Neg E] (z : E × E) : momentumFlip z = (z.1, -z.2) := rfl

/-- The position coordinate is invariant under `ProbabilityTheory.momentumFlip`. -/
@[simp, grind =]
theorem momentumFlip_fst {E : Type*} [Neg E] (z : E × E) : (momentumFlip z).1 = z.1 := rfl

/-- `ProbabilityTheory.momentumFlip` negates the momentum coordinate. -/
@[simp, grind =]
theorem momentumFlip_snd {E : Type*} [Neg E] (z : E × E) : (momentumFlip z).2 = -z.2 := rfl

/-- Tuple-form evaluation of `ProbabilityTheory.momentumFlip`. -/
@[simp, grind =]
theorem momentumFlip_mk {E : Type*} [Neg E] (θ p : E) : momentumFlip (θ, p) = (θ, -p) := rfl

/-- `ProbabilityTheory.momentumFlip` is an involution whenever negation is involutive. -/
theorem momentumFlip_involutive {E : Type*} [InvolutiveNeg E] :
    Function.Involutive (momentumFlip : E × E → E × E) := fun ⟨_, p⟩ ↦ Prod.ext rfl (neg_neg p)

/-- Applying `ProbabilityTheory.momentumFlip` twice returns the original phase-space point. -/
@[simp, grind =]
theorem momentumFlip_momentumFlip {E : Type*} [InvolutiveNeg E] (z : E × E) :
    momentumFlip (momentumFlip z) = z := momentumFlip_involutive z

/-- Function-level involution identity $R \circ R = \mathrm{id}$ for
`ProbabilityTheory.momentumFlip`. -/
@[simp]
theorem momentumFlip_comp_momentumFlip {E : Type*} [InvolutiveNeg E] :
    (momentumFlip : E × E → E × E) ∘ momentumFlip = id := funext momentumFlip_involutive

/-- Momentum kick $K_\tau(\theta, p) = (\theta, p - \tau \cdot g(\theta))$ on $E \times E$. -/
def momentumKick {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (τ : ℝ) (z : E × E) : E × E := (z.1, z.2 - τ • g z.1)

/-- Definitional unfolding of `ProbabilityTheory.momentumKick`. -/
theorem momentumKick_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (τ : ℝ) (z : E × E) : momentumKick g τ z = (z.1, z.2 - τ • g z.1) := rfl

/-- The position coordinate is invariant under `ProbabilityTheory.momentumKick`. -/
@[simp, grind =]
theorem momentumKick_fst {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (τ : ℝ) (z : E × E) : (momentumKick g τ z).1 = z.1 := rfl

/-- Momentum coordinate of `ProbabilityTheory.momentumKick`: $p \mapsto p - \tau \cdot g(\theta)$.
-/
@[simp, grind =]
theorem momentumKick_snd {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (τ : ℝ) (z : E × E) : (momentumKick g τ z).2 = z.2 - τ • g z.1 := rfl

/-- Tuple-form evaluation of `ProbabilityTheory.momentumKick`. -/
@[simp, grind =]
theorem momentumKick_mk {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (τ : ℝ) (θ p : E) : momentumKick g τ (θ, p) = (θ, p - τ • g θ) := rfl

/-- A zero-step momentum kick is the identity map on $E \times E$. -/
@[simp, grind =]
theorem momentumKick_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (g : E → E) (z : E × E) :
    momentumKick g 0 z = z := by cases z; simp [momentumKick]

/-- Opposite-step inversion $K_{-\tau} \circ K_\tau = \mathrm{id}$. -/
theorem momentumKick_neg_comp_momentumKick {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (τ : ℝ) : momentumKick g (-τ) ∘ momentumKick g τ = id := by
  ext ⟨θ, p⟩ <;> simp [momentumKick, neg_smul, sub_neg_eq_add]

/-- Pointwise opposite-step inversion $K_{-\tau}(K_\tau(z)) = z$ for
`ProbabilityTheory.momentumKick`. -/
@[simp, grind =]
theorem momentumKick_neg_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (τ : ℝ) (z : E × E) :
    momentumKick g (-τ) (momentumKick g τ z) = z :=
  congrFun (momentumKick_neg_comp_momentumKick g τ) z

/-- Time-reversal conjugation $R \circ K_\tau \circ R = K_{-\tau}$. -/
theorem momentumFlip_comp_momentumKick_comp_momentumFlip {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : E → E) (τ : ℝ) :
    momentumFlip ∘ momentumKick g τ ∘ momentumFlip = momentumKick g (-τ) := by
  ext ⟨θ, p⟩
  · rfl
  · simp only [Function.comp_apply, momentumFlip, momentumKick, neg_smul]; abel

end MomentumFlipAndKick

section EuclideanLeapfrog

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Momentum negation preserves the separable Hamiltonian: $H_{M, U}(R(z)) = H_{M, U}(z)$. -/
@[simp, grind =]
theorem separableHamiltonian_momentumFlip (M : Matrix ι ι ℝ) (U : EuclideanSpace ℝ ι → ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    separableHamiltonian M U (momentumFlip z) = separableHamiltonian M U z := by
  simp [separableHamiltonian_def, momentumFlip_def]

/-- Position drift $D_\delta(\theta, p) = (\theta + \delta M^{-1} p, p)$ on Euclidean phase space.
-/
noncomputable def positionDrift (M : Matrix ι ι ℝ) (δ : ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := (z.1 + δ • M⁻¹.toEuclideanLin z.2, z.2)

/-- Definitional unfolding of `ProbabilityTheory.positionDrift`. -/
theorem positionDrift_def (M : Matrix ι ι ℝ) (δ : ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    positionDrift M δ z = (z.1 + δ • M⁻¹.toEuclideanLin z.2, z.2) := rfl

/-- Position coordinate of `ProbabilityTheory.positionDrift`:
$\theta \mapsto \theta + \delta M^{-1} p$. -/
@[simp, grind =]
theorem positionDrift_fst (M : Matrix ι ι ℝ) (δ : ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (positionDrift M δ z).1 = z.1 + δ • M⁻¹.toEuclideanLin z.2 := rfl

/-- The momentum coordinate is invariant under `ProbabilityTheory.positionDrift`. -/
@[simp, grind =]
theorem positionDrift_snd (M : Matrix ι ι ℝ) (δ : ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) : (positionDrift M δ z).2 = z.2 := rfl

/-- Tuple-form evaluation of `ProbabilityTheory.positionDrift`. -/
@[simp, grind =]
theorem positionDrift_mk (M : Matrix ι ι ℝ) (δ : ℝ) (θ p : EuclideanSpace ℝ ι) :
    positionDrift M δ (θ, p) = (θ + δ • M⁻¹.toEuclideanLin p, p) := rfl

/-- A zero-step position drift is the identity map on Euclidean phase space. -/
@[simp, grind =]
theorem positionDrift_zero (M : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    positionDrift M 0 z = z := by cases z; simp [positionDrift]

/-- Opposite-step inversion $D_{-\delta} \circ D_\delta = \mathrm{id}$. -/
theorem positionDrift_neg_comp_positionDrift (M : Matrix ι ι ℝ) (δ : ℝ) :
    positionDrift M (-δ) ∘ positionDrift M δ = id := by
  ext ⟨θ, p⟩ <;> simp [positionDrift, neg_smul]

/-- Pointwise opposite-step inversion $D_{-\delta}(D_\delta(z)) = z$ for
`ProbabilityTheory.positionDrift`. -/
@[simp, grind =]
theorem positionDrift_neg_apply (M : Matrix ι ι ℝ) (δ : ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    positionDrift M (-δ) (positionDrift M δ z) = z :=
  congrFun (positionDrift_neg_comp_positionDrift M δ) z

/-- Time-reversal conjugation $R \circ D_\delta \circ R = D_{-\delta}$. -/
theorem momentumFlip_comp_positionDrift_comp_momentumFlip (M : Matrix ι ι ℝ) (δ : ℝ) :
    momentumFlip ∘ positionDrift M δ ∘ momentumFlip = positionDrift M (-δ) := by
  ext ⟨θ, p⟩ <;> simp [momentumFlip, positionDrift, neg_smul]

/-- Single-step Störmer–Verlet leapfrog map
$\Phi_{\delta, 1} = K_{\delta / 2} \circ D_\delta \circ K_{\delta / 2}$. -/
noncomputable def leapfrogStep (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  momentumKick g (δ / 2) ∘ positionDrift M δ ∘ momentumKick g (δ / 2)

/-- Definitional unfolding of `ProbabilityTheory.leapfrogStep`. -/
theorem leapfrogStep_def (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) :
    leapfrogStep M g δ = momentumKick g (δ / 2) ∘ positionDrift M δ ∘ momentumKick g (δ / 2) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.leapfrogStep` as a kick-drift-kick composition. -/
theorem leapfrogStep_apply (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    leapfrogStep M g δ z =
      momentumKick g (δ / 2) (positionDrift M δ (momentumKick g (δ / 2) z)) := rfl

/-- Position coordinate of a single Störmer–Verlet leapfrog step:
$\theta' = \theta + \delta M^{-1}(p - \frac{\delta}{2} g(\theta))$. -/
@[simp, grind =]
theorem leapfrogStep_fst (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (leapfrogStep M g δ z).1 = z.1 + δ • M⁻¹.toEuclideanLin (z.2 - (δ / 2) • g z.1) := rfl

/-- Momentum coordinate of a single Störmer–Verlet leapfrog step:
$p' = p - \frac{\delta}{2} g(\theta) - \frac{\delta}{2} g(\theta')$. -/
@[simp, grind =]
theorem leapfrogStep_snd (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (leapfrogStep M g δ z).2 =
      z.2 - (δ / 2) • g z.1 -
        (δ / 2) • g (z.1 + δ • M⁻¹.toEuclideanLin (z.2 - (δ / 2) • g z.1)) := rfl

/-- Tuple-form position coordinate of `ProbabilityTheory.leapfrogStep`. -/
theorem leapfrogStep_mk_fst (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (θ p : EuclideanSpace ℝ ι) :
    (leapfrogStep M g δ (θ, p)).1 = θ + δ • M⁻¹.toEuclideanLin (p - (δ / 2) • g θ) := rfl

/-- Tuple-form momentum coordinate of `ProbabilityTheory.leapfrogStep`. -/
theorem leapfrogStep_mk_snd (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (θ p : EuclideanSpace ℝ ι) :
    (leapfrogStep M g δ (θ, p)).2 =
      p - (δ / 2) • g θ - (δ / 2) • g (leapfrogStep M g δ (θ, p)).1 := rfl

/-- A zero-step leapfrog update is the identity map on Euclidean phase space. -/
@[simp]
theorem leapfrogStep_zero (M : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    leapfrogStep M g 0 z = z := by cases z; simp [leapfrogStep]

/-- Single-step opposite-step inversion $\Phi_{-\delta, 1} \circ \Phi_{\delta, 1} = \mathrm{id}$. -/
theorem leapfrogStep_neg_comp_leapfrogStep (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) :
    leapfrogStep M g (-δ) ∘ leapfrogStep M g δ = id := by
  have hd : (-δ) / 2 = -(δ / 2) := by ring
  ext z : 1
  simp only [leapfrogStep_def, Function.comp_apply, hd, momentumKick_neg_apply,
    positionDrift_neg_apply, id_eq]

/-- Pointwise opposite-step inversion $\Phi_{-\delta, 1}(\Phi_{\delta, 1}(z)) = z$ for
`ProbabilityTheory.leapfrogStep`. -/
@[simp, grind =]
theorem leapfrogStep_neg_apply (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    leapfrogStep M g (-δ) (leapfrogStep M g δ z) = z :=
  congrFun (leapfrogStep_neg_comp_leapfrogStep M g δ) z

/-- Single-step time-reversal symmetry $R \circ \Phi_{\delta, 1} \circ R = \Phi_{-\delta, 1}$. -/
theorem momentumFlip_comp_leapfrogStep_comp_momentumFlip (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) :
    momentumFlip ∘ leapfrogStep M g δ ∘ momentumFlip = leapfrogStep M g (-δ) := by
  have hd : (-δ) / 2 = -(δ / 2) := by ring
  have hK : ∀ w, momentumFlip (momentumKick g (δ / 2) w) =
      momentumKick g (-(δ / 2)) (momentumFlip w) := fun w ↦ by
    simpa [Function.comp_apply] using
      congrFun (momentumFlip_comp_momentumKick_comp_momentumFlip g (δ / 2)) (momentumFlip w)
  have hD : ∀ w, momentumFlip (positionDrift M δ w) =
      positionDrift M (-δ) (momentumFlip w) := fun w ↦ by
    simpa [Function.comp_apply] using
      congrFun (momentumFlip_comp_positionDrift_comp_momentumFlip M δ) (momentumFlip w)
  ext z : 1
  simp only [leapfrogStep_def, Function.comp_apply, hd]
  rw [hK, hD, hK, momentumFlip_momentumFlip]

/-- $L$-step Störmer–Verlet leapfrog trajectory $\Phi_{\delta, L} = (\Phi_{\delta, 1})^{\circ L}$.
-/
noncomputable def leapfrogTrajectory (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  (leapfrogStep M g δ)^[L]

/-- Definitional unfolding of `ProbabilityTheory.leapfrogTrajectory`. -/
theorem leapfrogTrajectory_def (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    leapfrogTrajectory M g δ L = (leapfrogStep M g δ)^[L] := rfl

/-- Zero-step leapfrog trajectory is the identity map. -/
@[simp, grind =]
theorem leapfrogTrajectory_zero (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) :
    leapfrogTrajectory M g δ 0 = id := rfl

/-- One-step leapfrog trajectory coincides with `ProbabilityTheory.leapfrogStep`. -/
@[simp, grind =]
theorem leapfrogTrajectory_one (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) :
    leapfrogTrajectory M g δ 1 = leapfrogStep M g δ := rfl

/-- Inductive step decomposition $\Phi_{\delta, L + 1} = \Phi_{\delta, 1} \circ \Phi_{\delta, L}$.
-/
theorem leapfrogTrajectory_succ (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    leapfrogTrajectory M g δ (L + 1) = leapfrogStep M g δ ∘ leapfrogTrajectory M g δ L :=
  Function.iterate_succ' (leapfrogStep M g δ) L

/-- Opposite-step inversion $\Phi_{-\delta, L} \circ \Phi_{\delta, L} = \mathrm{id}$. -/
theorem leapfrogTrajectory_neg_comp_leapfrogTrajectory (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    leapfrogTrajectory M g (-δ) L ∘ leapfrogTrajectory M g δ L = id := by
  induction L with
  | zero => rfl
  | succ L ih =>
    ext z : 1
    have hneg : leapfrogTrajectory M g (-δ) (L + 1) =
        leapfrogTrajectory M g (-δ) L ∘ leapfrogStep M g (-δ) :=
      Function.iterate_succ (leapfrogStep M g (-δ)) L
    have hpos := leapfrogTrajectory_succ M g δ L
    rw [Function.comp_apply, hneg, hpos, Function.comp_apply, Function.comp_apply,
      leapfrogStep_neg_apply]
    exact congrFun ih z

/-- Pointwise opposite-step inversion $\Phi_{-\delta, L}(\Phi_{\delta, L}(z)) = z$ for
`ProbabilityTheory.leapfrogTrajectory`. -/
@[simp, grind =]
theorem leapfrogTrajectory_neg_apply (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    leapfrogTrajectory M g (-δ) L (leapfrogTrajectory M g δ L z) = z :=
  congrFun (leapfrogTrajectory_neg_comp_leapfrogTrajectory M g δ L) z

/-- Time-reversal symmetry $R \circ \Phi_{\delta, L} \circ R = \Phi_{-\delta, L}$. -/
theorem momentumFlip_comp_leapfrogTrajectory_comp_momentumFlip (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    momentumFlip ∘ leapfrogTrajectory M g δ L ∘ momentumFlip = leapfrogTrajectory M g (-δ) L := by
  induction L with
  | zero => ext z : 1; simp
  | succ L ih =>
    have hstep : ∀ w, momentumFlip (leapfrogStep M g δ w) =
        leapfrogStep M g (-δ) (momentumFlip w) := fun w ↦ by
      simpa [Function.comp_apply] using
        congrFun (momentumFlip_comp_leapfrogStep_comp_momentumFlip M g δ) (momentumFlip w)
    ext z : 1
    rw [leapfrogTrajectory_succ, leapfrogTrajectory_succ, Function.comp_apply,
      Function.comp_apply, Function.comp_apply, Function.comp_apply, hstep]
    exact congrArg (leapfrogStep M g (-δ)) (congrFun ih z)

/-- Momentum-flipped $L$-step leapfrog map $T_{\delta, L} = R \circ \Phi_{\delta, L}$. -/
noncomputable def flippedLeapfrog (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
  momentumFlip ∘ leapfrogTrajectory M g δ L

/-- Definitional unfolding of `ProbabilityTheory.flippedLeapfrog`. -/
theorem flippedLeapfrog_def (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    flippedLeapfrog M g δ L = momentumFlip ∘ leapfrogTrajectory M g δ L := rfl

/-- Pointwise evaluation of `ProbabilityTheory.flippedLeapfrog`. -/
theorem flippedLeapfrog_apply (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    flippedLeapfrog M g δ L z = momentumFlip (leapfrogTrajectory M g δ L z) := rfl

/-- Position coordinate of `ProbabilityTheory.flippedLeapfrog` agrees with that of
`ProbabilityTheory.leapfrogTrajectory`. -/
@[simp, grind =]
theorem flippedLeapfrog_fst (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (flippedLeapfrog M g δ L z).1 = (leapfrogTrajectory M g δ L z).1 := rfl

/-- Momentum coordinate of `ProbabilityTheory.flippedLeapfrog` negates that of
`ProbabilityTheory.leapfrogTrajectory`. -/
@[simp, grind =]
theorem flippedLeapfrog_snd (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (flippedLeapfrog M g δ L z).2 = -(leapfrogTrajectory M g δ L z).2 := rfl

/-- Applying `ProbabilityTheory.momentumFlip` to `ProbabilityTheory.flippedLeapfrog` recovers
`ProbabilityTheory.leapfrogTrajectory`. -/
@[simp, grind =]
theorem momentumFlip_flippedLeapfrog (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    momentumFlip (flippedLeapfrog M g δ L z) = leapfrogTrajectory M g δ L z :=
  momentumFlip_momentumFlip _

/-- The momentum-flipped leapfrog map $T_{\delta, L}$ is an exact involution for every $L \in
\mathbb{N}$ and $\delta \in \mathbb{R}$. -/
theorem flippedLeapfrog_involutive (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    Function.Involutive (flippedLeapfrog M g δ L) := by
  intro z
  have hconj := congrFun (momentumFlip_comp_leapfrogTrajectory_comp_momentumFlip M g δ L)
    (leapfrogTrajectory M g δ L z)
  simp only [Function.comp_apply, leapfrogTrajectory_neg_apply] at hconj
  rw [flippedLeapfrog_apply, flippedLeapfrog_apply, hconj]

/-- Pointwise involution identity $T_{\delta, L}(T_{\delta, L}(z)) = z$ for
`ProbabilityTheory.flippedLeapfrog`. -/
@[simp, grind =]
theorem flippedLeapfrog_flippedLeapfrog (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ)
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    flippedLeapfrog M g δ L (flippedLeapfrog M g δ L z) = z :=
  flippedLeapfrog_involutive M g δ L z

/-- Function-level involution identity $T_{\delta, L} \circ T_{\delta, L} = \mathrm{id}$ for
`ProbabilityTheory.flippedLeapfrog`. -/
@[simp]
theorem flippedLeapfrog_comp_flippedLeapfrog (M : Matrix ι ι ℝ)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (δ : ℝ) (L : ℕ) :
    flippedLeapfrog M g δ L ∘ flippedLeapfrog M g δ L = id :=
  funext (flippedLeapfrog_involutive M g δ L)

end EuclideanLeapfrog

section VolumePreservation

/-- Bundled measurable equivalence for `ProbabilityTheory.momentumFlip` on $E \times E$. -/
def momentumFlipMeasurableEquiv (E : Type*) [MeasurableSpace E] [InvolutiveNeg E]
    [MeasurableNeg E] : (E × E) ≃ᵐ (E × E) :=
  { toFun := momentumFlip, invFun := momentumFlip,
    left_inv := momentumFlip_involutive, right_inv := momentumFlip_involutive,
    measurable_toFun := measurable_fst.prodMk measurable_snd.neg,
    measurable_invFun := measurable_fst.prodMk measurable_snd.neg }

/-- Underlying function of `ProbabilityTheory.momentumFlipMeasurableEquiv`. -/
@[simp]
theorem coe_momentumFlipMeasurableEquiv (E : Type*) [MeasurableSpace E] [InvolutiveNeg E]
    [MeasurableNeg E] : ⇑(momentumFlipMeasurableEquiv E) = (momentumFlip : E × E → E × E) := rfl

/-- `ProbabilityTheory.momentumFlipMeasurableEquiv` is its own inverse. -/
@[simp]
theorem momentumFlipMeasurableEquiv_symm (E : Type*) [MeasurableSpace E] [InvolutiveNeg E]
    [MeasurableNeg E] : (momentumFlipMeasurableEquiv E).symm = momentumFlipMeasurableEquiv E := rfl

/-- Measurability of `ProbabilityTheory.momentumFlip` on $E \times E$. -/
theorem measurable_momentumFlip {E : Type*} [MeasurableSpace E] [Neg E] [MeasurableNeg E] :
    Measurable (momentumFlip : E × E → E × E) := measurable_fst.prodMk measurable_snd.neg

/-- `ProbabilityTheory.momentumFlip` preserves product Lebesgue measure `volume.prod volume`. -/
theorem measurePreserving_momentumFlip {ι : Type*} [Fintype ι] :
    MeasurePreserving
      (momentumFlip : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
        EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) :=
  (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ ι))).prod
    (Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ ι)))

/-- `ProbabilityTheory.momentumFlip` preserves ambient `volume` on Euclidean phase space. -/
theorem measurePreserving_momentumFlip_volume {ι : Type*} [Fintype ι] :
    MeasurePreserving
      (momentumFlip : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι →
        EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)
      volume volume := by rw [Measure.volume_eq_prod]; exact measurePreserving_momentumFlip

/-- Measurability of `ProbabilityTheory.momentumKick` when $g$ is measurable. -/
theorem measurable_momentumKick {ι : Type*} [Finite ι]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (τ : ℝ) :
    Measurable (momentumKick g τ) := by
  cases nonempty_fintype ι
  exact measurable_fst.prodMk (measurable_snd.sub ((hg.comp measurable_fst).const_smul τ))

/-- Bundled measurable equivalence for `ProbabilityTheory.momentumKick` when $g$ is measurable. -/
noncomputable def momentumKickMeasurableEquiv {ι : Type*} [Finite ι]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (τ : ℝ) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ᵐ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  { toFun := momentumKick g τ, invFun := momentumKick g (-τ),
    left_inv := momentumKick_neg_apply g τ,
    right_inv := fun z ↦ by simpa using momentumKick_neg_apply g (-τ) z,
    measurable_toFun := measurable_momentumKick hg τ,
    measurable_invFun := measurable_momentumKick hg (-τ) }

/-- Underlying function of `ProbabilityTheory.momentumKickMeasurableEquiv`. -/
@[simp]
theorem coe_momentumKickMeasurableEquiv {ι : Type*} [Finite ι]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (τ : ℝ) :
    ⇑(momentumKickMeasurableEquiv hg τ) = momentumKick g τ := rfl

/-- The inverse of `ProbabilityTheory.momentumKickMeasurableEquiv` negates the step size $\tau$. -/
@[simp]
theorem momentumKickMeasurableEquiv_symm {ι : Type*} [Finite ι]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (τ : ℝ) :
    (momentumKickMeasurableEquiv hg τ).symm = momentumKickMeasurableEquiv hg (-τ) := by
  ext z <;> rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Measurability of `ProbabilityTheory.positionDrift` on Euclidean phase space. -/
theorem measurable_positionDrift (M : Matrix ι ι ℝ) (δ : ℝ) :
    Measurable (positionDrift M δ) :=
  (measurable_fst.add
    ((M⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
      measurable_snd).const_smul δ)).prodMk measurable_snd

/-- Bundled measurable equivalence for `ProbabilityTheory.positionDrift`, with inverse
`positionDrift M (-δ)`. -/
noncomputable def positionDriftMeasurableEquiv (M : Matrix ι ι ℝ) (δ : ℝ) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ᵐ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  { toFun := positionDrift M δ, invFun := positionDrift M (-δ),
    left_inv := positionDrift_neg_apply M δ,
    right_inv := fun z ↦ by simpa using positionDrift_neg_apply M (-δ) z,
    measurable_toFun := measurable_positionDrift M δ,
    measurable_invFun := measurable_positionDrift M (-δ) }

/-- Underlying function of `ProbabilityTheory.positionDriftMeasurableEquiv`. -/
@[simp]
theorem coe_positionDriftMeasurableEquiv (M : Matrix ι ι ℝ) (δ : ℝ) :
    ⇑(positionDriftMeasurableEquiv M δ) = positionDrift M δ := rfl

/-- The inverse of `ProbabilityTheory.positionDriftMeasurableEquiv` negates the step size
$\delta$. -/
@[simp]
theorem positionDriftMeasurableEquiv_symm (M : Matrix ι ι ℝ) (δ : ℝ) :
    (positionDriftMeasurableEquiv M δ).symm = positionDriftMeasurableEquiv M (-δ) := by
  ext z <;> rfl

/-- Measurability of `ProbabilityTheory.leapfrogStep` when $g$ is measurable. -/
theorem measurable_leapfrogStep (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) :
    Measurable (leapfrogStep M g δ) :=
  (measurable_momentumKick hg (δ / 2)).comp
    ((measurable_positionDrift M δ).comp (measurable_momentumKick hg (δ / 2)))

/-- Bundled measurable equivalence for `ProbabilityTheory.leapfrogStep` when $g$ is measurable. -/
noncomputable def leapfrogStepMeasurableEquiv (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ᵐ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  { toFun := leapfrogStep M g δ, invFun := leapfrogStep M g (-δ),
    left_inv := leapfrogStep_neg_apply M g δ,
    right_inv := fun z ↦ by simpa using leapfrogStep_neg_apply M g (-δ) z,
    measurable_toFun := measurable_leapfrogStep M hg δ,
    measurable_invFun := measurable_leapfrogStep M hg (-δ) }

/-- Underlying function of `ProbabilityTheory.leapfrogStepMeasurableEquiv`. -/
@[simp]
theorem coe_leapfrogStepMeasurableEquiv (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) :
    ⇑(leapfrogStepMeasurableEquiv M hg δ) = leapfrogStep M g δ := rfl

/-- The inverse of `ProbabilityTheory.leapfrogStepMeasurableEquiv` negates the step size
$\delta$. -/
@[simp]
theorem leapfrogStepMeasurableEquiv_symm (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) :
    (leapfrogStepMeasurableEquiv M hg δ).symm = leapfrogStepMeasurableEquiv M hg (-δ) := by
  ext z <;> rfl

/-- Measurability of `ProbabilityTheory.leapfrogTrajectory` when $g$ is measurable. -/
theorem measurable_leapfrogTrajectory (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    Measurable (leapfrogTrajectory M g δ L) := (measurable_leapfrogStep M hg δ).iterate L

/-- Bundled measurable equivalence for `ProbabilityTheory.leapfrogTrajectory` when $g$ is
measurable. -/
noncomputable def leapfrogTrajectoryMeasurableEquiv (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ᵐ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  { toFun := leapfrogTrajectory M g δ L, invFun := leapfrogTrajectory M g (-δ) L,
    left_inv := leapfrogTrajectory_neg_apply M g δ L,
    right_inv := fun z ↦ by simpa using leapfrogTrajectory_neg_apply M g (-δ) L z,
    measurable_toFun := measurable_leapfrogTrajectory M hg δ L,
    measurable_invFun := measurable_leapfrogTrajectory M hg (-δ) L }

/-- Underlying function of `ProbabilityTheory.leapfrogTrajectoryMeasurableEquiv`. -/
@[simp]
theorem coe_leapfrogTrajectoryMeasurableEquiv (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    ⇑(leapfrogTrajectoryMeasurableEquiv M hg δ L) = leapfrogTrajectory M g δ L := rfl

/-- The inverse of `ProbabilityTheory.leapfrogTrajectoryMeasurableEquiv` negates the step size
$\delta$. -/
@[simp]
theorem leapfrogTrajectoryMeasurableEquiv_symm (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    (leapfrogTrajectoryMeasurableEquiv M hg δ L).symm =
      leapfrogTrajectoryMeasurableEquiv M hg (-δ) L := by ext z <;> rfl

/-- Measurability of `ProbabilityTheory.flippedLeapfrog` when $g$ is measurable. -/
theorem measurable_flippedLeapfrog (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    Measurable (flippedLeapfrog M g δ L) :=
  measurable_momentumFlip.comp (measurable_leapfrogTrajectory M hg δ L)

/-- Bundled self-inverse measurable equivalence for `ProbabilityTheory.flippedLeapfrog`. -/
noncomputable def flippedLeapfrogMeasurableEquiv (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ≃ᵐ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  { toFun := flippedLeapfrog M g δ L, invFun := flippedLeapfrog M g δ L,
    left_inv := flippedLeapfrog_involutive M g δ L, right_inv := flippedLeapfrog_involutive M g δ L,
    measurable_toFun := measurable_flippedLeapfrog M hg δ L,
    measurable_invFun := measurable_flippedLeapfrog M hg δ L }

/-- Underlying function of `ProbabilityTheory.flippedLeapfrogMeasurableEquiv`. -/
@[simp]
theorem coe_flippedLeapfrogMeasurableEquiv (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    ⇑(flippedLeapfrogMeasurableEquiv M hg δ L) = flippedLeapfrog M g δ L := rfl

/-- `ProbabilityTheory.flippedLeapfrogMeasurableEquiv` is its own inverse. -/
@[simp]
theorem flippedLeapfrogMeasurableEquiv_symm (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    (flippedLeapfrogMeasurableEquiv M hg δ L).symm = flippedLeapfrogMeasurableEquiv M hg δ L := rfl

/-- `ProbabilityTheory.positionDrift` preserves product Lebesgue measure `volume.prod volume`. -/
theorem measurePreserving_positionDrift (M : Matrix ι ι ℝ) (δ : ℝ) :
    MeasurePreserving (positionDrift M δ)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) := by
  let S : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    fun z ↦ (z.1, z.2 + δ • M⁻¹.toEuclideanLin z.1)
  have hgm : Measurable (Function.uncurry fun p θ : EuclideanSpace ℝ ι ↦
      θ + δ • M⁻¹.toEuclideanLin p) :=
    measurable_snd.add
      ((M⁻¹.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp
        measurable_fst).const_smul δ)
  have hS : MeasurePreserving S
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) :=
    (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ ι))).skew_product hgm <|
      Filter.Eventually.of_forall fun p ↦
        (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ ι))
          (δ • M⁻¹.toEuclideanLin p)).map_eq
  have hcomp : positionDrift M δ = Prod.swap ∘ S ∘ Prod.swap := by ext ⟨θ, p⟩ <;> rfl
  rw [hcomp]
  exact Measure.measurePreserving_swap.comp (hS.comp Measure.measurePreserving_swap)

/-- `ProbabilityTheory.positionDrift` preserves ambient `volume` on Euclidean phase space. -/
theorem measurePreserving_positionDrift_volume (M : Matrix ι ι ℝ) (δ : ℝ) :
    MeasurePreserving (positionDrift M δ) volume volume := by
  rw [Measure.volume_eq_prod]; exact measurePreserving_positionDrift M δ

omit [DecidableEq ι] in
/-- Whenever $g$ is measurable, `ProbabilityTheory.momentumKick` preserves `volume.prod volume`. -/
theorem measurePreserving_momentumKick {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg : Measurable g) (τ : ℝ) :
    MeasurePreserving (momentumKick g τ)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) := by
  have hgm : Measurable (Function.uncurry fun θ p : EuclideanSpace ℝ ι ↦ p - τ • g θ) :=
    measurable_snd.sub ((hg.comp measurable_fst).const_smul τ)
  refine (MeasurePreserving.id (volume : Measure (EuclideanSpace ℝ ι))).skew_product hgm ?_
  exact Filter.Eventually.of_forall fun θ ↦ by
    simpa [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ ι)) (-(τ • g θ))).map_eq

omit [DecidableEq ι] in
/-- Whenever $g$ is measurable, `ProbabilityTheory.momentumKick` preserves ambient `volume`. -/
theorem measurePreserving_momentumKick_volume {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg : Measurable g) (τ : ℝ) :
    MeasurePreserving (momentumKick g τ) volume volume := by
  rw [Measure.volume_eq_prod]; exact measurePreserving_momentumKick hg τ

/-- Whenever $g$ is measurable, `ProbabilityTheory.leapfrogStep` preserves `volume.prod volume`. -/
theorem measurePreserving_leapfrogStep (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) :
    MeasurePreserving (leapfrogStep M g δ)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) :=
  (measurePreserving_momentumKick hg (δ / 2)).comp
    ((measurePreserving_positionDrift M δ).comp (measurePreserving_momentumKick hg (δ / 2)))

/-- Whenever $g$ is measurable, `ProbabilityTheory.leapfrogStep` preserves ambient `volume`. -/
theorem measurePreserving_leapfrogStep_volume (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) :
    MeasurePreserving (leapfrogStep M g δ) volume volume := by
  rw [Measure.volume_eq_prod]; exact measurePreserving_leapfrogStep M hg δ

/-- Whenever $g$ is measurable, `ProbabilityTheory.leapfrogTrajectory` preserves
`volume.prod volume`. -/
theorem measurePreserving_leapfrogTrajectory (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    MeasurePreserving (leapfrogTrajectory M g δ L)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) :=
  (measurePreserving_leapfrogStep M hg δ).iterate L

/-- Whenever $g$ is measurable, `ProbabilityTheory.leapfrogTrajectory` preserves ambient `volume`.
-/
theorem measurePreserving_leapfrogTrajectory_volume (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    MeasurePreserving (leapfrogTrajectory M g δ L) volume volume := by
  rw [Measure.volume_eq_prod]; exact measurePreserving_leapfrogTrajectory M hg δ L

/-- Whenever $g$ is measurable, `ProbabilityTheory.flippedLeapfrog` preserves `volume.prod volume`.
-/
theorem measurePreserving_flippedLeapfrog (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    MeasurePreserving (flippedLeapfrog M g δ L)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume)
      ((volume : Measure (EuclideanSpace ℝ ι)).prod volume) :=
  measurePreserving_momentumFlip.comp (measurePreserving_leapfrogTrajectory M hg δ L)

/-- Whenever $g$ is measurable, `ProbabilityTheory.flippedLeapfrog` preserves ambient `volume`. -/
theorem measurePreserving_flippedLeapfrog_volume (M : Matrix ι ι ℝ)
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hg : Measurable g) (δ : ℝ) (L : ℕ) :
    MeasurePreserving (flippedLeapfrog M g δ L) volume volume := by
  rw [Measure.volume_eq_prod]; exact measurePreserving_flippedLeapfrog M hg δ L

end VolumePreservation

end ProbabilityTheory
