module

public import PaperLib.Dynamics.HybridSystem.Stability
public import PaperLib.Optimization.Control.InvariantSet

/-!
# Discrete-Time Input-to-State Stability and Lyapunov Theorems

Reusable discrete-time input-to-state stability (ISS) theory on seminormed additive groups,
extending the comparison-function lattice (`ODE.IsClassK`, `ODE.IsClassKInf`, `ODE.IsClassKL`)
and $\mathcal{K}_\infty$ right-inverse (`Dynamics.invClassKInf`):

1. **Comparison-function lattice and inverse bounds (`namespace ODE`, `namespace Dynamics`)**:
   pointwise minimum closure (`ODE.IsClassK.min`, `ODE.IsClassKInf.min`), linear-quadratic
   $\mathcal{K}_\infty$ constructor (`ODE.isClassKInf_linear_add_sq`), monotonicity and upper-bound
   transfer for `Dynamics.invClassKInf`, and the subadditive inverse splitting inequality
   `Dynamics.invClassKInf_add_le`.
2. **Discrete-time trajectories, disturbance suprema, and ISS predicates (`namespace Dynamics`)**:
   disturbance-driven trajectory `Dynamics.discreteDisturbanceTraj` (with bridges to
   `PaperLib.Dynamics.stateRollout` and `Matrix.disturbanceTrajectory`), prefix disturbance
   supremum `Dynamics.disturbanceSup`, regional and global discrete-time ISS predicates
   `Dynamics.IsDiscreteISSOn` and `Dynamics.IsDiscreteISS`, and discrete-time ISS Lyapunov
   certificates `Dynamics.IsDiscreteISSLyapunovOn` and `Dynamics.IsDiscreteISSLyapunov`.
3. **Jiang–Wang discrete-time ISS Lyapunov theorem**:
   `Dynamics.isDiscreteISSOn_of_lyapunov` and `Dynamics.isDiscreteISS_of_lyapunov`, proved
   directly under standard Lean axioms via the invariant sublevel threshold $c + \sigma(d)$ and
   the strictly monotone $\mathcal{K}_\infty$ family $\Phi_t(r) = r + \frac{t}{2}\psi(r)$.
4. **Non-vacuity and sharpness witnesses**:
   properness sharpness for $\alpha_3 \in \mathcal{K}_\infty$ vs $\mathcal{K}$
   (`Dynamics.exists_not_isDiscreteISS_of_bounded_classK_decay`), together with internal linear
   contraction and unstable dynamics checks.

## Main declarations

- `ODE.IsClassK.min`, `ODE.IsClassKInf.min`, `ODE.isClassKInf_linear_add_sq`,
  `Dynamics.invClassKInf_monotoneOn`, `Dynamics.invClassKInf_le_of_apply_ge`,
  `Dynamics.invClassKInf_add_le`.
- `Dynamics.discreteDisturbanceTraj`, `Dynamics.discreteDisturbanceTraj_def`,
  `Dynamics.discreteDisturbanceTraj_zero`, `Dynamics.discreteDisturbanceTraj_succ`,
  `Dynamics.discreteDisturbanceTraj_congr`, `Dynamics.discreteDisturbanceTraj_add_time`,
  `Dynamics.discreteDisturbanceTraj_eq_stateRollout`,
  `Dynamics.discreteDisturbanceTraj_eq_disturbanceTrajectory`.
- `Dynamics.disturbanceSup`, `Dynamics.disturbanceSup_def`, `Dynamics.disturbanceSup_zero`,
  `Dynamics.disturbanceSup_succ`, `Dynamics.disturbanceSup_nonneg`,
  `Dynamics.norm_le_disturbanceSup`, `Dynamics.disturbanceSup_mono`,
  `Dynamics.disturbanceSup_le`.
- `Dynamics.IsDiscreteISSOn`, `Dynamics.isDiscreteISSOn_def`, `Dynamics.isDiscreteISSOn_iff`,
  `Dynamics.IsDiscreteISSOn.mono_set`, `Dynamics.IsDiscreteISSOn.mono_disturbance`,
  `Dynamics.IsDiscreteISS`, `Dynamics.isDiscreteISS_def`, `Dynamics.isDiscreteISS_iff`,
  `Dynamics.isDiscreteISSOn_univ_iff`.
- `Dynamics.IsDiscreteISSLyapunovOn`, `Dynamics.isDiscreteISSLyapunovOn_def`,
  `Dynamics.isDiscreteISSLyapunovOn_iff`, `Dynamics.IsDiscreteISSLyapunov`,
  `Dynamics.isDiscreteISSLyapunov_def`, `Dynamics.isDiscreteISSLyapunov_iff`,
  `Dynamics.isDiscreteISSLyapunovOn_univ_iff`.
- `Dynamics.isDiscreteISSOn_of_lyapunov`, `Dynamics.isDiscreteISS_of_lyapunov`.
- `Dynamics.exists_not_isDiscreteISS_of_bounded_classK_decay`.

## References

* Anilkumar Parsi, Panagiotis Anagnostaras, Andrea Iannelli, Roy S. Smith, *Computationally
  efficient robust MPC using optimized constraint tightening*, arXiv:2204.02142 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped NNReal Topology Matrix

/-! ### 1. Comparison Function Lattice and Inverse Estimates -/

namespace ODE

section ComparisonLattice

/-- Class $\mathcal{K}$ is closed under pointwise minimum. -/
theorem IsClassK.min {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsClassK γ₁) (h₂ : IsClassK γ₂) :
    IsClassK (fun r ↦ min (γ₁ r) (γ₂ r)) :=
  ⟨(continuous_fst.min continuous_snd).comp_continuousOn (h₁.continuousOn.prodMk h₂.continuousOn),
    by simp [h₁.map_zero, h₂.map_zero],
    fun _ ha _ hb hab ↦ min_lt_min (h₁.strictMonoOn ha hb hab) (h₂.strictMonoOn ha hb hab)⟩

/-- Class $\mathcal{K}_\infty$ is closed under pointwise minimum. -/
theorem IsClassKInf.min {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsClassKInf γ₁) (h₂ : IsClassKInf γ₂) :
    IsClassKInf (fun r ↦ min (γ₁ r) (γ₂ r)) :=
  ⟨h₁.isClassK.min h₂.isClassK, Filter.tendsto_atTop.mpr fun b ↦ by
    filter_upwards [h₁.tendsto_atTop.eventually_ge_atTop b,
      h₂.tendsto_atTop.eventually_ge_atTop b] with r hr₁ hr₂
    exact le_min hr₁ hr₂⟩

/-- Positive linear-quadratic combinations `r ↦ c₁ * r + c₂ * r ^ 2` (`0 < c₁`, `0 < c₂`) belong
to class $\mathcal{K}_\infty$. -/
theorem isClassKInf_linear_add_sq {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    IsClassKInf (fun r : ℝ ↦ c₁ * r + c₂ * r ^ 2) :=
  (isClassKInf_mul_left hc₁).add ((isClassKInf_pow two_ne_zero).const_mul hc₂)

end ComparisonLattice

end ODE

namespace Dynamics

section InverseEstimates

/-- Monotonicity of `Dynamics.invClassKInf α hα` on `[0, ∞)`. -/
theorem invClassKInf_monotoneOn {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) :
    MonotoneOn (invClassKInf α hα) (Ici 0) :=
  (invClassKInf_strictMonoOn hα).monotoneOn

/-- Upper-bound transfer for `Dynamics.invClassKInf`: `0 ≤ x`, `0 ≤ y`, and `x ≤ α y` imply
`invClassKInf α hα x ≤ y`. -/
theorem invClassKInf_le_of_apply_ge {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hle : x ≤ α y) :
    invClassKInf α hα x ≤ y := by
  simpa [invClassKInf_apply hα hy] using
    invClassKInf_monotoneOn hα hx (hα.isClassK.nonneg hy) hle

/-- Subadditive splitting inequality for `Dynamics.invClassKInf`: for all `a, b ≥ 0`,
`α⁻¹(a + b) ≤ α⁻¹(2 * a) + α⁻¹(2 * b)`. -/
theorem invClassKInf_add_le {α : ℝ → ℝ} (hα : ODE.IsClassKInf α) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    invClassKInf α hα (a + b) ≤ invClassKInf α hα (2 * a) + invClassKInf α hα (2 * b) := by
  have hab : 0 ≤ a + b := add_nonneg ha hb
  have h2a : 0 ≤ 2 * a := by linarith
  have h2b : 0 ≤ 2 * b := by linarith
  have hle : a + b ≤ max (2 * a) (2 * b) := by
    rcases le_total a b with h | h
    · exact (by linarith : a + b ≤ 2 * b).trans (le_max_right _ _)
    · exact (by linarith : a + b ≤ 2 * a).trans (le_max_left _ _)
  have hmono := invClassKInf_monotoneOn hα hab (h2a.trans (le_max_left _ _)) hle
  rcases le_total (2 * a) (2 * b) with h2 | h2
  · rw [max_eq_right h2] at hmono
    exact hmono.trans (le_add_of_nonneg_left (invClassKInf_mem_Ici hα h2a))
  · rw [max_eq_left h2] at hmono
    exact hmono.trans (le_add_of_nonneg_right (invClassKInf_mem_Ici hα h2b))

end InverseEstimates

/-! ### 2. Discrete-Time Trajectories, Disturbance Suprema, and ISS Predicates -/

section DiscreteISSDefs

/-- Discrete-time state trajectory `k ↦ discreteDisturbanceTraj f x₀ w k` generated by
`x_{k+1} = f (x_k) (w_k)` from initial state `x₀` under disturbance sequence `w : ℕ → W`. -/
@[expose]
def discreteDisturbanceTraj {E W : Type*} (f : E → W → E) (x₀ : E) (w : ℕ → W) : ℕ → E
  | 0 => x₀
  | k + 1 => f (discreteDisturbanceTraj f x₀ w k) (w k)

/-- Structural `Nat.rec` characterization of `Dynamics.discreteDisturbanceTraj`. -/
theorem discreteDisturbanceTraj_def {E W : Type*} (f : E → W → E) (x₀ : E) (w : ℕ → W) :
    discreteDisturbanceTraj f x₀ w = Nat.rec x₀ (fun k xk ↦ f xk (w k)) := by
  funext k; induction k with | zero => rfl | succ k ih => simp only [discreteDisturbanceTraj, ih]

/-- Initial value of `Dynamics.discreteDisturbanceTraj` at step `0`. -/
@[simp, grind =]
lemma discreteDisturbanceTraj_zero {E W : Type*} (f : E → W → E) (x₀ : E) (w : ℕ → W) :
    discreteDisturbanceTraj f x₀ w 0 = x₀ := rfl

/-- One-step transition of `Dynamics.discreteDisturbanceTraj`. -/
@[simp, grind =]
lemma discreteDisturbanceTraj_succ {E W : Type*} (f : E → W → E) (x₀ : E) (w : ℕ → W) (k : ℕ) :
    discreteDisturbanceTraj f x₀ w (k + 1) = f (discreteDisturbanceTraj f x₀ w k) (w k) := rfl

/-- Strict causality of `Dynamics.discreteDisturbanceTraj`: step `k` depends only on `w t` for
`t < k`. -/
theorem discreteDisturbanceTraj_congr {E W : Type*} {f : E → W → E} {x₀ : E} {w₁ w₂ : ℕ → W}
    {k : ℕ} (hw : ∀ t < k, w₁ t = w₂ t) :
    discreteDisturbanceTraj f x₀ w₁ k = discreteDisturbanceTraj f x₀ w₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [discreteDisturbanceTraj_succ, discreteDisturbanceTraj_succ,
      ih fun t ht ↦ hw t (Nat.lt_succ_of_lt ht), hw k (Nat.lt_succ_self k)]

/-- Time-shift semigroup property of `Dynamics.discreteDisturbanceTraj`. -/
theorem discreteDisturbanceTraj_add_time {E W : Type*} (f : E → W → E) (x₀ : E) (w : ℕ → W)
    (m k : ℕ) :
    discreteDisturbanceTraj f x₀ w (m + k) =
      discreteDisturbanceTraj f (discreteDisturbanceTraj f x₀ w m) (fun j ↦ w (m + j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, discreteDisturbanceTraj_succ, discreteDisturbanceTraj_succ, ih]

/-- Bridge from `Dynamics.discreteDisturbanceTraj` to `PaperLib.Dynamics.stateRollout`. -/
theorem discreteDisturbanceTraj_eq_stateRollout {E W : Type*} (f : E → W → E) (x₀ : E)
    (w : ℕ → W) :
    discreteDisturbanceTraj f x₀ w = PaperLib.Dynamics.stateRollout (fun _ x u ↦ f x u) x₀ w := by
  funext k; induction k with | zero => rfl | succ k ih => simp [ih]

/-- Bridge from `Dynamics.discreteDisturbanceTraj` to `Matrix.disturbanceTrajectory` for linear
systems `f x w = A *ᵥ x + E *ᵥ w`. -/
theorem discreteDisturbanceTraj_eq_disturbanceTrajectory {R n_x n_w : Type*} [Semiring R]
    [Fintype n_x] [Fintype n_w] (A : Matrix n_x n_x R) (E : Matrix n_x n_w R)
    (x₀ : n_x → R) (w : ℕ → n_w → R) :
    discreteDisturbanceTraj (fun x v ↦ A *ᵥ x + E *ᵥ v) x₀ w =
      Matrix.disturbanceTrajectory A (0 : Matrix n_x Unit R) E x₀ (fun _ _ ↦ 0) w := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp [Matrix.disturbanceTrajectory_succ, ih]

/-- Prefix disturbance supremum `sup_{τ < k} ‖w τ‖` on `[0, k - 1]` (equal to `0` at `k = 0`). -/
@[expose]
noncomputable def disturbanceSup {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) (k : ℕ) : ℝ :=
  (((Finset.range k).sup (fun τ ↦ ‖w τ‖₊) : ℝ≥0) : ℝ)

/-- Definitional unfolding of `Dynamics.disturbanceSup`. -/
theorem disturbanceSup_def {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) (k : ℕ) :
    disturbanceSup w k = (((Finset.range k).sup (fun τ ↦ ‖w τ‖₊) : ℝ≥0) : ℝ) := rfl

/-- At `k = 0`, the empty prefix disturbance supremum `Dynamics.disturbanceSup w 0` vanishes. -/
@[simp, grind =]
lemma disturbanceSup_zero {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) :
    disturbanceSup w 0 = 0 := by
  simp [disturbanceSup_def]

/-- One-step recurrence `disturbanceSup w (k + 1) = max ‖w k‖ (disturbanceSup w k)`. -/
@[simp, grind =]
lemma disturbanceSup_succ {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) (k : ℕ) :
    disturbanceSup w (k + 1) = max ‖w k‖ (disturbanceSup w k) := by
  rw [disturbanceSup_def, disturbanceSup_def, Finset.range_add_one, Finset.sup_insert,
    NNReal.coe_max, coe_nnNorm]

/-- Nonnegativity of `Dynamics.disturbanceSup`. -/
lemma disturbanceSup_nonneg {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) (k : ℕ) :
    0 ≤ disturbanceSup w k :=
  NNReal.coe_nonneg _

/-- Every disturbance sample `w τ` with `τ < k` has norm bounded by `disturbanceSup w k`. -/
theorem norm_le_disturbanceSup {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) {τ k : ℕ}
    (hτ : τ < k) :
    ‖w τ‖ ≤ disturbanceSup w k := by
  have hle : ‖w τ‖₊ ≤ (Finset.range k).sup (fun t ↦ ‖w t‖₊) :=
    Finset.le_sup (f := fun t ↦ ‖w t‖₊) (Finset.mem_range.mpr hτ)
  exact_mod_cast hle

/-- Monotonicity of `Dynamics.disturbanceSup w` in the step index `k`. -/
theorem disturbanceSup_mono {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) :
    Monotone (disturbanceSup w) := by
  intro k₁ k₂ hle
  have hsup : (Finset.range k₁).sup (fun t ↦ ‖w t‖₊) ≤
      (Finset.range k₂).sup (fun t ↦ ‖w t‖₊) :=
    Finset.sup_mono (Finset.range_mono hle)
  exact_mod_cast hsup

/-- Upper-bound characterization of `Dynamics.disturbanceSup w k`. -/
theorem disturbanceSup_le {W : Type*} [SeminormedAddCommGroup W] (w : ℕ → W) {k : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (hw : ∀ τ < k, ‖w τ‖ ≤ M) :
    disturbanceSup w k ≤ M := by
  let Mnn : ℝ≥0 := ⟨M, hM⟩
  have hsup : (Finset.range k).sup (fun t ↦ ‖w t‖₊) ≤ Mnn :=
    Finset.sup_le fun τ hτ ↦ by exact_mod_cast hw τ (Finset.mem_range.mp hτ)
  exact_mod_cast hsup

/-- Regional discrete-time input-to-state stability (ISS): `f : E → W → E` is discrete-time ISS on
`X ⊆ E` with respect to `𝕎 ⊆ W` if there exist `β ∈ ODE.IsClassKL` and `γ ∈ ODE.IsClassK` such
that `‖discreteDisturbanceTraj f x₀ w k‖ ≤ β ‖x₀‖ k + γ (disturbanceSup w k)` for all `x₀ ∈ X`,
all `w : ℕ → W` valued in `𝕎`, and all `k : ℕ`. -/
@[expose]
def IsDiscreteISSOn {E W : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup W]
    (f : E → W → E) (X : Set E) (𝕎 : Set W) : Prop :=
  ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
    ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      ∀ (x₀ : E) (w : ℕ → W), x₀ ∈ X → (∀ k, w k ∈ 𝕎) →
        ∀ k : ℕ, ‖discreteDisturbanceTraj f x₀ w k‖ ≤ β ‖x₀‖ (k : ℝ) + γ (disturbanceSup w k)

/-- Definitional unfolding of `Dynamics.IsDiscreteISSOn`. -/
theorem isDiscreteISSOn_def {E W : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup W]
    (f : E → W → E) (X : Set E) (𝕎 : Set W) :
    IsDiscreteISSOn f X 𝕎 =
      (∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
        ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
          ∀ (x₀ : E) (w : ℕ → W), x₀ ∈ X → (∀ k, w k ∈ 𝕎) →
            ∀ k : ℕ,
              ‖discreteDisturbanceTraj f x₀ w k‖ ≤ β ‖x₀‖ (k : ℝ) + γ (disturbanceSup w k)) :=
  rfl

/-- Equivalence characterization of `Dynamics.IsDiscreteISSOn`. -/
@[simp, grind =]
lemma isDiscreteISSOn_iff {E W : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup W]
    {f : E → W → E} {X : Set E} {𝕎 : Set W} :
    IsDiscreteISSOn f X 𝕎 ↔
      ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
        ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
          ∀ (x₀ : E) (w : ℕ → W), x₀ ∈ X → (∀ k, w k ∈ 𝕎) →
            ∀ k : ℕ,
              ‖discreteDisturbanceTraj f x₀ w k‖ ≤ β ‖x₀‖ (k : ℝ) + γ (disturbanceSup w k) :=
  Iff.rfl

/-- Shrinking the initial state set preserves `Dynamics.IsDiscreteISSOn`. -/
theorem IsDiscreteISSOn.mono_set {E W : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup W] {f : E → W → E} {X₁ X₂ : Set E} {𝕎 : Set W}
    (h : IsDiscreteISSOn f X₂ 𝕎) (hX : X₁ ⊆ X₂) :
    IsDiscreteISSOn f X₁ 𝕎 := by
  obtain ⟨β, γ, hβ, hγ, hbound⟩ := h
  exact ⟨β, γ, hβ, hγ, fun x₀ w hx₀ hw k ↦ hbound x₀ w (hX hx₀) hw k⟩

/-- Shrinking the disturbance set preserves `Dynamics.IsDiscreteISSOn`. -/
theorem IsDiscreteISSOn.mono_disturbance {E W : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup W] {f : E → W → E} {X : Set E} {𝕎₁ 𝕎₂ : Set W}
    (h : IsDiscreteISSOn f X 𝕎₂) (hW : 𝕎₁ ⊆ 𝕎₂) :
    IsDiscreteISSOn f X 𝕎₁ := by
  obtain ⟨β, γ, hβ, hγ, hbound⟩ := h
  exact ⟨β, γ, hβ, hγ, fun x₀ w hx₀ hw k ↦ hbound x₀ w hx₀ (fun j ↦ hW (hw j)) k⟩

/-- Global discrete-time input-to-state stability (ISS) on the whole state and disturbance spaces.
-/
@[expose]
def IsDiscreteISS {E W : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup W]
    (f : E → W → E) : Prop :=
  IsDiscreteISSOn f univ univ

/-- Definitional unfolding of `Dynamics.IsDiscreteISS`. -/
theorem isDiscreteISS_def {E W : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup W]
    (f : E → W → E) :
    IsDiscreteISS f = IsDiscreteISSOn f univ univ := rfl

/-- Equivalence characterization of `Dynamics.IsDiscreteISS`. -/
@[simp, grind =]
lemma isDiscreteISS_iff {E W : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup W]
    {f : E → W → E} :
    IsDiscreteISS f ↔
      ∃ (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
        ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
          ∀ (x₀ : E) (w : ℕ → W) (k : ℕ),
            ‖discreteDisturbanceTraj f x₀ w k‖ ≤ β ‖x₀‖ (k : ℝ) + γ (disturbanceSup w k) := by
  simp [isDiscreteISS_def]

/-- Regional ISS on `(univ, univ)` coincides with `Dynamics.IsDiscreteISS`. -/
theorem isDiscreteISSOn_univ_iff {E W : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup W] (f : E → W → E) :
    IsDiscreteISSOn f univ univ ↔ IsDiscreteISS f := Iff.rfl

/-- Regional discrete-time ISS Lyapunov function predicate: `X` is robust positively invariant
under `(f, 𝕎)` and `V : E → ℝ` satisfies `α₁ ‖x‖ ≤ V x ≤ α₂ ‖x‖` together with the one-step
dissipation inequality `V (f x w) - V x ≤ -α₃ ‖x‖ + σ ‖w‖` for `α₁, α₂, α₃ ∈ ODE.IsClassKInf`
and `σ ∈ ODE.IsClassK`. -/
@[expose]
def IsDiscreteISSLyapunovOn {E W : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup W]
    (f : E → W → E) (X : Set E) (𝕎 : Set W) (V : E → ℝ) : Prop :=
  IsRobustPositiveInvariantSet f univ 𝕎 X ∧
    ∃ (α₁ α₂ α₃ σ : ℝ → ℝ),
      ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
        (∀ x ∈ X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
        ∀ x ∈ X, ∀ w ∈ 𝕎, V (f x w) - V x ≤ -α₃ ‖x‖ + σ ‖w‖

/-- Definitional unfolding of `Dynamics.IsDiscreteISSLyapunovOn`. -/
theorem isDiscreteISSLyapunovOn_def {E W : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup W] (f : E → W → E) (X : Set E) (𝕎 : Set W) (V : E → ℝ) :
    IsDiscreteISSLyapunovOn f X 𝕎 V =
      (IsRobustPositiveInvariantSet f univ 𝕎 X ∧
        ∃ (α₁ α₂ α₃ σ : ℝ → ℝ),
          ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
            (∀ x ∈ X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
            ∀ x ∈ X, ∀ w ∈ 𝕎, V (f x w) - V x ≤ -α₃ ‖x‖ + σ ‖w‖) :=
  rfl

/-- Equivalence characterization of `Dynamics.IsDiscreteISSLyapunovOn`. -/
@[simp, grind =]
lemma isDiscreteISSLyapunovOn_iff {E W : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup W] {f : E → W → E} {X : Set E} {𝕎 : Set W} {V : E → ℝ} :
    IsDiscreteISSLyapunovOn f X 𝕎 V ↔
      IsRobustPositiveInvariantSet f univ 𝕎 X ∧
        ∃ (α₁ α₂ α₃ σ : ℝ → ℝ),
          ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
            (∀ x ∈ X, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
            ∀ x ∈ X, ∀ w ∈ 𝕎, V (f x w) - V x ≤ -α₃ ‖x‖ + σ ‖w‖ :=
  Iff.rfl

/-- Global discrete-time ISS Lyapunov function predicate on `(univ, univ)`. -/
@[expose]
def IsDiscreteISSLyapunov {E W : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup W]
    (f : E → W → E) (V : E → ℝ) : Prop :=
  IsDiscreteISSLyapunovOn f univ univ V

/-- Definitional unfolding of `Dynamics.IsDiscreteISSLyapunov`. -/
theorem isDiscreteISSLyapunov_def {E W : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup W] (f : E → W → E) (V : E → ℝ) :
    IsDiscreteISSLyapunov f V = IsDiscreteISSLyapunovOn f univ univ V := rfl

/-- Equivalence characterization of `Dynamics.IsDiscreteISSLyapunov`. -/
@[simp, grind =]
lemma isDiscreteISSLyapunov_iff {E W : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup W] {f : E → W → E} {V : E → ℝ} :
    IsDiscreteISSLyapunov f V ↔
      ∃ (α₁ α₂ α₃ σ : ℝ → ℝ),
        ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassKInf α₃ ∧ ODE.IsClassK σ ∧
          (∀ x : E, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
          ∀ (x : E) (w : W), V (f x w) - V x ≤ -α₃ ‖x‖ + σ ‖w‖ := by
  simp [isDiscreteISSLyapunov_def]

/-- Regional ISS Lyapunov property on `(univ, univ)` coincides with
`Dynamics.IsDiscreteISSLyapunov`. -/
theorem isDiscreteISSLyapunovOn_univ_iff {E W : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup W] (f : E → W → E) (V : E → ℝ) :
    IsDiscreteISSLyapunovOn f univ univ V ↔ IsDiscreteISSLyapunov f V := Iff.rfl

end DiscreteISSDefs

/-! ### 3. Jiang–Wang Discrete-Time ISS Lyapunov Theorem -/

section LyapunovToISS

private lemma isClassKInf_id_add_half_mul {ψ : ℝ → ℝ} (hψ : ODE.IsClassKInf ψ) {t : ℝ}
    (ht : 0 ≤ t) :
    ODE.IsClassKInf (fun r : ℝ ↦ r + (t / 2) * ψ r) := by
  refine ⟨⟨continuousOn_id.add (continuousOn_const.mul hψ.isClassK.continuousOn),
    by simp [hψ.isClassK.map_zero], fun a ha b hb hab ↦ ?_⟩, ?_⟩
  · have hmono : ψ a ≤ ψ b := hψ.isClassK.monotoneOn ha hb hab.le
    have hmul : (t / 2) * ψ a ≤ (t / 2) * ψ b :=
      mul_le_mul_of_nonneg_left hmono (by linarith)
    linarith
  · refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [eventually_ge_atTop (max B 0)] with r hr
    have hr0 : 0 ≤ r := (le_max_right B 0).trans hr
    have hψ_nn : 0 ≤ (t / 2) * ψ r := mul_nonneg (by linarith) (hψ.isClassK.nonneg hr0)
    linarith [le_max_left B 0]

private noncomputable def lyapunovDecayKL {ψ : ℝ → ℝ} (hψ : ODE.IsClassKInf ψ)
    (r t : ℝ) : ℝ :=
  if ht : 0 ≤ t then invClassKInf (fun u ↦ u + (t / 2) * ψ u) (isClassKInf_id_add_half_mul hψ ht) r
  else 0

private lemma lyapunovDecayKL_of_nonneg {ψ : ℝ → ℝ} (hψ : ODE.IsClassKInf ψ) {r t : ℝ}
    (ht : 0 ≤ t) :
    lyapunovDecayKL hψ r t =
      invClassKInf (fun u ↦ u + (t / 2) * ψ u) (isClassKInf_id_add_half_mul hψ ht) r :=
  dite_eq_left ht

private lemma isClassKL_lyapunovDecayKL {ψ : ℝ → ℝ} (hψ : ODE.IsClassKInf ψ) :
    ODE.IsClassKL (lyapunovDecayKL hψ) := by
  refine ⟨fun t ht ↦ ?_, fun r hr ↦ ⟨fun t₁ ht₁ t₂ ht₂ ht12 ↦ ?_, ?_⟩⟩
  · have heq : (fun u ↦ lyapunovDecayKL hψ u t) =
        invClassKInf (fun u ↦ u + (t / 2) * ψ u) (isClassKInf_id_add_half_mul hψ ht) :=
      funext fun u ↦ lyapunovDecayKL_of_nonneg hψ ht
    rw [heq]
    exact (isClassKInf_invClassKInf (isClassKInf_id_add_half_mul hψ ht)).isClassK
  · have hr0 : 0 ≤ r := hr
    have ht₁0 : 0 ≤ t₁ := ht₁
    have ht₂0 : 0 ≤ t₂ := ht₂
    have hy₂_nn : 0 ≤ lyapunovDecayKL hψ r t₂ := by
      rw [lyapunovDecayKL_of_nonneg hψ ht₂0]
      exact invClassKInf_mem_Ici _ hr0
    have hφ₂ : lyapunovDecayKL hψ r t₂ + (t₂ / 2) * ψ (lyapunovDecayKL hψ r t₂) = r := by
      rw [lyapunovDecayKL_of_nonneg hψ ht₂0]
      exact apply_invClassKInf (isClassKInf_id_add_half_mul hψ ht₂0) hr0
    have hφ₁_le : lyapunovDecayKL hψ r t₂ + (t₁ / 2) * ψ (lyapunovDecayKL hψ r t₂) ≤ r := by
      have hψ_nn : 0 ≤ ψ (lyapunovDecayKL hψ r t₂) := hψ.isClassK.nonneg hy₂_nn
      have hmul : (t₁ / 2) * ψ (lyapunovDecayKL hψ r t₂) ≤
          (t₂ / 2) * ψ (lyapunovDecayKL hψ r t₂) :=
        mul_le_mul_of_nonneg_right (by linarith) hψ_nn
      linarith
    have hφ₁ : lyapunovDecayKL hψ r t₁ + (t₁ / 2) * ψ (lyapunovDecayKL hψ r t₁) = r := by
      rw [lyapunovDecayKL_of_nonneg hψ ht₁0]
      exact apply_invClassKInf (isClassKInf_id_add_half_mul hψ ht₁0) hr0
    have hy₁_nn : 0 ≤ lyapunovDecayKL hψ r t₁ := by
      rw [lyapunovDecayKL_of_nonneg hψ ht₁0]
      exact invClassKInf_mem_Ici _ hr0
    exact (isClassKInf_id_add_half_mul hψ ht₁0).isClassK.le_of_apply_le hy₂_nn hy₁_nn
      (by linarith)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · refine ⟨0, fun t ht ↦ ?_⟩
      have h0 : lyapunovDecayKL hψ 0 t = 0 := by
        rw [lyapunovDecayKL_of_nonneg hψ ht]
        exact invClassKInf_zero _
      simpa [h0, Real.dist_eq] using hε
    · have hψε : 0 < ψ ε := hψ.isClassK.pos hε
      let T : ℝ := 2 * r / ψ ε + 1
      have hT : 0 < T := by positivity
      refine ⟨T, fun t ht ↦ ?_⟩
      have ht0 : 0 ≤ t := hT.le.trans ht
      have hy_nn : 0 ≤ lyapunovDecayKL hψ r t := by
        rw [lyapunovDecayKL_of_nonneg hψ ht0]
        exact invClassKInf_mem_Ici _ hr
      have hφ_y : lyapunovDecayKL hψ r t + (t / 2) * ψ (lyapunovDecayKL hψ r t) = r := by
        rw [lyapunovDecayKL_of_nonneg hψ ht0]
        exact apply_invClassKInf (isClassKInf_id_add_half_mul hψ ht0) hr
      have hmul : 2 * r < t * ψ ε := by
        have h1 : 2 * r / ψ ε < t := by dsimp [T] at ht; linarith
        exact (div_lt_iff₀ hψε).mp h1
      have hφ_lt : lyapunovDecayKL hψ r t + (t / 2) * ψ (lyapunovDecayKL hψ r t) <
          ε + (t / 2) * ψ ε := by
        linarith
      have hlt := (isClassKInf_id_add_half_mul hψ ht0).isClassK.lt_of_apply_lt hy_nn hε.le hφ_lt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy_nn]
      exact hlt

private lemma scalar_sublevel_invariant {ψ : ℝ → ℝ} (hψ : ODE.IsClassKInf ψ)
    {v : ℕ → ℝ} {s : ℕ → ℝ} {k : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hv_nn : ∀ m ≤ k, 0 ≤ v m)
    (hs_bound : ∀ m < k, s m ≤ d)
    (hstep : ∀ m < k, v (m + 1) ≤ v m - ψ (v m) + s m)
    {j : ℕ} (hvj : v j ≤ invClassKInf ψ hψ (2 * d) + d) :
    ∀ m, j ≤ m → m ≤ k → v m ≤ invClassKInf ψ hψ (2 * d) + d := by
  let c : ℝ := invClassKInf ψ hψ (2 * d)
  have hc0 : 0 ≤ c := invClassKInf_mem_Ici hψ (by linarith)
  have hψc : ψ c = 2 * d := apply_invClassKInf hψ (by linarith)
  intro m hjm hmk
  induction m, hjm using Nat.le_induction with
  | base => exact hvj
  | succ m _ ih =>
    have hmk' : m < k := Nat.lt_of_succ_le hmk
    have hvm : v m ≤ c + d := ih hmk'.le
    have hsm : s m ≤ d := hs_bound m hmk'
    have hst : v (m + 1) ≤ v m - ψ (v m) + s m := hstep m hmk'
    rcases le_or_gt (v m) c with hle | hgt
    · have hψ_nn : 0 ≤ ψ (v m) := hψ.isClassK.nonneg (hv_nn m hmk'.le)
      linarith
    · have hψ_gt : 2 * d < ψ (v m) := by
        simpa [hψc] using hψ.isClassK.strictMonoOn hc0 (hv_nn m hmk'.le) hgt
      linarith

private lemma scalar_decrease_chain {ψ : ℝ → ℝ} (hψ : ODE.IsClassKInf ψ)
    {v : ℕ → ℝ} {s : ℕ → ℝ} {k : ℕ} {d : ℝ} (hd : 0 ≤ d)
    (hv_nn : ∀ m ≤ k, 0 ≤ v m)
    (hs_bound : ∀ m < k, s m ≤ d)
    (hstep : ∀ m < k, v (m + 1) ≤ v m - ψ (v m) + s m)
    (habove : ∀ m ≤ k, invClassKInf ψ hψ (2 * d) + d < v m) :
    v k + ((k : ℝ) / 2) * ψ (v k) ≤ v 0 := by
  let c : ℝ := invClassKInf ψ hψ (2 * d)
  have hc0 : 0 ≤ c := invClassKInf_mem_Ici hψ (by linarith)
  have hψc : ψ c = 2 * d := apply_invClassKInf hψ (by linarith)
  have hhalf : ∀ m < k, v (m + 1) ≤ v m - (1 / 2) * ψ (v m) := fun m hm ↦ by
    have hvm_gt : c < v m := lt_of_le_of_lt (by linarith) (habove m hm.le)
    have hψ_gt : 2 * d < ψ (v m) := by
      simpa [hψc] using hψ.isClassK.strictMonoOn hc0 (hv_nn m hm.le) hvm_gt
    have hsm : s m ≤ d := hs_bound m hm
    have hst : v (m + 1) ≤ v m - ψ (v m) + s m := hstep m hm
    linarith
  have hantitone : ∀ m ≤ k, v k ≤ v m := by
    have hstep_le : ∀ n < k, v (n + 1) ≤ v n := fun n hn ↦ by
      have hψ_nn : 0 ≤ ψ (v n) := hψ.isClassK.nonneg (hv_nn n hn.le)
      linarith [hhalf n hn]
    have hadd : ∀ m d', m + d' ≤ k → v (m + d') ≤ v m := by
      intro m d'
      induction d' with
      | zero => intro _; simp
      | succ d' ih =>
        intro hle
        have hlt : m + d' < k := by omega
        exact (hstep_le (m + d') hlt).trans (ih hlt.le)
    intro m hm
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le hm
    simpa [hd'] using hadd m d' (hd' ▸ le_rfl)
  have hsum : ∀ n ≤ k, v n + ((n : ℝ) / 2) * ψ (v k) ≤ v 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hn' : n < k := Nat.lt_of_succ_le hn
      have hih := ih hn'.le
      have hψ_le : ψ (v k) ≤ ψ (v n) :=
        hψ.isClassK.monotoneOn (hv_nn k le_rfl) (hv_nn n hn'.le) (hantitone n hn'.le)
      have hhalf_n := hhalf n hn'
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      linarith
  exact hsum k le_rfl

/-- **Jiang–Wang discrete-time ISS Lyapunov theorem (regional form)**: if `V : E → ℝ` is a
discrete-time ISS Lyapunov function on `X` with respect to `𝕎`, then `f` is discrete-time ISS on
`X` with respect to `𝕎`. -/
theorem isDiscreteISSOn_of_lyapunov {E W : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup W] {f : E → W → E} {X : Set E} {𝕎 : Set W} {V : E → ℝ}
    (hV : IsDiscreteISSLyapunovOn f X 𝕎 V) :
    IsDiscreteISSOn f X 𝕎 := by
  classical
  obtain ⟨hrpi, α₁, α₂, α₃, σ, hα₁, hα₂, hα₃, hσ, hsand, hdiss⟩ := hV
  let α₁_inv := invClassKInf α₁ hα₁
  let α₂_inv := invClassKInf α₂ hα₂
  have hα₁_inv : ODE.IsClassKInf α₁_inv := isClassKInf_invClassKInf hα₁
  have hα₂_inv : ODE.IsClassKInf α₂_inv := isClassKInf_invClassKInf hα₂
  let ψ : ℝ → ℝ := α₃ ∘ α₂_inv
  have hψ : ODE.IsClassKInf ψ := hα₃.comp hα₂_inv
  let ψ_inv := invClassKInf ψ hψ
  have hψ_inv : ODE.IsClassKInf ψ_inv := isClassKInf_invClassKInf hψ
  let β_V := lyapunovDecayKL hψ
  have hβ_V : ODE.IsClassKL β_V := isClassKL_lyapunovDecayKL hψ
  let β : ℝ → ℝ → ℝ := fun r t ↦ α₁_inv (2 * β_V (α₂ r) t)
  let γ : ℝ → ℝ := fun s ↦ α₁_inv (2 * (ψ_inv (2 * σ s) + σ s))
  have hβ : ODE.IsClassKL β :=
    (hβ_V.comp_left hα₂.isClassK).const_mul (by norm_num) |>.comp_outer hα₁_inv.isClassK
  have hγ : ODE.IsClassK γ := by
    have h2σ : ODE.IsClassK (fun s ↦ 2 * σ s) := hσ.const_mul (by norm_num)
    have hsum : ODE.IsClassK (fun s ↦ ψ_inv (2 * σ s) + σ s) :=
      (hψ_inv.isClassK.comp h2σ).add hσ
    exact hα₁_inv.isClassK.comp (hsum.const_mul (by norm_num))
  refine ⟨β, γ, hβ, hγ, fun x₀ w hx₀ hw k ↦ ?_⟩
  have htraj_mem : ∀ m : ℕ, discreteDisturbanceTraj f x₀ w m ∈ X := by
    intro m
    induction m with
    | zero => exact hx₀
    | succ m ih => exact hrpi.2 _ ih _ (hw m)
  let v : ℕ → ℝ := fun m ↦ V (discreteDisturbanceTraj f x₀ w m)
  let s : ℕ → ℝ := fun m ↦ σ ‖w m‖
  let d : ℝ := σ (disturbanceSup w k)
  have hd_nn : 0 ≤ d := hσ.nonneg (disturbanceSup_nonneg w k)
  have hv_nn : ∀ m ≤ k, 0 ≤ v m := fun m _ ↦
    (hα₁.isClassK.nonneg (norm_nonneg _)).trans (hsand _ (htraj_mem m)).1
  have hs_bound : ∀ m < k, s m ≤ d := fun m hm ↦
    hσ.monotoneOn (norm_nonneg _) (disturbanceSup_nonneg w k) (norm_le_disturbanceSup w hm)
  have hstep : ∀ m < k, v (m + 1) ≤ v m - ψ (v m) + s m := fun m _ ↦ by
    let xm := discreteDisturbanceTraj f x₀ w m
    have hxm : xm ∈ X := htraj_mem m
    have hVxm_nn : 0 ≤ V xm := (hα₁.isClassK.nonneg (norm_nonneg _)).trans (hsand xm hxm).1
    have hinv_le : α₂_inv (V xm) ≤ ‖xm‖ :=
      invClassKInf_le_of_apply_ge hα₂ hVxm_nn (norm_nonneg xm) (hsand xm hxm).2
    have hψ_le : ψ (V xm) ≤ α₃ ‖xm‖ :=
      hα₃.isClassK.monotoneOn (invClassKInf_mem_Ici hα₂ hVxm_nn) (norm_nonneg xm) hinv_le
    have hd := hdiss xm hxm (w m) (hw m)
    change v (m + 1) - v m ≤ -α₃ ‖xm‖ + s m at hd
    linarith
  have hv_bound : v k ≤ β_V (α₂ ‖x₀‖) (k : ℝ) + (ψ_inv (2 * d) + d) := by
    by_cases hex : ∃ j ≤ k, v j ≤ ψ_inv (2 * d) + d
    · obtain ⟨j, hj, hvj⟩ := hex
      have hvk_le := scalar_sublevel_invariant hψ hd_nn hv_nn hs_bound hstep hvj k hj le_rfl
      have hβ_nn : 0 ≤ β_V (α₂ ‖x₀‖) (k : ℝ) :=
        hβ_V.nonneg (hα₂.isClassK.nonneg (norm_nonneg x₀)) (Nat.cast_nonneg k)
      linarith
    · push Not at hex
      have hchain := scalar_decrease_chain hψ hd_nn hv_nn hs_bound hstep hex
      have hv0_le : v 0 ≤ α₂ ‖x₀‖ := (hsand x₀ hx₀).2
      have hφ_le : v k + ((k : ℝ) / 2) * ψ (v k) ≤ α₂ ‖x₀‖ := hchain.trans hv0_le
      have hα₂_nn : 0 ≤ α₂ ‖x₀‖ := hα₂.isClassK.nonneg (norm_nonneg x₀)
      have hinv := le_invClassKInf_of_le (isClassKInf_id_add_half_mul hψ (Nat.cast_nonneg k))
        (hv_nn k le_rfl) hα₂_nn hφ_le
      have hβ_eq : β_V (α₂ ‖x₀‖) (k : ℝ) =
          invClassKInf (fun u ↦ u + ((k : ℝ) / 2) * ψ u)
            (isClassKInf_id_add_half_mul hψ (Nat.cast_nonneg k)) (α₂ ‖x₀‖) :=
        lyapunovDecayKL_of_nonneg hψ (Nat.cast_nonneg k)
      have hB_nn : 0 ≤ ψ_inv (2 * d) + d :=
        add_nonneg (invClassKInf_mem_Ici hψ (by linarith)) hd_nn
      linarith
  have hβ_nn : 0 ≤ β_V (α₂ ‖x₀‖) (k : ℝ) :=
    hβ_V.nonneg (hα₂.isClassK.nonneg (norm_nonneg x₀)) (Nat.cast_nonneg k)
  have hB_nn : 0 ≤ ψ_inv (2 * d) + d :=
    add_nonneg (invClassKInf_mem_Ici hψ (by linarith)) hd_nn
  have hxk_le : ‖discreteDisturbanceTraj f x₀ w k‖ ≤
      α₁_inv (β_V (α₂ ‖x₀‖) (k : ℝ) + (ψ_inv (2 * d) + d)) :=
    le_invClassKInf_of_le hα₁ (norm_nonneg _) (add_nonneg hβ_nn hB_nn)
      ((hsand _ (htraj_mem k)).1.trans hv_bound)
  exact hxk_le.trans (invClassKInf_add_le hα₁ hβ_nn hB_nn)

/-- **Jiang–Wang discrete-time ISS Lyapunov theorem (global form)**: existence of a global
discrete-time ISS Lyapunov function implies `Dynamics.IsDiscreteISS`. -/
theorem isDiscreteISS_of_lyapunov {E W : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup W] {f : E → W → E} {V : E → ℝ}
    (hV : IsDiscreteISSLyapunov f V) :
    IsDiscreteISS f :=
  isDiscreteISSOn_of_lyapunov hV

end LyapunovToISS

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Active non-vacuity witness**: the linear contraction `f x w = (1 / 2) * x + w` on `ℝ`
admits the global quadratic ISS Lyapunov function `V x = x ^ 2` and is globally discrete-time ISS.
-/
private theorem exists_isDiscreteISS_linear_witness :
    ∃ (f : ℝ → ℝ → ℝ) (V : ℝ → ℝ),
      IsDiscreteISSLyapunov f V ∧ IsDiscreteISS f := by
  let f : ℝ → ℝ → ℝ := fun x w ↦ (1 / 2) * x + w
  let V : ℝ → ℝ := fun x ↦ x ^ 2
  have hV : IsDiscreteISSLyapunov f V := by
    rw [isDiscreteISSLyapunov_iff]
    refine ⟨fun r ↦ r ^ 2, fun r ↦ r ^ 2, fun r ↦ (1 / 2) * r ^ 2, fun r ↦ 2 * r ^ 2,
      ODE.isClassKInf_pow two_ne_zero, ODE.isClassKInf_pow two_ne_zero,
      (ODE.isClassKInf_pow two_ne_zero).const_mul (by norm_num),
      (ODE.isClassK_pow two_ne_zero).const_mul (by norm_num),
      fun x ↦ ⟨by simp [V], by simp [V]⟩, fun x w ↦ ?_⟩
    simp only [f, V, Real.norm_eq_abs, sq_abs]
    have hsq : 0 ≤ ((1 / 2 : ℝ) * x - w) ^ 2 := sq_nonneg _
    nlinarith
  exact ⟨f, V, hV, isDiscreteISS_of_lyapunov hV⟩

/-- **Unstable dynamics sharpness witness**: `f x w = 2 * x + w` on `ℝ` is not globally
discrete-time ISS (`|discreteDisturbanceTraj f 1 0 k| = 2 ^ k → ∞`). -/
private theorem exists_not_isDiscreteISS_unstable_witness :
    ∃ f : ℝ → ℝ → ℝ, ¬ IsDiscreteISS f := by
  let f : ℝ → ℝ → ℝ := fun x w ↦ 2 * x + w
  let w₀ : ℕ → ℝ := fun _ ↦ 0
  refine ⟨f, fun hiss ↦ ?_⟩
  obtain ⟨β, γ, hβ, hγ, hbound⟩ := isDiscreteISS_iff.mp hiss
  have htraj : ∀ k : ℕ, discreteDisturbanceTraj f 1 w₀ k = (2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [f]
    | succ k ih => simp [f, w₀, ih, pow_succ']
  have hsup : ∀ k : ℕ, disturbanceSup w₀ k = 0 := fun k ↦ by
    refine le_antisymm (disturbanceSup_le _ le_rfl fun _ _ ↦ by simp [w₀])
      (disturbanceSup_nonneg _ k)
  have htend : Tendsto (fun k : ℕ ↦ β ‖(1 : ℝ)‖ (k : ℝ)) atTop (𝓝 0) :=
    (hβ.tendsto_right (norm_nonneg _)).comp tendsto_natCast_atTop_atTop
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend (Iio_mem_nhds zero_lt_one))
  have hle := hbound 1 w₀ K
  have hnorm : ‖discreteDisturbanceTraj f 1 w₀ K‖ = (2 : ℝ) ^ K := by
    rw [htraj K, Real.norm_eq_abs, abs_of_pos (pow_pos (by norm_num) K)]
  rw [hnorm, hsup K, hγ.map_zero, add_zero] at hle
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
  have hlt : β ‖(1 : ℝ)‖ (K : ℝ) < 1 := hK K le_rfl
  linarith

/-- **Properness sharpness witness for `α₃`**: with `V x = x ^ 2`, `α₁ r = α₂ r = r ^ 2`,
`α₃ r = r ^ 2 / (1 + r ^ 2) ∈ ODE.IsClassK \ ODE.IsClassKInf`, and `σ r = r ^ 2`, the system
`f x w = √(x ^ 2 - x ^ 2 / (1 + x ^ 2) + w ^ 2)` satisfies
`V (f x w) - V x ≤ -α₃ ‖x‖ + σ ‖w‖` for all `x, w : ℝ`, yet is not `IsDiscreteISS`. -/
theorem exists_not_isDiscreteISS_of_bounded_classK_decay :
    ∃ (f : ℝ → ℝ → ℝ) (V α₁ α₂ α₃ σ : ℝ → ℝ),
      ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧ ODE.IsClassK α₃ ∧ ¬ ODE.IsClassKInf α₃ ∧
      ODE.IsClassK σ ∧
      (∀ x : ℝ, α₁ ‖x‖ ≤ V x ∧ V x ≤ α₂ ‖x‖) ∧
      (∀ x w : ℝ, V (f x w) - V x ≤ -α₃ ‖x‖ + σ ‖w‖) ∧
      ¬ IsDiscreteISS f := by
  let f : ℝ → ℝ → ℝ := fun x w ↦ √(x ^ 2 - x ^ 2 / (1 + x ^ 2) + w ^ 2)
  let V : ℝ → ℝ := fun x ↦ x ^ 2
  let α₁ : ℝ → ℝ := fun r ↦ r ^ 2
  let α₂ : ℝ → ℝ := fun r ↦ r ^ 2
  let α₃ : ℝ → ℝ := fun r ↦ r ^ 2 / (1 + r ^ 2)
  let σ : ℝ → ℝ := fun r ↦ r ^ 2
  have hrad_nn : ∀ x w : ℝ, 0 ≤ x ^ 2 - x ^ 2 / (1 + x ^ 2) + w ^ 2 := fun x w ↦ by
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hdiv : x ^ 2 / (1 + x ^ 2) ≤ x ^ 2 := by
      rw [div_le_iff₀ hpos]
      nlinarith [sq_nonneg x]
    linarith [sq_nonneg w]
  have hα₃_k : ODE.IsClassK α₃ := by
    refine ⟨?_, by simp [α₃], fun a ha b hb hab ↦ ?_⟩
    · refine ContinuousOn.div (continuousOn_id.pow 2)
        (continuousOn_const.add (continuousOn_id.pow 2)) fun r _ ↦ by positivity
    · have ha1 : 0 < 1 + a ^ 2 := by positivity
      have hb1 : 0 < 1 + b ^ 2 := by positivity
      rw [div_lt_div_iff₀ ha1 hb1]
      have hsq : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha two_ne_zero
      nlinarith
  have hα₃_not_kinf : ¬ ODE.IsClassKInf α₃ := fun hinf ↦ by
    obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hinf.tendsto_atTop.eventually_ge_atTop 2)
    have h2 : 2 ≤ α₃ (max R 0) := hR _ (le_max_left R 0)
    have hpos : 0 < 1 + (max R 0) ^ 2 := by positivity
    have hlt : α₃ (max R 0) < 1 := by
      rw [div_lt_one hpos]
      linarith
    linarith
  have hnot_iss : ¬ IsDiscreteISS f := fun hiss ↦ by
    obtain ⟨β, γ, hβ, hγ, hbound⟩ := isDiscreteISS_iff.mp hiss
    let w : ℕ → ℝ := fun _ ↦ 2
    have hstep_ge : ∀ k : ℕ,
        3 * (k : ℝ) ≤ (discreteDisturbanceTraj f 0 w k) ^ 2 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        let xk := discreteDisturbanceTraj f 0 w k
        have hsq_eq : (f xk (w k)) ^ 2 = xk ^ 2 - xk ^ 2 / (1 + xk ^ 2) + (w k) ^ 2 :=
          Real.sq_sqrt (hrad_nn xk (w k))
        have hpos : 0 < 1 + xk ^ 2 := by positivity
        have hdiv : xk ^ 2 / (1 + xk ^ 2) ≤ 1 := by
          rw [div_le_one hpos]
          linarith
        have hw2 : (w k) ^ 2 = 4 := by norm_num [w]
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [discreteDisturbanceTraj_succ, hsq_eq, hw2, hcast]
        linarith
    have hsup_le : ∀ k : ℕ, disturbanceSup w k ≤ 2 := fun k ↦
      disturbanceSup_le w (by norm_num) fun _ _ ↦ by norm_num [w]
    obtain ⟨K, hK⟩ := exists_nat_gt ((γ 2 + 1) ^ 2 / 3)
    have hle := hbound 0 w K
    have hβ0 : β ‖(0 : ℝ)‖ (K : ℝ) = 0 := by
      simp [hβ.map_zero_left (Nat.cast_nonneg K)]
    have hγ_le : γ (disturbanceSup w K) ≤ γ 2 :=
      hγ.monotoneOn (disturbanceSup_nonneg w K) (by norm_num) (hsup_le K)
    rw [hβ0, zero_add] at hle
    have hnorm_le : ‖discreteDisturbanceTraj f 0 w K‖ ≤ γ 2 := hle.trans hγ_le
    have hsq_le : (discreteDisturbanceTraj f 0 w K) ^ 2 ≤ (γ 2) ^ 2 := by
      have habs : |discreteDisturbanceTraj f 0 w K| ≤ γ 2 := by
        simpa [Real.norm_eq_abs] using hnorm_le
      nlinarith [abs_nonneg (discreteDisturbanceTraj f 0 w K),
        sq_abs (discreteDisturbanceTraj f 0 w K)]
    have h3K : (γ 2 + 1) ^ 2 < 3 * (K : ℝ) := by linarith
    have hγ_nn : 0 ≤ γ 2 := hγ.nonneg (by norm_num)
    nlinarith [hstep_ge K]
  refine ⟨f, V, α₁, α₂, α₃, σ, ODE.isClassKInf_pow two_ne_zero, ODE.isClassKInf_pow two_ne_zero,
    hα₃_k, hα₃_not_kinf, ODE.isClassK_pow two_ne_zero, fun x ↦ ⟨by simp [α₁, V], by simp [α₂, V]⟩,
    fun x w ↦ ?_, hnot_iss⟩
  simp only [f, V, α₃, σ, Real.norm_eq_abs, sq_abs]
  rw [Real.sq_sqrt (hrad_nn x w)]
  linarith

end Witnesses

end Dynamics
