module

public import PaperLib.Dynamics.Semigroup.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Non-Autonomous Evolution Processes and Pullback Attractors

Time-dependent forcing or parametric modulation replaces autonomous semigroups $S_t$ by
two-parameter evolution processes $U(t, s) : H \to H$ ($s \le t$) obeying the cocycle law
$U(t, \tau) \circ U(\tau, s) = U(t, s)$. Pulling initial states back to release times $s = t - \tau$
as $\tau \to +\infty$ stabilizes onto a compact family $A(t) \subseteq H$ satisfying strict cocycle
invariance $U(t, s)(A(s)) = A(t)$, uniquely determined within past-bounded subset families.

## Main declarations

- `Dynamics.Semigroup.IsEvolutionProcess`, `Dynamics.Semigroup.IsProcessForwardInvariant`,
  `Dynamics.Semigroup.IsProcessStrictlyInvariant`, `Dynamics.Semigroup.IsCompleteProcessTrajectory`.
- `Dynamics.Semigroup.IsPastBoundedFamily`, `Dynamics.Semigroup.PullbackAttracts`,
  `Dynamics.Semigroup.pullbackOmegaLimit`, `Dynamics.Semigroup.PullbackAbsorbs`,
  `Dynamics.Semigroup.IsCompactPullbackAttractor`.
- `Dynamics.Semigroup.autonomousProcess`,
  `Dynamics.Semigroup.isProcessStrictlyInvariant_iff_forall_exists_trajectory`,
  `Dynamics.Semigroup.mem_pullbackOmegaLimit_iff_seq`,
  `Dynamics.Semigroup.IsCompactPullbackAttractor.eq_of_isCompactPullbackAttractor`.
- `Dynamics.Semigroup.isCompactPullbackAttractor_pullbackOmegaLimit`,
  `Dynamics.Semigroup.existsUnique_isCompactPullbackAttractor`,
  `Dynamics.Semigroup.IsCompactPullbackAttractor.eq_pastBounded_completeTrajectories`,
  `Dynamics.Semigroup.isCompactPullbackAttractor_const_autonomousProcess_iff`.
- `Dynamics.Semigroup.forcedLinearProcess`, `Dynamics.Semigroup.hasDerivAt_forcedLinearProcess`,
  `Dynamics.Semigroup.isCompactPullbackAttractor_forcedLinearProcess`,
  `Dynamics.Semigroup.not_isCompactPullbackAttractor_const_forcedLinearProcess_sin`,
  `Dynamics.Semigroup.not_isProcessForwardInvariant_const_forcedLinearProcess_sin`,
  `Dynamics.Semigroup.not_isProcessStrictlyInvariant_const_forcedLinearProcess_sin`,
  `Dynamics.Semigroup.not_isProcessStrictlyInvariant_const_zero_forcedLinearProcess_sin`.

## References

* Sang-Mun Kim, Hyong-Chol O, *Conditions for Bifurcations in a Non-Autonomous Scalar
  Differential Equation*, arXiv:1311.1812 (2013) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Evolution processes, cocycle-invariant families, and complete trajectories -/

section ProcessSet

open Set

variable {H : Type*}

/-- A subset family $A : \mathbb{R} \to \mathcal{P}(H)$ is process forward-invariant under
$U : \mathbb{R} \to \mathbb{R} \to H \to H$ if $U(t, s)(A(s)) \subseteq A(t)$ for all $s \le t$. -/
def IsProcessForwardInvariant (U : ℝ → ℝ → H → H) (A : ℝ → Set H) : Prop :=
  ∀ ⦃s t : ℝ⦄, s ≤ t → U t s '' A s ⊆ A t

lemma isProcessForwardInvariant_def :
    IsProcessForwardInvariant (H := H) = fun U A ↦ ∀ ⦃s t : ℝ⦄, s ≤ t → U t s '' A s ⊆ A t := rfl

@[simp, grind =]
lemma isProcessForwardInvariant_iff {U : ℝ → ℝ → H → H} {A : ℝ → Set H} :
    IsProcessForwardInvariant U A ↔ ∀ ⦃s t : ℝ⦄, s ≤ t → U t s '' A s ⊆ A t := Iff.rfl

/-- A subset family $A : \mathbb{R} \to \mathcal{P}(H)$ is process strictly invariant under
$U : \mathbb{R} \to \mathbb{R} \to H \to H$ if $U(t, s)(A(s)) = A(t)$ for all $s \le t$. -/
def IsProcessStrictlyInvariant (U : ℝ → ℝ → H → H) (A : ℝ → Set H) : Prop :=
  ∀ ⦃s t : ℝ⦄, s ≤ t → U t s '' A s = A t

lemma isProcessStrictlyInvariant_def :
    IsProcessStrictlyInvariant (H := H) = fun U A ↦ ∀ ⦃s t : ℝ⦄, s ≤ t → U t s '' A s = A t := rfl

@[simp, grind =]
lemma isProcessStrictlyInvariant_iff {U : ℝ → ℝ → H → H} {A : ℝ → Set H} :
    IsProcessStrictlyInvariant U A ↔ ∀ ⦃s t : ℝ⦄, s ≤ t → U t s '' A s = A t := Iff.rfl

/-- Every process strictly invariant subset family is process forward-invariant. -/
lemma IsProcessStrictlyInvariant.isProcessForwardInvariant {U : ℝ → ℝ → H → H} {A : ℝ → Set H}
    (hA : IsProcessStrictlyInvariant U A) : IsProcessForwardInvariant U A :=
  fun _ _ hst ↦ (hA hst).subset

/-- A curve $\gamma : \mathbb{R} \to H$ is a complete process trajectory of
$U : \mathbb{R} \to \mathbb{R} \to H \to H$ if $U(t, s)(\gamma(s)) = \gamma(t)$ for all $s \le t$.
-/
def IsCompleteProcessTrajectory (U : ℝ → ℝ → H → H) (γ : ℝ → H) : Prop :=
  ∀ ⦃s t : ℝ⦄, s ≤ t → U t s (γ s) = γ t

lemma isCompleteProcessTrajectory_def :
    IsCompleteProcessTrajectory (H := H) = fun U γ ↦ ∀ ⦃s t : ℝ⦄, s ≤ t → U t s (γ s) = γ t := rfl

@[simp, grind =]
lemma isCompleteProcessTrajectory_iff {U : ℝ → ℝ → H → H} {γ : ℝ → H} :
    IsCompleteProcessTrajectory U γ ↔ ∀ ⦃s t : ℝ⦄, s ≤ t → U t s (γ s) = γ t := Iff.rfl

lemma IsCompleteProcessTrajectory.isProcessStrictlyInvariant_singleton {U : ℝ → ℝ → H → H}
    {γ : ℝ → H} (hγ : IsCompleteProcessTrajectory U γ) :
    IsProcessStrictlyInvariant U (fun t ↦ {γ t}) :=
  fun _ _ hst ↦ by rw [image_singleton, hγ hst]

/-- Non-tautology witness: on any nontrivial type $H$, there exists a curve that is not a complete
process trajectory of the identity process. -/
theorem exists_not_isCompleteProcessTrajectory [Nontrivial H] :
    ∃ γ : ℝ → H, ¬ IsCompleteProcessTrajectory (fun (_ _ : ℝ) (y : H) ↦ y) γ := by
  classical
  rcases exists_pair_ne H with ⟨x, y, hxy⟩
  exact ⟨fun t ↦ if t ≤ 0 then x else y,
    fun h ↦ hxy (by simpa [zero_le_one.not_gt] using h (zero_le_one : (0 : ℝ) ≤ 1))⟩

/-- A subset family $B : \mathbb{R} \to \mathcal{P}(H)$ pullback absorbs
$D : \mathbb{R} \to \mathcal{P}(H)$ under $U$ if for every $t \in \mathbb{R}$ there exists
$\tau_0 \ge 0$ such that $U(t, t - \tau)(D(t - \tau)) \subseteq B(t)$ for all $\tau \ge \tau_0$. -/
def PullbackAbsorbs (U : ℝ → ℝ → H → H) (B D : ℝ → Set H) : Prop :=
  ∀ t : ℝ, ∃ τ₀ ≥ (0 : ℝ), ∀ ⦃τ : ℝ⦄, τ₀ ≤ τ → U t (t - τ) '' D (t - τ) ⊆ B t

lemma pullbackAbsorbs_def :
    PullbackAbsorbs (H := H) =
      fun U B D ↦ ∀ t : ℝ, ∃ τ₀ ≥ (0 : ℝ), ∀ ⦃τ : ℝ⦄, τ₀ ≤ τ → U t (t - τ) '' D (t - τ) ⊆ B t :=
  rfl

@[simp, grind =]
lemma pullbackAbsorbs_iff {U : ℝ → ℝ → H → H} {B D : ℝ → Set H} :
    PullbackAbsorbs U B D ↔
      ∀ t : ℝ, ∃ τ₀ ≥ (0 : ℝ), ∀ ⦃τ : ℝ⦄, τ₀ ≤ τ → U t (t - τ) '' D (t - τ) ⊆ B t := Iff.rfl

/-- The autonomous two-parameter family $U_S(t, s)(x) = S_{t - s}(x)$ associated to
$S : \mathbb{R} \to H \to H$. -/
def autonomousProcess (S : ℝ → H → H) (t s : ℝ) (x : H) : H := S (t - s) x

lemma autonomousProcess_def (S : ℝ → H → H) : autonomousProcess S = fun t s x ↦ S (t - s) x := rfl

@[simp, grind =]
lemma autonomousProcess_apply (S : ℝ → H → H) (t s : ℝ) (x : H) :
    autonomousProcess S t s x = S (t - s) x := rfl

/-- **Process backward lifting equivalence**: assuming $U(t, t)(x) = x$ and
$U(t, \tau)(U(\tau, s)(x)) = U(t, s)(x)$ for $s \le \tau \le t$, a family $A$ is process strictly
invariant under $U$ if and only if every $x \in A(t_0)$ extends to a complete process trajectory
$\gamma$ of $U$ with $\gamma(t_0) = x$ and $\gamma(r) \in A(r)$ for all $r \in \mathbb{R}$. -/
theorem isProcessStrictlyInvariant_iff_forall_exists_trajectory {U : ℝ → ℝ → H → H}
    (h_id : ∀ t x, U t t x = x)
    (h_trans : ∀ ⦃s τ t : ℝ⦄, s ≤ τ → τ ≤ t → ∀ x, U t τ (U τ s x) = U t s x)
    {A : ℝ → Set H} :
    IsProcessStrictlyInvariant U A ↔
      ∀ (t₀ : ℝ), ∀ x ∈ A t₀, ∃ γ : ℝ → H,
        IsCompleteProcessTrajectory U γ ∧ γ t₀ = x ∧ ∀ r : ℝ, γ r ∈ A r := by
  constructor
  · intro hA t₀ x hx
    classical
    have h_pre : ∀ (n : ℕ), ∀ w ∈ A (t₀ - (n : ℝ)),
        ∃ w' ∈ A (t₀ - ((n + 1 : ℕ) : ℝ)),
          U (t₀ - (n : ℝ)) (t₀ - ((n + 1 : ℕ) : ℝ)) w' = w := fun n w hw ↦ by
      have hle : t₀ - ((n + 1 : ℕ) : ℝ) ≤ t₀ - (n : ℝ) := by push_cast; linarith
      rw [← hA hle] at hw; exact hw
    let step : ∀ k : ℕ, H → H := fun k wk ↦
      if hwk : wk ∈ A (t₀ - (k : ℝ)) then (h_pre k wk hwk).choose else wk
    let z : ℕ → H := fun n ↦ Nat.recOn n x step
    have hz_succ : ∀ k : ℕ, z (k + 1) = step k (z k) := fun _ ↦ rfl
    have hz_mem : ∀ n : ℕ, z n ∈ A (t₀ - (n : ℝ)) := fun n ↦ by
      induction n with
      | zero => simpa [z] using hx
      | succ k ih =>
        rw [hz_succ]; simp only [step, ih, ↓reduceDIte]; exact (h_pre k _ ih).choose_spec.1
    have hz_step : ∀ n : ℕ, U (t₀ - (n : ℝ)) (t₀ - ((n + 1 : ℕ) : ℝ)) (z (n + 1)) = z n :=
      fun n ↦ by
        rw [hz_succ]; simp only [step, hz_mem n, ↓reduceDIte]
        exact (h_pre n _ (hz_mem n)).choose_spec.2
    have hz_le : ∀ {n m : ℕ}, n ≤ m → U (t₀ - (n : ℝ)) (t₀ - (m : ℝ)) (z m) = z n := by
      intro n m hnm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      induction k with
      | zero => simp [h_id]
      | succ j ih =>
        rw [← Nat.add_assoc]
        have h₁ : t₀ - ((n + j + 1 : ℕ) : ℝ) ≤ t₀ - ((n + j : ℕ) : ℝ) := by push_cast; linarith
        have h₂ : t₀ - ((n + j : ℕ) : ℝ) ≤ t₀ - (n : ℝ) := by push_cast; linarith
        rw [← h_trans h₁ h₂, hz_step (n + j), ih (Nat.le_add_right n j)]
    let N : ℝ → ℕ := fun r ↦ ⌈max (t₀ - r) 0⌉₊
    have hN_le : ∀ r : ℝ, t₀ - (N r : ℝ) ≤ r := fun r ↦ by
      linarith [(le_max_left (t₀ - r) 0).trans (Nat.le_ceil _)]
    let γ : ℝ → H := fun r ↦ U r (t₀ - (N r : ℝ)) (z (N r))
    have hγ_coarse : ∀ (r : ℝ) {M : ℕ}, N r ≤ M → U r (t₀ - (M : ℝ)) (z M) = γ r := fun r M hM ↦ by
      rw [← h_trans (by linarith [Nat.cast_le (α := ℝ).mpr hM]) (hN_le r), hz_le hM]
    refine ⟨γ, fun s t hst ↦ ?_, by simp [γ, N, z, h_id],
      fun r ↦ hA (hN_le r) ▸ ⟨z (N r), hz_mem (N r), rfl⟩⟩
    have hMs : t₀ - (max (N s) (N t) : ℕ) ≤ s := by
      linarith [hN_le s, Nat.cast_le (α := ℝ).mpr (le_max_left (N s) (N t))]
    rw [← hγ_coarse s (le_max_left (N s) (N t)), ← hγ_coarse t (le_max_right (N s) (N t)),
      h_trans hMs hst]
  · intro hlift s t hst
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rcases hlift s x hx with ⟨γ, hγ, rfl, hγA⟩
      exact hγ hst ▸ hγA t
    · intro y hy
      rcases hlift t y hy with ⟨γ, hγ, rfl, hγA⟩
      exact ⟨γ s, hγA s, hγ hst⟩

end ProcessSet

/-! ### Topological evolution processes and pullback $\omega$-limit sets -/

section ProcessTopological

open Set Filter Topology

variable {H : Type*} [TopologicalSpace H]

/-- A two-parameter family $U : \mathbb{R} \to \mathbb{R} \to H \to H$ on a topological space $H$
is an evolution process if $U(t, t)(x) = x$, $U(t, \tau)(U(\tau, s)(x)) = U(t, s)(x)$ for
$s \le \tau \le t$, and $U(t, s)$ is continuous for $s \le t$. -/
def IsEvolutionProcess (U : ℝ → ℝ → H → H) : Prop :=
  (∀ t x, U t t x = x) ∧
    (∀ ⦃s τ t : ℝ⦄, s ≤ τ → τ ≤ t → ∀ x, U t τ (U τ s x) = U t s x) ∧
    ∀ ⦃s t : ℝ⦄, s ≤ t → Continuous (U t s)

lemma isEvolutionProcess_def :
    IsEvolutionProcess (H := H) = fun U ↦
      (∀ t x, U t t x = x) ∧ (∀ ⦃s τ t : ℝ⦄, s ≤ τ → τ ≤ t → ∀ x, U t τ (U τ s x) = U t s x) ∧
        ∀ ⦃s t : ℝ⦄, s ≤ t → Continuous (U t s) := rfl

@[simp, grind =]
lemma isEvolutionProcess_iff {U : ℝ → ℝ → H → H} :
    IsEvolutionProcess U ↔
      (∀ t x, U t t x = x) ∧ (∀ ⦃s τ t : ℝ⦄, s ≤ τ → τ ≤ t → ∀ x, U t τ (U τ s x) = U t s x) ∧
        ∀ ⦃s t : ℝ⦄, s ≤ t → Continuous (U t s) := Iff.rfl

lemma IsEvolutionProcess.map_self {U : ℝ → ℝ → H → H} (hU : IsEvolutionProcess U)
    (t : ℝ) (x : H) : U t t x = x := hU.1 t x

lemma IsEvolutionProcess.map_trans {U : ℝ → ℝ → H → H} (hU : IsEvolutionProcess U)
    {s τ t : ℝ} (hsτ : s ≤ τ) (hτt : τ ≤ t) (x : H) : U t τ (U τ s x) = U t s x := hU.2.1 hsτ hτt x

lemma IsEvolutionProcess.continuous_map {U : ℝ → ℝ → H → H} (hU : IsEvolutionProcess U)
    {s t : ℝ} (hst : s ≤ t) : Continuous (U t s) := hU.2.2 hst

/-- The stationary identity family $(t, s, x) \mapsto x$ is an evolution process on $H$. -/
theorem isEvolutionProcess_id : IsEvolutionProcess (fun (_ _ : ℝ) (x : H) ↦ x) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ ↦ continuous_id⟩

/-- Non-tautology witness: on any nontrivial topological space $H$, there exists a two-parameter
map family that is not an evolution process. -/
theorem exists_not_isEvolutionProcess [Nontrivial H] :
    ∃ U : ℝ → ℝ → H → H, ¬ IsEvolutionProcess U := by
  rcases exists_pair_ne H with ⟨x, y, hxy⟩
  exact ⟨fun _ _ _ ↦ y, fun h ↦ hxy (h.map_self 0 x).symm⟩

/-- **Autonomous semigroup bridge**: for any continuous dynamical semigroup $S$ on $H$,
$U_S(t, s)(x) = S_{t - s}(x)$ is an evolution process on $H$. -/
theorem IsContinuousSemigroup.isEvolutionProcess_autonomousProcess {S : ℝ → H → H}
    (hS : IsContinuousSemigroup S) : IsEvolutionProcess (autonomousProcess S) := by
  refine ⟨fun t x ↦ by simp [hS.map_zero], fun s τ t hsτ hτt x ↦ ?_,
    fun s t hst ↦ hS.continuous_map (sub_nonneg.mpr hst)⟩
  simp only [autonomousProcess_apply]
  rw [← hS.map_add (sub_nonneg.mpr hτt) (sub_nonneg.mpr hsτ) x, sub_add_sub_cancel]

/-- The pullback $\omega$-limit set
$\omega_{\mathrm{pb}}(D, t) = \bigcap_{T \ge 0} \overline{\bigcup_{\tau \ge T}
U(t, t - \tau)(D(t - \tau))}$ of $D : \mathbb{R} \to \mathcal{P}(H)$ under $U$ at time $t$. -/
def pullbackOmegaLimit (U : ℝ → ℝ → H → H) (D : ℝ → Set H) (t : ℝ) : Set H :=
  ⋂ T ≥ (0 : ℝ), closure (⋃ τ ≥ T, U t (t - τ) '' D (t - τ))

lemma pullbackOmegaLimit_def (U : ℝ → ℝ → H → H) (D : ℝ → Set H) (t : ℝ) :
    pullbackOmegaLimit U D t = ⋂ T ≥ (0 : ℝ), closure (⋃ τ ≥ T, U t (t - τ) '' D (t - τ)) := rfl

/-- The pullback $\omega$-limit set $\omega_{\mathrm{pb}}(D, t)$ is closed for every $t$. -/
lemma isClosed_pullbackOmegaLimit (U : ℝ → ℝ → H → H) (D : ℝ → Set H) (t : ℝ) :
    IsClosed (pullbackOmegaLimit U D t) :=
  isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closure

/-- Monotonicity of `pullbackOmegaLimit` with respect to pointwise inclusion of subset families. -/
lemma pullbackOmegaLimit_mono (U : ℝ → ℝ → H → H) {D₁ D₂ : ℝ → Set H}
    (h : ∀ s, D₁ s ⊆ D₂ s) (t : ℝ) :
    pullbackOmegaLimit U D₁ t ⊆ pullbackOmegaLimit U D₂ t :=
  iInter₂_mono fun _ _ ↦ closure_mono (iUnion₂_mono fun τ _ ↦ image_mono (h (t - τ)))

/-- The pullback $\omega$-limit set of the constant empty family is empty at every time $t$. -/
@[simp, grind =]
lemma pullbackOmegaLimit_empty (U : ℝ → ℝ → H → H) (t : ℝ) :
    pullbackOmegaLimit U (fun _ ↦ (∅ : Set H)) t = ∅ := by
  ext y; simp only [pullbackOmegaLimit_def, mem_iInter, image_empty, iUnion_empty, closure_empty,
    mem_empty_iff_false, imp_false, not_le, iff_false]
  exact fun h ↦ (h 0).false

lemma mem_pullbackOmegaLimit_of_tendsto {U : ℝ → ℝ → H → H} {D : ℝ → Set H} {t : ℝ}
    {τ : ℕ → ℝ} {x : ℕ → H} {y : H} (hτ : Tendsto τ atTop atTop)
    (hx : ∀ᶠ n in atTop, x n ∈ D (t - τ n))
    (hy : Tendsto (fun n ↦ U t (t - τ n) (x n)) atTop (𝓝 y)) :
    y ∈ pullbackOmegaLimit U D t := by
  rw [pullbackOmegaLimit_def, mem_iInter₂]
  intro T _
  refine mem_closure_of_tendsto hy ?_
  filter_upwards [hτ.eventually (eventually_ge_atTop T), hx] with n hτn hxn
  exact mem_iUnion₂.mpr ⟨τ n, hτn, x n, hxn, rfl⟩

end ProcessTopological

/-! ### Past-bounded universe, pullback attraction, and pseudometric sequential limits -/

section ProcessPseudoMetric

open Set Filter Topology Bornology Metric
open scoped ENNReal

variable {H : Type*} [PseudoMetricSpace H]

/-- A subset family $D : \mathbb{R} \to \mathcal{P}(H)$ in a pseudometric space $H$ is
past-bounded if $\bigcup_{s \le t} D(s)$ is bounded in $H$ for every $t \in \mathbb{R}$. -/
def IsPastBoundedFamily (D : ℝ → Set H) : Prop := ∀ t : ℝ, IsBounded (⋃ s ≤ t, D s)

lemma isPastBoundedFamily_def :
    IsPastBoundedFamily (H := H) = fun D ↦ ∀ t : ℝ, IsBounded (⋃ s ≤ t, D s) := rfl

@[simp, grind =]
lemma isPastBoundedFamily_iff {D : ℝ → Set H} :
    IsPastBoundedFamily D ↔ ∀ t : ℝ, IsBounded (⋃ s ≤ t, D s) := Iff.rfl

/-- A constant subset family $t \mapsto B$ is past-bounded if and only if $B$ is bounded. -/
@[simp high]
lemma isPastBoundedFamily_const_iff {B : Set H} :
    IsPastBoundedFamily (fun _ ↦ B) ↔ IsBounded B :=
  ⟨fun h ↦ (h 0).subset (subset_iUnion₂ (s := fun s (_ : s ≤ (0 : ℝ)) ↦ B) 0 le_rfl),
    fun hB _ ↦ hB.subset (iUnion₂_subset fun _ _ ↦ Subset.rfl)⟩

/-- Monotonicity of `IsPastBoundedFamily` under pointwise subset inclusion. -/
lemma IsPastBoundedFamily.mono {D₁ D₂ : ℝ → Set H} (hD₂ : IsPastBoundedFamily D₂)
    (h : ∀ s, D₁ s ⊆ D₂ s) : IsPastBoundedFamily D₁ :=
  fun t ↦ (hD₂ t).subset (iUnion₂_mono fun s _ ↦ h s)

lemma IsPastBoundedFamily.closure {D : ℝ → Set H} (hD : IsPastBoundedFamily D) :
    IsPastBoundedFamily (fun s ↦ closure (D s)) :=
  fun t ↦ (hD t).closure.subset
    (iUnion₂_subset fun s hs ↦ closure_mono (subset_iUnion₂ (s := fun r (_ : r ≤ t) ↦ D r) s hs))

/-- A subset family $K : \mathbb{R} \to \mathcal{P}(H)$ pullback attracts
$D : \mathbb{R} \to \mathcal{P}(H)$ under $U$ if for every target time $t \in \mathbb{R}$,
$d_H^{\mathrm{ext}}(U(t, t - \tau)(D(t - \tau)), K(t)) \to 0$ as $\tau \to +\infty$. -/
def PullbackAttracts (U : ℝ → ℝ → H → H) (K D : ℝ → Set H) : Prop :=
  ∀ t : ℝ, Tendsto (fun τ : ℝ ↦ hausdorffESemidist (U t (t - τ) '' D (t - τ)) (K t)) atTop (𝓝 0)

lemma pullbackAttracts_def :
    PullbackAttracts (H := H) = fun U K D ↦ ∀ t : ℝ,
      Tendsto (fun τ : ℝ ↦ hausdorffESemidist (U t (t - τ) '' D (t - τ)) (K t)) atTop (𝓝 0) := rfl

@[simp, grind =]
lemma pullbackAttracts_iff {U : ℝ → ℝ → H → H} {K D : ℝ → Set H} :
    PullbackAttracts U K D ↔ ∀ t : ℝ,
      Tendsto (fun τ : ℝ ↦ hausdorffESemidist (U t (t - τ) '' D (t - τ)) (K t)) atTop (𝓝 0) :=
  Iff.rfl

/-- Every subset family $K$ pullback attracts the constant empty family under $U$. -/
lemma pullbackAttracts_empty (U : ℝ → ℝ → H → H) (K : ℝ → Set H) :
    PullbackAttracts U K (fun _ ↦ (∅ : Set H)) := by simp [pullbackAttracts_iff]

/-- Monotonicity of `PullbackAttracts` in the attracting family $K$. -/
lemma PullbackAttracts.mono_left {U : ℝ → ℝ → H → H} {K₁ K₂ D : ℝ → Set H}
    (h : PullbackAttracts U K₁ D) (hsub : ∀ t, K₁ t ⊆ K₂ t) : PullbackAttracts U K₂ D :=
  fun t ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h t)
    (fun _ ↦ zero_le) (fun _ ↦ hausdorffESemidist_anti_right (hsub t))

/-- Antitonicity of `PullbackAttracts` in the attracted family $D$. -/
lemma PullbackAttracts.mono_right {U : ℝ → ℝ → H → H} {K D₁ D₂ : ℝ → Set H}
    (h : PullbackAttracts U K D₂) (hsub : ∀ s, D₁ s ⊆ D₂ s) : PullbackAttracts U K D₁ :=
  fun t ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h t)
    (fun _ ↦ zero_le) (fun τ ↦ hausdorffESemidist_mono_left (image_mono (hsub (t - τ))))

lemma PullbackAttracts.nonempty_of_frequently_nonempty {U : ℝ → ℝ → H → H} {K D : ℝ → Set H}
    (h : PullbackAttracts U K D) {t : ℝ} (hD : ∃ᶠ τ : ℝ in atTop, (D (t - τ)).Nonempty) :
    (K t).Nonempty := by
  by_contra hK
  rw [not_nonempty_iff_eq_empty] at hK
  rcases (hD.and_eventually (ENNReal.tendsto_nhds_zero.mp (h t) 1 one_pos)).exists with
    ⟨τ, hDτ, hle⟩
  rw [hK, hausdorffESemidist_empty_right (hDτ.image _)] at hle
  exact ENNReal.top_ne_one (top_unique hle).symm

lemma PullbackAttracts.tendsto_hausdorffSemidist {U : ℝ → ℝ → H → H} {K D : ℝ → Set H}
    (h : PullbackAttracts U K D) (t : ℝ) :
    Tendsto (fun τ : ℝ ↦ hausdorffSemidist (U t (t - τ) '' D (t - τ)) (K t)) atTop (𝓝 0) := by
  have h_toReal :
      Tendsto (fun τ : ℝ ↦ (hausdorffESemidist (U t (t - τ) '' D (t - τ)) (K t)).toReal)
        atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h t)
  exact h_toReal.congr fun τ ↦ toReal_hausdorffESemidist (U t (t - τ) '' D (t - τ)) (K t)

lemma pullbackAttracts_of_tendsto_hausdorffSemidist {U : ℝ → ℝ → H → H} {K D : ℝ → Set H}
    (hne : ∀ t : ℝ, (∃ᶠ τ : ℝ in atTop, (D (t - τ)).Nonempty) → (K t).Nonempty)
    (hbdd : ∀ t : ℝ, ∀ᶠ τ : ℝ in atTop, IsBounded (U t (t - τ) '' D (t - τ)))
    (htend : ∀ t : ℝ,
      Tendsto (fun τ : ℝ ↦ hausdorffSemidist (U t (t - τ) '' D (t - τ)) (K t)) atTop (𝓝 0)) :
    PullbackAttracts U K D := by
  intro t
  by_cases hfreq : ∃ᶠ τ : ℝ in atTop, (D (t - τ)).Nonempty
  · have h_eq : (fun τ : ℝ ↦ ENNReal.ofReal (hausdorffSemidist (U t (t - τ) '' D (t - τ)) (K t)))
        =ᶠ[atTop] fun τ : ℝ ↦ hausdorffESemidist (U t (t - τ) '' D (t - τ)) (K t) := by
      filter_upwards [hbdd t] with τ hτ using ofReal_hausdorffSemidist hτ (hne t hfreq)
    have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
    exact (h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp (htend t)).congr' h_eq
  · rw [Filter.not_frequently] at hfreq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hfreq] with τ hτ
    rw [not_nonempty_iff_eq_empty.mp hτ, image_empty, hausdorffESemidist_empty_left]

/-- When pullback images $U(t, t - \tau)(D(t - \tau))$ are eventually bounded as
$\tau \to +\infty$, `PullbackAttracts U K D` is equivalent to fiberwise nonemptiness under
frequently nonempty pullbacks together with convergence to $0$ of `Metric.hausdorffSemidist`. -/
theorem pullbackAttracts_iff_tendsto_hausdorffSemidist {U : ℝ → ℝ → H → H} {K D : ℝ → Set H}
    (hbdd : ∀ t : ℝ, ∀ᶠ τ : ℝ in atTop, IsBounded (U t (t - τ) '' D (t - τ))) :
    PullbackAttracts U K D ↔
      (∀ t : ℝ, (∃ᶠ τ : ℝ in atTop, (D (t - τ)).Nonempty) → (K t).Nonempty) ∧
        ∀ t : ℝ,
          Tendsto (fun τ : ℝ ↦ hausdorffSemidist (U t (t - τ) '' D (t - τ)) (K t)) atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨fun _ hD ↦ h.nonempty_of_frequently_nonempty hD, h.tendsto_hausdorffSemidist⟩,
    fun ⟨hne, htend⟩ ↦ pullbackAttracts_of_tendsto_hausdorffSemidist hne hbdd htend⟩

/-- A family $A : \mathbb{R} \to \mathcal{P}(H)$ in a pseudometric space $H$ is a compact
bounded-universe pullback attractor for $U$ if $A(t)$ is compact for every $t \in \mathbb{R}$,
$A$ is process strictly invariant under $U$, $A$ is past-bounded, and $A$ pullback attracts every
past-bounded family $D : \mathbb{R} \to \mathcal{P}(H)$. -/
def IsCompactPullbackAttractor (U : ℝ → ℝ → H → H) (A : ℝ → Set H) : Prop :=
  (∀ t : ℝ, IsCompact (A t)) ∧ IsProcessStrictlyInvariant U A ∧ IsPastBoundedFamily A ∧
    ∀ D : ℝ → Set H, IsPastBoundedFamily D → PullbackAttracts U A D

lemma isCompactPullbackAttractor_def :
    IsCompactPullbackAttractor (H := H) = fun U A ↦
      (∀ t : ℝ, IsCompact (A t)) ∧ IsProcessStrictlyInvariant U A ∧ IsPastBoundedFamily A ∧
        ∀ D : ℝ → Set H, IsPastBoundedFamily D → PullbackAttracts U A D := rfl

@[simp, grind =]
lemma isCompactPullbackAttractor_iff {U : ℝ → ℝ → H → H} {A : ℝ → Set H} :
    IsCompactPullbackAttractor U A ↔
      (∀ t : ℝ, IsCompact (A t)) ∧ IsProcessStrictlyInvariant U A ∧ IsPastBoundedFamily A ∧
        ∀ D : ℝ → Set H, IsPastBoundedFamily D → PullbackAttracts U A D := Iff.rfl

lemma IsCompactPullbackAttractor.isCompact {U : ℝ → ℝ → H → H} {A : ℝ → Set H}
    (hA : IsCompactPullbackAttractor U A) (t : ℝ) : IsCompact (A t) := hA.1 t

lemma IsCompactPullbackAttractor.isProcessStrictlyInvariant {U : ℝ → ℝ → H → H} {A : ℝ → Set H}
    (hA : IsCompactPullbackAttractor U A) : IsProcessStrictlyInvariant U A := hA.2.1

lemma IsCompactPullbackAttractor.isProcessForwardInvariant {U : ℝ → ℝ → H → H} {A : ℝ → Set H}
    (hA : IsCompactPullbackAttractor U A) : IsProcessForwardInvariant U A :=
  hA.isProcessStrictlyInvariant.isProcessForwardInvariant

lemma IsCompactPullbackAttractor.isPastBoundedFamily {U : ℝ → ℝ → H → H} {A : ℝ → Set H}
    (hA : IsCompactPullbackAttractor U A) : IsPastBoundedFamily A := hA.2.2.1

lemma IsCompactPullbackAttractor.pullbackAttracts {U : ℝ → ℝ → H → H} {A : ℝ → Set H}
    (hA : IsCompactPullbackAttractor U A) {D : ℝ → Set H} (hD : IsPastBoundedFamily D) :
    PullbackAttracts U A D := hA.2.2.2 D hD

/-- **Sequential characterization of $\omega_{\mathrm{pb}}(D, t)$**: in a pseudometric (hence in
any metric) space $H$, $y \in \omega_{\mathrm{pb}}(D, t)$ if and only if there exist sequences
$\tau_n \ge 0$ with $\tau_n \to +\infty$ and $x_n \in D(t - \tau_n)$ such that
$U(t, t - \tau_n)(x_n) \to y$. -/
theorem mem_pullbackOmegaLimit_iff_seq {U : ℝ → ℝ → H → H} {D : ℝ → Set H} {t : ℝ} {y : H} :
    y ∈ pullbackOmegaLimit U D t ↔
      ∃ τ : ℕ → ℝ, (∀ n, 0 ≤ τ n) ∧ Tendsto τ atTop atTop ∧
        ∃ x : ℕ → H, (∀ n, x n ∈ D (t - τ n)) ∧
          Tendsto (fun n ↦ U t (t - τ n) (x n)) atTop (𝓝 y) := by
  constructor
  · intro hy
    have h_approx : ∀ n : ℕ, ∃ τ ≥ (n : ℝ), ∃ x ∈ D (t - τ),
        dist (U t (t - τ) x) y < 1 / ((n : ℝ) + 1) := fun n ↦ by
      rw [pullbackOmegaLimit_def, mem_iInter₂] at hy
      rcases Metric.mem_closure_iff.mp (hy n (Nat.cast_nonneg n)) (1 / ((n : ℝ) + 1))
        (by positivity) with ⟨w, hw, hyw⟩
      rcases mem_iUnion₂.mp hw with ⟨τ, hτ, x, hx, rfl⟩
      exact ⟨τ, hτ, x, hx, dist_comm y _ ▸ hyw⟩
    choose τ hτ x hx hdist using h_approx
    refine ⟨τ, fun n ↦ (Nat.cast_nonneg n).trans (hτ n),
      tendsto_atTop_mono hτ tendsto_natCast_atTop_atTop, x, hx,
      Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    filter_upwards [(Metric.tendsto_nhds.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn
    exact (hdist n).trans hn
  · rintro ⟨τ, _, hτ_top, x, hx, hy_lim⟩
    exact mem_pullbackOmegaLimit_of_tendsto hτ_top (Eventually.of_forall hx) hy_lim

lemma subset_of_isProcessStrictlyInvariant_of_pullbackAttracts {U : ℝ → ℝ → H → H}
    {A K : ℝ → Set H} (hA_inv : IsProcessStrictlyInvariant U A) {t : ℝ}
    (hKt_closed : IsClosed (K t)) (hK_attr : PullbackAttracts U K A) : A t ⊆ K t := by
  have h_const : ∀ᶠ τ : ℝ in atTop,
      hausdorffESemidist (U t (t - τ) '' A (t - τ)) (K t) = hausdorffESemidist (A t) (K t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ using by rw [hA_inv (sub_le_self t hτ)]
  exact hKt_closed.hausdorffESemidist_eq_zero_iff.mp
    (tendsto_nhds_unique tendsto_const_nhds ((hK_attr t).congr' h_const))

lemma pullbackAttracts_of_pullbackAbsorbs {U : ℝ → ℝ → H → H}
    (h_trans : ∀ ⦃s r t : ℝ⦄, s ≤ r → r ≤ t → ∀ x, U t r (U r s x) = U t s x)
    {A B D : ℝ → Set H} (h_abs : PullbackAbsorbs U B D) (h_attr : PullbackAttracts U A B) :
    PullbackAttracts U A D := by
  intro t
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases ((eventually_ge_atTop (0 : ℝ)).and
    (ENNReal.tendsto_nhds_zero.mp (h_attr t) ε hε)).exists with ⟨σ, hσ0, hσ_le⟩
  rcases h_abs (t - σ) with ⟨ρ₀, hρ₀, hρ_abs⟩
  filter_upwards [eventually_ge_atTop (σ + ρ₀)] with τ hτ
  have hρ : ρ₀ ≤ τ - σ := by linarith
  refine (hausdorffESemidist_mono_left ?_).trans hσ_le
  rintro _ ⟨x, hx, rfl⟩
  rw [← h_trans (by linarith [hρ₀.trans hρ]) (sub_le_self t hσ0) x]
  have h_eq : t - σ - (τ - σ) = t - τ := by ring
  exact ⟨U (t - σ) (t - τ) x, h_eq ▸ hρ_abs hρ ⟨x, h_eq.symm ▸ hx, rfl⟩, rfl⟩

lemma exists_subseq_tendsto_pullbackOmegaLimit_of_pullbackAttracts {U : ℝ → ℝ → H → H}
    {B K : ℝ → Set H} {t : ℝ} (hKt : IsCompact (K t)) (hK_attr : PullbackAttracts U K B)
    {τ : ℕ → ℝ} (hτ_top : Tendsto τ atTop atTop) {x : ℕ → H}
    (hx : ∀ n, x n ∈ B (t - τ n)) :
    ∃ z ∈ K t, z ∈ pullbackOmegaLimit U B t ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ U t (t - τ (φ n)) (x (φ n))) atTop (𝓝 z) := by
  let y : ℕ → H := fun n ↦ U t (t - τ n) (x n)
  have h_inf : Tendsto (fun n ↦ infEDist (y n) (K t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((hK_attr t).comp hτ_top)
      (fun _ ↦ zero_le) (fun n ↦ infEDist_le_hausdorffESemidist ⟨x n, hx n, rfl⟩)
  have hKt_ne : (K t).Nonempty := by
    rcases (ENNReal.tendsto_nhds_zero.mp h_inf (1 / 2) (by simp)).exists with ⟨n₀, hn₀⟩
    rcases infEDist_lt_iff.mp (hn₀.trans_lt (by norm_num : (1 / 2 : ℝ≥0∞) < 1)) with ⟨k₀, hk₀, _⟩
    exact ⟨k₀, hk₀⟩
  have h_choose : ∀ n : ℕ, ∃ k ∈ K t,
      edist (y n) k < infEDist (y n) (K t) + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦
    infEDist_lt_iff.mp (ENNReal.lt_add_right (infEDist_ne_top hKt_ne)
      (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity))
  choose k hk_mem hk_edist using h_choose
  rcases hKt.isSeqCompact hk_mem with ⟨z, hzK, φ, hφ_mono, hφ_lim⟩
  have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
  have h_pen : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((φ n : ℝ) + 1))) atTop (𝓝 0) :=
    h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
  have h_sum : Tendsto
      (fun n ↦ infEDist (y (φ n)) (K t) + ENNReal.ofReal (1 / ((φ n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (h_inf.comp hφ_mono.tendsto_atTop).add h_pen
  have h_yk : Tendsto (fun n ↦ edist (y (φ n)) (k (φ n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_sum
      (fun _ ↦ zero_le) (fun n ↦ (hk_edist (φ n)).le)
  have hy_lim : Tendsto (fun n ↦ y (φ n)) atTop (𝓝 z) := EMetric.tendsto_nhds.mpr fun ε hε ↦ by
    have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
    filter_upwards [ENNReal.tendsto_nhds_zero.mp h_yk (ε / 2) hε2,
      EMetric.tendsto_nhds.mp hφ_lim (ε / 2) hε2] with n hn₁ hn₂
    exact (edist_triangle _ _ _).trans_lt
      ((ENNReal.add_lt_add_of_le_of_lt (edist_ne_top (y (φ n)) (k (φ n))) hn₁ hn₂).trans_eq
        (ENNReal.add_halves ε))
  exact ⟨z, hzK, mem_pullbackOmegaLimit_of_tendsto (hτ_top.comp hφ_mono.tendsto_atTop)
    (Eventually.of_forall fun n ↦ hx (φ n)) hy_lim, φ, hφ_mono, hy_lim⟩

/-- **Equivalence with autonomous compact global attractors**: for any one-parameter map family
$S : \mathbb{R} \to H \to H$ on a pseudometric (hence on any metric) space $H$ and any subset
$A_0 \subseteq H$, the constant family $t \mapsto A_0$ is a compact bounded-universe pullback
attractor for $U_S(t, s) = S_{t - s}$ if and only if $A_0$ is a compact global attractor for $S$.
-/
theorem isCompactPullbackAttractor_const_autonomousProcess_iff {S : ℝ → H → H} {A₀ : Set H} :
    IsCompactPullbackAttractor (autonomousProcess S) (fun _ ↦ A₀) ↔
      IsCompactGlobalAttractor S A₀ := by
  rw [isCompactPullbackAttractor_iff, isCompactGlobalAttractor_iff]
  constructor
  · rintro ⟨hcpt, hinv, _, hattr⟩
    refine ⟨hcpt 0, isStrictlyInvariant_iff.mpr fun τ hτ ↦ ?_, fun D hD ↦ ?_⟩
    · have hfn : autonomousProcess S τ 0 = S τ := by ext x; simp
      exact hfn ▸ hinv hτ
    · rw [uniformlyAttracts_iff]
      refine (hattr (fun _ ↦ D) (isPastBoundedFamily_const_iff.mpr hD) 0).congr fun τ ↦ ?_
      have hfn : autonomousProcess S 0 (0 - τ) = S τ := by ext x; simp
      rw [hfn]
  · rintro ⟨hcpt, hinv, hattr⟩
    refine ⟨fun _ ↦ hcpt, fun s t hst ↦ isStrictlyInvariant_iff.mp hinv (sub_nonneg.mpr hst),
      isPastBoundedFamily_const_iff.mpr hcpt.isBounded, fun D hD t ↦ ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (uniformlyAttracts_iff.mp (hattr (⋃ s ≤ t, D s) (hD t)))
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    refine hausdorffESemidist_mono_left ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [autonomousProcess_apply, sub_sub_cancel]
    exact ⟨x, mem_iUnion₂.mpr ⟨t - τ, sub_le_self t hτ, hx⟩, rfl⟩

end ProcessPseudoMetric

/-! ### Uniqueness, existence, and complete trajectory section on metric spaces -/

section ProcessMetric

open Set Filter Topology Bornology Metric
open scoped ENNReal

variable {H : Type*} [MetricSpace H]

/-- Non-tautology witness on any nontrivial metric space $H$: under the stationary identity
process, distinct constant singletons neither pullback attract nor pullback absorb one another. -/
theorem exists_not_pullbackAttracts_and_not_pullbackAbsorbs [Nontrivial H] :
    ∃ K D : ℝ → Set H,
      ¬ PullbackAttracts (fun (_ _ : ℝ) (z : H) ↦ z) K D ∧
        ¬ PullbackAbsorbs (fun (_ _ : ℝ) (z : H) ↦ z) K D := by
  rcases exists_pair_ne H with ⟨x, y, hxy⟩
  refine ⟨fun _ ↦ {x}, fun _ ↦ {y}, fun hattr ↦ hxy ?_, fun habs ↦ hxy ?_⟩
  · have hsub := subset_of_isProcessStrictlyInvariant_of_pullbackAttracts
      (A := fun _ ↦ {y}) (K := fun _ ↦ {x}) (t := 0)
      (fun _ _ _ ↦ image_singleton) isClosed_singleton hattr
    exact (mem_singleton_iff.mp (hsub (mem_singleton y))).symm
  · rcases habs 0 with ⟨τ₀, _, hτ₀⟩
    exact (mem_singleton_iff.mp (hτ₀ le_rfl ⟨y, mem_singleton y, rfl⟩)).symm

/-- **Uniqueness of compact bounded-universe pullback attractors**: on a metric space $H$, any two
compact bounded-universe pullback attractors $A_1, A_2$ for $U$ coincide at every time. -/
theorem IsCompactPullbackAttractor.eq_of_isCompactPullbackAttractor {U : ℝ → ℝ → H → H}
    {A₁ A₂ : ℝ → Set H} (hA₁ : IsCompactPullbackAttractor U A₁)
    (hA₂ : IsCompactPullbackAttractor U A₂) : A₁ = A₂ := by
  funext t
  exact Subset.antisymm
    (subset_of_isProcessStrictlyInvariant_of_pullbackAttracts hA₁.isProcessStrictlyInvariant
      (hA₂.isCompact t).isClosed (hA₂.pullbackAttracts hA₁.isPastBoundedFamily))
    (subset_of_isProcessStrictlyInvariant_of_pullbackAttracts hA₂.isProcessStrictlyInvariant
      (hA₁.isCompact t).isClosed (hA₁.pullbackAttracts hA₂.isPastBoundedFamily))

lemma isCompact_pullbackOmegaLimit_of_pullbackAttracts {U : ℝ → ℝ → H → H} {B K : ℝ → Set H}
    {t : ℝ} (hKt : IsCompact (K t)) (hK_attr : PullbackAttracts U K B) :
    IsCompact (pullbackOmegaLimit U B t) := by
  refine hKt.of_isClosed_subset (isClosed_pullbackOmegaLimit U B t) fun y hy ↦ ?_
  rcases mem_pullbackOmegaLimit_iff_seq.mp hy with ⟨τ, _, hτ_top, x, hx, hy_lim⟩
  rcases exists_subseq_tendsto_pullbackOmegaLimit_of_pullbackAttracts hKt hK_attr hτ_top hx with
    ⟨z, hzK, _, φ, hφ_mono, hz_lim⟩
  exact tendsto_nhds_unique (hy_lim.comp hφ_mono.tendsto_atTop) hz_lim ▸ hzK

lemma pullbackAttracts_pullbackOmegaLimit_of_pullbackAttracts {U : ℝ → ℝ → H → H}
    {B K : ℝ → Set H} (hK_cpt : ∀ t : ℝ, IsCompact (K t)) (hK_attr : PullbackAttracts U K B) :
    PullbackAttracts U (pullbackOmegaLimit U B) B := by
  intro t
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra h_not
  rw [eventually_atTop] at h_not
  push Not at h_not
  have h_ex : ∀ n : ℕ, ∃ τ ≥ (n : ℝ), ∃ x ∈ B (t - τ),
      ε < infEDist (U t (t - τ) x) (pullbackOmegaLimit U B t) := fun n ↦ by
    rcases h_not n with ⟨τ, hτn, hlt⟩
    rcases lt_hausdorffESemidist_iff.mp hlt with ⟨_, ⟨x, hx, rfl⟩, hinf⟩
    exact ⟨τ, hτn, x, hx, hinf⟩
  choose τ hτn x hx h_gt using h_ex
  rcases exists_subseq_tendsto_pullbackOmegaLimit_of_pullbackAttracts (hK_cpt t) hK_attr
    (tendsto_atTop_mono hτn tendsto_natCast_atTop_atTop) hx with ⟨z, _, hz_om, φ, _, hz_lim⟩
  rcases (EMetric.tendsto_nhds.mp hz_lim ε hε).exists with ⟨k, hk⟩
  exact not_lt_of_ge (infEDist_le_edist_of_mem hz_om) (hk.trans (h_gt (φ k)))

lemma isProcessStrictlyInvariant_pullbackOmegaLimit_of_attracts {U : ℝ → ℝ → H → H}
    (hU : IsEvolutionProcess U) {B K : ℝ → Set H} (hK_cpt : ∀ t : ℝ, IsCompact (K t))
    (hK_attr : PullbackAttracts U K B) :
    IsProcessStrictlyInvariant U (pullbackOmegaLimit U B) := by
  intro s t hst
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    rcases mem_pullbackOmegaLimit_iff_seq.mp hz with ⟨τ, hτ0, hτ_top, x, hx, hz_lim⟩
    let τ' : ℕ → ℝ := fun n ↦ τ n + (t - s)
    have hsub : ∀ n, t - τ' n = s - τ n := fun n ↦ by dsimp [τ']; ring
    have h_eq : ∀ n, U t (t - τ' n) (x n) = U t s (U s (s - τ n) (x n)) := fun n ↦ by
      rw [hsub n, ← hU.map_trans (sub_le_self s (hτ0 n)) hst (x n)]
    exact mem_pullbackOmegaLimit_of_tendsto (tendsto_atTop_add_const_right atTop (t - s) hτ_top)
      (Eventually.of_forall fun n ↦ (hsub n).symm ▸ hx n)
      ((((hU.continuous_map hst).tendsto z).comp hz_lim).congr fun n ↦ (h_eq n).symm)
  · intro y hy
    rcases mem_pullbackOmegaLimit_iff_seq.mp hy with ⟨τ', _, hτ'_top, x, hx, hy_lim⟩
    rcases eventually_atTop.mp (hτ'_top.eventually (eventually_ge_atTop (t - s))) with ⟨N, hN⟩
    let τ : ℕ → ℝ := fun n ↦ τ' (n + N) - (t - s)
    have hτ0 : ∀ n, 0 ≤ τ n := fun n ↦ sub_nonneg.mpr (hN (n + N) (Nat.le_add_left N n))
    have hτ_top : Tendsto τ atTop atTop :=
      tendsto_atTop_add_const_right atTop (-(t - s)) ((tendsto_add_atTop_iff_nat N).mpr hτ'_top)
    have hsub : ∀ n, s - τ n = t - τ' (n + N) := fun n ↦ by dsimp [τ]; ring
    rcases exists_subseq_tendsto_pullbackOmegaLimit_of_pullbackAttracts (hK_cpt s) hK_attr hτ_top
      (fun n ↦ (hsub n).symm ▸ hx (n + N)) with ⟨z, _, hz_om, φ, hφ_mono, hz_lim⟩
    have h_eq : ∀ k, U t s (U s (s - τ (φ k)) (x (φ k + N))) =
        U t (t - τ' (φ k + N)) (x (φ k + N)) :=
      fun k ↦ by rw [hU.map_trans (sub_le_self s (hτ0 (φ k))) hst, hsub (φ k)]
    have hU_lim := (((hU.continuous_map hst).tendsto z).comp hz_lim).congr h_eq
    exact ⟨z, hz_om, tendsto_nhds_unique hU_lim
      (((tendsto_add_atTop_iff_nat N).mpr hy_lim).comp hφ_mono.tendsto_atTop)⟩

/-- **Pullback attractor existence theorem**: on a metric space $H$, if $U$ is an evolution
process, $B$ is a past-bounded family that pullback absorbs every past-bounded family, and $K$ is
a family of compact sets that pullback attracts $B$, then $t \mapsto \omega_{\mathrm{pb}}(B, t)$
is a compact bounded-universe pullback attractor for $U$. -/
theorem isCompactPullbackAttractor_pullbackOmegaLimit {U : ℝ → ℝ → H → H}
    (hU : IsEvolutionProcess U) {B K : ℝ → Set H} (hB_bdd : IsPastBoundedFamily B)
    (hB_abs : ∀ D : ℝ → Set H, IsPastBoundedFamily D → PullbackAbsorbs U B D)
    (hK_cpt : ∀ t : ℝ, IsCompact (K t)) (hK_attr : PullbackAttracts U K B) :
    IsCompactPullbackAttractor U (pullbackOmegaLimit U B) := by
  refine ⟨fun t ↦ isCompact_pullbackOmegaLimit_of_pullbackAttracts (hK_cpt t) hK_attr,
    isProcessStrictlyInvariant_pullbackOmegaLimit_of_attracts hU hK_cpt hK_attr,
    hB_bdd.closure.mono fun t ↦ ?_,
    fun D hD ↦ pullbackAttracts_of_pullbackAbsorbs (fun _ _ _ hs₁ hs₂ x ↦ hU.map_trans hs₁ hs₂ x)
      (hB_abs D hD) (pullbackAttracts_pullbackOmegaLimit_of_pullbackAttracts hK_cpt hK_attr)⟩
  rcases hB_abs B hB_bdd t with ⟨τ₀, hτ₀, h_abs⟩
  rw [pullbackOmegaLimit_def]
  exact iInter₂_subset_of_subset τ₀ hτ₀ (closure_mono (iUnion₂_subset fun _ hτ ↦ h_abs hτ))

/-- **Existence and uniqueness of the compact bounded-universe pullback attractor**: under a
past-bounded pullback-absorbing family $B$ and a compact pullback-attracting family $K$, $U$
admits a unique compact bounded-universe pullback attractor on $H$. -/
theorem existsUnique_isCompactPullbackAttractor {U : ℝ → ℝ → H → H}
    (hU : IsEvolutionProcess U) {B K : ℝ → Set H} (hB_bdd : IsPastBoundedFamily B)
    (hB_abs : ∀ D : ℝ → Set H, IsPastBoundedFamily D → PullbackAbsorbs U B D)
    (hK_cpt : ∀ t : ℝ, IsCompact (K t)) (hK_attr : PullbackAttracts U K B) :
    ∃! A : ℝ → Set H, IsCompactPullbackAttractor U A :=
  let h_om := isCompactPullbackAttractor_pullbackOmegaLimit hU hB_bdd hB_abs hK_cpt hK_attr
  ⟨pullbackOmegaLimit U B, h_om, fun _ hA' ↦ hA'.eq_of_isCompactPullbackAttractor h_om⟩

/-- **Past-bounded complete trajectory characterization**: for an evolution process $U$ on a metric
space $H$, every fiber $A(t)$ of a compact bounded-universe pullback attractor $A$ coincides with
the set of time-$t$ evaluations of complete process trajectories $\gamma$ whose singleton family
$r \mapsto \{\gamma(r)\}$ is past-bounded. -/
theorem IsCompactPullbackAttractor.eq_pastBounded_completeTrajectories {U : ℝ → ℝ → H → H}
    (hU : IsEvolutionProcess U) {A : ℝ → Set H} (hA : IsCompactPullbackAttractor U A) (t : ℝ) :
    A t = {x : H | ∃ γ : ℝ → H,
      IsCompleteProcessTrajectory U γ ∧ IsPastBoundedFamily (fun r ↦ {γ r}) ∧ γ t = x} := by
  ext x
  constructor
  · intro hx
    rcases (isProcessStrictlyInvariant_iff_forall_exists_trajectory hU.map_self
      (fun _ _ _ hsτ hτt y ↦ hU.map_trans hsτ hτt y) |>.mp hA.isProcessStrictlyInvariant) t x hx
      with ⟨γ, hγ, hγt, hγA⟩
    exact ⟨γ, hγ, hA.isPastBoundedFamily.mono fun r ↦ singleton_subset_iff.mpr (hγA r), hγt⟩
  · rintro ⟨γ, hγ, hγ_bdd, rfl⟩
    have h_const : ∀ᶠ τ : ℝ in atTop,
        hausdorffESemidist (U t (t - τ) '' ({γ (t - τ)} : Set H)) (A t) = infEDist (γ t) (A t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
      rw [image_singleton, hγ (sub_le_self t hτ), hausdorffESemidist_singleton_left]
    have h_zero : infEDist (γ t) (A t) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds ((hA.pullbackAttracts hγ_bdd t).congr' h_const)
    exact (hA.isCompact t).isClosed.closure_eq ▸ mem_closure_iff_infEDist_zero.mpr h_zero

end ProcessMetric

/-! ### Non-autonomous forced linear process and failure of static invariance -/

section ForcedLinearProcess

open Set Filter Topology Bornology Metric
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E]

private lemma norm_sub_uStar_le_of_pastBounded {uStar : ℝ → E} (hu : IsBounded (range uStar))
    {D : ℝ → Set E} (hD : IsPastBoundedFamily D) (t : ℝ) :
    ∃ R ≥ (0 : ℝ), ∀ ⦃τ : ℝ⦄, 0 ≤ τ → ∀ ⦃x : E⦄, x ∈ D (t - τ) → ‖x - uStar (t - τ)‖ ≤ R := by
  rcases (hD t).subset_closedBall 0 with ⟨R₁, hR₁⟩
  rcases hu.subset_closedBall 0 with ⟨R₂, hR₂⟩
  refine ⟨max R₁ 0 + max R₂ 0, by positivity, fun τ hτ x hx ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ max R₁ 0 :=
    (mem_closedBall_zero_iff.mp (hR₁ (mem_iUnion₂.mpr ⟨t - τ, sub_le_self t hτ, hx⟩))).trans
      (le_max_left R₁ 0)
  have hu_norm : ‖uStar (t - τ)‖ ≤ max R₂ 0 :=
    (mem_closedBall_zero_iff.mp (hR₂ (mem_range_self (t - τ)))).trans (le_max_left R₂ 0)
  exact (norm_sub_le x (uStar (t - τ))).trans (add_le_add hx_norm hu_norm)

variable [NormedSpace ℝ E]

/-- The non-autonomous forced affine process
$U_{\gamma, u^*}(t, s)(x) = e^{-\gamma(t - s)}(x - u^*(s)) + u^*(t)$ on a real normed space $E$. -/
noncomputable def forcedLinearProcess (γ : ℝ) (uStar : ℝ → E) (t s : ℝ) (x : E) : E :=
  Real.exp (-γ * (t - s)) • (x - uStar s) + uStar t

lemma forcedLinearProcess_def (γ : ℝ) (uStar : ℝ → E) :
    forcedLinearProcess γ uStar =
      fun t s x ↦ Real.exp (-γ * (t - s)) • (x - uStar s) + uStar t := rfl

@[simp, grind =]
lemma forcedLinearProcess_apply (γ : ℝ) (uStar : ℝ → E) (t s : ℝ) (x : E) :
    forcedLinearProcess γ uStar t s x = Real.exp (-γ * (t - s)) • (x - uStar s) + uStar t := rfl

lemma norm_forcedLinearProcess_sub_uStar (γ : ℝ) (uStar : ℝ → E) (t s : ℝ) (x : E) :
    ‖forcedLinearProcess γ uStar t s x - uStar t‖ =
      Real.exp (-γ * (t - s)) * ‖x - uStar s‖ := by
  rw [forcedLinearProcess_apply, add_sub_cancel_right, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- For every $\gamma \in \mathbb{R}$ and $u^* : \mathbb{R} \to E$, `forcedLinearProcess γ uStar`
is an evolution process on $E$. -/
theorem isEvolutionProcess_forcedLinearProcess (γ : ℝ) (uStar : ℝ → E) :
    IsEvolutionProcess (forcedLinearProcess γ uStar) := by
  refine ⟨fun _ _ ↦ by simp [forcedLinearProcess_apply], fun s τ t _ _ x ↦ ?_,
    fun _ _ _ ↦ (continuous_const.smul (continuous_id.sub continuous_const)).add continuous_const⟩
  simp only [forcedLinearProcess_apply, add_sub_cancel_right, smul_smul, ← Real.exp_add]
  have hexp : -γ * (t - τ) + -γ * (τ - s) = -γ * (t - s) := by ring
  rw [hexp]

/-- The reference curve $u^* : \mathbb{R} \to E$ is a complete process trajectory of
`forcedLinearProcess γ uStar`. -/
theorem isCompleteProcessTrajectory_forcedLinearProcess_self (γ : ℝ) (uStar : ℝ → E) :
    IsCompleteProcessTrajectory (forcedLinearProcess γ uStar) uStar :=
  fun _ _ _ ↦ by simp [forcedLinearProcess_apply]

/-- **Forced linear ODE derivative law**: if $u^*$ has derivative $(u^*)'(t)$ at $t \in \mathbb{R}$,
then $t' \mapsto U_{\gamma, u^*}(t', s)(x)$ has derivative
$-\gamma\,U_{\gamma, u^*}(t, s)(x) + ((u^*)'(t) + \gamma\,u^*(t))$ at $t$. -/
theorem hasDerivAt_forcedLinearProcess {γ : ℝ} {uStar : ℝ → E} {uStar' : E} {t : ℝ}
    (hu : HasDerivAt uStar uStar' t) (s : ℝ) (x : E) :
    HasDerivAt (fun t' ↦ forcedLinearProcess γ uStar t' s x)
      (-(γ • forcedLinearProcess γ uStar t s x) + (uStar' + γ • uStar t)) t := by
  have hlin : HasDerivAt (fun t' : ℝ ↦ -γ * (t' - s)) (-γ) t := by
    simpa using ((hasDerivAt_id t).sub_const s).const_mul (-γ)
  have hraw : HasDerivAt (fun t' ↦ forcedLinearProcess γ uStar t' s x)
      ((Real.exp (-γ * (t - s)) * -γ) • (x - uStar s) + uStar') t :=
    (hlin.exp.smul_const (x - uStar s)).add hu
  convert hraw using 1
  have hc : γ * Real.exp (-γ * (t - s)) = -(Real.exp (-γ * (t - s)) * -γ) := by ring
  rw [forcedLinearProcess_apply, smul_add, smul_smul, hc, neg_smul, neg_add_rev, neg_neg]
  abel

/-- When $\gamma > 0$ and the range $u^*(\mathbb{R})$ is bounded in $E$, the singleton family
$t \mapsto \{u^*(t)\}$ is a compact bounded-universe pullback attractor for
`forcedLinearProcess γ uStar`. -/
theorem isCompactPullbackAttractor_forcedLinearProcess {γ : ℝ} (hγ : 0 < γ) {uStar : ℝ → E}
    (hu : IsBounded (range uStar)) :
    IsCompactPullbackAttractor (forcedLinearProcess γ uStar) (fun t ↦ {uStar t}) := by
  refine ⟨fun _ ↦ isCompact_singleton,
    (isCompleteProcessTrajectory_forcedLinearProcess_self γ uStar)
      |>.isProcessStrictlyInvariant_singleton,
    fun t ↦ hu.subset (iUnion₂_subset fun s _ ↦ singleton_subset_iff.mpr (mem_range_self s)),
    fun D hD t ↦ ?_⟩
  rcases norm_sub_uStar_le_of_pastBounded hu hD t with ⟨R, _, hR⟩
  have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hγ R))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  refine hausdorffESemidist_le_iff.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [infEDist_singleton, edist_dist, dist_eq_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_forcedLinearProcess_sub_uStar, show t - (t - τ) = τ by ring, mul_comm]
  exact mul_le_mul_of_nonneg_right (hR hτ hx) (Real.exp_pos _).le

/-- For $\gamma > 0$ and bounded $u^*(\mathbb{R})$, `forcedLinearProcess γ uStar` possesses a
unique compact bounded-universe pullback attractor (namely $t \mapsto \{u^*(t)\}$). -/
theorem existsUnique_isCompactPullbackAttractor_forcedLinearProcess {γ : ℝ} (hγ : 0 < γ)
    {uStar : ℝ → E} (hu : IsBounded (range uStar)) :
    ∃! A : ℝ → Set E, IsCompactPullbackAttractor (forcedLinearProcess γ uStar) A :=
  let h_att := isCompactPullbackAttractor_forcedLinearProcess hγ hu
  ⟨fun t ↦ {uStar t}, h_att, fun _ hA ↦ hA.eq_of_isCompactPullbackAttractor h_att⟩

/-- Active pullback-absorption witness: for $\gamma > 0$, bounded $u^*(\mathbb{R})$, and radius
$r > 0$, the moving closed-ball family $t \mapsto \overline{B}(u^*(t), r)$ pullback absorbs every
past-bounded family $D$ under `forcedLinearProcess γ uStar`. -/
theorem pullbackAbsorbs_closedBall_forcedLinearProcess {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r)
    {uStar : ℝ → E} (hu : IsBounded (range uStar)) {D : ℝ → Set E}
    (hD : IsPastBoundedFamily D) :
    PullbackAbsorbs (forcedLinearProcess γ uStar) (fun t ↦ Metric.closedBall (uStar t) r) D := by
  intro t
  rcases norm_sub_uStar_le_of_pastBounded hu hD t with ⟨R, _, hR⟩
  rcases eventually_atTop.mp ((tendsto_order.mp
    (tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hγ R)).2 r hr) with ⟨T, hT⟩
  refine ⟨max T 0, le_max_right T 0, fun τ hτ ↦ ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, norm_forcedLinearProcess_sub_uStar,
    show t - (t - τ) = τ by ring, mul_comm]
  exact (mul_le_mul_of_nonneg_right (hR ((le_max_right T 0).trans hτ) hx) (Real.exp_pos _).le).trans
    (hT τ ((le_max_left T 0).trans hτ)).le

/-- Non-tautology witness for `IsPastBoundedFamily`: for any nonzero $v_0 \in E$, the linearly
growing singleton family $s \mapsto \{s \cdot v_0\}$ is not past-bounded. -/
theorem not_isPastBoundedFamily_smul_singleton {v₀ : E} (hv₀ : v₀ ≠ 0) :
    ¬ IsPastBoundedFamily (fun s : ℝ ↦ {s • v₀}) := by
  intro h_bdd
  rcases (h_bdd 0).subset_closedBall 0 with ⟨R, hR⟩
  have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let s : ℝ := -(max R 0 + 1) / ‖v₀‖
  have hs_le : s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [le_max_right R 0]) hv_pos.le
  have hnorm_le : ‖s • v₀‖ ≤ R :=
    mem_closedBall_zero_iff.mp (hR (mem_iUnion₂.mpr ⟨s, hs_le, mem_singleton _⟩))
  have hnorm_eq : ‖s • v₀‖ = max R 0 + 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hv_pos,
      abs_of_neg (by linarith [le_max_right R 0]), neg_neg, div_mul_cancel₀ _ hv_pos.ne']
  linarith [le_max_left R 0]

/-- For every $\gamma > 0$ and $v_0 \in E$, the sinusoidally driven singleton family
$t \mapsto \{(\sin t)\,v_0\}$ is the unique compact bounded-universe pullback attractor for
`forcedLinearProcess γ (fun t ↦ Real.sin t • v₀)`. -/
theorem isCompactPullbackAttractor_forcedLinearProcess_sin {γ : ℝ} (hγ : 0 < γ) (v₀ : E) :
    IsCompactPullbackAttractor (forcedLinearProcess γ (fun t ↦ Real.sin t • v₀))
      (fun t ↦ {Real.sin t • v₀}) := by
  refine isCompactPullbackAttractor_forcedLinearProcess hγ
    ((Metric.isBounded_closedBall (x := (0 : E)) (r := ‖v₀‖)).subset ?_)
  rintro _ ⟨t, rfl⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg v₀) (Real.abs_sin_le_one t)

/-- **Failure of constant pullback attractors**: for $\gamma > 0$ and $v_0 \ne 0$, no constant
subset family $t \mapsto C_0$ ($C_0 \subseteq E$) is a compact bounded-universe pullback attractor
for `forcedLinearProcess γ (fun t ↦ Real.sin t • v₀)`. -/
theorem not_isCompactPullbackAttractor_const_forcedLinearProcess_sin {γ : ℝ} (hγ : 0 < γ)
    {v₀ : E} (hv₀ : v₀ ≠ 0) (C₀ : Set E) :
    ¬ IsCompactPullbackAttractor (forcedLinearProcess γ (fun t ↦ Real.sin t • v₀))
      (fun _ ↦ C₀) := by
  intro hC
  have heq := hC.eq_of_isCompactPullbackAttractor
    (isCompactPullbackAttractor_forcedLinearProcess_sin hγ v₀)
  have h0 : C₀ = {0} := by simpa using congr_fun heq 0
  have hpi : C₀ = {v₀} := by simpa [Real.sin_pi_div_two] using congr_fun heq (Real.pi / 2)
  exact hv₀ (mem_singleton_iff.mp (h0 ▸ hpi ▸ mem_singleton v₀))

/-- **Failure of static singleton forward invariance**: for $\gamma > 0$ and $v_0 \ne 0$, no
constant singleton family $t \mapsto \{x_0\}$ is process forward-invariant under
`forcedLinearProcess γ (fun t ↦ Real.sin t • v₀)`. -/
theorem not_isProcessForwardInvariant_const_forcedLinearProcess_sin {γ : ℝ} (hγ : 0 < γ)
    {v₀ : E} (hv₀ : v₀ ≠ 0) (x₀ : E) :
    ¬ IsProcessForwardInvariant (forcedLinearProcess γ (fun t ↦ Real.sin t • v₀))
      (fun _ ↦ {x₀}) := by
  intro h_inv
  have hpi_pos : 0 < Real.pi / 2 := half_pos Real.pi_pos
  let e : ℝ := Real.exp (-γ * (Real.pi / 2))
  have he₁ : e • x₀ + v₀ = x₀ := by
    simpa [forcedLinearProcess_apply, Real.sin_pi_div_two, e] using
      h_inv hpi_pos.le ⟨x₀, mem_singleton x₀, rfl⟩
  have he₂ : e • (x₀ - v₀) = x₀ := by
    have hle : Real.pi / 2 ≤ Real.pi := by linarith
    have hdiff : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    simpa [forcedLinearProcess_apply, hdiff, Real.sin_pi, Real.sin_pi_div_two, e] using
      h_inv hle ⟨x₀, mem_singleton x₀, rfl⟩
  have hsub : x₀ - v₀ = e • x₀ := (eq_sub_iff_add_eq.mpr he₁).symm
  have hsq : (e * e - 1) • x₀ = 0 := by
    rw [sub_smul, one_smul, ← smul_smul, ← hsub, he₂, sub_self]
  have he_pos : 0 < e := Real.exp_pos _
  have he_lt_one : e < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsq_lt_one : e * e < 1 := by nlinarith
  have hx₀ : x₀ = 0 := (smul_eq_zero.mp hsq).resolve_left (sub_ne_zero.mpr hsq_lt_one.ne)
  apply hv₀
  simpa [hx₀] using he₁

/-- **Failure of static singleton strict invariance**: for $\gamma > 0$ and $v_0 \ne 0$, no constant
singleton family $t \mapsto \{x_0\}$ is process strictly invariant under
`forcedLinearProcess γ (fun t ↦ Real.sin t • v₀)`. -/
theorem not_isProcessStrictlyInvariant_const_forcedLinearProcess_sin {γ : ℝ} (hγ : 0 < γ)
    {v₀ : E} (hv₀ : v₀ ≠ 0) (x₀ : E) :
    ¬ IsProcessStrictlyInvariant (forcedLinearProcess γ (fun t ↦ Real.sin t • v₀))
      (fun _ ↦ {x₀}) :=
  fun h ↦ not_isProcessForwardInvariant_const_forcedLinearProcess_sin hγ hv₀ x₀
    h.isProcessForwardInvariant

/-- Non-tautology witness on $\mathbb{R}$: the constant singleton family $t \mapsto \{0\}$ is not
process strictly invariant under `forcedLinearProcess 1 Real.sin`. -/
theorem not_isProcessStrictlyInvariant_const_zero_forcedLinearProcess_sin :
    ¬ IsProcessStrictlyInvariant (forcedLinearProcess 1 Real.sin) (fun _ ↦ {(0 : ℝ)}) := by
  simpa only [smul_eq_mul, mul_one] using
    not_isProcessStrictlyInvariant_const_forcedLinearProcess_sin (E := ℝ) zero_lt_one one_ne_zero 0

/-- **Non-autonomous separation witness on nontrivial real normed spaces**: on any nontrivial real
normed space $E$ with $\gamma > 0$, there exists $v_0 \ne 0$ such that
$t \mapsto \{(\sin t)\,v_0\}$ is the unique compact bounded-universe pullback attractor for
`forcedLinearProcess γ (fun t ↦ Real.sin t • v₀)`, while no constant subset family is a compact
pullback attractor and no constant singleton family is process forward-invariant. -/
theorem exists_forcedLinearProcess_pullbackAttractor_no_static [Nontrivial E] {γ : ℝ}
    (hγ : 0 < γ) :
    ∃ v₀ : E, v₀ ≠ 0 ∧
      IsCompactPullbackAttractor (forcedLinearProcess γ (fun t ↦ Real.sin t • v₀))
        (fun t ↦ {Real.sin t • v₀}) ∧
      (∀ C₀ : Set E, ¬ IsCompactPullbackAttractor
        (forcedLinearProcess γ (fun t ↦ Real.sin t • v₀)) (fun _ ↦ C₀)) ∧
      ∀ x₀ : E, ¬ IsProcessForwardInvariant
        (forcedLinearProcess γ (fun t ↦ Real.sin t • v₀)) (fun _ ↦ {x₀}) := by
  rcases exists_ne (0 : E) with ⟨v₀, hv₀⟩
  exact ⟨v₀, hv₀, isCompactPullbackAttractor_forcedLinearProcess_sin hγ v₀,
    not_isCompactPullbackAttractor_const_forcedLinearProcess_sin hγ hv₀,
    not_isProcessForwardInvariant_const_forcedLinearProcess_sin hγ hv₀⟩

end ForcedLinearProcess

end Dynamics.Semigroup
