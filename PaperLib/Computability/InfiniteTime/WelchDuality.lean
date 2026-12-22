module

public import PaperLib.Computability.InfiniteTime.Basic

/-!
# Welch's Limit-Inferior Trajectories and Bitwise Negation Duality

This module develops Welch's limit-inferior ($\liminf$) transfinite execution trajectories,
first-halting and eventual-halting predicates, and bitwise-negated dual machines for deterministic
$1$-tape (`ITTM1`) and $3$-tape (`ITTM3`) Infinite-Time Turing Machines over one-way infinite
binary tapes $\mathbb{N} \to \mathrm{Bool}$:

- Welch $\liminf$ ordinal trajectories (`ITTM1.evalConfigLimInf`, `ITTM3.evalConfigLimInfTapes`,
  `ITTM3.evalConfigLimInf`), initializing standard $3$-tape scratch and output tapes to the
  $\liminf$-neutral all-`true` tape $\neg \widehat{0}$ (`negTape (unaryTape 0)`), together with
  limit-stage characterizations, finite-stage iteration (`evalConfigLimInf_natCast`), and
  finite-offset halting persistence (`evalConfigLimInf_add_natCast_of_state_eq_halt`).
- Limit-inferior first-halting and eventual-halting predicates (`ITTM1.FirstHaltsAtLimInf`,
  `ITTM1.HaltsLimInf`, `ITTM3.FirstHaltsAtLimInf`, `ITTM3.HaltsLimInf`) with least-ordinal
  uniqueness and existence characterizations.
- Bitwise-negated dual machines (`ITTM1.toLimInfDual`, `ITTM3.toLimInfDual`), their involutivity,
  bijectivity, and bundled permutations (`ITTM1.toLimInfDualEquiv`, `ITTM3.toLimInfDualEquiv`).
- Welch's stage-by-stage trajectory and halting duality across all ordinals
  (`ITTM1.evalConfigLimInf_toLimInfDual`, `ITTM3.evalConfigLimInfTapes_toLimInfDual`,
  `ITTM3.evalConfigLimInf_toLimInfDual`, `ITTM1.firstHaltsAtLimInf_toLimInfDual_iff`,
  `ITTM1.haltsLimInf_toLimInfDual_iff`, `ITTM3.firstHaltsAtLimInf_toLimInfDual_iff`,
  `ITTM3.haltsLimInf_toLimInfDual_iff`), plus nontrivial positive and negative $\liminf$ halting
  witnesses on `ITTM1 1` and `ITTM3 1`.

## Main declarations

- `ITTM1.evalConfigLimInf`, `ITTM1.FirstHaltsAtLimInf`, `ITTM1.HaltsLimInf`: $1$-tape transfinite
  $\liminf$ trajectories and halting predicates.
- `ITTM1.toLimInfDual`, `ITTM1.toLimInfDualEquiv`, `ITTM1.evalConfigLimInf_toLimInfDual`,
  `ITTM1.firstHaltsAtLimInf_toLimInfDual_iff`, `ITTM1.haltsLimInf_toLimInfDual_iff`: $1$-tape dual
  machine permutation and stage-by-stage $\liminf$ / $\limsup$ negation duality.
- `ITTM3.evalConfigLimInfTapes`, `ITTM3.evalConfigLimInf`, `ITTM3.FirstHaltsAtLimInf`,
  `ITTM3.HaltsLimInf`: $3$-tape general and standard $\liminf$ trajectories and halting predicates.
- `ITTM3.toLimInfDual`, `ITTM3.toLimInfDualEquiv`, `ITTM3.evalConfigLimInfTapes_toLimInfDual`,
  `ITTM3.evalConfigLimInf_toLimInfDual`, `ITTM3.firstHaltsAtLimInf_toLimInfDual_iff`,
  `ITTM3.haltsLimInf_toLimInfDual_iff`: $3$-tape dual machine permutation and stage-by-stage
  $\liminf$ / $\limsup$ negation duality.
-/

@[expose] public section

section OneTapeWelchDuality

namespace ITTM1

section GeneralStates

variable {n : ℕ}

/-- Transfinite ordinal trajectory $c^{\liminf}_\alpha(M, \mathrm{input})$ of a $1$-tape ITTM $M$
on `input` at ordinal stage $\alpha$ under Welch's $\liminf$ limit convention. -/
noncomputable def evalConfigLimInf (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    OneTapeTMConfig (ITTMState n) :=
  transfiniteTrajectory (M.initConfig input) M.step (OneTapeTMConfig.limInfConfig .limit) α

/-- Definitional equality for `ITTM1.evalConfigLimInf`. -/
lemma evalConfigLimInf_def (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.evalConfigLimInf input α =
      transfiniteTrajectory (M.initConfig input) M.step (OneTapeTMConfig.limInfConfig .limit) α :=
  rfl

/-- At stage $0$, `ITTM1.evalConfigLimInf` equals `M.initConfig input`. -/
@[simp, grind =] lemma evalConfigLimInf_zero (M : ITTM1 n) (input : ℕ → Bool) :
    M.evalConfigLimInf input 0 = M.initConfig input :=
  transfiniteTrajectory_zero _ _ _

/-- At successor stage $\alpha + 1$, `ITTM1.evalConfigLimInf` applies `M.step` to stage
$\alpha$. -/
@[simp, grind =] lemma evalConfigLimInf_add_one (M : ITTM1 n) (input : ℕ → Bool)
    (α : Ordinal.{0}) :
    M.evalConfigLimInf input (α + 1) = M.step (M.evalConfigLimInf input α) :=
  transfiniteTrajectory_add_one _ _ _ α

/-- At a successor-limit ordinal `lam`, `ITTM1.evalConfigLimInf` equals
`OneTapeTMConfig.limInfConfig` with control state `ITTMState.limit` and head $0$ along
`Filter.atTop` on `Set.Iio lam`. -/
theorem evalConfigLimInf_of_isSuccLimit (M : ITTM1 n) (input : ℕ → Bool) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) :
    M.evalConfigLimInf input lam =
      OneTapeTMConfig.limInfConfig .limit Filter.atTop
        (fun β : Set.Iio lam ↦ M.evalConfigLimInf input β.val) :=
  transfiniteTrajectory_of_isSuccLimit _ _ _ hlam

/-- At a successor-limit ordinal `lam`, the control state of `ITTM1.evalConfigLimInf` is
`ITTMState.limit`. -/
@[simp, grind =] lemma evalConfigLimInf_state_of_isSuccLimit (M : ITTM1 n) (input : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    (M.evalConfigLimInf input lam).state = .limit := by
  rw [M.evalConfigLimInf_of_isSuccLimit input hlam, OneTapeTMConfig.limInfConfig_state]

/-- At a successor-limit ordinal `lam`, the head position of `ITTM1.evalConfigLimInf` resets to
$0$. -/
@[simp, grind =] lemma evalConfigLimInf_head_of_isSuccLimit (M : ITTM1 n) (input : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    (M.evalConfigLimInf input lam).head = 0 := by
  rw [M.evalConfigLimInf_of_isSuccLimit input hlam, OneTapeTMConfig.limInfConfig_head]

/-- At a successor-limit ordinal `lam`, cell $i$ of `ITTM1.evalConfigLimInf` is the `Filter.liminf`
of cell $i$ across preceding stages $\beta < \mathrm{lam}$. -/
theorem evalConfigLimInf_tape_of_isSuccLimit (M : ITTM1 n) (input : ℕ → Bool) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) (i : ℕ) :
    (M.evalConfigLimInf input lam).tape i =
      Filter.liminf (fun β : Set.Iio lam ↦
          (M.evalConfigLimInf input β.val).tape i) Filter.atTop := by
  rw [M.evalConfigLimInf_of_isSuccLimit input hlam, OneTapeTMConfig.limInfConfig_tape_apply]

/-- At finite ordinal stages $k \in \mathbb{N}$, `ITTM1.evalConfigLimInf` coincides with the
$k$-fold iterate of `ITTM1.step` applied to `ITTM1.initConfig`. -/
theorem evalConfigLimInf_natCast (M : ITTM1 n) (input : ℕ → Bool) (k : ℕ) :
    M.evalConfigLimInf input (k : Ordinal.{0}) = (M.step^[k]) (M.initConfig input) :=
  transfiniteTrajectory_natCast _ _ _ k

/-- Finite-offset halting persistence for $1$-tape ITTMs under Welch's $\liminf$ convention: if
`M.evalConfigLimInf input α` has state `ITTMState.halt`, then stage $\alpha + k$ equals stage
$\alpha$ for every $k \in \mathbb{N}$. -/
theorem evalConfigLimInf_add_natCast_of_state_eq_halt (M : ITTM1 n) {input : ℕ → Bool}
    {α : Ordinal.{0}} (hhalt : (M.evalConfigLimInf input α).state = .halt) (k : ℕ) :
    M.evalConfigLimInf input (α + (k : Ordinal.{0})) = M.evalConfigLimInf input α :=
  transfiniteTrajectory_add_natCast_of_step_eq _ _ _ α (M.step_of_state_eq_halt hhalt) k

/-- Predicate asserting that a $1$-tape ITTM $M$ first enters `ITTMState.halt` on `input` at
ordinal stage $\alpha$ under Welch's $\liminf$ convention. -/
def FirstHaltsAtLimInf (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) : Prop :=
  (M.evalConfigLimInf input α).state = .halt ∧
    ∀ β < α, (M.evalConfigLimInf input β).state ≠ .halt

/-- Definitional equality for `ITTM1.FirstHaltsAtLimInf`. -/
lemma firstHaltsAtLimInf_def (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.FirstHaltsAtLimInf input α =
      ((M.evalConfigLimInf input α).state = .halt ∧
        ∀ β < α, (M.evalConfigLimInf input β).state ≠ .halt) := rfl

/-- Characterization of `ITTM1.FirstHaltsAtLimInf`: under $\liminf$, $M$ is in `ITTMState.halt`
at stage $\alpha$ and in a non-halting state at every stage $\beta < \alpha$. -/
@[simp, grind =] lemma firstHaltsAtLimInf_iff (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.FirstHaltsAtLimInf input α ↔
      (M.evalConfigLimInf input α).state = .halt ∧
        ∀ β < α, (M.evalConfigLimInf input β).state ≠ .halt :=
  Iff.rfl

/-- Uniqueness of the first halting ordinal stage for a $1$-tape ITTM $M$ on `input` under Welch's
$\liminf$ convention. -/
theorem FirstHaltsAtLimInf.unique {M : ITTM1 n} {input : ℕ → Bool} {α₁ α₂ : Ordinal.{0}}
    (h₁ : M.FirstHaltsAtLimInf input α₁) (h₂ : M.FirstHaltsAtLimInf input α₂) : α₁ = α₂ :=
  ordinal_first_unique (P := fun β ↦ (M.evalConfigLimInf input β).state = .halt) h₁ h₂

/-- Predicate asserting that a $1$-tape ITTM $M$ reaches `ITTMState.halt` on `input` at some
ordinal stage $\alpha$ under Welch's $\liminf$ convention. -/
def HaltsLimInf (M : ITTM1 n) (input : ℕ → Bool) : Prop :=
  ∃ α : Ordinal.{0}, (M.evalConfigLimInf input α).state = .halt

/-- Definitional equality for `ITTM1.HaltsLimInf`. -/
lemma haltsLimInf_def (M : ITTM1 n) (input : ℕ → Bool) :
    M.HaltsLimInf input = (∃ α : Ordinal.{0}, (M.evalConfigLimInf input α).state = .halt) := rfl

/-- Characterization of `ITTM1.HaltsLimInf`: there exists an ordinal stage $\alpha$ at which
`M.evalConfigLimInf input α` has state `ITTMState.halt`. -/
@[simp, grind =] lemma haltsLimInf_iff (M : ITTM1 n) (input : ℕ → Bool) :
    M.HaltsLimInf input ↔ ∃ α : Ordinal.{0}, (M.evalConfigLimInf input α).state = .halt :=
  Iff.rfl

/-- A $1$-tape ITTM $M$ halts under $\liminf$ on `input` if and only if there exists an ordinal
stage $\alpha$ at which $M$ first halts under $\liminf$ on `input`. -/
theorem exists_firstHaltsAtLimInf_iff_haltsLimInf (M : ITTM1 n) (input : ℕ → Bool) :
    (∃ α : Ordinal.{0}, M.FirstHaltsAtLimInf input α) ↔ M.HaltsLimInf input :=
  ordinal_exists_first_iff (P := fun β ↦ (M.evalConfigLimInf input β).state = .halt)

/-- Bitwise-negated dual machine $M^{\mathrm{dual}}$ of a $1$-tape ITTM $M$, preserving
`M.initState` and conjugating both the scanned bit and the written bit by Boolean negation in every
active transition. -/
def toLimInfDual (M : ITTM1 n) : ITTM1 n where
  initState := M.initState
  trans := fun q b ↦
    let res := M.trans q (!b)
    (res.1, !res.2.1, res.2.2)

/-- Definitional equality for `ITTM1.toLimInfDual`. -/
lemma toLimInfDual_def (M : ITTM1 n) :
    M.toLimInfDual =
      { initState := M.initState
        trans := fun q b ↦
          let res := M.trans q (!b)
          (res.1, !res.2.1, res.2.2) } := rfl

/-- The initial state of `M.toLimInfDual` equals `M.initState`. -/
@[simp, grind =] lemma toLimInfDual_initState (M : ITTM1 n) :
    M.toLimInfDual.initState = M.initState := rfl

/-- Each transition of `M.toLimInfDual` negates the scanned bit before querying `M.trans` and
negates the written bit. -/
@[simp, grind =] lemma toLimInfDual_trans (M : ITTM1 n) (q : ITTMActiveState n) (b : Bool) :
    M.toLimInfDual.trans q b =
      ((M.trans q (!b)).1, !(M.trans q (!b)).2.1, (M.trans q (!b)).2.2) := rfl

/-- Applying `ITTM1.toLimInfDual` twice returns the original $1$-tape machine. -/
@[simp, grind =] theorem toLimInfDual_toLimInfDual (M : ITTM1 n) :
    M.toLimInfDual.toLimInfDual = M := by
  ext : 1
  · rfl
  · funext q b
    simp

/-- Bitwise dualization `ITTM1.toLimInfDual` is an involution on `ITTM1 n`. -/
theorem toLimInfDual_involutive (n : ℕ) : Function.Involutive (@ITTM1.toLimInfDual n) :=
  toLimInfDual_toLimInfDual

/-- Bitwise dualization `ITTM1.toLimInfDual` is a bijection on `ITTM1 n`. -/
theorem toLimInfDual_bijective (n : ℕ) : Function.Bijective (@ITTM1.toLimInfDual n) :=
  (toLimInfDual_involutive n).bijective

/-- Bitwise dualization `ITTM1.toLimInfDual` bundled as an involutive permutation of `ITTM1 n`. -/
def toLimInfDualEquiv (n : ℕ) : Equiv.Perm (ITTM1 n) :=
  ⟨toLimInfDual, toLimInfDual, toLimInfDual_involutive n, toLimInfDual_involutive n⟩

/-- Definitional equality for `ITTM1.toLimInfDualEquiv`. -/
lemma toLimInfDualEquiv_def (n : ℕ) :
    toLimInfDualEquiv n =
      ⟨toLimInfDual, toLimInfDual, toLimInfDual_involutive n, toLimInfDual_involutive n⟩ := rfl

/-- Forward evaluation of `ITTM1.toLimInfDualEquiv` applies `ITTM1.toLimInfDual`. -/
@[simp, grind =] lemma toLimInfDualEquiv_apply (M : ITTM1 n) :
    toLimInfDualEquiv n M = M.toLimInfDual := rfl

/-- Inverse evaluation of `ITTM1.toLimInfDualEquiv` applies `ITTM1.toLimInfDual`. -/
@[simp, grind =] lemma toLimInfDualEquiv_symm_apply (M : ITTM1 n) :
    (toLimInfDualEquiv n).symm M = M.toLimInfDual := rfl

/-- Single-step commutation between `ITTM1.step` on `M.toLimInfDual` and bitwise tape negation
`negTape` on $1$-tape configurations. -/
theorem step_toLimInfDual (M : ITTM1 n) (c : OneTapeTMConfig (ITTMState n)) :
    M.toLimInfDual.step ⟨c.state, c.head, negTape c.tape⟩ =
      ⟨(M.step c).state, (M.step c).head, negTape (M.step c).tape⟩ := by
  rcases c with ⟨_ | _ | i, h, T⟩ <;> simp

/-- Welch's stage-by-stage negation duality for $1$-tape ITTMs: at every ordinal stage $\alpha$,
`M.toLimInfDual.evalConfigLimInf (negTape input) α` has the same control state and head position as
`M.evalConfig input α`, and its tape is `negTape (M.evalConfig input α).tape`. -/
theorem evalConfigLimInf_toLimInfDual (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.toLimInfDual.evalConfigLimInf (negTape input) α =
      ⟨(M.evalConfig input α).state, (M.evalConfig input α).head,
        negTape (M.evalConfig input α).tape⟩ := by
  induction α using Ordinal.limitRecOn with
  | zero => ext <;> simp
  | add_one α ih => rw [evalConfigLimInf_add_one, ih, evalConfig_add_one, step_toLimInfDual]
  | limit lam hlam ih =>
    ext i
    · simp [hlam]
    · simp [hlam]
    · dsimp only
      rw [M.toLimInfDual.evalConfigLimInf_tape_of_isSuccLimit (negTape input) hlam i,
        negTape_apply, M.evalConfig_tape_of_isSuccLimit input hlam i, ← bool_liminf_not]
      exact congrArg (Filter.liminf · Filter.atTop) (funext fun β ↦ by simp [ih β.val β.property])

/-- Control-state projection of `ITTM1.evalConfigLimInf_toLimInfDual`. -/
@[simp, grind =]
lemma evalConfigLimInf_toLimInfDual_state (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    (M.toLimInfDual.evalConfigLimInf (negTape input) α).state = (M.evalConfig input α).state := by
  rw [evalConfigLimInf_toLimInfDual]

/-- Head-position projection of `ITTM1.evalConfigLimInf_toLimInfDual`. -/
@[simp, grind =]
lemma evalConfigLimInf_toLimInfDual_head (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    (M.toLimInfDual.evalConfigLimInf (negTape input) α).head = (M.evalConfig input α).head := by
  rw [evalConfigLimInf_toLimInfDual]

/-- Tape projection of `ITTM1.evalConfigLimInf_toLimInfDual`. -/
@[simp, grind =]
lemma evalConfigLimInf_toLimInfDual_tape (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    (M.toLimInfDual.evalConfigLimInf (negTape input) α).tape =
      negTape (M.evalConfig input α).tape := by
  rw [evalConfigLimInf_toLimInfDual]

/-- `M.toLimInfDual` first halts under $\liminf$ on `negTape input` at ordinal stage $\alpha$ if and
only if $M$ first halts under $\limsup$ on `input` at ordinal stage $\alpha$. -/
@[grind =]
theorem firstHaltsAtLimInf_toLimInfDual_iff (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.toLimInfDual.FirstHaltsAtLimInf (negTape input) α ↔ M.FirstHaltsAt input α := by
  simp

/-- `M.toLimInfDual` halts under $\liminf$ on `negTape input` if and only if $M$ halts under
$\limsup$ on `input`. -/
@[grind =]
theorem haltsLimInf_toLimInfDual_iff (M : ITTM1 n) (input : ℕ → Bool) :
    M.toLimInfDual.HaltsLimInf (negTape input) ↔ M.Halts input := by
  simp

end GeneralStates

section Witnesses

/-- Positive witness on `ITTM1 1` starting in `ITTMState.halt` and first halting at stage $0$ under
Welch's $\liminf$ convention. -/
theorem exists_firstHaltsAtLimInf_zero (input : ℕ → Bool) :
    ∃ M : ITTM1 1, M.FirstHaltsAtLimInf input 0 := by
  obtain ⟨M, hM⟩ := exists_firstHaltsAt_zero (negTape input)
  exact ⟨M.toLimInfDual,
    by simpa using (M.firstHaltsAtLimInf_toLimInfDual_iff (negTape input) 0).mpr hM⟩

/-- Positive witness on `ITTM1 1` first halting at stage $1$ under Welch's $\liminf$ convention. -/
theorem exists_firstHaltsAtLimInf_one (input : ℕ → Bool) :
    ∃ M : ITTM1 1, M.FirstHaltsAtLimInf input 1 := by
  obtain ⟨M, hM⟩ := exists_firstHaltsAt_one (negTape input)
  exact ⟨M.toLimInfDual,
    by simpa using (M.firstHaltsAtLimInf_toLimInfDual_iff (negTape input) 1).mpr hM⟩

/-- Positive witness for `ITTM1.HaltsLimInf` on the nontrivial machine carrier `ITTM1 1`. -/
theorem exists_haltsLimInf (input : ℕ → Bool) : ∃ M : ITTM1 1, M.HaltsLimInf input := by
  obtain ⟨M, hM⟩ := exists_halts (negTape input)
  exact ⟨M.toLimInfDual, by simpa using (M.haltsLimInf_toLimInfDual_iff (negTape input)).mpr hM⟩

/-- Negative witness for `ITTM1.HaltsLimInf` on the nontrivial machine carrier `ITTM1 1`. -/
theorem exists_not_haltsLimInf (input : ℕ → Bool) : ∃ M : ITTM1 1, ¬ M.HaltsLimInf input := by
  obtain ⟨M, hM⟩ := exists_not_halts (negTape input)
  exact ⟨M.toLimInfDual, fun h ↦
    hM ((M.haltsLimInf_toLimInfDual_iff (negTape input)).mp (by simpa using h))⟩

end Witnesses

end ITTM1

end OneTapeWelchDuality

section ThreeTapeWelchDuality

namespace ITTM3

section GeneralStates

variable {n : ℕ}

/-- General transfinite ordinal trajectory
$c^{\liminf}_\alpha(M, \mathrm{inT}, \mathrm{scrT}, \mathrm{outT})$ of a $3$-tape ITTM $M$ from
specified initial input, scratch, and output tapes under Welch's $\liminf$ convention. -/
noncomputable def evalConfigLimInfTapes (M : ITTM3 n) (inT scrT outT : ℕ → Bool)
    (α : Ordinal.{0}) : ITTM3Config (ITTMState n) :=
  transfiniteTrajectory (M.initConfigTapes inT scrT outT) M.step
    (ITTM3Config.limInfConfig .limit) α

/-- Definitional equality for `ITTM3.evalConfigLimInfTapes`. -/
lemma evalConfigLimInfTapes_def (M : ITTM3 n) (inT scrT outT : ℕ → Bool) (α : Ordinal.{0}) :
    M.evalConfigLimInfTapes inT scrT outT α =
      transfiniteTrajectory (M.initConfigTapes inT scrT outT) M.step
        (ITTM3Config.limInfConfig .limit) α := rfl

/-- At stage $0$, `ITTM3.evalConfigLimInfTapes` equals `M.initConfigTapes inT scrT outT`. -/
@[simp, grind =]
lemma evalConfigLimInfTapes_zero (M : ITTM3 n) (inT scrT outT : ℕ → Bool) :
    M.evalConfigLimInfTapes inT scrT outT 0 = M.initConfigTapes inT scrT outT :=
  transfiniteTrajectory_zero _ _ _

/-- At successor stage $\alpha + 1$, `ITTM3.evalConfigLimInfTapes` applies `M.step` to stage
$\alpha$. -/
@[simp, grind =]
lemma evalConfigLimInfTapes_add_one (M : ITTM3 n) (inT scrT outT : ℕ → Bool) (α : Ordinal.{0}) :
    M.evalConfigLimInfTapes inT scrT outT (α + 1) =
      M.step (M.evalConfigLimInfTapes inT scrT outT α) :=
  transfiniteTrajectory_add_one _ _ _ α

/-- At a successor-limit ordinal `lam`, `ITTM3.evalConfigLimInfTapes` equals
`ITTM3Config.limInfConfig` with control state `ITTMState.limit` and head $0$ along `Filter.atTop`
on `Set.Iio lam`. -/
theorem evalConfigLimInfTapes_of_isSuccLimit (M : ITTM3 n) (inT scrT outT : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    M.evalConfigLimInfTapes inT scrT outT lam =
      ITTM3Config.limInfConfig .limit Filter.atTop
        (fun β : Set.Iio lam ↦ M.evalConfigLimInfTapes inT scrT outT β.val) :=
  transfiniteTrajectory_of_isSuccLimit _ _ _ hlam

/-- At a successor-limit ordinal `lam`, the control state of `ITTM3.evalConfigLimInfTapes` is
`ITTMState.limit`. -/
@[simp, grind =]
lemma evalConfigLimInfTapes_state_of_isSuccLimit (M : ITTM3 n) (inT scrT outT : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    (M.evalConfigLimInfTapes inT scrT outT lam).state = .limit := by
  rw [M.evalConfigLimInfTapes_of_isSuccLimit inT scrT outT hlam, ITTM3Config.limInfConfig_state]

/-- At a successor-limit ordinal `lam`, the shared head position of `ITTM3.evalConfigLimInfTapes`
resets to $0$. -/
@[simp, grind =]
lemma evalConfigLimInfTapes_head_of_isSuccLimit (M : ITTM3 n) (inT scrT outT : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    (M.evalConfigLimInfTapes inT scrT outT lam).head = 0 := by
  rw [M.evalConfigLimInfTapes_of_isSuccLimit inT scrT outT hlam, ITTM3Config.limInfConfig_head]

/-- At a successor-limit ordinal `lam`, cell $i$ of `ITTM3Config.inputTape` on
`ITTM3.evalConfigLimInfTapes` equals `Filter.liminf` across preceding stages $\beta < \mathrm{lam}$.
-/
theorem evalConfigLimInfTapes_inputTape_of_isSuccLimit (M : ITTM3 n) (inT scrT outT : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) (i : ℕ) :
    (M.evalConfigLimInfTapes inT scrT outT lam).inputTape i =
      Filter.liminf
        (fun β : Set.Iio lam ↦ (M.evalConfigLimInfTapes inT scrT outT β.val).inputTape i)
        Filter.atTop := by
  rw [M.evalConfigLimInfTapes_of_isSuccLimit inT scrT outT hlam,
    ITTM3Config.limInfConfig_inputTape_apply]

/-- At a successor-limit ordinal `lam`, cell $i$ of `ITTM3Config.scratchTape` on
`ITTM3.evalConfigLimInfTapes` equals `Filter.liminf` across preceding stages $\beta < \mathrm{lam}$.
-/
theorem evalConfigLimInfTapes_scratchTape_of_isSuccLimit (M : ITTM3 n) (inT scrT outT : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) (i : ℕ) :
    (M.evalConfigLimInfTapes inT scrT outT lam).scratchTape i =
      Filter.liminf
        (fun β : Set.Iio lam ↦ (M.evalConfigLimInfTapes inT scrT outT β.val).scratchTape i)
        Filter.atTop := by
  rw [M.evalConfigLimInfTapes_of_isSuccLimit inT scrT outT hlam,
    ITTM3Config.limInfConfig_scratchTape_apply]

/-- At a successor-limit ordinal `lam`, cell $i$ of `ITTM3Config.outputTape` on
`ITTM3.evalConfigLimInfTapes` equals `Filter.liminf` across preceding stages $\beta < \mathrm{lam}$.
-/
theorem evalConfigLimInfTapes_outputTape_of_isSuccLimit (M : ITTM3 n) (inT scrT outT : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) (i : ℕ) :
    (M.evalConfigLimInfTapes inT scrT outT lam).outputTape i =
      Filter.liminf
        (fun β : Set.Iio lam ↦ (M.evalConfigLimInfTapes inT scrT outT β.val).outputTape i)
        Filter.atTop := by
  rw [M.evalConfigLimInfTapes_of_isSuccLimit inT scrT outT hlam,
    ITTM3Config.limInfConfig_outputTape_apply]

/-- At finite ordinal stages $k \in \mathbb{N}$, `ITTM3.evalConfigLimInfTapes` coincides with the
$k$-fold iterate of `ITTM3.step` applied to `ITTM3.initConfigTapes`. -/
theorem evalConfigLimInfTapes_natCast (M : ITTM3 n) (inT scrT outT : ℕ → Bool) (k : ℕ) :
    M.evalConfigLimInfTapes inT scrT outT (k : Ordinal.{0}) =
      (M.step^[k]) (M.initConfigTapes inT scrT outT) :=
  transfiniteTrajectory_natCast _ _ _ k

/-- Standard Welch $\liminf$ transfinite ordinal trajectory $c^{\liminf}_\alpha(M, \mathrm{input})$
of a $3$-tape ITTM $M$ on `input`, initializing the scratch and output tapes to the
$\liminf$-neutral all-`true` tape $\neg \widehat{0}$ (`negTape (unaryTape 0)`). -/
noncomputable def evalConfigLimInf (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    ITTM3Config (ITTMState n) :=
  M.evalConfigLimInfTapes input (negTape (unaryTape 0)) (negTape (unaryTape 0)) α

/-- Definitional equality for `ITTM3.evalConfigLimInf`. -/
lemma evalConfigLimInf_def (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.evalConfigLimInf input α =
      M.evalConfigLimInfTapes input (negTape (unaryTape 0)) (negTape (unaryTape 0)) α := rfl

/-- At stage $0$, `ITTM3.evalConfigLimInf` initializes input to `input` and scratch and output
tapes to `negTape (unaryTape 0)`. -/
@[simp, grind =]
lemma evalConfigLimInf_zero (M : ITTM3 n) (input : ℕ → Bool) :
    M.evalConfigLimInf input 0 =
      M.initConfigTapes input (negTape (unaryTape 0)) (negTape (unaryTape 0)) :=
  M.evalConfigLimInfTapes_zero input (negTape (unaryTape 0)) (negTape (unaryTape 0))

/-- At successor stage $\alpha + 1$, `ITTM3.evalConfigLimInf` applies `M.step` to stage
$\alpha$. -/
@[simp, grind =]
lemma evalConfigLimInf_add_one (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.evalConfigLimInf input (α + 1) = M.step (M.evalConfigLimInf input α) :=
  M.evalConfigLimInfTapes_add_one input (negTape (unaryTape 0)) (negTape (unaryTape 0)) α

/-- At a successor-limit ordinal `lam`, `ITTM3.evalConfigLimInf` equals `ITTM3Config.limInfConfig`
with control state `ITTMState.limit` and head $0$ along `Filter.atTop` on `Set.Iio lam`. -/
theorem evalConfigLimInf_of_isSuccLimit (M : ITTM3 n) (input : ℕ → Bool) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) :
    M.evalConfigLimInf input lam =
      ITTM3Config.limInfConfig .limit Filter.atTop
        (fun β : Set.Iio lam ↦ M.evalConfigLimInf input β.val) :=
  M.evalConfigLimInfTapes_of_isSuccLimit input (negTape (unaryTape 0)) (negTape (unaryTape 0)) hlam

/-- At a successor-limit ordinal `lam`, the control state of `ITTM3.evalConfigLimInf` is
`ITTMState.limit`. -/
@[simp, grind =]
lemma evalConfigLimInf_state_of_isSuccLimit (M : ITTM3 n) (input : ℕ → Bool) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) :
    (M.evalConfigLimInf input lam).state = .limit :=
  M.evalConfigLimInfTapes_state_of_isSuccLimit input (negTape (unaryTape 0))
    (negTape (unaryTape 0)) hlam

/-- At a successor-limit ordinal `lam`, the shared head position of `ITTM3.evalConfigLimInf` resets
to $0$. -/
@[simp, grind =]
lemma evalConfigLimInf_head_of_isSuccLimit (M : ITTM3 n) (input : ℕ → Bool) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) :
    (M.evalConfigLimInf input lam).head = 0 :=
  M.evalConfigLimInfTapes_head_of_isSuccLimit input (negTape (unaryTape 0))
    (negTape (unaryTape 0)) hlam

/-- At a successor-limit ordinal `lam`, cell $i$ of `ITTM3Config.inputTape` on
`ITTM3.evalConfigLimInf` equals `Filter.liminf` across preceding stages $\beta < \mathrm{lam}$. -/
theorem evalConfigLimInf_inputTape_of_isSuccLimit (M : ITTM3 n) (input : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) (i : ℕ) :
    (M.evalConfigLimInf input lam).inputTape i =
      Filter.liminf (fun β : Set.Iio lam ↦ (M.evalConfigLimInf input β.val).inputTape i)
        Filter.atTop :=
  M.evalConfigLimInfTapes_inputTape_of_isSuccLimit input (negTape (unaryTape 0))
    (negTape (unaryTape 0)) hlam i

/-- At a successor-limit ordinal `lam`, cell $i$ of `ITTM3Config.scratchTape` on
`ITTM3.evalConfigLimInf` equals `Filter.liminf` across preceding stages $\beta < \mathrm{lam}$. -/
theorem evalConfigLimInf_scratchTape_of_isSuccLimit (M : ITTM3 n) (input : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) (i : ℕ) :
    (M.evalConfigLimInf input lam).scratchTape i =
      Filter.liminf (fun β : Set.Iio lam ↦ (M.evalConfigLimInf input β.val).scratchTape i)
        Filter.atTop :=
  M.evalConfigLimInfTapes_scratchTape_of_isSuccLimit input (negTape (unaryTape 0))
    (negTape (unaryTape 0)) hlam i

/-- At a successor-limit ordinal `lam`, cell $i$ of `ITTM3Config.outputTape` on
`ITTM3.evalConfigLimInf` equals `Filter.liminf` across preceding stages $\beta < \mathrm{lam}$. -/
theorem evalConfigLimInf_outputTape_of_isSuccLimit (M : ITTM3 n) (input : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) (i : ℕ) :
    (M.evalConfigLimInf input lam).outputTape i =
      Filter.liminf (fun β : Set.Iio lam ↦ (M.evalConfigLimInf input β.val).outputTape i)
        Filter.atTop :=
  M.evalConfigLimInfTapes_outputTape_of_isSuccLimit input (negTape (unaryTape 0))
    (negTape (unaryTape 0)) hlam i

/-- At finite ordinal stages $k \in \mathbb{N}$, `ITTM3.evalConfigLimInf` coincides with the
$k$-fold iterate of `ITTM3.step` on its $\liminf$ initial configuration. -/
theorem evalConfigLimInf_natCast (M : ITTM3 n) (input : ℕ → Bool) (k : ℕ) :
    M.evalConfigLimInf input (k : Ordinal.{0}) =
      (M.step^[k]) (M.initConfigTapes input (negTape (unaryTape 0)) (negTape (unaryTape 0))) :=
  M.evalConfigLimInfTapes_natCast input (negTape (unaryTape 0)) (negTape (unaryTape 0)) k

/-- Finite-offset halting persistence for $3$-tape ITTMs under Welch's $\liminf$ convention: if
`M.evalConfigLimInf input α` has state `ITTMState.halt`, then stage $\alpha + k$ equals stage
$\alpha$ for every $k \in \mathbb{N}$. -/
theorem evalConfigLimInf_add_natCast_of_state_eq_halt (M : ITTM3 n) {input : ℕ → Bool}
    {α : Ordinal.{0}} (hhalt : (M.evalConfigLimInf input α).state = .halt) (k : ℕ) :
    M.evalConfigLimInf input (α + (k : Ordinal.{0})) = M.evalConfigLimInf input α := by
  rw [evalConfigLimInf_def, evalConfigLimInfTapes_def] at hhalt ⊢
  exact transfiniteTrajectory_add_natCast_of_step_eq _ _ _ α (M.step_of_state_eq_halt hhalt) k

/-- Predicate asserting that a $3$-tape ITTM $M$ first enters `ITTMState.halt` on `input` at
ordinal stage $\alpha$ under Welch's $\liminf$ convention. -/
def FirstHaltsAtLimInf (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) : Prop :=
  (M.evalConfigLimInf input α).state = .halt ∧
    ∀ β < α, (M.evalConfigLimInf input β).state ≠ .halt

/-- Definitional equality for `ITTM3.FirstHaltsAtLimInf`. -/
lemma firstHaltsAtLimInf_def (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.FirstHaltsAtLimInf input α =
      ((M.evalConfigLimInf input α).state = .halt ∧
        ∀ β < α, (M.evalConfigLimInf input β).state ≠ .halt) := rfl

/-- Characterization of `ITTM3.FirstHaltsAtLimInf`: under $\liminf$, $M$ is in `ITTMState.halt`
at stage $\alpha$ and in a non-halting state at every stage $\beta < \alpha$. -/
@[simp, grind =] lemma firstHaltsAtLimInf_iff (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.FirstHaltsAtLimInf input α ↔
      (M.evalConfigLimInf input α).state = .halt ∧
        ∀ β < α, (M.evalConfigLimInf input β).state ≠ .halt :=
  Iff.rfl

/-- Uniqueness of the first halting ordinal stage for a $3$-tape ITTM $M$ on `input` under Welch's
$\liminf$ convention. -/
theorem FirstHaltsAtLimInf.unique {M : ITTM3 n} {input : ℕ → Bool} {α₁ α₂ : Ordinal.{0}}
    (h₁ : M.FirstHaltsAtLimInf input α₁) (h₂ : M.FirstHaltsAtLimInf input α₂) : α₁ = α₂ :=
  ordinal_first_unique (P := fun β ↦ (M.evalConfigLimInf input β).state = .halt) h₁ h₂

/-- Predicate asserting that a $3$-tape ITTM $M$ reaches `ITTMState.halt` on `input` at some
ordinal stage $\alpha$ under Welch's $\liminf$ convention. -/
def HaltsLimInf (M : ITTM3 n) (input : ℕ → Bool) : Prop :=
  ∃ α : Ordinal.{0}, (M.evalConfigLimInf input α).state = .halt

/-- Definitional equality for `ITTM3.HaltsLimInf`. -/
lemma haltsLimInf_def (M : ITTM3 n) (input : ℕ → Bool) :
    M.HaltsLimInf input = (∃ α : Ordinal.{0}, (M.evalConfigLimInf input α).state = .halt) := rfl

/-- Characterization of `ITTM3.HaltsLimInf`: there exists an ordinal stage $\alpha$ at which
`M.evalConfigLimInf input α` has state `ITTMState.halt`. -/
@[simp, grind =] lemma haltsLimInf_iff (M : ITTM3 n) (input : ℕ → Bool) :
    M.HaltsLimInf input ↔ ∃ α : Ordinal.{0}, (M.evalConfigLimInf input α).state = .halt :=
  Iff.rfl

/-- A $3$-tape ITTM $M$ halts under $\liminf$ on `input` if and only if there exists an ordinal
stage $\alpha$ at which $M$ first halts under $\liminf$ on `input`. -/
theorem exists_firstHaltsAtLimInf_iff_haltsLimInf (M : ITTM3 n) (input : ℕ → Bool) :
    (∃ α : Ordinal.{0}, M.FirstHaltsAtLimInf input α) ↔ M.HaltsLimInf input :=
  ordinal_exists_first_iff (P := fun β ↦ (M.evalConfigLimInf input β).state = .halt)

/-- Bitwise-negated dual machine $M^{\mathrm{dual}}$ of a $3$-tape ITTM $M$, preserving
`M.initState` and conjugating all three scanned bits and all three written bits by Boolean negation
in every active transition. -/
def toLimInfDual (M : ITTM3 n) : ITTM3 n where
  initState := M.initState
  trans := fun q b₁ b₂ b₃ ↦
    let res := M.trans q (!b₁) (!b₂) (!b₃)
    (res.1, (!res.2.1.1, !res.2.1.2.1, !res.2.1.2.2), res.2.2)

/-- Definitional equality for `ITTM3.toLimInfDual`. -/
lemma toLimInfDual_def (M : ITTM3 n) :
    M.toLimInfDual =
      { initState := M.initState
        trans := fun q b₁ b₂ b₃ ↦
          let res := M.trans q (!b₁) (!b₂) (!b₃)
          (res.1, (!res.2.1.1, !res.2.1.2.1, !res.2.1.2.2), res.2.2) } := rfl

/-- The initial state of `M.toLimInfDual` equals `M.initState`. -/
@[simp, grind =] lemma toLimInfDual_initState (M : ITTM3 n) :
    M.toLimInfDual.initState = M.initState := rfl

/-- Each transition of `M.toLimInfDual` negates the three scanned bits before querying `M.trans`
and negates the three written bits. -/
@[simp, grind =]
lemma toLimInfDual_trans (M : ITTM3 n) (q : ITTMActiveState n) (b₁ b₂ b₃ : Bool) :
    M.toLimInfDual.trans q b₁ b₂ b₃ =
      let res := M.trans q (!b₁) (!b₂) (!b₃)
      (res.1, (!res.2.1.1, !res.2.1.2.1, !res.2.1.2.2), res.2.2) := rfl

/-- Applying `ITTM3.toLimInfDual` twice returns the original $3$-tape machine. -/
@[simp, grind =] theorem toLimInfDual_toLimInfDual (M : ITTM3 n) :
    M.toLimInfDual.toLimInfDual = M := by
  ext : 1
  · rfl
  · funext q b₁ b₂ b₃
    simp

/-- Bitwise dualization `ITTM3.toLimInfDual` is an involution on `ITTM3 n`. -/
theorem toLimInfDual_involutive (n : ℕ) : Function.Involutive (@ITTM3.toLimInfDual n) :=
  toLimInfDual_toLimInfDual

/-- Bitwise dualization `ITTM3.toLimInfDual` is a bijection on `ITTM3 n`. -/
theorem toLimInfDual_bijective (n : ℕ) : Function.Bijective (@ITTM3.toLimInfDual n) :=
  (toLimInfDual_involutive n).bijective

/-- Bitwise dualization `ITTM3.toLimInfDual` bundled as an involutive permutation of `ITTM3 n`. -/
def toLimInfDualEquiv (n : ℕ) : Equiv.Perm (ITTM3 n) :=
  ⟨toLimInfDual, toLimInfDual, toLimInfDual_involutive n, toLimInfDual_involutive n⟩

/-- Definitional equality for `ITTM3.toLimInfDualEquiv`. -/
lemma toLimInfDualEquiv_def (n : ℕ) :
    toLimInfDualEquiv n =
      ⟨toLimInfDual, toLimInfDual, toLimInfDual_involutive n, toLimInfDual_involutive n⟩ := rfl

/-- Forward evaluation of `ITTM3.toLimInfDualEquiv` applies `ITTM3.toLimInfDual`. -/
@[simp, grind =] lemma toLimInfDualEquiv_apply (M : ITTM3 n) :
    toLimInfDualEquiv n M = M.toLimInfDual := rfl

/-- Inverse evaluation of `ITTM3.toLimInfDualEquiv` applies `ITTM3.toLimInfDual`. -/
@[simp, grind =] lemma toLimInfDualEquiv_symm_apply (M : ITTM3 n) :
    (toLimInfDualEquiv n).symm M = M.toLimInfDual := rfl

/-- Single-step commutation between `ITTM3.step` on `M.toLimInfDual` and bitwise tape negation
`negTape` across all three tapes of a $3$-tape configuration. -/
theorem step_toLimInfDual (M : ITTM3 n) (c : ITTM3Config (ITTMState n)) :
    M.toLimInfDual.step
        ⟨c.state, c.head, negTape c.inputTape, negTape c.scratchTape, negTape c.outputTape⟩ =
      ⟨(M.step c).state, (M.step c).head, negTape (M.step c).inputTape,
        negTape (M.step c).scratchTape, negTape (M.step c).outputTape⟩ := by
  rcases c with ⟨_ | _ | i, h, inT, scrT, outT⟩ <;> simp

/-- Welch's stage-by-stage negation duality for $3$-tape ITTMs from arbitrary initial tapes: at
every ordinal stage $\alpha$, the $\liminf$ configuration of `M.toLimInfDual` on negated initial
tapes has the same state and head position as the $\limsup$ configuration of `M`, with all three
tapes bitwise negated. -/
theorem evalConfigLimInfTapes_toLimInfDual (M : ITTM3 n) (inT scrT outT : ℕ → Bool)
    (α : Ordinal.{0}) :
    M.toLimInfDual.evalConfigLimInfTapes (negTape inT) (negTape scrT) (negTape outT) α =
      ⟨(M.evalConfigTapes inT scrT outT α).state, (M.evalConfigTapes inT scrT outT α).head,
        negTape (M.evalConfigTapes inT scrT outT α).inputTape,
        negTape (M.evalConfigTapes inT scrT outT α).scratchTape,
        negTape (M.evalConfigTapes inT scrT outT α).outputTape⟩ := by
  induction α using Ordinal.limitRecOn with
  | zero => ext <;> simp
  | add_one α ih =>
    rw [evalConfigLimInfTapes_add_one, ih, evalConfigTapes_add_one, step_toLimInfDual]
  | limit lam hlam ih =>
    ext i
    · simp [hlam]
    · simp [hlam]
    · dsimp only
      rw [evalConfigLimInfTapes_inputTape_of_isSuccLimit _ _ _ _ hlam i, negTape_apply,
        evalConfigTapes_inputTape_of_isSuccLimit _ _ _ _ hlam i, ← bool_liminf_not]
      exact congrArg (Filter.liminf · Filter.atTop) (funext fun β ↦ by simp [ih β.val β.property])
    · dsimp only
      rw [evalConfigLimInfTapes_scratchTape_of_isSuccLimit _ _ _ _ hlam i, negTape_apply,
        evalConfigTapes_scratchTape_of_isSuccLimit _ _ _ _ hlam i, ← bool_liminf_not]
      exact congrArg (Filter.liminf · Filter.atTop) (funext fun β ↦ by simp [ih β.val β.property])
    · dsimp only
      rw [evalConfigLimInfTapes_outputTape_of_isSuccLimit _ _ _ _ hlam i, negTape_apply,
        evalConfigTapes_outputTape_of_isSuccLimit _ _ _ _ hlam i, ← bool_liminf_not]
      exact congrArg (Filter.liminf · Filter.atTop) (funext fun β ↦ by simp [ih β.val β.property])

/-- Welch's stage-by-stage negation duality for $3$-tape ITTMs on standard initial configurations:
at every ordinal stage $\alpha$, `M.toLimInfDual.evalConfigLimInf (negTape input) α` has the same
control state and head position as `M.evalConfig input α`, with input, scratch, and output tapes
bitwise negated. -/
theorem evalConfigLimInf_toLimInfDual (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.toLimInfDual.evalConfigLimInf (negTape input) α =
      ⟨(M.evalConfig input α).state, (M.evalConfig input α).head,
        negTape (M.evalConfig input α).inputTape, negTape (M.evalConfig input α).scratchTape,
        negTape (M.evalConfig input α).outputTape⟩ := by
  rw [evalConfigLimInf_def, M.evalConfig_def,
    M.evalConfigLimInfTapes_toLimInfDual input (unaryTape 0) (unaryTape 0) α]

/-- Control-state projection of `ITTM3.evalConfigLimInf_toLimInfDual`. -/
@[simp, grind =]
lemma evalConfigLimInf_toLimInfDual_state (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    (M.toLimInfDual.evalConfigLimInf (negTape input) α).state = (M.evalConfig input α).state := by
  rw [evalConfigLimInf_toLimInfDual]

/-- Shared head-position projection of `ITTM3.evalConfigLimInf_toLimInfDual`. -/
@[simp, grind =]
lemma evalConfigLimInf_toLimInfDual_head (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    (M.toLimInfDual.evalConfigLimInf (negTape input) α).head = (M.evalConfig input α).head := by
  rw [evalConfigLimInf_toLimInfDual]

/-- Input-tape projection of `ITTM3.evalConfigLimInf_toLimInfDual`. -/
@[simp, grind =]
lemma evalConfigLimInf_toLimInfDual_inputTape (M : ITTM3 n) (input : ℕ → Bool)
    (α : Ordinal.{0}) :
    (M.toLimInfDual.evalConfigLimInf (negTape input) α).inputTape =
      negTape (M.evalConfig input α).inputTape := by
  rw [evalConfigLimInf_toLimInfDual]

/-- Scratch-tape projection of `ITTM3.evalConfigLimInf_toLimInfDual`. -/
@[simp, grind =]
lemma evalConfigLimInf_toLimInfDual_scratchTape (M : ITTM3 n) (input : ℕ → Bool)
    (α : Ordinal.{0}) :
    (M.toLimInfDual.evalConfigLimInf (negTape input) α).scratchTape =
      negTape (M.evalConfig input α).scratchTape := by
  rw [evalConfigLimInf_toLimInfDual]

/-- Output-tape projection of `ITTM3.evalConfigLimInf_toLimInfDual`. -/
@[simp, grind =]
lemma evalConfigLimInf_toLimInfDual_outputTape (M : ITTM3 n) (input : ℕ → Bool)
    (α : Ordinal.{0}) :
    (M.toLimInfDual.evalConfigLimInf (negTape input) α).outputTape =
      negTape (M.evalConfig input α).outputTape := by
  rw [evalConfigLimInf_toLimInfDual]

/-- `M.toLimInfDual` first halts under $\liminf$ on `negTape input` at ordinal stage $\alpha$ if and
only if $M$ first halts under $\limsup$ on `input` at ordinal stage $\alpha$. -/
@[grind =]
theorem firstHaltsAtLimInf_toLimInfDual_iff (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.toLimInfDual.FirstHaltsAtLimInf (negTape input) α ↔ M.FirstHaltsAt input α := by
  simp

/-- `M.toLimInfDual` halts under $\liminf$ on `negTape input` if and only if $M$ halts under
$\limsup$ on `input`. -/
@[grind =]
theorem haltsLimInf_toLimInfDual_iff (M : ITTM3 n) (input : ℕ → Bool) :
    M.toLimInfDual.HaltsLimInf (negTape input) ↔ M.Halts input := by
  simp

end GeneralStates

section Witnesses

/-- Positive witness on `ITTM3 1` starting in `ITTMState.halt` and first halting at stage $0$ under
Welch's $\liminf$ convention. -/
theorem exists_firstHaltsAtLimInf_zero (input : ℕ → Bool) :
    ∃ M : ITTM3 1, M.FirstHaltsAtLimInf input 0 := by
  obtain ⟨M, hM⟩ := exists_firstHaltsAt_zero (negTape input)
  exact ⟨M.toLimInfDual,
    by simpa using (M.firstHaltsAtLimInf_toLimInfDual_iff (negTape input) 0).mpr hM⟩

/-- Positive witness on `ITTM3 1` first halting at stage $1$ under Welch's $\liminf$ convention. -/
theorem exists_firstHaltsAtLimInf_one (input : ℕ → Bool) :
    ∃ M : ITTM3 1, M.FirstHaltsAtLimInf input 1 := by
  obtain ⟨M, hM⟩ := exists_firstHaltsAt_one (negTape input)
  exact ⟨M.toLimInfDual,
    by simpa using (M.firstHaltsAtLimInf_toLimInfDual_iff (negTape input) 1).mpr hM⟩

/-- Positive witness for `ITTM3.HaltsLimInf` on the nontrivial machine carrier `ITTM3 1`. -/
theorem exists_haltsLimInf (input : ℕ → Bool) : ∃ M : ITTM3 1, M.HaltsLimInf input := by
  obtain ⟨M, hM⟩ := exists_halts (negTape input)
  exact ⟨M.toLimInfDual,
    by simpa using (M.haltsLimInf_toLimInfDual_iff (negTape input)).mpr hM⟩

/-- Negative witness for `ITTM3.HaltsLimInf` on the nontrivial machine carrier `ITTM3 1`. -/
theorem exists_not_haltsLimInf (input : ℕ → Bool) : ∃ M : ITTM3 1, ¬ M.HaltsLimInf input := by
  obtain ⟨M, hM⟩ := exists_not_halts (negTape input)
  exact ⟨M.toLimInfDual, fun h ↦
    hM ((M.haltsLimInf_toLimInfDual_iff (negTape input)).mp (by simpa using h))⟩

end Witnesses

end ITTM3

end ThreeTapeWelchDuality
