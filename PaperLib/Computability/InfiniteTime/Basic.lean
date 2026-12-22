module

public import PaperLib.Computability.InfiniteTime.Defs
public import PaperLib.Computability.InfiniteTime.LimitConfig
public import PaperLib.Computability.TMComputable.BusyBeaver
public import Mathlib.Data.PFun

/-!
# Transfinite Trajectories, Halting Semantics, and Infinite-Time Computability

This module develops $3$-tape filter limit configurations, transfinite ordinal execution
trajectories, well-ordered first halting stages, canonical trajectory embeddings, and infinite-time
computability classes for deterministic $1$-tape (`ITTM1`) and $3$-tape (`ITTM3`) Infinite-Time
Turing Machines over one-way infinite binary tapes $\mathbb{N} \to \mathrm{Bool}$:

- Filter-based limit superior and limit inferior $3$-tape configurations
  (`ITTM3Config.limSupConfig`, `ITTM3Config.limInfConfig`) and the $3$-tape limit-configuration
  predicate (`ITTM3Config.IsLimitConfig`) with nontrivial positive and negative witnesses.
- Well-ordered least-ordinal uniqueness and existence characterizations (`ordinal_first_unique`,
  `ordinal_exists_first_iff`) underlying transfinite first-halting semantics.
- Hamkins–Lewis $\limsup$ ordinal trajectories, first-halting predicates, and eventual-halting
  predicates for $1$-tape machines (`ITTM1.evalConfig`, `ITTM1.FirstHaltsAt`, `ITTM1.Halts`) and
  $3$-tape machines (`ITTM3.evalConfigTapes`, `ITTM3.evalConfig`, `ITTM3.FirstHaltsAt`,
  `ITTM3.Halts`), together with computed partial functions (`ITTM3.evalPartFun`).
- Stage-by-stage trajectory and halting simulation along the canonical machine inclusions
  $\mathcal{M}_n \hookrightarrow \mathcal{M}^{(1)}_n \hookrightarrow \mathcal{M}^{(3)}_n$
  (`FinitaryTM.evalConfig_toITTM1_natCast`, `FinitaryTM.haltsInStepsOnBlank_iff_toITTM1`,
  `FinitaryTM.firstHaltsAt_toITTM1_natCast_iff`, `ITTM1.evalConfig_toITTM3`,
  `ITTM1.firstHaltsAt_toITTM3_iff`, `ITTM1.halts_toITTM3_iff`).
- State-bounded and unrestricted infinite-time partial-function computability classes
  (`IsITTMComputableWithAtMostStates`, `IsITTMComputable`) and clean $1$-tape unary computability
  (`ITTM1.ComputesUnaryCleanly`, `IsOneTapeITTMComputableUnary`).

## Main declarations

- `ITTM3Config.limSupConfig`, `ITTM3Config.limInfConfig`, `ITTM3Config.IsLimitConfig`: $3$-tape
  cellwise $\limsup$ and $\liminf$ limit configurations and limit-stage predicate.
- `ordinal_first_unique`, `ordinal_exists_first_iff`: uniqueness and existence of least ordinal
  witnesses in `Ordinal.{0}`.
- `ITTM1.evalConfig`, `ITTM1.FirstHaltsAt`, `ITTM1.Halts`: $1$-tape transfinite $\limsup$
  trajectories and halting predicates.
- `FinitaryTM.evalConfig_toITTM1_natCast`, `FinitaryTM.haltsInStepsOnBlank_iff_toITTM1`,
  `FinitaryTM.firstHaltsAt_toITTM1_natCast_iff`: finite-stage trajectory and halting agreement for
  `FinitaryTM.toITTM1`.
- `ITTM3.evalConfigTapes`, `ITTM3.evalConfig`, `ITTM3.FirstHaltsAt`, `ITTM3.Halts`,
  `ITTM3.evalPartFun`: $3$-tape transfinite $\limsup$ trajectories, halting predicates, and
  computed partial function.
- `ITTM1.evalConfig_toITTM3`, `ITTM1.firstHaltsAt_toITTM3_iff`, `ITTM1.halts_toITTM3_iff`:
  transfinite trajectory and halting agreement for `ITTM1.toITTM3`.
- `IsITTMComputableWithAtMostStates`, `IsITTMComputable`, `ITTM1.ComputesUnaryCleanly`,
  `IsOneTapeITTMComputableUnary`: infinite-time computability predicates on binary tapes and unary
  functions.
-/

@[expose] public section

section ThreeTapeLimitConfigurations

namespace ITTM3Config

section FilterLimits

variable {Q : Type*} {I : Type*}

/-- Filter-based limit superior configuration of an indexed family of $3$-tape configurations $C$
along a filter $\mathcal{F}$ on $I$, with state $q_{\mathrm{lim}}$, head position $0$, and input,
scratch, and output tapes updated cellwise by `Filter.limsup`. -/
noncomputable def limSupConfig (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q) :
    ITTM3Config Q :=
  ⟨q_lim, 0, fun i ↦ Filter.limsup (fun a ↦ (C a).inputTape i) F,
    fun i ↦ Filter.limsup (fun a ↦ (C a).scratchTape i) F,
    fun i ↦ Filter.limsup (fun a ↦ (C a).outputTape i) F⟩

/-- Definitional equality for `ITTM3Config.limSupConfig`. -/
lemma limSupConfig_def (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q) :
    limSupConfig q_lim F C =
      ⟨q_lim, 0, fun i ↦ Filter.limsup (fun a ↦ (C a).inputTape i) F,
        fun i ↦ Filter.limsup (fun a ↦ (C a).scratchTape i) F,
        fun i ↦ Filter.limsup (fun a ↦ (C a).outputTape i) F⟩ := rfl

/-- The control state of `ITTM3Config.limSupConfig` is the designated limit state
$q_{\mathrm{lim}}$. -/
@[simp, grind =] lemma limSupConfig_state (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q) :
    (limSupConfig q_lim F C).state = q_lim := rfl

/-- The shared head position of `ITTM3Config.limSupConfig` is $0$. -/
@[simp, grind =] lemma limSupConfig_head (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q) :
    (limSupConfig q_lim F C).head = 0 := rfl

/-- The input tape of `ITTM3Config.limSupConfig` is the cellwise `Filter.limsup` of input tapes
along $\mathcal{F}$. -/
@[simp, grind =] lemma limSupConfig_inputTape (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q) :
    (limSupConfig q_lim F C).inputTape = fun i ↦ Filter.limsup (fun a ↦ (C a).inputTape i) F := rfl

/-- Cell $i$ of the input tape of `ITTM3Config.limSupConfig` is the `Filter.limsup` of cell $i$
along $\mathcal{F}$. -/
@[grind =] lemma limSupConfig_inputTape_apply (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q)
    (i : ℕ) :
    (limSupConfig q_lim F C).inputTape i = Filter.limsup (fun a ↦ (C a).inputTape i) F := rfl

/-- The scratch tape of `ITTM3Config.limSupConfig` is the cellwise `Filter.limsup` of scratch
tapes along $\mathcal{F}$. -/
@[simp, grind =]
lemma limSupConfig_scratchTape (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q) :
    (limSupConfig q_lim F C).scratchTape =
      fun i ↦ Filter.limsup (fun a ↦ (C a).scratchTape i) F := rfl

/-- Cell $i$ of the scratch tape of `ITTM3Config.limSupConfig` is the `Filter.limsup` of cell $i$
along $\mathcal{F}$. -/
@[grind =] lemma limSupConfig_scratchTape_apply (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q)
    (i : ℕ) :
    (limSupConfig q_lim F C).scratchTape i = Filter.limsup (fun a ↦ (C a).scratchTape i) F := rfl

/-- The output tape of `ITTM3Config.limSupConfig` is the cellwise `Filter.limsup` of output tapes
along $\mathcal{F}$. -/
@[simp, grind =] lemma limSupConfig_outputTape (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q) :
    (limSupConfig q_lim F C).outputTape =
      fun i ↦ Filter.limsup (fun a ↦ (C a).outputTape i) F := rfl

/-- Cell $i$ of the output tape of `ITTM3Config.limSupConfig` is the `Filter.limsup` of cell $i$
along $\mathcal{F}$. -/
@[grind =] lemma limSupConfig_outputTape_apply (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q)
    (i : ℕ) :
    (limSupConfig q_lim F C).outputTape i = Filter.limsup (fun a ↦ (C a).outputTape i) F := rfl

/-- Filter-based limit inferior configuration of an indexed family of $3$-tape configurations $C$
along a filter $\mathcal{F}$ on $I$, with state $q_{\mathrm{lim}}$, head position $0$, and input,
scratch, and output tapes updated cellwise by `Filter.liminf`. -/
noncomputable def limInfConfig (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q) :
    ITTM3Config Q :=
  ⟨q_lim, 0, fun i ↦ Filter.liminf (fun a ↦ (C a).inputTape i) F,
    fun i ↦ Filter.liminf (fun a ↦ (C a).scratchTape i) F,
    fun i ↦ Filter.liminf (fun a ↦ (C a).outputTape i) F⟩

/-- Definitional equality for `ITTM3Config.limInfConfig`. -/
lemma limInfConfig_def (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q) :
    limInfConfig q_lim F C =
      ⟨q_lim, 0, fun i ↦ Filter.liminf (fun a ↦ (C a).inputTape i) F,
        fun i ↦ Filter.liminf (fun a ↦ (C a).scratchTape i) F,
        fun i ↦ Filter.liminf (fun a ↦ (C a).outputTape i) F⟩ := rfl

/-- The control state of `ITTM3Config.limInfConfig` is the designated limit state
$q_{\mathrm{lim}}$. -/
@[simp, grind =] lemma limInfConfig_state (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q) :
    (limInfConfig q_lim F C).state = q_lim := rfl

/-- The shared head position of `ITTM3Config.limInfConfig` is $0$. -/
@[simp, grind =] lemma limInfConfig_head (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q) :
    (limInfConfig q_lim F C).head = 0 := rfl

/-- The input tape of `ITTM3Config.limInfConfig` is the cellwise `Filter.liminf` of input tapes
along $\mathcal{F}$. -/
@[simp, grind =] lemma limInfConfig_inputTape (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q) :
    (limInfConfig q_lim F C).inputTape = fun i ↦ Filter.liminf (fun a ↦ (C a).inputTape i) F := rfl

/-- Cell $i$ of the input tape of `ITTM3Config.limInfConfig` is the `Filter.liminf` of cell $i$
along $\mathcal{F}$. -/
@[grind =] lemma limInfConfig_inputTape_apply (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q)
    (i : ℕ) :
    (limInfConfig q_lim F C).inputTape i = Filter.liminf (fun a ↦ (C a).inputTape i) F := rfl

/-- The scratch tape of `ITTM3Config.limInfConfig` is the cellwise `Filter.liminf` of scratch
tapes along $\mathcal{F}$. -/
@[simp, grind =]
lemma limInfConfig_scratchTape (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q) :
    (limInfConfig q_lim F C).scratchTape =
      fun i ↦ Filter.liminf (fun a ↦ (C a).scratchTape i) F := rfl

/-- Cell $i$ of the scratch tape of `ITTM3Config.limInfConfig` is the `Filter.liminf` of cell $i$
along $\mathcal{F}$. -/
@[grind =] lemma limInfConfig_scratchTape_apply (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q)
    (i : ℕ) :
    (limInfConfig q_lim F C).scratchTape i = Filter.liminf (fun a ↦ (C a).scratchTape i) F := rfl

/-- The output tape of `ITTM3Config.limInfConfig` is the cellwise `Filter.liminf` of output tapes
along $\mathcal{F}$. -/
@[simp, grind =] lemma limInfConfig_outputTape (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q) :
    (limInfConfig q_lim F C).outputTape =
      fun i ↦ Filter.liminf (fun a ↦ (C a).outputTape i) F := rfl

/-- Cell $i$ of the output tape of `ITTM3Config.limInfConfig` is the `Filter.liminf` of cell $i$
along $\mathcal{F}$. -/
@[grind =] lemma limInfConfig_outputTape_apply (q_lim : Q) (F : Filter I) (C : I → ITTM3Config Q)
    (i : ℕ) :
    (limInfConfig q_lim F C).outputTape i = Filter.liminf (fun a ↦ (C a).outputTape i) F := rfl

end FilterLimits

section LimitPredicate

variable {Q : Type*}

/-- Characteristic predicate asserting that a $3$-tape configuration $c$ has the limit control
state $q_{\mathrm{lim}}$ and shared head position $0$. -/
def IsLimitConfig (q_lim : Q) (c : ITTM3Config Q) : Prop :=
  c.state = q_lim ∧ c.head = 0

/-- Definitional equality for `ITTM3Config.IsLimitConfig`. -/
lemma isLimitConfig_def (q_lim : Q) (c : ITTM3Config Q) :
    c.IsLimitConfig q_lim = (c.state = q_lim ∧ c.head = 0) := rfl

/-- A $3$-tape configuration $c$ satisfies `ITTM3Config.IsLimitConfig` for $q_{\mathrm{lim}}$ if
and only if its state is $q_{\mathrm{lim}}$ and its shared head position is $0$. -/
@[simp, grind =] lemma isLimitConfig_iff (q_lim : Q) (c : ITTM3Config Q) :
    c.IsLimitConfig q_lim ↔ c.state = q_lim ∧ c.head = 0 := Iff.rfl

/-- Every `ITTM3Config.limSupConfig` satisfies `ITTM3Config.IsLimitConfig`. -/
theorem isLimitConfig_limSupConfig {I : Type*} (q_lim : Q) (F : Filter I)
    (C : I → ITTM3Config Q) : (limSupConfig q_lim F C).IsLimitConfig q_lim := ⟨rfl, rfl⟩

/-- Every `ITTM3Config.limInfConfig` satisfies `ITTM3Config.IsLimitConfig`. -/
theorem isLimitConfig_limInfConfig {I : Type*} (q_lim : Q) (F : Filter I)
    (C : I → ITTM3Config Q) : (limInfConfig q_lim F C).IsLimitConfig q_lim := ⟨rfl, rfl⟩

/-- A $3$-tape configuration with head position $1$ does not satisfy `ITTM3Config.IsLimitConfig`. -/
theorem not_isLimitConfig_of_head_eq_one (q_lim : Q) (inT scrT outT : ℕ → Bool) :
    ¬ (ITTM3Config.mk q_lim 1 inT scrT outT).IsLimitConfig q_lim := by simp

/-- Positive witness for `ITTM3Config.IsLimitConfig` at any target state $q_{\mathrm{lim}}$. -/
theorem exists_isLimitConfig (q_lim : Q) : ∃ c : ITTM3Config Q, c.IsLimitConfig q_lim :=
  ⟨⟨q_lim, 0, unaryTape 0, unaryTape 0, unaryTape 0⟩, rfl, rfl⟩

/-- Negative witness for `ITTM3Config.IsLimitConfig` at any target state $q_{\mathrm{lim}}$. -/
theorem exists_not_isLimitConfig (q_lim : Q) : ∃ c : ITTM3Config Q, ¬ c.IsLimitConfig q_lim :=
  ⟨⟨q_lim, 1, unaryTape 0, unaryTape 0, unaryTape 0⟩,
    not_isLimitConfig_of_head_eq_one q_lim (unaryTape 0) (unaryTape 0) (unaryTape 0)⟩

/-- Over a nontrivial state space $Q$, even among $3$-tape configurations with shared head position
$0$ there exists a configuration not satisfying `ITTM3Config.IsLimitConfig` for
$q_{\mathrm{lim}}$. -/
theorem exists_not_isLimitConfig_of_head_eq_zero [Nontrivial Q] (q_lim : Q) :
    ∃ c : ITTM3Config Q, c.head = 0 ∧ ¬ c.IsLimitConfig q_lim := by
  obtain ⟨q, hq⟩ := exists_ne q_lim
  exact ⟨⟨q, 0, unaryTape 0, unaryTape 0, unaryTape 0⟩, rfl, fun h ↦ hq h.1⟩

end LimitPredicate

end ITTM3Config

end ThreeTapeLimitConfigurations

section OrdinalFirstWitness

/-- Uniqueness of the least ordinal in `Ordinal.{0}` satisfying a predicate $P$: if $\alpha_1$ and
$\alpha_2$ both satisfy $P$ while no smaller ordinal satisfies $P$, then $\alpha_1 = \alpha_2$. -/
theorem ordinal_first_unique {P : Ordinal.{0} → Prop} {α₁ α₂ : Ordinal.{0}}
    (h₁ : P α₁ ∧ ∀ β < α₁, ¬ P β) (h₂ : P α₂ ∧ ∀ β < α₂, ¬ P β) : α₁ = α₂ := by
  rcases lt_trichotomy α₁ α₂ with hlt | rfl | hgt
  · exact False.elim (h₂.2 α₁ hlt h₁.1)
  · rfl
  · exact False.elim (h₁.2 α₂ hgt h₂.1)

/-- Well-orderedness of `Ordinal.{0}`: a predicate $P$ holds at some ordinal if and only if there
exists a least ordinal $\alpha$ satisfying $P$. -/
theorem ordinal_exists_first_iff {P : Ordinal.{0} → Prop} :
    (∃ α : Ordinal.{0}, P α ∧ ∀ β < α, ¬ P β) ↔ ∃ α : Ordinal.{0}, P α := by
  refine ⟨fun ⟨α, hα, _⟩ ↦ ⟨α, hα⟩, fun ⟨α, hα⟩ ↦ ?_⟩
  let S : Set Ordinal.{0} := {β | P β}
  exact ⟨sInf S, csInf_mem ⟨α, hα⟩, fun β hβ hP ↦
    not_le_of_gt hβ (csInf_le (OrderBot.bddBelow S) hP)⟩

end OrdinalFirstWitness

section OneTapeTrajectories

namespace ITTM1

section GeneralStates

variable {n : ℕ}

/-- Transfinite ordinal trajectory $c_\alpha(M, \mathrm{input})$ of a $1$-tape ITTM $M$ on
`input` at ordinal stage $\alpha$ under the Hamkins–Lewis $\limsup$ limit convention. -/
noncomputable def evalConfig (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    OneTapeTMConfig (ITTMState n) :=
  transfiniteTrajectory (M.initConfig input) M.step (OneTapeTMConfig.limSupConfig .limit) α

/-- Definitional equality for `ITTM1.evalConfig`. -/
lemma evalConfig_def (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.evalConfig input α =
      transfiniteTrajectory (M.initConfig input) M.step (OneTapeTMConfig.limSupConfig .limit) α :=
  rfl

/-- At stage $0$, `ITTM1.evalConfig` equals `M.initConfig input`. -/
@[simp, grind =] lemma evalConfig_zero (M : ITTM1 n) (input : ℕ → Bool) :
    M.evalConfig input 0 = M.initConfig input :=
  transfiniteTrajectory_zero _ _ _

/-- At successor stage $\alpha + 1$, `ITTM1.evalConfig` applies `M.step` to stage $\alpha$. -/
@[simp, grind =] lemma evalConfig_add_one (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.evalConfig input (α + 1) = M.step (M.evalConfig input α) :=
  transfiniteTrajectory_add_one _ _ _ α

/-- At a successor-limit ordinal `lam`, `ITTM1.evalConfig` equals `OneTapeTMConfig.limSupConfig`
with control state `ITTMState.limit` and head $0$ along `Filter.atTop` on `Set.Iio lam`. -/
theorem evalConfig_of_isSuccLimit (M : ITTM1 n) (input : ℕ → Bool) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) :
    M.evalConfig input lam =
      OneTapeTMConfig.limSupConfig .limit Filter.atTop
        (fun β : Set.Iio lam ↦ M.evalConfig input β.val) :=
  transfiniteTrajectory_of_isSuccLimit _ _ _ hlam

/-- At a successor-limit ordinal `lam`, the control state of `ITTM1.evalConfig` is
`ITTMState.limit`. -/
@[simp, grind =] lemma evalConfig_state_of_isSuccLimit (M : ITTM1 n) (input : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    (M.evalConfig input lam).state = .limit := by
  rw [M.evalConfig_of_isSuccLimit input hlam, OneTapeTMConfig.limSupConfig_state]

/-- At a successor-limit ordinal `lam`, the head position of `ITTM1.evalConfig` resets to $0$. -/
@[simp, grind =] lemma evalConfig_head_of_isSuccLimit (M : ITTM1 n) (input : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    (M.evalConfig input lam).head = 0 := by
  rw [M.evalConfig_of_isSuccLimit input hlam, OneTapeTMConfig.limSupConfig_head]

/-- At a successor-limit ordinal `lam`, cell $i$ of `ITTM1.evalConfig` is the `Filter.limsup` of
cell $i$ across preceding stages $\beta < \mathrm{lam}$. -/
theorem evalConfig_tape_of_isSuccLimit (M : ITTM1 n) (input : ℕ → Bool) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) (i : ℕ) :
    (M.evalConfig input lam).tape i =
      Filter.limsup (fun β : Set.Iio lam ↦ (M.evalConfig input β.val).tape i) Filter.atTop := by
  rw [M.evalConfig_of_isSuccLimit input hlam, OneTapeTMConfig.limSupConfig_tape_apply]

/-- At finite ordinal stages $k \in \mathbb{N}$, `ITTM1.evalConfig` coincides with the $k$-fold
iterate of `ITTM1.step` applied to `ITTM1.initConfig`. -/
theorem evalConfig_natCast (M : ITTM1 n) (input : ℕ → Bool) (k : ℕ) :
    M.evalConfig input (k : Ordinal.{0}) = (M.step^[k]) (M.initConfig input) :=
  transfiniteTrajectory_natCast _ _ _ k

/-- Finite-offset halting persistence for $1$-tape ITTMs: if `M.evalConfig input α` has state
`ITTMState.halt`, then stage $\alpha + k$ equals stage $\alpha$ for every $k \in \mathbb{N}$. -/
theorem evalConfig_add_natCast_of_state_eq_halt (M : ITTM1 n) {input : ℕ → Bool} {α : Ordinal.{0}}
    (hhalt : (M.evalConfig input α).state = .halt) (k : ℕ) :
    M.evalConfig input (α + (k : Ordinal.{0})) = M.evalConfig input α :=
  transfiniteTrajectory_add_natCast_of_step_eq _ _ _ α (M.step_of_state_eq_halt hhalt) k

/-- Predicate asserting that a $1$-tape ITTM $M$ first enters `ITTMState.halt` on `input` at
ordinal stage $\alpha$. -/
def FirstHaltsAt (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) : Prop :=
  (M.evalConfig input α).state = .halt ∧ ∀ β < α, (M.evalConfig input β).state ≠ .halt

/-- Definitional equality for `ITTM1.FirstHaltsAt`. -/
lemma firstHaltsAt_def (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.FirstHaltsAt input α =
      ((M.evalConfig input α).state = .halt ∧ ∀ β < α, (M.evalConfig input β).state ≠ .halt) := rfl

/-- Characterization of `ITTM1.FirstHaltsAt`: $M$ is in `ITTMState.halt` at stage $\alpha$ and in
a non-halting state at every stage $\beta < \alpha$. -/
@[simp, grind =] lemma firstHaltsAt_iff (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.FirstHaltsAt input α ↔
      (M.evalConfig input α).state = .halt ∧ ∀ β < α, (M.evalConfig input β).state ≠ .halt :=
  Iff.rfl

/-- Uniqueness of the first halting ordinal stage for a $1$-tape ITTM $M$ on `input`. -/
theorem FirstHaltsAt.unique {M : ITTM1 n} {input : ℕ → Bool} {α₁ α₂ : Ordinal.{0}}
    (h₁ : M.FirstHaltsAt input α₁) (h₂ : M.FirstHaltsAt input α₂) : α₁ = α₂ :=
  ordinal_first_unique (P := fun β ↦ (M.evalConfig input β).state = .halt) h₁ h₂

/-- Predicate asserting that a $1$-tape ITTM $M$ reaches `ITTMState.halt` on `input` at some
ordinal stage $\alpha$. -/
def Halts (M : ITTM1 n) (input : ℕ → Bool) : Prop :=
  ∃ α : Ordinal.{0}, (M.evalConfig input α).state = .halt

/-- Definitional equality for `ITTM1.Halts`. -/
lemma halts_def (M : ITTM1 n) (input : ℕ → Bool) :
    M.Halts input = (∃ α : Ordinal.{0}, (M.evalConfig input α).state = .halt) := rfl

/-- Characterization of `ITTM1.Halts`: there exists an ordinal stage $\alpha$ at which
`M.evalConfig input α` has state `ITTMState.halt`. -/
@[simp, grind =] lemma halts_iff (M : ITTM1 n) (input : ℕ → Bool) :
    M.Halts input ↔ ∃ α : Ordinal.{0}, (M.evalConfig input α).state = .halt := Iff.rfl

/-- A $1$-tape ITTM $M$ halts on `input` if and only if there exists an ordinal stage $\alpha$ at
which $M$ first halts on `input`. -/
theorem exists_firstHaltsAt_iff_halts (M : ITTM1 n) (input : ℕ → Bool) :
    (∃ α : Ordinal.{0}, M.FirstHaltsAt input α) ↔ M.Halts input :=
  ordinal_exists_first_iff (P := fun β ↦ (M.evalConfig input β).state = .halt)

end GeneralStates

section Witnesses

/-- Positive witness on `ITTM1 1` starting in `ITTMState.halt` and first halting at stage $0$. -/
theorem exists_firstHaltsAt_zero (input : ℕ → Bool) : ∃ M : ITTM1 1, M.FirstHaltsAt input 0 := by
  let M : ITTM1 1 := ⟨.halt, fun _ _ ↦ (.halt, false, .stay)⟩
  refine ⟨M, ?_, fun β hβ ↦ (not_lt_bot hβ).elim⟩
  rw [M.evalConfig_zero, M.initConfig_state]

/-- Positive witness on `ITTM1 1` starting in `ITTMState.work 0` and first halting at stage $1$. -/
theorem exists_firstHaltsAt_one (input : ℕ → Bool) : ∃ M : ITTM1 1, M.FirstHaltsAt input 1 := by
  let M : ITTM1 1 := ⟨.work 0, fun _ _ ↦ (.halt, true, .right)⟩
  refine ⟨M, ?_, fun β hβ ↦ ?_⟩
  · rw [← zero_add (1 : Ordinal.{0}), M.evalConfig_add_one, M.evalConfig_zero, M.initConfig_def,
      M.step_work]
  · rw [Order.lt_one_iff] at hβ
    subst hβ
    rw [M.evalConfig_zero, M.initConfig_state]
    nofun

/-- Positive witness for `ITTM1.Halts` on the nontrivial machine carrier `ITTM1 1`. -/
theorem exists_halts (input : ℕ → Bool) : ∃ M : ITTM1 1, M.Halts input :=
  let ⟨M, hM⟩ := exists_firstHaltsAt_one input
  ⟨M, (M.exists_firstHaltsAt_iff_halts input).mp ⟨1, hM⟩⟩

/-- Negative witness on `ITTM1 1`: the machine starting in `ITTMState.work 0` with constant
transition `(.work 0, false, .stay)` at all active states never halts on `input`. -/
theorem exists_not_halts (input : ℕ → Bool) : ∃ M : ITTM1 1, ¬ M.Halts input := by
  let M : ITTM1 1 := ⟨.work 0, fun _ _ ↦ (.work 0, false, .stay)⟩
  refine ⟨M, ?_⟩
  rw [halts_iff]
  push Not
  intro α
  induction α using Ordinal.limitRecOn with
  | zero => rw [M.evalConfig_zero, M.initConfig_state]; nofun
  | add_one α ih =>
    rw [M.evalConfig_add_one]
    rcases hc : M.evalConfig input α with ⟨_ | _ | i, h, T⟩
    · exact False.elim (ih (congrArg OneTapeTMConfig.state hc))
    · rw [M.step_limit]; nofun
    · rw [M.step_work]; nofun
  | limit lam hlam _ => rw [M.evalConfig_state_of_isSuccLimit input hlam]; nofun

end Witnesses

end ITTM1

end OneTapeTrajectories

section FinitaryTrajectoryEmbedding

namespace FinitaryTM

variable {n : ℕ}

/-- Finite-stage trajectory agreement between a classical finitary Turing machine $M$ and its
canonical $1$-tape ITTM embedding `FinitaryTM.toITTM1` at every finite ordinal stage
$k \in \mathbb{N}$. -/
@[simp, grind =]
theorem evalConfig_toITTM1_natCast (M : FinitaryTM n) (input : ℕ → Bool) (k : ℕ) :
    M.toITTM1.evalConfig input (k : Ordinal.{0}) =
      ⟨(M.evalSteps k input).state.toITTMState, (M.evalSteps k input).head,
        (M.evalSteps k input).tape⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ITTM1.evalConfig_add_one, ih, evalSteps_succ, M.step_toITTM1]

/-- A classical finitary Turing machine $M$ halts in $k$ steps on the blank input tape
$\widehat{0}$ (`unaryTape 0`) if and only if `M.toITTM1` is in `ITTMState.halt` at finite ordinal
stage $k$. -/
theorem haltsInStepsOnBlank_iff_toITTM1 (M : FinitaryTM n) (k : ℕ) :
    M.HaltsInStepsOnBlank k ↔
      (M.toITTM1.evalConfig (unaryTape 0) (k : Ordinal.{0})).state = .halt := by
  simp

private lemma exists_nat_lt_of_lt_natCast :
    ∀ {k : ℕ} {β : Ordinal.{0}}, β < (k : Ordinal.{0}) → ∃ j < k, β = (j : Ordinal.{0})
  | 0, _, hβ => by simp at hβ
  | k + 1, β, hβ => by
    rw [Nat.cast_add, Nat.cast_one, Order.lt_add_one_iff] at hβ
    rcases lt_or_eq_of_le hβ with hlt | rfl
    · obtain ⟨j, hjk, rfl⟩ := exists_nat_lt_of_lt_natCast hlt
      exact ⟨j, Nat.lt_succ_of_lt hjk, rfl⟩
    · exact ⟨k, Nat.lt_succ_self k, rfl⟩

/-- `M.toITTM1` first halts on `input` at finite ordinal stage $k \in \mathbb{N}$ if and only if
$M$ is halted at step $k$ and not halted at any earlier step $j < k$. -/
theorem firstHaltsAt_toITTM1_natCast_iff (M : FinitaryTM n) (input : ℕ → Bool) (k : ℕ) :
    M.toITTM1.FirstHaltsAt input (k : Ordinal.{0}) ↔
      M.HaltsInSteps input k ∧ ∀ j < k, ¬ M.HaltsInSteps input j := by
  simp only [ITTM1.firstHaltsAt_iff, evalConfig_toITTM1_natCast,
    FinitaryTMState.toITTMState_eq_halt_iff, haltsInSteps_iff]
  refine and_congr_right' ⟨fun h j hjk ↦ ?_, fun h β hβ ↦ ?_⟩
  · simpa using h (j : Ordinal.{0}) (Nat.cast_lt.mpr hjk)
  · obtain ⟨j, hjk, rfl⟩ := exists_nat_lt_of_lt_natCast hβ
    simpa using h j hjk

end FinitaryTM

end FinitaryTrajectoryEmbedding

section ThreeTapeTrajectories

namespace ITTM3

section GeneralStates

variable {n : ℕ}

/-- Transfinite ordinal trajectory $c_\alpha(M, \mathrm{inT}, \mathrm{scrT}, \mathrm{outT})$ of a
$3$-tape ITTM $M$ from specified initial input, scratch, and output tapes under the Hamkins–Lewis
$\limsup$ convention. -/
noncomputable def evalConfigTapes (M : ITTM3 n) (inT scrT outT : ℕ → Bool) (α : Ordinal.{0}) :
    ITTM3Config (ITTMState n) :=
  transfiniteTrajectory (M.initConfigTapes inT scrT outT) M.step
    (ITTM3Config.limSupConfig .limit) α

/-- Definitional equality for `ITTM3.evalConfigTapes`. -/
lemma evalConfigTapes_def (M : ITTM3 n) (inT scrT outT : ℕ → Bool) (α : Ordinal.{0}) :
    M.evalConfigTapes inT scrT outT α =
      transfiniteTrajectory (M.initConfigTapes inT scrT outT) M.step
        (ITTM3Config.limSupConfig .limit) α := rfl

/-- At stage $0$, `ITTM3.evalConfigTapes` equals `M.initConfigTapes inT scrT outT`. -/
@[simp, grind =] lemma evalConfigTapes_zero (M : ITTM3 n) (inT scrT outT : ℕ → Bool) :
    M.evalConfigTapes inT scrT outT 0 = M.initConfigTapes inT scrT outT :=
  transfiniteTrajectory_zero _ _ _

/-- At successor stage $\alpha + 1$, `ITTM3.evalConfigTapes` applies `M.step` to stage $\alpha$. -/
@[simp, grind =]
lemma evalConfigTapes_add_one (M : ITTM3 n) (inT scrT outT : ℕ → Bool) (α : Ordinal.{0}) :
    M.evalConfigTapes inT scrT outT (α + 1) = M.step (M.evalConfigTapes inT scrT outT α) :=
  transfiniteTrajectory_add_one _ _ _ α

/-- At a successor-limit ordinal `lam`, `ITTM3.evalConfigTapes` equals `ITTM3Config.limSupConfig`
with control state `ITTMState.limit` and head $0$ along `Filter.atTop` on `Set.Iio lam`. -/
theorem evalConfigTapes_of_isSuccLimit (M : ITTM3 n) (inT scrT outT : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    M.evalConfigTapes inT scrT outT lam =
      ITTM3Config.limSupConfig .limit Filter.atTop
        (fun β : Set.Iio lam ↦ M.evalConfigTapes inT scrT outT β.val) :=
  transfiniteTrajectory_of_isSuccLimit _ _ _ hlam

/-- At a successor-limit ordinal `lam`, the control state of `ITTM3.evalConfigTapes` is
`ITTMState.limit`. -/
@[simp, grind =] lemma evalConfigTapes_state_of_isSuccLimit (M : ITTM3 n) (inT scrT outT : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    (M.evalConfigTapes inT scrT outT lam).state = .limit := by
  rw [M.evalConfigTapes_of_isSuccLimit inT scrT outT hlam, ITTM3Config.limSupConfig_state]

/-- At a successor-limit ordinal `lam`, the shared head position of `ITTM3.evalConfigTapes` resets
to $0$. -/
@[simp, grind =] lemma evalConfigTapes_head_of_isSuccLimit (M : ITTM3 n) (inT scrT outT : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    (M.evalConfigTapes inT scrT outT lam).head = 0 := by
  rw [M.evalConfigTapes_of_isSuccLimit inT scrT outT hlam, ITTM3Config.limSupConfig_head]

/-- At a successor-limit ordinal `lam`, cell $i$ of `ITTM3Config.inputTape` on
`ITTM3.evalConfigTapes` equals `Filter.limsup` across preceding stages $\beta < \mathrm{lam}$. -/
theorem evalConfigTapes_inputTape_of_isSuccLimit (M : ITTM3 n) (inT scrT outT : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) (i : ℕ) :
    (M.evalConfigTapes inT scrT outT lam).inputTape i =
      Filter.limsup (fun β : Set.Iio lam ↦ (M.evalConfigTapes inT scrT outT β.val).inputTape i)
        Filter.atTop := by
  rw [M.evalConfigTapes_of_isSuccLimit inT scrT outT hlam,
    ITTM3Config.limSupConfig_inputTape_apply]

/-- At a successor-limit ordinal `lam`, cell $i$ of `ITTM3Config.scratchTape` on
`ITTM3.evalConfigTapes` equals `Filter.limsup` across preceding stages $\beta < \mathrm{lam}$. -/
theorem evalConfigTapes_scratchTape_of_isSuccLimit (M : ITTM3 n) (inT scrT outT : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) (i : ℕ) :
    (M.evalConfigTapes inT scrT outT lam).scratchTape i =
      Filter.limsup (fun β : Set.Iio lam ↦ (M.evalConfigTapes inT scrT outT β.val).scratchTape i)
        Filter.atTop := by
  rw [M.evalConfigTapes_of_isSuccLimit inT scrT outT hlam,
    ITTM3Config.limSupConfig_scratchTape_apply]

/-- At a successor-limit ordinal `lam`, cell $i$ of `ITTM3Config.outputTape` on
`ITTM3.evalConfigTapes` equals `Filter.limsup` across preceding stages $\beta < \mathrm{lam}$. -/
theorem evalConfigTapes_outputTape_of_isSuccLimit (M : ITTM3 n) (inT scrT outT : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) (i : ℕ) :
    (M.evalConfigTapes inT scrT outT lam).outputTape i =
      Filter.limsup (fun β : Set.Iio lam ↦ (M.evalConfigTapes inT scrT outT β.val).outputTape i)
        Filter.atTop := by
  rw [M.evalConfigTapes_of_isSuccLimit inT scrT outT hlam,
    ITTM3Config.limSupConfig_outputTape_apply]

/-- At finite ordinal stages $k \in \mathbb{N}$, `ITTM3.evalConfigTapes` coincides with the
$k$-fold iterate of `ITTM3.step` applied to `ITTM3.initConfigTapes`. -/
theorem evalConfigTapes_natCast (M : ITTM3 n) (inT scrT outT : ℕ → Bool) (k : ℕ) :
    M.evalConfigTapes inT scrT outT (k : Ordinal.{0}) =
      (M.step^[k]) (M.initConfigTapes inT scrT outT) :=
  transfiniteTrajectory_natCast _ _ _ k

/-- Standard transfinite ordinal trajectory $c_\alpha(M, \mathrm{input})$ of a $3$-tape ITTM $M$ on
`input`, initialized with blank (`unaryTape 0`) scratch and output tapes under the Hamkins–Lewis
$\limsup$ convention. -/
noncomputable def evalConfig (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    ITTM3Config (ITTMState n) :=
  M.evalConfigTapes input (unaryTape 0) (unaryTape 0) α

/-- Definitional equality for `ITTM3.evalConfig`. -/
lemma evalConfig_def (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.evalConfig input α = M.evalConfigTapes input (unaryTape 0) (unaryTape 0) α := rfl

/-- At stage $0$, `ITTM3.evalConfig` equals `M.initConfig input`. -/
@[simp, grind =] lemma evalConfig_zero (M : ITTM3 n) (input : ℕ → Bool) :
    M.evalConfig input 0 = M.initConfig input := by
  rw [evalConfig_def, evalConfigTapes_zero, ← initConfig_def]

/-- At successor stage $\alpha + 1$, `ITTM3.evalConfig` applies `M.step` to stage $\alpha$. -/
@[simp, grind =] lemma evalConfig_add_one (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.evalConfig input (α + 1) = M.step (M.evalConfig input α) :=
  M.evalConfigTapes_add_one input (unaryTape 0) (unaryTape 0) α

/-- At a successor-limit ordinal `lam`, `ITTM3.evalConfig` equals `ITTM3Config.limSupConfig` with
control state `ITTMState.limit` and head $0$ along `Filter.atTop` on `Set.Iio lam`. -/
theorem evalConfig_of_isSuccLimit (M : ITTM3 n) (input : ℕ → Bool) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) :
    M.evalConfig input lam =
      ITTM3Config.limSupConfig .limit Filter.atTop
        (fun β : Set.Iio lam ↦ M.evalConfig input β.val) :=
  M.evalConfigTapes_of_isSuccLimit input (unaryTape 0) (unaryTape 0) hlam

/-- At a successor-limit ordinal `lam`, the control state of `ITTM3.evalConfig` is
`ITTMState.limit`. -/
@[simp, grind =] lemma evalConfig_state_of_isSuccLimit (M : ITTM3 n) (input : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    (M.evalConfig input lam).state = .limit :=
  M.evalConfigTapes_state_of_isSuccLimit input (unaryTape 0) (unaryTape 0) hlam

/-- At a successor-limit ordinal `lam`, the shared head position of `ITTM3.evalConfig` resets to
$0$. -/
@[simp, grind =] lemma evalConfig_head_of_isSuccLimit (M : ITTM3 n) (input : ℕ → Bool)
    {lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam) :
    (M.evalConfig input lam).head = 0 :=
  M.evalConfigTapes_head_of_isSuccLimit input (unaryTape 0) (unaryTape 0) hlam

/-- At a successor-limit ordinal `lam`, cell $i$ of `ITTM3Config.inputTape` on `ITTM3.evalConfig`
equals the `Filter.limsup` across preceding stages $\beta < \mathrm{lam}$. -/
theorem evalConfig_inputTape_of_isSuccLimit (M : ITTM3 n) (input : ℕ → Bool) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) (i : ℕ) :
    (M.evalConfig input lam).inputTape i =
      Filter.limsup (fun β : Set.Iio lam ↦ (M.evalConfig input β.val).inputTape i) Filter.atTop :=
  M.evalConfigTapes_inputTape_of_isSuccLimit input (unaryTape 0) (unaryTape 0) hlam i

/-- At a successor-limit ordinal `lam`, cell $i$ of `ITTM3Config.scratchTape` on `ITTM3.evalConfig`
equals the `Filter.limsup` across preceding stages $\beta < \mathrm{lam}$. -/
theorem evalConfig_scratchTape_of_isSuccLimit (M : ITTM3 n) (input : ℕ → Bool) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) (i : ℕ) :
    (M.evalConfig input lam).scratchTape i =
      Filter.limsup (fun β : Set.Iio lam ↦ (M.evalConfig input β.val).scratchTape i) Filter.atTop :=
  M.evalConfigTapes_scratchTape_of_isSuccLimit input (unaryTape 0) (unaryTape 0) hlam i

/-- At a successor-limit ordinal `lam`, cell $i$ of `ITTM3Config.outputTape` on `ITTM3.evalConfig`
equals the `Filter.limsup` across preceding stages $\beta < \mathrm{lam}$. -/
theorem evalConfig_outputTape_of_isSuccLimit (M : ITTM3 n) (input : ℕ → Bool) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) (i : ℕ) :
    (M.evalConfig input lam).outputTape i =
      Filter.limsup (fun β : Set.Iio lam ↦ (M.evalConfig input β.val).outputTape i) Filter.atTop :=
  M.evalConfigTapes_outputTape_of_isSuccLimit input (unaryTape 0) (unaryTape 0) hlam i

/-- At finite ordinal stages $k \in \mathbb{N}$, `ITTM3.evalConfig` coincides with the $k$-fold
iterate of `ITTM3.step` applied to `ITTM3.initConfig`. -/
theorem evalConfig_natCast (M : ITTM3 n) (input : ℕ → Bool) (k : ℕ) :
    M.evalConfig input (k : Ordinal.{0}) = (M.step^[k]) (M.initConfig input) := by
  rw [evalConfig_def, evalConfigTapes_natCast, ← initConfig_def]

/-- Finite-offset halting persistence for $3$-tape ITTMs: if `M.evalConfig input α` has state
`ITTMState.halt`, then stage $\alpha + k$ equals stage $\alpha$ for every $k \in \mathbb{N}$. -/
theorem evalConfig_add_natCast_of_state_eq_halt (M : ITTM3 n) {input : ℕ → Bool} {α : Ordinal.{0}}
    (hhalt : (M.evalConfig input α).state = .halt) (k : ℕ) :
    M.evalConfig input (α + (k : Ordinal.{0})) = M.evalConfig input α := by
  rw [evalConfig_def, evalConfigTapes_def] at hhalt ⊢
  exact transfiniteTrajectory_add_natCast_of_step_eq _ _ _ α (M.step_of_state_eq_halt hhalt) k

/-- Predicate asserting that a $3$-tape ITTM $M$ first enters `ITTMState.halt` on `input` at
ordinal stage $\alpha$. -/
def FirstHaltsAt (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) : Prop :=
  (M.evalConfig input α).state = .halt ∧ ∀ β < α, (M.evalConfig input β).state ≠ .halt

/-- Definitional equality for `ITTM3.FirstHaltsAt`. -/
lemma firstHaltsAt_def (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.FirstHaltsAt input α =
      ((M.evalConfig input α).state = .halt ∧ ∀ β < α, (M.evalConfig input β).state ≠ .halt) := rfl

/-- Characterization of `ITTM3.FirstHaltsAt`: $M$ is in `ITTMState.halt` at stage $\alpha$ and in
a non-halting state at every stage $\beta < \alpha$. -/
@[simp, grind =] lemma firstHaltsAt_iff (M : ITTM3 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.FirstHaltsAt input α ↔
      (M.evalConfig input α).state = .halt ∧ ∀ β < α, (M.evalConfig input β).state ≠ .halt :=
  Iff.rfl

/-- Uniqueness of the first halting ordinal stage for a $3$-tape ITTM $M$ on `input`. -/
theorem FirstHaltsAt.unique {M : ITTM3 n} {input : ℕ → Bool} {α₁ α₂ : Ordinal.{0}}
    (h₁ : M.FirstHaltsAt input α₁) (h₂ : M.FirstHaltsAt input α₂) : α₁ = α₂ :=
  ordinal_first_unique (P := fun β ↦ (M.evalConfig input β).state = .halt) h₁ h₂

/-- Predicate asserting that a $3$-tape ITTM $M$ reaches `ITTMState.halt` on `input` at some
ordinal stage $\alpha$. -/
def Halts (M : ITTM3 n) (input : ℕ → Bool) : Prop :=
  ∃ α : Ordinal.{0}, (M.evalConfig input α).state = .halt

/-- Definitional equality for `ITTM3.Halts`. -/
lemma halts_def (M : ITTM3 n) (input : ℕ → Bool) :
    M.Halts input = (∃ α : Ordinal.{0}, (M.evalConfig input α).state = .halt) := rfl

/-- Characterization of `ITTM3.Halts`: there exists an ordinal stage $\alpha$ at which
`M.evalConfig input α` has state `ITTMState.halt`. -/
@[simp, grind =] lemma halts_iff (M : ITTM3 n) (input : ℕ → Bool) :
    M.Halts input ↔ ∃ α : Ordinal.{0}, (M.evalConfig input α).state = .halt := Iff.rfl

/-- A $3$-tape ITTM $M$ halts on `input` if and only if there exists an ordinal stage $\alpha$ at
which $M$ first halts on `input`. -/
theorem exists_firstHaltsAt_iff_halts (M : ITTM3 n) (input : ℕ → Bool) :
    (∃ α : Ordinal.{0}, M.FirstHaltsAt input α) ↔ M.Halts input :=
  ordinal_exists_first_iff (P := fun β ↦ (M.evalConfig input β).state = .halt)

/-- Partial function $\varphi_M : (\mathbb{N} \to \mathrm{Bool}) \rightharpoonup
(\mathbb{N} \to \mathrm{Bool})$ computed by a $3$-tape ITTM $M$, returning `ITTM3Config.outputTape`
at the unique first halting ordinal stage whenever $M$ halts on its input tape. -/
noncomputable def evalPartFun (M : ITTM3 n) : (ℕ → Bool) →. (ℕ → Bool) := fun input ↦
  { Dom := ∃ α : Ordinal.{0}, M.FirstHaltsAt input α
    get := fun h ↦ (M.evalConfig input (Classical.choose h)).outputTape }

/-- Definitional equality for `ITTM3.evalPartFun`. -/
lemma evalPartFun_def (M : ITTM3 n) :
    M.evalPartFun = fun input ↦
      { Dom := ∃ α : Ordinal.{0}, M.FirstHaltsAt input α
        get := fun h ↦ (M.evalConfig input (Classical.choose h)).outputTape } := rfl

/-- An input tape belongs to the domain of `M.evalPartFun` if and only if $M$ first halts on
`input` at some ordinal stage $\alpha$. -/
@[simp, grind =] lemma evalPartFun_dom (M : ITTM3 n) (input : ℕ → Bool) :
    (M.evalPartFun input).Dom ↔ ∃ α : Ordinal.{0}, M.FirstHaltsAt input α := Iff.rfl

/-- If a $3$-tape ITTM $M$ first halts on `input` at ordinal stage $\alpha$, then `M.evalPartFun`
evaluates on `input` to `Part.some` of the output tape at stage $\alpha$. -/
theorem evalPartFun_eq_some_of_firstHaltsAt {M : ITTM3 n} {input : ℕ → Bool} {α : Ordinal.{0}}
    (hα : M.FirstHaltsAt input α) :
    M.evalPartFun input = Part.some (M.evalConfig input α).outputTape := by
  refine Part.ext' (iff_of_true ⟨α, hα⟩ trivial) fun hdom _ ↦ ?_
  change (M.evalConfig input (Classical.choose hdom)).outputTape =
    (M.evalConfig input α).outputTape
  rw [(Classical.choose_spec hdom).unique hα]

/-- An output tape `out` belongs to `M.evalPartFun input` if and only if $M$ first halts on `input`
at some ordinal stage $\alpha$ with output tape `out`. -/
@[simp, grind =]
theorem mem_evalPartFun_iff (M : ITTM3 n) (input out : ℕ → Bool) :
    out ∈ M.evalPartFun input ↔
      ∃ α : Ordinal.{0}, M.FirstHaltsAt input α ∧ (M.evalConfig input α).outputTape = out := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hdom, rfl⟩
    exact ⟨Classical.choose hdom, Classical.choose_spec hdom, rfl⟩
  · rintro ⟨α, hα, rfl⟩
    rw [evalPartFun_eq_some_of_firstHaltsAt hα]
    exact Part.mem_some _

end GeneralStates

section Witnesses

/-- Positive witness on `ITTM3 1` starting in `ITTMState.halt` and first halting at stage $0$. -/
theorem exists_firstHaltsAt_zero (input : ℕ → Bool) : ∃ M : ITTM3 1, M.FirstHaltsAt input 0 := by
  let M : ITTM3 1 := ⟨.halt, fun _ _ _ _ ↦ (.halt, (false, false, false), .stay)⟩
  refine ⟨M, ?_, fun β hβ ↦ (not_lt_bot hβ).elim⟩
  rw [M.evalConfig_zero, M.initConfig_state]

/-- Positive witness on `ITTM3 1` starting in `ITTMState.work 0` and first halting at stage $1$. -/
theorem exists_firstHaltsAt_one (input : ℕ → Bool) : ∃ M : ITTM3 1, M.FirstHaltsAt input 1 := by
  let M : ITTM3 1 := ⟨.work 0, fun _ _ _ _ ↦ (.halt, (true, false, true), .right)⟩
  refine ⟨M, ?_, fun β hβ ↦ ?_⟩
  · rw [← zero_add (1 : Ordinal.{0}), M.evalConfig_add_one, M.evalConfig_zero, M.initConfig_def,
      M.initConfigTapes_def, M.step_work]
  · rw [Order.lt_one_iff] at hβ
    subst hβ
    rw [M.evalConfig_zero, M.initConfig_state]
    nofun

/-- Positive witness for `ITTM3.Halts` on the nontrivial machine carrier `ITTM3 1`. -/
theorem exists_halts (input : ℕ → Bool) : ∃ M : ITTM3 1, M.Halts input :=
  let ⟨M, hM⟩ := exists_firstHaltsAt_one input
  ⟨M, (M.exists_firstHaltsAt_iff_halts input).mp ⟨1, hM⟩⟩

/-- Negative witness on `ITTM3 1`: the machine starting in `ITTMState.work 0` with constant
transition `(.work 0, (false, false, false), .stay)` never halts on `input`. -/
theorem exists_not_halts (input : ℕ → Bool) : ∃ M : ITTM3 1, ¬ M.Halts input := by
  let M : ITTM3 1 := ⟨.work 0, fun _ _ _ _ ↦ (.work 0, (false, false, false), .stay)⟩
  refine ⟨M, ?_⟩
  rw [halts_iff]
  push Not
  intro α
  induction α using Ordinal.limitRecOn with
  | zero => rw [M.evalConfig_zero, M.initConfig_state]; nofun
  | add_one α ih =>
    rw [M.evalConfig_add_one]
    rcases hc : M.evalConfig input α with ⟨_ | _ | i, h, inT, scrT, outT⟩
    · exact False.elim (ih (congrArg ITTM3Config.state hc))
    · rw [M.step_limit]; nofun
    · rw [M.step_work]; nofun
  | limit lam hlam _ => rw [M.evalConfig_state_of_isSuccLimit input hlam]; nofun

end Witnesses

end ITTM3

end ThreeTapeTrajectories

section OneTapeToThreeTapeSimulation

namespace ITTM1

variable {n : ℕ}

/-- Trajectory simulation along the canonical embedding `ITTM1.toITTM3`: at every ordinal stage
$\alpha$, `M.toITTM3` has the same control state, head position, and input tape as `M`, while its
scratch and output tapes remain blank (`unaryTape 0`). -/
@[simp, grind =]
theorem evalConfig_toITTM3 (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.toITTM3.evalConfig input α =
      ⟨(M.evalConfig input α).state, (M.evalConfig input α).head, (M.evalConfig input α).tape,
        unaryTape 0, unaryTape 0⟩ := by
  induction α using Ordinal.limitRecOn with
  | zero => ext <;> simp
  | add_one α ih =>
    rw [ITTM3.evalConfig_add_one, ih, evalConfig_add_one, M.step_toITTM3]
  | limit lam hlam ih =>
    have : Nonempty (Set.Iio lam) := ⟨⟨0, hlam.bot_lt⟩⟩
    rw [M.toITTM3.evalConfig_of_isSuccLimit input hlam, M.evalConfig_of_isSuccLimit input hlam]
    ext i
    · simp
    · simp
    · dsimp only
      rw [ITTM3Config.limSupConfig_inputTape_apply, OneTapeTMConfig.limSupConfig_tape_apply]
      congr 1
      ext β
      rw [ih β.val β.property]
    · dsimp only
      rw [ITTM3Config.limSupConfig_scratchTape_apply]
      have hscr : (fun β : Set.Iio lam ↦ (M.toITTM3.evalConfig input β.val).scratchTape i) =
          fun _ ↦ unaryTape 0 i := by
        ext β
        rw [ih β.val β.property]
      rw [hscr, Filter.limsup_const]
    · dsimp only
      rw [ITTM3Config.limSupConfig_outputTape_apply]
      have hout : (fun β : Set.Iio lam ↦ (M.toITTM3.evalConfig input β.val).outputTape i) =
          fun _ ↦ unaryTape 0 i := by
        ext β
        rw [ih β.val β.property]
      rw [hout, Filter.limsup_const]

/-- `M.toITTM3` first halts on `input` at ordinal stage $\alpha$ if and only if $M$ does. -/
@[grind =]
theorem firstHaltsAt_toITTM3_iff (M : ITTM1 n) (input : ℕ → Bool) (α : Ordinal.{0}) :
    M.toITTM3.FirstHaltsAt input α ↔ M.FirstHaltsAt input α := by
  simp

/-- `M.toITTM3` halts on `input` if and only if $M$ does. -/
@[grind =]
theorem halts_toITTM3_iff (M : ITTM1 n) (input : ℕ → Bool) :
    M.toITTM3.Halts input ↔ M.Halts input := by
  simp

end ITTM1

end OneTapeToThreeTapeSimulation

section ComputabilityClasses

/-- Predicate asserting that a partial function
$f : (\mathbb{N} \to \mathrm{Bool}) \rightharpoonup (\mathbb{N} \to \mathrm{Bool})$ is computable
by a $3$-tape ITTM with at most $n$ working states. -/
def IsITTMComputableWithAtMostStates (n : ℕ) (f : (ℕ → Bool) →. (ℕ → Bool)) : Prop :=
  ∃ m ≤ n, ∃ M : ITTM3 m, M.evalPartFun = f

/-- Definitional equality for `IsITTMComputableWithAtMostStates`. -/
lemma isITTMComputableWithAtMostStates_def (n : ℕ) (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsITTMComputableWithAtMostStates n f = (∃ m ≤ n, ∃ M : ITTM3 m, M.evalPartFun = f) := rfl

/-- Unfolding equivalence for `IsITTMComputableWithAtMostStates` in terms of an $m$-work-state
machine with $m \le n$. -/
lemma isITTMComputableWithAtMostStates_iff_exists_le (n : ℕ) (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsITTMComputableWithAtMostStates n f ↔ ∃ m ≤ n, ∃ M : ITTM3 m, M.evalPartFun = f := Iff.rfl

/-- Monotonicity of `IsITTMComputableWithAtMostStates` in the state bound $m \le n$. -/
theorem IsITTMComputableWithAtMostStates.mono {m n : ℕ} {f : (ℕ → Bool) →. (ℕ → Bool)}
    (hmn : m ≤ n) (hf : IsITTMComputableWithAtMostStates m f) :
    IsITTMComputableWithAtMostStates n f := by
  rcases hf with ⟨k, hkm, M, rfl⟩
  exact ⟨k, hkm.trans hmn, M, rfl⟩

/-- The total blank-output partial function $x \mapsto \widehat{0}$ is computable by a
$0$-work-state $3$-tape ITTM starting in `ITTMState.halt`. -/
theorem isITTMComputableWithAtMostStates_zero_const_blank :
    IsITTMComputableWithAtMostStates 0 (PFun.lift (fun _ ↦ unaryTape 0)) := by
  let M : ITTM3 0 := ⟨.halt, fun _ _ _ _ ↦ (.halt, (false, false, false), .stay)⟩
  refine ⟨0, le_rfl, M, funext fun input ↦ ?_⟩
  have h0 : M.FirstHaltsAt input 0 := by
    refine ⟨?_, fun β hβ ↦ (not_lt_bot hβ).elim⟩
    rw [M.evalConfig_zero, M.initConfig_state]
  rw [M.evalPartFun_eq_some_of_firstHaltsAt h0, M.evalConfig_zero, M.initConfig_outputTape]
  rfl

/-- Positive witness for `IsITTMComputableWithAtMostStates` at every working-state budget
$n \in \mathbb{N}$. -/
theorem exists_isITTMComputableWithAtMostStates (n : ℕ) :
    ∃ f : (ℕ → Bool) →. (ℕ → Bool), IsITTMComputableWithAtMostStates n f :=
  ⟨PFun.lift (fun _ ↦ unaryTape 0),
    isITTMComputableWithAtMostStates_zero_const_blank.mono (Nat.zero_le n)⟩

/-- Predicate asserting that a partial function
$f : (\mathbb{N} \to \mathrm{Bool}) \rightharpoonup (\mathbb{N} \to \mathrm{Bool})$ belongs to
$IT\text{-}\mathcal{C}$, the class of infinite-time computable partial functions. -/
def IsITTMComputable (f : (ℕ → Bool) →. (ℕ → Bool)) : Prop :=
  ∃ n : ℕ, ∃ M : ITTM3 n, M.evalPartFun = f

/-- Definitional equality for `IsITTMComputable`. -/
lemma isITTMComputable_def (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsITTMComputable f = (∃ n : ℕ, ∃ M : ITTM3 n, M.evalPartFun = f) := rfl

/-- Characterization of `IsITTMComputable`: $f$ is computed by some $3$-tape ITTM with finitely
many working states. -/
@[simp, grind =] lemma isITTMComputable_iff (f : (ℕ → Bool) →. (ℕ → Bool)) :
    IsITTMComputable f ↔ ∃ n : ℕ, ∃ M : ITTM3 n, M.evalPartFun = f := Iff.rfl

/-- Every partial function computable by a $3$-tape ITTM with at most $n$ working states belongs to
`IsITTMComputable`. -/
theorem IsITTMComputableWithAtMostStates.isITTMComputable {n : ℕ} {f : (ℕ → Bool) →. (ℕ → Bool)}
    (hf : IsITTMComputableWithAtMostStates n f) : IsITTMComputable f := by
  rcases hf with ⟨m, _, M, rfl⟩
  exact ⟨m, M, rfl⟩

/-- The total blank-output partial function $x \mapsto \widehat{0}$ belongs to
`IsITTMComputable`. -/
theorem isITTMComputable_const_blank :
    IsITTMComputable (PFun.lift (fun _ ↦ unaryTape 0)) :=
  isITTMComputableWithAtMostStates_zero_const_blank.isITTMComputable

/-- Predicate asserting that a $1$-tape ITTM $M$ (`ITTM1`) cleanly computes a total unary function
$F : \mathbb{N} \to \mathbb{N}$: no transition targets `ITTMState.limit`, `M.initState` is distinct
from `ITTMState.limit`, and for every $y \in \mathbb{N}$, $M$ first halts on $\widehat{y}$ at some
ordinal stage $\alpha$ with tape $\widehat{F(y)}$ and head position $0$. -/
def ITTM1.ComputesUnaryCleanly {C : ℕ} (M : ITTM1 C) (F : ℕ → ℕ) : Prop :=
  (∀ q b, (M.trans q b).1 ≠ .limit) ∧
    M.initState ≠ .limit ∧
    ∀ y : ℕ, ∃ α : Ordinal.{0},
      M.FirstHaltsAt (unaryTape y) α ∧
        (M.evalConfig (unaryTape y) α).tape = unaryTape (F y) ∧
        (M.evalConfig (unaryTape y) α).head = 0

/-- Definitional equality for `ITTM1.ComputesUnaryCleanly`. -/
lemma ITTM1.computesUnaryCleanly_def {C : ℕ} (M : ITTM1 C) (F : ℕ → ℕ) :
    M.ComputesUnaryCleanly F =
      ((∀ q b, (M.trans q b).1 ≠ .limit) ∧
        M.initState ≠ .limit ∧
        ∀ y : ℕ, ∃ α : Ordinal.{0},
          M.FirstHaltsAt (unaryTape y) α ∧
            (M.evalConfig (unaryTape y) α).tape = unaryTape (F y) ∧
            (M.evalConfig (unaryTape y) α).head = 0) := rfl

/-- Characterization of `ITTM1.ComputesUnaryCleanly` in terms of non-limit transitions, a
non-limit initial state, and clean halting on every unary input $\widehat{y}$. -/
@[simp, grind =] lemma ITTM1.computesUnaryCleanly_iff {C : ℕ} (M : ITTM1 C) (F : ℕ → ℕ) :
    M.ComputesUnaryCleanly F ↔
      (∀ q b, (M.trans q b).1 ≠ .limit) ∧
        M.initState ≠ .limit ∧
        ∀ y : ℕ, ∃ α : Ordinal.{0},
          M.FirstHaltsAt (unaryTape y) α ∧
            (M.evalConfig (unaryTape y) α).tape = unaryTape (F y) ∧
            (M.evalConfig (unaryTape y) α).head = 0 := Iff.rfl

/-- Positive witness on `ITTM1 1` cleanly computing the unary identity $y \mapsto y$. -/
theorem ITTM1.exists_computesUnaryCleanly :
    ∃ M : ITTM1 1, M.ComputesUnaryCleanly (fun y ↦ y) := by
  let M : ITTM1 1 := ⟨.halt, fun _ _ ↦ (.halt, false, .stay)⟩
  refine ⟨M, fun _ _ ↦ nofun, nofun, fun y ↦ ⟨0, ?_, ?_, ?_⟩⟩
  · refine ⟨?_, fun β hβ ↦ (not_lt_bot hβ).elim⟩
    rw [M.evalConfig_zero, M.initConfig_state]
  · rw [M.evalConfig_zero, M.initConfig_tape]
  · rw [M.evalConfig_zero, M.initConfig_head]

/-- Negative witness on `ITTM1 1`: a machine starting in `ITTMState.limit` does not cleanly compute
any unary function $F$. -/
theorem ITTM1.exists_not_computesUnaryCleanly (F : ℕ → ℕ) :
    ∃ M : ITTM1 1, ¬ M.ComputesUnaryCleanly F := by
  refine ⟨⟨.limit, fun _ _ ↦ (.halt, false, .stay)⟩, ?_⟩
  rw [ITTM1.computesUnaryCleanly_iff]
  rintro ⟨_, hinit, _⟩
  exact hinit rfl

/-- Predicate asserting that a total unary function $F : \mathbb{N} \to \mathbb{N}$ is cleanly
computable by a $1$-tape ITTM with finitely many working states. -/
def IsOneTapeITTMComputableUnary (F : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∃ M : ITTM1 C, M.ComputesUnaryCleanly F

/-- Definitional equality for `IsOneTapeITTMComputableUnary`. -/
lemma isOneTapeITTMComputableUnary_def (F : ℕ → ℕ) :
    IsOneTapeITTMComputableUnary F = (∃ C : ℕ, ∃ M : ITTM1 C, M.ComputesUnaryCleanly F) := rfl

/-- Characterization of `IsOneTapeITTMComputableUnary`: some $1$-tape ITTM with finitely many
working states cleanly computes $F$. -/
@[simp, grind =] lemma isOneTapeITTMComputableUnary_iff (F : ℕ → ℕ) :
    IsOneTapeITTMComputableUnary F ↔ ∃ C : ℕ, ∃ M : ITTM1 C, M.ComputesUnaryCleanly F := Iff.rfl

/-- The unary identity function $y \mapsto y$ is cleanly computable by the $0$-work-state $1$-tape
ITTM starting in `ITTMState.halt`. -/
theorem isOneTapeITTMComputableUnary_id : IsOneTapeITTMComputableUnary (fun y ↦ y) := by
  let M : ITTM1 0 := ⟨.halt, fun _ _ ↦ (.halt, false, .stay)⟩
  refine ⟨0, M, fun _ _ ↦ nofun, nofun, fun y ↦ ⟨0, ?_, ?_, ?_⟩⟩
  · refine ⟨?_, fun β hβ ↦ (not_lt_bot hβ).elim⟩
    rw [M.evalConfig_zero, M.initConfig_state]
  · rw [M.evalConfig_zero, M.initConfig_tape]
  · rw [M.evalConfig_zero, M.initConfig_head]

end ComputabilityClasses
