module

public import PaperLib.Computability.CommunicationComplexity.NumberOnForehead
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log

/-!
# The Number-on-the-Forehead Exactly-$N$ and Addition Problems

This module develops the multiparty Number-on-the-Forehead (NOF) communication complexity theory
for the *Exactly-$N$* problem ($x_1 + \cdots + x_k = N$ on $[N]^k$) introduced by Chandra, Furst,
and Lipton (1983), together with its three-player *Addition* counterpart ($x + y = z$), the
player-deduction and one-round NOF protocol models (Kushilevitz–Nisan 1997, Beigel–Gasarch–Glenn
2006, Alon–Shraibman 2020), explicit reductions between these problems, and the canonical open
asymptotic complexity conjectures of Linial and Shraibman (2021).

## Main declarations

- `CommunicationComplexity.NOFProtocol.comap`, `CommunicationComplexity.NOFProtocol.appendBit`,
  `CommunicationComplexity.NOFProtocol.transcript_eq_iff_forall_stepBit`: input pullback,
  single-bit extension, and coordinate-wise transcript characterization for deterministic NOF
  protocols.
- `CommunicationComplexity.PlayerDeductionNOFProtocol`,
  `CommunicationComplexity.playerDeductionNOFComplexity`,
  `CommunicationComplexity.playerDeductionNOFComplexity_le_nofComplexity`,
  `CommunicationComplexity.nofComplexity_le_playerDeductionNOFComplexity_add_one`: player-deduction
  NOF protocols and their exact $\pm 1$-bit equivalence with standard blackboard NOF protocols.
- `CommunicationComplexity.OneRoundNOFProtocol`, `CommunicationComplexity.oneRoundNOFComplexity`,
  `CommunicationComplexity.NOFProtocol.toOneRoundOfPartialGraph`,
  `CommunicationComplexity.oneRoundNOFComplexity_le_nofComplexity_of_partialGraph`,
  `CommunicationComplexity.nofComplexity_le_oneRoundNOFComplexity_add_two`: three-player one-round
  NOF protocols ($P_z$ broadcasts $m$ bits, then $P_x$ and $P_y$ each broadcast a single
  verification bit) and exact optimal conversion of arbitrary NOF protocols for partial graph
  functions.
- `CommunicationComplexity.GridElem`, `CommunicationComplexity.kPlayerExactlyFun`,
  `CommunicationComplexity.exactlyNFun`, `CommunicationComplexity.additionDom`,
  `CommunicationComplexity.additionGridFun`, `CommunicationComplexity.additionFun`: canonical
  $[N]$ grid carriers, $k$-player and $3$-player Exactly-$N$ functions, and $3$-player Addition
  functions on $[N]^3$ and $[N] \times [N] \times [2N]$, together with explicit complexity
  reductions, monotonicity in $N$, logarithmic upper bounds, and exact low-$N$ evaluations.
- `CommunicationComplexity.ExactlyNSubSqrtLogConjecture`,
  `CommunicationComplexity.ExactlyNPolyLogLogConjecture`,
  `CommunicationComplexity.exactlyNPolyLogLogConjecture_iff_exists_isBigO`,
  `CommunicationComplexity.ExactlyNPolyLogLogConjecture.to_subSqrtLog`: canonical open conjectures
  that $C_3(\mathrm{Exactly}_N) = o(\sqrt{\log_2 N})$ and
  $C_3(\mathrm{Exactly}_N) \le (\log_2 \log_2 N)^{O(1)}$, and the unconditional implication from
  poly-$\log\log$ to $o(\sqrt{\log N})$.

## References

* Nati Linial, Adi Shraibman, *Larger Corner-Free Sets from Better NOF Exactly-$N$ Protocols*,
  arXiv:2102.00421 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace CommunicationComplexity

/-! ### NOF Protocol Combinators and Transcript Characterization -/

section ProtocolCombinators

variable {k c : ℕ} {X Y : Fin k → Type*} {Z Z' : Type*}

/-- Pull back a `c`-bit NOF protocol `P` along coordinate-wise input maps `φ : ∀ i, X i → Y i`. -/
def NOFProtocol.comap (P : NOFProtocol Y Z c) (φ : ∀ i : Fin k, X i → Y i) :
    NOFProtocol X Z c where
  speaker := P.speaker
  sendBit t i view hist := P.sendBit t i (fun j hj ↦ φ j (view j hj)) hist
  out := P.out

/-- Definitional equality unfolding `NOFProtocol.comap`. -/
lemma NOFProtocol.comap_def (P : NOFProtocol Y Z c) (φ : ∀ i : Fin k, X i → Y i) :
    P.comap φ =
      { speaker := P.speaker
        sendBit := fun t i view hist ↦ P.sendBit t i (fun j hj ↦ φ j (view j hj)) hist
        out := P.out } := by rfl

private lemma partialTranscript_eq_of_stepBit_eq
    {k c₁ c₂ : ℕ} {X₁ X₂ : Fin k → Type*} {Z₁ Z₂ : Type*}
    (P₁ : NOFProtocol X₁ Z₁ c₁) (P₂ : NOFProtocol X₂ Z₂ c₂)
    (x₁ : ∀ j : Fin k, X₁ j) (x₂ : ∀ j : Fin k, X₂ j)
    (n : ℕ) (h1 : n ≤ c₁) (h2 : n ≤ c₂)
    (hstep : ∀ (m : ℕ) (hm : m < n) (hist : Fin m → Bool),
      P₁.stepBit x₁ ⟨m, lt_of_lt_of_le hm h1⟩ hist =
        P₂.stepBit x₂ ⟨m, lt_of_lt_of_le hm h2⟩ hist) :
    ∀ (m : ℕ) (hm : m ≤ n),
      P₁.partialTranscript x₁ m (hm.trans h1) = P₂.partialTranscript x₂ m (hm.trans h2) := by
  intro m
  induction m with
  | zero => intro _; simp [NOFProtocol.partialTranscript_zero]
  | succ m ih =>
    intro hm; funext i
    by_cases hi : i.val < m
    · rw [NOFProtocol.partialTranscript_succ_lt _ _ _ _ hi,
        NOFProtocol.partialTranscript_succ_lt _ _ _ _ hi, ih (Nat.le_of_succ_le hm)]
    · obtain rfl : i = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
      rw [NOFProtocol.partialTranscript_succ_self, NOFProtocol.partialTranscript_succ_self,
        ih (Nat.le_of_succ_le hm)]
      exact hstep m hm _

/-- Complete transcript of `P.comap φ` on `x` equals `P.transcript` on the mapped profile. -/
@[simp, grind =] lemma NOFProtocol.comap_transcript (P : NOFProtocol Y Z c)
    (φ : ∀ i : Fin k, X i → Y i) (x : ∀ j : Fin k, X j) :
    (P.comap φ).transcript x = P.transcript (fun j ↦ φ j (x j)) :=
  partialTranscript_eq_of_stepBit_eq (P.comap φ) P x (fun j ↦ φ j (x j)) c le_rfl le_rfl
    (fun _ _ _ ↦ rfl) c le_rfl

/-- Evaluation of `P.comap φ` on `x` equals `P.run` on the mapped input profile. -/
@[grind =] lemma NOFProtocol.comap_run (P : NOFProtocol Y Z c)
    (φ : ∀ i : Fin k, X i → Y i) (x : ∀ j : Fin k, X j) :
    (P.comap φ).run x = P.run (fun j ↦ φ j (x j)) := by
  rw [NOFProtocol.run_eq, NOFProtocol.comap_transcript, NOFProtocol.run_eq]; rfl

/-- If `P` computes `g` and `f` factors through `g` via `φ`, then `P.comap φ` computes `f`. -/
lemma NOFProtocol.Computes.comap {P : NOFProtocol Y Z c}
    {f : (∀ j : Fin k, X j) → Z} {g : (∀ j : Fin k, Y j) → Z}
    (hP : P.Computes g) (φ : ∀ i : Fin k, X i → Y i)
    (hfg : ∀ x, g (fun j ↦ φ j (x j)) = f x) : (P.comap φ).Computes f := fun x ↦ by
  rw [NOFProtocol.comap_run, hP, hfg]

/-- Coordinate-wise input reduction cannot increase NOF communication complexity. -/
lemma nofComplexity_le_of_comap {f : (∀ j : Fin k, X j) → Z} {g : (∀ j : Fin k, Y j) → Z}
    (hEx : ∃ c₀, HasNOFComplexity g c₀) (φ : ∀ i : Fin k, X i → Y i)
    (hfg : ∀ x, g (fun j ↦ φ j (x j)) = f x) : nofComplexity f ≤ nofComplexity g := by
  rcases Nat.sInf_mem (s := {c | HasNOFComplexity g c}) hEx with ⟨P, hP⟩
  exact nofComplexity_le_of_computes (hP.comap φ hfg)

/-- Append one final round in which player `i₀` broadcasts an extra bit computed from their view
and the complete `c`-bit transcript of `P`, combining `P`'s output with that bit via `out'`. -/
def NOFProtocol.appendBit (P : NOFProtocol X Z c) (i₀ : Fin k)
    (extraBit : (∀ j : Fin k, j ≠ i₀ → X j) → (Fin c → Bool) → Bool)
    (out' : Z → Bool → Z') : NOFProtocol X Z' (c + 1) where
  speaker t hist := if ht : t.val < c then P.speaker ⟨t.val, ht⟩ hist else i₀
  sendBit t i view hist :=
    if ht : t.val < c then P.sendBit ⟨t.val, ht⟩ i view hist
    else if hi : i = i₀ then
      extraBit (fun j hj ↦ view j (by rwa [hi])) (fun j ↦ hist ⟨j.val, by omega⟩)
    else false
  out τ := out' (P.out (fun j ↦ τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)) (τ ⟨c, Nat.lt_succ_self c⟩)

/-- Definitional equality unfolding `NOFProtocol.appendBit`. -/
lemma NOFProtocol.appendBit_def (P : NOFProtocol X Z c) (i₀ : Fin k)
    (extraBit : (∀ j : Fin k, j ≠ i₀ → X j) → (Fin c → Bool) → Bool)
    (out' : Z → Bool → Z') :
    P.appendBit i₀ extraBit out' =
      { speaker := fun t hist ↦ if ht : t.val < c then P.speaker ⟨t.val, ht⟩ hist else i₀
        sendBit := fun t i view hist ↦
          if ht : t.val < c then P.sendBit ⟨t.val, ht⟩ i view hist
          else if hi : i = i₀ then
            extraBit (fun j hj ↦ view j (by rwa [hi])) (fun j ↦ hist ⟨j.val, by omega⟩)
          else false
        out := fun τ ↦
          out' (P.out (fun j ↦ τ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
              (τ ⟨c, Nat.lt_succ_self c⟩) } := by
  rfl

private lemma NOFProtocol.appendBit_partialTranscript (P : NOFProtocol X Z c) (i₀ : Fin k)
    (extraBit : (∀ j : Fin k, j ≠ i₀ → X j) → (Fin c → Bool) → Bool)
    (out' : Z → Bool → Z') (x : ∀ j : Fin k, X j) :
    ∀ (m : ℕ) (hm : m ≤ c),
      (P.appendBit i₀ extraBit out').partialTranscript x m (Nat.le_succ_of_le hm) =
        P.partialTranscript x m hm :=
  partialTranscript_eq_of_stepBit_eq (P.appendBit i₀ extraBit out') P x x c (Nat.le_succ c) le_rfl
    fun m hm hist ↦ by
      simp only [NOFProtocol.stepBit_eq, NOFProtocol.appendBit_def]
      split_ifs
      have hdep : ∀ (i₁ i₂ : Fin k), i₁ = i₂ →
          P.sendBit ⟨m, hm⟩ i₁ (fun j _ ↦ x j) hist =
          P.sendBit ⟨m, hm⟩ i₂ (fun j _ ↦ x j) hist := by rintro i _ rfl; rfl
      exact hdep _ _ (by simp [hm])

/-- Evaluation formula for `NOFProtocol.appendBit`. -/
@[grind =] lemma NOFProtocol.appendBit_run (P : NOFProtocol X Z c) (i₀ : Fin k)
    (extraBit : (∀ j : Fin k, j ≠ i₀ → X j) → (Fin c → Bool) → Bool)
    (out' : Z → Bool → Z') (x : ∀ j : Fin k, X j) :
    (P.appendBit i₀ extraBit out').run x =
      out' (P.run x) (extraBit (fun j _ ↦ x j) (P.transcript x)) := by
  have hprefix :
      (fun j : Fin c ↦
        (P.appendBit i₀ extraBit out').partialTranscript x (c + 1) le_rfl
          ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = P.transcript x := by
    funext j
    rw [NOFProtocol.partialTranscript_succ_lt _ _ _ _ j.isLt,
      P.appendBit_partialTranscript i₀ extraBit out' x c le_rfl, NOFProtocol.transcript_eq]
  have hlast :
      (P.appendBit i₀ extraBit out').partialTranscript x (c + 1) le_rfl ⟨c, Nat.lt_succ_self c⟩ =
        extraBit (fun j _ ↦ x j) (P.transcript x) := by
    rw [NOFProtocol.partialTranscript_succ_self,
      P.appendBit_partialTranscript i₀ extraBit out' x c le_rfl, NOFProtocol.stepBit_eq]
    simp [NOFProtocol.appendBit_def, NOFProtocol.transcript_eq]
  rw [NOFProtocol.run_eq, NOFProtocol.transcript_eq]
  change out' (P.out (fun j : Fin c ↦
      (P.appendBit i₀ extraBit out').partialTranscript x (c + 1) le_rfl
        ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
      ((P.appendBit i₀ extraBit out').partialTranscript x (c + 1) le_rfl
        ⟨c, Nat.lt_succ_self c⟩) = _
  rw [hprefix, hlast, NOFProtocol.run_eq]

private lemma NOFProtocol.partialTranscript_le (P : NOFProtocol X Z c) (x : ∀ j : Fin k, X j) :
    ∀ (m₂ : ℕ) (h2 : m₂ ≤ c) (m₁ : ℕ) (h12 : m₁ ≤ m₂) (j : Fin m₁),
      P.partialTranscript x m₁ (h12.trans h2) j =
        P.partialTranscript x m₂ h2 ⟨j.val, lt_of_lt_of_le j.isLt h12⟩ := by
  intro m₂
  induction m₂ with
  | zero => intro _ m₁ h12 j; exact absurd (lt_of_lt_of_le j.isLt h12) (Nat.not_lt_zero _)
  | succ m₂ ih =>
    intro h2 m₁ h12 j
    by_cases heq : m₁ = m₂ + 1
    · subst heq; rfl
    · have hle : m₁ ≤ m₂ := by omega
      have hlt : j.val < m₂ := lt_of_lt_of_le j.isLt hle
      rw [NOFProtocol.partialTranscript_succ_lt P x m₂ h2 (i := ⟨j.val, _⟩) hlt]
      exact ih (Nat.le_of_succ_le h2) m₁ hle j

/-- **Coordinate-wise Transcript Characterization**: an input profile `x` produces complete
transcript `τ` in `P` if and only if at every round `t`, the bit sent by `P.speaker t` on the
prefix of `τ` agrees with `τ t`. -/
theorem NOFProtocol.transcript_eq_iff_forall_stepBit (P : NOFProtocol X Z c)
    (x : ∀ j : Fin k, X j) (τ : Fin c → Bool) :
    P.transcript x = τ ↔
      ∀ t : Fin c, P.stepBit x t (fun j : Fin t.val ↦ τ ⟨j.val, lt_trans j.isLt t.isLt⟩) = τ t := by
  constructor
  · intro hτ t
    have hpre : ∀ (m : ℕ) (hm : m ≤ c),
        P.partialTranscript x m hm = fun j : Fin m ↦ τ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ := by
      intro m hm; funext j
      rw [P.partialTranscript_le x c le_rfl m hm j, ← NOFProtocol.transcript_eq, hτ]
    have hval := congrFun (hpre (t.val + 1) t.isLt) ⟨t.val, Nat.lt_succ_self t.val⟩
    rw [NOFProtocol.partialTranscript_succ_self, hpre t.val (Nat.le_of_lt t.isLt)] at hval
    exact hval
  · intro hall
    have hind : ∀ (m : ℕ) (hm : m ≤ c),
        P.partialTranscript x m hm = fun j : Fin m ↦ τ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ := by
      intro m
      induction m with
      | zero => intro _; funext j; exact Fin.elim0 j
      | succ m ih =>
        intro hm; funext i
        by_cases hi : i.val < m
        · rw [NOFProtocol.partialTranscript_succ_lt P x m hm hi, ih (Nat.le_of_succ_le hm)]
        · obtain rfl : i = ⟨m, Nat.lt_succ_self m⟩ :=
            Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
          rw [NOFProtocol.partialTranscript_succ_self, ih (Nat.le_of_succ_le hm)]
          exact hall ⟨m, hm⟩
    rw [NOFProtocol.transcript_eq]
    simpa using hind c le_rfl

end ProtocolCombinators

/-! ### Player-Deduction NOF Protocols -/

section PlayerDeduction

variable {k c : ℕ} {X : Fin k → Type*} {Z : Type*}

/-- A `c`-bit `k`-player NOF protocol in the *player-deduction* model, where communication ends
once every player `i` can locally deduce the function value from the complete blackboard
transcript together with the inputs `(x_j)_{j ≠ i}` that player `i` observes. -/
@[ext] structure PlayerDeductionNOFProtocol {k : ℕ} (X : Fin k → Type*) (Z : Type*) (c : ℕ) where
  /-- Speaker selection at round `t` as a function of the prior transcript `hist`. -/
  speaker : ∀ t : Fin c, (Fin t.val → Bool) → Fin k
  /-- Next-bit function for player `i` at round `t`, seeing all inputs `x j` with `j ≠ i`. -/
  sendBit : ∀ (t : Fin c) (i : Fin k), (∀ j : Fin k, j ≠ i → X j) → (Fin t.val → Bool) → Bool
  /-- Local deduction map allowing player `i` to determine the output from their view and the
  complete `c`-bit transcript. -/
  deduce : ∀ i : Fin k, (∀ j : Fin k, j ≠ i → X j) → (Fin c → Bool) → Z

private def PlayerDeductionNOFProtocol.toUnitNOF (P : PlayerDeductionNOFProtocol X Z c) :
    NOFProtocol X Unit c where
  speaker := P.speaker
  sendBit := P.sendBit
  out := fun _ ↦ ()

/-- Complete `c`-bit blackboard transcript produced by a player-deduction NOF protocol `P`. -/
def PlayerDeductionNOFProtocol.transcript (P : PlayerDeductionNOFProtocol X Z c)
    (x : ∀ j : Fin k, X j) : Fin c → Bool :=
  P.toUnitNOF.transcript x

/-- Definitional equality for `PlayerDeductionNOFProtocol.transcript`. -/
lemma PlayerDeductionNOFProtocol.transcript_def (P : PlayerDeductionNOFProtocol X Z c)
    (x : ∀ j : Fin k, X j) :
    P.transcript x = (NOFProtocol.mk P.speaker P.sendBit (fun _ ↦ ())).transcript x := by rfl

/-- Value deduced by player `i` at the end of `P` on input profile `x`. -/
def PlayerDeductionNOFProtocol.playerOutput (P : PlayerDeductionNOFProtocol X Z c)
    (i : Fin k) (x : ∀ j : Fin k, X j) : Z :=
  P.deduce i (fun j _ ↦ x j) (P.transcript x)

/-- Evaluation formula for `PlayerDeductionNOFProtocol.playerOutput`. -/
@[simp, grind =] lemma PlayerDeductionNOFProtocol.playerOutput_apply
    (P : PlayerDeductionNOFProtocol X Z c) (i : Fin k) (x : ∀ j : Fin k, X j) :
    P.playerOutput i x = P.deduce i (fun j _ ↦ x j) (P.transcript x) := by rfl

/-- A player-deduction NOF protocol `P` computes `f` if every player deduces `f x` for all `x`. -/
def PlayerDeductionNOFProtocol.Computes (P : PlayerDeductionNOFProtocol X Z c)
    (f : (∀ j : Fin k, X j) → Z) : Prop :=
  ∀ (i : Fin k) (x : ∀ j : Fin k, X j), P.playerOutput i x = f x

/-- Definitional equality unfolding `PlayerDeductionNOFProtocol.Computes`. -/
lemma PlayerDeductionNOFProtocol.computes_def (P : PlayerDeductionNOFProtocol X Z c)
    (f : (∀ j : Fin k, X j) → Z) :
    P.Computes f = ∀ (i : Fin k) (x : ∀ j : Fin k, X j), P.playerOutput i x = f x := by rfl

/-- Characterization of `PlayerDeductionNOFProtocol.Computes`. -/
@[simp, grind =] lemma PlayerDeductionNOFProtocol.computes_iff
    {P : PlayerDeductionNOFProtocol X Z c} {f : (∀ j : Fin k, X j) → Z} :
    P.Computes f ↔ ∀ (i : Fin k) (x : ∀ j : Fin k, X j), P.playerOutput i x = f x := by rfl

/-- Predicate asserting that `f` admits a `c`-bit player-deduction NOF protocol. -/
def HasPlayerDeductionNOFComplexity (f : (∀ j : Fin k, X j) → Z) (c : ℕ) : Prop :=
  ∃ P : PlayerDeductionNOFProtocol X Z c, P.Computes f

/-- Definitional equality unfolding `HasPlayerDeductionNOFComplexity`. -/
lemma hasPlayerDeductionNOFComplexity_def (f : (∀ j : Fin k, X j) → Z) (c : ℕ) :
    HasPlayerDeductionNOFComplexity f c =
      ∃ P : PlayerDeductionNOFProtocol X Z c, P.Computes f := by rfl

/-- Characterization of `HasPlayerDeductionNOFComplexity`. -/
@[simp, grind =] lemma hasPlayerDeductionNOFComplexity_iff
    {f : (∀ j : Fin k, X j) → Z} {c : ℕ} :
    HasPlayerDeductionNOFComplexity f c ↔
      ∃ P : PlayerDeductionNOFProtocol X Z c, P.Computes f := by rfl

/-- Minimal transcript length of a player-deduction NOF protocol computing `f`. -/
noncomputable def playerDeductionNOFComplexity (f : (∀ j : Fin k, X j) → Z) : ℕ :=
  sInf {c : ℕ | HasPlayerDeductionNOFComplexity f c}

/-- Definitional equality unfolding `playerDeductionNOFComplexity`. -/
lemma playerDeductionNOFComplexity_def (f : (∀ j : Fin k, X j) → Z) :
    playerDeductionNOFComplexity f = sInf {c : ℕ | HasPlayerDeductionNOFComplexity f c} := by rfl

/-- Every standard blackboard NOF protocol yields a player-deduction NOF protocol of the same
bit length (each player reads `P.out` off the blackboard). -/
def NOFProtocol.toPlayerDeduction (P : NOFProtocol X Z c) :
    PlayerDeductionNOFProtocol X Z c where
  speaker := P.speaker
  sendBit := P.sendBit
  deduce := fun _ _ τ ↦ P.out τ

private lemma NOFProtocol.toPlayerDeduction_transcript (P : NOFProtocol X Z c)
    (x : ∀ j : Fin k, X j) : P.toPlayerDeduction.transcript x = P.transcript x :=
  partialTranscript_eq_of_stepBit_eq P.toPlayerDeduction.toUnitNOF P x x c le_rfl le_rfl
    (fun _ _ _ ↦ rfl) c le_rfl

/-- Correctness preservation under `NOFProtocol.toPlayerDeduction`. -/
lemma NOFProtocol.Computes.toPlayerDeduction {P : NOFProtocol X Z c}
    {f : (∀ j : Fin k, X j) → Z} (hP : P.Computes f) : P.toPlayerDeduction.Computes f := by
  intro i x
  rw [PlayerDeductionNOFProtocol.playerOutput_apply, P.toPlayerDeduction_transcript]
  exact hP x

/-- Any `c`-bit Boolean player-deduction NOF protocol with `k ≥ 1` players converts into a
`(c + 1)`-bit standard blackboard NOF protocol by having player `0` post their deduced bit. -/
def PlayerDeductionNOFProtocol.toNOFProtocol (hk : 0 < k)
    (P : PlayerDeductionNOFProtocol X Bool c) : NOFProtocol X Bool (c + 1) :=
  P.toUnitNOF.appendBit ⟨0, hk⟩ (fun view τ ↦ P.deduce ⟨0, hk⟩ view τ) (fun _ b ↦ b)

/-- Correctness preservation under `PlayerDeductionNOFProtocol.toNOFProtocol`. -/
lemma PlayerDeductionNOFProtocol.Computes.toNOFProtocol {P : PlayerDeductionNOFProtocol X Bool c}
    {f : (∀ j : Fin k, X j) → Bool} (hk : 0 < k) (hP : P.Computes f) :
    (P.toNOFProtocol hk).Computes f := by
  intro x
  change (P.toUnitNOF.appendBit ⟨0, hk⟩ (fun view τ ↦ P.deduce ⟨0, hk⟩ view τ) (fun _ b ↦ b)).run x
    = f x
  rw [NOFProtocol.appendBit_run]
  exact hP ⟨0, hk⟩ x

/-- For any Boolean function on `k ≥ 1` players, player-deduction NOF complexity never exceeds
standard blackboard NOF complexity. -/
theorem playerDeductionNOFComplexity_le_nofComplexity (hk : 0 < k)
    (f : (∀ j : Fin k, X j) → Bool) :
    playerDeductionNOFComplexity f ≤ nofComplexity f := by
  by_cases hEx : ∃ c₀, HasNOFComplexity f c₀
  · rcases Nat.sInf_mem (s := {c | HasNOFComplexity f c}) hEx with ⟨P, hP⟩
    exact Nat.sInf_le ⟨P.toPlayerDeduction, hP.toPlayerDeduction⟩
  · have hEmpty : {c : ℕ | HasPlayerDeductionNOFComplexity f c} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨P, hP⟩
      exact hEx ⟨c + 1, P.toNOFProtocol hk, hP.toNOFProtocol hk⟩
    rw [playerDeductionNOFComplexity_def, hEmpty, Nat.sInf_empty]
    exact Nat.zero_le _

/-- For any Boolean function on `k ≥ 1` players, standard blackboard NOF complexity exceeds
player-deduction NOF complexity by at most `1` bit. -/
theorem nofComplexity_le_playerDeductionNOFComplexity_add_one (hk : 0 < k)
    (f : (∀ j : Fin k, X j) → Bool) :
    nofComplexity f ≤ playerDeductionNOFComplexity f + 1 := by
  by_cases hEx : ∃ c₀, HasPlayerDeductionNOFComplexity f c₀
  · rcases Nat.sInf_mem (s := {c | HasPlayerDeductionNOFComplexity f c}) hEx with ⟨P, hP⟩
    exact nofComplexity_le_of_computes (hP.toNOFProtocol hk)
  · have hEmpty : {c : ℕ | HasNOFComplexity f c} = ∅ := by
      ext c
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨P, hP⟩
      exact hEx ⟨c, P.toPlayerDeduction, hP.toPlayerDeduction⟩
    rw [nofComplexity_def, hEmpty, Nat.sInf_empty]
    exact Nat.zero_le _

end PlayerDeduction

/-! ### Three-Player One-Round NOF Protocols and Partial Graph Conversion -/

section OneRound

/-- A three-player *one-round* NOF protocol with `m`-bit message from player `P_z`:
first `P_z` (observing `(x, y)`) broadcasts an `m`-bit message `T = msgPz x y`; subsequently
`P_x` (observing `(y, z)` and `T`) and `P_y` (observing `(x, z)` and `T`) each broadcast a single
verification bit, and the protocol accepts if and only if both verification bits are `true`. -/
@[ext] structure OneRoundNOFProtocol (X₀ : Type*) (X₁ : Type*) (X₂ : Type*) (m : ℕ) where
  /-- `m`-bit message broadcast by `P_z` (player `2`) on inputs `(x, y)`. -/
  msgPz : X₀ → X₁ → (Fin m → Bool)
  /-- Verification bit broadcast by `P_x` (player `0`) on `(y, z)` and `P_z`'s message. -/
  bitPx : X₁ → X₂ → (Fin m → Bool) → Bool
  /-- Verification bit broadcast by `P_y` (player `1`) on `(x, z)` and `P_z`'s message. -/
  bitPy : X₀ → X₂ → (Fin m → Bool) → Bool

variable {X₀ X₁ X₂ : Type*} {m : ℕ}

/-- Boolean output of a one-round NOF protocol `R` on `(x, y, z)`. -/
def OneRoundNOFProtocol.run (R : OneRoundNOFProtocol X₀ X₁ X₂ m)
    (x : X₀) (y : X₁) (z : X₂) : Bool :=
  R.bitPx y z (R.msgPz x y) && R.bitPy x z (R.msgPz x y)

/-- Evaluation formula for `OneRoundNOFProtocol.run`. -/
@[simp, grind =] lemma OneRoundNOFProtocol.run_apply (R : OneRoundNOFProtocol X₀ X₁ X₂ m)
    (x : X₀) (y : X₁) (z : X₂) :
    R.run x y z = (R.bitPx y z (R.msgPz x y) && R.bitPy x z (R.msgPz x y)) := by rfl

/-- A one-round NOF protocol `R` computes a `3`-player function `f : (∀ i : Fin 3, X i) → Bool`
if `R.run (w 0) (w 1) (w 2) = f w` for every input triple `w`. -/
def OneRoundNOFProtocol.Computes {X : Fin 3 → Type*}
    (R : OneRoundNOFProtocol (X 0) (X 1) (X 2) m) (f : (∀ i : Fin 3, X i) → Bool) : Prop :=
  ∀ w : ∀ i : Fin 3, X i, R.run (w 0) (w 1) (w 2) = f w

/-- Definitional equality unfolding `OneRoundNOFProtocol.Computes`. -/
lemma OneRoundNOFProtocol.computes_def {X : Fin 3 → Type*}
    (R : OneRoundNOFProtocol (X 0) (X 1) (X 2) m) (f : (∀ i : Fin 3, X i) → Bool) :
    R.Computes f = ∀ w : ∀ i : Fin 3, X i, R.run (w 0) (w 1) (w 2) = f w := by rfl

/-- Characterization of `OneRoundNOFProtocol.Computes`. -/
@[simp, grind =] lemma OneRoundNOFProtocol.computes_iff {X : Fin 3 → Type*}
    {R : OneRoundNOFProtocol (X 0) (X 1) (X 2) m} {f : (∀ i : Fin 3, X i) → Bool} :
    R.Computes f ↔ ∀ w : ∀ i : Fin 3, X i, R.run (w 0) (w 1) (w 2) = f w := by rfl

/-- Canonical embedding of a one-round NOF protocol with `m`-bit `P_z` message into a standard
`(m + 2)`-bit deterministic blackboard NOF protocol (`m` bits from `P_z`, `1` bit from `P_x`, and
`1` bit from `P_y`). -/
def OneRoundNOFProtocol.toNOFProtocol {X : Fin 3 → Type*}
    (R : OneRoundNOFProtocol (X 0) (X 1) (X 2) m) : NOFProtocol X Bool (m + 2) :=
  let base : NOFProtocol X (Fin m → Bool) m :=
    { speaker := fun _ _ ↦ 2
      sendBit := fun t i view _ ↦
        if hi : i = 2 then R.msgPz (view 0 (by simp [hi])) (view 1 (by simp [hi])) t else false
      out := id }
  let afterPx : NOFProtocol X ((Fin m → Bool) × Bool) (m + 1) :=
    base.appendBit 0 (fun view τ ↦ R.bitPx (view 1 (by decide)) (view 2 (by decide)) τ)
      (fun τ bx ↦ (τ, bx))
  afterPx.appendBit 1
    (fun view τ' ↦ R.bitPy (view 0 (by decide)) (view 2 (by decide))
      (fun j ↦ τ' ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
    (fun p by_ ↦ p.2 && by_)

private lemma OneRoundNOFProtocol.base_partialTranscript {X : Fin 3 → Type*}
    (R : OneRoundNOFProtocol (X 0) (X 1) (X 2) m) (w : ∀ i : Fin 3, X i) :
    let base : NOFProtocol X (Fin m → Bool) m :=
      { speaker := fun _ _ ↦ 2
        sendBit := fun t i view _ ↦
          if hi : i = 2 then R.msgPz (view 0 (by simp [hi])) (view 1 (by simp [hi])) t else false
        out := id }
    ∀ (r : ℕ) (hr : r ≤ m),
      base.partialTranscript w r hr =
        fun j : Fin r ↦ R.msgPz (w 0) (w 1) ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ := by
  intro base r
  induction r with
  | zero => intro _; funext j; exact Fin.elim0 j
  | succ r ih =>
    intro hr; funext i
    by_cases hi : i.val < r
    · rw [NOFProtocol.partialTranscript_succ_lt _ _ _ _ hi, ih (Nat.le_of_succ_le hr)]
    · obtain rfl : i = ⟨r, Nat.lt_succ_self r⟩ :=
        Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hi)
      rw [NOFProtocol.partialTranscript_succ_self, NOFProtocol.stepBit_eq]
      simp [base]

/-- Evaluating `R.toNOFProtocol` on `w` agrees with `R.run (w 0) (w 1) (w 2)`. -/
@[grind =] lemma OneRoundNOFProtocol.toNOFProtocol_run {X : Fin 3 → Type*}
    (R : OneRoundNOFProtocol (X 0) (X 1) (X 2) m) (w : ∀ i : Fin 3, X i) :
    R.toNOFProtocol.run w = R.run (w 0) (w 1) (w 2) := by
  unfold OneRoundNOFProtocol.toNOFProtocol
  dsimp only
  rw [NOFProtocol.appendBit_run, NOFProtocol.appendBit_run]
  set base : NOFProtocol X (Fin m → Bool) m :=
    { speaker := fun _ _ ↦ 2
      sendBit := fun t i view _ ↦
        if hi : i = 2 then R.msgPz (view 0 (by simp [hi])) (view 1 (by simp [hi])) t else false
      out := id }
  have hbase : base.transcript w = R.msgPz (w 0) (w 1) := by
    rw [NOFProtocol.transcript_eq]; simpa using R.base_partialTranscript w m le_rfl
  have hprefix :
      (fun j : Fin m ↦
        (base.appendBit 0 (fun view τ ↦ R.bitPx (view 1 (by decide)) (view 2 (by decide)) τ)
          (fun τ bx ↦ (τ, bx))).transcript w ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) =
        R.msgPz (w 0) (w 1) := by
    funext j
    rw [NOFProtocol.transcript_eq, NOFProtocol.partialTranscript_succ_lt _ _ _ _ j.isLt,
      base.appendBit_partialTranscript _ _ _ w m le_rfl]
    exact congrFun hbase j
  rw [hbase, hprefix, OneRoundNOFProtocol.run_apply]

/-- Correctness preservation under `OneRoundNOFProtocol.toNOFProtocol`. -/
lemma OneRoundNOFProtocol.Computes.toNOFProtocol {X : Fin 3 → Type*}
    {R : OneRoundNOFProtocol (X 0) (X 1) (X 2) m} {f : (∀ i : Fin 3, X i) → Bool}
    (hR : R.Computes f) : R.toNOFProtocol.Computes f := fun w ↦ by
  rw [R.toNOFProtocol_run, hR w]

/-- Embedding of a one-round protocol into the player-deduction NOF model (`m + 2` bits). -/
def OneRoundNOFProtocol.toPlayerDeduction {X : Fin 3 → Type*}
    (R : OneRoundNOFProtocol (X 0) (X 1) (X 2) m) :
    PlayerDeductionNOFProtocol X Bool (m + 2) :=
  R.toNOFProtocol.toPlayerDeduction

/-- Predicate asserting that `f` admits a one-round NOF protocol with `m`-bit `P_z` message. -/
def HasOneRoundNOFComplexity {X : Fin 3 → Type*}
    (f : (∀ i : Fin 3, X i) → Bool) (m : ℕ) : Prop :=
  ∃ R : OneRoundNOFProtocol (X 0) (X 1) (X 2) m, R.Computes f

/-- Definitional equality unfolding `HasOneRoundNOFComplexity`. -/
lemma hasOneRoundNOFComplexity_def {X : Fin 3 → Type*}
    (f : (∀ i : Fin 3, X i) → Bool) (m : ℕ) :
    HasOneRoundNOFComplexity f m =
      ∃ R : OneRoundNOFProtocol (X 0) (X 1) (X 2) m, R.Computes f := by rfl

/-- Characterization of `HasOneRoundNOFComplexity`. -/
@[simp, grind =] lemma hasOneRoundNOFComplexity_iff {X : Fin 3 → Type*}
    {f : (∀ i : Fin 3, X i) → Bool} {m : ℕ} :
    HasOneRoundNOFComplexity f m ↔
      ∃ R : OneRoundNOFProtocol (X 0) (X 1) (X 2) m, R.Computes f := by rfl

/-- Minimal `P_z`-message length `m` among all one-round NOF protocols computing `f`
(so minimal total one-round blackboard transcript length is `oneRoundNOFComplexity f + 2`). -/
noncomputable def oneRoundNOFComplexity {X : Fin 3 → Type*}
    (f : (∀ i : Fin 3, X i) → Bool) : ℕ :=
  sInf {m : ℕ | HasOneRoundNOFComplexity f m}

/-- Definitional equality unfolding `oneRoundNOFComplexity`. -/
lemma oneRoundNOFComplexity_def {X : Fin 3 → Type*}
    (f : (∀ i : Fin 3, X i) → Bool) :
    oneRoundNOFComplexity f = sInf {m : ℕ | HasOneRoundNOFComplexity f m} := by rfl

/-- Any one-round protocol with `m`-bit `P_z` message witnesses `oneRoundNOFComplexity f ≤ m`. -/
lemma oneRoundNOFComplexity_le_of_computes {X : Fin 3 → Type*}
    {R : OneRoundNOFProtocol (X 0) (X 1) (X 2) m} {f : (∀ i : Fin 3, X i) → Bool}
    (hR : R.Computes f) : oneRoundNOFComplexity f ≤ m :=
  Nat.sInf_le ⟨R, hR⟩

/-- Whenever `f` admits a one-round protocol, its general NOF complexity is at most
`oneRoundNOFComplexity f + 2`. -/
theorem nofComplexity_le_oneRoundNOFComplexity_add_two {X : Fin 3 → Type*}
    {f : (∀ i : Fin 3, X i) → Bool} (hEx : ∃ m₀, HasOneRoundNOFComplexity f m₀) :
    nofComplexity f ≤ oneRoundNOFComplexity f + 2 := by
  rcases Nat.sInf_mem (s := {m | HasOneRoundNOFComplexity f m}) hEx with ⟨R, hR⟩
  exact nofComplexity_le_of_computes hR.toNOFProtocol

private def mkFin3 {X : Fin 3 → Type*} (x : X 0) (y : X 1) (z : X 2) : ∀ i : Fin 3, X i
  | ⟨0, _⟩ => x | ⟨1, _⟩ => y | ⟨2, _⟩ => z

private lemma mkFin3_eta {X : Fin 3 → Type*} (w : ∀ i : Fin 3, X i) :
    mkFin3 (w 0) (w 1) (w 2) = w := by
  funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ | 2, _ => rfl

private def viewZero {X : Fin 3 → Type*} (y : X 1) (z : X 2) : ∀ j : Fin 3, j ≠ 0 → X j
  | ⟨0, _⟩, h => False.elim (h rfl) | ⟨1, _⟩, _ => y | ⟨2, _⟩, _ => z

private def viewOne {X : Fin 3 → Type*} (x : X 0) (z : X 2) : ∀ j : Fin 3, j ≠ 1 → X j
  | ⟨0, _⟩, _ => x | ⟨1, _⟩, h => False.elim (h rfl) | ⟨2, _⟩, _ => z

private lemma viewZero_eq {X : Fin 3 → Type*} (w : ∀ i : Fin 3, X i) :
    viewZero (w 1) (w 2) = (fun j (_ : j ≠ 0) ↦ w j) := by
  funext ⟨j, hj⟩ hne
  match j, hj with
  | 0, _ => exact False.elim (hne rfl)
  | 1, _ | 2, _ => rfl

private lemma viewOne_eq {X : Fin 3 → Type*} (w : ∀ i : Fin 3, X i) :
    viewOne (w 0) (w 2) = (fun j (_ : j ≠ 1) ↦ w j) := by
  funext ⟨j, hj⟩ hne
  match j, hj with
  | 1, _ => exact False.elim (hne rfl)
  | 0, _ | 2, _ => rfl

/-- Explicit computable conversion of a `c`-bit NOF protocol `P` for a partial graph function
(determined by `g : X 0 → X 1 → Option (X 2)` with a rejecting witness `w₀`) into a one-round
NOF protocol whose `P_z` message has exact length `c`. -/
def NOFProtocol.toOneRoundOfPartialGraph {X : Fin 3 → Type*} {c : ℕ}
    (P : NOFProtocol X Bool c) (g : X 0 → X 1 → Option (X 2))
    (w₀ : ∀ i : Fin 3, X i) : OneRoundNOFProtocol (X 0) (X 1) (X 2) c where
  msgPz x y :=
    match g x y with
    | some zStar => P.transcript (mkFin3 x y zStar)
    | none => P.transcript w₀
  bitPx y z τ :=
    P.out τ &&
      decide (∀ t : Fin c,
        P.speaker t (fun j : Fin t.val ↦ τ ⟨j.val, lt_trans j.isLt t.isLt⟩) = 0 →
        P.sendBit t 0 (viewZero y z) (fun j : Fin t.val ↦ τ ⟨j.val, lt_trans j.isLt t.isLt⟩) = τ t)
  bitPy x z τ :=
    decide (∀ t : Fin c,
      P.speaker t (fun j : Fin t.val ↦ τ ⟨j.val, lt_trans j.isLt t.isLt⟩) = 1 →
      P.sendBit t 1 (viewOne x z) (fun j : Fin t.val ↦ τ ⟨j.val, lt_trans j.isLt t.isLt⟩) = τ t)

/-- **Partial Graph One-Round Conversion**: if `f` is a partial graph function in coordinate `2`
(`f w = true ↔ g (w 0) (w 1) = some (w 2)`), `P` is a `c`-bit NOF protocol computing `f`, and
`f w₀ = false`, then `P.toOneRoundOfPartialGraph g w₀` is a `c`-bit one-round NOF protocol
computing `f`. -/
theorem NOFProtocol.Computes.toOneRoundOfPartialGraph {X : Fin 3 → Type*} {c : ℕ}
    {P : NOFProtocol X Bool c} {f : (∀ i : Fin 3, X i) → Bool}
    (hP : P.Computes f) (g : X 0 → X 1 → Option (X 2))
    (hg : ∀ w, f w = true ↔ g (w 0) (w 1) = some (w 2))
    {w₀ : ∀ i : Fin 3, X i} (hw₀ : f w₀ = false) :
    (P.toOneRoundOfPartialGraph g w₀).Computes f := by
  intro w
  apply Bool.eq_iff_iff.mpr
  generalize hτ_def : (P.toOneRoundOfPartialGraph g w₀).msgPz (w 0) (w 1) = τ
  have hbit : (P.toOneRoundOfPartialGraph g w₀).run (w 0) (w 1) (w 2) = true ↔
      (P.out τ = true ∧
        (∀ t : Fin c, P.speaker t (fun j : Fin t.val ↦ τ ⟨j.val, lt_trans j.isLt t.isLt⟩) = 0 →
          P.sendBit t 0 (viewZero (w 1) (w 2))
            (fun j : Fin t.val ↦ τ ⟨j.val, lt_trans j.isLt t.isLt⟩) = τ t)) ∧
        (∀ t : Fin c, P.speaker t (fun j : Fin t.val ↦ τ ⟨j.val, lt_trans j.isLt t.isLt⟩) = 1 →
          P.sendBit t 1 (viewOne (w 0) (w 2))
            (fun j : Fin t.val ↦ τ ⟨j.val, lt_trans j.isLt t.isLt⟩) = τ t) := by
    rw [OneRoundNOFProtocol.run_apply, hτ_def]
    simp [NOFProtocol.toOneRoundOfPartialGraph]
  rw [hbit]
  constructor
  · rintro ⟨⟨hout, h0⟩, h1⟩
    cases hgx : g (w 0) (w 1) with
    | none =>
      have hτ : P.transcript w₀ = τ := by
        simpa [NOFProtocol.toOneRoundOfPartialGraph, hgx] using hτ_def
      rw [← hτ, ← NOFProtocol.run_eq, hP w₀, hw₀] at hout
      exact absurd hout (by decide)
    | some zStar =>
      have hτ : P.transcript (mkFin3 (w 0) (w 1) zStar) = τ := by
        simpa [NOFProtocol.toOneRoundOfPartialGraph, hgx] using hτ_def
      have hstar := (P.transcript_eq_iff_forall_stepBit (mkFin3 (w 0) (w 1) zStar) τ).mp hτ
      have hall : ∀ t : Fin c,
          P.stepBit w t (fun j : Fin t.val ↦ τ ⟨j.val, lt_trans j.isLt t.isLt⟩) = τ t := by
        intro t
        set hist : Fin t.val → Bool := fun j ↦ τ ⟨j.val, lt_trans j.isLt t.isLt⟩
        rw [NOFProtocol.stepBit_eq]
        have hcases : P.speaker t hist = 0 ∨ P.speaker t hist = 1 ∨ P.speaker t hist = 2 := by
          generalize P.speaker t hist = s; fin_cases s <;> simp
        rcases hcases with hsp | hsp | hsp
        · rw [hsp, ← viewZero_eq w]; exact h0 t hsp
        · rw [hsp, ← viewOne_eq w]; exact h1 t hsp
        · have hst := hstar t
          rw [NOFProtocol.stepBit_eq, hsp] at hst
          have hview : (fun j (_ : j ≠ (2 : Fin 3)) ↦ w j) =
              (fun j (_ : j ≠ (2 : Fin 3)) ↦ mkFin3 (w 0) (w 1) zStar j) := by
            funext ⟨j, hj⟩ hne
            match j, hj with
            | 0, _ | 1, _ => rfl
            | 2, _ => exact False.elim (hne rfl)
          rw [hsp, hview]; exact hst
      have htw : P.transcript w = τ := (P.transcript_eq_iff_forall_stepBit w τ).mpr hall
      rw [← hP w, NOFProtocol.run_eq, htw]
      exact hout
  · intro hfw
    have hgx : g (w 0) (w 1) = some (w 2) := (hg w).mp hfw
    have hτ : P.transcript w = τ := by
      simpa [NOFProtocol.toOneRoundOfPartialGraph, hgx, mkFin3_eta] using hτ_def
    have hsteps := (P.transcript_eq_iff_forall_stepBit w τ).mp hτ
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hτ, ← NOFProtocol.run_eq, hP w]; exact hfw
    · intro t hsp
      have hst := hsteps t
      rw [NOFProtocol.stepBit_eq, hsp, ← viewZero_eq w] at hst; exact hst
    · intro t hsp
      have hst := hsteps t
      rw [NOFProtocol.stepBit_eq, hsp, ← viewOne_eq w] at hst; exact hst

/-- Unconditional existence of a `c`-bit one-round NOF protocol for any partial graph function `f`
admitting a `c`-bit NOF protocol (handling constant-`true` functions directly). -/
theorem exists_oneRound_of_partialGraph {X : Fin 3 → Type*} {c : ℕ}
    {f : (∀ i : Fin 3, X i) → Bool} (hEx : HasNOFComplexity f c)
    (g : X 0 → X 1 → Option (X 2)) (hg : ∀ w, f w = true ↔ g (w 0) (w 1) = some (w 2)) :
    HasOneRoundNOFComplexity f c := by
  by_cases hfalse : ∃ w₀, f w₀ = false
  · rcases hEx with ⟨P, hP⟩
    rcases hfalse with ⟨w₀, hw₀⟩
    exact ⟨P.toOneRoundOfPartialGraph g w₀, hP.toOneRoundOfPartialGraph g hg hw₀⟩
  · refine ⟨⟨fun _ _ _ ↦ false, fun _ _ _ ↦ true, fun _ _ _ ↦ true⟩, fun w ↦ ?_⟩
    cases hfw : f w
    · exact False.elim (hfalse ⟨w, hfw⟩)
    · rfl

/-- For every partial graph function `f`, minimal one-round `P_z`-message length never exceeds
the general NOF communication complexity `nofComplexity f`. -/
theorem oneRoundNOFComplexity_le_nofComplexity_of_partialGraph {X : Fin 3 → Type*}
    {f : (∀ i : Fin 3, X i) → Bool}
    (g : X 0 → X 1 → Option (X 2)) (hg : ∀ w, f w = true ↔ g (w 0) (w 1) = some (w 2)) :
    oneRoundNOFComplexity f ≤ nofComplexity f := by
  by_cases hEx : ∃ c₀, HasNOFComplexity f c₀
  · have hmem : HasNOFComplexity f (nofComplexity f) :=
      Nat.sInf_mem (s := {c | HasNOFComplexity f c}) hEx
    exact Nat.sInf_le (exists_oneRound_of_partialGraph hmem g hg)
  · have hEmpty : {m : ℕ | HasOneRoundNOFComplexity f m} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨R, hR⟩
      exact hEx ⟨m + 2, R.toNOFProtocol, hR.toNOFProtocol⟩
    rw [oneRoundNOFComplexity_def, hEmpty, Nat.sInf_empty]
    exact Nat.zero_le _

end OneRound

/-! ### Exactly-$N$ and Three-Player Addition Functions -/

section ExactlyNAndAddition

/-- Canonical carrier for the finite grid `[N] = {1, …, N}` as a subtype of `Finset.Icc 1 N`. -/
abbrev GridElem (N : ℕ) : Type := ↥(Finset.Icc 1 N)

/-- Cardinality of `GridElem N` equals `N`. -/
lemma card_gridElem (N : ℕ) : Fintype.card (GridElem N) = N := by simp [GridElem]

private lemma gridElem_ge_one {N : ℕ} (x : GridElem N) : 1 ≤ (x : ℕ) :=
    (Finset.mem_Icc.mp x.property).1

private lemma gridElem_le {N : ℕ} (x : GridElem N) : (x : ℕ) ≤ N := (Finset.mem_Icc.mp x.property).2

/-- General `k`-player NOF Exactly-`T` function on `[N]^k`: outputs `true` iff
`∑ i, x i = T`. -/
def kPlayerExactlyFun (k N T : ℕ) (x : Fin k → GridElem N) : Bool :=
  decide ((∑ i : Fin k, (x i : ℕ)) = T)

/-- Definitional equality unfolding `kPlayerExactlyFun`. -/
lemma kPlayerExactlyFun_def (k N T : ℕ) :
    kPlayerExactlyFun k N T = fun x ↦ decide ((∑ i : Fin k, (x i : ℕ)) = T) := by rfl

/-- Evaluation formula for `kPlayerExactlyFun`. -/
@[simp, grind =] lemma kPlayerExactlyFun_apply (k N T : ℕ) (x : Fin k → GridElem N) :
    kPlayerExactlyFun k N T x = decide ((∑ i : Fin k, (x i : ℕ)) = T) := by rfl

/-- Truth characterization of `kPlayerExactlyFun`. -/
lemma kPlayerExactlyFun_eq_true_iff (k N T : ℕ) (x : Fin k → GridElem N) :
    kPlayerExactlyFun k N T x = true ↔ (∑ i : Fin k, (x i : ℕ)) = T := by simp

/-- The three-player NOF Exactly-`N` function on `[N]^3`: outputs `true` iff
`x 0 + x 1 + x 2 = N`. -/
def exactlyNFun (N : ℕ) (x : Fin 3 → GridElem N) : Bool :=
  decide ((x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ) = N)

/-- Definitional equality unfolding `exactlyNFun`. -/
lemma exactlyNFun_def (N : ℕ) :
    exactlyNFun N = fun x ↦ decide ((x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ) = N) := by rfl

/-- Evaluation formula for `exactlyNFun`. -/
@[simp, grind =] lemma exactlyNFun_apply (N : ℕ) (x : Fin 3 → GridElem N) :
    exactlyNFun N x = decide ((x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ) = N) := by rfl

/-- Truth characterization of `exactlyNFun`. -/
lemma exactlyNFun_eq_true_iff (N : ℕ) (x : Fin 3 → GridElem N) :
    exactlyNFun N x = true ↔ (x 0 : ℕ) + (x 1 : ℕ) + (x 2 : ℕ) = N := by simp

/-- `exactlyNFun N` coincides with `kPlayerExactlyFun 3 N N`. -/
lemma exactlyNFun_eq_kPlayerExactlyFun (N : ℕ) :
    exactlyNFun N = kPlayerExactlyFun 3 N N := by
  funext x; simp [Fin.sum_univ_three]

/-- The three-player NOF Addition function on the uniform cube `[N]^3`: outputs `true` iff
`x 0 + x 1 = x 2`. -/
def additionGridFun (N : ℕ) (x : Fin 3 → GridElem N) : Bool :=
  decide ((x 0 : ℕ) + (x 1 : ℕ) = (x 2 : ℕ))

/-- Definitional equality unfolding `additionGridFun`. -/
lemma additionGridFun_def (N : ℕ) :
    additionGridFun N = fun x ↦ decide ((x 0 : ℕ) + (x 1 : ℕ) = (x 2 : ℕ)) := by rfl

/-- Evaluation formula for `additionGridFun`. -/
@[simp, grind =] lemma additionGridFun_apply (N : ℕ) (x : Fin 3 → GridElem N) :
    additionGridFun N x = decide ((x 0 : ℕ) + (x 1 : ℕ) = (x 2 : ℕ)) := by rfl

/-- Truth characterization of `additionGridFun`. -/
lemma additionGridFun_eq_true_iff (N : ℕ) (x : Fin 3 → GridElem N) :
    additionGridFun N x = true ↔ (x 0 : ℕ) + (x 1 : ℕ) = (x 2 : ℕ) := by simp

/-- Input domain family `[N] × [N] × [2N]` for the three-player Addition problem `x + y = z`. -/
abbrev additionDom (N : ℕ) : Fin 3 → Type
  | ⟨0, _⟩ => GridElem N | ⟨1, _⟩ => GridElem N | ⟨2, _⟩ => GridElem (2 * N)

/-- The three-player NOF Addition function on `[N] × [N] × [2N]`: outputs `true` iff
`x 0 + x 1 = x 2`. -/
def additionFun (N : ℕ) (x : ∀ i : Fin 3, additionDom N i) : Bool :=
  decide ((x 0 : ℕ) + (x 1 : ℕ) = (x 2 : ℕ))

/-- Definitional equality unfolding `additionFun`. -/
lemma additionFun_def (N : ℕ) :
    additionFun N = fun x ↦ decide ((x 0 : ℕ) + (x 1 : ℕ) = (x 2 : ℕ)) := by rfl

/-- Evaluation formula for `additionFun`. -/
@[simp, grind =] lemma additionFun_apply (N : ℕ) (x : ∀ i : Fin 3, additionDom N i) :
    additionFun N x = decide ((x 0 : ℕ) + (x 1 : ℕ) = (x 2 : ℕ)) := by rfl

/-- Truth characterization of `additionFun`. -/
lemma additionFun_eq_true_iff (N : ℕ) (x : ∀ i : Fin 3, additionDom N i) :
    additionFun N x = true ↔ (x 0 : ℕ) + (x 1 : ℕ) = (x 2 : ℕ) := by simp

/-! #### Explicit Logarithmic Protocols and Partial-Graph Optimality -/

private lemma eq_of_forall_testBit_lt {a b B : ℕ} (ha : a < 2 ^ B) (hb : b < 2 ^ B)
    (h : ∀ t : Fin B, a.testBit t.val = b.testBit t.val) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < B
  · exact h ⟨k, hk⟩
  · have hpow : 2 ^ B ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb hpow)]

private lemma lt_two_pow_log_succ (N : ℕ) : N < 2 ^ (Nat.log 2 N + 1) :=
  Nat.lt_pow_succ_log_self (by decide) N

/-- Trivial one-round protocol for `exactlyNFun N` in which `P_z` transmits `x` in binary
using `Nat.log 2 N + 1` bits. -/
def binaryExactlyOneRound (N : ℕ) :
    OneRoundNOFProtocol (GridElem N) (GridElem N) (GridElem N) (Nat.log 2 N + 1) where
  msgPz x _ := fun t ↦ x.val.testBit t.val
  bitPx y z τ :=
    decide (y.val + z.val < N ∧
        ∀ t : Fin (Nat.log 2 N + 1), (N - y.val - z.val).testBit t.val = τ t)
  bitPy _ _ _ := true

/-- `binaryExactlyOneRound N` computes `exactlyNFun N`. -/
theorem computes_binaryExactlyOneRound (N : ℕ) :
    (binaryExactlyOneRound N).Computes (exactlyNFun N) := by
  intro w
  apply Bool.eq_iff_iff.mpr
  simp only [OneRoundNOFProtocol.run_apply, binaryExactlyOneRound, Bool.and_true,
    decide_eq_true_eq, exactlyNFun_apply]
  have hx1 := gridElem_ge_one (w 0)
  have hxN := gridElem_le (w 0)
  constructor
  · rintro ⟨hlt, hbits⟩
    have hEq := eq_of_forall_testBit_lt
      (lt_of_le_of_lt (by omega) (lt_two_pow_log_succ N))
      (lt_of_le_of_lt hxN (lt_two_pow_log_succ N)) hbits
    omega
  · intro hsum
    refine ⟨by omega, fun t ↦ ?_⟩
    have hEq : N - (w 1 : ℕ) - (w 2 : ℕ) = (w 0 : ℕ) := by omega
    rw [hEq]

/-- Trivial one-round protocol for `additionFun N` in which `P_z` transmits `x` in binary
using `Nat.log 2 N + 1` bits. -/
def binaryAdditionOneRound (N : ℕ) :
    OneRoundNOFProtocol (GridElem N) (GridElem N) (GridElem (2 * N)) (Nat.log 2 N + 1) where
  msgPz x _ := fun t ↦ x.val.testBit t.val
  bitPx y z τ :=
    decide (y.val < z.val ∧ z.val - y.val ≤ N ∧
      ∀ t : Fin (Nat.log 2 N + 1), (z.val - y.val).testBit t.val = τ t)
  bitPy _ _ _ := true

/-- `binaryAdditionOneRound N` computes `additionFun N`. -/
theorem computes_binaryAdditionOneRound (N : ℕ) :
    (binaryAdditionOneRound N).Computes (additionFun N) := by
  intro w
  apply Bool.eq_iff_iff.mpr
  simp only [OneRoundNOFProtocol.run_apply, binaryAdditionOneRound, Bool.and_true,
    decide_eq_true_eq, additionFun_apply]
  have hx1 := gridElem_ge_one (w 0)
  have hxN := gridElem_le (w 0)
  constructor
  · rintro ⟨hlt, hle, hbits⟩
    have hEq := eq_of_forall_testBit_lt
      (lt_of_le_of_lt hle (lt_two_pow_log_succ N))
      (lt_of_le_of_lt hxN (lt_two_pow_log_succ N)) hbits
    omega
  · intro hsum
    refine ⟨by omega, by omega, fun t ↦ ?_⟩
    have hEq : (w 2 : ℕ) - (w 1 : ℕ) = (w 0 : ℕ) := by omega
    rw [hEq]

/-- `exactlyNFun N` admits a one-round NOF protocol with `Nat.log 2 N + 1` bits from `P_z`. -/
lemma hasOneRoundNOFComplexity_exactlyNFun (N : ℕ) :
    HasOneRoundNOFComplexity (exactlyNFun N) (Nat.log 2 N + 1) :=
  ⟨binaryExactlyOneRound N, computes_binaryExactlyOneRound N⟩

/-- `exactlyNFun N` admits a standard NOF protocol of cost `Nat.log 2 N + 3`. -/
lemma hasNOFComplexity_exactlyNFun (N : ℕ) :
    HasNOFComplexity (exactlyNFun N) (Nat.log 2 N + 3) :=
  ⟨(binaryExactlyOneRound N).toNOFProtocol, (computes_binaryExactlyOneRound N).toNOFProtocol⟩

/-- Trivial logarithmic upper bound `nofComplexity (exactlyNFun N) ≤ Nat.log 2 N + 3`. -/
theorem nofComplexity_exactlyNFun_le_log (N : ℕ) :
    nofComplexity (exactlyNFun N) ≤ Nat.log 2 N + 3 :=
  nofComplexity_le_of_computes (computes_binaryExactlyOneRound N).toNOFProtocol

/-- `additionFun N` admits a one-round NOF protocol with `Nat.log 2 N + 1` bits from `P_z`. -/
lemma hasOneRoundNOFComplexity_additionFun (N : ℕ) :
    HasOneRoundNOFComplexity (additionFun N) (Nat.log 2 N + 1) :=
  ⟨binaryAdditionOneRound N, computes_binaryAdditionOneRound N⟩

/-- `additionFun N` admits a standard NOF protocol of cost `Nat.log 2 N + 3`. -/
lemma hasNOFComplexity_additionFun (N : ℕ) :
    HasNOFComplexity (additionFun N) (Nat.log 2 N + 3) :=
  ⟨(binaryAdditionOneRound N).toNOFProtocol, (computes_binaryAdditionOneRound N).toNOFProtocol⟩

/-- `additionGridFun N` admits a standard NOF protocol of cost `Nat.log 2 N + 3`. -/
lemma hasNOFComplexity_additionGridFun (N : ℕ) :
    HasNOFComplexity (additionGridFun N) (Nat.log 2 N + 3) := by
  let φ : ∀ i : Fin 3, GridElem N → additionDom N i
    | ⟨0, _⟩ => id
    | ⟨1, _⟩ => id
    | ⟨2, _⟩ => fun z ↦
        ⟨z.val, Finset.mem_Icc.mpr ⟨gridElem_ge_one z, by have := gridElem_le z; omega⟩⟩
  rcases hasNOFComplexity_additionFun N with ⟨P, hP⟩
  exact ⟨P.comap φ, hP.comap φ (fun _ ↦ rfl)⟩

private def exactlyNPartialGraph (N : ℕ) (x y : GridElem N) : Option (GridElem N) :=
  if h : x.val + y.val < N then
    some ⟨N - x.val - y.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  else none

private lemma exactlyNFun_iff_partialGraph (N : ℕ) (w : Fin 3 → GridElem N) :
    exactlyNFun N w = true ↔ exactlyNPartialGraph N (w 0) (w 1) = some (w 2) := by
  have hz1 := gridElem_ge_one (w 2)
  simp only [exactlyNFun_apply, decide_eq_true_eq, exactlyNPartialGraph]
  split_ifs with h
  · simp only [Option.some.injEq, Subtype.ext_iff]; omega
  · exact ⟨fun h1 ↦ by omega, fun h1 ↦ by cases h1⟩

private def additionPartialGraph (N : ℕ) (x y : GridElem N) : Option (GridElem (2 * N)) :=
  some ⟨x.val + y.val, Finset.mem_Icc.mpr
    ⟨by have := gridElem_ge_one x; have := gridElem_ge_one y; omega,
     by have := gridElem_le x; have := gridElem_le y; omega⟩⟩

private lemma additionFun_iff_partialGraph (N : ℕ) (w : ∀ i : Fin 3, additionDom N i) :
    additionFun N w = true ↔ additionPartialGraph N (w 0) (w 1) = some (w 2) := by
  simp only [additionFun_apply, additionPartialGraph, decide_eq_true_eq, Option.some.injEq,
    Subtype.ext_iff]

private def additionGridPartialGraph (N : ℕ) (x y : GridElem N) : Option (GridElem N) :=
  if h : x.val + y.val ≤ N then
    some ⟨x.val + y.val, Finset.mem_Icc.mpr ⟨by have := gridElem_ge_one x; omega, h⟩⟩
  else none

private lemma additionGridFun_iff_partialGraph (N : ℕ) (w : Fin 3 → GridElem N) :
    additionGridFun N w = true ↔ additionGridPartialGraph N (w 0) (w 1) = some (w 2) := by
  have hzN := gridElem_le (w 2)
  simp only [additionGridFun_apply, decide_eq_true_eq, additionGridPartialGraph]
  split_ifs with h
  · simp only [Option.some.injEq, Subtype.ext_iff]
  · exact ⟨fun h1 ↦ by omega, fun h1 ↦ by cases h1⟩

/-- Any `c`-bit NOF protocol for `exactlyNFun N` converts to a one-round protocol with `c`-bit
`P_z` message. -/
theorem hasOneRoundNOFComplexity_exactlyNFun_of_nof {N c : ℕ}
    (h : HasNOFComplexity (exactlyNFun N) c) : HasOneRoundNOFComplexity (exactlyNFun N) c :=
  exists_oneRound_of_partialGraph h (exactlyNPartialGraph N) (exactlyNFun_iff_partialGraph N)

/-- Any `c`-bit NOF protocol for `additionFun N` converts to a one-round protocol with `c`-bit
`P_z` message. -/
theorem hasOneRoundNOFComplexity_additionFun_of_nof {N c : ℕ}
    (h : HasNOFComplexity (additionFun N) c) : HasOneRoundNOFComplexity (additionFun N) c :=
  exists_oneRound_of_partialGraph h (additionPartialGraph N) (additionFun_iff_partialGraph N)

/-- Any `c`-bit NOF protocol for `additionGridFun N` converts to a one-round protocol with `c`-bit
`P_z` message. -/
theorem hasOneRoundNOFComplexity_additionGridFun_of_nof {N c : ℕ}
    (h : HasNOFComplexity (additionGridFun N) c) :
    HasOneRoundNOFComplexity (additionGridFun N) c :=
  exists_oneRound_of_partialGraph h (additionGridPartialGraph N)
    (additionGridFun_iff_partialGraph N)

/-- Minimal one-round `P_z`-message length for `exactlyNFun N` is at most `nofComplexity`. -/
theorem oneRoundNOFComplexity_exactlyNFun_le (N : ℕ) :
    oneRoundNOFComplexity (exactlyNFun N) ≤ nofComplexity (exactlyNFun N) :=
  oneRoundNOFComplexity_le_nofComplexity_of_partialGraph
    (exactlyNPartialGraph N) (exactlyNFun_iff_partialGraph N)

/-- General NOF complexity of `exactlyNFun N` is at most `oneRoundNOFComplexity + 2`. -/
theorem nofComplexity_exactlyNFun_le_oneRound_add_two (N : ℕ) :
    nofComplexity (exactlyNFun N) ≤ oneRoundNOFComplexity (exactlyNFun N) + 2 :=
  nofComplexity_le_oneRoundNOFComplexity_add_two ⟨_, hasOneRoundNOFComplexity_exactlyNFun N⟩

/-- Minimal one-round `P_z`-message length for `additionFun N` is at most `nofComplexity`. -/
theorem oneRoundNOFComplexity_additionFun_le (N : ℕ) :
    oneRoundNOFComplexity (additionFun N) ≤ nofComplexity (additionFun N) :=
  oneRoundNOFComplexity_le_nofComplexity_of_partialGraph
    (additionPartialGraph N) (additionFun_iff_partialGraph N)

/-- General NOF complexity of `additionFun N` is at most `oneRoundNOFComplexity + 2`. -/
theorem nofComplexity_additionFun_le_oneRound_add_two (N : ℕ) :
    nofComplexity (additionFun N) ≤ oneRoundNOFComplexity (additionFun N) + 2 :=
  nofComplexity_le_oneRoundNOFComplexity_add_two ⟨_, hasOneRoundNOFComplexity_additionFun N⟩

/-- Minimal one-round `P_z`-message length for `additionGridFun N` is at most `nofComplexity`. -/
theorem oneRoundNOFComplexity_additionGridFun_le (N : ℕ) :
    oneRoundNOFComplexity (additionGridFun N) ≤ nofComplexity (additionGridFun N) :=
  oneRoundNOFComplexity_le_nofComplexity_of_partialGraph
    (additionGridPartialGraph N) (additionGridFun_iff_partialGraph N)

/-- General NOF complexity of `additionGridFun N` is at most `oneRoundNOFComplexity + 2`. -/
theorem nofComplexity_additionGridFun_le_oneRound_add_two (N : ℕ) :
    nofComplexity (additionGridFun N) ≤ oneRoundNOFComplexity (additionGridFun N) + 2 :=
  nofComplexity_le_oneRoundNOFComplexity_add_two
    ⟨_, hasOneRoundNOFComplexity_additionGridFun_of_nof (hasNOFComplexity_additionGridFun N)⟩

/-! #### Explicit Reductions Between Exactly-$N$ and Addition -/

/-- Monotonicity of `nofComplexity (exactlyNFun N)` in `N` (zero bit overhead):
`(x, y, z) ↦ (x, y, z + (M - N))` reduces `exactlyNFun N` to `exactlyNFun M`. -/
theorem nofComplexity_exactlyNFun_mono {N M : ℕ} (hNM : N ≤ M) :
    nofComplexity (exactlyNFun N) ≤ nofComplexity (exactlyNFun M) := by
  let φ : Fin 3 → GridElem N → GridElem M
    | ⟨0, _⟩ => fun x ↦ ⟨x.val, Finset.mem_Icc.mpr ⟨gridElem_ge_one x, le_trans
        (gridElem_le x) hNM⟩⟩
    | ⟨1, _⟩ => fun y ↦ ⟨y.val, Finset.mem_Icc.mpr ⟨gridElem_ge_one y, le_trans
        (gridElem_le y) hNM⟩⟩
    | ⟨2, _⟩ => fun z ↦ ⟨z.val + (M - N), Finset.mem_Icc.mpr
        ⟨by have := gridElem_ge_one z; omega, by have := gridElem_le z; omega⟩⟩
  refine nofComplexity_le_of_comap ⟨_, hasNOFComplexity_exactlyNFun M⟩ φ fun x ↦ ?_
  simp only [exactlyNFun_apply, φ]
  congr 1; exact propext (by omega)

/-- Restricting `z` from `[2N]` to `[N]` reduces `additionGridFun N` to `additionFun N`
with zero extra bits. -/
theorem nofComplexity_additionGridFun_le_additionFun (N : ℕ) :
    nofComplexity (additionGridFun N) ≤ nofComplexity (additionFun N) := by
  let φ : ∀ i : Fin 3, GridElem N → additionDom N i
    | ⟨0, _⟩ => id | ⟨1, _⟩ => id
    | ⟨2, _⟩ => fun z ↦
        ⟨z.val, Finset.mem_Icc.mpr ⟨gridElem_ge_one z, by have := gridElem_le z; omega⟩⟩
  exact nofComplexity_le_of_comap ⟨_, hasNOFComplexity_additionFun N⟩ φ fun _ ↦ rfl

/-- Substituting `z' = 2N + 1 - z` reduces `additionFun N` on `[N] × [N] × [2N]` to
`exactlyNFun (2N + 1)` with zero extra bits. -/
theorem nofComplexity_additionFun_le_exactlyNFun_two_mul_add_one (N : ℕ) :
    nofComplexity (additionFun N) ≤ nofComplexity (exactlyNFun (2 * N + 1)) := by
  let φ : ∀ i : Fin 3, additionDom N i → GridElem (2 * N + 1)
    | ⟨0, _⟩ => fun x ↦
        ⟨x.val, Finset.mem_Icc.mpr ⟨gridElem_ge_one x, by have := gridElem_le x; omega⟩⟩
    | ⟨1, _⟩ => fun y ↦
        ⟨y.val, Finset.mem_Icc.mpr ⟨gridElem_ge_one y, by have := gridElem_le y; omega⟩⟩
    | ⟨2, _⟩ => fun z ↦ ⟨2 * N + 1 - z.val, Finset.mem_Icc.mpr
        ⟨by have := gridElem_le z; omega, by have := gridElem_ge_one z; omega⟩⟩
  refine nofComplexity_le_of_comap ⟨_, hasNOFComplexity_exactlyNFun (2 * N + 1)⟩ φ fun x ↦ ?_
  have hz := gridElem_le (x 2)
  simp only [exactlyNFun_apply, additionFun_apply, φ]
  congr 1; exact propext (by omega)

/-- Substituting `z' = N + 1 - z` reduces `additionGridFun N` to `exactlyNFun (N + 1)` with zero
extra bits. -/
theorem nofComplexity_additionGridFun_le_exactlyNFun_succ (N : ℕ) :
    nofComplexity (additionGridFun N) ≤ nofComplexity (exactlyNFun (N + 1)) := by
  let φ : Fin 3 → GridElem N → GridElem (N + 1)
    | ⟨0, _⟩ => fun x ↦
        ⟨x.val, Finset.mem_Icc.mpr ⟨gridElem_ge_one x, by have := gridElem_le x; omega⟩⟩
    | ⟨1, _⟩ => fun y ↦
        ⟨y.val, Finset.mem_Icc.mpr ⟨gridElem_ge_one y, by have := gridElem_le y; omega⟩⟩
    | ⟨2, _⟩ => fun z ↦ ⟨N + 1 - z.val, Finset.mem_Icc.mpr
        ⟨by have := gridElem_le z; omega, by have := gridElem_ge_one z; omega⟩⟩
  refine nofComplexity_le_of_comap ⟨_, hasNOFComplexity_exactlyNFun (N + 1)⟩ φ fun x ↦ ?_
  have hz := gridElem_le (x 2)
  simp only [exactlyNFun_apply, additionGridFun_apply, φ]
  congr 1; exact propext (by omega)

/-- Substituting `z' = N - z` (when `z < N`) plus `1` verification bit from `P_x` reduces
`exactlyNFun N` to `additionGridFun N`. -/
theorem nofComplexity_exactlyNFun_le_additionGridFun_add_one (N : ℕ) :
    nofComplexity (exactlyNFun N) ≤ nofComplexity (additionGridFun N) + 1 := by
  rcases Nat.sInf_mem (s := {c | HasNOFComplexity (additionGridFun N) c})
    ⟨_, hasNOFComplexity_additionGridFun N⟩ with ⟨Q, hQ⟩
  let mapZ : GridElem N → GridElem N := fun z ↦
    if h : z.val < N then ⟨N - z.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ else z
  let φ : Fin 3 → GridElem N → GridElem N | ⟨0, _⟩ => id | ⟨1, _⟩ => id | ⟨2, _⟩ => mapZ
  let P := (Q.comap φ).appendBit 0 (fun view _ ↦ decide ((view 2 (by decide) : ℕ) < N))
    (fun b₁ b₂ ↦ b₁ && b₂)
  refine nofComplexity_le_of_computes (P := P) fun x ↦ ?_
  change ((Q.comap φ).appendBit 0 (fun view _ ↦ decide ((view 2 (by decide) : ℕ) < N))
    (fun b₁ b₂ ↦ b₁ && b₂)).run x = exactlyNFun N x
  rw [NOFProtocol.appendBit_run, NOFProtocol.comap_run, hQ]
  have hx1 := gridElem_ge_one (x 0)
  have hy1 := gridElem_ge_one (x 1)
  have hzN := gridElem_le (x 2)
  by_cases hz : (x 2 : ℕ) < N
  · apply Bool.eq_iff_iff.mpr
    simp only [additionGridFun_apply, exactlyNFun_apply, φ, mapZ, id_eq, hz, dite_true,
      Bool.and_eq_true, decide_eq_true_eq, and_true]
    omega
  · simp [exactlyNFun_apply, hz]; omega

/-- Corollary: `exactlyNFun N` reduces to `additionFun N` with at most `1` extra bit. -/
theorem nofComplexity_exactlyNFun_le_additionFun_add_one (N : ℕ) :
    nofComplexity (exactlyNFun N) ≤ nofComplexity (additionFun N) + 1 :=
  le_trans (nofComplexity_exactlyNFun_le_additionGridFun_add_one N)
    (Nat.add_le_add_right (nofComplexity_additionGridFun_le_additionFun N) 1)

/-- Conversely, `additionGridFun N` reduces to `exactlyNFun N` at the same `N` with at most
`2` extra bits (testing the boundary `z = N` separately via `P_x` and `P_z`). -/
theorem nofComplexity_additionGridFun_le_exactlyNFun_add_two (N : ℕ) :
    nofComplexity (additionGridFun N) ≤ nofComplexity (exactlyNFun N) + 2 := by
  rcases Nat.sInf_mem (s := {c | HasNOFComplexity (exactlyNFun N) c})
    ⟨_, hasNOFComplexity_exactlyNFun N⟩ with ⟨Q, hQ⟩
  let mapZ : GridElem N → GridElem N := fun z ↦
    if h : z.val < N then ⟨N - z.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ else z
  let φ : Fin 3 → GridElem N → GridElem N | ⟨0, _⟩ => id | ⟨1, _⟩ => id | ⟨2, _⟩ => mapZ
  let P₁ := (Q.comap φ).appendBit 0 (fun view _ ↦ decide ((view 2 (by decide) : ℕ) = N))
    (fun bQ bzN ↦ (bQ, bzN))
  let P₂ := P₁.appendBit 2
    (fun view _ ↦ decide ((view 0 (by decide) : ℕ) + (view 1 (by decide) : ℕ) = N))
    (fun p bxyN ↦ if p.2 then bxyN else p.1)
  refine nofComplexity_le_of_computes (P := P₂) fun x ↦ ?_
  change (P₁.appendBit 2
    (fun view _ ↦ decide ((view 0 (by decide) : ℕ) + (view 1 (by decide) : ℕ) = N))
    (fun p bxyN ↦ if p.2 then bxyN else p.1)).run x = additionGridFun N x
  rw [NOFProtocol.appendBit_run]
  have hP₁ : P₁.run x = (exactlyNFun N (fun j ↦ φ j (x j)), decide ((x 2 : ℕ) = N)) := by
    change ((Q.comap φ).appendBit 0 (fun view _ ↦ decide ((view 2 (by decide) : ℕ) = N))
      (fun bQ bzN ↦ (bQ, bzN))).run x = _
    rw [NOFProtocol.appendBit_run, NOFProtocol.comap_run, hQ]
  change (if (P₁.run x).2 then decide ((x 0 : ℕ) + (x 1 : ℕ) = N) else (P₁.run x).1) =
    additionGridFun N x
  rw [hP₁]
  have hzN := gridElem_le (x 2)
  by_cases hz : (x 2 : ℕ) = N
  · simp [additionGridFun_apply, hz]
  · have hlt : (x 2 : ℕ) < N := lt_of_le_of_ne hzN hz
    apply Bool.eq_iff_iff.mpr
    simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, id_eq,
      exactlyNFun_apply, additionGridFun_apply, φ, mapZ, hlt, dite_true, decide_eq_true_eq]
    omega

/-! #### Exact Low-$N$ Evaluations (Non-Degeneracy Witnesses) -/

/-- For `N ≤ 2`, `exactlyNFun N` is identically `false`, so `nofComplexity (exactlyNFun N) = 0`. -/
theorem nofComplexity_exactlyNFun_eq_zero_of_le_two {N : ℕ} (hN : N ≤ 2) :
    nofComplexity (exactlyNFun N) = 0 := by
  refine Nat.eq_zero_of_le_zero (nofComplexity_le_of_computes (P :=
    { speaker := fun t _ ↦ Fin.elim0 t
      sendBit := fun t _ _ _ ↦ Fin.elim0 t
      out := fun _ ↦ false }) fun x ↦ ?_)
  have hx1 := gridElem_ge_one (x 0)
  have hy1 := gridElem_ge_one (x 1)
  have hz1 := gridElem_ge_one (x 2)
  simp only [NOFProtocol.run_eq, exactlyNFun_apply]
  exact (decide_eq_false (by omega)).symm

/-- For `N = 1`, `additionFun 1` has exact NOF communication complexity `1`. -/
theorem nofComplexity_additionFun_one_eq_one : nofComplexity (additionFun 1) = 1 := by
  apply le_antisymm
  · let P : NOFProtocol (additionDom 1) Bool 1 :=
      { speaker := fun _ _ ↦ 0
        sendBit := fun _ i view _ ↦
          if hi : i = 0 then decide ((view 2 (by simp [hi]) : ℕ) = 2) else false
        out := fun τ ↦ τ 0 }
    refine nofComplexity_le_of_computes (P := P) fun x ↦ ?_
    have hx : (x 0 : ℕ) = 1 := by have := gridElem_ge_one (x 0); have := gridElem_le (x 0); omega
    have hy : (x 1 : ℕ) = 1 := by have := gridElem_ge_one (x 1); have := gridElem_le (x 1); omega
    have htr : P.transcript x 0 = decide ((x 2 : ℕ) = 2) := by
      rw [NOFProtocol.transcript_eq]
      change P.partialTranscript x (0 + 1) le_rfl ⟨0, Nat.lt_succ_self 0⟩ = _
      rw [NOFProtocol.partialTranscript_succ_self, NOFProtocol.stepBit_eq]
      simp [P]
    rw [NOFProtocol.run_eq]
    change P.transcript x 0 = additionFun 1 x
    rw [htr, additionFun_apply, hx, hy]
    congr 1; exact propext (by omega)
  · refine le_nofComplexity_of_forall_not_computes (hasNOFComplexity_additionFun 1) ?_
    intro c hc
    obtain rfl : c = 0 := by omega
    rintro ⟨P, hP⟩
    let e1 : GridElem 1 := ⟨1, by simp⟩
    let w1 : ∀ i : Fin 3, additionDom 1 i := mkFin3 e1 e1 ⟨1, by simp⟩
    let w2 : ∀ i : Fin 3, additionDom 1 i := mkFin3 e1 e1 ⟨2, by simp⟩
    have heq := eq_of_computes_zero hP w1 w2
    simp [w1, w2, mkFin3, e1, additionFun_apply] at heq

end ExactlyNAndAddition

/-! ### Canonical Open Conjectures for NOF Exactly-$N$ Complexity -/

section OpenConjectures

/-- **Linial–Shraibman Sub-$\sqrt{\log N}$ Conjecture** (Linial–Shraibman 2021, Conjecture 3.1,
first part): the three-player NOF communication complexity of Exactly-$N$ satisfies
$C_3(\mathrm{Exactly}_N) = o(\sqrt{\log_2 N})$ as $N \to \infty$. -/
def ExactlyNSubSqrtLogConjecture : Prop :=
  Asymptotics.IsLittleO Filter.atTop
    (fun N : ℕ ↦ (nofComplexity (exactlyNFun N) : ℝ))
    (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ)))

/-- Definitional equality unfolding `ExactlyNSubSqrtLogConjecture`. -/
lemma exactlyNSubSqrtLogConjecture_def :
    ExactlyNSubSqrtLogConjecture =
      Asymptotics.IsLittleO Filter.atTop
        (fun N : ℕ ↦ (nofComplexity (exactlyNFun N) : ℝ))
        (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) := by rfl

/-- Characterization of `ExactlyNSubSqrtLogConjecture`. -/
@[simp, grind =] lemma exactlyNSubSqrtLogConjecture_iff :
    ExactlyNSubSqrtLogConjecture ↔
      Asymptotics.IsLittleO Filter.atTop
        (fun N : ℕ ↦ (nofComplexity (exactlyNFun N) : ℝ))
        (fun N : ℕ ↦ Real.sqrt (Real.logb 2 (N : ℝ))) := by rfl

/-- **Linial–Shraibman Poly-$\log\log N$ Conjecture** (Linial–Shraibman 2021, Conjecture 3.1,
stronger part): there exists $C > 0$ such that eventually
$C_3(\mathrm{Exactly}_N) \le (\log_2 \log_2 N)^C$. -/
def ExactlyNPolyLogLogConjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (nofComplexity (exactlyNFun N) : ℝ) ≤ (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C

/-- Definitional equality unfolding `ExactlyNPolyLogLogConjecture`. -/
lemma exactlyNPolyLogLogConjecture_def :
    ExactlyNPolyLogLogConjecture =
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
        (nofComplexity (exactlyNFun N) : ℝ) ≤ (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C) := by rfl

/-- Characterization of `ExactlyNPolyLogLogConjecture`. -/
@[simp, grind =] lemma exactlyNPolyLogLogConjecture_iff :
    ExactlyNPolyLogLogConjecture ↔
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
        (nofComplexity (exactlyNFun N) : ℝ) ≤ (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C := by rfl

private lemma tendsto_logb_two_nat :
    Filter.Tendsto (fun N : ℕ ↦ Real.logb 2 (N : ℝ)) Filter.atTop Filter.atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop

private lemma tendsto_logb_two_logb_two_nat :
    Filter.Tendsto (fun N : ℕ ↦ Real.logb 2 (Real.logb 2 (N : ℝ))) Filter.atTop Filter.atTop :=
  (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_logb_two_nat

/-- Equivalent `IsBigO` formulation of `ExactlyNPolyLogLogConjecture` using natural-number
exponents `k : ℕ`. -/
theorem exactlyNPolyLogLogConjecture_iff_exists_isBigO :
    ExactlyNPolyLogLogConjecture ↔
      ∃ k : ℕ, Asymptotics.IsBigO Filter.atTop
        (fun N : ℕ ↦ (nofComplexity (exactlyNFun N) : ℝ))
        (fun N : ℕ ↦ (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ k) := by
  constructor
  · rintro ⟨C, _, hEv⟩
    refine ⟨Nat.ceil C, Asymptotics.IsBigO.of_bound 1 ?_⟩
    filter_upwards [hEv, tendsto_logb_two_logb_two_nat.eventually_ge_atTop (1 : ℝ)] with N hN h1
    have hpow_nn : 0 ≤ (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ (Nat.ceil C) :=
      pow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpow_nn, one_mul]
    calc (nofComplexity (exactlyNFun N) : ℝ)
        ≤ (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C := hN
      _ ≤ (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ (Nat.ceil C : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil C)
      _ = (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ (Nat.ceil C) := Real.rpow_natCast _ _
  · rintro ⟨k, hO⟩
    rcases hO.bound with ⟨M, hEv⟩
    refine ⟨(k : ℝ) + 1, by positivity, ?_⟩
    filter_upwards [hEv, tendsto_logb_two_logb_two_nat.eventually_ge_atTop (max M 1)] with N hN hge
    have h1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) := le_trans (le_max_right M 1) hge
    have hM : M ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) := le_trans (le_max_left M 1) hge
    have hpow_nn : 0 ≤ (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ k := pow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpow_nn] at hN
    calc (nofComplexity (exactlyNFun N) : ℝ)
        ≤ M * (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ k := hN
      _ ≤ Real.logb 2 (Real.logb 2 (N : ℝ)) * (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ k :=
          mul_le_mul_of_nonneg_right hM hpow_nn
      _ = (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ (k + 1) := by rw [pow_succ']
      _ = (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ ((k : ℝ) + 1) := by
          rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]

/-- The stronger poly-$\log\log N$ conjecture implies the sub-$\sqrt{\log N}$ conjecture. -/
theorem ExactlyNPolyLogLogConjecture.to_subSqrtLog (h : ExactlyNPolyLogLogConjecture) :
    ExactlyNSubSqrtLogConjecture := by
  rcases h with ⟨C, _, hEv⟩
  have hlog : Asymptotics.IsLittleO Filter.atTop
      (fun u : ℝ ↦ (Real.log u) ^ C) (fun u : ℝ ↦ u ^ (1 / 2 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop C (by norm_num)
  have hlogb : Asymptotics.IsLittleO Filter.atTop
      (fun u : ℝ ↦ (Real.logb 2 u) ^ C) (fun u : ℝ ↦ Real.sqrt u) := by
    refine (hlog.const_mul_left ((Real.log 2)⁻¹ ^ C)).congr' ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [Real.logb, div_eq_inv_mul,
        Real.mul_rpow (inv_nonneg.mpr hlog2_pos.le) (Real.log_nonneg hu)]
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u _
      exact (Real.sqrt_eq_rpow u).symm
  have hcomp := hlogb.comp_tendsto tendsto_logb_two_nat
  have hBigO : Asymptotics.IsBigO Filter.atTop
      (fun N : ℕ ↦ (nofComplexity (exactlyNFun N) : ℝ))
      (fun N : ℕ ↦ (Real.logb 2 (Real.logb 2 (N : ℝ))) ^ C) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hEv, tendsto_logb_two_logb_two_nat.eventually_ge_atTop (0 : ℝ)] with N hN h0
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg h0 C), one_mul]
    exact hN
  exact hBigO.trans_isLittleO hcomp

end OpenConjectures

end CommunicationComplexity
