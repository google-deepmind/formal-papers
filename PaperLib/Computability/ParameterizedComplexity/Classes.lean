module

public import Mathlib.Logic.Embedding.Basic
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
public import PaperLib.Computability.Complexity.SharpP
public import PaperLib.Computability.ParameterizedComplexity.Basic
public import PaperLib.Computability.ParameterizedComplexity.WHierarchy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Parameterized Complexity Classes: `coW[t]`, `para-K`, `XNP`, and `#W[t]`

Textbook parameterized decision and counting classes under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): complementary W-hierarchy (`coW`, `coWHard`, `coWComplete`,
`WComplete`, `WPComplete`), parameterized classical classes (`Para`, `ParaHard`, `ParaComplete`),
slicewise polynomial classes (`ComputableInXPTime`, `XP`, `XNP`) with `coW[t] ⊆ XP ⊆ XNP` and
`NP ⊆ XNP`, and parameterized counting classes (`SharpWCS`, `SharpWeightedCircuitSAT`,
`FPTParsimoniousReducible`, `FPTMetricReducible`, `SharpW`, `SharpWHard`, `SharpWComplete`,
`SharpWMetric`, `SharpWMetricHard`, `ParaSharpPHard`, `ParaSharpPComplete`) with polynomial upper
bounds and unconditional non-reducibility criteria.

## References

* J. Flum and M. Grohe, *Information and Computation* 187(2), 291–319, 2003; *SIAM J. Comput.*
  33(4), 892–922, 2004; *Parameterized Complexity Theory*, Springer, 2006.
* M. Cygan et al., *Parameterized Algorithms*, Springer, 2015.
* R. de Haan and S. Szeider, *JCSS* 87, 37–68, 2017.
-/

public section
namespace PaperLib.Complexity
open _root_.Computability PaperLib.Computability Turing
/-! ### Encodings and core parameterized complexity classes -/

/-- Binary natural-number embedding via `encodeBinaryNat`. -/
@[expose] def encNatBin : ℕ ↪ List Bool := ⟨encodeBinaryNat, encodeBinaryNat_injective⟩
private lemma encodeBoolGate_injective : Function.Injective encodeBoolGate := by
  intro g₁ g₂ h
  rcases g₁ with (_ | _) | i₁ | a₁ | ⟨a₁, b₁⟩ | ⟨a₁, b₁⟩ | gs₁ | gs₁ <;>
    rcases g₂ with (_ | _) | i₂ | a₂ | ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩ | gs₂ | gs₂ <;>
    simp only [encodeBoolGate_const_false, encodeBoolGate_const_true, encodeBoolGate_input,
      encodeBoolGate_not, encodeBoolGate_and2, encodeBoolGate_or2, encodeBoolGate_bigAnd,
      encodeBoolGate_bigOr, List.cons_append, List.nil_append, List.cons.injEq] at h
  all_goals try exact (by omega : False).elim
  · rfl
  · rfl
  · exact congrArg BoolGate.input h.2.1
  · exact congrArg BoolGate.not h.2.1
  · rcases h with ⟨_, rfl, rfl, _⟩; rfl
  · rcases h with ⟨_, rfl, rfl, _⟩; rfl
  · exact congrArg BoolGate.bigAnd h.2.2
  · exact congrArg BoolGate.bigOr h.2.2
/-- Self-delimiting natural-number code of a `BoolGate`. -/
@[expose] def encBoolGateNat (g : BoolGate) : ℕ :=
  evalBits (encodeBinaryNatList (encodeBoolGate g) ++ [true])
private lemma encodeBinaryNat_evalBits_append_true_local (w : List Bool) :
    encodeBinaryNat (evalBits (w ++ [true])) = w ++ [true] := by
  rw [← normBits_eq_encodeBinaryNat, normBits_def]; simp
/-- Binary embedding of a gate list via `encodeBinaryNatList`. -/
@[expose] def encGateList : List BoolGate ↪ List Bool where
  toFun gs := encodeBinaryNatList (gs.map encBoolGateNat)
  inj' _ _ h := List.map_injective_iff.mpr (fun g₁ g₂ hg ↦ by
    have h1 := congrArg encodeBinaryNat hg
    simp only [encBoolGateNat, encodeBinaryNat_evalBits_append_true_local] at h1
    exact encodeBoolGate_injective (encodeBinaryNatList_injective (List.append_inj_left' h1 rfl)))
    (encodeBinaryNatList_injective h)
/-- Textbook binary circuit encoding for `WCSInstance` with unary `numInputs`. -/
@[expose] def encWCSUnary : WCSInstance ↪ List Bool where
  toFun I := encPair encUnary (encPair encNatBin encGateList)
    (I.circuit.numInputs, I.weight, I.circuit.gates)
  inj' a b h := by
    have hp := (encPair encUnary (encPair encNatBin encGateList)).injective h
    rcases a with ⟨⟨n₁, g₁⟩, w₁⟩; rcases b with ⟨⟨n₂, g₂⟩, w₂⟩; simp_all
/-- Well-formed weft- and depth-bounded WCS instances. -/
abbrev WFBoundedWCS (t d : ℕ) : Type := {I : WCSBoundedInstance t d // I.val.circuit.IsWellFormed}
/-- Textbook circuit encoding for well-formed bounded `WFBoundedWCS t d`. -/
@[expose] def encWCSBoundedUnary (t d : ℕ) : WFBoundedWCS t d ↪ List Bool where
  toFun I := encWCSUnary I.val.val
  inj' _ _ h := Subtype.ext (Subtype.ext (encWCSUnary.injective h))
private lemma length_encPair_left_le {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (p : α × β) : (encA p.1).length ≤ (encPair encA encB p).length := by
  have hfm : ∀ w : List Bool, (w.flatMap fun b ↦ [true, b]).length = 2 * w.length := fun w ↦ by
    induction w with | nil => rfl | cons _ _ ih => simp [ih]; omega
  rw [encPair_apply, List.length_append, frameBits, List.length_append, hfm]; simp; omega
private lemma numInputs_le_length_encWCSUnary (I : WCSInstance) :
    I.circuit.numInputs ≤ (encWCSUnary I).length := by
  have h := length_encPair_left_le encUnary (encPair encNatBin encGateList)
    (I.circuit.numInputs, I.weight, I.circuit.gates)
  rw [encUnary_apply, List.length_replicate] at h; exact h
section CoreClasses
variable {α β : Type}
/-- The class `FPT` as a set of languages relative to `(enc, κ)`. -/
def FPT (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) := {A | InFPT enc κ A}
/-- The class `NP` as a set of languages relative to `enc`. -/
def NP (enc : α ↪ List Bool) : Set (Set α) := {A | InNP enc A}
/-- The class `#P` as a set of counting functions relative to `enc`. -/
def SharpP (enc : α ↪ List Bool) : Set (α → ℕ) := {f | InSharpP enc f}
/-- **Slicewise polynomial-time computability** (`XP`-time functions). -/
@[expose] def ComputableInXPTime (encA : α ↪ List Bool) (encB : β ↪ List Bool) (κ : α → ℕ)
    (f : α → β) : Prop :=
  ∃ F G : ℕ → ℕ,
    Nonempty (TM2ComputableInParamTime encA encB
      (fun a ↦ F (κ a) * ((encA a).length + 1) ^ G (κ a)) f)
/-- The parameterized decision class `XP`. -/
@[expose] def XP (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {A | ∃ d : α → Bool, (∀ a, a ∈ A ↔ d a = true) ∧ ComputableInXPTime enc encBool κ d}
/-- The `t`-th level `W[t]` of the Downey–Fellows hierarchy relative to `(enc, κ)`. -/
def W (t : ℕ) (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {A | ∃ d, FPTReducible enc (encWCSBoundedUnary t d) κ (fun I ↦ wcsBoundedParam I.val) A
    {I | I.val ∈ wcsLanguage t d}}
/-- The unbounded-weft class `W[P]` relative to `(enc, κ)`. -/
def WP (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {A | FPTReducible enc encWCSUnary κ wcsParam A
    {I | I.circuit.HasWeightSatisfyingAssignment I.weight}}
/-- Hardness for a parameterized complexity class `𝒞` under FPT reductions. -/
def FPTHard (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → (α → ℕ) → Set (Set α))
    (encB : β ↪ List Bool) (κB : β → ℕ) (B : Set β) : Prop :=
  ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (κA : α → ℕ) (A : Set α),
    A ∈ 𝒞 encA κA → FPTReducible encA encB κA κB A B
/-- Hardness for a classical complexity class `𝒞` under polynomial-time many-one reductions. -/
def PolyTimeHard (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α))
    (encB : β ↪ List Bool) (B : Set β) : Prop :=
  ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (A : Set α),
    A ∈ 𝒞 encA → PolyTimeManyOneReducible encA encB A B
/-- **`W[t]`-hardness**: every problem in `W[t]` fpt-reduces to `B`. -/
abbrev WHard (t : ℕ) (enc : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop := FPTHard (W t) enc κ B
/-- **`W[P]`-hardness**: every problem in `W[P]` fpt-reduces to `B`. -/
abbrev WPHard (enc : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop := FPTHard WP enc κ B
/-- **The complementary class `coW[t]`**: parameterized problems whose complement lies in `W[t]`. -/
def coW (t : ℕ) (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) := {A | Aᶜ ∈ W t enc κ}
/-- Complement membership characterization for `coW[t]`. -/
@[simp] theorem compl_mem_coW {t : ℕ} {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α} :
    Aᶜ ∈ coW t enc κ ↔ A ∈ W t enc κ := by simp [coW]
/-- **`coW[t]`-hardness**: every problem in `coW[t]` fpt-reduces to `B`. -/
abbrev coWHard (t : ℕ) (enc : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop :=
  FPTHard (coW t) enc κ B
/-- **`W[t]`-completeness**: membership in `W[t]` together with `W[t]`-hardness. -/
def WComplete (t : ℕ) (enc : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop :=
  B ∈ W t enc κ ∧ WHard t enc κ B
/-- **`coW[t]`-completeness**: membership in `coW[t]` together with `coW[t]`-hardness. -/
def coWComplete (t : ℕ) (enc : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop :=
  B ∈ coW t enc κ ∧ coWHard t enc κ B
/-- **`W[P]`-completeness**: membership in `W[P]` together with `W[P]`-hardness. -/
def WPComplete (enc : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop :=
  B ∈ WP enc κ ∧ WPHard enc κ B
/-- Membership characterization for `coW[t]`. -/
theorem mem_coW_iff {t : ℕ} {encA : α ↪ List Bool} {κA : α → ℕ} {A : Set α} :
    A ∈ coW t encA κA ↔ Aᶜ ∈ W t encA κA := Iff.rfl
end CoreClasses
/-! ### Uniform XP decision algorithm for `wcsLanguage` -/
private lemma iter_step_aux {α : Type*} {f : α → Option α} {a b c : α} {n : ℕ}
    (h1 : f a = some b) (h2 : ∃ s ≤ n, (flip bind f)^[s] (some b) = some c) :
    ∃ s ≤ n + 1, (flip bind f)^[s] (some a) = some c :=
  let ⟨s, hs, hev⟩ := h2
  ⟨s + 1, by omega, by rw [Function.iterate_succ_apply]; simpa [flip, h1] using hev⟩
private lemma iter_trans_aux {α : Type*} {f : α → Option α} {a b c : α} {n₁ n₂ : ℕ}
    (h1 : ∃ s ≤ n₁, (flip bind f)^[s] (some a) = some b)
    (h2 : ∃ s ≤ n₂, (flip bind f)^[s] (some b) = some c) :
    ∃ s ≤ n₁ + n₂, (flip bind f)^[s] (some a) = some c :=
  let ⟨s₁, hs₁, hev₁⟩ := h1; let ⟨s₂, hs₂, hev₂⟩ := h2
  ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩
private lemma cfg_ext_aux {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩
private def pow2Prog : Fin 4 → TM2.Stmt (fun _ : Fin 3 ↦ Unit) (Fin 4) (Option Unit)
  | 0 => .push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 1))
  | 1 => .pop 0 (fun _ o ↦ o) (.branch Option.isSome (.load (fun _ ↦ none) (.goto fun _ ↦ 2))
      (.load (fun _ ↦ none) .halt))
  | 2 => .pop 1 (fun _ o ↦ o) (.branch Option.isSome
      (.push 2 (fun _ ↦ ()) (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
  | 3 => .pop 2 (fun _ o ↦ o) (.branch Option.isSome
      (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
private def pow2Cfg (l : Option (Fin 4)) (s0 s1 s2 : List Unit) :
    TM2.Cfg (fun _ : Fin 3 ↦ Unit) (Fin 4) (Option Unit) :=
  ⟨l, none, fun | 0 => s0 | 1 => s1 | 2 => s2⟩
/-- Exponential unary-padding multi-stack Turing machine `n ↦ 2 ^ n` in `9 * 2 ^ n + 2` steps. -/
noncomputable def pow2UnaryTM :
    TM2ComputableInParamTime unaryUnit unaryUnit (fun n ↦ 9 * 2 ^ n + 2) (fun n ↦ 2 ^ n) := by
  have hp2 : ∀ s0 a b, ∃ s ≤ a + 1, (flip bind (TM2.step pow2Prog))^[s]
      (some (pow2Cfg (some 2) s0 (List.replicate a ()) (List.replicate b ()))) =
      some (pow2Cfg (some 3) s0 [] (List.replicate (2 * a + b) ())) := fun s0 a ↦ by
    induction a with
    | zero =>
      intro b
      have hs : TM2.step pow2Prog (pow2Cfg (some 2) s0 [] (List.replicate b ())) =
          some (pow2Cfg (some 3) s0 [] (List.replicate b ())) :=
        congrArg some (cfg_ext_aux rfl rfl fun k ↦ by
          fin_cases k <;> simp [pow2Prog, pow2Cfg, TM2.stepAux])
      exact iter_step_aux hs ⟨0, Nat.zero_le _, by simp⟩
    | succ a ih =>
      intro b
      have hs : TM2.step pow2Prog
          (pow2Cfg (some 2) s0 (List.replicate (a + 1) ()) (List.replicate b ())) =
          some (pow2Cfg (some 2) s0 (List.replicate a ()) (List.replicate (b + 2) ())) :=
        congrArg some (cfg_ext_aux rfl rfl fun k ↦ by
          fin_cases k <;> simp [pow2Prog, pow2Cfg, TM2.stepAux, List.replicate_succ])
      have hn := ih (b + 2); rw [show 2 * a + (b + 2) = 2 * (a + 1) + b by omega] at hn
      simpa only [show a + 1 + 1 = (a + 1) + 1 by omega] using iter_step_aux hs hn
  have hp3 : ∀ s0 a b, ∃ s ≤ a + 1, (flip bind (TM2.step pow2Prog))^[s]
      (some (pow2Cfg (some 3) s0 (List.replicate b ()) (List.replicate a ()))) =
      some (pow2Cfg (some 1) s0 (List.replicate (a + b) ()) []) := fun s0 a ↦ by
    induction a with
    | zero =>
      intro b
      have hs : TM2.step pow2Prog (pow2Cfg (some 3) s0 (List.replicate b ()) []) =
          some (pow2Cfg (some 1) s0 (List.replicate b ()) []) :=
        congrArg some (cfg_ext_aux rfl rfl fun k ↦ by
          fin_cases k <;> simp [pow2Prog, pow2Cfg, TM2.stepAux])
      exact iter_step_aux hs ⟨0, Nat.zero_le _, by simp⟩
    | succ a ih =>
      intro b
      have hs : TM2.step pow2Prog
          (pow2Cfg (some 3) s0 (List.replicate b ()) (List.replicate (a + 1) ())) =
          some (pow2Cfg (some 3) s0 (List.replicate (b + 1) ()) (List.replicate a ())) :=
        congrArg some (cfg_ext_aux rfl rfl fun k ↦ by
          fin_cases k <;> simp [pow2Prog, pow2Cfg, TM2.stepAux, List.replicate_succ])
      have hn := ih (b + 1); rw [show a + (b + 1) = (a + 1) + b by omega] at hn
      exact iter_step_aux hs hn
  have hloop : ∀ n m, ∃ s ≤ 6 * m * (2 ^ n - 1) + 3 * n + 1, (flip bind (TM2.step pow2Prog))^[s]
      (some (pow2Cfg (some 1) (List.replicate n ()) (List.replicate m ()) [])) =
      some (pow2Cfg none [] (List.replicate (m * 2 ^ n) ()) []) := fun n ↦ by
    induction n with
    | zero =>
      intro m
      have hs : TM2.step pow2Prog (pow2Cfg (some 1) [] (List.replicate m ()) []) =
          some (pow2Cfg none [] (List.replicate (m * 2 ^ 0) ()) []) :=
        congrArg some (cfg_ext_aux rfl rfl fun k ↦ by
          fin_cases k <;> simp [pow2Prog, pow2Cfg, TM2.stepAux])
      exact iter_step_aux hs ⟨0, Nat.zero_le _, rfl⟩
    | succ n ih =>
      intro m
      have hs1 : TM2.step pow2Prog
          (pow2Cfg (some 1) (List.replicate (n + 1) ()) (List.replicate m ()) []) =
          some (pow2Cfg (some 2) (List.replicate n ()) (List.replicate m ()) []) :=
        congrArg some (cfg_ext_aux rfl rfl fun k ↦ by
          fin_cases k <;> simp [pow2Prog, pow2Cfg, TM2.stepAux, List.replicate_succ])
      have h2 := hp2 (List.replicate n ()) m 0; simp only [add_zero] at h2
      have h3 := hp3 (List.replicate n ()) (2 * m) 0; simp only [add_zero] at h3
      have hr := ih (2 * m); rw [show 2 * m * 2 ^ n = m * 2 ^ (n + 1) by ring] at hr
      rcases iter_step_aux hs1 (iter_trans_aux h2 (iter_trans_aux h3 hr)) with ⟨s, hs, hev⟩
      refine ⟨s, hs.trans ?_, hev⟩
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow; have h2' : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
      have hm : 6 * (2 * m) * (2 ^ n - 1) + 6 * m = 6 * m * (2 ^ (n + 1) - 1) := by
        zify [h1, h2']; ring
      omega
  let tm₀ : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 1, Γ := fun _ ↦ Unit, Λ := Fin 4, main := 0,
      σ := Option Unit, initialState := none, m := pow2Prog }
  exact
    { tm := tm₀, inputAlphabet := Equiv.refl Unit, outputAlphabet := Equiv.refl Unit
      outputsFun := fun n ↦
        let h0 : TM2.step pow2Prog (pow2Cfg (some 0) (List.replicate n ()) [] []) =
            some (pow2Cfg (some 1) (List.replicate n ()) (List.replicate 1 ()) []) :=
          congrArg some (cfg_ext_aux rfl rfl fun k ↦ by fin_cases k <;> rfl)
        let hall := iter_step_aux h0 (by simpa only [mul_one, one_mul] using hloop n 1)
        { steps := Classical.choose hall
          steps_le_m := (Classical.choose_spec hall).1.trans (by
            have := Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
            have := Nat.one_le_two_pow (n := n); omega)
          evals_in_steps := by
            have hinit : initList tm₀ ((unaryUnit n).map (Equiv.refl Unit).invFun) =
                pow2Cfg (some 0) (List.replicate n ()) [] [] :=
              cfg_ext_aux rfl rfl fun k ↦ by
                fin_cases k <;> simp [initList, tm₀, pow2Cfg, unaryUnit_def]
            have hhalt : haltList tm₀ ((unaryUnit (2 ^ n)).map (Equiv.refl Unit).invFun) =
                pow2Cfg none [] (List.replicate (2 ^ n) ()) [] :=
              cfg_ext_aux rfl rfl fun k ↦ by
                fin_cases k <;> simp [haltList, tm₀, pow2Cfg, unaryUnit_def]
            rw [hinit, Option.map_some, hhalt]; exact (Classical.choose_spec hall).2 } }
private lemma poly_eval_le_const_pow (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ (∑ i ∈ p.support, p.coeff i) * (n + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum]
  calc ∑ i ∈ p.support, p.coeff i * n ^ i
      ≤ ∑ i ∈ p.support, p.coeff i * (n + 1) ^ p.natDegree :=
        Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ <|
          (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
            (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp i hi))
    _ = (∑ i ∈ p.support, p.coeff i) * (n + 1) ^ p.natDegree := by rw [← Finset.sum_mul]
private lemma two_pow_length_encodeBinaryNat_le (n : ℕ) :
    2 ^ (encodeBinaryNat n).length ≤ 2 * (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 := length_encodeBinaryNat_le_of_lt_two_pow 0 0 (by decide)
    rw [Nat.eq_zero_of_le_zero h0]; decide
  · have hlen := length_encodeBinaryNat_le_of_lt_two_pow n (Nat.log 2 n + 1)
      (Nat.lt_pow_succ_log_self (by omega) n)
    have hpow := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hlen
    have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)
    rw [Nat.pow_succ, Nat.mul_comm] at hpow; omega
private lemma computableInPolyTime_unary_to_binNat :
    ComputableInPolyTime unaryUnit encodeBinaryNat id := by
  have heval : ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat evalBits :=
    computableInPolyTime_of_raw computableInPolyTime_normBits normBits_eq_encodeBinaryNat
  let step : (ℕ × ℕ) × List Bool → List Bool := fun p ↦ encodeBinaryNat (evalBits p.2 + 1)
  have hinv : ∀ n k, iterUnary step (fun _ ↦ encodeBinaryNat 0) n k = encodeBinaryNat k := by
    intro n k; induction k with
    | zero => rw [iterUnary_def]
    | succ k ih => rw [iterUnary_succ, ih]; simp [step, evalBits_encodeBinaryNat]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    ((((computableInPolyTime_snd _ _).comp heval).prodMk
      (computableInPolyTime_const _ encodeBinaryNat 1)).comp
      computableInPolyTime_add_binNat).comp computableInPolyTime_encodeBinaryNat_raw
  have hiter := (computableInPolyTime_id unaryUnit).iterate_unary
    (computableInPolyTime_const unaryUnit (id : List Bool → List Bool) (encodeBinaryNat 0))
    hstep (Polynomial.X + Polynomial.C 1) fun x j hj ↦ by
      rw [hinv x j, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        unaryUnit_def, List.length_replicate]
      exact (length_encodeBinaryNat_le_of_lt_two_pow j (j + 1)
        (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self j)))).trans
        (Nat.add_le_add_right hj 1)
  exact computableInPolyTime_of_raw hiter fun n ↦ hinv n n
private def decodeGateCode (code : ℕ) : List ℕ :=
  decodeBinaryNatList (encodeBinaryNat code).reverse.tail.reverse
private lemma decodeGateCode_encBoolGateNat (g : BoolGate) :
    decodeGateCode (encBoolGateNat g) = encodeBoolGate g := by
  simp [decodeGateCode, encBoolGateNat, encodeBinaryNat_evalBits_append_true_local,
    decodeBinaryNatList_encodeBinaryNatList]
private def baseDigit (n idx j : ℕ) : ℕ := ((· / n)^[j] idx) % n
private def idxAssignBit (n k idx v : ℕ) : Bool :=
  0 < ((List.range k).filter fun j ↦ decide (baseDigit n idx j = v)).length
private def idxAssign (n k idx : ℕ) : Fin n → Bool := fun v ↦ idxAssignBit n k idx v.val
private lemma baseDigit_sum_repr {n : ℕ} (hn : 0 < n) :
    ∀ (k : ℕ) (v : Fin k → ℕ), (∀ j, v j < n) →
      let idx := ∑ j : Fin k, v j * n ^ j.val
      idx < n ^ k ∧ ∀ j : Fin k, baseDigit n idx j.val = v j := by
  intro k; induction k with
  | zero => intro _ _; exact ⟨by simp, fun j ↦ Fin.elim0 j⟩
  | succ k ih =>
    intro v hv; let v' : Fin k → ℕ := fun j ↦ v j.succ
    obtain ⟨hbd, hdig⟩ := ih v' fun j ↦ hv j.succ
    have hsplit : (∑ j : Fin (k + 1), v j * n ^ j.val) =
        v 0 + n * ∑ j : Fin k, v' j * n ^ j.val := by
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by simp only [Fin.val_succ, v', pow_succ']; ring
    refine ⟨?_, fun j ↦ ?_⟩
    · rw [hsplit, pow_succ']; have := hv 0
      have h1 : 1 ≤ n ^ k := Nat.one_le_pow k n hn
      have hle : ∑ j : Fin k, v' j * n ^ j.val ≤ n ^ k - 1 := by omega
      have hmul := Nat.mul_le_mul_left n hle
      have hring : n + n * (n ^ k - 1) = n * n ^ k := by zify [h1]; ring
      omega
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [baseDigit, Fin.val_zero, Function.iterate_zero, id_eq, hsplit,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hv 0)]
      · simp only [baseDigit, Fin.val_succ, Function.iterate_succ_apply]
        have hdiv : (v 0 + n * ∑ j : Fin k, v' j * n ^ j.val) / n =
            ∑ j : Fin k, v' j * n ^ j.val := by
          rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (hv 0), Nat.zero_add]
        rw [hsplit, hdiv]; exact hdig j'
private def evalGateDs (n k idx : ℕ) (vals : List Bool) (ds : List ℕ) : Bool :=
  let tag := ds.getD 0 0
  let lookup (g : ℕ) : Bool :=
    0 < ((List.range vals.length).filter fun r ↦ decide (r = g) && vals.getD r false).length
  let lookupNot (g : ℕ) : Bool :=
    0 < ((List.range vals.length).filter fun r ↦ decide (r = g) && !(vals.getD r false)).length
  if tag = 0 then false
  else if tag = 1 then true
  else if tag = 2 then
    0 < ((List.range n).filter fun v ↦ decide (v = ds.getD 1 0) && idxAssignBit n k idx v).length
  else if tag = 3 then lookupNot (ds.getD 1 0)
  else if tag = 4 then lookup (ds.getD 1 0) && lookup (ds.getD 2 0)
  else if tag = 5 then lookup (ds.getD 1 0) || lookup (ds.getD 2 0)
  else if tag = 6 then
    decide (((List.range ds.length).filter fun r ↦ 2 ≤ r && !lookup (ds.getD r 0)).length = 0)
  else if tag = 7 then
    0 < ((List.range ds.length).filter fun r ↦ 2 ≤ r && lookup (ds.getD r 0)).length
  else false
private lemma evalGateDs_eq (C : BoolCircuit) (k idx m : ℕ) (vals : List Bool)
    (hlen : vals.length = m)
    (hvals : ∀ i < m, vals.getD i false = C.evalGate (idxAssign C.numInputs k idx) i)
    (hm : m < C.gates.length) :
    evalGateDs C.numInputs k idx vals (encodeBoolGate (C.gates[m]'hm)) =
      C.evalGate (idxAssign C.numInputs k idx) m := by
  have hlook (b : Bool) (g' : ℕ) :
      decide (0 < ((List.range vals.length).filter fun r ↦
        decide (r = g') && (if b then vals.getD r false else !(vals.getD r false))).length) =
      if g' < m then (if b then C.evalGate (idxAssign C.numInputs k idx) g'
        else !(C.evalGate (idxAssign C.numInputs k idx) g')) else false := by
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq, List.length_pos_iff_exists_mem, List.mem_filter, List.mem_range,
      Bool.and_eq_true, hlen]
    constructor
    · rintro ⟨r, hrm, rfl, hv⟩
      simp only [hrm, ↓reduceIte]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hv ⊢ <;>
        rwa [← hvals r hrm]
    · intro h
      by_cases hgm : g' < m
      · simp only [hgm, ↓reduceIte] at h
        exact ⟨g', hgm, rfl, by
          cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at h ⊢ <;> rwa [hvals g' hgm]⟩
      · simp only [hgm, ↓reduceIte] at h
        exact (Bool.false_ne_true h).elim
  have hL (g' : ℕ) : decide (0 < ((List.range vals.length).filter fun r ↦
      decide (r = g') && vals.getD r false).length) =
      if g' < m then C.evalGate (idxAssign C.numInputs k idx) g' else false := by
    simpa using hlook true g'
  have hLN (g' : ℕ) : decide (0 < ((List.range vals.length).filter fun r ↦
      decide (r = g') && !(vals.getD r false)).length) =
      if g' < m then !(C.evalGate (idxAssign C.numInputs k idx) g') else false := by
    simpa using hlook false g'
  rw [BoolCircuit.evalGate_def, List.getElem?_eq_getElem hm]
  cases C.gates[m]'hm with
  | const b => cases b <;> simp [evalGateDs]
  | input i =>
    simp only [evalGateDs, encodeBoolGate_input, List.getD_cons_zero, List.getD_cons_succ,
      Nat.reduceEqDiff, ↓reduceIte]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_pos_iff_exists_mem]; constructor
    · rintro ⟨v, hv⟩
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hv
      rcases hv with ⟨hv1, rfl, hv2⟩; simp [hv1, idxAssign, hv2]
    · intro h; by_cases hi : i < C.numInputs
      · simp only [hi, ↓reduceDIte] at h
        exact ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simpa [idxAssign] using h⟩⟩
      · simp [hi] at h
  | not g' =>
    simp only [evalGateDs, encodeBoolGate_not, List.getD_cons_zero, List.getD_cons_succ,
      Nat.reduceEqDiff, ↓reduceIte]
    simpa [dite_eq_ite] using hLN g'
  | and2 g₁ g₂ =>
    simp only [evalGateDs, encodeBoolGate_and2, List.getD_cons_zero, List.getD_cons_succ,
      Nat.reduceEqDiff, ↓reduceIte]
    change (decide _ && decide _) = _; rw [hL, hL]; simp
  | or2 g₁ g₂ =>
    simp only [evalGateDs, encodeBoolGate_or2, List.getD_cons_zero, List.getD_cons_succ,
      Nat.reduceEqDiff, ↓reduceIte]
    change (decide _ || decide _) = _; rw [hL, hL]; simp
  | bigAnd gs =>
    have hget_gs : ∀ j (hj : j < gs.length), (6 :: gs.length :: gs).getD (j + 2) 0 = gs[j]'hj := by
      intro j hj; simp [List.getD_eq_getElem?_getD, hj]
    simp only [evalGateDs, encodeBoolGate_bigAnd, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.length_cons, Nat.reduceEqDiff, ↓reduceIte]
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.all_eq_true,
      List.mem_range, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_and,
      not_not]
    constructor
    · intro h g' hg'; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg'
      have h1 := h (j + 2) (by omega) (by omega); rw [hget_gs j hj] at h1
      have h2 := hL (gs[j]'hj); rw [Bool.eq_iff_iff, decide_eq_true_eq] at h2
      simpa [dite_eq_ite] using h2.mp h1
    · intro h r hr hr2; rcases r with _ | _ | r'; · omega
      · omega
      · have hj : r' < gs.length := by omega
        rw [hget_gs r' hj]
        have h2 := hL (gs[r']'hj); rw [Bool.eq_iff_iff, decide_eq_true_eq] at h2
        exact h2.mpr (by simpa [dite_eq_ite] using h _ (List.getElem_mem hj))
  | bigOr gs =>
    have hget_gs : ∀ j (hj : j < gs.length), (7 :: gs.length :: gs).getD (j + 2) 0 = gs[j]'hj := by
      intro j hj; simp [List.getD_eq_getElem?_getD, hj]
    simp only [evalGateDs, encodeBoolGate_bigOr, List.cons_append, List.nil_append,
      List.getD_cons_zero, List.length_cons, Nat.reduceEqDiff, ↓reduceIte]
    refine Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_eq, List.length_pos_iff_exists_mem, List.any_eq_true]
    constructor
    · rintro ⟨r, hr⟩
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hr
      rcases hr with ⟨hr1, hr2, hv⟩; rcases r with _ | _ | r'; · omega
      · omega
      · have hj : r' < gs.length := by omega
        rw [hget_gs r' hj] at hv
        have h2 := hL (gs[r']'hj); rw [Bool.eq_iff_iff, decide_eq_true_eq] at h2
        exact ⟨gs[r']'hj, List.getElem_mem hj, by simpa [dite_eq_ite] using h2.mp hv⟩
    · rintro ⟨g', hg', hv⟩; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg'
      refine ⟨j + 2, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      rw [hget_gs j hj]
      have h2 := hL (gs[j]'hj); rw [Bool.eq_iff_iff, decide_eq_true_eq] at h2
      exact h2.mpr (by simpa [dite_eq_ite] using hv)
private def evalCircuitCodes' (n k idx : ℕ) (codes : List ℕ) : Bool :=
  let step : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    q.2 ++ [evalGateDs q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2
      (decodeGateCode (q.1.1.2.getD q.1.2 0))]
  (iterUnary step (fun _ ↦ []) (((n, k), idx), codes) codes.length).getD (codes.length - 1) false
private lemma evalCircuitCodes'_eq (C : BoolCircuit) (k idx : ℕ) :
    evalCircuitCodes' C.numInputs k idx (C.gates.map encBoolGateNat) =
      C.eval (idxAssign C.numInputs k idx) := by
  let codes := C.gates.map encBoolGateNat
  let step : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    q.2 ++ [evalGateDs q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2
      (decodeGateCode (q.1.1.2.getD q.1.2 0))]
  have hinv : ∀ j ≤ C.gates.length,
      let vals := iterUnary step (fun _ ↦ []) (((C.numInputs, k), idx), codes) j
      vals.length = j ∧
        ∀ i < j, vals.getD i false = C.evalGate (idxAssign C.numInputs k idx) i := by
    intro j hj; induction j with
    | zero => exact ⟨by simp [iterUnary_zero], fun i hi ↦ by omega⟩
    | succ j ih =>
      obtain ⟨hlen, hvals⟩ := ih (by omega)
      rw [iterUnary_succ]; dsimp only [step]
      have hget : codes.getD j 0 = encBoolGateNat (C.gates[j]'hj) := by
        rw [List.getD_eq_getElem _ _ (by simp [codes]; omega), List.getElem_map]
      have hnew : evalGateDs C.numInputs k idx
            (iterUnary step (fun _ ↦ []) (((C.numInputs, k), idx), codes) j)
            (decodeGateCode (codes.getD j 0)) = C.evalGate (idxAssign C.numInputs k idx) j := by
        rw [hget, decodeGateCode_encBoolGateNat]
        exact evalGateDs_eq C k idx j _ hlen hvals hj
      let prev := iterUnary step (fun _ ↦ []) (((C.numInputs, k), idx), codes) j
      refine ⟨by rw [List.length_append, hlen, List.length_singleton], fun i hi ↦ ?_⟩
      by_cases hij : i < j
      · have hlt : i < prev.length := by rw [hlen]; exact hij
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
          ← List.getD_eq_getElem?_getD]; exact hvals i hij
      · obtain rfl : i = j := by omega
        have hle : prev.length ≤ i := by rw [hlen]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, hlen, Nat.sub_self]
        exact hnew
  unfold evalCircuitCodes'; dsimp only [codes]; rw [List.length_map, BoolCircuit.eval_apply]
  rcases Nat.eq_zero_or_pos C.gates.length with h0 | hpos
  · have hnil : C.gates = [] := List.eq_nil_of_length_eq_zero h0
    rw [hnil, List.map_nil, List.length_nil, iterUnary_zero, List.getD_nil]
    exact (BoolCircuit.evalGate_of_none _ _ (by simp [hnil])).symm
  · exact (hinv C.gates.length le_rfl).2 (C.gates.length - 1) (by omega)
private def checkWCSWithBound (I : WCSInstance) (N : ℕ) : Bool :=
  let n := I.circuit.numInputs
  let k := min I.weight n
  let codes := I.circuit.gates.map encBoolGateNat
  if !decide (I.weight ≤ n) then false
  else if k = 0 then evalCircuitCodes' n 0 0 codes
  else
    0 < ((List.range N).filter fun idx ↦
      decide (((List.range n).filter fun v ↦ idxAssignBit n k idx v).length = k) &&
        evalCircuitCodes' n k idx codes).length
private lemma checkWCSWithBound_eq_true_iff (I : WCSInstance) (hwf : I.circuit.IsWellFormed)
    (N : ℕ) (hN : I.weight ≤ I.circuit.numInputs → I.circuit.numInputs ^ I.weight ≤ N) :
    checkWCSWithBound I N = true ↔ I.circuit.HasWeightSatisfyingAssignment I.weight := by
  set n := I.circuit.numInputs; set k := I.weight
  have hwt_card (x : Fin n → Bool) :
      ((List.range n).filter fun v ↦ if h : v < n then x ⟨v, h⟩ else false).length =
        (Finset.univ.filter fun i : Fin n ↦ x i = true).card := by
    have h1 : (Finset.univ.filter fun i : Fin n ↦ x i = true).card =
        ((List.finRange n).filter fun i : Fin n ↦ x i).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
      congr 1; ext i; simp
    rw [h1, show List.range n = (List.finRange n).map Fin.val from
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.filter_map, List.length_map]
    congr 1; exact List.filter_congr fun i _ ↦ by simp [i.isLt]
  unfold checkWCSWithBound; dsimp only
  rw [BoolCircuit.hasWeightSatisfyingAssignment_iff]
  by_cases hkn : k ≤ n
  · have hmin : min k n = k := min_eq_left hkn
    change (if !decide (k ≤ n) then false else if min k n = 0 then _ else _) = true ↔ _
    simp only [hkn, hmin, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte, evalCircuitCodes'_eq I.circuit 0 0]
      refine ⟨fun hev ↦ ⟨hwf, idxAssign n 0 0, by simp [idxAssign, idxAssignBit], hev⟩,
        fun ⟨_, x, hxw, hev⟩ ↦ ?_⟩
      have hx0 : x = idxAssign n 0 0 := funext fun i ↦ by
        have hemp : Finset.univ.filter (fun j : Fin n ↦ x j = true) = ∅ :=
          Finset.card_eq_zero.mp hxw
        have hni : x i ≠ true := fun ht ↦
          Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
        change x i = false; cases hx : x i <;> simp_all
      exact hx0 ▸ hev
    · simp only [hk0, ↓reduceIte, decide_eq_true_eq, List.length_pos_iff_exists_mem,
        List.mem_filter, List.mem_range, Bool.and_eq_true]
      constructor
      · rintro ⟨idx, _, hcard, hev⟩
        rw [hmin, evalCircuitCodes'_eq I.circuit k idx] at hev
        refine ⟨hwf, idxAssign n k idx, ?_, hev⟩
        rw [← hwt_card (idxAssign n k idx)]
        rw [hmin] at hcard; convert hcard using 2
        exact List.filter_congr fun v hv ↦ by
          dsimp only [idxAssign]; split_ifs with h
          · rfl
          · exact (h (List.mem_range.mp hv)).elim
      · rintro ⟨_, x, hxw, hev⟩
        let S := Finset.univ.filter fun i : Fin n ↦ x i = true
        let e : Fin k ≃ S := (S.equivFinOfCardEq hxw).symm
        obtain ⟨hidx_lt, hdig⟩ := baseDigit_sum_repr (by omega) k (fun j ↦ (e j).val.val)
          fun j ↦ (e j).val.isLt
        let idx := ∑ j : Fin k, (e j).val.val * n ^ j.val
        have hassign : idxAssign n k idx = x := funext fun i ↦ Bool.eq_iff_iff.mpr <| by
          simp only [idxAssign, idxAssignBit, decide_eq_true_eq, List.length_pos_iff_exists_mem,
            List.mem_filter, List.mem_range]; constructor
          · rintro ⟨j, hj, hdj⟩
            have hj' := hdig ⟨j, hj⟩; rw [hdj] at hj'
            rw [show i = (e ⟨j, hj⟩).val from Fin.ext hj']
            exact (Finset.mem_filter.mp (e ⟨j, hj⟩).property).2
          · intro hxi
            have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi⟩
            refine ⟨(e.symm ⟨i, hiS⟩).val, (e.symm ⟨i, hiS⟩).isLt, ?_⟩
            have h1 := hdig (e.symm ⟨i, hiS⟩)
            have h2 : e (e.symm ⟨i, hiS⟩) = ⟨i, hiS⟩ := e.apply_symm_apply _
            rw [h2] at h1; exact h1
        refine ⟨idx, hidx_lt.trans_le (hN hkn), ?_, ?_⟩
        · rw [hmin]
          refine Eq.trans (congrArg List.length (List.filter_congr fun v hv ↦ ?_))
            (by rw [hwt_card, hassign, hxw] :
              ((List.range n).filter fun v ↦
                if h : v < n then idxAssign n k idx ⟨v, h⟩ else false).length = k)
          dsimp only [idxAssign]; split_ifs with h
          · rfl
          · exact (h (List.mem_range.mp hv)).elim
        · rw [hmin, evalCircuitCodes'_eq I.circuit k idx, hassign]; exact hev
  · change (if !decide (k ≤ n) then false else _) = true ↔ _
    simp only [hkn, decide_false, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨_, x, hxw, _⟩
    have hle := Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ x i = true)
    rw [Fintype.card_fin] at hle
    exact hkn (hxw.symm.trans_le hle)
private lemma polyTime_decodeGateCode :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNatList decodeGateCode :=
  computableInPolyTime_encodeBinaryNat_raw.comp <| computableInPolyTime_list_reverse.comp <|
    computableInPolyTime_list_tail.comp <| computableInPolyTime_list_reverse.comp
      computableInPolyTime_decodeBinaryNatList
private lemma polyTime_baseDigit :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit) unaryUnit
      (fun p : (ℕ × ℕ) × ℕ ↦ baseDigit p.1.1 p.1.2 p.2) := by
  let e0 := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  have hp0 := computableInPolyTime_fst (encodeProdList unaryUnit unaryUnit) unaryUnit
  have hn := hp0.comp (computableInPolyTime_fst unaryUnit unaryUnit)
  have hidx := hp0.comp (computableInPolyTime_snd unaryUnit unaryUnit)
  have hj := computableInPolyTime_snd (encodeProdList unaryUnit unaryUnit) unaryUnit
  have hU2B : ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun m ↦ List.replicate m true) :=
    (computableInPolyTime_map (fun _ : Unit ↦ true)).reencode fun m ↦ by
      rw [unaryUnit_def, List.map_replicate]; rfl
  let step : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ List.replicate (q.2.length / q.1.1.1.1) true
  have hinv : ∀ (p : (ℕ × ℕ) × ℕ) (r : ℕ),
      iterUnary step ((fun m ↦ List.replicate m true) ∘ Prod.snd ∘ Prod.fst) p r =
        List.replicate ((· / p.1.1)^[r] p.1.2) true := fun p r ↦ by
    induction r with
    | zero => simp [iterUnary_zero]
    | succ r ih => rw [iterUnary_succ, ih]; simp [step, Function.iterate_succ_apply']
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList e0 unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    (polyTime_div ((computableInPolyTime_snd _ _).comp (computableInPolyTime_length _))
      (((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp hn)).comp hU2B
  have hiter := hj.iterate_unary (hidx.comp hU2B) hstep Polynomial.X fun p r _ ↦ by
    rw [hinv p r, List.length_replicate, Polynomial.eval_X]
    have hdiv_le : ∀ t a, ((· / p.1.1)^[t] a) ≤ a := fun t a ↦ by
      induction t generalizing a with
      | zero => exact le_rfl
      | succ t ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (Nat.div_le_self _ _)
    have h1 : p.1.2 ≤ (encodeProdList unaryUnit unaryUnit p.1).length := by
      have := (by simp [encodeProdList_def] :
        (unaryUnit p.1.2).length ≤ (encodeProdList unaryUnit unaryUnit p.1).length)
      rw [unaryUnit_def, List.length_replicate] at this; exact this
    have h2 : (encodeProdList unaryUnit unaryUnit p.1).length ≤ (e0 p).length := by
      simp [e0, encodeProdList_def]
    exact (hdiv_le r p.1.2).trans (h1.trans h2)
  exact (((hiter.comp (computableInPolyTime_length _)).prodMk hn).comp
    computableInPolyTime_mod_unary).of_eq fun p ↦ by
      simp only [Function.comp_apply, id_eq, hinv, List.length_replicate, baseDigit]
private lemma polyTime_idxAssignBit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit) unaryUnit)
      encodeBool (fun p : ((ℕ × ℕ) × ℕ) × ℕ ↦ idxAssignBit p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let e0 := encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit) unaryUnit
  have hx := computableInPolyTime_fst e0 unaryUnit
  have hj := computableInPolyTime_snd e0 unaryUnit
  have h1 := computableInPolyTime_fst
    (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit) unaryUnit
  have h2 := computableInPolyTime_fst (encodeProdList unaryUnit unaryUnit) unaryUnit
  have hn := (hx.comp h1).comp (h2.comp (computableInPolyTime_fst unaryUnit unaryUnit))
  have hk := h1.comp (h2.comp (computableInPolyTime_snd unaryUnit unaryUnit))
  have hidx := (hx.comp h1).comp (computableInPolyTime_snd _ unaryUnit)
  have hv := hx.comp (computableInPolyTime_snd _ unaryUnit)
  exact (polyTime_lt (computableInPolyTime_const e0 unaryUnit 0)
    (hk.count_lt (polyTime_eq (((hn.prodMk hidx).prodMk hj).comp polyTime_baseDigit) hv))).of_eq
      fun _ ↦ rfl
private lemma polyTime_evalGateDs :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit)
          (id : List Bool → List Bool))
        encodeBinaryNatList)
      encodeBool
      (fun p : (((ℕ × ℕ) × ℕ) × List Bool) × List ℕ ↦
        evalGateDs p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  let eA := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  let eB := encodeProdList eA (id : List Bool → List Bool)
  let e0 := encodeProdList eB encodeBinaryNatList
  have hB := computableInPolyTime_fst eB encodeBinaryNatList
  have hA := hB.comp (computableInPolyTime_fst eA (id : List Bool → List Bool))
  have hvals := hB.comp (computableInPolyTime_snd eA (id : List Bool → List Bool))
  have hds := computableInPolyTime_snd eB encodeBinaryNatList
  have hn := hA.comp ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _))
  have htag := (hds.prodMk (computableInPolyTime_const e0 unaryUnit 0)).comp
    computableInPolyTime_getD_binNatList
  have ha1 := (hds.prodMk (computableInPolyTime_const e0 unaryUnit 1)).comp
    computableInPolyTime_getD_binNatList
  have ha2 := (hds.prodMk (computableInPolyTime_const e0 unaryUnit 2)).comp
    computableInPolyTime_getD_binNatList
  have hlookup : ∀ {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fv : α → List Bool} {fg : α → ℕ}
      (neg : Bool),
      ComputableInPolyTime ea (id : List Bool → List Bool) fv →
      ComputableInPolyTime ea encodeBinaryNat fg →
      ComputableInPolyTime ea encodeBool (fun x ↦
        0 < ((List.range (fv x).length).filter fun r ↦
          decide (r = fg x) &&
            (if neg then !((fv x).getD r false) else (fv x).getD r false)).length) :=
    fun {α αΓ} _ {ea} _ _ neg hfv hfg ↦ by
      have hx := computableInPolyTime_fst ea unaryUnit
      have hr := computableInPolyTime_snd ea unaryUnit
      have heq := ((hr.comp computableInPolyTime_unary_to_binNat).prodMk (hx.comp hfg)).comp
        computableInPolyTime_eq_binNat
      have hbit := polyTime_list_getD (hx.comp hfv) hr
      cases neg
      · exact (polyTime_lt (computableInPolyTime_const ea unaryUnit 0)
          ((hfv.comp (computableInPolyTime_length _)).count_lt (heq.and hbit))).of_eq fun _ ↦ rfl
      · exact (polyTime_lt (computableInPolyTime_const ea unaryUnit 0)
          ((hfv.comp (computableInPolyTime_length _)).count_lt (heq.and hbit.not))).of_eq
            fun _ ↦ rfl
  have hL1 := hlookup false hvals ha1; have hL2 := hlookup false hvals ha2
  have hLN1 := hlookup true hvals ha1
  have hInput : ComputableInPolyTime e0 encodeBool (fun p ↦
      0 < ((List.range p.1.1.1.1).filter fun v ↦
        decide (v = p.2.getD 1 0) && idxAssignBit p.1.1.1.1 p.1.1.1.2 p.1.1.2 v).length) := by
    have hx := computableInPolyTime_fst e0 unaryUnit
    have hv := computableInPolyTime_snd e0 unaryUnit
    have heq := ((hv.comp computableInPolyTime_unary_to_binNat).prodMk (hx.comp ha1)).comp
      computableInPolyTime_eq_binNat
    exact (polyTime_lt (computableInPolyTime_const e0 unaryUnit 0)
      (hn.count_lt (heq.and (((hx.comp hA).prodMk hv).comp polyTime_idxAssignBit)))).of_eq
      fun _ ↦ rfl
  have hBig (wantZero : Bool) : ComputableInPolyTime e0 encodeBool (fun p ↦
      let cnt := ((List.range p.2.length).filter fun r ↦
        2 ≤ r && (if wantZero then !(0 < ((List.range p.1.2.length).filter fun q ↦
          decide (q = p.2.getD r 0) && p.1.2.getD q false).length)
        else (0 < ((List.range p.1.2.length).filter fun q ↦
          decide (q = p.2.getD r 0) && p.1.2.getD q false).length))).length
      if wantZero then decide (cnt = 0) else decide (0 < cnt)) := by
    let e1 := encodeProdList e0 unaryUnit
    have hx := computableInPolyTime_fst e0 unaryUnit
    have hr := computableInPolyTime_snd e0 unaryUnit
    have hge2 := polyTime_le (computableInPolyTime_const e1 unaryUnit 2) hr
    have hlook := hlookup false (hx.comp hvals)
      (((hx.comp hds).prodMk hr).comp computableInPolyTime_getD_binNatList)
    have hlen := hds.comp computableInPolyTime_length_binNatList
    cases wantZero
    · exact (polyTime_lt (computableInPolyTime_const e0 unaryUnit 0)
        (hlen.count_lt (hge2.and hlook))).of_eq fun _ ↦ rfl
    · exact (polyTime_eq (hlen.count_lt (hge2.and hlook.not))
        (computableInPolyTime_const e0 unaryUnit 0)).of_eq fun _ ↦ rfl
  have htEq (c : ℕ) := (htag.prodMk (computableInPolyTime_const e0 encodeBinaryNat c)).comp
    computableInPolyTime_eq_binNat
  exact (ComputableInPolyTime.ite (htEq 0) (computableInPolyTime_const e0 encodeBool false) <|
    ComputableInPolyTime.ite (htEq 1) (computableInPolyTime_const e0 encodeBool true) <|
    ComputableInPolyTime.ite (htEq 2) hInput <|
    ComputableInPolyTime.ite (htEq 3) hLN1 <|
    ComputableInPolyTime.ite (htEq 4) (hL1.and hL2) <|
    ComputableInPolyTime.ite (htEq 5) (hL1.or hL2) <|
    ComputableInPolyTime.ite (htEq 6) (hBig true) <|
    ComputableInPolyTime.ite (htEq 7) (hBig false)
      (computableInPolyTime_const e0 encodeBool false)).of_eq fun p ↦ by
        rcases hp : p.2.getD 0 0 with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [evalGateDs]
private lemma polyTime_evalCircuitCodes' :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit)
        encodeBinaryNatList)
      encodeBool
      (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ evalCircuitCodes' p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let eA := encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit
  let e0 := encodeProdList eA encodeBinaryNatList
  have hcodes := computableInPolyTime_snd eA encodeBinaryNatList
  have hm := hcodes.comp computableInPolyTime_length_binNatList
  let step : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List Bool → List Bool := fun q ↦
    q.2 ++ [evalGateDs q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2
      (decodeGateCode (q.1.1.2.getD q.1.2 0))]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList e0 unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    have hfst := computableInPolyTime_fst (encodeProdList e0 unaryUnit)
      (id : List Bool → List Bool)
    have hvals := computableInPolyTime_snd (encodeProdList e0 unaryUnit)
      (id : List Bool → List Bool)
    have hp := hfst.comp (computableInPolyTime_fst e0 unaryUnit)
    have hj := hfst.comp (computableInPolyTime_snd e0 unaryUnit)
    have hbit := (((hp.comp (computableInPolyTime_fst _ _)).prodMk hvals).prodMk
      ((((hp.comp hcodes).prodMk hj).comp computableInPolyTime_getD_binNatList).comp
        polyTime_decodeGateCode)).comp polyTime_evalGateDs
    exact polyTime_list_append hvals (hbit.comp computableInPolyTime_list_encodeBool_to_list)
  have hlen_iter : ∀ p j, (iterUnary step (fun _ ↦ []) p j).length = j := fun p j ↦ by
    induction j with
    | zero => simp [iterUnary_zero]
    | succ j ih => rw [iterUnary_succ]; dsimp only [step]; rw [List.length_append, ih]; rfl
  have hiter := hm.iterate_unary (computableInPolyTime_const e0 (id : List Bool → List Bool) [])
    hstep Polynomial.X fun p j hj ↦ by
      rw [hlen_iter, Polynomial.eval_X]
      have hrc : p.2.length ≤ (encodeBinaryNatList p.2).length := by
        rw [← rawDelimCount_encodeBinaryNatList_length p.2, rawDelimCount_def]
        exact (List.length_filter_le _ _).trans
          (by rw [List.length_range]; exact Nat.div_le_self _ _)
      have hle : (encodeBinaryNatList p.2).length ≤ (e0 p).length := by
        simp [e0, encodeProdList_def]
      exact hj.trans (hrc.trans hle)
  exact (polyTime_list_getD hiter
    (polyTime_sub hm (computableInPolyTime_const e0 unaryUnit 1))).of_eq fun _ ↦ rfl
private lemma polyTime_wcs_projections :
    ComputableInPolyTime encWCSUnary unaryUnit (fun I : WCSInstance ↦ I.circuit.numInputs) ∧
    ComputableInPolyTime encWCSUnary encodeBinaryNat (fun I : WCSInstance ↦ I.weight) ∧
    ComputableInPolyTime encWCSUnary encodeBinaryNatList
      (fun I : WCSInstance ↦ I.circuit.gates.map encBoolGateNat) ∧
    ComputableInPolyTime encWCSUnary unaryUnit
      (fun I : WCSInstance ↦ min I.weight I.circuit.numInputs) := by
  have hP1 : HasCslibEncoding (encodeProdList encUnary (encPair encNatBin encGateList))
      (encPair encUnary (encPair encNatBin encGateList)) := inferInstance
  have hP2 : HasCslibEncoding (encodeProdList encNatBin encGateList)
      (encPair encNatBin encGateList) := inferInstance
  have hRawI : ComputableInPolyTime encWCSUnary (encPair encUnary (encPair encNatBin encGateList))
      (fun I : WCSInstance ↦ (I.circuit.numInputs, I.weight, I.circuit.gates)) :=
    computableInPolyTime_of_encode_eq (computableInPolyTime_id encWCSUnary) fun _ ↦ rfl
  have hn : ComputableInPolyTime encWCSUnary unaryUnit
      (fun I : WCSInstance ↦ I.circuit.numInputs) :=
    ((hRawI.comp hP1.of_cslib).comp (computableInPolyTime_fst _ _)).comp
      instHasCslibEncodingUnary.of_cslib
  have hrest := (hRawI.comp hP1.of_cslib).comp (computableInPolyTime_snd _ _)
  have hkBin : ComputableInPolyTime encWCSUnary encodeBinaryNat (fun I : WCSInstance ↦ I.weight) :=
    computableInPolyTime_of_encode_eq
      ((hrest.comp hP2.of_cslib).comp (computableInPolyTime_fst _ _)) fun _ ↦ rfl
  have hcodes : ComputableInPolyTime encWCSUnary encodeBinaryNatList
      (fun I : WCSInstance ↦ I.circuit.gates.map encBoolGateNat) :=
    computableInPolyTime_of_encode_eq
      ((hrest.comp hP2.of_cslib).comp (computableInPolyTime_snd _ _)) fun _ ↦ rfl
  have hkUn : ComputableInPolyTime encWCSUnary unaryUnit
      (fun I : WCSInstance ↦ min I.weight I.circuit.numInputs) := by
    have hlt := (((computableInPolyTime_snd encWCSUnary unaryUnit).comp
      computableInPolyTime_unary_to_binNat).prodMk
      ((computableInPolyTime_fst encWCSUnary unaryUnit).comp hkBin)).comp
      computableInPolyTime_lt_binNat
    exact (hn.count_lt hlt).of_eq fun I ↦ by
      rcases le_total I.weight I.circuit.numInputs with hle | hle
      · rw [min_eq_left hle]
        have h1 : (List.range I.circuit.numInputs).filter (fun j ↦ decide (j < I.weight)) =
            List.range I.weight := by
          rw [← Nat.add_sub_of_le hle, List.range_add, List.filter_append,
            List.filter_eq_self.mpr (fun j hj ↦ by simp [List.mem_range.mp hj]),
            List.filter_eq_nil_iff.mpr (fun j hj ↦ by
              obtain ⟨r, _, rfl⟩ := List.mem_map.mp hj; simp), List.append_nil]
        simpa using congrArg List.length h1
      · rw [min_eq_right hle]
        have h1 : (List.range I.circuit.numInputs).filter (fun j ↦ decide (j < I.weight)) =
            List.range I.circuit.numInputs :=
          List.filter_eq_self.mpr fun j hj ↦ by have := List.mem_range.mp hj; simp; omega
        simpa using congrArg List.length h1
  exact ⟨hn, hkBin, hcodes, hkUn⟩
private lemma polyTime_checkWCSWithBound :
    ComputableInPolyTime (encodeProdList encWCSUnary unaryUnit) encodeBool
      (fun p : WCSInstance × ℕ ↦ checkWCSWithBound p.1 p.2) := by
  obtain ⟨hI_n, hI_kBin, hI_codes, hI_kUn⟩ := polyTime_wcs_projections
  let e0 := encodeProdList encWCSUnary unaryUnit
  have hI := computableInPolyTime_fst encWCSUnary unaryUnit
  have hN := computableInPolyTime_snd encWCSUnary unaryUnit
  have hn := hI.comp hI_n; have hkBin := hI.comp hI_kBin
  have hcodes := hI.comp hI_codes; have hkUn := hI.comp hI_kUn
  have hkn := (hkBin.prodMk (hn.comp computableInPolyTime_unary_to_binNat)).comp
    computableInPolyTime_le_binNat
  have hev0 := (((hn.prodMk (computableInPolyTime_const e0 unaryUnit 0)).prodMk
    (computableInPolyTime_const e0 unaryUnit 0)).prodMk hcodes).comp polyTime_evalCircuitCodes'
  have hSearch : ComputableInPolyTime e0 encodeBool (fun p : WCSInstance × ℕ ↦
      let k' := min p.1.weight p.1.circuit.numInputs
      0 < ((List.range p.2).filter fun idx ↦
        decide (((List.range p.1.circuit.numInputs).filter fun v ↦
          idxAssignBit p.1.circuit.numInputs k' idx v).length = k') &&
        evalCircuitCodes' p.1.circuit.numInputs k' idx
          (p.1.circuit.gates.map encBoolGateNat)).length) := by
    let e1 := encodeProdList e0 unaryUnit
    have hx := computableInPolyTime_fst e0 unaryUnit
    have hidx := computableInPolyTime_snd e0 unaryUnit
    have hn1 := hx.comp hn; have hk1 := hx.comp hkUn
    have hwt : ComputableInPolyTime e1 encodeBool (fun q ↦
        decide (((List.range q.1.1.circuit.numInputs).filter fun v ↦
          idxAssignBit q.1.1.circuit.numInputs (min q.1.1.weight q.1.1.circuit.numInputs)
            q.2 v).length = min q.1.1.weight q.1.1.circuit.numInputs)) := by
      have hy := computableInPolyTime_fst e1 unaryUnit
      have hv := computableInPolyTime_snd e1 unaryUnit
      exact (polyTime_eq (hn1.count_lt
        (((((hy.comp hn1).prodMk (hy.comp hk1)).prodMk (hy.comp hidx)).prodMk hv).comp
          polyTime_idxAssignBit)) hk1).of_eq fun _ ↦ rfl
    have hev := (((hn1.prodMk hk1).prodMk hidx).prodMk (hx.comp hcodes)).comp
      polyTime_evalCircuitCodes'
    exact (polyTime_lt (computableInPolyTime_const e0 unaryUnit 0)
      (hN.count_lt (hwt.and hev))).of_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.ite hkn.not (computableInPolyTime_const e0 encodeBool false) <|
    ComputableInPolyTime.ite (polyTime_eq hkUn (computableInPolyTime_const e0 unaryUnit 0))
      hev0 hSearch).of_eq fun p ↦ by
        simp only [checkWCSWithBound, Function.comp_apply, id_eq]
        by_cases hle : p.1.weight ≤ p.1.circuit.numInputs
        · simp only [hle, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hk0 : min p.1.weight p.1.circuit.numInputs = 0 <;> simp [hk0]
        · simp [hle]
/-- Sufficient padded polynomial-time criterion for membership in `XP`. -/
theorem mem_XP_of_padded_polyTime {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α}
    {decidePadded : α × ℕ → Bool} {searchBits : α → ℕ} {F₀ G₀ : ℕ → ℕ}
    (hf : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool decidePadded)
    (hν : ComputableInPolyTime enc unaryUnit searchBits)
    (h2e : ∀ a, 2 ^ searchBits a ≤ F₀ (κ a) * ((enc a).length + 1) ^ G₀ (κ a))
    (hiff : ∀ a, a ∈ A ↔ decidePadded (a, 2 ^ searchBits a) = true) : A ∈ XP enc κ := by
  rcases computableInPolyTime_iff.mp hν with ⟨Mexp⟩
  rcases computableInPolyTime_iff.mp (computableInPolyTime_id enc) with ⟨Mid⟩
  rcases computableInPolyTime_iff.mp hf with ⟨Mchk⟩
  rcases computableInPolyTime_iff.mp instHasCslibEncodingBool.to_cslib with ⟨Mbool⟩
  let Mtot := (((TM2ComputableInParamTime.of_polyTime Mid).prodMk
    ((TM2ComputableInParamTime.of_polyTime Mexp).comp pow2UnaryTM)).comp
    (TM2ComputableInParamTime.of_polyTime Mchk)).comp (TM2ComputableInParamTime.of_polyTime Mbool)
  let cMid := ∑ i ∈ Mid.time.support, Mid.time.coeff i
  let cExp := ∑ i ∈ Mexp.time.support, Mexp.time.coeff i
  let cChk := ∑ i ∈ Mchk.time.support, Mchk.time.coeff i
  let cBool := ∑ i ∈ Mbool.time.support, Mbool.time.coeff i
  let D := max (max Mid.time.natDegree Mexp.time.natDegree) 1
  let dChk := Mchk.time.natDegree; let dBool := Mbool.time.natDegree
  refine ⟨fun a ↦ decidePadded (a, 2 ^ searchBits a), hiff,
    fun k ↦ cMid + cExp + 40 + cBool * 2 ^ dBool + 20 * F₀ k + cChk * (2 * F₀ k + 5) ^ dChk,
    fun k ↦ max D ((G₀ k + 1) * dChk + G₀ k + 1), ⟨Mtot.mono fun a ↦ ?_⟩⟩
  set m := (enc a).length; set N := m + 1; set k := κ a; set e := searchBits a
  set E := max D ((G₀ k + 1) * dChk + G₀ k + 1); have hN1 : 1 ≤ N := Nat.succ_pos m
  have h2ea : 2 ^ e ≤ F₀ k * N ^ G₀ k := h2e a; have he_le : e ≤ 2 ^ e := Nat.lt_two_pow_self.le
  have hpairLen : (encodeProdList enc unaryUnit (a, 2 ^ e)).length ≤ 2 * m + 2 * 2 ^ e + 2 := by
    simp [encodeProdList_def, unaryUnit_def]; omega
  have hpair1 : (encodeProdList enc unaryUnit (a, 2 ^ e)).length + 1 ≤
      (2 * F₀ k + 5) * N ^ (G₀ k + 1) := by
    have hm_le : m ≤ N ^ (G₀ k + 1) :=
      (Nat.le_succ m).trans (Nat.le_self_pow (Nat.succ_ne_zero _) N)
    have h2e' : 2 ^ e ≤ F₀ k * N ^ (G₀ k + 1) :=
      h2ea.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (Nat.le_succ _)))
    calc (encodeProdList enc unaryUnit (a, 2 ^ e)).length + 1 ≤ 2 * m + 2 * 2 ^ e + 3 := by omega
      _ ≤ 2 * N ^ (G₀ k + 1) + 2 * (F₀ k * N ^ (G₀ k + 1)) + 3 * N ^ (G₀ k + 1) := by
          have := Nat.mul_le_mul_left 2 hm_le; have := Nat.mul_le_mul_left 2 h2e'
          have : 3 ≤ 3 * N ^ (G₀ k + 1) := by
            simpa using Nat.mul_le_mul_left 3 (Nat.one_le_pow (G₀ k + 1) N hN1)
          omega
      _ = (2 * F₀ k + 5) * N ^ (G₀ k + 1) := by ring
  have hNE1 : 1 ≤ N ^ E := Nat.one_le_pow _ _ hN1
  have hNm : m ≤ N ^ E := (Nat.le_succ m).trans (Nat.le_self_pow
    (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ 1).trans (le_max_left _ _)))) N)
  have hMid : Mid.time.eval m ≤ cMid * N ^ E := (poly_eval_le_const_pow Mid.time m).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1
      (((le_max_left _ _).trans (le_max_left _ 1)).trans (le_max_left _ _))))
  have hExp : Mexp.time.eval m ≤ cExp * N ^ E := (poly_eval_le_const_pow Mexp.time m).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1
      (((le_max_right _ _).trans (le_max_left _ 1)).trans (le_max_left _ _))))
  have hChk : Mchk.time.eval (encodeProdList enc unaryUnit (a, 2 ^ e)).length ≤
      cChk * (2 * F₀ k + 5) ^ dChk * N ^ E :=
    (poly_eval_le_const_pow Mchk.time _).trans <|
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair1 _)).trans <| by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1
          ((by omega : (G₀ k + 1) * dChk ≤ (G₀ k + 1) * dChk + G₀ k + 1).trans (le_max_right _ _)))
  have hBool : Mbool.time.eval 1 ≤ cBool * 2 ^ dBool * N ^ E :=
    (poly_eval_le_const_pow Mbool.time 1).trans (Nat.le_mul_of_pos_right _ hNE1)
  have h2eE : 2 ^ e ≤ F₀ k * N ^ E := h2ea.trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hN1 ((by omega : G₀ k ≤ (G₀ k + 1) * dChk + G₀ k + 1).trans
      (le_max_right _ _))))
  have hring : (cMid + cExp + 40 + cBool * 2 ^ dBool + 20 * F₀ k +
      cChk * (2 * F₀ k + 5) ^ dChk) * N ^ E =
      cMid * N ^ E + cExp * N ^ E + 40 * N ^ E + cBool * 2 ^ dBool * N ^ E +
      20 * (F₀ k * N ^ E) + cChk * (2 * F₀ k + 5) ^ dChk * N ^ E := by ring
  have hlin : 9 * m + 25 ≤ 40 * N ^ E := by
    have := Nat.mul_le_mul_left 9 hNm
    have : 29 ≤ 29 * N ^ E := by simpa using Nat.mul_le_mul_left 29 hNE1
    omega
  have h20 : 17 * 2 ^ e ≤ 20 * (F₀ k * N ^ E) := by have := Nat.mul_le_mul_left 17 h2eE; omega
  have huLen : (unaryUnit (2 ^ e)).length = 2 ^ e := by simp [unaryUnit_def]
  have hbLen : (encodeBool (decidePadded (a, 2 ^ e))).length = 1 := rfl
  dsimp only
  change (3 * m + 7 + Mid.time.eval m + (Mexp.time.eval m + 2 * (unaryUnit e).length + 2 +
        (9 * 2 ^ e + 2)) + 2 * m + 2 * (unaryUnit (2 ^ e)).length +
        2 * (encodeProdList enc unaryUnit (a, 2 ^ e)).length + 2 +
        Mchk.time.eval (encodeProdList enc unaryUnit (a, 2 ^ e)).length) +
      2 * (encodeBool (decidePadded (a, 2 ^ e))).length + 2 +
      Mbool.time.eval (encodeBool (decidePadded (a, 2 ^ e))).length ≤
    (cMid + cExp + 40 + cBool * 2 ^ dBool + 20 * F₀ k +
      cChk * (2 * F₀ k + 5) ^ dChk) * N ^ E
  rw [huLen, hbLen, show (unaryUnit e).length = e by simp [unaryUnit_def]]; omega
private theorem wcsLanguage_mem_XP (t d : ℕ) :
    {I : WFBoundedWCS t d | I.val ∈ wcsLanguage t d} ∈
      XP (encWCSBoundedUnary t d) (fun I ↦ wcsBoundedParam I.val) := by
  obtain ⟨hI_n, _, _, hI_kUn⟩ := polyTime_wcs_projections
  have hval : ComputableInPolyTime (encWCSBoundedUnary t d) encWCSUnary (fun x ↦ x.val.val) :=
    computableInPolyTime_of_encode_eq (computableInPolyTime_id (encWCSBoundedUnary t d)) fun _ ↦ rfl
  have hI_exp : ComputableInPolyTime encWCSUnary unaryUnit
      (fun I : WCSInstance ↦
        min I.weight I.circuit.numInputs * (encodeBinaryNat I.circuit.numInputs).length) :=
    polyTime_mul hI_kUn <| (hI_n.comp computableInPolyTime_unary_to_binNat).comp
      (computableInPolyTime_encodeBinaryNat_raw.comp (computableInPolyTime_length _))
  have hchk : ComputableInPolyTime (encodeProdList (encWCSBoundedUnary t d) unaryUnit) encodeBool
      (fun p ↦ checkWCSWithBound p.1.val.val p.2) :=
    (((computableInPolyTime_fst _ _).comp hval).prodMk (computableInPolyTime_snd _ _)).comp
      polyTime_checkWCSWithBound
  refine mem_XP_of_padded_polyTime (F₀ := fun k ↦ 2 ^ k) (G₀ := id) hchk (hval.comp hI_exp)
    (fun x ↦ ?_) (fun x ↦ ?_)
  · set y := x.val.val; have hn_le := numInputs_le_length_encWCSUnary y; rw [wcsBoundedParam_apply]
    calc 2 ^ (min y.weight y.circuit.numInputs * (encodeBinaryNat y.circuit.numInputs).length)
        = (2 ^ (encodeBinaryNat y.circuit.numInputs).length) ^
            min y.weight y.circuit.numInputs := by rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ (2 * (y.circuit.numInputs + 1)) ^ min y.weight y.circuit.numInputs :=
          Nat.pow_le_pow_left (two_pow_length_encodeBinaryNat_le _) _
      _ ≤ (2 * ((encWCSBoundedUnary t d x).length + 1)) ^ min y.weight y.circuit.numInputs :=
          Nat.pow_le_pow_left (by change 2 * (y.circuit.numInputs + 1) ≤
            2 * ((encWCSUnary y).length + 1); omega) _
      _ ≤ (2 * ((encWCSBoundedUnary t d x).length + 1)) ^ y.weight :=
          Nat.pow_le_pow_right (by omega) (min_le_left _ _)
      _ = 2 ^ y.weight * ((encWCSBoundedUnary t d x).length + 1) ^ y.weight := Nat.mul_pow _ _ _
  · rw [Set.mem_ofPred_eq, mem_wcsLanguage_iff]
    refine (checkWCSWithBound_eq_true_iff x.val.val x.property _ fun hle ↦ ?_).symm
    dsimp only [Function.comp_apply]; rw [min_eq_left hle, Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (lt_two_pow_length_encodeBinaryNat _).le _
/-! ### Complementary W-hierarchy and completeness -/
section WHierarchy
variable {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ}
  {A : Set α} {B : Set β} {t : ℕ}
/-- Every polynomial-time computable function is computable in `XP` time for every parameter. -/
theorem computableInXPTime_of_polyTime {f : α → β} (hf : ComputableInPolyTime encA encB f)
    (κ : α → ℕ) : ComputableInXPTime encA encB κ f := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact ⟨fun _ ↦ ∑ i ∈ M.time.support, M.time.coeff i, fun _ ↦ M.time.natDegree,
    ⟨(TM2ComputableInParamTime.of_polyTime M).mono fun a ↦ poly_eval_le_const_pow M.time _⟩⟩
/-- Every fpt-time computable function is computable in `XP` time. -/
theorem computableInXPTime_of_fptTime {f : α → β} (hf : ComputableInFPTTime encA encB κA f) :
    ComputableInXPTime encA encB κA f :=
  let ⟨F, c, _, ⟨M⟩⟩ := computableInFPTTime_iff.mp hf; ⟨F, fun _ ↦ c, ⟨M⟩⟩
private theorem XP.of_fptReducible (hred : FPTReducible encA encB κA κB A B)
    (hB : B ∈ XP encB κB) : A ∈ XP encA κA := by
  rcases fptReducible_iff.mp hred with ⟨r, g, hr, _, hκ, hAB⟩
  rcases computableInFPTTime_iff.mp hr with ⟨F₁, c₁, _, ⟨Mr⟩⟩
  rcases hB with ⟨d, hdB, F₂, G₂, ⟨Md⟩⟩
  let d₁ := max c₁ 1; let B₁ (k : ℕ) := 1 + F₁ k * Mr.tm.stepPushBound
  let F₂' (k : ℕ) := ∑ j ∈ Finset.range (g k + 1), F₂ j
  let G₂' (k : ℕ) := ∑ j ∈ Finset.range (g k + 1), G₂ j
  refine ⟨d ∘ r, fun a ↦ (hAB a).trans (hdB (r a)),
    fun k ↦ F₁ k + 2 * B₁ k + 2 + F₂' k * (B₁ k + 1) ^ G₂' k,
    fun k ↦ max d₁ (d₁ * G₂' k), ⟨(Mr.comp Md).mono fun a ↦ ?_⟩⟩
  set N := (encA a).length + 1; have hN1 : 1 ≤ N := Nat.succ_pos _
  set C := max d₁ (d₁ * G₂' (κA a))
  have hlen : (encB (r a)).length ≤ B₁ (κA a) * N ^ d₁ := by
    have hN_le : (encA a).length ≤ N ^ d₁ := (Nat.le_succ _).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right hN1 (le_max_right c₁ 1))
    calc (encB (r a)).length
        ≤ (encA a).length + F₁ (κA a) * N ^ c₁ * Mr.tm.stepPushBound := Mr.length_output_le a
      _ ≤ N ^ d₁ + F₁ (κA a) * Mr.tm.stepPushBound * N ^ d₁ := by
          rw [show F₁ (κA a) * N ^ c₁ * Mr.tm.stepPushBound =
            F₁ (κA a) * Mr.tm.stepPushBound * N ^ c₁ by ring]
          exact Nat.add_le_add hN_le
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (le_max_left c₁ 1)))
      _ = B₁ (κA a) * N ^ d₁ := by dsimp [B₁]; ring
  have hlen1 : (encB (r a)).length + 1 ≤ (B₁ (κA a) + 1) * N ^ d₁ := by
    have := Nat.one_le_pow d₁ N hN1; nlinarith
  have hG2 : G₂ (κB (r a)) ≤ G₂' (κA a) := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hκ a)))
  have hF2 : F₂ (κB (r a)) ≤ F₂' (κA a) := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hκ a)))
  have hlen1_pow : ((encB (r a)).length + 1) ^ G₂ (κB (r a)) ≤
      (B₁ (κA a) + 1) ^ G₂' (κA a) * N ^ C :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) hG2).trans <| (Nat.pow_le_pow_left hlen1 _).trans <| by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (le_max_right d₁ _))
  have ht1 : F₁ (κA a) * N ^ c₁ ≤ F₁ (κA a) * N ^ C :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 ((le_max_left c₁ 1).trans (le_max_left d₁ _)))
  have ht2 : 2 * (encB (r a)).length ≤ 2 * B₁ (κA a) * N ^ C :=
    (Nat.mul_le_mul_left 2 hlen).trans <| by
      rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN1 (le_max_left d₁ _))
  have ht3 : 2 ≤ 2 * N ^ C := by
    simpa only [mul_one] using Nat.mul_le_mul_left 2 (Nat.one_le_pow C N hN1)
  have ht4 : F₂ (κB (r a)) * ((encB (r a)).length + 1) ^ G₂ (κB (r a)) ≤
      F₂' (κA a) * (B₁ (κA a) + 1) ^ G₂' (κA a) * N ^ C :=
    (Nat.mul_le_mul hF2 hlen1_pow).trans_eq (mul_assoc _ _ _).symm
  have hring : (F₁ (κA a) + 2 * B₁ (κA a) + 2 + F₂' (κA a) * (B₁ (κA a) + 1) ^ G₂' (κA a)) * N ^ C =
      F₁ (κA a) * N ^ C + 2 * B₁ (κA a) * N ^ C + 2 * N ^ C +
        F₂' (κA a) * (B₁ (κA a) + 1) ^ G₂' (κA a) * N ^ C := by ring
  change _ ≤ (F₁ (κA a) + 2 * B₁ (κA a) + 2 + F₂' (κA a) * (B₁ (κA a) + 1) ^ G₂' (κA a)) * N ^ C
  omega
private theorem compl_mem_XP (hA : A ∈ XP encA κA) : Aᶜ ∈ XP encA κA := by
  rcases hA with ⟨d, hdA, F, G, ⟨Md⟩⟩
  rcases computableInPolyTime_iff.mp ((instHasCslibEncodingBool.of_cslib.comp
    (computableInPolyTime_id encodeBool).not).comp instHasCslibEncodingBool.to_cslib) with ⟨Mnot⟩
  refine ⟨Bool.not ∘ d, fun a ↦ by simp [Set.mem_compl_iff, hdA a],
    fun k ↦ F k + 4 + Mnot.time.eval 1, G,
    ⟨(Md.comp (TM2ComputableInParamTime.of_polyTime Mnot)).mono fun a ↦ ?_⟩⟩
  rw [show (encBool (d a)).length = 1 from rfl]
  have hconst : 4 + Mnot.time.eval 1 ≤
      (4 + Mnot.time.eval 1) * ((encA a).length + 1) ^ G (κA a) :=
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow (G (κA a)) _ (Nat.succ_pos _))
  have hring : (F (κA a) + 4 + Mnot.time.eval 1) * ((encA a).length + 1) ^ G (κA a) =
      F (κA a) * ((encA a).length + 1) ^ G (κA a) +
        (4 + Mnot.time.eval 1) * ((encA a).length + 1) ^ G (κA a) := by ring
  dsimp only; omega
private theorem fptReducible_compl (hAB : FPTReducible encA encB κA κB A B) :
    FPTReducible encA encB κA κB Aᶜ Bᶜ :=
  let ⟨r, g, hr, hg, hκ, h⟩ := fptReducible_iff.mp hAB
  fptReducible_iff.mpr ⟨r, g, hr, hg, hκ, fun a ↦ not_congr (h a)⟩
/-- **`W[t]` is closed under fpt-reductions.** -/
theorem FPTReducible.mem_W (hAB : FPTReducible encA encB κA κB A B)
    (hB : B ∈ W t encB κB) : A ∈ W t encA κA := let ⟨d, hd⟩ := hB; ⟨d, hAB.trans hd⟩
/-- **`coW[t]` is closed under fpt-reductions.** -/
theorem FPTReducible.mem_coW (hAB : FPTReducible encA encB κA κB A B)
    (hB : B ∈ coW t encB κB) : A ∈ coW t encA κA :=
  FPTReducible.mem_W (fptReducible_compl hAB) hB
/-- **`FPT ⊆ W[t]`** for every `t`. -/
theorem FPT_subset_W (t : ℕ) : FPT encA κA ⊆ W t encA κA := by
  intro A hA; rcases inFPT_iff.mp hA with ⟨dec, hdecA, hdecFPT⟩
  let cT : WFBoundedWCS t 0 := ⟨wcsConstTrue t 0, by
    rw [wcsConstTrue_def]; exact BoolCircuit.constTrue_isWellFormed⟩
  let cF : WFBoundedWCS t 0 := ⟨wcsConstFalse t 0, by
    rw [wcsConstFalse_def]; exact BoolCircuit.constFalse_isWellFormed⟩
  let tr : Bool → WFBoundedWCS t 0 := fun b ↦ if b then cT else cF
  have htr : ComputableInPolyTime encodeBool (encWCSBoundedUnary t 0) tr :=
    ComputableInPolyTime.ite (computableInPolyTime_id encodeBool)
      (computableInPolyTime_const _ _ cT) (computableInPolyTime_const _ _ cF)
  refine ⟨0, fptReducible_iff.mpr ⟨tr ∘ dec, fun _ ↦ 0,
    hdecFPT.comp (htr.computableInFPTTime (κ := fun _ ↦ 0))
      ⟨fun _ ↦ 0, Computable.const 0, fun _ ↦ le_rfl⟩,
    Computable.const 0, fun x ↦ by
      simp only [Function.comp_apply, tr]
      split_ifs
      · exact (wcsBoundedParam_wcsConstTrue t 0).le
      · exact (wcsBoundedParam_wcsConstFalse t 0).le,
    fun x ↦ ?_⟩⟩
  rw [hdecA x]; change dec x = true ↔ (tr (dec x)).val ∈ wcsLanguage t 0
  cases dec x
  · exact iff_of_false Bool.false_ne_true (wcsConstFalse_not_mem_wcsLanguage t 0)
  · exact iff_of_true rfl (wcsConstTrue_mem_wcsLanguage t 0)
/-- **`FPT ⊆ coW[t]`** for every `t`. -/
theorem FPT_subset_coW (t : ℕ) : FPT encA κA ⊆ coW t encA κA := fun _ hA ↦
  FPT_subset_W t (InFPT.compl hA)
/-- **`W[t] ⊆ XP`** for every `t`. -/
theorem W_subset_XP (t : ℕ) : W t encA κA ⊆ XP encA κA := fun _ ⟨d, hred⟩ ↦
  XP.of_fptReducible hred (wcsLanguage_mem_XP t d)
/-- **`coW[t] ⊆ XP`** for every `t`. -/
theorem coW_subset_XP (t : ℕ) : coW t encA κA ⊆ XP encA κA := fun _ hA ↦ by
  simpa only [compl_compl] using compl_mem_XP (W_subset_XP t hA)
/-- **`coW[t]`-hardness is equivalent to `W[t]`-hardness of the complement.** -/
theorem coWHard_iff_compl_wHard : coWHard t encB κB B ↔ WHard t encB κB Bᶜ := by
  constructor
  · intro h γ encC κC C hC
    have hCc : Cᶜ ∈ coW t encC κC := by simpa only [mem_coW_iff, compl_compl] using hC
    simpa only [compl_compl] using fptReducible_compl (h encC κC Cᶜ hCc)
  · intro h γ encC κC C hC
    simpa only [compl_compl] using fptReducible_compl (h encC κC Cᶜ hC)
/-- **`coW[t]`-completeness is equivalent to `W[t]`-completeness of the complement.** -/
theorem coWComplete_iff_compl_wComplete : coWComplete t encB κB B ↔ WComplete t encB κB Bᶜ :=
  and_congr Iff.rfl coWHard_iff_compl_wHard
end WHierarchy
/-! ### FPT-time pairing and parameterized classical classes (`para-𝒞`) -/
section Para
/-- **Pairing in fpt time**: if `f` and `g` are computable in fpt time with respect to `κ`,
then `a ↦ (f a, g a)` is computable in fpt time with respect to `κ`. -/
theorem computableInFPTTime_prod {α β₁ β₂ : Type} {f : α → β₁} {g : α → β₂}
    {encA : α ↪ List Bool} {enc₁ : β₁ ↪ List Bool} {enc₂ : β₂ ↪ List Bool} {κ : α → ℕ}
    (hf : ComputableInFPTTime encA enc₁ κ f) (hg : ComputableInFPTTime encA enc₂ κ g) :
    ComputableInFPTTime encA (encPair enc₁ enc₂) κ (fun a ↦ (f a, g a)) := by
  have hP : HasCslibEncoding (encodeProdList enc₁ enc₂) (encPair enc₁ enc₂) := inferInstance
  exact (hf.prodMk hg).comp (hP.to_cslib.computableInFPTTime (κ := fun _ ↦ 0))
    ⟨fun _ ↦ 0, Computable.const 0, fun _ ↦ le_rfl⟩
/-- **The parameterized class `para-𝒞`** [Flum and Grohe 2003]. -/
def Para (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)) {α : Type}
    (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {A | ∃ (Q : Set (α × List Bool)) (g : α → List Bool),
    (∃ g₀ : ℕ → List Bool, ∀ a, g a = g₀ (κ a)) ∧ ComputableInFPTTime enc encBits κ g ∧
    Q ∈ 𝒞 (encPair enc encBits) ∧ ∀ a, a ∈ A ↔ (a, g a) ∈ Q}
/-- **`para-𝒞`-hardness** under fpt-reductions. -/
abbrev ParaHard (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)) {β : Type}
    (enc : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop := FPTHard (Para 𝒞) enc κ B
/-- **`para-𝒞`-completeness**: membership in `para-𝒞` together with `para-𝒞`-hardness. -/
def ParaComplete (𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)) {β : Type}
    (enc : β ↪ List Bool) (κ : β → ℕ) (B : Set β) : Prop :=
  B ∈ Para 𝒞 enc κ ∧ ParaHard 𝒞 enc κ B
/-- Membership characterization for `Para 𝒞`. -/
theorem mem_Para_iff {𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)} {α : Type}
    {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α} :
    A ∈ Para 𝒞 enc κ ↔ ∃ (Q : Set (α × List Bool)) (g : α → List Bool),
      (∃ g₀ : ℕ → List Bool, ∀ a, g a = g₀ (κ a)) ∧ ComputableInFPTTime enc encBits κ g ∧
      Q ∈ 𝒞 (encPair enc encBits) ∧ ∀ a, a ∈ A ↔ (a, g a) ∈ Q := Iff.rfl
/-- **Classical membership implies `para-𝒞` membership**. -/
theorem Para.mem_of_mem {𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)}
    (hclosed : ∀ {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool} {A : Set α} {B : Set β},
      PolyTimeManyOneReducible eA eB A B → B ∈ 𝒞 eB → A ∈ 𝒞 eA)
    {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α} (hA : A ∈ 𝒞 enc) :
    A ∈ Para 𝒞 enc κ := by
  have hP : HasCslibEncoding (encodeProdList enc encBits) (encPair enc encBits) := inferInstance
  exact ⟨{p | p.1 ∈ A}, fun _ ↦ [], ⟨fun _ ↦ [], fun _ ↦ rfl⟩,
    (computableInPolyTime_const enc encBits []).computableInFPTTime,
    hclosed (polyTimeManyOneReducible_iff.mpr
      ⟨Prod.fst, hP.of_cslib.comp (computableInPolyTime_fst enc encBits), fun _ ↦ Iff.rfl⟩) hA,
    fun _ ↦ Iff.rfl⟩
/-- **Flum–Grohe constant-slice hardness**. -/
theorem ParaHard.of_slice_hard {𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)}
    {β : Type} {encB : β ↪ List Bool} {κB : β → ℕ} {B : Set β} (K : ℕ)
    (hslice : ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (A : Set α), A ∈ 𝒞 encA →
      ∃ r : α → β, ComputableInPolyTime encA encB r ∧ (∀ a, κB (r a) ≤ K) ∧
        ∀ a, a ∈ A ↔ r a ∈ B) : ParaHard 𝒞 encB κB B := by
  intro α encA κA A ⟨Q, g, _, hg, hQ, hAQ⟩
  obtain ⟨r, hr, hK, hrQ⟩ := hslice (encPair encA encBits) Q hQ
  have hpair := computableInFPTTime_prod (computableInPolyTime_id encA).computableInFPTTime hg
  exact fptReducible_iff.mpr ⟨fun a ↦ r (a, g a), fun _ ↦ K,
    hpair.comp (hr.computableInFPTTime (κ := fun p ↦ κA p.1)) ⟨id, Computable.id, fun _ ↦ le_rfl⟩,
    Computable.const K, fun a ↦ hK (a, g a), fun a ↦ (hAQ a).trans (hrQ (a, g a))⟩
/-- **Constant-slice hardness from a single `𝒞`-hard problem**. -/
theorem ParaHard.of_polyTimeHard_slice {𝒞 : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)}
    {γ β : Type} {encL : γ ↪ List Bool} {encB : β ↪ List Bool} {κB : β → ℕ}
    {L : Set γ} {B : Set β} (hL : PolyTimeHard 𝒞 encL L) (K : ℕ)
    (r : γ → β) (hr : ComputableInPolyTime encL encB r) (hK : ∀ c, κB (r c) ≤ K)
    (hrB : ∀ c, c ∈ L ↔ r c ∈ B) : ParaHard 𝒞 encB κB B :=
  ParaHard.of_slice_hard K fun _ encA A hA ↦
    let ⟨s, hs, hsL⟩ := polyTimeManyOneReducible_iff.mp (hL encA A hA)
    ⟨r ∘ s, hs.comp hr, fun a ↦ hK (s a), fun a ↦ (hsL a).trans (hrB (s a))⟩
end Para
/-! ### `XNP` and inclusions `XP ⊆ XNP`, `NP ⊆ XNP` -/
section XNP
/-- **The class `XNP`** [de Haan and Szeider 2017; Flum and Grohe 2006]. -/
def XNP {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {A | ∃ (V : α × List Bool → Bool) (F G : ℕ → ℕ),
    ComputableInXPTime (encPair enc encBits) encBool (fun p ↦ κ p.1) V ∧
    ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length ≤ F (κ a) * ((enc a).length + 1) ^ G (κ a) ∧
      V (a, w) = true}
/-- Membership characterization for `XNP`. -/
theorem mem_XNP_iff {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {A : Set α} :
    A ∈ XNP enc κ ↔ ∃ (V : α × List Bool → Bool) (F G : ℕ → ℕ),
      ComputableInXPTime (encPair enc encBits) encBool (fun p ↦ κ p.1) V ∧
      ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length ≤ F (κ a) * ((enc a).length + 1) ^ G (κ a) ∧
        V (a, w) = true := Iff.rfl
/-- **`XP ⊆ XNP`**: every slicewise polynomial-time decidable problem lies in `XNP`. -/
theorem XP_subset_XNP {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} : XP enc κ ⊆ XNP enc κ := by
  intro A ⟨g, hgA, F, G, ⟨Mg⟩⟩
  have hP : HasCslibEncoding (encodeProdList enc encBits) (encPair enc encBits) := inferInstance
  rcases computableInPolyTime_iff.mp (hP.of_cslib.comp (computableInPolyTime_fst enc encBits))
    with ⟨Mfst⟩
  let cF := ∑ i ∈ Mfst.time.support, Mfst.time.coeff i; let dF := Mfst.time.natDegree
  have hV : ComputableInXPTime (encPair enc encBits) encBool (fun p ↦ κ p.1) (fun p ↦ g p.1) := by
    refine ⟨fun k ↦ cF + 4 + F k, fun k ↦ max (max dF 1) (G k),
      ⟨((TM2ComputableInParamTime.of_polyTime Mfst).comp Mg).mono fun p ↦ ?_⟩⟩
    set L := (encPair enc encBits p).length; set E := max (max dF 1) (G (κ p.1))
    have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
    have h1 := length_encPair_left_le enc encBits p
    have h2 : Mfst.time.eval L ≤ cF * (L + 1) ^ E := (poly_eval_le_const_pow Mfst.time L).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL1
        ((le_max_left dF 1).trans (le_max_left _ _))))
    have h3 : 2 * (enc p.1).length + 2 ≤ 4 * (L + 1) ^ E :=
      (by omega : 2 * (enc p.1).length + 2 ≤ 4 * (L + 1)).trans (Nat.mul_le_mul_left 4 <| by
        simpa only [pow_one] using Nat.pow_le_pow_right hL1
          ((le_max_right dF 1).trans (le_max_left _ _)))
    have h4 : F (κ p.1) * ((enc p.1).length + 1) ^ G (κ p.1) ≤ F (κ p.1) * (L + 1) ^ E :=
      Nat.mul_le_mul_left _ <| (Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) _).trans
        (Nat.pow_le_pow_right hL1 (le_max_right _ _))
    have hring : (cF + 4 + F (κ p.1)) * (L + 1) ^ E =
        cF * (L + 1) ^ E + 4 * (L + 1) ^ E + F (κ p.1) * (L + 1) ^ E := by ring
    dsimp only [Function.comp_apply, id_eq]; change _ ≤ (cF + 4 + F (κ p.1)) * (L + 1) ^ E; omega
  exact ⟨fun p ↦ g p.1, fun _ ↦ 0, fun _ ↦ 0, hV, fun a ↦ by
    rw [hgA a]; exact ⟨fun h ↦ ⟨[], by simp, h⟩, fun ⟨_, _, h⟩ ↦ h⟩⟩
private lemma polyTime_poly_eval {α : Type} {ea : α → List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (p : Polynomial ℕ) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ p.eval (f a)) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => exact (polyTime_add ihp ihq).of_eq fun a ↦ by simp
  | monomial n c =>
    have hpow : ∀ k : ℕ, ComputableInPolyTime ea unaryUnit (fun a ↦ (f a) ^ k) := fun k ↦ by
      induction k with
      | zero => exact (computableInPolyTime_const ea unaryUnit 1).of_eq fun _ ↦ by simp
      | succ k ih => exact (polyTime_mul ih hf).of_eq fun a ↦ by rw [pow_succ]
    exact (polyTime_mul (computableInPolyTime_const ea unaryUnit c) (hpow n)).of_eq fun a ↦ by
      simp [Polynomial.eval_monomial]
/-- **`NP ⊆ XNP`** for every parameter. -/
theorem NP_subset_XNP {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} : NP enc ⊆ XNP enc κ := by
  intro A hA; rcases inNP_iff.mp hA with ⟨p, V, hV, hAV⟩
  let hP : HasCslibEncoding (encodeProdList enc (id : List Bool → List Bool))
      (encPair enc encBits) := inferInstance
  let V' : α × List Bool → Bool := fun x ↦ decide (x.2.length ≤ p.eval (enc x.1).length) && V x
  have hfst := hP.of_cslib.comp (computableInPolyTime_fst enc (id : List Bool → List Bool))
  have hsnd := hP.of_cslib.comp (computableInPolyTime_snd enc (id : List Bool → List Bool))
  have hlenA :=
    (hfst.comp (computableInPolyTime_encode_raw enc)).comp (computableInPolyTime_length _)
  have hV' : ComputableInPolyTime (encPair enc encBits) encBool V' :=
    ((polyTime_le (hsnd.comp (computableInPolyTime_length _))
      (polyTime_poly_eval hlenA p)).and (hP.of_cslib.comp hV)).comp
        instHasCslibEncodingBool.to_cslib
  refine ⟨V', fun _ ↦ ∑ i ∈ p.support, p.coeff i, fun _ ↦ p.natDegree,
    computableInXPTime_of_polyTime hV' _, fun a ↦ ?_⟩
  rw [hAV a]; constructor
  · rintro ⟨w, hw, hVw⟩; exact ⟨w, hw.trans (poly_eval_le_const_pow p _), by simp [V', hw, hVw]⟩
  · rintro ⟨w, _, hVw⟩; simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hVw
    exact ⟨w, hVw.1, hVw.2⟩
end XNP
/-! ### Parameterized counting classes (`#W[t]`, `para-#P`) -/
section Counting
/-- **Counting weighted circuit satisfiability `#WCS[t, d]`**. -/
def SharpWCS (t d : ℕ) (x : WFBoundedWCS t d) : ℕ :=
  (Finset.univ.filter fun w : Fin x.val.val.circuit.numInputs → Bool ↦
    (Finset.univ.filter fun i ↦ w i = true).card = x.val.val.weight ∧
      x.val.val.circuit.eval w = true).card
/-- **Counting weighted circuit satisfiability (unbounded weft and depth)**. -/
def SharpWeightedCircuitSAT (x : WCSInstance) : ℕ :=
  (Finset.univ.filter fun w : Fin x.circuit.numInputs → Bool ↦
    (Finset.univ.filter fun i ↦ w i = true).card = x.weight ∧
      x.circuit.eval w = true).card
/-- **FPT parsimonious reduction** [Flum and Grohe 2004]. -/
def FPTParsimoniousReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (κA : α → ℕ) (κB : β → ℕ) (f : α → ℕ) (g : β → ℕ) : Prop :=
  ∃ (r : α → β) (h : ℕ → ℕ), ComputableInFPTTime encA encB κA r ∧ Computable h ∧
    (∀ a, κB (r a) ≤ h (κA a)) ∧ ∀ a, f a = g (r a)
/-- **FPT metric reduction** between parameterized functions. -/
def FPTMetricReducible {α β Y Z : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (encY : Y ↪ List Bool) (encZ : Z ↪ List Bool) (κA : α → ℕ) (κB : β → ℕ)
    (f : α → Y) (g : β → Z) : Prop :=
  ∃ (r : α → β) (h : ℕ → ℕ) (post : α × Z → Y),
    ComputableInFPTTime encA encB κA r ∧ Computable h ∧ (∀ a, κB (r a) ≤ h (κA a)) ∧
    ComputableInFPTTime (encPair encA encZ) encY (fun p ↦ κA p.1) post ∧
    ∀ a, f a = post (a, g (r a))
/-- **The class `#W[t]`** [Flum and Grohe 2004]. -/
def SharpW (t : ℕ) {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) : Set (α → ℕ) :=
  {f | ∃ d, FPTParsimoniousReducible enc (encWCSBoundedUnary t d) κ
    (fun I ↦ wcsBoundedParam I.val) f (SharpWCS t d)}
/-- **`#W[t]`-hardness** under FPT parsimonious reductions. -/
def SharpWHard (t : ℕ) {β : Type} (encB : β ↪ List Bool) (κB : β → ℕ) (g : β → ℕ) : Prop :=
  ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (κA : α → ℕ) (f : α → ℕ),
    f ∈ SharpW t encA κA → FPTParsimoniousReducible encA encB κA κB f g
/-- **`#W[t]`-completeness** under FPT parsimonious reductions. -/
def SharpWComplete (t : ℕ) {β : Type} (encB : β ↪ List Bool) (κB : β → ℕ) (g : β → ℕ) : Prop :=
  g ∈ SharpW t encB κB ∧ SharpWHard t encB κB g
/-- **The metric class `#W_m[t]`**. -/
def SharpWMetric (t : ℕ) {α Y : Type} (enc : α ↪ List Bool) (encY : Y ↪ List Bool)
    (κ : α → ℕ) : Set (α → Y) :=
  {f | ∃ d, FPTMetricReducible enc (encWCSBoundedUnary t d) encY encNatBin κ
    (fun I ↦ wcsBoundedParam I.val) f (SharpWCS t d)}
/-- **`#W[t]`-hardness under FPT metric reductions**. -/
def SharpWMetricHard (t : ℕ) {β Z : Type} (encB : β ↪ List Bool) (encZ : Z ↪ List Bool)
    (κB : β → ℕ) (g : β → Z) : Prop :=
  ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (κA : α → ℕ) (f : α → ℕ),
    f ∈ SharpW t encA κA → FPTMetricReducible encA encB encNatBin encZ κA κB f g
/-- **`para-#P`-hardness (metric)**. -/
def ParaSharpPHard {β Z : Type} (encB : β ↪ List Bool) (encZ : Z ↪ List Bool)
    (κB : β → ℕ) (g : β → Z) : Prop :=
  ∃ K : ℕ, ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (f : α → ℕ), f ∈ SharpP encA →
    ∃ (r : α → β) (post : α × Z → ℕ),
      ComputableInPolyTime encA encB r ∧ ComputableInPolyTime (encPair encA encZ) encNatBin post ∧
      (∀ a, κB (r a) ≤ K) ∧ ∀ a, f a = post (a, g (r a))
/-- **`para-#P`-completeness (parsimonious)**. -/
def ParaSharpPComplete {β : Type} (encB : β ↪ List Bool) (κB : β → ℕ) (g : β → ℕ) : Prop :=
  g ∈ SharpP encB ∧ ∃ K : ℕ, ∀ ⦃α : Type⦄ (encA : α ↪ List Bool) (f : α → ℕ), f ∈ SharpP encA →
    ∃ r : α → β, ComputableInPolyTime encA encB r ∧ (∀ a, κB (r a) ≤ K) ∧ ∀ a, f a = g (r a)
/-- FPT parsimonious reductions are reflexive. -/
@[refl] theorem FPTParsimoniousReducible.refl {α : Type} (encA : α ↪ List Bool) (κA : α → ℕ)
    (f : α → ℕ) : FPTParsimoniousReducible encA encA κA κA f f :=
  ⟨id, id, (computableInPolyTime_id encA).computableInFPTTime, Computable.id,
    fun _ ↦ le_rfl, fun _ ↦ rfl⟩
/-- FPT parsimonious reductions compose. -/
@[trans] theorem FPTParsimoniousReducible.trans {α β γ : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ} {κC : γ → ℕ}
    {f : α → ℕ} {g : β → ℕ} {h : γ → ℕ} (hfg : FPTParsimoniousReducible encA encB κA κB f g)
    (hgh : FPTParsimoniousReducible encB encC κB κC g h) :
    FPTParsimoniousReducible encA encC κA κC f h := by
  obtain ⟨r, h₁, hr, hh₁, hκ₁, hfg'⟩ := hfg; obtain ⟨s, h₂, hs, hh₂, hκ₂, hgh'⟩ := hgh
  have hrec : Computable (fun k ↦ ∑ j ∈ Finset.range (k + 1), h₂ j) := by
    have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) ↦ p.2 + h₂ (p.1 + 1)) :=
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hh₂.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))
    refine (Computable.nat_rec Computable.id (Computable.const (h₂ 0)) hstep).of_eq fun k ↦ ?_
    induction k with
    | zero => simp
    | succ k ih => dsimp only [id_eq] at ih ⊢; rw [ih, ← Finset.sum_range_succ]
  exact ⟨s ∘ r, fun k ↦ ∑ j ∈ Finset.range (h₁ k + 1), h₂ j,
    hr.comp hs ⟨h₁, hh₁, hκ₁⟩, hrec.comp hh₁,
    fun a ↦ (hκ₂ (r a)).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hκ₁ a)))), fun a ↦ (hfg' a).trans (hgh' (r a))⟩
/-- FPT parsimonious reductions are FPT metric reductions. -/
theorem FPTParsimoniousReducible.fptMetricReducible {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {κA : α → ℕ} {κB : β → ℕ} {f : α → ℕ} {g : β → ℕ}
    (h : FPTParsimoniousReducible encA encB κA κB f g) :
    FPTMetricReducible encA encB encNatBin encNatBin κA κB f g := by
  obtain ⟨r, hparam, hr, hh, hκ, hfg⟩ := h
  have hP : HasCslibEncoding (encodeProdList encA encNatBin) (encPair encA encNatBin) :=
    inferInstance
  exact ⟨r, hparam, Prod.snd, hr, hh, hκ,
    (hP.of_cslib.comp (computableInPolyTime_snd encA encNatBin)).computableInFPTTime, hfg⟩
private lemma card_weight_le_pow (n k : ℕ) :
    (Finset.univ.filter fun w : Fin n → Bool ↦
      (Finset.univ.filter fun i ↦ w i = true).card = k).card ≤ (n + 1) ^ k := by
  classical
  have heq : (Finset.univ.filter fun w : Fin n → Bool ↦
      (Finset.univ.filter fun i ↦ w i = true).card = k).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card :=
    Finset.card_bij (fun w _ ↦ Finset.univ.filter fun i : Fin n ↦ w i = true)
      (fun w hw ↦ by simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
                     exact (Finset.mem_filter.mp hw).2)
      (fun w₁ _ w₂ _ h ↦ funext fun i ↦ by
        have := Finset.ext_iff.mp h i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact Bool.eq_iff_iff.mpr this)
      (fun s hs ↦ ⟨fun i ↦ decide (i ∈ s), by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_powersetCard.mp hs).2⟩, by ext i; simp⟩)
  rw [heq, Finset.card_powersetCard, Finset.card_fin]
  have hch : n.choose k ≤ n ^ k :=
    ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)).trans_eq
      (Nat.descFactorial_eq_factorial_mul_choose n k).symm).trans (Nat.descFactorial_le_pow n k)
  exact hch.trans (Nat.pow_le_pow_left (Nat.le_succ n) k)
/-- **Polynomial upper bound on `#WCS[t, d]`**. -/
theorem sharpWCS_le_pow (t d : ℕ) (x : WFBoundedWCS t d) :
    SharpWCS t d x ≤ (x.val.val.circuit.numInputs + 1) ^ x.val.val.weight :=
  (Finset.card_le_card fun _ hw ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1).trans
    (card_weight_le_pow _ _)
/-- **Polynomial upper bound on `SharpWeightedCircuitSAT`**. -/
theorem sharpWeightedCircuitSAT_le_pow (x : WCSInstance) :
    SharpWeightedCircuitSAT x ≤ (x.circuit.numInputs + 1) ^ x.weight :=
  (Finset.card_le_card fun _ hw ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1).trans
    (card_weight_le_pow _ _)
private theorem exists_pow_lt_two_pow (C E : ℕ) : ∃ n : ℕ, C * (n + 1) ^ E < 2 ^ n := by
  have hquad : ∀ t : ℕ, 5 ≤ t → t * t < 2 ^ t := fun t ht ↦ by
    induction t, ht using Nat.le_induction with
    | base => decide | succ t ht ih => rw [Nat.pow_succ]; nlinarith
  set K := max (C + 1) (E + 2)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, K * (m + 1) < 2 ^ m :=
    ⟨2 * K + 5, (by nlinarith : K * (2 * K + 5 + 1) < (2 * K + 5) * (2 * K + 5)).trans
      (hquad (2 * K + 5) (by omega))⟩
  have hmC := (Nat.mul_le_mul_right _ (le_max_left (C + 1) (E + 2))).trans_lt hm
  have hmE := (Nat.mul_le_mul_right _ (le_max_right (C + 1) (E + 2))).trans_lt hm
  refine ⟨(E + 1) * m, ?_⟩
  have h2 := Nat.pow_le_pow_left
    ((by nlinarith : (E + 1) * m + 1 ≤ (E + 2) * (m + 1)).trans hmE.le) E
  have hC : C < 2 ^ m := (Nat.le_mul_of_pos_right _ (Nat.succ_pos m)).trans_lt
    ((Nat.mul_le_mul_right _ (Nat.le_succ C)).trans_lt hmC)
  calc C * ((E + 1) * m + 1) ^ E < 2 ^ m * (2 ^ m) ^ E :=
        (Nat.mul_lt_mul_of_pos_right hC (Nat.pow_pos (Nat.succ_pos _))).trans_le
          (Nat.mul_le_mul_left _ h2)
    _ = 2 ^ ((E + 1) * m) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
private theorem not_fptParsimonious_of_poly_bound {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {κ : α → ℕ} {κB : β → ℕ} {f : α → ℕ} {g : β → ℕ}
    (hgb : ∀ y, g y ≤ ((encB y).length + 1) ^ κB y) (K C e : ℕ) (a : ℕ → α)
    (hκ : ∀ n, κ (a n) ≤ K) (hlen : ∀ n, (enc (a n)).length ≤ C * (n + 1) ^ e)
    (hf : ∀ n, 2 ^ n ≤ f (a n)) : ¬ FPTParsimoniousReducible enc encB κ κB f g := by
  rintro ⟨r, hparam, hr, _, hbound, hpres⟩
  obtain ⟨F, c, _, hlen_r⟩ := hr.exists_output_length_bound
  let M := ∑ j ∈ Finset.range (K + 1), F j; let W := ∑ j ∈ Finset.range (K + 1), hparam j
  have hM (n : ℕ) : F (κ (a n)) ≤ M := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hκ n)))
  have hW (n : ℕ) : κB (r (a n)) ≤ W := (hbound (a n)).trans <| Finset.single_le_sum
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hκ n)))
  let B := M * (C + 1) ^ c + 1
  have hpoly (n : ℕ) : (encB (r (a n))).length + 1 ≤ B * (n + 1) ^ (e * c) := by
    have h2 : (enc (a n)).length + 1 ≤ (C + 1) * (n + 1) ^ e :=
      (Nat.add_le_add (hlen n) (Nat.one_le_pow e _ (Nat.succ_pos n))).trans_eq
        (by rw [Nat.add_mul, Nat.one_mul])
    have h1 : (encB (r (a n))).length ≤ M * (C + 1) ^ c * (n + 1) ^ (e * c) :=
      ((hlen_r (a n)).trans (Nat.mul_le_mul (hM n) (Nat.pow_le_pow_left h2 c))).trans_eq
        (by rw [Nat.mul_pow, ← Nat.pow_mul, mul_assoc])
    exact (Nat.add_le_add h1 (Nat.one_le_pow _ _ (Nat.succ_pos n))).trans_eq
      (by dsimp [B]; rw [Nat.add_mul, Nat.one_mul])
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_two_pow (B ^ W) (e * c * W)
  have hup : 2 ^ n₀ ≤ B ^ W * (n₀ + 1) ^ (e * c * W) :=
    calc 2 ^ n₀ ≤ f (a n₀) := hf n₀
      _ = g (r (a n₀)) := hpres (a n₀)
      _ ≤ ((encB (r (a n₀))).length + 1) ^ κB (r (a n₀)) := hgb _
      _ ≤ ((encB (r (a n₀))).length + 1) ^ W := Nat.pow_le_pow_right (Nat.succ_pos _) (hW n₀)
      _ ≤ (B * (n₀ + 1) ^ (e * c)) ^ W := Nat.pow_le_pow_left (hpoly n₀) W
      _ = B ^ W * (n₀ + 1) ^ (e * c * W) := by rw [Nat.mul_pow, ← Nat.pow_mul]
  exact Nat.not_lt.mpr hup hn₀
/-- **Unconditional non-membership in `#W[t]` (parsimonious)**. -/
theorem not_mem_sharpW_of_two_pow_le {α : Type} {enc : α ↪ List Bool} {κ : α → ℕ} {f : α → ℕ}
    (t : ℕ) (K C e : ℕ) (a : ℕ → α) (hκ : ∀ n, κ (a n) ≤ K)
    (hlen : ∀ n, (enc (a n)).length ≤ C * (n + 1) ^ e) (hf : ∀ n, 2 ^ n ≤ f (a n)) :
    f ∉ SharpW t enc κ := by
  rintro ⟨d, hred⟩
  exact not_fptParsimonious_of_poly_bound (fun x ↦ by
    rw [wcsBoundedParam_apply]
    exact (sharpWCS_le_pow t d x).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (numInputs_le_length_encWCSUnary x.val.val) 1) _))
    K C e a hκ hlen hf hred
/-- **Unconditional non-reducibility to `SharpWeightedCircuitSAT` (parsimonious)**. -/
theorem not_parsimonious_sharpWeightedCircuitSAT_of_two_pow_le {α : Type} {enc : α ↪ List Bool}
    {κ : α → ℕ} {f : α → ℕ} (K C e : ℕ) (a : ℕ → α) (hκ : ∀ n, κ (a n) ≤ K)
    (hlen : ∀ n, (enc (a n)).length ≤ C * (n + 1) ^ e) (hf : ∀ n, 2 ^ n ≤ f (a n)) :
    ¬ FPTParsimoniousReducible enc encWCSUnary κ wcsParam f SharpWeightedCircuitSAT :=
  not_fptParsimonious_of_poly_bound (fun x ↦ by
    rw [wcsParam_apply]
    exact (sharpWeightedCircuitSAT_le_pow x).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (numInputs_le_length_encWCSUnary x) 1) _))
    K C e a hκ hlen hf
end Counting
end PaperLib.Complexity
