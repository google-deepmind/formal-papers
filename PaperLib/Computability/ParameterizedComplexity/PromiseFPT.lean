module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Computability.Partrec
public import PaperLib.Computability.Complexity.Clique
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Computability.ParameterizedComplexity.Basic
public import PaperLib.Computability.ParameterizedComplexity.WHierarchy

import Mathlib.Algebra.Polynomial.Eval.Degree
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Parameterized Promise Problems and FPT-Promise Reductions

This module lifts the fixed-parameter tractability classes and reductions of
`PaperLib.Computability.ParameterizedComplexity.Basic` and
`PaperLib.Computability.ParameterizedComplexity.WHierarchy` to promise problems via
`PaperLib.Computability.promiseClass`.

## Main definitions

* `PaperLib.Computability.PromiseProblem`: a promise problem `(yes, no)` with disjoint sets.
* `PaperLib.Computability.PromiseFPT`: the lift `promiseClass (FPT ea κ)` of `FPT` to promise
  problems.
* `PaperLib.Computability.FPTPromiseReducible`: parameterized fpt-time reductions between promise
  problems mapping yes-instances to yes-instances and no-instances to no-instances while bounding
  the output parameter by a computable function of the input parameter.
* `PaperLib.Computability.FPTPromiseHard`: hardness of a parameterized promise problem for a
  parameterized decision class under `FPTPromiseReducible`.
* `PaperLib.Computability.W1PromiseHard`: `W[1]`-hardness of a parameterized promise problem.

## Main results

* `PaperLib.Computability.computableInFPTTime_of_computableInPolyTime_pad`: any polynomial-time
  function on padded pairs `(a, 2 ^ ν a)` with `ν a ≤ h (κ a)` (`Computable h`) is computable in
  fpt time.
* `PaperLib.Computability.mem_promiseFPT_iff`: Goldreich-style characterization of `PromiseFPT`
  by fpt-time functions solving the promise problem.
* `PaperLib.Computability.FPTPromiseReducible.refl`, `.trans`, `.of_subset`,
  `.of_computableInPolyTime`, `.of_computableInPolyTime_pad`, `.mem_promiseFPT`: closure and
  composition properties of fpt-promise reductions.
* `PaperLib.Computability.FPTPromiseHard.subset_FPT`, `.not_mem_promiseFPT`: hardness transfer
  and separation consequences.
* `PaperLib.Computability.w1PromiseHard_of_fptPromiseReducible_clique`,
  `PaperLib.Computability.W1PromiseHard.not_mem_promiseFPT_of_W_one_ne_FPT`: `W[1]`-hardness via
  `cliqueLanguage` and separation under `W[1] ≠ FPT`.

## References

* M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*, Springer, 2015, Chapter 13.
* O. Goldreich, *On promise problems: a survey*, Theoretical Computer Science, Lecture Notes in
  Computer Science 3895 (2006), 254–290.
-/

public section

namespace PaperLib.Computability

open _root_.Computability Turing StateTransition

/-! ### Promise Problems and Class Lifts -/

/-- A promise problem over `α` consists of disjoint `yes` and `no` instance sets. -/
@[ext]
structure PromiseProblem (α : Type) where
  /-- Yes-instances. -/
  yes : Set α
  /-- No-instances. -/
  no : Set α
  /-- Disjointness of yes- and no-instances. -/
  disjoint : Disjoint yes no

namespace PromiseProblem

/-- View a decision problem `A : Set α` as a promise problem with `no = Aᶜ`. -/
@[expose] def ofSet {α : Type} (A : Set α) : PromiseProblem α where
  yes := A
  no := Aᶜ
  disjoint := disjoint_compl_right

/-- Complement of a promise problem, swapping `yes` and `no`. -/
instance {α : Type} : Compl (PromiseProblem α) where
  compl Q := ⟨Q.no, Q.yes, Q.disjoint.symm⟩

/-- A Boolean function `g : α → Bool` solves `Q` when it outputs `true` on `Q.yes` and `false` on
`Q.no`. -/
@[expose] def SolvedBy {α : Type} (Q : PromiseProblem α) (g : α → Bool) : Prop :=
  (∀ a ∈ Q.yes, g a = true) ∧ (∀ a ∈ Q.no, g a = false)

end PromiseProblem

/-- Lift a decision-problem class `𝒞 : Set (Set α)` to promise problems: `Q` belongs to
`promiseClass 𝒞` if some language `A ∈ 𝒞` separates `Q.yes` from `Q.no`. -/
@[expose] def promiseClass {α : Type} (𝒞 : Set (Set α)) : Set (PromiseProblem α) :=
  {Q | ∃ A ∈ 𝒞, Q.yes ⊆ A ∧ Q.no ⊆ Aᶜ}

private theorem promiseClass_mono {α : Type} {𝒞₁ 𝒞₂ : Set (Set α)} (h : 𝒞₁ ⊆ 𝒞₂) :
    promiseClass 𝒞₁ ⊆ promiseClass 𝒞₂ :=
  fun _ ⟨A, hA, hy, hn⟩ ↦ ⟨A, h hA, hy, hn⟩

private theorem ofSet_mem_promiseClass {α : Type} {𝒞 : Set (Set α)} {A : Set α} :
    PromiseProblem.ofSet A ∈ promiseClass 𝒞 ↔ A ∈ 𝒞 := by
  constructor
  · rintro ⟨B, hB, hy, hn⟩
    have hEq : B = A := Set.Subset.antisymm (fun x hx ↦ by_contra fun hnx ↦ hn hnx hx) hy
    exact hEq ▸ hB
  · intro hA
    exact ⟨A, hA, Set.Subset.rfl, Set.Subset.rfl⟩

private theorem compl_mem_promiseClass {α : Type} {𝒞 : Set (Set α)}
    (hcompl : ∀ A ∈ 𝒞, Aᶜ ∈ 𝒞) {Q : PromiseProblem α} (hQ : Q ∈ promiseClass 𝒞) :
    Qᶜ ∈ promiseClass 𝒞 := by
  obtain ⟨A, hA, hy, hn⟩ := hQ
  refine ⟨Aᶜ, hcompl A hA, hn, ?_⟩
  change Q.yes ⊆ Aᶜᶜ
  simpa [compl_compl] using hy

private theorem mem_promiseClass_iff_solvedBy {α : Type} {𝒞 : Set (Set α)}
    {Pdec : (α → Bool) → Prop}
    (hchar : ∀ A : Set α, A ∈ 𝒞 ↔ ∃ g : α → Bool, (∀ a, a ∈ A ↔ g a = true) ∧ Pdec g)
    {Q : PromiseProblem α} :
    Q ∈ promiseClass 𝒞 ↔ ∃ g : α → Bool, Pdec g ∧ Q.SolvedBy g := by
  constructor
  · rintro ⟨A, hA, hy, hn⟩
    obtain ⟨g, hgA, hgP⟩ := (hchar A).mp hA
    refine ⟨g, hgP, fun a ha ↦ (hgA a).mp (hy ha), fun a ha ↦ ?_⟩
    exact Bool.eq_false_iff.mpr fun ht ↦ hn ha ((hgA a).mpr ht)
  · rintro ⟨g, hgP, hy, hn⟩
    refine ⟨{a | g a = true}, (hchar _).mpr ⟨g, fun _ ↦ Iff.rfl, hgP⟩, hy, fun a ha hgt ↦ ?_⟩
    exact Bool.false_ne_true ((hn a ha).symm.trans hgt)

/-- Polynomial-time decision class as a set of languages. -/
@[expose] def PClass {α αΓ : Type} (ea : α → List αΓ) : Set (Set α) := {A | InP ea A}

/-- Fixed-parameter tractable decision class as a set of languages. -/
@[expose] def FPT {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) : Set (Set α) := {A | InFPT ea κ A}

/-- Level-`t` class `W[t]` as a set of languages. -/
@[expose] def W (t : ℕ) {α αΓ : Type} (ea : α → List αΓ) (κ : α → ℕ) : Set (Set α) :=
  {A | InW t ea κ A}

/-- Polynomial-time promise problems. -/
@[expose] def PromiseP {α αΓ : Type} (ea : α → List αΓ) : Set (PromiseProblem α) :=
  promiseClass (PClass ea)

/-! ### Unary Exponential Doubling Machine (`n ↦ 2 ^ n`) -/

private lemma cfg_ext_aux {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma iter_step_aux {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ} {m : ℕ}
    (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  refine ⟨s + 1, Nat.add_le_add_right hs 1, ?_⟩
  rw [Function.iterate_succ_apply]
  change (flip bind f)^[s] (f c) = d
  rw [hstep, hev]

private lemma iter_trans_aux {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩
  rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

private def pow2Prog : Fin 4 → TM2.Stmt (fun _ : Fin 3 ↦ Unit) (Fin 4) (Option Unit)
  | 0 => .push 1 (fun _ ↦ ()) (.goto fun _ ↦ 1)
  | 1 => .pop 0 (fun _ o ↦ o)
      (.branch Option.isSome (.load (fun _ ↦ none) (.goto fun _ ↦ 2))
        (.load (fun _ ↦ none) .halt))
  | 2 => .pop 1 (fun _ o ↦ o)
      (.branch Option.isSome
        (.push 2 (fun _ ↦ ()) (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
        (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
  | 3 => .pop 2 (fun _ o ↦ o)
      (.branch Option.isSome
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
        (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))

private def pow2Cfg (l : Option (Fin 4)) (s0 s1 s2 : List Unit) :
    TM2.Cfg (fun _ : Fin 3 ↦ Unit) (Fin 4) (Option Unit) :=
  ⟨l, none, fun | 0 => s0 | 1 => s1 | 2 => s2⟩

private lemma pow2_phase2 (s0 : List Unit) (a b : ℕ) :
    ∃ s ≤ a + 1, (flip bind (TM2.step pow2Prog))^[s]
      (some (pow2Cfg (some 2) s0 (List.replicate a ()) (List.replicate b ()))) =
      some (pow2Cfg (some 3) s0 [] (List.replicate (2 * a + b) ())) := by
  induction a generalizing b with
  | zero =>
    refine iter_step_aux ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact congrArg some (cfg_ext_aux rfl rfl fun k ↦ by
      fin_cases k <;> simp [pow2Prog, pow2Cfg, TM2.stepAux])
  | succ a ih =>
    have hstep : TM2.step pow2Prog
        (pow2Cfg (some 2) s0 (List.replicate (a + 1) ()) (List.replicate b ())) =
        some (pow2Cfg (some 2) s0 (List.replicate a ()) (List.replicate (b + 2) ())) := by
      refine congrArg some (cfg_ext_aux rfl rfl fun k ↦ ?_)
      fin_cases k <;> simp [pow2Prog, pow2Cfg, TM2.stepAux, List.replicate_succ]
    have hnext := ih (b + 2)
    rw [show 2 * a + (b + 2) = 2 * (a + 1) + b by omega] at hnext
    simpa only [show a + 1 + 1 = (a + 1) + 1 by omega] using iter_step_aux hstep hnext

private lemma pow2_phase3 (s0 : List Unit) (a b : ℕ) :
    ∃ s ≤ a + 1, (flip bind (TM2.step pow2Prog))^[s]
      (some (pow2Cfg (some 3) s0 (List.replicate b ()) (List.replicate a ()))) =
      some (pow2Cfg (some 1) s0 (List.replicate (a + b) ()) []) := by
  induction a generalizing b with
  | zero =>
    refine iter_step_aux ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact congrArg some (cfg_ext_aux rfl rfl fun k ↦ by
      fin_cases k <;> simp [pow2Prog, pow2Cfg, TM2.stepAux])
  | succ a ih =>
    have hstep : TM2.step pow2Prog
        (pow2Cfg (some 3) s0 (List.replicate b ()) (List.replicate (a + 1) ())) =
        some (pow2Cfg (some 3) s0 (List.replicate (b + 1) ()) (List.replicate a ())) := by
      refine congrArg some (cfg_ext_aux rfl rfl fun k ↦ ?_)
      fin_cases k <;> simp [pow2Prog, pow2Cfg, TM2.stepAux, List.replicate_succ]
    have hnext := ih (b + 1)
    rw [show a + (b + 1) = (a + 1) + b by omega] at hnext
    exact iter_step_aux hstep hnext

private lemma pow2_loop (n m : ℕ) :
    ∃ s ≤ 6 * m * (2 ^ n - 1) + 3 * n + 1, (flip bind (TM2.step pow2Prog))^[s]
      (some (pow2Cfg (some 1) (List.replicate n ()) (List.replicate m ()) [])) =
      some (pow2Cfg none [] (List.replicate (m * 2 ^ n) ()) []) := by
  induction n generalizing m with
  | zero =>
    refine iter_step_aux ?_ ⟨0, Nat.zero_le _, rfl⟩
    exact congrArg some (cfg_ext_aux rfl rfl fun k ↦ by
      fin_cases k <;> simp [pow2Prog, pow2Cfg, TM2.stepAux])
  | succ n ih =>
    have hstep1 : TM2.step pow2Prog
        (pow2Cfg (some 1) (List.replicate (n + 1) ()) (List.replicate m ()) []) =
        some (pow2Cfg (some 2) (List.replicate n ()) (List.replicate m ()) []) := by
      refine congrArg some (cfg_ext_aux rfl rfl fun k ↦ ?_)
      fin_cases k <;> simp [pow2Prog, pow2Cfg, TM2.stepAux, List.replicate_succ]
    have h2 := pow2_phase2 (List.replicate n ()) m 0
    simp only [add_zero] at h2
    have h3 := pow2_phase3 (List.replicate n ()) (2 * m) 0
    simp only [add_zero] at h3
    have hrec := ih (2 * m)
    rw [show 2 * m * 2 ^ n = m * 2 ^ (n + 1) by ring] at hrec
    have hcomb := iter_step_aux hstep1 (iter_trans_aux h2 (iter_trans_aux h3 hrec))
    rcases hcomb with ⟨s, hs, hev⟩
    refine ⟨s, hs.trans ?_, hev⟩
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    have hmul : 6 * (2 * m) * (2 ^ n - 1) + 6 * m = 6 * m * (2 ^ (n + 1) - 1) := by
      zify [hpow, hpow1]; ring
    omega

private noncomputable def pow2UnaryTM :
    TM2ComputableInParamTime unaryUnit unaryUnit (fun n ↦ 9 * 2 ^ n + 2) (fun n ↦ 2 ^ n) :=
  let tm₀ : FinTM2 :=
    { K := Fin 3, k₀ := 0, k₁ := 1, Γ := fun _ ↦ Unit, Λ := Fin 4, main := 0,
      σ := Option Unit, initialState := none, m := pow2Prog }
  { tm := tm₀
    inputAlphabet := Equiv.refl Unit
    outputAlphabet := Equiv.refl Unit
    outputsFun := fun n ↦ by
      have h0 : TM2.step pow2Prog (pow2Cfg (some 0) (List.replicate n ()) [] []) =
          some (pow2Cfg (some 1) (List.replicate n ()) (List.replicate 1 ()) []) :=
        congrArg some (cfg_ext_aux rfl rfl fun k ↦ by fin_cases k <;> rfl)
      have hloop := pow2_loop n 1
      simp only [mul_one, one_mul] at hloop
      have hall := iter_step_aux h0 hloop
      have hinit : initList tm₀ ((unaryUnit n).map (Equiv.refl Unit).invFun) =
          pow2Cfg (some 0) (List.replicate n ()) [] [] :=
        cfg_ext_aux rfl rfl fun k ↦ by
          fin_cases k <;> simp [initList, tm₀, pow2Cfg, unaryUnit_def]
      have hhalt : haltList tm₀ ((unaryUnit (2 ^ n)).map (Equiv.refl Unit).invFun) =
          pow2Cfg none [] (List.replicate (2 ^ n) ()) [] :=
        cfg_ext_aux rfl rfl fun k ↦ by
          fin_cases k <;> simp [haltList, tm₀, pow2Cfg, unaryUnit_def]
      refine ⟨⟨Classical.choose hall, ?_⟩, (Classical.choose_spec hall).1.trans ?_⟩
      · change (flip bind (TM2.step pow2Prog))^[Classical.choose hall]
          (some (initList tm₀ ((unaryUnit n).map (Equiv.refl Unit).invFun))) =
          some (haltList tm₀ ((unaryUnit (2 ^ n)).map (Equiv.refl Unit).invFun))
        rw [hinit, hhalt]
        exact (Classical.choose_spec hall).2
      · have hnlt : n < 2 ^ n := Nat.lt_two_pow_self
        omega }

/-! ### FPT-Time Computability via Unary Padding -/

private lemma le_sum_range_succ_aux (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    f a ≤ ∑ j ∈ Finset.range (b + 1), f j :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

private lemma computable_pow2 : Computable (fun n : ℕ ↦ 2 ^ n) := by
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) ↦ 2 * p.2) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.snd)
  refine (Computable.nat_rec Computable.id (Computable.const 1) hstep).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (2 * ·) ih).trans (pow_succ' 2 n).symm

private lemma computable_sum_range_succ {f : ℕ → ℕ} (hf : Computable f) :
    Computable (fun k ↦ ∑ j ∈ Finset.range (k + 1), f j) := by
  have hstep : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) ↦ p.2 + f (p.1 + 1)) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd)))
  refine (Computable.nat_rec Computable.id (Computable.const (f 0)) hstep).of_eq fun k ↦ ?_
  induction k with
  | zero => simp
  | succ k ih => exact (congrArg (· + f (k + 1)) ih).trans (Finset.sum_range_succ f (k + 1)).symm

/-- **FPT time by unary padding.** If `f` is polynomial-time on pairs `(a, N)` with `N` in unary,
and `ν` is computable in unary in polynomial time with `ν a ≤ h (κ a)` for some computable
function `h : ℕ → ℕ`, then `a ↦ f (a, 2 ^ ν a)` is computable in fpt time with respect to `κ`. -/
theorem computableInFPTTime_of_computableInPolyTime_pad {α β αΓ βΓ : Type} [Finite αΓ]
    {encA : α → List αΓ} {encB : β → List βΓ} {κ : α → ℕ}
    {f : α × ℕ → β} {ν : α → ℕ} {h : ℕ → ℕ}
    (hf : ComputableInPolyTime (encodeProdList encA unaryUnit) encB f)
    (hν : ComputableInPolyTime encA unaryUnit ν) (hh : Computable h)
    (hνκ : ∀ a, ν a ≤ h (κ a)) :
    ComputableInFPTTime encA encB κ (fun a ↦ f (a, 2 ^ ν a)) := by
  have hpow : ComputableInFPTTime encA unaryUnit κ (fun a ↦ 2 ^ ν a) := by
    rcases computableInPolyTime_iff.mp hν with ⟨Mν⟩
    let M := (TM2ComputableInParamTime.of_polyTime Mν).comp pow2UnaryTM
    let p : Polynomial ℕ := Mν.time + Polynomial.C 2 * Mν.outputBoundPoly + Polynomial.C 10
    refine computableInFPTTime_iff_exists_poly.mpr
      ⟨fun k ↦ 9 * 2 ^ (h k) + 1, p,
        Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 9) (computable_pow2.comp hh))
          (Computable.const 1),
        ⟨M.mono fun a ↦ ?_⟩⟩
    have hlen : (unaryUnit (ν a)).length ≤ Mν.outputBoundPoly.eval (encA a).length :=
      Mν.length_output_le a
    have h2le : 9 * 2 ^ ν a ≤ 9 * 2 ^ h (κ a) :=
      Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right (by omega) (hνκ a))
    have hp1 : 1 ≤ p.eval (encA a).length := by
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
    have hmul : 9 * 2 ^ h (κ a) ≤ 9 * 2 ^ h (κ a) * p.eval (encA a).length :=
      Nat.le_mul_of_pos_right _ hp1
    have hp_ge : Mν.time.eval (encA a).length + 2 * (unaryUnit (ν a)).length + 4 ≤
        p.eval (encA a).length := by
      simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
    calc Mν.time.eval (encA a).length + 2 * (unaryUnit (ν a)).length + 2 + (9 * 2 ^ ν a + 2)
        = (Mν.time.eval (encA a).length + 2 * (unaryUnit (ν a)).length + 4) + 9 * 2 ^ ν a := by
          omega
      _ ≤ p.eval (encA a).length + 9 * 2 ^ h (κ a) * p.eval (encA a).length :=
          Nat.add_le_add hp_ge (h2le.trans hmul)
      _ = (9 * 2 ^ h (κ a) + 1) * p.eval (encA a).length := by ring
  have hpair : ComputableInFPTTime encA (encodeProdList encA unaryUnit) κ
      (fun a ↦ (a, 2 ^ ν a)) :=
    (computableInPolyTime_id encA).computableInFPTTime.prodMk hpow
  exact hpair.comp (hf.computableInFPTTime (κ := fun _ ↦ 0))
    ⟨fun _ ↦ 0, Computable.const 0, fun _ ↦ le_rfl⟩

/-! ### The Class `PromiseFPT` -/

section PromiseFPT

variable {α αΓ : Type} {enc : α → List αΓ} {κ κ' : α → ℕ} {Q : PromiseProblem α}

/-- The parameterized promise problems solvable in fixed-parameter tractable time with respect to
encoding `enc` and parameter `κ`: the lift `promiseClass (FPT enc κ)` of `FPT`. -/
def PromiseFPT (enc : α → List αΓ) (κ : α → ℕ) : Set (PromiseProblem α) :=
  promiseClass (FPT enc κ)

/-- **Goldreich-style characterization of `PromiseFPT`**: a promise problem belongs to
`PromiseFPT enc κ` iff some function computable in fpt time solves it. -/
theorem mem_promiseFPT_iff :
    Q ∈ PromiseFPT enc κ ↔
      ∃ g : α → Bool, ComputableInFPTTime enc encodeBool κ g ∧ Q.SolvedBy g :=
  mem_promiseClass_iff_solvedBy fun _ ↦ inFPT_iff

/-- A parameterized decision problem belongs to `PromiseFPT` iff it belongs to `FPT`. -/
@[simp]
theorem ofSet_mem_promiseFPT {A : Set α} :
    PromiseProblem.ofSet A ∈ PromiseFPT enc κ ↔ A ∈ FPT enc κ :=
  ofSet_mem_promiseClass

/-- Enlarging the parameter via a computable bounding function preserves membership in
`PromiseFPT`. -/
theorem PromiseFPT.mono {h : ℕ → ℕ} (hh : Computable h) (hκ : ∀ a, κ a ≤ h (κ' a)) :
    PromiseFPT enc κ ⊆ PromiseFPT enc κ' := by
  refine promiseClass_mono fun A hA ↦ ?_
  rcases inFPT_iff.mp hA with ⟨d, hdA, hdF⟩
  rcases computableInFPTTime_iff.mp hdF with ⟨g, c, hg, ⟨M⟩⟩
  refine inFPT_iff.mpr ⟨d, hdA, computableInFPTTime_iff.mpr
    ⟨fun k ↦ ∑ j ∈ Finset.range (h k + 1), g j, c,
      (computable_sum_range_succ hg).comp hh, ⟨M.mono fun a ↦ ?_⟩⟩⟩
  exact Nat.mul_le_mul_right _ (le_sum_range_succ_aux g (hκ a))

/-- Every problem in `PromiseP` belongs to `PromiseFPT` for every parameter. -/
theorem PromiseP_subset_promiseFPT : PromiseP enc ⊆ PromiseFPT enc κ :=
  promiseClass_mono fun _ hA ↦ InP.inFPT hA

/-- For a uniformly bounded parameter, `PromiseFPT` coincides with `PromiseP`. -/
theorem promiseFPT_eq_promiseP_of_le {K : ℕ} (hκ : ∀ a, κ a ≤ K) :
    PromiseFPT enc κ = PromiseP enc := by
  have hEq : FPT enc κ = PClass enc := by
    ext A
    refine ⟨fun hA ↦ ?_, fun hA ↦ InP.inFPT hA⟩
    rcases inFPT_iff.mp hA with ⟨d, hdA, hdF⟩
    rcases computableInFPTTime_iff.mp hdF with ⟨g, c, _, ⟨M⟩⟩
    refine inP_iff.mpr ⟨d, hdA, ?_⟩
    let C : ℕ := ∑ j ∈ Finset.range (K + 1), g j
    refine computableInPolyTime_iff.mpr
      ⟨{ toTM2ComputableAux := M.toTM2ComputableAux
         time := Polynomial.C C * (Polynomial.X + 1) ^ c
         outputsFun := fun a ↦ (M.outputsFun a).mono ?_ }⟩
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using
      Nat.mul_le_mul_right _ (le_sum_range_succ_aux g (hκ a))
  rw [PromiseFPT, hEq, PromiseP]

/-- `PromiseFPT` is closed under complementation of promise problems. -/
theorem compl_mem_promiseFPT (hQ : Q ∈ PromiseFPT enc κ) : Qᶜ ∈ PromiseFPT enc κ :=
  compl_mem_promiseClass (fun _ hA ↦ InFPT.compl hA) hQ

end PromiseFPT

/-! ### FPT-Promise Reductions -/

section Reduction

/-- Function computable in FPT time with a computable parameter bound. -/
@[expose] def ComputableInFPTWithParam {α β αΓ βΓ : Type}
    (encA : α → List αΓ) (encB : β → List βΓ) (κA : α → ℕ) (κB : β → ℕ) (f : α → β) : Prop :=
  ComputableInFPTTime encA encB κA f ∧ ∃ h : ℕ → ℕ, Computable h ∧ ∀ a, κB (f a) ≤ h (κA a)

/-- **Parameterized fpt-time reduction between promise problems**: `X` fpt-reduces to `Y` if some
function `f` computable in fpt time with respect to `κA` bounds `κB (f a)` by a computable function
of `κA a` and maps `X.yes` into `Y.yes` and `X.no` into `Y.no`. -/
def FPTPromiseReducible {α β αΓ βΓ : Type} (encA : α → List αΓ) (encB : β → List βΓ)
    (κA : α → ℕ) (κB : β → ℕ) (X : PromiseProblem α) (Y : PromiseProblem β) : Prop :=
  ∃ f : α → β, ComputableInFPTWithParam encA encB κA κB f ∧
    Set.MapsTo f X.yes Y.yes ∧ Set.MapsTo f X.no Y.no

variable {α β γ αΓ βΓ γΓ : Type}
  {encA : α → List αΓ} {encB : β → List βΓ} {encC : γ → List γΓ}
  {κA : α → ℕ} {κB : β → ℕ} {κC : γ → ℕ}
  {X : PromiseProblem α} {Y Y' : PromiseProblem β} {Z : PromiseProblem γ}

/-- On decision problems, fpt-promise reductions coincide with `FPTReducible`. -/
theorem fptPromiseReducible_ofSet_iff {A : Set α} {B : Set β} :
    FPTPromiseReducible encA encB κA κB (PromiseProblem.ofSet A) (PromiseProblem.ofSet B) ↔
      FPTReducible encA encB κA κB A B := by
  constructor
  · rintro ⟨f, ⟨hf, h, hh, hκ⟩, hyes, hno⟩
    exact fptReducible_iff.mpr ⟨f, h, hf, hh, hκ, fun a ↦
      ⟨fun ha ↦ hyes ha, fun hfa ↦ by_contra fun ha ↦ hno ha hfa⟩⟩
  · intro hred
    rcases fptReducible_iff.mp hred with ⟨f, h, hf, hh, hκ, hAB⟩
    exact ⟨f, ⟨hf, h, hh, hκ⟩, fun a ha ↦ (hAB a).mp ha, fun a ha hfa ↦ ha ((hAB a).mpr hfa)⟩

/-- Every parameterized promise problem fpt-reduces to itself. -/
theorem FPTPromiseReducible.refl [Finite αΓ] (encA : α → List αΓ) (κA : α → ℕ)
    (X : PromiseProblem α) :
    FPTPromiseReducible encA encA κA κA X X :=
  ⟨id, ⟨(computableInPolyTime_id encA).computableInFPTTime, id, Computable.id, fun _ ↦ le_rfl⟩,
    Set.mapsTo_id _, Set.mapsTo_id _⟩

/-- Parameterized fpt-promise reductions compose. -/
theorem FPTPromiseReducible.trans
    (hXY : FPTPromiseReducible encA encB κA κB X Y)
    (hYZ : FPTPromiseReducible encB encC κB κC Y Z) :
    FPTPromiseReducible encA encC κA κC X Z := by
  rcases hXY with ⟨f, ⟨hf, h₁, hh₁, hκ₁⟩, hfyes, hfno⟩
  rcases hYZ with ⟨g, ⟨hg, h₂, hh₂, hκ₂⟩, hgyes, hgno⟩
  exact ⟨g ∘ f, ⟨hf.comp hg ⟨h₁, hh₁, hκ₁⟩,
    fun k ↦ ∑ j ∈ Finset.range (h₁ k + 1), h₂ j,
    (computable_sum_range_succ hh₂).comp hh₁,
    fun a ↦ (hκ₂ (f a)).trans (le_sum_range_succ_aux h₂ (hκ₁ a))⟩,
    hgyes.comp hfyes, hgno.comp hfno⟩

/-- Enlarging the target promise yields an fpt-promise reduction via the identity. -/
theorem FPTPromiseReducible.of_subset [Finite βΓ] (hyes : Y.yes ⊆ Y'.yes) (hno : Y.no ⊆ Y'.no) :
    FPTPromiseReducible encB encB κB κB Y Y' :=
  ⟨id, ⟨(computableInPolyTime_id encB).computableInFPTTime, id, Computable.id, fun _ ↦ le_rfl⟩,
    fun _ h ↦ hyes h, fun _ h ↦ hno h⟩

/-- A polynomial-time map bounding the parameter via a computable function and preserving yes/no
instances is an fpt-promise reduction. -/
theorem FPTPromiseReducible.of_computableInPolyTime {f : α → β}
    (hf : ComputableInPolyTime encA encB f) {h : ℕ → ℕ} (hh : Computable h)
    (hκ : ∀ a, κB (f a) ≤ h (κA a))
    (hyes : Set.MapsTo f X.yes Y.yes) (hno : Set.MapsTo f X.no Y.no) :
    FPTPromiseReducible encA encB κA κB X Y :=
  ⟨f, ⟨hf.computableInFPTTime, h, hh, hκ⟩, hyes, hno⟩

/-- A polynomial-time map on padded inputs `(a, 2 ^ ν a)` with `ν a ≤ hν (κA a)` bounding the
target parameter and preserving yes/no instances is an fpt-promise reduction. -/
theorem FPTPromiseReducible.of_computableInPolyTime_pad [Finite αΓ] {f : α × ℕ → β} {ν : α → ℕ}
    {hν hκ : ℕ → ℕ}
    (hf : ComputableInPolyTime (encodeProdList encA unaryUnit) encB f)
    (hν_poly : ComputableInPolyTime encA unaryUnit ν)
    (hhν : Computable hν) (hhκ : Computable hκ)
    (hν_le : ∀ a, ν a ≤ hν (κA a))
    (hκ_le : ∀ a, κB (f (a, 2 ^ ν a)) ≤ hκ (κA a))
    (hyes : Set.MapsTo (fun a ↦ f (a, 2 ^ ν a)) X.yes Y.yes)
    (hno : Set.MapsTo (fun a ↦ f (a, 2 ^ ν a)) X.no Y.no) :
    FPTPromiseReducible encA encB κA κB X Y :=
  ⟨fun a ↦ f (a, 2 ^ ν a),
    ⟨computableInFPTTime_of_computableInPolyTime_pad hf hν_poly hhν hν_le, hκ, hhκ, hκ_le⟩,
    hyes, hno⟩

/-- **`PromiseFPT` is closed under fpt-promise reductions.** -/
theorem FPTPromiseReducible.mem_promiseFPT
    (hXY : FPTPromiseReducible encA encB κA κB X Y) (hY : Y ∈ PromiseFPT encB κB) :
    X ∈ PromiseFPT encA κA := by
  rcases hXY with ⟨f, ⟨hf, h, hh, hκ⟩, hfyes, hfno⟩
  rcases mem_promiseFPT_iff.mp hY with ⟨g, hg, hgyes, hgno⟩
  exact mem_promiseFPT_iff.mpr ⟨g ∘ f, hf.comp hg ⟨h, hh, hκ⟩,
    fun a ha ↦ hgyes _ (hfyes ha), fun a ha ↦ hgno _ (hfno ha)⟩

/-- Contrapositive of `FPTPromiseReducible.mem_promiseFPT`. -/
theorem FPTPromiseReducible.not_mem_promiseFPT
    (hXY : FPTPromiseReducible encA encB κA κB X Y) (hX : X ∉ PromiseFPT encA κA) :
    Y ∉ PromiseFPT encB κB :=
  fun hY ↦ hX (hXY.mem_promiseFPT hY)

end Reduction

/-! ### Parameterized Hardness of Promise Problems -/

section Hardness

/-- A parameterized decision problem `B` is hard for a class `𝒞` under `FPTReducible`. -/
@[expose] def FPTHard (𝒞 : ∀ {α αΓ : Type}, (α → List αΓ) → (α → ℕ) → Set (Set α))
    {β βΓ : Type} (enc : β → List βΓ) (κ : β → ℕ) (B : Set β) : Prop :=
  ∀ ⦃α αΓ : Type⦄ (encA : α → List αΓ) (κA : α → ℕ) (A : Set α), A ∈ 𝒞 encA κA →
    FPTReducible encA enc κA κ A B

/-- A parameterized promise problem `Y` is **hard for the parameterized class `𝒞`** under
fpt-promise reductions when every problem `A ∈ 𝒞` fpt-reduces (via `ofSet A`) to `Y`. -/
def FPTPromiseHard (𝒞 : ∀ {α αΓ : Type}, (α → List αΓ) → (α → ℕ) → Set (Set α))
    {β βΓ : Type} (enc : β → List βΓ) (κ : β → ℕ) (Y : PromiseProblem β) : Prop :=
  ∀ ⦃α αΓ : Type⦄ (encA : α → List αΓ) (κA : α → ℕ) (A : Set α), A ∈ 𝒞 encA κA →
    FPTPromiseReducible encA enc κA κ (PromiseProblem.ofSet A) Y

/-- `W[1]`-hardness of a parameterized promise problem. -/
abbrev W1PromiseHard {β βΓ : Type} (enc : β → List βΓ) (κ : β → ℕ) (Y : PromiseProblem β) : Prop :=
  FPTPromiseHard (@W 1) enc κ Y

variable {𝒞 𝒟 : ∀ {α αΓ : Type}, (α → List αΓ) → (α → ℕ) → Set (Set α)}
  {α β αΓ βΓ : Type}
  {encA : α → List αΓ} {encB : β → List βΓ} {κA : α → ℕ} {κB : β → ℕ}
  {X : PromiseProblem α} {Y Y' : PromiseProblem β}

/-- On decision problems, `FPTPromiseHard` coincides with `FPTHard`. -/
theorem fptPromiseHard_ofSet_iff {B : Set β} :
    FPTPromiseHard 𝒞 encB κB (PromiseProblem.ofSet B) ↔ FPTHard 𝒞 encB κB B :=
  ⟨fun h _ _ encA κA A hA ↦ fptPromiseReducible_ofSet_iff.mp (h encA κA A hA),
    fun h _ _ encA κA A hA ↦ fptPromiseReducible_ofSet_iff.mpr (h encA κA A hA)⟩

/-- Hardness of promise problems transfers along fpt-promise reductions. -/
theorem FPTPromiseHard.trans (hX : FPTPromiseHard 𝒞 encA κA X)
    (hXY : FPTPromiseReducible encA encB κA κB X Y) :
    FPTPromiseHard 𝒞 encB κB Y :=
  fun _ _ encC κC A hA ↦ (hX encC κC A hA).trans hXY

/-- Enlarging the promise preserves hardness. -/
theorem FPTPromiseHard.mono [Finite βΓ] (hY : FPTPromiseHard 𝒞 encB κB Y)
    (hyes : Y.yes ⊆ Y'.yes) (hno : Y.no ⊆ Y'.no) :
    FPTPromiseHard 𝒞 encB κB Y' :=
  hY.trans (.of_subset hyes hno)

/-- Hardness for a larger class implies hardness for every subclass. -/
theorem FPTPromiseHard.mono_class
    (h𝒟𝒞 : ∀ {γ γΓ : Type} (enc : γ → List γΓ) (κ : γ → ℕ), 𝒟 enc κ ⊆ 𝒞 enc κ)
    (hY : FPTPromiseHard 𝒞 encB κB Y) : FPTPromiseHard 𝒟 encB κB Y :=
  fun _ _ encC κC A hA ↦ hY encC κC A (h𝒟𝒞 encC κC hA)

/-- If a `𝒞`-hard promise problem lies in `PromiseFPT`, then `𝒞 ⊆ FPT` for every encoding and
parameter. -/
theorem FPTPromiseHard.subset_FPT (hY : FPTPromiseHard 𝒞 encB κB Y)
    (hFPT : Y ∈ PromiseFPT encB κB) : 𝒞 encA κA ⊆ FPT encA κA :=
  fun _ hA ↦ ofSet_mem_promiseFPT.mp ((hY encA κA _ hA).mem_promiseFPT hFPT)

/-- If `𝒞 ≠ FPT` for some encoding and parameter while `FPT ⊆ 𝒞`, then no `𝒞`-hard promise
problem lies in `PromiseFPT`. -/
theorem FPTPromiseHard.not_mem_promiseFPT (hY : FPTPromiseHard 𝒞 encB κB Y)
    (hsub : FPT encA κA ⊆ 𝒞 encA κA) (hne : 𝒞 encA κA ≠ FPT encA κA) :
    Y ∉ PromiseFPT encB κB :=
  fun hFPT ↦ hne (Set.Subset.antisymm (hY.subset_FPT hFPT) hsub)

/-- An fpt-promise reduction from `cliqueLanguage` proves `W[1]`-hardness whenever `cliqueLanguage`
is `W[1]`-hard. -/
theorem w1PromiseHard_of_fptPromiseReducible_clique
    (hclique : IsWHard 1 encodeClique Prod.snd cliqueLanguage)
    (h : FPTPromiseReducible encodeClique encB Prod.snd κB
      (PromiseProblem.ofSet cliqueLanguage) Y) :
    W1PromiseHard encB κB Y :=
  (fptPromiseHard_ofSet_iff.mpr fun _ _ encC κC A hA ↦
    isWHard_iff_forall_inW.mp hclique encC κC A hA).trans h

/-- Under `W[1] ≠ FPT`, no `W[1]`-hard promise problem lies in `PromiseFPT`. -/
theorem W1PromiseHard.not_mem_promiseFPT_of_W_one_ne_FPT (hY : W1PromiseHard encB κB Y)
    (hW : ¬ ∀ ⦃γ γΓ : Type⦄ (enc : γ → List γΓ) (κ : γ → ℕ), W 1 enc κ = FPT enc κ) :
    Y ∉ PromiseFPT encB κB := by
  intro hFPT
  apply hW
  intro γ γΓ enc κ
  exact Set.Subset.antisymm (hY.subset_FPT hFPT) fun _ hA ↦ InFPT.inW 1 hA

end Hardness

/-! ### Sanity Example -/

private example {α αΓ : Type} [Finite αΓ] (enc : α → List αΓ) (κ : α → ℕ) :
    (PromiseProblem.ofSet (∅ : Set α)) ∈ PromiseFPT enc κ := by
  rw [ofSet_mem_promiseFPT]
  exact InFPT.empty enc κ

end PaperLib.Computability
