module

public import PaperLib.Computability.LambdaCalculus.Basic
public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Sqrt

/-!
# Lambda-Definability of Partial Recursive Functions

This module proves under standard Lean axioms that every partial recursive function
`f : ℕ →. ℕ` (and every total `Computable` function `f : ℕ → ℕ`) is $\lambda$-definable on
Church numerals with strict weak-head non-termination behavior: when `f n` is undefined, the
application `t · church n` has no weak head normal form (`Term.NoWhnf`).

The construction follows the Kleene–Scott recursion scheme (Hindley–Seldin, Theorem 4.23):
we introduce step-indexed weak head reduction (`LambdaCalculus.WhnfN`), a weak-head-exact
fixpoint combinator `LambdaCalculus.fixApp`, Scott numerals (`LambdaCalculus.scott`) with
operational evaluation semantics `LambdaCalculus.IsScottWhnf`, Church–Scott conversions
(`LambdaCalculus.churchToScott`, `LambdaCalculus.scottToChurch`), strict CPS normalization
(`LambdaCalculus.scottForce`), and strict pairing and arithmetic combinators on Scott numerals.

## Main declarations

- `LambdaCalculus.WhnfN`: exact $n$-step weak head reduction with deterministic step dropping.
- `LambdaCalculus.fixApp`: weak-head unfolding fixpoint combinator `W_H · W_H`.
- `LambdaCalculus.scottZero`, `LambdaCalculus.scottSucc`, `LambdaCalculus.scott`,
  `LambdaCalculus.IsScottWhnf`: Scott numerals and weak head evaluation predicate.
- `LambdaCalculus.churchToScott`, `LambdaCalculus.scottToChurch`: Church–Scott conversions.
- `LambdaCalculus.scottForce`, `LambdaCalculus.strictScott1`, `LambdaCalculus.strictScott2`:
  strict call-by-name CPS evaluation wrappers.
- `LambdaCalculus.addScott`, `LambdaCalculus.subScott`, `LambdaCalculus.ltScott`,
  `LambdaCalculus.mulScott`, `LambdaCalculus.natPairScott`, `LambdaCalculus.sqrtScott`,
  `LambdaCalculus.unpairLeftScott`, `LambdaCalculus.unpairRightScott`: strict arithmetic and
  Cantor pairing combinators on Scott numerals.
- `LambdaCalculus.partrecCode_scott_definable`: strict Scott-level definability for
  `Nat.Partrec.Code`.
- `LambdaCalculus.partrecCode_lambda_definable_strict`,
  `LambdaCalculus.nat_partrec_lambda_definable_strict`,
  `LambdaCalculus.nat_partrec_lambda_definable`,
  `LambdaCalculus.computable_lambda_definable`: strict and equational $\lambda$-definability
  of partial recursive and computable functions on Church numerals.
- `LambdaCalculus.exists_lambda_definable_succ`,
  `LambdaCalculus.exists_lambda_definable_none_noWhnf`: concrete positive and diverging witnesses.

## References

* Jonas Frey, *Realizability Toposes from Specifications*, arXiv:1504.06565 (2015) (source
  licensed under CC BY 3.0).
-/

public section

namespace LambdaCalculus

/-! ### Weak Head Fixed Points and Step-Indexed Reduction -/

private lemma app_closed {t u : Term} (ht : t.Closed) (hu : u.Closed) :
    (Term.app t u).Closed := (Term.closedAt_app 0 _ _).mpr ⟨ht, hu⟩
private lemma sh {d c : ℕ} {t : Term} (ht : t.Closed) : t.shift d c = t :=
  Term.shift_of_closed d c ht
private lemma su {k : ℕ} {u t : Term} (ht : t.Closed) : t.subst k u = t :=
  Term.subst_of_closed k u ht
private lemma whnfSteps_beta_eq {t u r : Term} (hr : t.subst 0 u = r) :
    WhnfSteps (.app (.lam t) u) r := hr ▸ WhnfSteps.beta t u
private lemma whnfSteps_lam2_eq {body a b r : Term}
    (hr : ((body.subst 1 (a.shift 1 0)).subst 0 b) = r) :
    WhnfSteps (.app (.app (.lam (.lam body)) a) b) r :=
  (WhnfSteps.appLeft (whnfSteps_beta_eq (r := .lam (body.subst 1 (a.shift 1 0)))
    (by simp))).trans (whnfSteps_beta_eq hr)
private lemma whnfSteps_lam3_eq {body a b c r : Term}
    (hr : (((body.subst 2 ((a.shift 1 0).shift 1 0)).subst 1 (b.shift 1 0)).subst 0 c) = r) :
    WhnfSteps (.app (.app (.app (.lam (.lam (.lam body))) a) b) c) r :=
  (WhnfSteps.appLeft (WhnfSteps.appLeft (whnfSteps_beta_eq
    (r := .lam (.lam (body.subst 2 ((a.shift 1 0).shift 1 0)))) (by simp)))).trans
      (whnfSteps_lam2_eq hr)

/-- Exact $n$-step weak head reduction `WhnfN n t u`. -/
inductive WhnfN : ℕ → Term → Term → Prop
  /-- Zero-step reflexivity. -/
  | refl (t : Term) : WhnfN 0 t t
  /-- One weak head step followed by an $n$-step reduction. -/
  | step {n : ℕ} {t u v : Term} : WhnfStep t u → WhnfN n u v → WhnfN (n + 1) t v

/-- Transitivity of step-indexed weak head reduction. -/
theorem WhnfN.trans {m n : ℕ} {t u v : Term} (h₁ : WhnfN m t u) (h₂ : WhnfN n u v) :
    WhnfN (m + n) t v := by
  induction h₁ with
  | refl => simpa using h₂
  | step s _ ih => simpa [Nat.succ_add] using WhnfN.step s (ih h₂)

/-- Embedding step-indexed weak head reduction into `WhnfSteps`. -/
theorem WhnfN.to_whnfSteps {n : ℕ} {t u : Term} (h : WhnfN n t u) : WhnfSteps t u := by
  induction h with
  | refl => exact WhnfSteps.refl _
  | step s _ ih => exact WhnfSteps.trans (WhnfSteps.single s) ih

/-- Extracting a step count from `WhnfSteps`. -/
theorem WhnfN.of_whnfSteps {t u : Term} (h : WhnfSteps t u) : ∃ n, WhnfN n t u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl _⟩
  | head s _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step s hn⟩

/-- Deterministic step subtraction: if `t →^k t'` and `t →^n λ b`, then `k ≤ n` and
`t' →^{n - k} λ b`. -/
theorem WhnfN.lam_drop {k n : ℕ} {t t' b : Term}
    (hk : WhnfN k t t') (hn : WhnfN n t (.lam b)) :
    k ≤ n ∧ WhnfN (n - k) t' (.lam b) := by
  induction hk generalizing n with
  | refl => exact ⟨Nat.zero_le n, by simpa using hn⟩
  | @step k t u t' s hk' ih =>
    cases hn with
    | refl => exact False.elim (WhnfStep.lam_false b u s)
    | step s' hn' =>
      obtain rfl := s.deterministic s'
      obtain ⟨hle, hrem⟩ := ih hn'
      exact ⟨Nat.add_le_add_right hle 1, by simpa [Nat.succ_sub_succ] using hrem⟩

/-- Explicit weak-head fixpoint term $W_H\,W_H$ where $W_H := \mathrm{combYBody}[0 := H]$. -/
def fixApp (H : Term) : Term := .app (combYBody.subst 0 H) (combYBody.subst 0 H)
/-- Definitional expansion of `fixApp`. -/
lemma fixApp_def (H : Term) :
    fixApp H = .app (combYBody.subst 0 H) (combYBody.subst 0 H) := by rfl

/-- If `H` is closed, then `fixApp H` is closed. -/
theorem fixApp_closed {H : Term} (hH : H.Closed) : (fixApp H).Closed := by
  rw [fixApp_def]; have hw := Term.closed_subst combYBody_closedAt hH; exact app_closed hw hw

/-- Weak head unfolding `combY · H →* fixApp H`. -/
theorem whnfSteps_combY_fixApp (H : Term) : WhnfSteps (.app combY H) (fixApp H) := by
  rw [combY_def, fixApp_def]
  simpa [Term.subst_app] using WhnfSteps.beta (.app combYBody combYBody) H

/-- Strictly one-step weak head unfolding `WhnfStep (fixApp H) (.app H (fixApp H))`. -/
theorem whnfStep_fixApp (H : Term) : WhnfStep (fixApp H) (.app H (fixApp H)) := by
  have h1 : combYBody.subst 0 H = .lam (.app (H.shift 1 0) (.app (.var 0) (.var 0))) := by
    simp [combYBody_def]
  have hr : (Term.app (H.shift 1 0) (.app (.var 0) (.var 0))).subst 0 (combYBody.subst 0 H) =
      .app H (fixApp H) := by simp [fixApp_def]
  have hb : WhnfStep (.app (.lam (.app (H.shift 1 0) (.app (.var 0) (.var 0))))
      (combYBody.subst 0 H)) ((Term.app (H.shift 1 0) (.app (.var 0) (.var 0))).subst 0
        (combYBody.subst 0 H)) := .beta
  rw [← h1, hr] at hb; rwa [fixApp_def]

/-- Multi-step weak head unfolding `fixApp H →* H · fixApp H`. -/
theorem whnfSteps_fixApp (H : Term) : WhnfSteps (fixApp H) (.app H (fixApp H)) :=
  WhnfSteps.single (whnfStep_fixApp H)

private lemma whnfSteps_fixApp_lam3 {F body a b r : Term}
    (hF : F = fixApp (.lam (.lam (.lam body)))) (hbody : (Term.lam (.lam (.lam body))).Closed)
    (hr : (((body.subst 2 F).subst 1 (a.shift 1 0)).subst 0 b) = r) :
    WhnfSteps (.app (.app F a) b) r := by
  subst hF; have hfc := fixApp_closed hbody
  exact (WhnfSteps.appLeft (WhnfSteps.appLeft (whnfSteps_fixApp _))).trans
    (whnfSteps_lam3_eq (by simpa [sh hfc] using hr))

/-! ### Scott Numerals and Operational Semantics -/

/-- Scott zero numeral $\lambda z s.\, z$. -/
def scottZero : Term := .lam (.lam (.var 1))
/-- Definitional expansion of `scottZero`. -/
lemma scottZero_def : scottZero = .lam (.lam (.var 1)) := by rfl
/-- `scottZero` is closed. -/
theorem scottZero_closed : scottZero.Closed := by simp [scottZero_def]
/-- Weak head elimination `scottZero · z · s →* z`. -/
theorem whnfSteps_scottZero (z s : Term) : WhnfSteps (.app (.app scottZero z) s) z := by
  rw [scottZero_def]; exact whnfSteps_lam2_eq (by simp)

/-- Scott successor combinator $\lambda p z s.\, s\, p$. -/
def scottSucc : Term := .lam (.lam (.lam (.app (.var 0) (.var 2))))
/-- Definitional expansion of `scottSucc`. -/
lemma scottSucc_def : scottSucc = .lam (.lam (.lam (.app (.var 0) (.var 2)))) := by rfl
/-- `scottSucc` is closed. -/
theorem scottSucc_closed : scottSucc.Closed := by simp [scottSucc_def]

/-- One-step weak head reduction of `scottSucc · P` for closed `P`. -/
theorem whnfStep_scottSucc {P : Term} (hP : P.Closed) :
    WhnfStep (.app scottSucc P) (.lam (.lam (.app (.var 0) P))) := by
  rw [scottSucc_def]
  have hr : (Term.lam (.lam (.app (.var 0) (.var 2)))).subst 0 P =
      .lam (.lam (.app (.var 0) P)) := by simp [sh hP]
  exact hr ▸ WhnfStep.beta

/-- Canonical ground Scott numeral encoding `n : ℕ`. -/
def scott : ℕ → Term
  | 0 => scottZero
  | n + 1 => .lam (.lam (.app (.var 0) (scott n)))
/-- Base case of `scott`. -/
@[simp] lemma scott_zero : scott 0 = scottZero := by rfl
/-- Successor case of `scott`. -/
@[simp] lemma scott_succ (n : ℕ) : scott (n + 1) = .lam (.lam (.app (.var 0) (scott n))) := by rfl

/-- Every canonical Scott numeral `scott n` is closed. -/
theorem scott_closed (n : ℕ) : (scott n).Closed := by
  induction n with
  | zero => exact scottZero_closed
  | succ n ih => exact (Term.closedAt_lam 0 _).mpr ((Term.closedAt_lam 1 _).mpr
      ((Term.closedAt_app 2 _ _).mpr ⟨by simp, ih.closedAt 2⟩))

/-- Weak head elimination of a Scott abstraction node `λ z s. s P` for closed `P`. -/
theorem whnfSteps_scott_lam {P : Term} (hP : P.Closed) (z s : Term) :
    WhnfSteps (.app (.app (.lam (.lam (.app (.var 0) P))) z) s) (.app s P) :=
  whnfSteps_lam2_eq (by simp [su hP])

/-- Operational predicate characterizing terms that weak-head evaluate to a Scott numeral `n`. -/
def IsScottWhnf : Term → ℕ → Prop
  | M, 0 => WhnfSteps M scottZero
  | M, n + 1 =>
    ∃ P : Term, P.Closed ∧ WhnfSteps M (.lam (.lam (.app (.var 0) P))) ∧ IsScottWhnf P n
/-- Zero case of `IsScottWhnf`. -/
@[simp] lemma isScottWhnf_zero (M : Term) :
    IsScottWhnf M 0 ↔ WhnfSteps M scottZero := by exact Iff.rfl
/-- Successor case of `IsScottWhnf`. -/
lemma isScottWhnf_succ (M : Term) (n : ℕ) :
    IsScottWhnf M (n + 1) ↔
      ∃ P : Term, P.Closed ∧ WhnfSteps M (.lam (.lam (.app (.var 0) P))) ∧ IsScottWhnf P n := by
  exact Iff.rfl

/-- Backward invariance of `IsScottWhnf` along `WhnfSteps`. -/
theorem IsScottWhnf.of_whnfSteps {M M' : Term} {n : ℕ}
    (h : WhnfSteps M M') (h' : IsScottWhnf M' n) : IsScottWhnf M n := by
  cases n with
  | zero => exact h.trans ((isScottWhnf_zero M').mp h')
  | succ n =>
    obtain ⟨P, hPc, hM', hP⟩ := (isScottWhnf_succ M' n).mp h'
    exact (isScottWhnf_succ M n).mpr ⟨P, hPc, h.trans hM', hP⟩

/-- Any term satisfying `IsScottWhnf M n` reaches a weak head normal form. -/
theorem IsScottWhnf.not_noWhnf {M : Term} {n : ℕ} (h : IsScottWhnf M n) : ¬ M.NoWhnf := by
  intro hno; rw [Term.noWhnf_iff] at hno
  cases n with
  | zero => have h0 := (isScottWhnf_zero M).mp h; rw [scottZero_def] at h0; exact hno _ h0
  | succ n => obtain ⟨_, _, hM, _⟩ := (isScottWhnf_succ M n).mp h; exact hno _ hM

/-- Operational Scott numerals are $\beta$-equivalent to canonical Scott numerals. -/
theorem IsScottWhnf.betaEquiv {M : Term} {n : ℕ} (h : IsScottWhnf M n) :
    BetaEquiv M (scott n) := by
  induction n generalizing M with
  | zero => exact ((isScottWhnf_zero M).mp h).betaEquiv
  | succ n ih =>
    obtain ⟨P, _, hM, hP⟩ := (isScottWhnf_succ M n).mp h; rw [scott_succ]
    exact hM.betaEquiv.trans (BetaEquiv.lam (BetaEquiv.lam (BetaEquiv.appRight (ih hP))))

private lemma scott_zero_ne_lam {M P : Term}
    (h0 : WhnfSteps M scottZero) (h1 : WhnfSteps M (.lam (.lam (.app (.var 0) P)))) : False := by
  rcases h0.linear h1 with ha | hb
  · rw [scottZero_def] at ha; cases WhnfSteps.lam_eq ha
  · have hEq := WhnfSteps.lam_eq hb; rw [scottZero_def] at hEq; cases hEq

/-- Uniqueness of the natural number represented under `IsScottWhnf`. -/
theorem IsScottWhnf.unique {M : Term} {m n : ℕ}
    (hm : IsScottWhnf M m) (hn : IsScottWhnf M n) : m = n := by
  induction m generalizing M n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨_, _, hMn, _⟩ := (isScottWhnf_succ M n).mp hn
      exact False.elim (scott_zero_ne_lam ((isScottWhnf_zero M).mp hm) hMn)
  | succ m ih =>
    obtain ⟨P, _, hPm, hP⟩ := (isScottWhnf_succ M m).mp hm
    cases n with
    | zero => exact False.elim (scott_zero_ne_lam ((isScottWhnf_zero M).mp hn) hPm)
    | succ n =>
      obtain ⟨Q, _, hQn, hQ⟩ := (isScottWhnf_succ M n).mp hn
      have hPQ : P = Q := by
        rcases hPm.linear hQn with h1 | h2
        · have hEq := WhnfSteps.lam_eq h1; cases hEq; rfl
        · have hEq := WhnfSteps.lam_eq h2; cases hEq; rfl
      subst hPQ; exact congrArg Nat.succ (ih hP hQ)

/-- Eliminating `IsScottWhnf M 0` in weak head reduction. -/
theorem IsScottWhnf.elim_zero {M : Term} (hM : IsScottWhnf M 0) (z s : Term) :
    WhnfSteps (.app (.app M z) s) z :=
  (WhnfSteps.appLeft (WhnfSteps.appLeft ((isScottWhnf_zero M).mp hM))).trans
    (whnfSteps_scottZero z s)

/-- Eliminating `IsScottWhnf M (n + 1)` in weak head reduction. -/
theorem IsScottWhnf.elim_succ {M : Term} {n : ℕ} (hM : IsScottWhnf M (n + 1)) (z s : Term) :
    ∃ P : Term, P.Closed ∧ IsScottWhnf P n ∧ WhnfSteps (.app (.app M z) s) (.app s P) := by
  obtain ⟨P, hPc, hMstep, hP⟩ := (isScottWhnf_succ M n).mp hM
  exact ⟨P, hPc, hP, (WhnfSteps.appLeft (WhnfSteps.appLeft hMstep)).trans
    (whnfSteps_scott_lam hPc z s)⟩

/-- Every canonical numeral `scott n` satisfies `IsScottWhnf (scott n) n`. -/
theorem isScottWhnf_scott (n : ℕ) : IsScottWhnf (scott n) n := by
  induction n with
  | zero => exact (isScottWhnf_zero _).mpr (WhnfSteps.refl _)
  | succ n ih => exact (isScottWhnf_succ _ n).mpr ⟨scott n, scott_closed n, WhnfSteps.refl _, ih⟩

/-- `scottSucc · P` satisfies `IsScottWhnf (scottSucc · P) (n + 1)` when `P` is closed and
satisfies `IsScottWhnf P n`. -/
theorem isScottWhnf_scottSucc {P : Term} {n : ℕ} (hPc : P.Closed) (hP : IsScottWhnf P n) :
    IsScottWhnf (.app scottSucc P) (n + 1) :=
  (isScottWhnf_succ _ n).mpr ⟨P, hPc, WhnfSteps.single (whnfStep_scottSucc hPc), hP⟩

/-! ### Church–Scott Conversions -/

/-- Church-to-Scott conversion combinator
$\lambda n.\, n\,\mathrm{scottSucc}\,\mathrm{scottZero}$. -/
def churchToScott : Term := .lam (.app (.app (.var 0) scottSucc) scottZero)
/-- Definitional expansion of `churchToScott`. -/
lemma churchToScott_def :
    churchToScott = .lam (.app (.app (.var 0) scottSucc) scottZero) := by rfl
/-- `churchToScott` is closed. -/
theorem churchToScott_closed : churchToScott.Closed := by
  simp [churchToScott_def, scottSucc_closed.closedAt, scottZero_closed.closedAt]

private lemma isScottWhnf_iterApp_scottSucc (n : ℕ) :
    IsScottWhnf (iterApp n scottSucc scottZero) n := by
  induction n with
  | zero => simpa using isScottWhnf_scott 0
  | succ n ih =>
    rw [iterApp_succ]
    exact isScottWhnf_scottSucc (closedAt_iterApp n scottSucc_closed scottZero_closed) ih

/-- `churchToScott · church n` weak-head evaluates to the Scott numeral `n`. -/
theorem isScottWhnf_churchToScott (n : ℕ) : IsScottWhnf (.app churchToScott (church n)) n := by
  have hhead : WhnfSteps (.app churchToScott (church n))
      (.app (.app (church n) scottSucc) scottZero) := by
    rw [churchToScott_def]
    exact whnfSteps_beta_eq (by simp [su scottSucc_closed, su scottZero_closed])
  exact IsScottWhnf.of_whnfSteps (hhead.trans (whnfSteps_church n scottSucc scottZero))
    (isScottWhnf_iterApp_scottSucc n)

/-- CPS step body for strict Scott-to-Church conversion:
$\lambda r m k.\, m\,(k\,\underline{0})\,
(\lambda p.\, r\,p\,(\lambda q.\, k\,(S_{\mathrm{num}}\,q)))$. -/
def scottToChurchStep : Term :=
  .lam (.lam (.lam (.app (.app (.var 1) (.app (.var 0) (church 0)))
    (.lam (.app (.app (.var 3) (.var 0)) (.lam (.app (.var 2) (.app succTerm (.var 0)))))))))
/-- Definitional expansion of `scottToChurchStep`. -/
lemma scottToChurchStep_def :
    scottToChurchStep = .lam (.lam (.lam (.app (.app (.var 1) (.app (.var 0) (church 0)))
      (.lam (.app (.app (.var 3) (.var 0))
        (.lam (.app (.var 2) (.app succTerm (.var 0))))))))) := by rfl
/-- `scottToChurchStep` is closed. -/
theorem scottToChurchStep_closed : scottToChurchStep.Closed := by
  simp [scottToChurchStep_def, (church_closed 0).closedAt, succTerm_closed.closedAt]

/-- Strict Scott-to-Church conversion combinator
$\lambda m.\, Y\,\mathrm{scottToChurchStep}\,m\,I$. -/
def scottToChurch : Term := .lam (.app (.app (.app combY scottToChurchStep) (.var 0)) combI)
/-- Definitional expansion of `scottToChurch`. -/
lemma scottToChurch_def :
    scottToChurch = .lam (.app (.app (.app combY scottToChurchStep) (.var 0)) combI) := by rfl
/-- `scottToChurch` is closed. -/
theorem scottToChurch_closed : scottToChurch.Closed := by
  simp [scottToChurch_def, combY_closed.closedAt, scottToChurchStep_closed.closedAt,
    combI_closed.closedAt]

private lemma whnfSteps_scottToChurch_rec_head {M K : Term} (hK : K.Closed) :
    WhnfSteps (.app (.app (fixApp scottToChurchStep) M) K)
      (.app (.app M (.app K (church 0)))
        (.lam (.app (.app (fixApp scottToChurchStep) (.var 0))
          (.lam (.app K (.app succTerm (.var 0))))))) :=
  whnfSteps_fixApp_lam3 (congrArg fixApp scottToChurchStep_def) scottToChurchStep_closed
    (by simp [sh (fixApp_closed scottToChurchStep_closed), sh hK, su (church_closed 0),
      su succTerm_closed, su (fixApp_closed scottToChurchStep_closed)])

private lemma whnfSteps_scottToChurch_head (M : Term) :
    WhnfSteps (.app scottToChurch M) (.app (.app (fixApp scottToChurchStep) M) combI) := by
  have h1 : WhnfSteps (.app scottToChurch M)
      (.app (.app (.app combY scottToChurchStep) M) combI) := by
    rw [scottToChurch_def]
    exact whnfSteps_beta_eq
      (by simp [su combY_closed, su scottToChurchStep_closed, su combI_closed])
  exact h1.trans (WhnfSteps.appLeft (WhnfSteps.appLeft (whnfSteps_combY_fixApp scottToChurchStep)))

/-- Strictness of `scottToChurch`: if `M` has no weak head normal form, then neither does
`scottToChurch · M`. -/
theorem scottToChurch_noWhnf {M : Term} (hMn : M.NoWhnf) : (Term.app scottToChurch M).NoWhnf :=
  ((hMn.app_left _).app_left _).of_whnfSteps
    ((whnfSteps_scottToChurch_head M).trans (whnfSteps_scottToChurch_rec_head combI_closed))

private lemma betaEquiv_scottToChurch_rec {n : ℕ} {M K : Term} (hK : K.Closed)
    (hMn : IsScottWhnf M n) :
    BetaEquiv (.app (.app (fixApp scottToChurchStep) M) K) (.app K (church n)) := by
  induction n generalizing M K with
  | zero => exact ((whnfSteps_scottToChurch_rec_head hK).trans
      (hMn.elim_zero (.app K (church 0)) _)).betaEquiv
  | succ n ih =>
    let K' : Term := .lam (.app K (.app succTerm (.var 0)))
    have hK' : K'.Closed := by simp [K', hK.closedAt, succTerm_closed.closedAt]
    obtain ⟨P, _, hPn, hElim⟩ := hMn.elim_succ (.app K (church 0))
      (.lam (.app (.app (fixApp scottToChurchStep) (.var 0)) K'))
    have hstep : WhnfSteps (.app (.app (fixApp scottToChurchStep) M) K)
        (.app (.app (fixApp scottToChurchStep) P) K') :=
      (whnfSteps_scottToChurch_rec_head hK).trans (hElim.trans (whnfSteps_beta_eq
        (by simp [K', su (fixApp_closed scottToChurchStep_closed), su hK, su succTerm_closed])))
    have hk : BetaEquiv (.app K' (church n)) (.app K (church (n + 1))) :=
      (whnfSteps_beta_eq (by simp [su hK, su succTerm_closed])).betaEquiv.trans
        (BetaEquiv.appRight (betaEquiv_succTerm n))
    exact hstep.betaEquiv.trans ((ih hK' hPn).trans hk)

/-- Correctness of `scottToChurch`: if `IsScottWhnf M n`, then
`scottToChurch · M ≡β church n`. -/
theorem betaEquiv_scottToChurch {M : Term} {n : ℕ} (hMn : IsScottWhnf M n) :
    BetaEquiv (.app scottToChurch M) (church n) :=
  (whnfSteps_scottToChurch_head M).betaEquiv.trans
    ((betaEquiv_scottToChurch_rec combI_closed hMn).trans (betaEquiv_combI (church n)))

/-! ### Strict CPS Normalization and Scott Pairing Arithmetic -/

private def scottForceBody : Term :=
  .lam (.lam (.lam (.app (.app (.var 1) (.app (.var 0) scottZero))
    (.lam (.app (.app (.var 3) (.var 0))
      (.lam (.app (.var 2) (.lam (.lam (.app (.var 0) (.var 2)))))))))))
private lemma scottForceBody_closed : scottForceBody.Closed := by
  simp [scottForceBody, scottZero_closed.closedAt]

/-- Strict CPS normalizer on Scott numerals: evaluates `M` completely to canonical `scott n`
before invoking continuation `K`, preserving non-termination (`NoWhnf`). -/
def scottForce : Term := fixApp scottForceBody
/-- Definitional expansion of `scottForce`. -/
lemma scottForce_def :
    scottForce = fixApp (.lam (.lam (.lam (.app (.app (.var 1) (.app (.var 0) scottZero))
      (.lam (.app (.app (.var 3) (.var 0))
        (.lam (.app (.var 2) (.lam (.lam (.app (.var 0) (.var 2)))))))))))) := by rfl
/-- `scottForce` is closed. -/
theorem scottForce_closed : scottForce.Closed := fixApp_closed scottForceBody_closed

private lemma whnfSteps_scottForce_head {M K : Term} (hK : K.Closed) :
    WhnfSteps (.app (.app scottForce M) K)
      (.app (.app M (.app K scottZero))
        (.lam (.app (.app scottForce (.var 0))
          (.lam (.app K (.lam (.lam (.app (.var 0) (.var 2))))))))) :=
  whnfSteps_fixApp_lam3 rfl scottForceBody_closed
    (by simp [sh scottForce_closed, sh hK, su scottForce_closed, su scottZero_closed])

/-- Strictness of `scottForce`: if `M.NoWhnf` and `K` is closed, then
`(scottForce · M · K).NoWhnf`. -/
theorem noWhnf_scottForce {M K : Term} (hK : K.Closed) (hMn : M.NoWhnf) :
    (Term.app (.app scottForce M) K).NoWhnf :=
  ((hMn.app_left _).app_left _).of_whnfSteps (whnfSteps_scottForce_head hK)

/-- Evaluation of `scottForce`: if `K` is closed and `IsScottWhnf M n`, then
`scottForce · M · K →* K · scott n`. -/
theorem whnfSteps_scottForce {M K : Term} {n : ℕ} (hK : K.Closed) (hMn : IsScottWhnf M n) :
    WhnfSteps (.app (.app scottForce M) K) (.app K (scott n)) := by
  induction n generalizing M K with
  | zero => exact (whnfSteps_scottForce_head hK).trans (hMn.elim_zero (.app K scottZero) _)
  | succ n ih =>
    let K' : Term := .lam (.app K (.lam (.lam (.app (.var 0) (.var 2)))))
    have hK' : K'.Closed := by simp [K', hK.closedAt]
    obtain ⟨P, _, hPn, hElim⟩ := hMn.elim_succ (.app K scottZero)
      (.lam (.app (.app scottForce (.var 0)) K'))
    have h1 : WhnfSteps (.app (.app scottForce M) K) (.app (.app scottForce P) K') :=
      (whnfSteps_scottForce_head hK).trans
        (hElim.trans (whnfSteps_beta_eq (by simp [K', su scottForce_closed, su hK])))
    have h2 : WhnfSteps (.app K' (scott n)) (.app K (scott (n + 1))) := by
      rw [scott_succ]; exact whnfSteps_beta_eq (by simp [su hK, sh (scott_closed n)])
    exact h1.trans ((ih hK' hPn).trans h2)

/-- Unary strictness wrapper forcing its argument via `scottForce` before passing `scott n` to
`F`. -/
def strictScott1 (F : Term) : Term := .lam (.app (.app scottForce (.var 0)) F)
/-- Definitional expansion of `strictScott1`. -/
lemma strictScott1_def (F : Term) :
    strictScott1 F = .lam (.app (.app scottForce (.var 0)) F) := by rfl
/-- Closedness of `strictScott1 F` when `F` is closed. -/
theorem strictScott1_closed {F : Term} (hF : F.Closed) : (strictScott1 F).Closed := by
  simp [strictScott1_def, scottForce_closed.closedAt, hF.closedAt]

private lemma whnfSteps_strictScott1_head {F M : Term} (hF : F.Closed) :
    WhnfSteps (.app (strictScott1 F) M) (.app (.app scottForce M) F) := by
  rw [strictScott1_def]; exact whnfSteps_beta_eq (by simp [su scottForce_closed, su hF])

/-- Strictness of `strictScott1`: if `F` is closed and `M.NoWhnf`, then
`(strictScott1 F · M).NoWhnf`. -/
theorem noWhnf_strictScott1 {F M : Term} (hF : F.Closed) (hMn : M.NoWhnf) :
    (Term.app (strictScott1 F) M).NoWhnf :=
  (noWhnf_scottForce hF hMn).of_whnfSteps (whnfSteps_strictScott1_head hF)

/-- Evaluation of `strictScott1`: `strictScott1 F · M →* F · scott n`. -/
theorem whnfSteps_strictScott1 {F M : Term} {n : ℕ} (hF : F.Closed) (hMn : IsScottWhnf M n) :
    WhnfSteps (.app (strictScott1 F) M) (.app F (scott n)) :=
  (whnfSteps_strictScott1_head hF).trans (whnfSteps_scottForce hF hMn)

/-- Binary strictness wrapper forcing both arguments left-to-right via `scottForce` before
applying `F`. -/
def strictScott2 (F : Term) : Term :=
  .lam (.lam (.app (.app scottForce (.var 1))
    (.lam (.app (.app scottForce (.var 1)) (.lam (.app (.app F (.var 1)) (.var 0)))))))
/-- Definitional expansion of `strictScott2`. -/
lemma strictScott2_def (F : Term) :
    strictScott2 F = .lam (.lam (.app (.app scottForce (.var 1))
      (.lam (.app (.app scottForce (.var 1))
        (.lam (.app (.app F (.var 1)) (.var 0))))))) := by rfl
/-- Closedness of `strictScott2 F` when `F` is closed. -/
theorem strictScott2_closed {F : Term} (hF : F.Closed) : (strictScott2 F).Closed := by
  simp [strictScott2_def, scottForce_closed.closedAt, hF.closedAt]

private lemma strictScott2_K1_closed {F Y : Term} (hF : F.Closed) (hY : Y.Closed) :
    (Term.lam (.app (.app scottForce Y) (.lam (.app (.app F (.var 1)) (.var 0))))).Closed := by
  simp [scottForce_closed.closedAt, hY.closedAt, hF.closedAt]

private lemma strictScott2_K2_closed {F : Term} (a : ℕ) (hF : F.Closed) :
    (Term.lam (.app (.app F (scott a)) (.var 0))).Closed := by
  simp [hF.closedAt, (scott_closed a).closedAt]

private lemma whnfSteps_strictScott2_head {F X Y : Term} (hF : F.Closed) (hY : Y.Closed) :
    WhnfSteps (.app (.app (strictScott2 F) X) Y)
      (.app (.app scottForce X)
        (.lam (.app (.app scottForce Y) (.lam (.app (.app F (.var 1)) (.var 0)))))) := by
  rw [strictScott2_def]; exact whnfSteps_lam2_eq (by simp [sh hY, su scottForce_closed, su hF])

private lemma whnfSteps_strictScott2_mid {F X Y : Term} {a : ℕ}
    (hF : F.Closed) (hY : Y.Closed) (hXa : IsScottWhnf X a) :
    WhnfSteps (.app (.app (strictScott2 F) X) Y)
      (.app (.app scottForce Y) (.lam (.app (.app F (scott a)) (.var 0)))) :=
  (whnfSteps_strictScott2_head hF hY).trans
    ((whnfSteps_scottForce (strictScott2_K1_closed hF hY) hXa).trans
      (whnfSteps_beta_eq (by simp [su scottForce_closed, su hY, su hF, sh (scott_closed a)])))

/-- Left strictness of `strictScott2`. -/
theorem noWhnf_strictScott2_left {F X Y : Term}
    (hF : F.Closed) (hY : Y.Closed) (hXn : X.NoWhnf) :
    (Term.app (.app (strictScott2 F) X) Y).NoWhnf :=
  (noWhnf_scottForce (strictScott2_K1_closed hF hY) hXn).of_whnfSteps
    (whnfSteps_strictScott2_head hF hY)

/-- Right strictness of `strictScott2` when the first argument evaluates to a Scott numeral. -/
theorem noWhnf_strictScott2_right {F X Y : Term} {a : ℕ}
    (hF : F.Closed) (hY : Y.Closed) (hXa : IsScottWhnf X a) (hYn : Y.NoWhnf) :
    (Term.app (.app (strictScott2 F) X) Y).NoWhnf :=
  (noWhnf_scottForce (strictScott2_K2_closed a hF) hYn).of_whnfSteps
    (whnfSteps_strictScott2_mid hF hY hXa)

/-- Evaluation of `strictScott2`: reduces `strictScott2 F · X · Y` to `F · scott a · scott b`. -/
theorem whnfSteps_strictScott2 {F X Y : Term} {a b : ℕ}
    (hF : F.Closed) (hY : Y.Closed) (hXa : IsScottWhnf X a) (hYb : IsScottWhnf Y b) :
    WhnfSteps (.app (.app (strictScott2 F) X) Y) (.app (.app F (scott a)) (scott b)) :=
  (whnfSteps_strictScott2_mid hF hY hXa).trans
    ((whnfSteps_scottForce (strictScott2_K2_closed a hF) hYb).trans
      (whnfSteps_beta_eq (by simp [su hF, su (scott_closed a)])))

private def addScottBody : Term :=
  .lam (.lam (.lam (.app (.app (.var 1) (.var 0))
    (.lam (.app (.app (.var 3) (.var 0)) (.app scottSucc (.var 1)))))))
private lemma addScottBody_closed : addScottBody.Closed := by
  simp [addScottBody, scottSucc_closed.closedAt]
private def addScottRaw : Term := fixApp addScottBody
private lemma addScottRaw_closed : addScottRaw.Closed := fixApp_closed addScottBody_closed
private lemma whnfSteps_addScottRaw_head {X Y : Term} (hXc : X.Closed) (hYc : Y.Closed) :
    WhnfSteps (.app (.app addScottRaw X) Y)
      (.app (.app X Y) (.lam (.app (.app addScottRaw (.var 0)) (.app scottSucc Y)))) :=
  whnfSteps_fixApp_lam3 rfl addScottBody_closed (by simp [sh addScottRaw_closed, sh hXc,
    sh hYc, su addScottRaw_closed, su hXc, su scottSucc_closed])
private lemma isScottWhnf_addScottRaw {X Y : Term} {a b : ℕ}
    (hXc : X.Closed) (hYc : Y.Closed) (hX : IsScottWhnf X a) (hY : IsScottWhnf Y b) :
    IsScottWhnf (.app (.app addScottRaw X) Y) (a + b) := by
  induction a generalizing X Y b with
  | zero =>
    simpa using IsScottWhnf.of_whnfSteps
      ((whnfSteps_addScottRaw_head hXc hYc).trans (hX.elim_zero Y _)) hY
  | succ a ih =>
    obtain ⟨P, hPc, hP, hElim⟩ := hX.elim_succ Y
      (.lam (.app (.app addScottRaw (.var 0)) (.app scottSucc Y)))
    have hrec : WhnfSteps (.app (.app addScottRaw X) Y)
        (.app (.app addScottRaw P) (.app scottSucc Y)) :=
      (whnfSteps_addScottRaw_head hXc hYc).trans (hElim.trans (whnfSteps_beta_eq
        (by simp [su addScottRaw_closed, su scottSucc_closed, su hYc])))
    rw [Nat.succ_add, ← Nat.add_succ]
    exact IsScottWhnf.of_whnfSteps hrec
      (ih hPc (app_closed scottSucc_closed hYc) hP (isScottWhnf_scottSucc hYc hY))

/-- Strict Scott addition combinator. -/
def addScott : Term := strictScott2 addScottRaw
/-- Definitional expansion of `addScott`. -/
lemma addScott_def :
    addScott = strictScott2 (fixApp (.lam (.lam (.lam (.app (.app (.var 1) (.var 0))
      (.lam (.app (.app (.var 3) (.var 0)) (.app scottSucc (.var 1))))))))) := by rfl
/-- `addScott` is closed. -/
theorem addScott_closed : addScott.Closed := strictScott2_closed addScottRaw_closed
/-- Left strictness of `addScott`. -/
theorem noWhnf_addScott_left {X Y : Term} (hY : Y.Closed) (hXn : X.NoWhnf) :
    (Term.app (.app addScott X) Y).NoWhnf := noWhnf_strictScott2_left addScottRaw_closed hY hXn
/-- Right strictness of `addScott`. -/
theorem noWhnf_addScott_right {X Y : Term} {a : ℕ}
    (hY : Y.Closed) (hXa : IsScottWhnf X a) (hYn : Y.NoWhnf) :
    (Term.app (.app addScott X) Y).NoWhnf := noWhnf_strictScott2_right addScottRaw_closed hY hXa hYn
/-- Evaluation of `addScott`. -/
theorem isScottWhnf_addScott {X Y : Term} {a b : ℕ}
    (hYc : Y.Closed) (hX : IsScottWhnf X a) (hY : IsScottWhnf Y b) :
    IsScottWhnf (.app (.app addScott X) Y) (a + b) :=
  IsScottWhnf.of_whnfSteps (whnfSteps_strictScott2 addScottRaw_closed hYc hX hY)
    (isScottWhnf_addScottRaw (scott_closed a) (scott_closed b) (isScottWhnf_scott a)
      (isScottWhnf_scott b))

private def subScottBody : Term :=
  .lam (.lam (.lam (.app (.app (.var 0) (.var 1))
    (.lam (.app (.app (.var 2) scottZero) (.lam (.app (.app (.var 4) (.var 0)) (.var 1))))))))
private lemma subScottBody_closed : subScottBody.Closed := by
  simp [subScottBody, scottZero_closed.closedAt]
private def subScottRaw : Term := fixApp subScottBody
private lemma subScottRaw_closed : subScottRaw.Closed := fixApp_closed subScottBody_closed
private lemma whnfSteps_subScottRaw_head {X Y : Term} (hXc : X.Closed) (hYc : Y.Closed) :
    WhnfSteps (.app (.app subScottRaw X) Y)
      (.app (.app Y X)
        (.lam (.app (.app X scottZero) (.lam (.app (.app subScottRaw (.var 0)) (.var 1)))))) :=
  whnfSteps_fixApp_lam3 rfl subScottBody_closed (by simp [sh subScottRaw_closed, sh hXc,
    sh hYc, su subScottRaw_closed, su hXc, su scottZero_closed])
private lemma isScottWhnf_subScottRaw {X Y : Term} {a b : ℕ}
    (hXc : X.Closed) (hYc : Y.Closed) (hX : IsScottWhnf X a) (hY : IsScottWhnf Y b) :
    IsScottWhnf (.app (.app subScottRaw X) Y) (a - b) := by
  induction b generalizing a X Y with
  | zero =>
    simpa using IsScottWhnf.of_whnfSteps
      ((whnfSteps_subScottRaw_head hXc hYc).trans (hY.elim_zero X _)) hX
  | succ b ih =>
    obtain ⟨Q, hQc, hQ, hElimY⟩ := hY.elim_succ X
      (.lam (.app (.app X scottZero) (.lam (.app (.app subScottRaw (.var 0)) (.var 1)))))
    have hstepY : WhnfSteps (.app (.app subScottRaw X) Y)
        (.app (.app X scottZero) (.lam (.app (.app subScottRaw (.var 0)) Q))) :=
      (whnfSteps_subScottRaw_head hXc hYc).trans (hElimY.trans (whnfSteps_beta_eq
        (by simp [su hXc, su scottZero_closed, su subScottRaw_closed, sh hQc])))
    cases a with
    | zero =>
      simpa using IsScottWhnf.of_whnfSteps
        (hstepY.trans (hX.elim_zero scottZero _)) (isScottWhnf_scott 0)
    | succ a =>
      obtain ⟨P, hPc, hP, hElimX⟩ := hX.elim_succ scottZero
        (.lam (.app (.app subScottRaw (.var 0)) Q))
      have hstepX : WhnfSteps (.app (.app subScottRaw X) Y) (.app (.app subScottRaw P) Q) :=
        hstepY.trans (hElimX.trans (whnfSteps_beta_eq (by simp [su subScottRaw_closed, su hQc])))
      rw [Nat.succ_sub_succ]; exact IsScottWhnf.of_whnfSteps hstepX (ih hPc hQc hP hQ)

/-- Strict Scott truncated subtraction combinator. -/
def subScott : Term := strictScott2 subScottRaw
/-- Definitional expansion of `subScott`. -/
lemma subScott_def :
    subScott = strictScott2 (fixApp (.lam (.lam (.lam (.app (.app (.var 0) (.var 1))
      (.lam (.app (.app (.var 2) scottZero)
        (.lam (.app (.app (.var 4) (.var 0)) (.var 1)))))))))) := by rfl
/-- `subScott` is closed. -/
theorem subScott_closed : subScott.Closed := strictScott2_closed subScottRaw_closed
/-- Left strictness of `subScott`. -/
theorem noWhnf_subScott_left {X Y : Term} (hY : Y.Closed) (hXn : X.NoWhnf) :
    (Term.app (.app subScott X) Y).NoWhnf := noWhnf_strictScott2_left subScottRaw_closed hY hXn
/-- Right strictness of `subScott`. -/
theorem noWhnf_subScott_right {X Y : Term} {a : ℕ}
    (hY : Y.Closed) (hXa : IsScottWhnf X a) (hYn : Y.NoWhnf) :
    (Term.app (.app subScott X) Y).NoWhnf := noWhnf_strictScott2_right subScottRaw_closed hY hXa hYn
/-- Evaluation of `subScott`. -/
theorem isScottWhnf_subScott {X Y : Term} {a b : ℕ}
    (hYc : Y.Closed) (hX : IsScottWhnf X a) (hY : IsScottWhnf Y b) :
    IsScottWhnf (.app (.app subScott X) Y) (a - b) :=
  IsScottWhnf.of_whnfSteps (whnfSteps_strictScott2 subScottRaw_closed hYc hX hY)
    (isScottWhnf_subScottRaw (scott_closed a) (scott_closed b) (isScottWhnf_scott a)
      (isScottWhnf_scott b))

private def ltScottBody : Term :=
  .lam (.lam (.lam (.app (.app (.var 0) combKI)
    (.lam (.app (.app (.var 2) combK) (.lam (.app (.app (.var 4) (.var 0)) (.var 1))))))))
private lemma ltScottBody_closed : ltScottBody.Closed := by
  simp [ltScottBody, combKI_closed.closedAt, combK_closed.closedAt]
private def ltScottRaw : Term := fixApp ltScottBody
private lemma ltScottRaw_closed : ltScottRaw.Closed := fixApp_closed ltScottBody_closed
private lemma whnfSteps_ltScottRaw_head {X Y : Term} (hXc : X.Closed) (hYc : Y.Closed) :
    WhnfSteps (.app (.app ltScottRaw X) Y)
      (.app (.app Y combKI)
        (.lam (.app (.app X combK) (.lam (.app (.app ltScottRaw (.var 0)) (.var 1)))))) :=
  whnfSteps_fixApp_lam3 rfl ltScottBody_closed (by simp [sh ltScottRaw_closed, sh hXc, sh hYc,
    su ltScottRaw_closed, su hXc, su combKI_closed, su combK_closed])
private lemma whnfSteps_ltScottRaw {X Y : Term} {a b : ℕ}
    (hXc : X.Closed) (hYc : Y.Closed) (hX : IsScottWhnf X a) (hY : IsScottWhnf Y b) :
    WhnfSteps (.app (.app ltScottRaw X) Y) (if a < b then combK else combKI) := by
  induction b generalizing a X Y with
  | zero => simpa using (whnfSteps_ltScottRaw_head hXc hYc).trans (hY.elim_zero combKI _)
  | succ b ih =>
    obtain ⟨Q, hQc, hQ, hElimY⟩ := hY.elim_succ combKI
      (.lam (.app (.app X combK) (.lam (.app (.app ltScottRaw (.var 0)) (.var 1)))))
    have hstepY : WhnfSteps (.app (.app ltScottRaw X) Y)
        (.app (.app X combK) (.lam (.app (.app ltScottRaw (.var 0)) Q))) :=
      (whnfSteps_ltScottRaw_head hXc hYc).trans (hElimY.trans (whnfSteps_beta_eq
        (by simp [su hXc, su combK_closed, su ltScottRaw_closed, sh hQc])))
    cases a with
    | zero => simpa using hstepY.trans (hX.elim_zero combK _)
    | succ a =>
      obtain ⟨P, hPc, hP, hElimX⟩ := hX.elim_succ combK (.lam (.app (.app ltScottRaw (.var 0)) Q))
      have hstepX : WhnfSteps (.app (.app ltScottRaw X) Y) (.app (.app ltScottRaw P) Q) :=
        hstepY.trans (hElimX.trans (whnfSteps_beta_eq (by simp [su ltScottRaw_closed, su hQc])))
      simpa [Nat.succ_lt_succ_iff] using hstepX.trans (ih hPc hQc hP hQ)

/-- Strict Scott strict-inequality test returning `combK` if `a < b` and `combKI` otherwise. -/
def ltScott : Term := strictScott2 ltScottRaw
/-- Definitional expansion of `ltScott`. -/
lemma ltScott_def :
    ltScott = strictScott2 (fixApp (.lam (.lam (.lam (.app (.app (.var 0) combKI)
      (.lam (.app (.app (.var 2) combK) (.lam (.app (.app (.var 4) (.var 0)) (.var 1)))))))))) :=
  by rfl
/-- `ltScott` is closed. -/
theorem ltScott_closed : ltScott.Closed := strictScott2_closed ltScottRaw_closed
/-- Left strictness of `ltScott`. -/
theorem noWhnf_ltScott_left {X Y : Term} (hY : Y.Closed) (hXn : X.NoWhnf) :
    (Term.app (.app ltScott X) Y).NoWhnf := noWhnf_strictScott2_left ltScottRaw_closed hY hXn
/-- Right strictness of `ltScott`. -/
theorem noWhnf_ltScott_right {X Y : Term} {a : ℕ}
    (hY : Y.Closed) (hXa : IsScottWhnf X a) (hYn : Y.NoWhnf) :
    (Term.app (.app ltScott X) Y).NoWhnf := noWhnf_strictScott2_right ltScottRaw_closed hY hXa hYn
/-- Evaluation of `ltScott`. -/
theorem whnfSteps_ltScott {X Y : Term} {a b : ℕ}
    (hYc : Y.Closed) (hX : IsScottWhnf X a) (hY : IsScottWhnf Y b) :
    WhnfSteps (.app (.app ltScott X) Y) (if a < b then combK else combKI) :=
  (whnfSteps_strictScott2 ltScottRaw_closed hYc hX hY).trans
    (whnfSteps_ltScottRaw (scott_closed a) (scott_closed b) (isScottWhnf_scott a)
      (isScottWhnf_scott b))

private def mulScottBody : Term :=
  .lam (.lam (.lam (.app (.app (.var 1) scottZero)
    (.lam (.app (.app addScott (.var 1)) (.app (.app (.var 3) (.var 0)) (.var 1)))))))
private lemma mulScottBody_closed : mulScottBody.Closed := by
  simp [mulScottBody, scottZero_closed.closedAt, addScott_closed.closedAt]
private def mulScottRaw : Term := fixApp mulScottBody
private lemma mulScottRaw_closed : mulScottRaw.Closed := fixApp_closed mulScottBody_closed
private lemma whnfSteps_mulScottRaw_head {X Y : Term} (hXc : X.Closed) (hYc : Y.Closed) :
    WhnfSteps (.app (.app mulScottRaw X) Y)
      (.app (.app X scottZero)
        (.lam (.app (.app addScott Y) (.app (.app mulScottRaw (.var 0)) Y)))) :=
  whnfSteps_fixApp_lam3 rfl mulScottBody_closed (by simp [sh mulScottRaw_closed, sh hXc, sh hYc,
    su mulScottRaw_closed, su hXc, su addScott_closed, su scottZero_closed])
private lemma isScottWhnf_mulScottRaw {X Y : Term} {a b : ℕ}
    (hXc : X.Closed) (hYc : Y.Closed) (hX : IsScottWhnf X a) (hY : IsScottWhnf Y b) :
    IsScottWhnf (.app (.app mulScottRaw X) Y) (a * b) := by
  induction a generalizing X with
  | zero =>
    simpa using IsScottWhnf.of_whnfSteps
      ((whnfSteps_mulScottRaw_head hXc hYc).trans (hX.elim_zero scottZero _)) (isScottWhnf_scott 0)
  | succ a ih =>
    obtain ⟨P, hPc, hP, hElim⟩ := hX.elim_succ scottZero
      (.lam (.app (.app addScott Y) (.app (.app mulScottRaw (.var 0)) Y)))
    have hstep : WhnfSteps (.app (.app mulScottRaw X) Y)
        (.app (.app addScott Y) (.app (.app mulScottRaw P) Y)) :=
      (whnfSteps_mulScottRaw_head hXc hYc).trans (hElim.trans (whnfSteps_beta_eq
        (by simp [su addScott_closed, su hYc, su mulScottRaw_closed])))
    rw [Nat.succ_mul, Nat.add_comm]
    exact IsScottWhnf.of_whnfSteps hstep
      (isScottWhnf_addScott (app_closed (app_closed mulScottRaw_closed hPc) hYc) hY (ih hPc hP))

/-- Strict Scott multiplication combinator. -/
def mulScott : Term := strictScott2 mulScottRaw
/-- Definitional expansion of `mulScott`. -/
lemma mulScott_def :
    mulScott = strictScott2 (fixApp (.lam (.lam (.lam (.app (.app (.var 1) scottZero)
      (.lam (.app (.app addScott (.var 1)) (.app (.app (.var 3) (.var 0)) (.var 1))))))))) :=
  by rfl
/-- `mulScott` is closed. -/
theorem mulScott_closed : mulScott.Closed := strictScott2_closed mulScottRaw_closed
/-- Left strictness of `mulScott`. -/
theorem noWhnf_mulScott_left {X Y : Term} (hY : Y.Closed) (hXn : X.NoWhnf) :
    (Term.app (.app mulScott X) Y).NoWhnf := noWhnf_strictScott2_left mulScottRaw_closed hY hXn
/-- Right strictness of `mulScott`. -/
theorem noWhnf_mulScott_right {X Y : Term} {a : ℕ}
    (hY : Y.Closed) (hXa : IsScottWhnf X a) (hYn : Y.NoWhnf) :
    (Term.app (.app mulScott X) Y).NoWhnf := noWhnf_strictScott2_right mulScottRaw_closed hY hXa hYn
/-- Evaluation of `mulScott`. -/
theorem isScottWhnf_mulScott {X Y : Term} {a b : ℕ}
    (hYc : Y.Closed) (hX : IsScottWhnf X a) (hY : IsScottWhnf Y b) :
    IsScottWhnf (.app (.app mulScott X) Y) (a * b) :=
  IsScottWhnf.of_whnfSteps (whnfSteps_strictScott2 mulScottRaw_closed hYc hX hY)
    (isScottWhnf_mulScottRaw (scott_closed a) (scott_closed b) (isScottWhnf_scott a)
      (isScottWhnf_scott b))

private def natPairScottRaw : Term :=
  .lam (.lam (.app (.app (.app (.app ltScott (.var 1)) (.var 0))
    (.app (.app addScott (.app (.app mulScott (.var 0)) (.var 0))) (.var 1)))
    (.app (.app addScott
      (.app (.app addScott (.app (.app mulScott (.var 1)) (.var 1))) (.var 1))) (.var 0))))
private lemma natPairScottRaw_closed : natPairScottRaw.Closed := by
  simp [natPairScottRaw, ltScott_closed.closedAt, addScott_closed.closedAt,
    mulScott_closed.closedAt]
private lemma isScottWhnf_natPairScottRaw {X Y : Term} {a b : ℕ}
    (hXc : X.Closed) (hYc : Y.Closed) (hX : IsScottWhnf X a) (hY : IsScottWhnf Y b) :
    IsScottWhnf (.app (.app natPairScottRaw X) Y) (Nat.pair a b) := by
  let t1 : Term := .app (.app addScott (.app (.app mulScott Y) Y)) X
  let t2 : Term := .app (.app addScott (.app (.app addScott (.app (.app mulScott X) X)) X)) Y
  have hhead : WhnfSteps (.app (.app natPairScottRaw X) Y)
      (.app (.app (.app (.app ltScott X) Y) t1) t2) := by
    rw [natPairScottRaw]; exact whnfSteps_lam2_eq
      (by simp [t1, t2, sh hXc, su ltScott_closed, su addScott_closed, su mulScott_closed, su hXc])
  have hlt := WhnfSteps.appLeft (WhnfSteps.appLeft (whnfSteps_ltScott hYc hX hY) (u := t1))
    (u := t2)
  rw [Nat.pair]; by_cases hab : a < b <;> simp only [hab, ↓reduceIte] at hlt ⊢
  · exact IsScottWhnf.of_whnfSteps (hhead.trans (hlt.trans (whnfSteps_combK t1 t2)))
      (isScottWhnf_addScott hXc (isScottWhnf_mulScott hYc hY hY) hX)
  · exact IsScottWhnf.of_whnfSteps (hhead.trans (hlt.trans (whnfSteps_combKI t1 t2)))
      (isScottWhnf_addScott hYc (isScottWhnf_addScott hXc (isScottWhnf_mulScott hXc hX hX) hX) hY)

/-- Strict Scott Cantor pairing combinator computing `Nat.pair`. -/
def natPairScott : Term := strictScott2 natPairScottRaw
/-- Definitional expansion of `natPairScott`. -/
lemma natPairScott_def :
    natPairScott = strictScott2 (.lam (.lam (.app (.app (.app (.app ltScott (.var 1)) (.var 0))
      (.app (.app addScott (.app (.app mulScott (.var 0)) (.var 0))) (.var 1)))
      (.app (.app addScott
        (.app (.app addScott (.app (.app mulScott (.var 1)) (.var 1))) (.var 1))) (.var 0))))) :=
  by rfl
/-- `natPairScott` is closed. -/
theorem natPairScott_closed : natPairScott.Closed := strictScott2_closed natPairScottRaw_closed
/-- Left strictness of `natPairScott`. -/
theorem noWhnf_natPairScott_left {X Y : Term} (hY : Y.Closed) (hXn : X.NoWhnf) :
    (Term.app (.app natPairScott X) Y).NoWhnf :=
  noWhnf_strictScott2_left natPairScottRaw_closed hY hXn
/-- Right strictness of `natPairScott`. -/
theorem noWhnf_natPairScott_right {X Y : Term} {a : ℕ}
    (hY : Y.Closed) (hXa : IsScottWhnf X a) (hYn : Y.NoWhnf) :
    (Term.app (.app natPairScott X) Y).NoWhnf :=
  noWhnf_strictScott2_right natPairScottRaw_closed hY hXa hYn
/-- Evaluation of `natPairScott`. -/
theorem isScottWhnf_natPairScott {X Y : Term} {a b : ℕ}
    (hYc : Y.Closed) (hX : IsScottWhnf X a) (hY : IsScottWhnf Y b) :
    IsScottWhnf (.app (.app natPairScott X) Y) (Nat.pair a b) :=
  IsScottWhnf.of_whnfSteps (whnfSteps_strictScott2 natPairScottRaw_closed hYc hX hY)
    (isScottWhnf_natPairScottRaw (scott_closed a) (scott_closed b) (isScottWhnf_scott a)
      (isScottWhnf_scott b))

private def sqrtLoopBody : Term :=
  .lam (.lam (.lam (.app (.app (.app (.app ltScott (.var 1))
    (.app (.app mulScott (.app scottSucc (.var 0))) (.app scottSucc (.var 0)))) (.var 0))
    (.app (.app (.var 2) (.var 1)) (.app scottSucc (.var 0))))))
private lemma sqrtLoopBody_closed : sqrtLoopBody.Closed := by
  simp [sqrtLoopBody, ltScott_closed.closedAt, mulScott_closed.closedAt,
    scottSucc_closed.closedAt]
private def sqrtLoop : Term := fixApp sqrtLoopBody
private lemma sqrtLoop_closed : sqrtLoop.Closed := fixApp_closed sqrtLoopBody_closed
private lemma whnfSteps_sqrtLoop_test {n k : ℕ} {K : Term} (hKc : K.Closed)
    (hKk : IsScottWhnf K k) :
    WhnfSteps (.app (.app sqrtLoop (scott n)) K)
      (.app (.app (if n < (k + 1) * (k + 1) then combK else combKI) K)
        (.app (.app sqrtLoop (scott n)) (.app scottSucc K))) := by
  have hSuccK := isScottWhnf_scottSucc hKc hKk; have hSuccKc := app_closed scottSucc_closed hKc
  have hhead : WhnfSteps (.app (.app sqrtLoop (scott n)) K)
      (.app (.app (.app (.app ltScott (scott n))
        (.app (.app mulScott (.app scottSucc K)) (.app scottSucc K))) K)
        (.app (.app sqrtLoop (scott n)) (.app scottSucc K))) :=
    whnfSteps_fixApp_lam3 rfl sqrtLoopBody_closed (by simp [sh (scott_closed n),
      su sqrtLoop_closed, su ltScott_closed, su mulScott_closed, su scottSucc_closed,
      su (scott_closed n)])
  exact hhead.trans (WhnfSteps.appLeft (WhnfSteps.appLeft (whnfSteps_ltScott
    (app_closed (app_closed mulScott_closed hSuccKc) hSuccKc) (isScottWhnf_scott n)
    (isScottWhnf_mulScott hSuccKc hSuccK hSuccK)) (u := K))
    (u := .app (.app sqrtLoop (scott n)) (.app scottSucc K)))
private lemma isScottWhnf_sqrtLoop {n : ℕ} :
    ∀ (d k : ℕ) (K : Term), k ≤ Nat.sqrt n → Nat.sqrt n - k = d →
      K.Closed → IsScottWhnf K k →
      IsScottWhnf (.app (.app sqrtLoop (scott n)) K) (Nat.sqrt n) := by
  intro d; induction d with
  | zero =>
    intro k K hk hsub hKc hKk; obtain rfl : k = Nat.sqrt n := by omega
    have htest := whnfSteps_sqrtLoop_test (n := n) hKc hKk
    simp only [Nat.lt_succ_sqrt n, ↓reduceIte] at htest
    exact IsScottWhnf.of_whnfSteps (htest.trans (whnfSteps_combK K _)) hKk
  | succ d ih =>
    intro k K hk hsub hKc hKk
    have hnot : ¬ n < (k + 1) * (k + 1) := by rw [← Nat.sqrt_lt]; omega
    have htest := whnfSteps_sqrtLoop_test (n := n) hKc hKk
    simp only [hnot, ↓reduceIte] at htest
    exact IsScottWhnf.of_whnfSteps (htest.trans (whnfSteps_combKI K _))
      (ih (k + 1) (.app scottSucc K) (by omega) (by omega)
        (app_closed scottSucc_closed hKc) (isScottWhnf_scottSucc hKc hKk))
private def sqrtScottRaw : Term := .lam (.app (.app sqrtLoop (.var 0)) scottZero)
private lemma sqrtScottRaw_closed : sqrtScottRaw.Closed := by
  simp [sqrtScottRaw, sqrtLoop_closed.closedAt, scottZero_closed.closedAt]
private lemma isScottWhnf_sqrtScottRaw (n : ℕ) :
    IsScottWhnf (.app sqrtScottRaw (scott n)) (Nat.sqrt n) := by
  have hhead : WhnfSteps (.app sqrtScottRaw (scott n))
      (.app (.app sqrtLoop (scott n)) scottZero) := by
    rw [sqrtScottRaw]; exact whnfSteps_beta_eq (by simp [su sqrtLoop_closed, su scottZero_closed])
  exact IsScottWhnf.of_whnfSteps hhead (isScottWhnf_sqrtLoop (Nat.sqrt n) 0 scottZero
    (Nat.zero_le _) (Nat.sub_zero _) scottZero_closed (isScottWhnf_scott 0))

/-- Strict Scott integer square root combinator computing `Nat.sqrt`. -/
def sqrtScott : Term := strictScott1 sqrtScottRaw
/-- Definitional expansion of `sqrtScott`. -/
lemma sqrtScott_def :
    sqrtScott = strictScott1 (.lam (.app (.app (fixApp (.lam (.lam (.lam
      (.app (.app (.app (.app ltScott (.var 1))
        (.app (.app mulScott (.app scottSucc (.var 0))) (.app scottSucc (.var 0)))) (.var 0))
        (.app (.app (.var 2) (.var 1)) (.app scottSucc (.var 0)))))))) (.var 0)) scottZero)) :=
  by rfl
/-- `sqrtScott` is closed. -/
theorem sqrtScott_closed : sqrtScott.Closed := strictScott1_closed sqrtScottRaw_closed
/-- Strictness of `sqrtScott`. -/
theorem noWhnf_sqrtScott {M : Term} (hMn : M.NoWhnf) : (Term.app sqrtScott M).NoWhnf :=
  noWhnf_strictScott1 sqrtScottRaw_closed hMn
/-- Evaluation of `sqrtScott`. -/
theorem isScottWhnf_sqrtScott {M : Term} {n : ℕ} (hMn : IsScottWhnf M n) :
    IsScottWhnf (.app sqrtScott M) (Nat.sqrt n) :=
  IsScottWhnf.of_whnfSteps (whnfSteps_strictScott1 sqrtScottRaw_closed hMn)
    (isScottWhnf_sqrtScottRaw n)

private def unpairAux (t1 t2 : Term) : Term :=
  .lam (.lam (.app (.app (.app (.app ltScott
    (.app (.app subScott (.var 1)) (.app (.app mulScott (.var 0)) (.var 0)))) (.var 0)) t1) t2))
private def unpairRaw (t1 t2 : Term) : Term :=
  .lam (.app (.app (unpairAux t1 t2) (.var 0)) (.app sqrtScott (.var 0)))
private lemma unpairAux_closed {t1 t2 : Term} (h1 : t1.ClosedAt 2) (h2 : t2.ClosedAt 2) :
    (unpairAux t1 t2).Closed := by
  simp [unpairAux, ltScott_closed.closedAt, subScott_closed.closedAt,
    mulScott_closed.closedAt, h1, h2]
private lemma unpairRaw_closed {t1 t2 : Term} (h1 : t1.ClosedAt 2) (h2 : t2.ClosedAt 2) :
    (unpairRaw t1 t2).Closed := by
  simp [unpairRaw, (unpairAux_closed h1 h2).closedAt, sqrtScott_closed.closedAt]
private lemma whnfSteps_unpairRaw (n : ℕ) (t1 t2 : Term) {r1 r2 : Term}
    (h1 : t1.ClosedAt 2) (h2 : t2.ClosedAt 2)
    (hr1 : (t1.subst 1 (scott n)).subst 0 (.app sqrtScott (scott n)) = r1)
    (hr2 : (t2.subst 1 (scott n)).subst 0 (.app sqrtScott (scott n)) = r2) :
    let S := Term.app sqrtScott (scott n)
    let D := Term.app (.app subScott (scott n)) (.app (.app mulScott S) S)
    S.Closed ∧ IsScottWhnf S (Nat.sqrt n) ∧
      D.Closed ∧ IsScottWhnf D (n - Nat.sqrt n * Nat.sqrt n) ∧
      WhnfSteps (.app (unpairRaw t1 t2) (scott n))
        (.app (.app (if n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n then combK else combKI) r1)
          r2) := by
  let S := Term.app sqrtScott (scott n)
  have hSc := app_closed sqrtScott_closed (scott_closed n)
  have hS := isScottWhnf_sqrtScott (isScottWhnf_scott n)
  let D := Term.app (.app subScott (scott n)) (.app (.app mulScott S) S)
  have hmulc := app_closed (app_closed mulScott_closed hSc) hSc
  have hDc := app_closed (app_closed subScott_closed (scott_closed n)) hmulc
  have hD := isScottWhnf_subScott hmulc (isScottWhnf_scott n) (isScottWhnf_mulScott hSc hS hS)
  have hs1 : WhnfSteps (.app (unpairRaw t1 t2) (scott n))
      (.app (.app (unpairAux t1 t2) (scott n)) S) := by
    rw [unpairRaw]
    exact whnfSteps_beta_eq (by simp [S, su (unpairAux_closed h1 h2), su sqrtScott_closed])
  have hs2 : WhnfSteps (.app (.app (unpairAux t1 t2) (scott n)) S)
      (.app (.app (.app (.app ltScott D) S) r1) r2) := by
    rw [unpairAux]; exact whnfSteps_lam2_eq (by simp [D, S, sh (scott_closed n),
      su ltScott_closed, su subScott_closed, su mulScott_closed, su (scott_closed n), hr1, hr2])
  exact ⟨hSc, hS, hDc, hD, hs1.trans (hs2.trans (WhnfSteps.appLeft
    (WhnfSteps.appLeft (whnfSteps_ltScott hSc hD hS) (u := r1)) (u := r2)))⟩
private def unpairLeftRaw : Term :=
  unpairRaw (.app (.app subScott (.var 1)) (.app (.app mulScott (.var 0)) (.var 0))) (.var 0)
private lemma unpairLeftRaw_closed : unpairLeftRaw.Closed :=
  unpairRaw_closed (by simp [subScott_closed.closedAt, mulScott_closed.closedAt]) (by simp)
private lemma isScottWhnf_unpairLeftRaw (n : ℕ) :
    IsScottWhnf (.app unpairLeftRaw (scott n)) (Nat.unpair n).1 := by
  let S := Term.app sqrtScott (scott n)
  let D := Term.app (.app subScott (scott n)) (.app (.app mulScott S) S)
  obtain ⟨_, hS, _, hD, hsteps⟩ := whnfSteps_unpairRaw n
    (.app (.app subScott (.var 1)) (.app (.app mulScott (.var 0)) (.var 0))) (.var 0)
    (r1 := D) (r2 := S) (by simp [subScott_closed.closedAt, mulScott_closed.closedAt]) (by simp)
    (by simp [D, S, su subScott_closed, su mulScott_closed, su (scott_closed n)]) (by simp [S])
  simp only [Nat.unpair]; by_cases hcond : n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n <;>
    simp only [hcond, ↓reduceIte] at hsteps ⊢
  · exact IsScottWhnf.of_whnfSteps (hsteps.trans (whnfSteps_combK D S)) hD
  · exact IsScottWhnf.of_whnfSteps (hsteps.trans (whnfSteps_combKI D S)) hS

/-- Strict Scott left Cantor unpairing combinator computing `(Nat.unpair n).1`. -/
def unpairLeftScott : Term := strictScott1 unpairLeftRaw
/-- Definitional expansion of `unpairLeftScott`. -/
lemma unpairLeftScott_def :
    unpairLeftScott = strictScott1 (.lam (.app (.app
      (.lam (.lam (.app (.app (.app (.app ltScott
        (.app (.app subScott (.var 1)) (.app (.app mulScott (.var 0)) (.var 0)))) (.var 0))
        (.app (.app subScott (.var 1)) (.app (.app mulScott (.var 0)) (.var 0)))) (.var 0))))
      (.var 0)) (.app sqrtScott (.var 0)))) := by rfl
/-- `unpairLeftScott` is closed. -/
theorem unpairLeftScott_closed : unpairLeftScott.Closed :=
  strictScott1_closed unpairLeftRaw_closed
/-- Strictness of `unpairLeftScott`. -/
theorem noWhnf_unpairLeftScott {M : Term} (hMn : M.NoWhnf) :
    (Term.app unpairLeftScott M).NoWhnf := noWhnf_strictScott1 unpairLeftRaw_closed hMn
/-- Evaluation of `unpairLeftScott`. -/
theorem isScottWhnf_unpairLeftScott {M : Term} {n : ℕ} (hMn : IsScottWhnf M n) :
    IsScottWhnf (.app unpairLeftScott M) (Nat.unpair n).1 :=
  IsScottWhnf.of_whnfSteps (whnfSteps_strictScott1 unpairLeftRaw_closed hMn)
    (isScottWhnf_unpairLeftRaw n)

private def unpairRightRaw : Term :=
  unpairRaw (.var 0) (.app (.app subScott
    (.app (.app subScott (.var 1)) (.app (.app mulScott (.var 0)) (.var 0)))) (.var 0))
private lemma unpairRightRaw_closed : unpairRightRaw.Closed :=
  unpairRaw_closed (by simp) (by simp [subScott_closed.closedAt, mulScott_closed.closedAt])
private lemma isScottWhnf_unpairRightRaw (n : ℕ) :
    IsScottWhnf (.app unpairRightRaw (scott n)) (Nat.unpair n).2 := by
  let S := Term.app sqrtScott (scott n)
  let D := Term.app (.app subScott (scott n)) (.app (.app mulScott S) S)
  obtain ⟨hSc, hS, _, hD, hsteps⟩ := whnfSteps_unpairRaw n (.var 0)
    (.app (.app subScott (.app (.app subScott (.var 1)) (.app (.app mulScott (.var 0)) (.var 0))))
      (.var 0)) (r1 := S) (r2 := .app (.app subScott D) S) (by simp)
    (by simp [subScott_closed.closedAt, mulScott_closed.closedAt]) (by simp [S])
    (by simp [D, S, su subScott_closed, su mulScott_closed, su (scott_closed n)])
  simp only [Nat.unpair]; by_cases hcond : n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n <;>
    simp only [hcond, ↓reduceIte] at hsteps ⊢
  · exact IsScottWhnf.of_whnfSteps (hsteps.trans (whnfSteps_combK S _)) hS
  · exact IsScottWhnf.of_whnfSteps (hsteps.trans (whnfSteps_combKI S _))
      (isScottWhnf_subScott hSc hD hS)

/-- Strict Scott right Cantor unpairing combinator computing `(Nat.unpair n).2`. -/
def unpairRightScott : Term := strictScott1 unpairRightRaw
/-- Definitional expansion of `unpairRightScott`. -/
lemma unpairRightScott_def :
    unpairRightScott = strictScott1 (.lam (.app (.app
      (.lam (.lam (.app (.app (.app (.app ltScott
        (.app (.app subScott (.var 1)) (.app (.app mulScott (.var 0)) (.var 0)))) (.var 0))
        (.var 0)) (.app (.app subScott
        (.app (.app subScott (.var 1)) (.app (.app mulScott (.var 0)) (.var 0)))) (.var 0)))))
      (.var 0)) (.app sqrtScott (.var 0)))) := by rfl
/-- `unpairRightScott` is closed. -/
theorem unpairRightScott_closed : unpairRightScott.Closed :=
  strictScott1_closed unpairRightRaw_closed
/-- Strictness of `unpairRightScott`. -/
theorem noWhnf_unpairRightScott {M : Term} (hMn : M.NoWhnf) :
    (Term.app unpairRightScott M).NoWhnf := noWhnf_strictScott1 unpairRightRaw_closed hMn
/-- Evaluation of `unpairRightScott`. -/
theorem isScottWhnf_unpairRightScott {M : Term} {n : ℕ} (hMn : IsScottWhnf M n) :
    IsScottWhnf (.app unpairRightScott M) (Nat.unpair n).2 :=
  IsScottWhnf.of_whnfSteps (whnfSteps_strictScott1 unpairRightRaw_closed hMn)
    (isScottWhnf_unpairRightRaw n)

/-! ### Lambda-Definability of Partial Recursive Functions -/

private def precLoopBody (tcf tcg : Term) : Term :=
  .lam (.lam (.lam (.app (.app (.var 0) (.app tcf (.var 1)))
    (.lam (.app tcg (.app (.app natPairScott (.var 2))
      (.app (.app natPairScott (.var 0)) (.app (.app (.var 3) (.var 2)) (.var 0)))))))))
private lemma precLoopBody_closed {tcf tcg : Term} (hf : tcf.Closed) (hg : tcg.Closed) :
    (precLoopBody tcf tcg).Closed := by
  simp [precLoopBody, hf.closedAt, hg.closedAt, natPairScott_closed.closedAt]
private def precLoop (tcf tcg : Term) : Term := fixApp (precLoopBody tcf tcg)
private lemma precLoop_closed {tcf tcg : Term} (hf : tcf.Closed) (hg : tcg.Closed) :
    (precLoop tcf tcg).Closed := fixApp_closed (precLoopBody_closed hf hg)

private lemma whnfSteps_precLoop_head {tcf tcg A K : Term}
    (hf : tcf.Closed) (hg : tcg.Closed) (hAc : A.Closed) (hKc : K.Closed) :
    WhnfSteps (.app (.app (precLoop tcf tcg) A) K)
      (.app (.app K (.app tcf A))
        (.lam (.app tcg (.app (.app natPairScott A)
          (.app (.app natPairScott (.var 0)) (.app (.app (precLoop tcf tcg) A) (.var 0))))))) := by
  have hloopc := precLoop_closed hf hg
  exact whnfSteps_fixApp_lam3 rfl (precLoopBody_closed hf hg) (by simp [sh hloopc, sh hAc,
    sh hKc, su hloopc, su hf, su hg, su natPairScott_closed, su hAc])

private lemma precLoop_eval {cf cg : Nat.Partrec.Code} {tcf tcg : Term}
    (hfc : tcf.Closed) (hgc : tcg.Closed)
    (ihf : ∀ (M : Term) (n : ℕ), M.Closed → IsScottWhnf M n →
      (∀ y ∈ cf.eval n, IsScottWhnf (.app tcf M) y) ∧
        (¬ (cf.eval n).Dom → (Term.app tcf M).NoWhnf))
    (ihg : ∀ (M : Term) (n : ℕ), M.Closed → IsScottWhnf M n →
      (∀ y ∈ cg.eval n, IsScottWhnf (.app tcg M) y) ∧
        (¬ (cg.eval n).Dom → (Term.app tcg M).NoWhnf))
    (hgstrict : ∀ M : Term, M.Closed → M.NoWhnf → (Term.app tcg M).NoWhnf)
    {a : ℕ} {A : Term} (hAc : A.Closed) (hAa : IsScottWhnf A a) :
    ∀ (k : ℕ) (K : Term), K.Closed → IsScottWhnf K k →
      (∀ y ∈ (Nat.Partrec.Code.prec cf cg).eval (Nat.pair a k),
        IsScottWhnf (.app (.app (precLoop tcf tcg) A) K) y) ∧
      (¬ ((Nat.Partrec.Code.prec cf cg).eval (Nat.pair a k)).Dom →
        (Term.app (.app (precLoop tcf tcg) A) K).NoWhnf) := by
  intro k; induction k with
  | zero =>
    intro K hKc hKk
    have hhead := (whnfSteps_precLoop_head hfc hgc hAc hKc).trans (hKk.elim_zero (.app tcf A) _)
    rw [Nat.Partrec.Code.eval_prec_zero]; obtain ⟨h1, h2⟩ := ihf A a hAc hAa
    exact ⟨fun y hy => IsScottWhnf.of_whnfSteps hhead (h1 y hy), fun h => (h2 h).of_whnfSteps hhead⟩
  | succ k ihk =>
    intro K hKc hKk; have hloopc := precLoop_closed hfc hgc
    obtain ⟨K', hK'c, hK'k, hElim⟩ := hKk.elim_succ (.app tcf A)
      (.lam (.app tcg (.app (.app natPairScott A)
        (.app (.app natPairScott (.var 0)) (.app (.app (precLoop tcf tcg) A) (.var 0))))))
    let innerPair : Term := .app (.app natPairScott K') (.app (.app (precLoop tcf tcg) A) K')
    let outerPair : Term := .app (.app natPairScott A) innerPair
    have hrecc := app_closed (app_closed hloopc hAc) hK'c
    have hinnerc := app_closed (app_closed natPairScott_closed hK'c) hrecc
    have houterc := app_closed (app_closed natPairScott_closed hAc) hinnerc
    have hstep : WhnfSteps (.app (.app (precLoop tcf tcg) A) K) (.app tcg outerPair) :=
      (whnfSteps_precLoop_head hfc hgc hAc hKc).trans (hElim.trans (whnfSteps_beta_eq
        (by simp [outerPair, innerPair, su hgc, su natPairScott_closed, su hAc, su hloopc])))
    obtain ⟨ih1, ih2⟩ := ihk K' hK'c hK'k
    have mk_outer {v : ℕ} (hv : v ∈ (cf.prec cg).eval (Nat.pair a k)) :
        IsScottWhnf outerPair (Nat.pair a (Nat.pair k v)) :=
      isScottWhnf_natPairScott hinnerc hAa (isScottWhnf_natPairScott hrecc hK'k (ih1 v hv))
    rw [Nat.Partrec.Code.eval_prec_succ, Part.bind_eq_bind]; constructor
    · intro y hy; obtain ⟨v, hv, hy'⟩ := Part.mem_bind_iff.mp hy
      exact IsScottWhnf.of_whnfSteps hstep ((ihg outerPair _ houterc (mk_outer hv)).1 y hy')
    · intro hnd
      by_cases hdom : ((Nat.Partrec.Code.prec cf cg).eval (Nat.pair a k)).Dom
      · obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
        have hgnd : ¬ (cg.eval (Nat.pair a (Nat.pair k v))).Dom := fun h =>
          let ⟨y, hy⟩ := Part.dom_iff_mem.mp h
          hnd (Part.dom_iff_mem.mpr ⟨y, Part.mem_bind hv hy⟩)
        exact ((ihg outerPair _ houterc (mk_outer hv)).2 hgnd).of_whnfSteps hstep
      · exact (hgstrict outerPair houterc (noWhnf_natPairScott_right hinnerc hAa
          (noWhnf_natPairScott_right hrecc hK'k (ih2 hdom)))).of_whnfSteps hstep

private def rfindLoopBody (tcf : Term) : Term :=
  .lam (.lam (.lam (.app (.app (.app tcf (.app (.app natPairScott (.var 1)) (.var 0))) (.var 0))
    (.lam (.app (.app (.var 3) (.var 2)) (.app scottSucc (.var 1)))))))
private lemma rfindLoopBody_closed {tcf : Term} (hf : tcf.Closed) :
    (rfindLoopBody tcf).Closed := by
  simp [rfindLoopBody, hf.closedAt, natPairScott_closed.closedAt, scottSucc_closed.closedAt]
private def rfindLoop (tcf : Term) : Term := fixApp (rfindLoopBody tcf)
private lemma rfindLoop_closed {tcf : Term} (hf : tcf.Closed) : (rfindLoop tcf).Closed :=
  fixApp_closed (rfindLoopBody_closed hf)

private lemma whnfSteps_rfindLoop_body {tcf A M : Term}
    (hf : tcf.Closed) (hAc : A.Closed) (hMc : M.Closed) :
    WhnfSteps (.app (.app (.app (rfindLoopBody tcf) (rfindLoop tcf)) A) M)
      (.app (.app (.app tcf (.app (.app natPairScott A) M)) M)
        (.lam (.app (.app (rfindLoop tcf) A) (.app scottSucc M)))) := by
  have hloopc := rfindLoop_closed hf; rw [rfindLoopBody]
  exact whnfSteps_lam3_eq (by simp [sh hloopc, sh hAc, sh hMc, su hf, su natPairScott_closed,
    su hAc, su hloopc, su scottSucc_closed])

private lemma whnfSteps_rfindLoop_head {tcf A M : Term}
    (hf : tcf.Closed) (hAc : A.Closed) (hMc : M.Closed) :
    WhnfSteps (.app (.app (rfindLoop tcf) A) M)
      (.app (.app (.app tcf (.app (.app natPairScott A) M)) M)
        (.lam (.app (.app (rfindLoop tcf) A) (.app scottSucc M)))) :=
  (WhnfSteps.appLeft (WhnfSteps.appLeft (whnfSteps_fixApp (rfindLoopBody tcf)))).trans
    (whnfSteps_rfindLoop_body hf hAc hMc)

private lemma mem_rfind_eval_iff {cf : Nat.Partrec.Code} {a m y : ℕ} :
    y ∈ (Nat.Partrec.Code.rfind' cf).eval (Nat.pair a m) ↔
      ∃ k, k ∈ Nat.rfind (fun n => (fun x => decide (x = 0)) <$> cf.eval (Nat.pair a (n + m))) ∧
        k + m = y := by
  rw [Nat.Partrec.Code.eval, Nat.unpaired, Nat.unpair_pair, Part.mem_map_iff]

private lemma rfindLoop_conv {cf : Nat.Partrec.Code} {tcf : Term} (hfc : tcf.Closed)
    (ihf : ∀ (M : Term) (n : ℕ), M.Closed → IsScottWhnf M n →
      (∀ y ∈ cf.eval n, IsScottWhnf (.app tcf M) y) ∧
        (¬ (cf.eval n).Dom → (Term.app tcf M).NoWhnf))
    {a : ℕ} {A : Term} (hAc : A.Closed) (hAa : IsScottWhnf A a) :
    ∀ (k m y : ℕ) (M : Term), M.Closed → IsScottWhnf M m →
      k ∈ Nat.rfind (fun n => (fun x => decide (x = 0)) <$> cf.eval (Nat.pair a (n + m))) →
      k + m = y → IsScottWhnf (.app (.app (rfindLoop tcf) A) M) y := by
  intro k; induction k with
  | zero =>
    intro m y M hMc hMm hk hy; obtain rfl : m = y := by omega
    have hspec := Nat.rfind_spec hk; rw [Part.map_eq_map, Part.mem_map_iff] at hspec
    obtain ⟨v, hv, hvb⟩ := hspec; obtain rfl : v = 0 := by simpa using hvb
    rw [Nat.zero_add] at hv
    have hpairc := app_closed (app_closed natPairScott_closed hAc) hMc
    have htest := (ihf _ _ hpairc (isScottWhnf_natPairScott hMc hAa hMm)).1 0 hv
    exact IsScottWhnf.of_whnfSteps
      ((whnfSteps_rfindLoop_head hfc hAc hMc).trans (htest.elim_zero M _)) hMm
  | succ k ih =>
    intro m y M hMc hMm hk hy
    have hmin := Nat.rfind_min hk (Nat.zero_lt_succ k)
    rw [Part.map_eq_map, Part.mem_map_iff] at hmin
    obtain ⟨v, hv, hvb⟩ := hmin
    obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by simpa using hvb)
    rw [Nat.zero_add] at hv
    have hpairc := app_closed (app_closed natPairScott_closed hAc) hMc
    have htest := (ihf _ _ hpairc (isScottWhnf_natPairScott hMc hAa hMm)).1 (v' + 1) hv
    obtain ⟨_, _, _, hElim⟩ := htest.elim_succ M
      (.lam (.app (.app (rfindLoop tcf) A) (.app scottSucc M)))
    have hloopc := rfindLoop_closed hfc
    have hstep : WhnfSteps (.app (.app (rfindLoop tcf) A) M)
        (.app (.app (rfindLoop tcf) A) (.app scottSucc M)) :=
      (whnfSteps_rfindLoop_head hfc hAc hMc).trans (hElim.trans (whnfSteps_beta_eq
        (by simp [su hloopc, su hAc, su scottSucc_closed, su hMc])))
    have hk' : k ∈ Nat.rfind (fun n =>
        (fun x => decide (x = 0)) <$> cf.eval (Nat.pair a (n + (m + 1)))) := by
      refine Nat.mem_rfind.mpr ⟨?_, fun {j} hj => ?_⟩
      · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using Nat.rfind_spec hk
      · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          Nat.rfind_min hk (Nat.add_lt_add_right hj 1)
    exact IsScottWhnf.of_whnfSteps hstep (ih (m + 1) y (.app scottSucc M)
      (app_closed scottSucc_closed hMc) (isScottWhnf_scottSucc hMc hMm) hk' (by omega))

private lemma rfindLoop_div_aux {cf : Nat.Partrec.Code} {tcf : Term} (hfc : tcf.Closed)
    (ihf : ∀ (M : Term) (n : ℕ), M.Closed → IsScottWhnf M n →
      (∀ y ∈ cf.eval n, IsScottWhnf (.app tcf M) y) ∧
        (¬ (cf.eval n).Dom → (Term.app tcf M).NoWhnf))
    {a : ℕ} {A : Term} (hAc : A.Closed) (hAa : IsScottWhnf A a) :
    ∀ (N m : ℕ) (M : Term), M.Closed → IsScottWhnf M m →
      ¬ ((Nat.Partrec.Code.rfind' cf).eval (Nat.pair a m)).Dom →
      ∀ b : Term, ¬ WhnfN N (.app (.app (rfindLoop tcf) A) M) (.lam b) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ihN =>
    intro m M hMc hMm hnd b hwn
    have hpairc := app_closed (app_closed natPairScott_closed hAc) hMc
    have hpair := isScottWhnf_natPairScott hMc hAa hMm
    by_cases hdom : (cf.eval (Nat.pair a m)).Dom
    · obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom
      have hvne : v ≠ 0 := fun hv0 => by
        subst hv0
        have hk0 : 0 ∈ Nat.rfind
            (fun n => (fun x => decide (x = 0)) <$> cf.eval (Nat.pair a (n + m))) := by
          refine Nat.mem_rfind.mpr ⟨?_, fun {j} hj => False.elim (Nat.not_lt_zero j hj)⟩
          rw [Part.map_eq_map, Part.mem_map_iff, Nat.zero_add]; exact ⟨0, hv, by simp⟩
        exact hnd (Part.dom_iff_mem.mpr ⟨m, mem_rfind_eval_iff.mpr ⟨0, hk0, Nat.zero_add m⟩⟩)
      obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hvne
      obtain ⟨_, _, _, hElim⟩ := ((ihf _ _ hpairc hpair).1 (v' + 1) hv).elim_succ M
        (.lam (.app (.app (rfindLoop tcf) A) (.app scottSucc M)))
      have hloopc := rfindLoop_closed hfc
      have hbody : WhnfSteps (.app (.app (.app (rfindLoopBody tcf) (rfindLoop tcf)) A) M)
          (.app (.app (rfindLoop tcf) A) (.app scottSucc M)) :=
        (whnfSteps_rfindLoop_body hfc hAc hMc).trans (hElim.trans (whnfSteps_beta_eq
          (by simp [su hloopc, su hAc, su scottSucc_closed, su hMc])))
      obtain ⟨k, hk⟩ := WhnfN.of_whnfSteps hbody
      obtain ⟨_, hrem⟩ := WhnfN.lam_drop
        (.step (.appLeft (.appLeft (whnfStep_fixApp (rfindLoopBody tcf)))) hk) hwn
      have hnd' : ¬ ((Nat.Partrec.Code.rfind' cf).eval (Nat.pair a (m + 1))).Dom :=
        fun hdom' => by
        obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom'
        obtain ⟨k', hk', _⟩ := mem_rfind_eval_iff.mp hy
        have hk'' : k' + 1 ∈ Nat.rfind
            (fun n => (fun x => decide (x = 0)) <$> cf.eval (Nat.pair a (n + m))) := by
          refine Nat.mem_rfind.mpr ⟨?_, fun {j} hj => ?_⟩
          · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using Nat.rfind_spec hk'
          · cases j with
            | zero =>
              rw [Part.map_eq_map, Part.mem_map_iff]; exact ⟨v' + 1, by simpa using hv, by simp⟩
            | succ j =>
              simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
                Nat.rfind_min hk' (Nat.lt_of_add_lt_add_right hj)
        exact hnd (Part.dom_iff_mem.mpr ⟨k' + 1 + m, mem_rfind_eval_iff.mpr ⟨k' + 1, hk'', rfl⟩⟩)
      exact ihN (N - (k + 1)) (by omega) (m + 1) (.app scottSucc M)
        (app_closed scottSucc_closed hMc) (isScottWhnf_scottSucc hMc hMm) hnd' b hrem
    · have hno2 : (Term.app (.app (rfindLoop tcf) A) M).NoWhnf :=
        (((ihf _ _ hpairc hpair).2 hdom |>.app_left M).app_left _).of_whnfSteps
          (whnfSteps_rfindLoop_head hfc hAc hMc)
      exact (Term.noWhnf_iff _).mp hno2 b hwn.to_whnfSteps

private lemma mem_pair_eval {cf cg : Nat.Partrec.Code} {n y : ℕ} :
    y ∈ (cf.pair cg).eval n ↔ ∃ a ∈ cf.eval n, ∃ b ∈ cg.eval n, Nat.pair a b = y := by
  change y ∈ (cf.eval n).bind (fun a => (cg.eval n).map (Nat.pair a)) ↔ _
  simp only [Part.mem_bind_iff, Part.mem_map_iff]
private lemma mem_comp_eval {cf cg : Nat.Partrec.Code} {n y : ℕ} :
    y ∈ (cf.comp cg).eval n ↔ ∃ a ∈ cg.eval n, y ∈ cf.eval a := by
  change y ∈ (cg.eval n).bind cf.eval ↔ _; exact Part.mem_bind_iff
private def unpairPairApp (loop : Term) : Term :=
  strictScott1 (.lam (.app (.app loop (.app unpairLeftScott (.var 0)))
    (.app unpairRightScott (.var 0))))
private lemma unpairPairApp_body_closed {loop : Term} (hloopc : loop.Closed) :
    (Term.lam (.app (.app loop (.app unpairLeftScott (.var 0)))
      (.app unpairRightScott (.var 0)))).Closed := by
  simp [hloopc.closedAt, unpairLeftScott_closed.closedAt, unpairRightScott_closed.closedAt]
private lemma unpairPairApp_head {loop M : Term} {n : ℕ}
    (hloopc : loop.Closed) (hMn : IsScottWhnf M n) :
    WhnfSteps (.app (unpairPairApp loop) M)
      (.app (.app loop (.app unpairLeftScott (scott n))) (.app unpairRightScott (scott n))) :=
  (whnfSteps_strictScott1 (unpairPairApp_body_closed hloopc) hMn).trans (whnfSteps_beta_eq
    (by simp [su hloopc, su unpairLeftScott_closed, su unpairRightScott_closed]))

/-- Strict Scott-numeral $\lambda$-definability for every `c : Nat.Partrec.Code`. -/
theorem partrecCode_scott_definable (c : Nat.Partrec.Code) :
    ∃ t : Term, t.Closed ∧
      (∀ M : Term, M.Closed → M.NoWhnf → (Term.app t M).NoWhnf) ∧
      (∀ (M : Term) (n : ℕ), M.Closed → IsScottWhnf M n →
        (∀ y ∈ c.eval n, IsScottWhnf (.app t M) y) ∧
        (¬ (c.eval n).Dom → (Term.app t M).NoWhnf)) := by
  induction c with
  | zero =>
    let t : Term := .lam (.app (.app (.var 0) scottZero) (.lam scottZero))
    have hhead (M : Term) : WhnfSteps (.app t M) (.app (.app M scottZero) (.lam scottZero)) :=
      whnfSteps_beta_eq (by simp [su scottZero_closed])
    refine ⟨t, by simp [t, scottZero_closed.closedAt],
      fun M _ hMn => ((hMn.app_left scottZero).app_left _).of_whnfSteps (hhead M),
      fun M n _ hMn => ⟨fun y hy => ?_, fun h => False.elim (h (by
        simp [Nat.Partrec.Code.eval, pure, PFun.pure]))⟩⟩
    obtain rfl : y = 0 := by simpa [Nat.Partrec.Code.eval, pure, PFun.pure] using hy
    cases n with
    | zero =>
      exact IsScottWhnf.of_whnfSteps ((hhead M).trans (hMn.elim_zero scottZero _))
        (isScottWhnf_scott 0)
    | succ n =>
      obtain ⟨_, _, _, hE⟩ := hMn.elim_succ scottZero (.lam scottZero)
      exact IsScottWhnf.of_whnfSteps ((hhead M).trans (hE.trans (whnfSteps_beta_eq
        (by simp [su scottZero_closed])))) (isScottWhnf_scott 0)
  | succ =>
    let t : Term := .lam (.app (.app (.var 0) (.app scottSucc scottZero))
      (.lam (.app scottSucc (.app scottSucc (.var 0)))))
    have hhead (M : Term) : WhnfSteps (.app t M) (.app (.app M (.app scottSucc scottZero))
        (.lam (.app scottSucc (.app scottSucc (.var 0))))) :=
      whnfSteps_beta_eq (by simp [su scottSucc_closed, su scottZero_closed])
    refine ⟨t, by simp [t, scottSucc_closed.closedAt, scottZero_closed.closedAt],
      fun M _ hMn => ((hMn.app_left _).app_left _).of_whnfSteps (hhead M),
      fun M n _ hMn => ⟨fun y hy => ?_, fun h => False.elim (h (by simp [Nat.Partrec.Code.eval]))⟩⟩
    obtain rfl : y = n + 1 := by simpa [Nat.Partrec.Code.eval] using hy
    cases n with
    | zero =>
      exact IsScottWhnf.of_whnfSteps ((hhead M).trans (hMn.elim_zero (.app scottSucc scottZero) _))
        (isScottWhnf_scottSucc scottZero_closed (isScottWhnf_scott 0))
    | succ n =>
      obtain ⟨P, hPc, hP, hE⟩ := hMn.elim_succ (.app scottSucc scottZero) _
      exact IsScottWhnf.of_whnfSteps ((hhead M).trans (hE.trans (whnfSteps_beta_eq
        (by simp [su scottSucc_closed]))))
        (isScottWhnf_scottSucc (app_closed scottSucc_closed hPc) (isScottWhnf_scottSucc hPc hP))
  | left =>
    refine ⟨unpairLeftScott, unpairLeftScott_closed, fun _ _ h => noWhnf_unpairLeftScott h,
      fun M n _ hMn => ⟨fun y hy => (by simpa [Nat.Partrec.Code.eval] using hy :
        y = (Nat.unpair n).1) ▸ isScottWhnf_unpairLeftScott hMn,
      fun h => False.elim (h (by simp [Nat.Partrec.Code.eval]))⟩⟩
  | right =>
    refine ⟨unpairRightScott, unpairRightScott_closed, fun _ _ h => noWhnf_unpairRightScott h,
      fun M n _ hMn => ⟨fun y hy => (by simpa [Nat.Partrec.Code.eval] using hy :
        y = (Nat.unpair n).2) ▸ isScottWhnf_unpairRightScott hMn,
      fun h => False.elim (h (by simp [Nat.Partrec.Code.eval]))⟩⟩
  | pair cf cg ihf ihg =>
    obtain ⟨tcf, hfc, hfstrict, hfeval⟩ := ihf; obtain ⟨tcg, hgc, hgstrict, hgeval⟩ := ihg
    let t : Term := .lam (.app (.app natPairScott (.app tcf (.var 0))) (.app tcg (.var 0)))
    have hhead (M : Term) :
        WhnfSteps (.app t M) (.app (.app natPairScott (.app tcf M)) (.app tcg M)) :=
      whnfSteps_beta_eq (by simp [su natPairScott_closed, su hfc, su hgc])
    refine ⟨t, by simp [t, natPairScott_closed.closedAt, hfc.closedAt, hgc.closedAt],
      fun M hMc hMn => (noWhnf_natPairScott_left (app_closed hgc hMc)
        (hfstrict M hMc hMn)).of_whnfSteps (hhead M), fun M n hMc hMn => ?_⟩
    have htcgMc := app_closed hgc hMc
    obtain ⟨hf1, hf2⟩ := hfeval M n hMc hMn; obtain ⟨hg1, hg2⟩ := hgeval M n hMc hMn
    refine ⟨fun y hy => ?_, fun hnd => ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_pair_eval.mp hy
      exact IsScottWhnf.of_whnfSteps (hhead M)
        (isScottWhnf_natPairScott htcgMc (hf1 a ha) (hg1 b hb))
    · by_cases hdomf : (cf.eval n).Dom
      · obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp hdomf
        have hdomg : ¬ (cg.eval n).Dom := fun hgdom => let ⟨b, hb⟩ := Part.dom_iff_mem.mp hgdom
          hnd (Part.dom_iff_mem.mpr ⟨Nat.pair a b, mem_pair_eval.mpr ⟨a, ha, b, hb, rfl⟩⟩)
        exact (noWhnf_natPairScott_right htcgMc (hf1 a ha) (hg2 hdomg)).of_whnfSteps (hhead M)
      · exact (noWhnf_natPairScott_left htcgMc (hf2 hdomf)).of_whnfSteps (hhead M)
  | comp cf cg ihf ihg =>
    obtain ⟨tcf, hfc, hfstrict, hfeval⟩ := ihf; obtain ⟨tcg, hgc, hgstrict, hgeval⟩ := ihg
    let t : Term := .lam (.app tcf (.app tcg (.var 0)))
    have hhead (M : Term) : WhnfSteps (.app t M) (.app tcf (.app tcg M)) :=
      whnfSteps_beta_eq (by simp [su hfc, su hgc])
    refine ⟨t, by simp [t, hfc.closedAt, hgc.closedAt],
      fun M hMc hMn => (hfstrict _ (app_closed hgc hMc)
        (hgstrict M hMc hMn)).of_whnfSteps (hhead M), fun M n hMc hMn => ?_⟩
    have htcgMc := app_closed hgc hMc; obtain ⟨hg1, hg2⟩ := hgeval M n hMc hMn
    refine ⟨fun y hy => ?_, fun hnd => ?_⟩
    · obtain ⟨a, ha, hy'⟩ := mem_comp_eval.mp hy
      exact IsScottWhnf.of_whnfSteps (hhead M) ((hfeval _ a htcgMc (hg1 a ha)).1 y hy')
    · by_cases hdomg : (cg.eval n).Dom
      · obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp hdomg
        have hdomf : ¬ (cf.eval a).Dom := fun hfdom => let ⟨y, hy⟩ := Part.dom_iff_mem.mp hfdom
          hnd (Part.dom_iff_mem.mpr ⟨y, mem_comp_eval.mpr ⟨a, ha, hy⟩⟩)
        exact ((hfeval _ a htcgMc (hg1 a ha)).2 hdomf).of_whnfSteps (hhead M)
      · exact (hfstrict _ htcgMc (hg2 hdomg)).of_whnfSteps (hhead M)
  | prec cf cg ihf ihg =>
    obtain ⟨tcf, hfc, _, hfeval⟩ := ihf; obtain ⟨tcg, hgc, hgstrict, hgeval⟩ := ihg
    have hloopc := precLoop_closed hfc hgc
    refine ⟨unpairPairApp (precLoop tcf tcg),
      strictScott1_closed (unpairPairApp_body_closed hloopc),
      fun _ _ hMn => noWhnf_strictScott1 (unpairPairApp_body_closed hloopc) hMn,
      fun M n _ hMn => ?_⟩
    have hhead := unpairPairApp_head hloopc hMn
    obtain ⟨he1, he2⟩ := precLoop_eval hfc hgc hfeval hgeval hgstrict
      (app_closed unpairLeftScott_closed (scott_closed n))
      (isScottWhnf_unpairLeftScott (isScottWhnf_scott n)) n.unpair.2 _
      (app_closed unpairRightScott_closed (scott_closed n))
      (isScottWhnf_unpairRightScott (isScottWhnf_scott n))
    rw [Nat.pair_unpair] at he1 he2
    exact ⟨fun y hy => IsScottWhnf.of_whnfSteps hhead (he1 y hy),
      fun h => (he2 h).of_whnfSteps hhead⟩
  | rfind' cf ihf =>
    obtain ⟨tcf, hfc, _, hfeval⟩ := ihf; have hloopc := rfindLoop_closed hfc
    refine ⟨unpairPairApp (rfindLoop tcf),
      strictScott1_closed (unpairPairApp_body_closed hloopc),
      fun _ _ hMn => noWhnf_strictScott1 (unpairPairApp_body_closed hloopc) hMn,
      fun M n _ hMn => ?_⟩
    have hAc := app_closed unpairLeftScott_closed (scott_closed n)
    have hKc := app_closed unpairRightScott_closed (scott_closed n)
    have hAa := isScottWhnf_unpairLeftScott (isScottWhnf_scott n)
    have hKk := isScottWhnf_unpairRightScott (isScottWhnf_scott n)
    have hhead := unpairPairApp_head hloopc hMn
    refine ⟨fun y hy => ?_, fun hnd => ?_⟩
    · rw [← Nat.pair_unpair n] at hy; obtain ⟨k, hk, hyk⟩ := mem_rfind_eval_iff.mp hy
      exact IsScottWhnf.of_whnfSteps hhead
        (rfindLoop_conv hfc hfeval hAc hAa k n.unpair.2 y _ hKc hKk hk hyk)
    · rw [← Nat.pair_unpair n] at hnd
      have hno : (Term.app (.app (rfindLoop tcf) (.app unpairLeftScott (scott n)))
          (.app unpairRightScott (scott n))).NoWhnf := by
        rw [Term.noWhnf_iff]; intro b hwn; obtain ⟨N, hwnN⟩ := WhnfN.of_whnfSteps hwn
        exact rfindLoop_div_aux hfc hfeval hAc hAa N n.unpair.2 _ hKc hKk hnd b hwnN
      exact hno.of_whnfSteps hhead

/-- Strict Church-numeral $\lambda$-definability for every `c : Nat.Partrec.Code`. -/
theorem partrecCode_lambda_definable_strict (c : Nat.Partrec.Code) :
    ∃ t : Term, t.Closed ∧
      (∀ n y : ℕ, y ∈ c.eval n → BetaEquiv (.app t (church n)) (church y)) ∧
      (∀ n : ℕ, ¬ (c.eval n).Dom → (Term.app t (church n)).NoWhnf) := by
  obtain ⟨tc, htc, _, hceval⟩ := partrecCode_scott_definable c
  let t : Term := .lam (.app scottToChurch (.app tc (.app churchToScott (.var 0))))
  have hhead (n : ℕ) : WhnfSteps (.app t (church n))
      (.app scottToChurch (.app tc (.app churchToScott (church n)))) :=
    whnfSteps_beta_eq (by simp [su scottToChurch_closed, su htc, su churchToScott_closed])
  refine ⟨t, by simp [t, scottToChurch_closed.closedAt, htc.closedAt,
    churchToScott_closed.closedAt], fun n y hy => (hhead n).betaEquiv.trans
      (betaEquiv_scottToChurch ((hceval _ n (app_closed churchToScott_closed (church_closed n))
        (isScottWhnf_churchToScott n)).1 y hy)),
    fun n hnd => (scottToChurch_noWhnf ((hceval _ n (app_closed churchToScott_closed
      (church_closed n)) (isScottWhnf_churchToScott n)).2 hnd)).of_whnfSteps (hhead n)⟩

/-- Strict Church-numeral $\lambda$-definability for every partial recursive function
`f : ℕ →. ℕ`: `t · church n ≡β church y` whenever `y ∈ f n`, and `(t · church n).NoWhnf`
whenever `¬ (f n).Dom`. -/
theorem nat_partrec_lambda_definable_strict {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ t : Term, t.Closed ∧
      (∀ n y : ℕ, y ∈ f n → BetaEquiv (.app t (church n)) (church y)) ∧
      (∀ n : ℕ, ¬ (f n).Dom → (Term.app t (church n)).NoWhnf) := by
  obtain ⟨c, rfl⟩ := Nat.Partrec.Code.exists_code.mp hf
  exact partrecCode_lambda_definable_strict c

/-- Church-numeral $\lambda$-definability for every partial recursive function `f : ℕ →. ℕ`. -/
theorem nat_partrec_lambda_definable {f : ℕ →. ℕ} (hf : Nat.Partrec f) :
    ∃ t : Term, t.Closed ∧ ∀ n y : ℕ, y ∈ f n → BetaEquiv (.app t (church n)) (church y) := by
  obtain ⟨t, htc, hconv, _⟩ := nat_partrec_lambda_definable_strict hf; exact ⟨t, htc, hconv⟩

/-- Every total computable function `f : ℕ → ℕ` is $\lambda$-definable on Church numerals. -/
theorem computable_lambda_definable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ t : Term, t.Closed ∧ ∀ n : ℕ, BetaEquiv (.app t (church n)) (church (f n)) := by
  obtain ⟨t, htc, hconv⟩ := nat_partrec_lambda_definable (Partrec.nat_iff.mp hf.partrec)
  exact ⟨t, htc, fun n => hconv n (f n) (Part.mem_some (f n))⟩

/-- Concrete positive witness: `Nat.succ` is $\lambda$-definable on Church numerals. -/
theorem exists_lambda_definable_succ :
    ∃ t : Term, t.Closed ∧ ∀ n : ℕ, BetaEquiv (.app t (church n)) (church (n + 1)) :=
  computable_lambda_definable Computable.succ

/-- Concrete diverging witness: the everywhere undefined function has a closed $\lambda$-term
diverging (`Term.NoWhnf`) on every Church numeral. -/
theorem exists_lambda_definable_none_noWhnf :
    ∃ t : Term, t.Closed ∧ ∀ n : ℕ, (Term.app t (church n)).NoWhnf := by
  obtain ⟨t, htc, _, hdiv⟩ := nat_partrec_lambda_definable_strict Nat.Partrec.none
  exact ⟨t, htc, fun n => hdiv n (by simp)⟩

end LambdaCalculus
