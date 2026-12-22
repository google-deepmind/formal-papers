module

public import PaperLib.Computability.InfiniteTime.WelchDuality

/-!
# Spatial Locality, Trajectory Determination, and Blank-Tape Separation

This module develops the transfinite $1$-tape zero-cleaner (`zeroCleanerITTM1`), finite-stage
spatial locality and prefix determination for $1$-tape Infinite-Time Turing Machines,
Hamkins–Seabold ordinal-shift trajectory determination for $1$-tape and $3$-tape ITTMs, and the
blank-tape detection separation (`allZeroDetectorITTM3`) between $3$-tape ITTMs and finite-time
$1$-tape ITTMs.

## Main declarations

- `zeroCleanerITTM1`, `zeroCleanerITTM1_firstHaltsAt`, `zeroCleanerITTM1_computesUnaryCleanly`,
  `isOneTapeITTMComputableUnary_const_zero`, `not_computesUnaryCleanly_zeroCleanerITTM1_succ`:
  the transfinite $1$-tape zero-cleaner machine and its clean-computability properties.
- `ITTM1.head_le_of_evalConfig_nat`, `ITTM1.tape_eq_of_evalConfig_nat`,
  `ITTM1.evalConfig_nat_truncate_eq_of_eq_lt`: finite-stage locality and finite-prefix
  determination for $1$-tape ITTMs.
- `ITTM1.transfiniteTrajectory_add_eq_of_eq`, `ITTM1.evalConfig_add_eq_of_evalConfig_eq`,
  `ITTM3.transfiniteTrajectory_add_eq_of_eq`,
  `ITTM3.evalConfigTapes_add_eq_of_evalConfigTapes_eq`, `ITTM3.evalConfig_add_eq_of_evalConfig_eq`:
  two-ordinal Hamkins–Seabold trajectory determination for $1$-tape and $3$-tape ITTMs.
- `allZeroDetectorITTM3`, `allZeroDetectorITTM3_firstHaltsAt_blank`,
  `allZeroDetectorITTM3_evalPartFun_blank`, `allZeroDetectorITTM3_evalPartFun_of_ne_blank`,
  `isITTMComputable_allZeroDetector`: the $2$-work-state $3$-tape blank-tape detector.
- `ITTM1.firstHaltsAt_update_blank_of_firstHaltsAt_nat`,
  `ITTM1.not_computes_allZeroDetector_in_finite_steps`: finite-time $1$-tape obstruction to
  blank-tape detection.
-/

@[expose] public section

section ZeroCleanerMachine

/-- Explicit $1$-work-state $1$-tape ITTM that overwrites every cell with `false` while moving right
during finite stages $k < \omega$, enters `ITTMState.limit` at head $0$ with $\widehat{0}$ at
$\omega$, and halts at head $0$ with $\widehat{0}$ at $\omega + 1$. -/
def zeroCleanerITTM1 : ITTM1 1 where
  initState := .work 0
  trans q _ := match q with | .work _ => (.work 0, false, .right) | .limit => (.halt, false, .stay)

/-- Definitional equality for `zeroCleanerITTM1`. -/
lemma zeroCleanerITTM1_def : zeroCleanerITTM1 =
    { initState := .work 0
      trans := fun q _ ↦ match q with
        | .work _ => (.work 0, false, .right)
        | .limit => (.halt, false, .stay) } := rfl

/-- The initial state of `zeroCleanerITTM1` is `ITTMState.work 0`. -/
@[simp, grind =] lemma zeroCleanerITTM1_initState : zeroCleanerITTM1.initState = .work 0 := rfl

/-- In working state `i : Fin 1`, `zeroCleanerITTM1` writes `false`, moves right, and remains in
`ITTMState.work 0`. -/
@[simp, grind =] lemma zeroCleanerITTM1_trans_work (i : Fin 1) (b : Bool) :
    zeroCleanerITTM1.trans (.work i) b = (.work 0, false, .right) := rfl

/-- In `ITTMActiveState.limit`, `zeroCleanerITTM1` writes `false`, stays put, and halts. -/
@[simp, grind =] lemma zeroCleanerITTM1_trans_limit (b : Bool) :
    zeroCleanerITTM1.trans .limit b = (.halt, false, .stay) := rfl

/-- At every finite ordinal stage $k \in \mathbb{N}$, `zeroCleanerITTM1` on `input` is in
`ITTMState.work 0` at head $k$, with cells $i < k$ equal to `false` and cells $i \ge k$ equal to
`input i`. -/
theorem zeroCleanerITTM1_evalConfig_nat (input : ℕ → Bool) (k : ℕ) :
    zeroCleanerITTM1.evalConfig input (k : Ordinal.{0}) =
      ⟨.work 0, k, fun i ↦ if i < k then false else input i⟩ := by
  induction k with
  | zero => rw [Nat.cast_zero, ITTM1.evalConfig_zero]; ext <;> simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ITTM1.evalConfig_add_one, ih, ITTM1.step_work]
    simp only [zeroCleanerITTM1_trans_work, HeadDir.move_right]
    refine OneTapeTMConfig.ext rfl rfl (funext fun i ↦ ?_); dsimp only
    rcases eq_or_ne i k with rfl | hne
    · simp
    · rw [Function.update_of_ne hne]; simp only [show (i < k + 1 ↔ i < k) from
        ⟨fun h ↦ Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne, Nat.lt_succ_of_lt⟩]

/-- At limit stage $\omega$, `zeroCleanerITTM1` on `input` enters `ITTMState.limit` at head $0$
with the blank tape $\widehat{0}$. -/
theorem zeroCleanerITTM1_evalConfig_omega0 (input : ℕ → Bool) :
    zeroCleanerITTM1.evalConfig input Ordinal.omega0 = ⟨.limit, 0, unaryTape 0⟩ := by
  have : Nonempty (Set.Iio Ordinal.omega0) := ⟨⟨0, Ordinal.isSuccLimit_omega0.bot_lt⟩⟩
  rw [zeroCleanerITTM1.evalConfig_of_isSuccLimit input Ordinal.isSuccLimit_omega0]
  refine OneTapeTMConfig.ext rfl rfl (funext fun i ↦ ?_); dsimp only
  rw [OneTapeTMConfig.limSupConfig_tape_apply, unaryTape_eq_false_iff.mpr (Nat.zero_le i),
    bool_limsup_atTop_eq_false_iff]
  refine ⟨⟨((i + 1 : ℕ) : Ordinal.{0}), Ordinal.natCast_lt_omega0 (i + 1)⟩, ?_⟩
  rintro ⟨β, hβ⟩ hle; obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hβ
  rw [zeroCleanerITTM1_evalConfig_nat input k]
  simp only [Nat.lt_of_succ_le (Nat.cast_le.1 (Subtype.mk_le_mk.1 hle)), ↓reduceIte]

/-- At ordinal stage $\omega + 1$, `zeroCleanerITTM1` on `input` enters `ITTMState.halt` at head
$0$ with the blank tape $\widehat{0}$. -/
theorem zeroCleanerITTM1_evalConfig_omega0_add_one (input : ℕ → Bool) :
    zeroCleanerITTM1.evalConfig input (Ordinal.omega0 + 1) = ⟨.halt, 0, unaryTape 0⟩ := by
  rw [ITTM1.evalConfig_add_one, zeroCleanerITTM1_evalConfig_omega0, ITTM1.step_limit]
  simp only [zeroCleanerITTM1_trans_limit, HeadDir.move_stay,
    update_unaryTape_false_of_le (Nat.zero_le 0)]

/-- On any input tape `input`, `zeroCleanerITTM1` first halts at ordinal stage $\omega + 1$. -/
theorem zeroCleanerITTM1_firstHaltsAt (input : ℕ → Bool) :
    zeroCleanerITTM1.FirstHaltsAt input (Ordinal.omega0 + 1) := by
  rw [ITTM1.firstHaltsAt_iff]
  refine ⟨by rw [zeroCleanerITTM1_evalConfig_omega0_add_one], fun β hβ ↦ ?_⟩
  rcases lt_or_eq_of_le (Order.lt_add_one_iff.1 hβ) with hlt | rfl
  · obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hlt; rw [zeroCleanerITTM1_evalConfig_nat]; nofun
  · rw [zeroCleanerITTM1_evalConfig_omega0]; nofun

/-- Non-tautology witness for `ITTM1.FirstHaltsAt`: `zeroCleanerITTM1` does not first halt on
`input` at stage $0$. -/
theorem zeroCleanerITTM1_not_firstHaltsAt_zero (input : ℕ → Bool) :
    ¬ zeroCleanerITTM1.FirstHaltsAt input 0 := by
  rw [ITTM1.firstHaltsAt_iff, zeroCleanerITTM1.evalConfig_zero, zeroCleanerITTM1.initConfig_state,
    zeroCleanerITTM1_initState]; rintro ⟨h, _⟩; nomatch h

/-- `zeroCleanerITTM1` cleanly computes the constant zero unary function $y \mapsto 0$. -/
theorem zeroCleanerITTM1_computesUnaryCleanly :
    zeroCleanerITTM1.ComputesUnaryCleanly (fun _ ↦ 0) := by
  rw [ITTM1.computesUnaryCleanly_iff]
  refine ⟨fun q _ ↦ by cases q <;> simp, by simp, fun y ↦ ?_⟩
  refine ⟨Ordinal.omega0 + 1, zeroCleanerITTM1_firstHaltsAt (unaryTape y), ?_, ?_⟩ <;>
    rw [zeroCleanerITTM1_evalConfig_omega0_add_one]

/-- The constant zero function $y \mapsto 0$ belongs to `IsOneTapeITTMComputableUnary`. -/
theorem isOneTapeITTMComputableUnary_const_zero : IsOneTapeITTMComputableUnary (fun _ ↦ 0) :=
  (isOneTapeITTMComputableUnary_iff _).2
    ⟨1, zeroCleanerITTM1, zeroCleanerITTM1_computesUnaryCleanly⟩

/-- `zeroCleanerITTM1` does not cleanly compute $y \mapsto y + 1$, since on $\widehat{0}$ it first
halts at $\omega + 1$ with tape $\widehat{0} \ne \widehat{1}$. -/
theorem not_computesUnaryCleanly_zeroCleanerITTM1_succ :
    ¬ zeroCleanerITTM1.ComputesUnaryCleanly (fun y ↦ y + 1) := by
  rw [ITTM1.computesUnaryCleanly_iff]; rintro ⟨_, _, hy⟩; obtain ⟨α, hfirst, htape, _⟩ := hy 0
  rw [hfirst.unique (zeroCleanerITTM1_firstHaltsAt (unaryTape 0)),
    zeroCleanerITTM1_evalConfig_omega0_add_one] at htape
  exact absurd (unaryTape_inj.mp htape) (by decide)

end ZeroCleanerMachine

section LocalityAndTrajectoryDetermination

namespace ITTM1

variable {n : ℕ}

/-- At any finite ordinal stage $k \in \mathbb{N}$, the head position of $M$ on `input` is at most
$k$. -/
theorem head_le_of_evalConfig_nat (M : ITTM1 n) (input : ℕ → Bool) (k : ℕ) :
    (M.evalConfig input (k : Ordinal.{0})).head ≤ k := by
  rw [M.evalConfig_natCast]; simpa only [M.initConfig_head, zero_add] using
    OneTapeTMConfig.iterate_head_le M.step M.step_head_le k (M.initConfig input)

/-- At any finite ordinal stage $k \in \mathbb{N}$, every cell $i \ge k$ of $M$ on `input` retains
its initial value `input i`. -/
theorem tape_eq_of_evalConfig_nat (M : ITTM1 n) (input : ℕ → Bool) (k : ℕ) {i : ℕ} (hi : k ≤ i) :
    (M.evalConfig input (k : Ordinal.{0})).tape i = input i := by
  rw [M.evalConfig_natCast, ← M.initConfig_tape input]
  exact OneTapeTMConfig.iterate_tape_eq_of_ge M.step M.step_head_le
    (fun c j hj ↦ M.step_tape_eq_of_ne_head c hj) k (M.initConfig input)
    (by simpa only [M.initConfig_head, zero_add] using hi)

/-- Finite prefix determination for $1$-tape ITTMs: if $x_1$ and $x_2$ agree on all cells $i < B$,
then for every finite stage $k \le B$ the $B$-truncated configurations of $M$ on $x_1$ and $x_2$
coincide. -/
theorem evalConfig_nat_truncate_eq_of_eq_lt (M : ITTM1 n) {x₁ x₂ : ℕ → Bool} {B : ℕ}
    (hB : ∀ i < B, x₁ i = x₂ i) (k : ℕ) (hk : k ≤ B) :
    (M.evalConfig x₁ (k : Ordinal.{0})).truncate B =
      (M.evalConfig x₂ (k : Ordinal.{0})).truncate B := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, M.evalConfig_zero, M.evalConfig_zero]
    refine OneTapeTMConfig.ext (by simp) (by simp) (funext fun i ↦ ?_)
    simp only [OneTapeTMConfig.truncate_tape_apply, M.initConfig_tape]
    split_ifs with hi
    · exact hB i hi
    · rfl
  | succ k ih =>
    replace ih := ih (Nat.le_of_succ_le hk)
    have hst : (M.evalConfig x₁ (k : Ordinal.{0})).state =
        (M.evalConfig x₂ (k : Ordinal.{0})).state := by
      simpa only [OneTapeTMConfig.truncate_state] using congrArg OneTapeTMConfig.state ih
    have hhd : (M.evalConfig x₁ (k : Ordinal.{0})).head =
        (M.evalConfig x₂ (k : Ordinal.{0})).head := by
      simpa only [OneTapeTMConfig.truncate_head] using congrArg OneTapeTMConfig.head ih
    have htp (i : ℕ) (hi : i < B) : (M.evalConfig x₁ (k : Ordinal.{0})).tape i =
        (M.evalConfig x₂ (k : Ordinal.{0})).tape i := by
      simpa only [OneTapeTMConfig.truncate_tape_apply, hi, ↓reduceIte] using
        congrFun (congrArg OneTapeTMConfig.tape ih) i
    have hscan :
        (M.evalConfig x₁ (k : Ordinal.{0})).tape (M.evalConfig x₁ (k : Ordinal.{0})).head =
          (M.evalConfig x₂ (k : Ordinal.{0})).tape (M.evalConfig x₂ (k : Ordinal.{0})).head := by
      rw [← hhd]; exact htp _ ((M.head_le_of_evalConfig_nat x₁ k).trans_lt (Nat.lt_of_succ_le hk))
    rw [Nat.cast_add, Nat.cast_one, M.evalConfig_add_one, M.evalConfig_add_one]
    rcases c₁ : M.evalConfig x₁ (k : Ordinal.{0}) with ⟨q₁, hd₁, T₁⟩
    rcases c₂ : M.evalConfig x₂ (k : Ordinal.{0}) with ⟨q₂, hd₂, T₂⟩
    rw [c₁, c₂] at hst hhd htp hscan; dsimp only at hst hhd htp hscan; subst hst hhd
    have hact (q : ITTMActiveState n) :
        (M.step ⟨q.toState, hd₁, T₁⟩).truncate B = (M.step ⟨q.toState, hd₁, T₂⟩).truncate B := by
      rw [M.step_active, M.step_active, hscan]
      refine OneTapeTMConfig.ext rfl rfl (funext fun i ↦ ?_)
      simp only [OneTapeTMConfig.truncate_tape_apply]; split_ifs with hi
      · rcases eq_or_ne i hd₁ with rfl | hne <;> simp [*, htp i hi]
      · rfl
    cases q₁ with
    | halt =>
      rw [M.step_halt, M.step_halt]; refine OneTapeTMConfig.ext rfl rfl (funext fun i ↦ ?_)
      simp only [OneTapeTMConfig.truncate_tape_apply]; split_ifs with hi
      · exact htp i hi
      · rfl
    | limit => exact hact .limit
    | work j => exact hact (.work j)

/-- If $x_1$ and $x_2$ agree on all cells $i < B$, then for every finite stage $k \le B$ the
configurations of $M$ on $x_1$ and $x_2$ have the same control state. -/
theorem evalConfig_nat_state_eq_of_eq_lt (M : ITTM1 n) {x₁ x₂ : ℕ → Bool} {B : ℕ}
    (hB : ∀ i < B, x₁ i = x₂ i) (k : ℕ) (hk : k ≤ B) :
    (M.evalConfig x₁ (k : Ordinal.{0})).state = (M.evalConfig x₂ (k : Ordinal.{0})).state := by
  simpa only [OneTapeTMConfig.truncate_state] using
    congrArg OneTapeTMConfig.state (M.evalConfig_nat_truncate_eq_of_eq_lt hB k hk)

/-- If $x_1$ and $x_2$ agree on all cells $i < B$, then for every finite stage $k \le B$ the
configurations of $M$ on $x_1$ and $x_2$ have the same head position. -/
theorem evalConfig_nat_head_eq_of_eq_lt (M : ITTM1 n) {x₁ x₂ : ℕ → Bool} {B : ℕ}
    (hB : ∀ i < B, x₁ i = x₂ i) (k : ℕ) (hk : k ≤ B) :
    (M.evalConfig x₁ (k : Ordinal.{0})).head = (M.evalConfig x₂ (k : Ordinal.{0})).head := by
  simpa only [OneTapeTMConfig.truncate_head] using
    congrArg OneTapeTMConfig.head (M.evalConfig_nat_truncate_eq_of_eq_lt hB k hk)

/-- If $x_1$ and $x_2$ agree on all cells $i < B$, then for every finite stage $k \le B$ the
configurations of $M$ on $x_1$ and $x_2$ have the same tape bit at every cell $i < B$. -/
theorem evalConfig_nat_tape_eq_of_eq_lt (M : ITTM1 n) {x₁ x₂ : ℕ → Bool} {B : ℕ}
    (hB : ∀ i < B, x₁ i = x₂ i) (k : ℕ) (hk : k ≤ B) {i : ℕ} (hi : i < B) :
    (M.evalConfig x₁ (k : Ordinal.{0})).tape i = (M.evalConfig x₂ (k : Ordinal.{0})).tape i := by
  simpa only [OneTapeTMConfig.truncate_tape_apply, hi, ↓reduceIte] using
    congrFun (congrArg OneTapeTMConfig.tape (M.evalConfig_nat_truncate_eq_of_eq_lt hB k hk)) i

/-- Hamkins–Seabold ordinal-shift trajectory determination for $1$-tape $\limsup$ trajectories from
arbitrary initial configurations $c_1, c_2$: if stage $\delta_1$ from $c_1$ equals stage $\delta_2$
from $c_2$, then stage $\delta_1 + \beta$ from $c_1$ equals stage $\delta_2 + \beta$ from $c_2$ for
every ordinal $\beta$. -/
theorem transfiniteTrajectory_add_eq_of_eq (M : ITTM1 n)
    {c₁ c₂ : OneTapeTMConfig (ITTMState n)} {δ₁ δ₂ : Ordinal.{0}}
    (hδ : transfiniteTrajectory c₁ M.step (OneTapeTMConfig.limSupConfig .limit) δ₁ =
      transfiniteTrajectory c₂ M.step (OneTapeTMConfig.limSupConfig .limit) δ₂)
    (β : Ordinal.{0}) :
    transfiniteTrajectory c₁ M.step (OneTapeTMConfig.limSupConfig .limit) (δ₁ + β) =
      transfiniteTrajectory c₂ M.step (OneTapeTMConfig.limSupConfig .limit) (δ₂ + β) := by
  induction β using Ordinal.limitRecOn with
  | zero => simpa only [add_zero] using hδ
  | add_one β ih =>
    rw [← add_assoc, ← add_assoc, transfiniteTrajectory_add_one, transfiniteTrajectory_add_one, ih]
  | limit lam hlam ih =>
    rw [transfiniteTrajectory_of_isSuccLimit _ _ _ (Ordinal.isSuccLimit_add δ₁ hlam),
      transfiniteTrajectory_of_isSuccLimit _ _ _ (Ordinal.isSuccLimit_add δ₂ hlam)]
    refine OneTapeTMConfig.ext rfl rfl (funext fun i ↦ ?_)
    rw [OneTapeTMConfig.limSupConfig_tape_apply, OneTapeTMConfig.limSupConfig_tape_apply,
      bool_limsup_atTop_ordinal_add δ₁ hlam (fun α ↦
        (transfiniteTrajectory c₁ M.step (OneTapeTMConfig.limSupConfig .limit) α).tape i),
      bool_limsup_atTop_ordinal_add δ₂ hlam (fun α ↦
        (transfiniteTrajectory c₂ M.step (OneTapeTMConfig.limSupConfig .limit) α).tape i)]
    congr 2 with ⟨γ, hγ⟩; rw [ih γ hγ]

/-- Hamkins–Seabold two-ordinal trajectory determination for $1$-tape ITTMs: if
`M.evalConfig x₁ δ₁ = M.evalConfig x₂ δ₂`, then `M.evalConfig x₁ (δ₁ + β) =
M.evalConfig x₂ (δ₂ + β)` for every ordinal $\beta$. -/
theorem evalConfig_add_eq_of_evalConfig_eq (M : ITTM1 n) {x₁ x₂ : ℕ → Bool}
    {δ₁ δ₂ : Ordinal.{0}} (hδ : M.evalConfig x₁ δ₁ = M.evalConfig x₂ δ₂) (β : Ordinal.{0}) :
    M.evalConfig x₁ (δ₁ + β) = M.evalConfig x₂ (δ₂ + β) := by
  rw [evalConfig_def, evalConfig_def] at hδ ⊢; exact M.transfiniteTrajectory_add_eq_of_eq hδ β

/-- Same-stage specialization of `ITTM1.evalConfig_add_eq_of_evalConfig_eq` at
$\delta_1 = \delta_2 = \delta$. -/
theorem evalConfig_add_congr (M : ITTM1 n) {x₁ x₂ : ℕ → Bool} {δ : Ordinal.{0}}
    (hδ : M.evalConfig x₁ δ = M.evalConfig x₂ δ) (β : Ordinal.{0}) :
    M.evalConfig x₁ (δ + β) = M.evalConfig x₂ (δ + β) :=
  M.evalConfig_add_eq_of_evalConfig_eq hδ β

end ITTM1

namespace ITTM3

variable {n : ℕ}

private lemma limsup_tape_proj_add_eq {C : Type*} (tr₁ tr₂ : Ordinal.{0} → C)
    (proj : C → ℕ → Bool) {δ₁ δ₂ lam : Ordinal.{0}} (hlam : Order.IsSuccLimit lam)
    (ih : ∀ γ < lam, tr₁ (δ₁ + γ) = tr₂ (δ₂ + γ)) (i : ℕ) :
    Filter.limsup (fun α : Set.Iio (δ₁ + lam) ↦ proj (tr₁ α.val) i) Filter.atTop =
      Filter.limsup (fun α : Set.Iio (δ₂ + lam) ↦ proj (tr₂ α.val) i) Filter.atTop := by
  rw [bool_limsup_atTop_ordinal_add δ₁ hlam (fun α ↦ proj (tr₁ α) i),
    bool_limsup_atTop_ordinal_add δ₂ hlam (fun α ↦ proj (tr₂ α) i)]
  congr 2 with ⟨γ, hγ⟩; rw [ih γ hγ]

/-- Hamkins–Seabold ordinal-shift trajectory determination for $3$-tape $\limsup$ trajectories from
arbitrary initial configurations $c_1, c_2$: if stage $\delta_1$ from $c_1$ equals stage $\delta_2$
from $c_2$, then stage $\delta_1 + \beta$ from $c_1$ equals stage $\delta_2 + \beta$ from $c_2$ for
every ordinal $\beta$. -/
theorem transfiniteTrajectory_add_eq_of_eq (M : ITTM3 n)
    {c₁ c₂ : ITTM3Config (ITTMState n)} {δ₁ δ₂ : Ordinal.{0}}
    (hδ : transfiniteTrajectory c₁ M.step (ITTM3Config.limSupConfig .limit) δ₁ =
      transfiniteTrajectory c₂ M.step (ITTM3Config.limSupConfig .limit) δ₂)
    (β : Ordinal.{0}) :
    transfiniteTrajectory c₁ M.step (ITTM3Config.limSupConfig .limit) (δ₁ + β) =
      transfiniteTrajectory c₂ M.step (ITTM3Config.limSupConfig .limit) (δ₂ + β) := by
  induction β using Ordinal.limitRecOn with
  | zero => simpa only [add_zero] using hδ
  | add_one β ih =>
    rw [← add_assoc, ← add_assoc, transfiniteTrajectory_add_one, transfiniteTrajectory_add_one, ih]
  | limit lam hlam ih =>
    rw [transfiniteTrajectory_of_isSuccLimit _ _ _ (Ordinal.isSuccLimit_add δ₁ hlam),
      transfiniteTrajectory_of_isSuccLimit _ _ _ (Ordinal.isSuccLimit_add δ₂ hlam)]
    exact ITTM3Config.ext rfl rfl
      (funext fun i ↦ limsup_tape_proj_add_eq _ _ ITTM3Config.inputTape hlam ih i)
      (funext fun i ↦ limsup_tape_proj_add_eq _ _ ITTM3Config.scratchTape hlam ih i)
      (funext fun i ↦ limsup_tape_proj_add_eq _ _ ITTM3Config.outputTape hlam ih i)

/-- Hamkins–Seabold two-ordinal trajectory determination for general $3$-tape trajectories
`ITTM3.evalConfigTapes`: if stage $\delta_1$ from $(T_{\mathrm{in},1}, T_{\mathrm{scr},1},
T_{\mathrm{out},1})$ equals stage $\delta_2$ from $(T_{\mathrm{in},2}, T_{\mathrm{scr},2},
T_{\mathrm{out},2})$, then stages $\delta_1 + \beta$ and $\delta_2 + \beta$ coincide for every
ordinal $\beta$. -/
theorem evalConfigTapes_add_eq_of_evalConfigTapes_eq (M : ITTM3 n)
    {inT₁ scrT₁ outT₁ inT₂ scrT₂ outT₂ : ℕ → Bool} {δ₁ δ₂ : Ordinal.{0}}
    (hδ : M.evalConfigTapes inT₁ scrT₁ outT₁ δ₁ = M.evalConfigTapes inT₂ scrT₂ outT₂ δ₂)
    (β : Ordinal.{0}) :
    M.evalConfigTapes inT₁ scrT₁ outT₁ (δ₁ + β) = M.evalConfigTapes inT₂ scrT₂ outT₂ (δ₂ + β) := by
  rw [evalConfigTapes_def, evalConfigTapes_def] at hδ ⊢
  exact M.transfiniteTrajectory_add_eq_of_eq hδ β

/-- Same-stage specialization of `ITTM3.evalConfigTapes_add_eq_of_evalConfigTapes_eq` at
$\delta_1 = \delta_2 = \delta$. -/
theorem evalConfigTapes_add_congr (M : ITTM3 n)
    {inT₁ scrT₁ outT₁ inT₂ scrT₂ outT₂ : ℕ → Bool} {δ : Ordinal.{0}}
    (hδ : M.evalConfigTapes inT₁ scrT₁ outT₁ δ = M.evalConfigTapes inT₂ scrT₂ outT₂ δ)
    (β : Ordinal.{0}) :
    M.evalConfigTapes inT₁ scrT₁ outT₁ (δ + β) = M.evalConfigTapes inT₂ scrT₂ outT₂ (δ + β) :=
  M.evalConfigTapes_add_eq_of_evalConfigTapes_eq hδ β

/-- Hamkins–Seabold two-ordinal trajectory determination for standard $3$-tape trajectories
`ITTM3.evalConfig`: if `M.evalConfig x₁ δ₁ = M.evalConfig x₂ δ₂`, then
`M.evalConfig x₁ (δ₁ + β) = M.evalConfig x₂ (δ₂ + β)` for every ordinal $\beta$. -/
theorem evalConfig_add_eq_of_evalConfig_eq (M : ITTM3 n) {x₁ x₂ : ℕ → Bool}
    {δ₁ δ₂ : Ordinal.{0}} (hδ : M.evalConfig x₁ δ₁ = M.evalConfig x₂ δ₂) (β : Ordinal.{0}) :
    M.evalConfig x₁ (δ₁ + β) = M.evalConfig x₂ (δ₂ + β) := by
  rw [evalConfig_def, evalConfig_def] at hδ ⊢
  exact M.evalConfigTapes_add_eq_of_evalConfigTapes_eq hδ β

/-- Same-stage specialization of `ITTM3.evalConfig_add_eq_of_evalConfig_eq` at
$\delta_1 = \delta_2 = \delta$. -/
theorem evalConfig_add_congr (M : ITTM3 n) {x₁ x₂ : ℕ → Bool} {δ : Ordinal.{0}}
    (hδ : M.evalConfig x₁ δ = M.evalConfig x₂ δ) (β : Ordinal.{0}) :
    M.evalConfig x₁ (δ + β) = M.evalConfig x₂ (δ + β) :=
  M.evalConfig_add_eq_of_evalConfig_eq hδ β

end ITTM3

end LocalityAndTrajectoryDetermination

section BlankTapeSeparation

/-- Explicit $2$-work-state $3$-tape ITTM detecting whether its input tape is blank ($\widehat{0}$):
it scans the input tape during stages $k < \omega$ in working state $0$ (halting immediately with
output $\widehat{0}$ if any `true` bit is encountered), transitions at $\omega$ from
`ITTMState.limit` (scanning output bit `false` at cell $0$) to working state $1$ to write `true`
across the output tape, and first halts at $\omega + \omega + 1$ with output $\neg \widehat{0}$. -/
def allZeroDetectorITTM3 : ITTM3 2 where
  initState := .work 0
  trans q b_in b_scr b_out := match q with
    | .work ⟨0, _⟩ =>
      if b_in then (.halt, (b_in, b_scr, false), .stay)
      else (.work 0, (false, b_scr, false), .right)
    | .work ⟨_ + 1, _⟩ => (.work 1, (b_in, b_scr, true), .right)
    | .limit =>
      if b_out then (.halt, (b_in, b_scr, true), .stay) else (.work 1, (b_in, b_scr, true), .right)

/-- Definitional equality for `allZeroDetectorITTM3`. -/
lemma allZeroDetectorITTM3_def : allZeroDetectorITTM3 =
    { initState := .work 0
      trans := fun q b_in b_scr b_out ↦ match q with
        | .work ⟨0, _⟩ =>
          if b_in then (.halt, (b_in, b_scr, false), .stay)
          else (.work 0, (false, b_scr, false), .right)
        | .work ⟨_ + 1, _⟩ => (.work 1, (b_in, b_scr, true), .right)
        | .limit =>
          if b_out then (.halt, (b_in, b_scr, true), .stay)
          else (.work 1, (b_in, b_scr, true), .right) } := rfl

/-- The initial state of `allZeroDetectorITTM3` is `ITTMState.work 0`. -/
@[simp, grind =] lemma allZeroDetectorITTM3_initState :
    allZeroDetectorITTM3.initState = .work 0 := rfl

/-- In `ITTMActiveState.work 0`, `allZeroDetectorITTM3` halts with output bit `false` if the
scanned input bit is `true`, and otherwise advances right in `ITTMState.work 0`. -/
@[simp, grind =] lemma allZeroDetectorITTM3_trans_work_zero (b_in b_scr b_out : Bool) :
    allZeroDetectorITTM3.trans (.work 0) b_in b_scr b_out =
      if b_in then (.halt, (b_in, b_scr, false), .stay)
      else (.work 0, (false, b_scr, false), .right) := rfl

/-- In `ITTMActiveState.work 1`, `allZeroDetectorITTM3` writes `true` to the output tape, moves
right, and remains in `ITTMState.work 1`. -/
@[simp, grind =] lemma allZeroDetectorITTM3_trans_work_one (b_in b_scr b_out : Bool) :
    allZeroDetectorITTM3.trans (.work 1) b_in b_scr b_out =
      (.work 1, (b_in, b_scr, true), .right) := rfl

/-- In `ITTMActiveState.limit`, `allZeroDetectorITTM3` halts if the scanned output bit is `true`,
and otherwise writes `true` to the output tape, moves right, and enters `ITTMState.work 1`. -/
@[simp, grind =] lemma allZeroDetectorITTM3_trans_limit (b_in b_scr b_out : Bool) :
    allZeroDetectorITTM3.trans .limit b_in b_scr b_out =
      if b_out then (.halt, (b_in, b_scr, true), .stay)
      else (.work 1, (b_in, b_scr, true), .right) := rfl

/-- Trajectory of `allZeroDetectorITTM3` at finite ordinal stage $k \in \mathbb{N}$ when the input
tape $x$ holds `false` on all cells $j < k$. -/
theorem allZeroDetectorITTM3_evalConfig_nat_of_forall_false {x : ℕ → Bool}
    (k : ℕ) (hk : ∀ j < k, x j = false) :
    allZeroDetectorITTM3.evalConfig x (k : Ordinal.{0}) =
      ⟨.work 0, k, x, unaryTape 0, unaryTape 0⟩ := by
  induction k with
  | zero => rw [Nat.cast_zero, ITTM3.evalConfig_zero]; ext <;> simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ITTM3.evalConfig_add_one,
      ih (fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)), ITTM3.step_work]
    simp only [allZeroDetectorITTM3_trans_work_zero, hk k (Nat.lt_succ_self k), Bool.false_eq_true,
      ↓reduceIte, HeadDir.move_right, unaryTape_apply, Nat.not_lt_zero, decide_false,
      update_unaryTape_false_of_le (Nat.zero_le k)]
    refine ITTM3Config.ext rfl rfl (funext fun i ↦ ?_) rfl rfl
    dsimp only; rcases eq_or_ne i k with rfl | hne
    · simp [hk i (Nat.lt_succ_self i)]
    · simp [hne]

private lemma allZeroDetectorITTM3_limsup_omega0_eq_blank
    (proj : ITTM3Config (ITTMState 2) → ℕ → Bool)
    (hproj : ∀ k : ℕ,
      proj (allZeroDetectorITTM3.evalConfig (unaryTape 0) (k : Ordinal.{0})) = unaryTape 0) :
    (fun i ↦ Filter.limsup (fun β : Set.Iio Ordinal.omega0 ↦
      proj (allZeroDetectorITTM3.evalConfig (unaryTape 0) β.val) i) Filter.atTop) =
          unaryTape 0 := by
  have : Nonempty (Set.Iio Ordinal.omega0) := ⟨⟨0, Ordinal.isSuccLimit_omega0.bot_lt⟩⟩
  ext i; rw [(show (fun β : Set.Iio Ordinal.omega0 ↦
      proj (allZeroDetectorITTM3.evalConfig (unaryTape 0) β.val) i) = fun _ ↦ unaryTape 0 i by
    ext ⟨β, hβ⟩; obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hβ; rw [hproj k]), Filter.limsup_const]

/-- At limit stage $\omega$, `allZeroDetectorITTM3` on $\widehat{0}$ enters `ITTMState.limit` at
head $0$ with blank input, scratch, and output tapes. -/
theorem allZeroDetectorITTM3_evalConfig_omega0 :
    allZeroDetectorITTM3.evalConfig (unaryTape 0) Ordinal.omega0 =
      ⟨.limit, 0, unaryTape 0, unaryTape 0, unaryTape 0⟩ := by
  rw [allZeroDetectorITTM3.evalConfig_of_isSuccLimit (unaryTape 0) Ordinal.isSuccLimit_omega0]
  have hnat (k : ℕ) := allZeroDetectorITTM3_evalConfig_nat_of_forall_false (x := unaryTape 0) k
    (fun j _ ↦ unaryTape_eq_false_iff.mpr (Nat.zero_le j))
  exact ITTM3Config.ext rfl rfl
    (allZeroDetectorITTM3_limsup_omega0_eq_blank ITTM3Config.inputTape fun k ↦ by rw [hnat k])
    (allZeroDetectorITTM3_limsup_omega0_eq_blank ITTM3Config.scratchTape fun k ↦ by rw [hnat k])
    (allZeroDetectorITTM3_limsup_omega0_eq_blank ITTM3Config.outputTape fun k ↦ by rw [hnat k])

/-- At ordinal stage $\omega + (k + 1)$ for $k \in \mathbb{N}$, `allZeroDetectorITTM3` on
$\widehat{0}$ is in `ITTMState.work 1` at head $k + 1$ with output tape $\widehat{k + 1}$. -/
theorem allZeroDetectorITTM3_evalConfig_omega0_add_succ (k : ℕ) :
    allZeroDetectorITTM3.evalConfig (unaryTape 0)
        (Ordinal.omega0 + ((k + 1 : ℕ) : Ordinal.{0})) =
      ⟨.work 1, k + 1, unaryTape 0, unaryTape 0, unaryTape (k + 1)⟩ := by
  induction k with
  | zero =>
    rw [zero_add, Nat.cast_one, ITTM3.evalConfig_add_one,
      allZeroDetectorITTM3_evalConfig_omega0, ITTM3.step_limit]
    simp only [allZeroDetectorITTM3_trans_limit, unaryTape_apply, lt_self_iff_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, HeadDir.move_right,
      update_unaryTape_false_of_le (Nat.zero_le 0), update_unaryTape_self]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ITTM3.evalConfig_add_one, ih, ITTM3.step_work]
    simp only [allZeroDetectorITTM3_trans_work_one, unaryTape_apply, Nat.not_lt_zero, decide_false,
      HeadDir.move_right, update_unaryTape_false_of_le (Nat.zero_le (k + 1)),
      update_unaryTape_self]

private lemma allZeroDetectorITTM3_limsup_two_omega0_eq_blank
    (proj : ITTM3Config (ITTMState 2) → ℕ → Bool)
    (hproj : ∀ m : ℕ, proj (allZeroDetectorITTM3.evalConfig (unaryTape 0)
      (Ordinal.omega0 + ((m + 1 : ℕ) : Ordinal.{0}))) = unaryTape 0) :
    (fun i ↦ Filter.limsup (fun β : Set.Iio (Ordinal.omega0 + Ordinal.omega0) ↦
      proj (allZeroDetectorITTM3.evalConfig (unaryTape 0) β.val) i) Filter.atTop) =
          unaryTape 0 := by
  have : Nonempty (Set.Iio Ordinal.omega0) := ⟨⟨0, Ordinal.isSuccLimit_omega0.bot_lt⟩⟩
  ext i; rw [unaryTape_eq_false_iff.mpr (Nat.zero_le i),
    bool_limsup_atTop_ordinal_add Ordinal.omega0 Ordinal.isSuccLimit_omega0
      (fun α ↦ proj (allZeroDetectorITTM3.evalConfig (unaryTape 0) α) i),
    bool_limsup_atTop_eq_false_iff]
  refine ⟨⟨((1 : ℕ) : Ordinal.{0}), Ordinal.natCast_lt_omega0 1⟩, ?_⟩
  rintro ⟨β, hβ⟩ hle; obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hβ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.cast_le.1 (Subtype.mk_le_mk.1 hle))
  rw [hproj m, unaryTape_eq_false_iff]; exact Nat.zero_le i

/-- At limit stage $\omega + \omega$, `allZeroDetectorITTM3` on $\widehat{0}$ enters
`ITTMState.limit` at head $0$ with blank input and scratch tapes and output tape
$\neg \widehat{0}$. -/
theorem allZeroDetectorITTM3_evalConfig_omega0_add_omega0 :
    allZeroDetectorITTM3.evalConfig (unaryTape 0) (Ordinal.omega0 + Ordinal.omega0) =
      ⟨.limit, 0, unaryTape 0, unaryTape 0, negTape (unaryTape 0)⟩ := by
  have hlim := Ordinal.isSuccLimit_add Ordinal.omega0 Ordinal.isSuccLimit_omega0
  have : Nonempty (Set.Iio Ordinal.omega0) := ⟨⟨0, Ordinal.isSuccLimit_omega0.bot_lt⟩⟩
  rw [allZeroDetectorITTM3.evalConfig_of_isSuccLimit (unaryTape 0) hlim]
  refine ITTM3Config.ext rfl rfl
    (allZeroDetectorITTM3_limsup_two_omega0_eq_blank ITTM3Config.inputTape
      fun m ↦ by rw [allZeroDetectorITTM3_evalConfig_omega0_add_succ m])
    (allZeroDetectorITTM3_limsup_two_omega0_eq_blank ITTM3Config.scratchTape
      fun m ↦ by rw [allZeroDetectorITTM3_evalConfig_omega0_add_succ m])
    (funext fun i ↦ ?_)
  dsimp only
  rw [ITTM3Config.limSupConfig_outputTape_apply, negTape_apply,
    unaryTape_eq_false_iff.mpr (Nat.zero_le i), Bool.not_false,
    bool_limsup_atTop_ordinal_add Ordinal.omega0 Ordinal.isSuccLimit_omega0
      (fun α ↦ (allZeroDetectorITTM3.evalConfig (unaryTape 0) α).outputTape i),
    bool_limsup_atTop_eq_true_iff]
  rintro ⟨β, hβ⟩; obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hβ
  refine ⟨⟨((max k i + 1 : ℕ) : Ordinal.{0}), Ordinal.natCast_lt_omega0 _⟩,
    Subtype.mk_le_mk.2 (Nat.cast_le.2 ((le_max_left k i).trans (Nat.le_succ _))), ?_⟩
  rw [allZeroDetectorITTM3_evalConfig_omega0_add_succ (max k i)]
  exact unaryTape_eq_true_iff.mpr (Nat.lt_succ_of_le (le_max_right k i))

/-- At ordinal stage $\omega + \omega + 1$, `allZeroDetectorITTM3` on $\widehat{0}$ enters
`ITTMState.halt` at head $0$ with output tape $\neg \widehat{0}$. -/
theorem allZeroDetectorITTM3_evalConfig_omega0_add_omega0_add_one :
    allZeroDetectorITTM3.evalConfig (unaryTape 0) (Ordinal.omega0 + Ordinal.omega0 + 1) =
      ⟨.halt, 0, unaryTape 0, unaryTape 0, negTape (unaryTape 0)⟩ := by
  rw [ITTM3.evalConfig_add_one, allZeroDetectorITTM3_evalConfig_omega0_add_omega0,
    ITTM3.step_limit]
  simp only [allZeroDetectorITTM3_trans_limit, negTape_apply, unaryTape_apply, lt_self_iff_false,
    decide_false, Bool.not_false, ↓reduceIte, HeadDir.move_stay,
    update_unaryTape_false_of_le (Nat.zero_le 0)]
  refine ITTM3Config.ext rfl rfl rfl rfl (funext fun i ↦ ?_)
  dsimp only; rcases eq_or_ne i 0 with rfl | hne <;> simp [*]

/-- On the blank input tape $\widehat{0}$, `allZeroDetectorITTM3` first enters `ITTMState.halt` at
ordinal stage $\omega + \omega + 1$. -/
theorem allZeroDetectorITTM3_firstHaltsAt_blank :
    allZeroDetectorITTM3.FirstHaltsAt (unaryTape 0) (Ordinal.omega0 + Ordinal.omega0 + 1) := by
  rw [ITTM3.firstHaltsAt_iff]
  refine ⟨by rw [allZeroDetectorITTM3_evalConfig_omega0_add_omega0_add_one], fun β hβ ↦ ?_⟩
  rcases lt_or_eq_of_le (Order.lt_add_one_iff.1 hβ) with hlt | rfl
  · rcases lt_or_ge β Ordinal.omega0 with hlt₁ | hge₁
    · obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hlt₁
      rw [allZeroDetectorITTM3_evalConfig_nat_of_forall_false k
        (fun j _ ↦ unaryTape_eq_false_iff.mpr (Nat.zero_le j))]; nofun
    · rcases eq_or_lt_of_le hge₁ with rfl | hlt₂
      · rw [allZeroDetectorITTM3_evalConfig_omega0]; nofun
      · obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 ((Ordinal.sub_lt_of_le hge₁).2 hlt)
        have hβeq : β = Ordinal.omega0 + (k : Ordinal.{0}) := by
          rw [← hk, Ordinal.add_sub_cancel_of_le hge₁]
        have hkpos : 1 ≤ k := by
          rcases k with _ | k
          · simp only [Nat.cast_zero, add_zero] at hβeq; exact (ne_of_gt hlt₂ hβeq).elim
          · exact Nat.succ_pos k
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkpos
        rw [hβeq, allZeroDetectorITTM3_evalConfig_omega0_add_succ m]; nofun
  · rw [allZeroDetectorITTM3_evalConfig_omega0_add_omega0]; nofun

/-- Non-tautology witness for `ITTM3.FirstHaltsAt`: `allZeroDetectorITTM3` does not first halt on
$\widehat{0}$ at stage $0$. -/
theorem allZeroDetectorITTM3_not_firstHaltsAt_blank_zero :
    ¬ allZeroDetectorITTM3.FirstHaltsAt (unaryTape 0) 0 := by
  rw [ITTM3.firstHaltsAt_iff, allZeroDetectorITTM3.evalConfig_zero,
    allZeroDetectorITTM3.initConfig_state, allZeroDetectorITTM3_initState]
  rintro ⟨h, _⟩; nomatch h

/-- Positive witness for `ITTM3.Halts`: `allZeroDetectorITTM3` halts on $\widehat{0}$. -/
theorem allZeroDetectorITTM3_halts_blank : allZeroDetectorITTM3.Halts (unaryTape 0) :=
  (allZeroDetectorITTM3.exists_firstHaltsAt_iff_halts (unaryTape 0)).1
    ⟨Ordinal.omega0 + Ordinal.omega0 + 1, allZeroDetectorITTM3_firstHaltsAt_blank⟩

/-- On the blank input tape $\widehat{0}$, `allZeroDetectorITTM3` evaluates to
`Part.some (negTape (unaryTape 0))`. -/
@[simp, grind =]
theorem allZeroDetectorITTM3_evalPartFun_blank :
    allZeroDetectorITTM3.evalPartFun (unaryTape 0) = Part.some (negTape (unaryTape 0)) := by
  rw [allZeroDetectorITTM3.evalPartFun_eq_some_of_firstHaltsAt
    allZeroDetectorITTM3_firstHaltsAt_blank,
    allZeroDetectorITTM3_evalConfig_omega0_add_omega0_add_one]

/-- On any non-blank input tape $x \ne \widehat{0}$, `allZeroDetectorITTM3` first halts at some
finite stage $k \in \mathbb{N}$ with output tape $\widehat{0}$. -/
theorem allZeroDetectorITTM3_exists_nat_firstHaltsAt_of_ne_blank {x : ℕ → Bool}
    (hx : x ≠ unaryTape 0) :
    ∃ k : ℕ, allZeroDetectorITTM3.FirstHaltsAt x (k : Ordinal.{0}) ∧
      (allZeroDetectorITTM3.evalConfig x (k : Ordinal.{0})).outputTape = unaryTape 0 := by
  have hex : ∃ k : ℕ, x k = true := by
    by_contra! hfalse; apply hx; ext i; rw [Bool.eq_false_iff.2 (hfalse i), unaryTape_zero]
  classical
  let k₀ := Nat.find hex
  have hk₀ : x k₀ = true := Nat.find_spec hex
  have hmin : ∀ j < k₀, x j = false := fun j hj ↦ Bool.eq_false_iff.2 (Nat.find_min hex hj)
  have hstep : allZeroDetectorITTM3.evalConfig x ((k₀ + 1 : ℕ) : Ordinal.{0}) =
      ⟨.halt, k₀, x, unaryTape 0, unaryTape 0⟩ := by
    rw [Nat.cast_add, Nat.cast_one, ITTM3.evalConfig_add_one,
      allZeroDetectorITTM3_evalConfig_nat_of_forall_false k₀ hmin, ITTM3.step_work]
    simp only [allZeroDetectorITTM3_trans_work_zero, hk₀, ↓reduceIte, HeadDir.move_stay,
      unaryTape_apply, Nat.not_lt_zero, decide_false,
      update_unaryTape_false_of_le (Nat.zero_le k₀)]
    refine ITTM3Config.ext rfl rfl (funext fun i ↦ ?_) rfl rfl
    dsimp only; rcases eq_or_ne i k₀ with rfl | hne <;> simp [*]
  refine ⟨k₀ + 1, ?_, by rw [hstep]⟩
  rw [ITTM3.firstHaltsAt_iff]
  refine ⟨by rw [hstep], fun β hβ ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.1 (lt_trans hβ (Ordinal.natCast_lt_omega0 (k₀ + 1)))
  rw [allZeroDetectorITTM3_evalConfig_nat_of_forall_false j
    (fun i hi ↦ hmin i (lt_of_lt_of_le hi (Nat.le_of_lt_succ (Nat.cast_lt.1 hβ))))]; nofun

/-- On any non-blank input tape $x \ne \widehat{0}$, `allZeroDetectorITTM3` evaluates to
`Part.some (unaryTape 0)`. -/
theorem allZeroDetectorITTM3_evalPartFun_of_ne_blank {x : ℕ → Bool} (hx : x ≠ unaryTape 0) :
    allZeroDetectorITTM3.evalPartFun x = Part.some (unaryTape 0) := by
  obtain ⟨k, hfirst, hout⟩ := allZeroDetectorITTM3_exists_nat_firstHaltsAt_of_ne_blank hx
  rw [allZeroDetectorITTM3.evalPartFun_eq_some_of_firstHaltsAt hfirst, hout]

/-- The partial function computed by `allZeroDetectorITTM3` belongs to $IT\text{-}\mathcal{C}$
(`IsITTMComputable`). -/
theorem isITTMComputable_allZeroDetector :
    IsITTMComputable allZeroDetectorITTM3.evalPartFun :=
  (isITTMComputable_iff _).2 ⟨2, allZeroDetectorITTM3, rfl⟩

namespace ITTM1

/-- If a $1$-tape ITTM $M \in \mathcal{M}^{(1)}_C$ first halts on $\widehat{0}$ at a finite stage
$k \in \mathbb{N}$, then on $\widehat{0}[k \mapsto \mathrm{true}] \ne \widehat{0}$ the machine $M$
also first halts at stage $k$ with halting tape distinct from $\widehat{0}$. -/
theorem firstHaltsAt_update_blank_of_firstHaltsAt_nat {C : ℕ} (M : ITTM1 C) (k : ℕ)
    (hk : M.FirstHaltsAt (unaryTape 0) (k : Ordinal.{0})) :
    Function.update (unaryTape 0) k true ≠ unaryTape 0 ∧
      M.FirstHaltsAt (Function.update (unaryTape 0) k true) (k : Ordinal.{0}) ∧
      (M.evalConfig (Function.update (unaryTape 0) k true) (k : Ordinal.{0})).tape ≠
        unaryTape 0 := by
  let x : ℕ → Bool := Function.update (unaryTape 0) k true
  have hx_ne : x ≠ unaryTape 0 := fun h ↦ by have hk_eq := congrFun h k; simp [x] at hk_eq
  have hagree : ∀ i < k, x i = unaryTape 0 i := fun i hi ↦
    Function.update_of_ne (Nat.ne_of_lt hi) _ _
  rw [ITTM1.firstHaltsAt_iff] at hk
  have hfirst : M.FirstHaltsAt x (k : Ordinal.{0}) := by
    rw [ITTM1.firstHaltsAt_iff]
    refine ⟨by rw [M.evalConfig_nat_state_eq_of_eq_lt hagree k le_rfl]; exact hk.1, fun β hβ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.1 (lt_trans hβ (Ordinal.natCast_lt_omega0 k))
    rw [M.evalConfig_nat_state_eq_of_eq_lt hagree j (Nat.cast_lt.1 hβ).le]
    exact hk.2 (j : Ordinal.{0}) hβ
  have htape_ne : (M.evalConfig x (k : Ordinal.{0})).tape ≠ unaryTape 0 := fun htape ↦ by
    have hcell := congrFun htape k
    rw [M.tape_eq_of_evalConfig_nat x k le_rfl] at hcell; simp [x] at hcell
  exact ⟨hx_ne, hfirst, htape_ne⟩

/-- No $1$-tape ITTM $M \in \mathcal{M}^{(1)}_C$ that first halts on $\widehat{0}$ at a finite stage
$k \in \mathbb{N}$ can output $\widehat{0}$ on all non-blank inputs $x \ne \widehat{0}$: there
exists $x \ne \widehat{0}$ on which $M$ first halts at stage $k$ with halting tape distinct from
$\widehat{0}$. -/
theorem not_computes_allZeroDetector_in_finite_steps {C : ℕ} (M : ITTM1 C) (k : ℕ)
    (hk : M.FirstHaltsAt (unaryTape 0) (k : Ordinal.{0})) :
    ∃ x : ℕ → Bool, x ≠ unaryTape 0 ∧
      M.FirstHaltsAt x (k : Ordinal.{0}) ∧
      (M.evalConfig x (k : Ordinal.{0})).tape ≠ unaryTape 0 :=
  ⟨Function.update (unaryTape 0) k true, M.firstHaltsAt_update_blank_of_firstHaltsAt_nat k hk⟩

end ITTM1

/-- By Welch negation duality, the $\liminf$-dual of `zeroCleanerITTM1` first halts under
$\liminf$ on $\neg x$ at ordinal stage $\omega + 1$. -/
theorem zeroCleanerITTM1_toLimInfDual_firstHaltsAtLimInf (input : ℕ → Bool) :
    zeroCleanerITTM1.toLimInfDual.FirstHaltsAtLimInf (negTape input) (Ordinal.omega0 + 1) :=
  (zeroCleanerITTM1.firstHaltsAtLimInf_toLimInfDual_iff input (Ordinal.omega0 + 1)).mpr
    (zeroCleanerITTM1_firstHaltsAt input)

/-- The $\liminf$-dual of `zeroCleanerITTM1` does not halt at stage $0$ under $\liminf$. -/
theorem zeroCleanerITTM1_toLimInfDual_not_firstHaltsAtLimInf_zero (input : ℕ → Bool) :
    ¬ zeroCleanerITTM1.toLimInfDual.FirstHaltsAtLimInf (negTape input) 0 := by
  rw [zeroCleanerITTM1.firstHaltsAtLimInf_toLimInfDual_iff]
  exact zeroCleanerITTM1_not_firstHaltsAt_zero input

/-- By Welch negation duality, the $\liminf$-dual of `allZeroDetectorITTM3` first halts under
$\liminf$ on $\neg \widehat{0}$ at ordinal stage $\omega + \omega + 1$. -/
theorem allZeroDetectorITTM3_toLimInfDual_firstHaltsAtLimInf_blank :
    allZeroDetectorITTM3.toLimInfDual.FirstHaltsAtLimInf (negTape (unaryTape 0))
      (Ordinal.omega0 + Ordinal.omega0 + 1) :=
  (allZeroDetectorITTM3.firstHaltsAtLimInf_toLimInfDual_iff (unaryTape 0)
    (Ordinal.omega0 + Ordinal.omega0 + 1)).mpr allZeroDetectorITTM3_firstHaltsAt_blank

/-- The $\liminf$-dual of `allZeroDetectorITTM3` does not halt on $\neg \widehat{0}$ at stage
$0$ under $\liminf$. -/
theorem allZeroDetectorITTM3_toLimInfDual_not_firstHaltsAtLimInf_blank_zero :
    ¬ allZeroDetectorITTM3.toLimInfDual.FirstHaltsAtLimInf (negTape (unaryTape 0)) 0 := by
  rw [allZeroDetectorITTM3.firstHaltsAtLimInf_toLimInfDual_iff]
  exact allZeroDetectorITTM3_not_firstHaltsAt_blank_zero

end BlankTapeSeparation
