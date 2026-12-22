module

public import PaperLib.Computability.TMComputable.FinitaryTM
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.LiminfLimsup
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Boolean Filter Limits, Limit Configurations, and Transfinite Trajectories

This module develops filter-based Boolean limit calculus and configuration-level limit operators
underlying Infinite-Time Turing Machines (ITTMs) over one-way infinite binary tapes
$\mathbb{N} \to \mathrm{Bool}$:

- Filter characterizations of `Filter.limsup` and `Filter.liminf` on `Bool`
  (`bool_limsup_eq_true_iff`, `bool_liminf_eq_true_iff`), cofinal `Filter.atTop` specializations
  (`bool_limsup_atTop_eq_true_iff`, `bool_limsup_atTop_eq_false_iff`,
  `bool_liminf_atTop_eq_true_iff`, `bool_liminf_atTop_eq_false_iff`), eventual constancy
  (`bool_limsup_eq_of_eventually_eq`, `bool_liminf_eq_of_eventually_eq`), bitwise De Morgan
  dualities (`bool_liminf_not`, `bool_limsup_not`), and cofinal ordinal-shift invariance at limit
  ordinals (`bool_limsup_atTop_ordinal_add`, `bool_liminf_atTop_ordinal_add`).
- Indexed-supremum, limit-superior, and limit-inferior 1-tape configurations
  (`OneTapeTMConfig.iSupConfig`, `OneTapeTMConfig.limSupConfig`, `OneTapeTMConfig.limInfConfig`),
  the limit-stage invariant predicate (`OneTapeTMConfig.IsLimitConfig`), and finite-prefix tape
  truncation (`OneTapeTMConfig.truncate`) with idempotent min-composition
  (`OneTapeTMConfig.truncate_truncate`).
- General transfinite ordinal trajectories (`transfiniteTrajectory`) defined by transfinite
  recursion `Ordinal.limitRecOn` with `Filter.atTop` limit aggregation over initial segments
  `Set.Iio`, together with finite-stage iteration (`transfiniteTrajectory_natCast`) and fixed-point
  persistence across finite ordinal offsets (`transfiniteTrajectory_add_natCast_of_step_eq`).

## Main declarations

- `bool_limsup_eq_true_iff`, `bool_liminf_eq_true_iff`, `bool_limsup_atTop_eq_true_iff`,
  `bool_limsup_atTop_eq_false_iff`, `bool_liminf_atTop_eq_true_iff`,
  `bool_liminf_atTop_eq_false_iff`: Boolean filter limit characterizations.
- `bool_limsup_eq_of_eventually_eq`, `bool_liminf_eq_of_eventually_eq`, `bool_liminf_not`,
  `bool_limsup_not`: eventual constancy and bitwise De Morgan dualities for Boolean filter limits.
- `bool_limsup_atTop_ordinal_add`, `bool_liminf_atTop_ordinal_add`: cofinal ordinal-shift
  invariance of Boolean filter limits at limit ordinals.
- `OneTapeTMConfig.iSupConfig`, `OneTapeTMConfig.limSupConfig`, `OneTapeTMConfig.limInfConfig`:
  cellwise supremum, $\limsup$, and $\liminf$ 1-tape limit configurations.
- `OneTapeTMConfig.IsLimitConfig`, `OneTapeTMConfig.truncate`: limit-configuration predicate and
  $B$-cell tape truncation operator.
- `transfiniteTrajectory`, `transfiniteTrajectory_of_isSuccLimit`,
  `transfiniteTrajectory_natCast`, `transfiniteTrajectory_add_natCast_of_step_eq`: general
  transfinite ordinal trajectories and stage equations.
-/

@[expose] public section

section BooleanFilterLimits

/-- Along any filter $\mathcal{F}$ on $I$, the Boolean limit superior
$\limsup_{a \to \mathcal{F}} f(a)$ equals `true` if and only if every filter member
$s \in \mathcal{F}$ contains an element $a \in s$ with $f(a) = \mathrm{true}$. -/
theorem bool_limsup_eq_true_iff {I : Type*} {F : Filter I} {f : I → Bool} :
    Filter.limsup f F = true ↔ ∀ s ∈ F, ∃ a ∈ s, f a = true := by
  rw [Filter.limsup_eq]
  constructor
  · intro h s hs
    by_contra! hfalse
    have hle : sInf {a : Bool | ∀ᶠ n in F, f n ≤ a} ≤ false := by
      apply csInf_le (OrderBot.bddBelow _)
      rw [Set.mem_ofPred_eq, Filter.Eventually]
      filter_upwards [hs] with a ha
      rw [Bool.eq_false_iff.mpr (hfalse a ha)]
    rw [h] at hle
    nomatch hle
  · intro h
    refine le_antisymm le_top (le_csInf ⟨true, by simp⟩ fun b hb ↦ ?_)
    cases b with
    | false =>
      rw [Set.mem_ofPred_eq] at hb
      obtain ⟨a, ha, hfa⟩ := h {n | f n ≤ false} hb
      rw [Set.mem_ofPred_eq, hfa] at ha
      nomatch ha
    | true => exact le_rfl

/-- Along any filter $\mathcal{F}$ on $I$, the Boolean limit inferior
$\liminf_{a \to \mathcal{F}} f(a)$ equals `true` if and only if $f(a) = \mathrm{true}$ eventually
along $\mathcal{F}$. -/
theorem bool_liminf_eq_true_iff {I : Type*} {F : Filter I} {f : I → Bool} :
    Filter.liminf f F = true ↔ ∀ᶠ a in F, f a = true := by
  rw [Filter.liminf_eq]
  constructor
  · intro h
    by_contra hnot
    have hle : sSup {a : Bool | ∀ᶠ n in F, a ≤ f n} ≤ false := by
      refine csSup_le ⟨false, by simp⟩ fun b hb ↦ ?_
      cases b with
      | false => exact le_rfl
      | true =>
        rw [Set.mem_ofPred_eq] at hb
        exact False.elim (hnot (hb.mono fun a ha ↦ le_antisymm le_top ha))
    rw [h] at hle
    nomatch hle
  · intro h
    refine le_antisymm le_top (le_csSup (OrderTop.bddAbove _) ?_)
    rw [Set.mem_ofPred_eq]
    exact h.mono fun a ha ↦ by rw [ha]

/-- Along `Filter.atTop` on a nonempty supremum semilattice $I$,
$\limsup_{a \to \infty} f(a) = \mathrm{true}$ if and only if for every $b \in I$ there exists
$a \ge b$ with $f(a) = \mathrm{true}$. -/
@[simp, grind =]
theorem bool_limsup_atTop_eq_true_iff {I : Type*} [Nonempty I] [SemilatticeSup I]
    {f : I → Bool} :
    Filter.limsup f Filter.atTop = true ↔ ∀ b : I, ∃ a ≥ b, f a = true := by
  rw [bool_limsup_eq_true_iff]
  constructor
  · intro h b
    obtain ⟨a, ha, hfa⟩ := h (Set.Ici b) (Filter.mem_atTop b)
    exact ⟨a, ha, hfa⟩
  · intro h s hs
    rw [Filter.mem_atTop_sets] at hs
    obtain ⟨b, hb⟩ := hs
    obtain ⟨a, hab, hfa⟩ := h b
    exact ⟨a, hb a hab, hfa⟩

/-- Along `Filter.atTop` on a nonempty supremum semilattice $I$,
$\limsup_{a \to \infty} f(a) = \mathrm{false}$ if and only if there exists $b \in I$ such that
$f(a) = \mathrm{false}$ for all $a \ge b$. -/
@[simp, grind =]
theorem bool_limsup_atTop_eq_false_iff {I : Type*} [Nonempty I] [SemilatticeSup I]
    {f : I → Bool} :
    Filter.limsup f Filter.atTop = false ↔ ∃ b : I, ∀ a ≥ b, f a = false := by
  rw [← Bool.not_eq_true, bool_limsup_atTop_eq_true_iff]
  push Not
  simp only [Bool.not_eq_true]

/-- Along `Filter.atTop` on a nonempty supremum semilattice $I$,
$\liminf_{a \to \infty} f(a) = \mathrm{true}$ if and only if there exists $b \in I$ such that
$f(a) = \mathrm{true}$ for all $a \ge b$. -/
@[simp, grind =]
theorem bool_liminf_atTop_eq_true_iff {I : Type*} [Nonempty I] [SemilatticeSup I]
    {f : I → Bool} :
    Filter.liminf f Filter.atTop = true ↔ ∃ b : I, ∀ a ≥ b, f a = true := by
  rw [bool_liminf_eq_true_iff, Filter.eventually_atTop]

/-- Along `Filter.atTop` on a nonempty supremum semilattice $I$,
$\liminf_{a \to \infty} f(a) = \mathrm{false}$ if and only if for every $b \in I$ there exists
$a \ge b$ with $f(a) = \mathrm{false}$. -/
@[simp, grind =]
theorem bool_liminf_atTop_eq_false_iff {I : Type*} [Nonempty I] [SemilatticeSup I]
    {f : I → Bool} :
    Filter.liminf f Filter.atTop = false ↔ ∀ b : I, ∃ a ≥ b, f a = false := by
  rw [← Bool.not_eq_true, bool_liminf_atTop_eq_true_iff]
  push Not
  simp only [Bool.not_eq_true]

/-- If $f$ is eventually equal to a Boolean $v$ along a nontrivial filter $\mathcal{F}$, then
$\limsup_{a \to \mathcal{F}} f(a) = v$. -/
theorem bool_limsup_eq_of_eventually_eq {I : Type*} {F : Filter I} [F.NeBot] {f : I → Bool}
    {v : Bool} (h : ∀ᶠ a in F, f a = v) :
    Filter.limsup f F = v := by
  rw [Filter.limsup_congr h, Filter.limsup_const]

/-- If $f$ is eventually equal to a Boolean $v$ along a nontrivial filter $\mathcal{F}$, then
$\liminf_{a \to \mathcal{F}} f(a) = v$. -/
theorem bool_liminf_eq_of_eventually_eq {I : Type*} {F : Filter I} [F.NeBot] {f : I → Bool}
    {v : Bool} (h : ∀ᶠ a in F, f a = v) :
    Filter.liminf f F = v := by
  rw [Filter.liminf_congr h, Filter.liminf_const]

/-- De Morgan duality for Boolean filter limits: along any filter $\mathcal{F}$, the limit inferior
of the pointwise negation $a \mapsto \neg f(a)$ equals the negation of the limit superior of $f$. -/
@[simp]
theorem bool_liminf_not {I : Type*} {F : Filter I} (f : I → Bool) :
    Filter.liminf (fun a ↦ !(f a)) F = !(Filter.limsup f F) := by
  apply Bool.eq_iff_iff.mpr
  rw [bool_liminf_eq_true_iff, Bool.not_eq_true', ← Bool.not_eq_true, bool_limsup_eq_true_iff]
  push Not
  simp only [Bool.not_eq_true, Bool.not_eq_true']
  exact Filter.eventually_iff_exists_mem

/-- Dual De Morgan law for Boolean filter limits: along any filter $\mathcal{F}$, the limit
superior of $a \mapsto \neg f(a)$ equals the negation of the limit inferior of $f$. -/
@[simp]
theorem bool_limsup_not {I : Type*} {F : Filter I} (f : I → Bool) :
    Filter.limsup (fun a ↦ !(f a)) F = !(Filter.liminf f F) := by
  have h := congrArg Bool.not (bool_liminf_not (F := F) (fun a ↦ !(f a)))
  simp only [Bool.not_not] at h
  exact h.symm

/-- Cofinal ordinal-shift invariance for Boolean filter limit superiors: for any ordinal `offset`
and any limit ordinal `lam` (`Order.IsSuccLimit`), shifting the stage index by `offset` preserves
`Filter.limsup` along `Filter.atTop`. -/
theorem bool_limsup_atTop_ordinal_add (offset : Ordinal.{0}) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) (g : Ordinal.{0} → Bool) :
    Filter.limsup (fun α : Set.Iio (offset + lam) ↦ g α.val) Filter.atTop =
      Filter.limsup (fun β : Set.Iio lam ↦ g (offset + β.val)) Filter.atTop := by
  have : Nonempty (Set.Iio lam) := ⟨⟨0, hlam.bot_lt⟩⟩
  have : Nonempty (Set.Iio (offset + lam)) := ⟨⟨offset, by
    simpa using (add_lt_add_iff_left offset).2 hlam.bot_lt⟩⟩
  apply Bool.eq_iff_iff.mpr
  rw [bool_limsup_atTop_eq_true_iff, bool_limsup_atTop_eq_true_iff]
  simp only [Subtype.forall, Subtype.exists, Set.mem_Iio, Subtype.mk_le_mk]
  constructor
  · intro h b hb
    have hlt : offset + b < offset + lam := (add_lt_add_iff_left offset).2 hb
    obtain ⟨a, ha, hle, hga⟩ := h (offset + b) hlt
    have hoa : offset ≤ a := le_self_add.trans hle
    refine ⟨a - offset, (Ordinal.sub_lt_of_le hoa).2 ha, (Ordinal.le_sub_of_le hoa).2 hle, ?_⟩
    rwa [Ordinal.add_sub_cancel_of_le hoa]
  · intro h a ha
    obtain ⟨d, hd, had⟩ := (Ordinal.lt_add_iff_of_isSuccLimit hlam).1 ha
    obtain ⟨c, hc, hdc, hgc⟩ := h d hd
    refine ⟨offset + c, (add_lt_add_iff_left offset).2 hc, ?_, hgc⟩
    exact had.le.trans ((add_le_add_iff_left offset).2 hdc)

/-- Cofinal ordinal-shift invariance for Boolean filter limit inferiors: for any ordinal `offset`
and any limit ordinal `lam` (`Order.IsSuccLimit`), shifting the stage index by `offset` preserves
`Filter.liminf` along `Filter.atTop`. -/
theorem bool_liminf_atTop_ordinal_add (offset : Ordinal.{0}) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) (g : Ordinal.{0} → Bool) :
    Filter.liminf (fun α : Set.Iio (offset + lam) ↦ g α.val) Filter.atTop =
      Filter.liminf (fun β : Set.Iio lam ↦ g (offset + β.val)) Filter.atTop := by
  have h := bool_limsup_atTop_ordinal_add offset hlam (fun γ ↦ !(g γ))
  rw [bool_limsup_not, bool_limsup_not] at h
  simpa using congrArg Bool.not h

end BooleanFilterLimits

section LimitConfigurations

namespace OneTapeTMConfig

section IndexedLimit

variable {Q : Type*} {I : Type*}

private lemma bool_iSup_eq_false_iff (f : I → Bool) :
    (⨆ i : I, f i) = false ↔ ∀ i : I, f i = false :=
  iSup_eq_bot

private lemma bool_iSup_eq_true_iff (f : I → Bool) :
    (⨆ i : I, f i) = true ↔ ∃ i : I, f i = true := by
  simp [← Bool.not_eq_false, bool_iSup_eq_false_iff]

/-- Componentwise indexed-supremum limit configuration of an indexed family of 1-tape
configurations $C_i$ in `OneTapeTMConfig`, with control state $q_{\mathrm{lim}}$, head position $0$,
and cellwise supremum tape. -/
noncomputable def iSupConfig (q_lim : Q) (C : I → OneTapeTMConfig Q) : OneTapeTMConfig Q :=
  ⟨q_lim, 0, fun n ↦ ⨆ i : I, (C i).tape n⟩

/-- Definitional equality for `OneTapeTMConfig.iSupConfig`. -/
lemma iSupConfig_def (q_lim : Q) (C : I → OneTapeTMConfig Q) :
    iSupConfig q_lim C = ⟨q_lim, 0, fun n ↦ ⨆ i : I, (C i).tape n⟩ :=
  rfl

/-- The control state of `OneTapeTMConfig.iSupConfig` is the designated limit state
$q_{\mathrm{lim}}$. -/
@[simp, grind =]
lemma iSupConfig_state (q_lim : Q) (C : I → OneTapeTMConfig Q) :
    (iSupConfig q_lim C).state = q_lim :=
  rfl

/-- The head position of `OneTapeTMConfig.iSupConfig` is $0$. -/
@[simp, grind =]
lemma iSupConfig_head (q_lim : Q) (C : I → OneTapeTMConfig Q) :
    (iSupConfig q_lim C).head = 0 :=
  rfl

/-- The tape of `OneTapeTMConfig.iSupConfig` is the cellwise indexed supremum of the tapes of
$C$. -/
@[simp, grind =]
lemma iSupConfig_tape (q_lim : Q) (C : I → OneTapeTMConfig Q) :
    (iSupConfig q_lim C).tape = fun n ↦ ⨆ i : I, (C i).tape n :=
  rfl

/-- Cell $n$ of `OneTapeTMConfig.iSupConfig` is the indexed supremum
$\bigsqcup_{i \in I} (C_i).\mathrm{tape}(n)$. -/
@[grind =]
lemma iSupConfig_tape_apply (q_lim : Q) (C : I → OneTapeTMConfig Q) (n : ℕ) :
    (iSupConfig q_lim C).tape n = ⨆ i : I, (C i).tape n :=
  rfl

/-- Cell $n$ of `OneTapeTMConfig.iSupConfig` is `true` if and only if cell $n$ of $C_i$ is `true`
for some $i \in I$. -/
theorem iSupConfig_tape_eq_true_iff (q_lim : Q) (C : I → OneTapeTMConfig Q) (n : ℕ) :
    (iSupConfig q_lim C).tape n = true ↔ ∃ i : I, (C i).tape n = true :=
  bool_iSup_eq_true_iff (fun i ↦ (C i).tape n)

/-- Cell $n$ of `OneTapeTMConfig.iSupConfig` is `false` if and only if cell $n$ of $C_i$ is `false`
for all $i \in I$. -/
theorem iSupConfig_tape_eq_false_iff (q_lim : Q) (C : I → OneTapeTMConfig Q) (n : ℕ) :
    (iSupConfig q_lim C).tape n = false ↔ ∀ i : I, (C i).tape n = false :=
  bool_iSup_eq_false_iff (fun i ↦ (C i).tape n)

/-- Monotonicity of the indexed-supremum limit tape map under pointwise tape inequality. -/
theorem iSupConfig_tape_mono (q_lim : Q) {C₁ C₂ : I → OneTapeTMConfig Q}
    (h : ∀ i : I, (C₁ i).tape ≤ (C₂ i).tape) :
    (iSupConfig q_lim C₁).tape ≤ (iSupConfig q_lim C₂).tape :=
  fun n ↦ iSup_mono fun i ↦ h i n

/-- The indexed-supremum limit tape aggregation operator on $I \to \mathbb{N} \to \mathrm{Bool}$ is
`Monotone`. -/
theorem monotone_iSupConfig_tape (q_lim : Q) :
    Monotone (fun T : I → ℕ → Bool ↦
      (iSupConfig q_lim (fun i ↦ OneTapeTMConfig.mk q_lim 0 (T i))).tape) :=
  fun _ _ h ↦ iSupConfig_tape_mono q_lim h

/-- If all configurations $C_i$ in a nonempty family have the same tape $T_0$, then
`(iSupConfig q_lim C).tape = T_0`. -/
theorem iSupConfig_tape_eq_of_forall_tape_eq [Nonempty I] (q_lim : Q)
    (C : I → OneTapeTMConfig Q) (T₀ : ℕ → Bool) (hC : ∀ i : I, (C i).tape = T₀) :
    (iSupConfig q_lim C).tape = T₀ := by
  ext n
  simp [iSupConfig_tape_apply, funext fun i ↦ congrFun (hC i) n]

/-- The indexed-supremum limit tape of a constant family over a nonempty index type $I$ equals the
tape of the constant configuration. -/
theorem iSupConfig_const_tape [Nonempty I] (q_lim : Q) (c : OneTapeTMConfig Q) :
    (iSupConfig q_lim (fun _ : I ↦ c)).tape = c.tape :=
  iSupConfig_tape_eq_of_forall_tape_eq q_lim (fun _ ↦ c) c.tape (fun _ ↦ rfl)

/-- Filter-based limit superior configuration of a 1-tape configuration family along a filter
$\mathcal{F}$ on $I$, with state $q_{\mathrm{lim}}$, head $0$, and cellwise `Filter.limsup` tape. -/
noncomputable def limSupConfig (q_lim : Q) (F : Filter I) (C : I → OneTapeTMConfig Q) :
    OneTapeTMConfig Q :=
  ⟨q_lim, 0, fun n ↦ Filter.limsup (fun i ↦ (C i).tape n) F⟩

/-- Definitional equality for `OneTapeTMConfig.limSupConfig`. -/
lemma limSupConfig_def (q_lim : Q) (F : Filter I) (C : I → OneTapeTMConfig Q) :
    limSupConfig q_lim F C = ⟨q_lim, 0, fun n ↦ Filter.limsup (fun i ↦ (C i).tape n) F⟩ :=
  rfl

/-- The control state of `OneTapeTMConfig.limSupConfig` is the designated limit state
$q_{\mathrm{lim}}$. -/
@[simp, grind =]
lemma limSupConfig_state (q_lim : Q) (F : Filter I) (C : I → OneTapeTMConfig Q) :
    (limSupConfig q_lim F C).state = q_lim :=
  rfl

/-- The head position of `OneTapeTMConfig.limSupConfig` is $0$. -/
@[simp, grind =]
lemma limSupConfig_head (q_lim : Q) (F : Filter I) (C : I → OneTapeTMConfig Q) :
    (limSupConfig q_lim F C).head = 0 :=
  rfl

/-- The tape of `OneTapeTMConfig.limSupConfig` is the cellwise `Filter.limsup` of the tapes of
$C$ along $\mathcal{F}$. -/
@[simp, grind =]
lemma limSupConfig_tape (q_lim : Q) (F : Filter I) (C : I → OneTapeTMConfig Q) :
    (limSupConfig q_lim F C).tape = fun n ↦ Filter.limsup (fun i ↦ (C i).tape n) F :=
  rfl

/-- Cell $n$ of `OneTapeTMConfig.limSupConfig` is the `Filter.limsup` of cell $n$ of $C$ along
$\mathcal{F}$. -/
@[grind =]
lemma limSupConfig_tape_apply (q_lim : Q) (F : Filter I) (C : I → OneTapeTMConfig Q) (n : ℕ) :
    (limSupConfig q_lim F C).tape n = Filter.limsup (fun i ↦ (C i).tape n) F :=
  rfl

/-- Along the top filter $\mathcal{F} = \top$, `OneTapeTMConfig.limSupConfig` coincides with
`OneTapeTMConfig.iSupConfig`. -/
@[simp, grind =]
theorem limSupConfig_top_eq_iSupConfig (q_lim : Q) (C : I → OneTapeTMConfig Q) :
    limSupConfig q_lim ⊤ C = iSupConfig q_lim C := by
  ext <;> simp [Filter.limsup_top_eq_iSup]

/-- Monotonicity of the filter-based limit superior tape map along any filter $\mathcal{F}$. -/
theorem limSupConfig_tape_mono (q_lim : Q) (F : Filter I) {C₁ C₂ : I → OneTapeTMConfig Q}
    (h : ∀ i : I, (C₁ i).tape ≤ (C₂ i).tape) :
    (limSupConfig q_lim F C₁).tape ≤ (limSupConfig q_lim F C₂).tape :=
  fun n ↦ Filter.limsup_le_limsup (Filter.Eventually.of_forall fun i ↦ h i n)

/-- Idempotence of the filter-based limit superior tape map on families with constant tape $T_0$
along a nontrivial filter $\mathcal{F}$ satisfying `Filter.NeBot`. -/
theorem limSupConfig_tape_eq_of_forall_tape_eq (q_lim : Q) (F : Filter I) [F.NeBot]
    (C : I → OneTapeTMConfig Q) (T₀ : ℕ → Bool) (hC : ∀ i : I, (C i).tape = T₀) :
    (limSupConfig q_lim F C).tape = T₀ := by
  ext n
  simp [limSupConfig_tape, funext fun i ↦ congrFun (hC i) n, Filter.limsup_const]

/-- Filter-based limit inferior configuration of a 1-tape configuration family along a filter
$\mathcal{F}$ on $I$, with state $q_{\mathrm{lim}}$, head $0$, and cellwise `Filter.liminf` tape. -/
noncomputable def limInfConfig (q_lim : Q) (F : Filter I) (C : I → OneTapeTMConfig Q) :
    OneTapeTMConfig Q :=
  ⟨q_lim, 0, fun n ↦ Filter.liminf (fun i ↦ (C i).tape n) F⟩

/-- Definitional equality for `OneTapeTMConfig.limInfConfig`. -/
lemma limInfConfig_def (q_lim : Q) (F : Filter I) (C : I → OneTapeTMConfig Q) :
    limInfConfig q_lim F C = ⟨q_lim, 0, fun n ↦ Filter.liminf (fun i ↦ (C i).tape n) F⟩ :=
  rfl

/-- The control state of `OneTapeTMConfig.limInfConfig` is the designated limit state
$q_{\mathrm{lim}}$. -/
@[simp, grind =]
lemma limInfConfig_state (q_lim : Q) (F : Filter I) (C : I → OneTapeTMConfig Q) :
    (limInfConfig q_lim F C).state = q_lim :=
  rfl

/-- The head position of `OneTapeTMConfig.limInfConfig` is $0$. -/
@[simp, grind =]
lemma limInfConfig_head (q_lim : Q) (F : Filter I) (C : I → OneTapeTMConfig Q) :
    (limInfConfig q_lim F C).head = 0 :=
  rfl

/-- The tape of `OneTapeTMConfig.limInfConfig` is the cellwise `Filter.liminf` of the tapes of
$C$ along $\mathcal{F}$. -/
@[simp, grind =]
lemma limInfConfig_tape (q_lim : Q) (F : Filter I) (C : I → OneTapeTMConfig Q) :
    (limInfConfig q_lim F C).tape = fun n ↦ Filter.liminf (fun i ↦ (C i).tape n) F :=
  rfl

/-- Cell $n$ of `OneTapeTMConfig.limInfConfig` is the `Filter.liminf` of cell $n$ of $C$ along
$\mathcal{F}$. -/
@[grind =]
lemma limInfConfig_tape_apply (q_lim : Q) (F : Filter I) (C : I → OneTapeTMConfig Q) (n : ℕ) :
    (limInfConfig q_lim F C).tape n = Filter.liminf (fun i ↦ (C i).tape n) F :=
  rfl

/-- Monotonicity of the filter-based limit inferior tape map along any filter $\mathcal{F}$. -/
theorem limInfConfig_tape_mono (q_lim : Q) (F : Filter I) {C₁ C₂ : I → OneTapeTMConfig Q}
    (h : ∀ i : I, (C₁ i).tape ≤ (C₂ i).tape) :
    (limInfConfig q_lim F C₁).tape ≤ (limInfConfig q_lim F C₂).tape :=
  fun n ↦ Filter.liminf_le_liminf (Filter.Eventually.of_forall fun i ↦ h i n)

/-- Idempotence of the filter-based limit inferior tape map on families with constant tape $T_0$
along a nontrivial filter $\mathcal{F}$ satisfying `Filter.NeBot`. -/
theorem limInfConfig_tape_eq_of_forall_tape_eq (q_lim : Q) (F : Filter I) [F.NeBot]
    (C : I → OneTapeTMConfig Q) (T₀ : ℕ → Bool) (hC : ∀ i : I, (C i).tape = T₀) :
    (limInfConfig q_lim F C).tape = T₀ := by
  ext n
  simp [limInfConfig_tape, funext fun i ↦ congrFun (hC i) n, Filter.liminf_const]

end IndexedLimit

section PredicateAndTruncation

variable {Q : Type*}

/-- Characteristic predicate asserting that a 1-tape configuration $c$ has the limit control state
$q_{\mathrm{lim}}$ and head position $0$. -/
def IsLimitConfig (q_lim : Q) (c : OneTapeTMConfig Q) : Prop :=
  c.state = q_lim ∧ c.head = 0

/-- Definitional equality for `OneTapeTMConfig.IsLimitConfig`. -/
lemma isLimitConfig_def (q_lim : Q) (c : OneTapeTMConfig Q) :
    c.IsLimitConfig q_lim = (c.state = q_lim ∧ c.head = 0) :=
  rfl

/-- A 1-tape configuration $c$ satisfies `OneTapeTMConfig.IsLimitConfig` for $q_{\mathrm{lim}}$
if and only if its state is $q_{\mathrm{lim}}$ and its head position is $0$. -/
@[simp, grind =]
lemma isLimitConfig_iff (q_lim : Q) (c : OneTapeTMConfig Q) :
    c.IsLimitConfig q_lim ↔ c.state = q_lim ∧ c.head = 0 :=
  Iff.rfl

/-- Every `OneTapeTMConfig.iSupConfig` satisfies `OneTapeTMConfig.IsLimitConfig`. -/
theorem isLimitConfig_iSupConfig {I : Type*} (q_lim : Q) (C : I → OneTapeTMConfig Q) :
    (iSupConfig q_lim C).IsLimitConfig q_lim :=
  ⟨rfl, rfl⟩

/-- Every `OneTapeTMConfig.limSupConfig` satisfies `OneTapeTMConfig.IsLimitConfig`. -/
theorem isLimitConfig_limSupConfig {I : Type*} (q_lim : Q) (F : Filter I)
    (C : I → OneTapeTMConfig Q) :
    (limSupConfig q_lim F C).IsLimitConfig q_lim :=
  ⟨rfl, rfl⟩

/-- Every `OneTapeTMConfig.limInfConfig` satisfies `OneTapeTMConfig.IsLimitConfig`. -/
theorem isLimitConfig_limInfConfig {I : Type*} (q_lim : Q) (F : Filter I)
    (C : I → OneTapeTMConfig Q) :
    (limInfConfig q_lim F C).IsLimitConfig q_lim :=
  ⟨rfl, rfl⟩

/-- A configuration with head position $1$ does not satisfy `OneTapeTMConfig.IsLimitConfig`. -/
theorem not_isLimitConfig_of_head_eq_one (q_lim : Q) (T : ℕ → Bool) :
    ¬ (OneTapeTMConfig.mk q_lim 1 T).IsLimitConfig q_lim := by
  simp

/-- `OneTapeTMConfig Q` is nontrivial whenever $Q$ is nonempty, witnessed by distinct head
positions $0$ and $1$. -/
theorem nontrivial [Nonempty Q] : Nontrivial (OneTapeTMConfig Q) :=
  let ⟨q⟩ := ‹Nonempty Q›
  ⟨⟨⟨q, 0, fun _ ↦ false⟩, ⟨q, 1, fun _ ↦ false⟩,
    fun h ↦ by simpa using congrArg OneTapeTMConfig.head h⟩⟩

/-- Positive witness for `OneTapeTMConfig.IsLimitConfig` at any target state $q_{\mathrm{lim}}$. -/
theorem exists_isLimitConfig (q_lim : Q) :
    ∃ c : OneTapeTMConfig Q, c.IsLimitConfig q_lim :=
  ⟨⟨q_lim, 0, fun _ ↦ false⟩, rfl, rfl⟩

/-- Negative witness for `OneTapeTMConfig.IsLimitConfig` at any target state $q_{\mathrm{lim}}$. -/
theorem exists_not_isLimitConfig (q_lim : Q) :
    ∃ c : OneTapeTMConfig Q, ¬ c.IsLimitConfig q_lim :=
  ⟨⟨q_lim, 1, fun _ ↦ false⟩, not_isLimitConfig_of_head_eq_one q_lim (fun _ ↦ false)⟩

/-- Over a nontrivial state space $Q$, even among configurations with head position $0$ there exists
a configuration not satisfying `OneTapeTMConfig.IsLimitConfig` for $q_{\mathrm{lim}}$. -/
theorem exists_not_isLimitConfig_of_head_eq_zero [Nontrivial Q] (q_lim : Q) :
    ∃ c : OneTapeTMConfig Q, c.head = 0 ∧ ¬ c.IsLimitConfig q_lim := by
  obtain ⟨q, hq⟩ := exists_ne q_lim
  exact ⟨⟨q, 0, fun _ ↦ false⟩, rfl, fun h ↦ hq h.1⟩

/-- Truncates a 1-tape configuration $c$ (`OneTapeTMConfig`) to the first $B$ tape cells by setting
all cells $i \ge B$ to `false` while preserving state and head position. -/
def truncate (B : ℕ) (c : OneTapeTMConfig Q) : OneTapeTMConfig Q :=
  ⟨c.state, c.head, fun i ↦ if i < B then c.tape i else false⟩

/-- Definitional equality for `OneTapeTMConfig.truncate`. -/
lemma truncate_def (B : ℕ) (c : OneTapeTMConfig Q) :
    c.truncate B = ⟨c.state, c.head, fun i ↦ if i < B then c.tape i else false⟩ :=
  rfl

/-- Prefix truncation `OneTapeTMConfig.truncate` preserves the control state of $c$. -/
@[simp, grind =]
lemma truncate_state (B : ℕ) (c : OneTapeTMConfig Q) :
    (c.truncate B).state = c.state :=
  rfl

/-- Prefix truncation `OneTapeTMConfig.truncate` preserves the head position of $c$. -/
@[simp, grind =]
lemma truncate_head (B : ℕ) (c : OneTapeTMConfig Q) :
    (c.truncate B).head = c.head :=
  rfl

/-- The tape of `c.truncate B` retains `c.tape i` for $i < B$ and is `false` for $i \ge B$. -/
@[simp, grind =]
lemma truncate_tape (B : ℕ) (c : OneTapeTMConfig Q) :
    (c.truncate B).tape = fun i ↦ if i < B then c.tape i else false :=
  rfl

/-- Cell $i$ of `c.truncate B` equals `c.tape i` if $i < B$ and `false` otherwise. -/
@[grind =]
lemma truncate_tape_apply (B : ℕ) (c : OneTapeTMConfig Q) (i : ℕ) :
    (c.truncate B).tape i = if i < B then c.tape i else false :=
  rfl

/-- Truncating a 1-tape configuration at bound $0$ zeroes the entire tape to `false`. -/
theorem truncate_zero_tape (c : OneTapeTMConfig Q) :
    (c.truncate 0).tape = fun _ ↦ false := by
  ext i
  simp

/-- Iterated truncation of a 1-tape configuration at bounds $B_2$ and $B_1$ coincides with a single
truncation at $\min(B_1, B_2)$. -/
@[simp, grind =]
theorem truncate_truncate (B₁ B₂ : ℕ) (c : OneTapeTMConfig Q) :
    (c.truncate B₂).truncate B₁ = c.truncate (min B₁ B₂) := by
  ext i
  · rfl
  · rfl
  · simp only [truncate_tape_apply, lt_min_iff]
    by_cases h₁ : i < B₁ <;> by_cases h₂ : i < B₂ <;> simp [h₁, h₂]

end PredicateAndTruncation

end OneTapeTMConfig

end LimitConfigurations

section TransfiniteTrajectories

/-- General transfinite ordinal trajectory over `Ordinal.{0}` generated by an initial configuration
`init : C`, a single-step transition `stepFn : C → C`, and a cofinal limit aggregation rule `limFn`
along `Filter.atTop` on `Set.Iio` at successor-limit ordinals. -/
noncomputable def transfiniteTrajectory {C : Type*} (init : C) (stepFn : C → C)
    (limFn : ∀ {I : Type 1}, Filter I → (I → C) → C) (α : Ordinal.{0}) : C :=
  Ordinal.limitRecOn α init (fun _ c ↦ stepFn c)
    (fun o _ ih ↦ limFn Filter.atTop (fun β : Set.Iio o ↦ ih β.val β.property))

/-- Definitional equality for `transfiniteTrajectory`. -/
lemma transfiniteTrajectory_def {C : Type*} (init : C) (stepFn : C → C)
    (limFn : ∀ {I : Type 1}, Filter I → (I → C) → C) (α : Ordinal.{0}) :
    transfiniteTrajectory init stepFn limFn α =
      Ordinal.limitRecOn α init (fun _ c ↦ stepFn c)
        (fun o _ ih ↦ limFn Filter.atTop (fun β : Set.Iio o ↦ ih β.val β.property)) :=
  rfl

/-- At stage $0$, `transfiniteTrajectory` equals the initial state `init`. -/
@[simp, grind =]
lemma transfiniteTrajectory_zero {C : Type*} (init : C) (stepFn : C → C)
    (limFn : ∀ {I : Type 1}, Filter I → (I → C) → C) :
    transfiniteTrajectory init stepFn limFn 0 = init := by
  simp [transfiniteTrajectory]

/-- At a successor ordinal stage $\alpha + 1$, `transfiniteTrajectory` applies `stepFn` to stage
$\alpha$. -/
@[simp, grind =]
lemma transfiniteTrajectory_add_one {C : Type*} (init : C) (stepFn : C → C)
    (limFn : ∀ {I : Type 1}, Filter I → (I → C) → C) (α : Ordinal.{0}) :
    transfiniteTrajectory init stepFn limFn (α + 1) =
      stepFn (transfiniteTrajectory init stepFn limFn α) := by
  simp [transfiniteTrajectory]

/-- Limit-stage equation for `transfiniteTrajectory` at a successor-limit ordinal `lam`. -/
theorem transfiniteTrajectory_of_isSuccLimit {C : Type*} (init : C) (stepFn : C → C)
    (limFn : ∀ {I : Type 1}, Filter I → (I → C) → C) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) :
    transfiniteTrajectory init stepFn limFn lam =
      limFn Filter.atTop
        (fun β : Set.Iio lam ↦ transfiniteTrajectory init stepFn limFn β.val) := by
  simp [transfiniteTrajectory, Ordinal.limitRecOn_limit _ _ _ _ hlam]

/-- At finite ordinal stages $k \in \mathbb{N}$, `transfiniteTrajectory` equals the $k$-fold
iterate of `stepFn` applied to `init`. -/
theorem transfiniteTrajectory_natCast {C : Type*} (init : C) (stepFn : C → C)
    (limFn : ∀ {I : Type 1}, Filter I → (I → C) → C) (k : ℕ) :
    transfiniteTrajectory init stepFn limFn (k : Ordinal.{0}) = (stepFn^[k]) init := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, transfiniteTrajectory_add_one, ih,
      Function.iterate_succ_apply']

/-- Fixed-point persistence of `transfiniteTrajectory` across finite ordinal offsets
$\alpha + k$ for $k \in \mathbb{N}$. -/
theorem transfiniteTrajectory_add_natCast_of_step_eq {C : Type*} (init : C) (stepFn : C → C)
    (limFn : ∀ {I : Type 1}, Filter I → (I → C) → C) (α : Ordinal.{0})
    (hfix : stepFn (transfiniteTrajectory init stepFn limFn α) =
      transfiniteTrajectory init stepFn limFn α)
    (k : ℕ) :
    transfiniteTrajectory init stepFn limFn (α + (k : Ordinal.{0})) =
      transfiniteTrajectory init stepFn limFn α := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, transfiniteTrajectory_add_one, ih, hfix]

end TransfiniteTrajectories
