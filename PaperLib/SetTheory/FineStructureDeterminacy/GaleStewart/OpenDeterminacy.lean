module

public import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.Basic

import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Gale–Stewart Open/Closed Determinacy and the ZFC Undetermined-Game Counterexample

Transfinite Moschovakis game-derivative analysis (`Descriptive.openWinStep`,
`Descriptive.openWinPos`, `Descriptive.openWinPosInf`, `Descriptive.openWinRank`), Hartogs
stabilization, choice-free well-ordered winning strategy synthesis, Gale–Stewart open, closed, and
clopen determinacy over arbitrary discrete alphabets, the ZFC transfinite-diagonalization
construction of an undetermined game on every nontrivial alphabet, and explicit open/closed game
witnesses.

## Main declarations

- `Descriptive.openWinStep`, `Descriptive.openWinPos`, `Descriptive.openWinPosInf`,
  `Descriptive.openWinRank`: one-step Moschovakis predecessor operator, transfinite winning
  position sequence, stabilized union, and entering ordinal rank.
- `Descriptive.exists_openWinPos_stabilize_card`, `Descriptive.exists_openWinPos_stabilize`,
  `Descriptive.openWinStep_openWinPosInf`: Hartogs stabilization bound and fixed-point equation.
- `Descriptive.wellOrderedStrategyOne`, `Descriptive.isWinningOne_wellOrderedStrategyOne`,
  `Descriptive.wellOrderedStrategyTwo`, `Descriptive.isWinningTwo_wellOrderedStrategyTwo`:
  choice-free Player I and Player II winning strategies on well-ordered alphabets.
- `IsOpen.isDetermined_of_wellFoundedLT`, `IsOpen.isDetermined`, `IsClosed.isDetermined`,
  `IsClopen.isDetermined`: Gale–Stewart determinacy for open, closed, and clopen sets.
- `Descriptive.exists_not_isDetermined_bool`, `Descriptive.exists_not_isDetermined_of_nontrivial`,
  `Descriptive.forall_isDetermined_iff_subsingleton`: ZFC undetermined-game counterexample and
  characterization of alphabets on which all games are determined.
- `Descriptive.exists_open_isWinningOne_bool`, `Descriptive.exists_closed_isWinningTwo_nat`:
  explicit open and closed game witnesses.
-/

@[expose] public section

open Cardinal Function Order PiNat Set TopologicalSpace Topology

namespace Descriptive

section MoschovakisAndGaleStewart

universe u
/-- One-step Moschovakis predecessor operator on finite game positions `W : Set (List A)`. -/
def openWinStep {A : Type u} (W : Set (List A)) : Set (List A) :=
  W ∪ {s : List A | Even s.length ∧ ∃ a : A, s ++ [a] ∈ W} ∪
    {s : List A | Odd s.length ∧ ∀ b : A, s ++ [b] ∈ W}

lemma openWinStep_def {A : Type u} (W : Set (List A)) :
    openWinStep W = W ∪ {s : List A | Even s.length ∧ ∃ a : A, s ++ [a] ∈ W} ∪
      {s : List A | Odd s.length ∧ ∀ b : A, s ++ [b] ∈ W} := rfl

@[simp, grind =] lemma mem_openWinStep_iff {A : Type u} {W : Set (List A)} {s : List A} :
    s ∈ openWinStep W ↔ (s ∈ W ∨ Even s.length ∧ ∃ a : A, s ++ [a] ∈ W) ∨
      Odd s.length ∧ ∀ b : A, s ++ [b] ∈ W := Iff.rfl

lemma subset_openWinStep {A : Type u} (W : Set (List A)) : W ⊆ openWinStep W :=
  fun _ hs ↦ Or.inl (Or.inl hs)

@[gcongr] lemma openWinStep_mono {A : Type u} {W₁ W₂ : Set (List A)} (h : W₁ ⊆ W₂) :
    openWinStep W₁ ⊆ openWinStep W₂ := by
  rintro s ((hs | ⟨hev, a, ha⟩) | ⟨hodd, hb⟩)
  · exact Or.inl (Or.inl (h hs))
  · exact Or.inl (Or.inr ⟨hev, a, h ha⟩)
  · exact Or.inr ⟨hodd, fun b ↦ h (hb b)⟩

/-- Transfinite Moschovakis position sequence `W_α(U)` for `U ⊆ (ℕ → A)`. -/
noncomputable def openWinPos {A : Type u} (U : Set (ℕ → A)) (α : Ordinal.{u}) : Set (List A) :=
  Ordinal.limitRecOn α {s : List A | wordCylinder s ⊆ U} (fun _ W ↦ openWinStep W)
    (fun o _ f ↦ ⋃ β : Iio o, f β.val β.property)

@[simp, grind =] lemma openWinPos_zero {A : Type u} (U : Set (ℕ → A)) :
    openWinPos U 0 = {s : List A | wordCylinder s ⊆ U} := Ordinal.limitRecOn_zero _ _ _

@[simp, grind =] lemma openWinPos_add_one {A : Type u} (U : Set (ℕ → A)) (α : Ordinal.{u}) :
    openWinPos U (α + 1) = openWinStep (openWinPos U α) := Ordinal.limitRecOn_add_one α _ _ _

lemma openWinPos_limit {A : Type u} (U : Set (ℕ → A)) {o : Ordinal.{u}} (ho : IsSuccLimit o) :
    openWinPos U o = ⋃ β < o, openWinPos U β := by
  rw [openWinPos, Ordinal.limitRecOn_limit _ _ _ _ ho]; ext s; simp [openWinPos]

/-- Monotonicity of `openWinPos U` across ordinals `α ≤ β`. -/
theorem openWinPos_mono {A : Type u} (U : Set (ℕ → A)) {α β : Ordinal.{u}} (h : α ≤ β) :
    openWinPos U α ⊆ openWinPos U β := by
  induction β using Ordinal.limitRecOn with
  | zero => obtain rfl : α = 0 := nonpos_iff_eq_zero.mp h; exact Subset.rfl
  | add_one _ ih =>
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact (ih (Order.lt_succ_iff.mp hlt)).trans
        (by rw [openWinPos_add_one]; exact subset_openWinStep _)
    · exact Subset.rfl
  | limit _ hlim _ =>
    rcases lt_or_eq_of_le h with hlt | rfl
    · intro s hs; rw [openWinPos_limit U hlim]; exact mem_iUnion₂.mpr ⟨α, hlt, hs⟩
    · exact Subset.rfl

/-- Stabilized union `W_∞(U) = ⋃ α, W_α(U)` of all transfinite Moschovakis positions. -/
def openWinPosInf {A : Type u} (U : Set (ℕ → A)) : Set (List A) :=
  {s : List A | ∃ α : Ordinal.{u}, s ∈ openWinPos U α}

lemma openWinPosInf_def {A : Type u} (U : Set (ℕ → A)) :
    openWinPosInf U = {s : List A | ∃ α : Ordinal.{u}, s ∈ openWinPos U α} := rfl

@[simp, grind =] lemma mem_openWinPosInf_iff {A : Type u} {U : Set (ℕ → A)} {s : List A} :
    s ∈ openWinPosInf U ↔ ∃ α : Ordinal.{u}, s ∈ openWinPos U α := Iff.rfl

lemma subset_openWinPosInf {A : Type u} (U : Set (ℕ → A)) (α : Ordinal.{u}) :
    openWinPos U α ⊆ openWinPosInf U := fun _ hs ↦ ⟨α, hs⟩

lemma openWinPos_eq_of_stabilize {A : Type u} {U : Set (ℕ → A)} {α : Ordinal.{u}}
    (hst : openWinPos U (α + 1) = openWinPos U α) {β : Ordinal.{u}} (hαβ : α ≤ β) :
    openWinPos U β = openWinPos U α := by
  induction β using Ordinal.limitRecOn with
  | zero => obtain rfl : α = 0 := nonpos_iff_eq_zero.mp hαβ; rfl
  | add_one _ ih =>
    rcases lt_or_eq_of_le hαβ with hlt | rfl
    · rw [openWinPos_add_one, ih (Order.lt_succ_iff.mp hlt), ← openWinPos_add_one, hst]
    · rfl
  | limit _ hlim ih =>
    rcases lt_or_eq_of_le hαβ with hlt | rfl
    · refine Subset.antisymm ?_ (openWinPos_mono U hlt.le)
      rw [openWinPos_limit U hlim]; refine iUnion₂_subset fun δ hδγ ↦ ?_
      rcases le_total α δ with hαδ | hδα
      · rw [ih δ hδγ hαδ]
      · exact openWinPos_mono U hδα
    · rfl

lemma openWinPosInf_eq_of_stabilize {A : Type u} {U : Set (ℕ → A)} {α : Ordinal.{u}}
    (hst : openWinPos U (α + 1) = openWinPos U α) : openWinPosInf U = openWinPos U α := by
  refine Subset.antisymm (fun s ⟨β, hs⟩ ↦ ?_) (subset_openWinPosInf U α)
  rcases le_total α β with hαβ | hβα
  · rwa [openWinPos_eq_of_stabilize hst hαβ] at hs
  · exact openWinPos_mono U hβα hs

/-- **Hartogs stabilization**: `openWinPos U` stabilizes at some `α` with `α.card ≤ max ℵ₀ #A`. -/
theorem exists_openWinPos_stabilize_card {A : Type u} (U : Set (ℕ → A)) :
    ∃ α : Ordinal.{u}, α.card ≤ max ℵ₀ #A ∧
      openWinPos U (α + 1) = openWinPos U α ∧ openWinPosInf U = openWinPos U α := by
  classical
  let κ : Cardinal.{u} := max ℵ₀ #A
  let Ω : Ordinal.{u} := (Order.succ κ).ord
  by_contra hno
  let val : Ω.ToType → Ordinal.{u} := fun x ↦ (Ordinal.ToType.mk.symm x).val
  have hstep (x : Ω.ToType) : (openWinPos U (val x + 1) \ openWinPos U (val x)).Nonempty := by
    have hle := Order.lt_succ_iff.mp (Cardinal.lt_ord.mp (Ordinal.ToType.mk.symm x).property)
    rw [← ne_empty_iff_nonempty]; intro hemp
    have heq := Subset.antisymm (sdiff_eq_empty.mp hemp)
      (by rw [openWinPos_add_one]; exact subset_openWinStep _)
    exact hno ⟨val x, hle, heq, openWinPosInf_eq_of_stabilize heq⟩
  let g : Ω.ToType → List A := fun x ↦ (hstep x).choose
  have hg_inj : Injective g := fun x₁ x₂ h ↦ by
    rcases lt_trichotomy (val x₁) (val x₂) with hlt | heq | hgt
    · have hm₁ : g x₁ ∈ openWinPos U (val x₁ + 1) := (hstep x₁).choose_spec.1
      have hm₂ : g x₂ ∉ openWinPos U (val x₂) := (hstep x₂).choose_spec.2
      exact False.elim (hm₂ (h ▸ openWinPos_mono U (Order.succ_le_iff.mpr hlt) hm₁))
    · exact Ordinal.ToType.mk.symm.injective (Subtype.ext heq)
    · have hm₂ : g x₂ ∈ openWinPos U (val x₂ + 1) := (hstep x₂).choose_spec.1
      have hm₁ : g x₁ ∉ openWinPos U (val x₁) := (hstep x₁).choose_spec.2
      exact False.elim (hm₁ (h.symm ▸ openWinPos_mono U (Order.succ_le_iff.mpr hgt) hm₂))
  have hcard : Order.succ κ ≤ #(List A) := by
    simpa [Ω, Cardinal.mk_toType, Cardinal.card_ord] using Cardinal.mk_le_of_injective hg_inj
  exact not_lt_of_ge (hcard.trans (Cardinal.mk_list_le_max A)) (Order.lt_succ κ)

/-- **Hartogs stabilization of `openWinPos`**: `openWinPos U` stabilizes at some ordinal `α`. -/
theorem exists_openWinPos_stabilize {A : Type u} (U : Set (ℕ → A)) :
    ∃ α : Ordinal.{u}, openWinPos U (α + 1) = openWinPos U α ∧
      ∀ s : List A, s ∈ openWinPosInf U ↔ s ∈ openWinPos U α :=
  let ⟨α, _, hst, hinf⟩ := exists_openWinPos_stabilize_card U
  ⟨α, hst, fun s ↦ by rw [hinf]⟩

/-- Fixed-point equation `openWinStep (openWinPosInf U) = openWinPosInf U`. -/
theorem openWinStep_openWinPosInf {A : Type u} (U : Set (ℕ → A)) :
    openWinStep (openWinPosInf U) = openWinPosInf U := by
  obtain ⟨α, hst, hinf⟩ := exists_openWinPos_stabilize U
  rw [Set.ext hinf, ← openWinPos_add_one, hst]

lemma mem_openWinPosInf_of_even {A : Type u} {U : Set (ℕ → A)} {s : List A} (hs : Even s.length)
    {a : A} (ha : s ++ [a] ∈ openWinPosInf U) : s ∈ openWinPosInf U := by
  rw [← openWinStep_openWinPosInf U]; exact Or.inl (Or.inr ⟨hs, a, ha⟩)

lemma mem_openWinPosInf_of_odd {A : Type u} {U : Set (ℕ → A)} {s : List A} (hs : Odd s.length)
    (hb : ∀ b : A, s ++ [b] ∈ openWinPosInf U) : s ∈ openWinPosInf U := by
  rw [← openWinStep_openWinPosInf U]; exact Or.inr ⟨hs, hb⟩

lemma notMem_openWinPosInf_append_of_even {A : Type u} {U : Set (ℕ → A)} {s : List A}
    (hs : Even s.length) (hnot : s ∉ openWinPosInf U) (a : A) : s ++ [a] ∉ openWinPosInf U :=
  fun ha ↦ hnot (mem_openWinPosInf_of_even hs ha)

lemma exists_notMem_openWinPosInf_append_of_odd {A : Type u} {U : Set (ℕ → A)} {s : List A}
    (hs : Odd s.length) (hnot : s ∉ openWinPosInf U) : ∃ b : A, s ++ [b] ∉ openWinPosInf U := by
  by_contra hall; push Not at hall; exact hnot (mem_openWinPosInf_of_odd hs hall)

/-- Entering ordinal rank `min {α | s ∈ openWinPos U α}` of a position `s`. -/
noncomputable def openWinRank {A : Type u} (U : Set (ℕ → A)) (s : List A) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | s ∈ openWinPos U α}

lemma openWinRank_def {A : Type u} (U : Set (ℕ → A)) (s : List A) :
    openWinRank U s = sInf {α : Ordinal.{u} | s ∈ openWinPos U α} := rfl

lemma openWinPos_openWinRank_mem {A : Type u} {U : Set (ℕ → A)} {s : List A}
    (hs : s ∈ openWinPosInf U) : s ∈ openWinPos U (openWinRank U s) :=
  csInf_mem (s := {α : Ordinal.{u} | s ∈ openWinPos U α}) (let ⟨α, hα⟩ := hs; ⟨α, hα⟩)

lemma openWinRank_le_of_mem {A : Type u} {U : Set (ℕ → A)} {s : List A} {α : Ordinal.{u}}
    (hs : s ∈ openWinPos U α) : openWinRank U s ≤ α := csInf_le' hs

lemma notMem_openWinPos_of_lt_openWinRank {A : Type u} {U : Set (ℕ → A)} {s : List A}
    {β : Ordinal.{u}} (hβ : β < openWinRank U s) : s ∉ openWinPos U β :=
  fun hs ↦ not_le_of_gt hβ (openWinRank_le_of_mem hs)

lemma openWinRank_step_lt {A : Type u} {U : Set (ℕ → A)} {s : List A}
    (hs : s ∈ openWinPosInf U) (h0 : s ∉ openWinPos U 0) :
    (Even s.length → ∃ a : A, s ++ [a] ∈ openWinPosInf U ∧
      openWinRank U (s ++ [a]) < openWinRank U s) ∧
    (Odd s.length → ∀ b : A, s ++ [b] ∈ openWinPosInf U ∧
      openWinRank U (s ++ [b]) < openWinRank U s) := by
  let η := openWinRank U s
  have hmem : s ∈ openWinPos U η := openWinPos_openWinRank_mem hs
  rcases Ordinal.zero_or_succ_or_isSuccLimit η with hzero | ⟨β, hsucc⟩ | hlim
  · exact False.elim (h0 (hzero ▸ hmem))
  · have hη : η = β + 1 := hsucc.symm
    have hlt_η : β < η := by rw [hη]; exact Order.lt_succ β
    rw [hη, openWinPos_add_one] at hmem
    rcases hmem with (hsβ | ⟨hev, a, ha⟩) | ⟨hodd, hb⟩
    · exact False.elim (notMem_openWinPos_of_lt_openWinRank hlt_η hsβ)
    · exact ⟨fun _ ↦ ⟨a, ⟨β, ha⟩, (openWinRank_le_of_mem ha).trans_lt hlt_η⟩,
        fun ho ↦ False.elim ((Nat.not_even_iff_odd.mpr ho) hev)⟩
    · exact ⟨fun he ↦ False.elim ((Nat.not_even_iff_odd.mpr hodd) he),
        fun _ b ↦ ⟨⟨β, hb b⟩, (openWinRank_le_of_mem (hb b)).trans_lt hlt_η⟩⟩
  · exfalso; rw [openWinPos_limit U hlim] at hmem
    rcases mem_iUnion₂.mp hmem with ⟨β, hβη, hsβ⟩
    exact notMem_openWinPos_of_lt_openWinRank hβη hsβ

/-- Canonical choice-free Player I strategy minimizing `openWinRank U (s ++ [a])` then `<`. -/
noncomputable def wellOrderedStrategyOne {A : Type u} [LinearOrder A] [WellFoundedLT A]
    [Nonempty A] (U : Set (ℕ → A)) (s : EvenHistory A) : A := by
  classical
  exact if hs : s.val ∈ openWinPosInf U ∧ s.val ∉ openWinPos U 0 then
      let hex := (openWinRank_step_lt hs.1 hs.2).1 s.property
      let rMin : Ordinal.{u} := sInf {γ : Ordinal.{u} | ∃ a : A, s.val ++ [a] ∈ openWinPos U γ}
      (wellFounded_lt (α := A)).min {a : A | s.val ++ [a] ∈ openWinPos U rMin}
        (csInf_mem (s := {γ : Ordinal.{u} | ∃ a : A, s.val ++ [a] ∈ openWinPos U γ})
          (let ⟨a, ⟨γ, ha⟩, _⟩ := hex; ⟨γ, a, ha⟩))
    else (wellFounded_lt (α := A)).min Set.univ Set.univ_nonempty

private lemma wellOrderedStrategyOne_step {A : Type u} [LinearOrder A] [WellFoundedLT A]
    [Nonempty A] {U : Set (ℕ → A)} {s : EvenHistory A} (hs : s.val ∈ openWinPosInf U)
    (h0 : s.val ∉ openWinPos U 0) :
    s.val ++ [wellOrderedStrategyOne U s] ∈ openWinPosInf U ∧
      openWinRank U (s.val ++ [wellOrderedStrategyOne U s]) < openWinRank U s.val := by
  classical
  have hcond : s.val ∈ openWinPosInf U ∧ s.val ∉ openWinPos U 0 := ⟨hs, h0⟩
  let hex := (openWinRank_step_lt hs h0).1 s.property
  let S : Set Ordinal.{u} := {γ : Ordinal.{u} | ∃ a : A, s.val ++ [a] ∈ openWinPos U γ}
  have hrMin : ({a : A | s.val ++ [a] ∈ openWinPos U (sInf S)}).Nonempty :=
    csInf_mem (s := S) (let ⟨a, ⟨γ, ha⟩, _⟩ := hex; ⟨γ, a, ha⟩)
  have hmove : s.val ++ [wellOrderedStrategyOne U s] ∈ openWinPos U (sInf S) := by
    rw [wellOrderedStrategyOne, dite_eq_left hcond]; exact WellFounded.min_mem _ _ hrMin
  rcases hex with ⟨a₁, ha₁_inf, ha₁_lt⟩
  have hsInf_le : sInf S ≤ openWinRank U (s.val ++ [a₁]) :=
    csInf_le' ⟨a₁, openWinPos_openWinRank_mem ha₁_inf⟩
  exact ⟨⟨sInf S, hmove⟩, (openWinRank_le_of_mem hmove).trans_lt (hsInf_le.trans_lt ha₁_lt)⟩

/-- **Choice-free Player I synthesis**: `wellOrderedStrategyOne U` wins when `[] ∈ W_∞(U)`. -/
theorem isWinningOne_wellOrderedStrategyOne {A : Type u} [LinearOrder A] [WellFoundedLT A]
    [Nonempty A] {U : Set (ℕ → A)} (h0 : ([] : List A) ∈ openWinPosInf U) :
    IsWinningOne U (wellOrderedStrategyOne U) := by
  intro x hx; by_contra hxU
  have hnot0 (n : ℕ) : seqPrefix x n ∉ openWinPos U 0 := fun hn ↦
    hxU ((openWinPos_zero U ▸ hn) (self_mem_wordCylinder_seqPrefix x n))
  have hstep (n : ℕ) : seqPrefix x n ∈ openWinPosInf U ∧
      (n > 0 → openWinRank U (seqPrefix x n) < openWinRank U (seqPrefix x (n - 1))) := by
    induction n with
    | zero => exact ⟨by simpa using h0, fun h ↦ absurd h (lt_irrefl 0)⟩
    | succ n ih =>
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hst := wellOrderedStrategyOne_step
          (s := ⟨seqPrefix x (2 * k), even_length_seqPrefix_two_mul x k⟩) ih.1 (hnot0 (2 * k))
        rw [← hx k, ← seqPrefix_succ] at hst; exact ⟨hst.1, fun _ ↦ by simpa using hst.2⟩
      · have hst := (openWinRank_step_lt ih.1 (hnot0 (2 * k + 1))).2
          (odd_length_seqPrefix_two_mul_add_one x k) (x (2 * k + 1))
        rw [← seqPrefix_succ] at hst; exact ⟨hst.1, fun _ ↦ by simpa using hst.2⟩
  let f : ℕ → Ordinal.{u} := fun n ↦ openWinRank U (seqPrefix x n)
  rcases (wellFounded_lt (α := Ordinal.{u})).min_mem (range f) ⟨f 0, 0, rfl⟩ with ⟨n, hn⟩
  have hlt : f (n + 1) < (wellFounded_lt (α := Ordinal.{u})).min (range f) ⟨f 0, 0, rfl⟩ := by
    rw [← hn]; simpa [f] using (hstep (n + 1)).2 (Nat.succ_pos n)
  exact (wellFounded_lt (α := Ordinal.{u})).not_lt_min (range f) ⟨n + 1, rfl⟩ hlt

/-- Canonical choice-free Player II strategy selecting the `<`-least `b` outside `W_∞(U)`. -/
noncomputable def wellOrderedStrategyTwo {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (U : Set (ℕ → A)) (s : OddHistory A) : A := by
  classical
  exact if hs : s.val ∉ openWinPosInf U then
      (wellFounded_lt (α := A)).min {b : A | s.val ++ [b] ∉ openWinPosInf U}
        (exists_notMem_openWinPosInf_append_of_odd s.property hs)
    else s.val.head (by rintro hnil; rcases s.property with ⟨k, hk⟩; simp [hnil] at hk)

/-- **Choice-free Player II synthesis**: `wellOrderedStrategyTwo U` wins open `U` if `[] ∉ W_∞`. -/
theorem isWinningTwo_wellOrderedStrategyTwo {A : Type u} [TopologicalSpace A]
    [LinearOrder A] [WellFoundedLT A] {U : Set (ℕ → A)} (hU : IsOpen U)
    (h0 : ([] : List A) ∉ openWinPosInf U) : IsWinningTwo U (wellOrderedStrategyTwo U) := by
  classical
  intro x hx hxU
  have havoid (n : ℕ) : seqPrefix x n ∉ openWinPosInf U := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      rw [seqPrefix_succ]
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact notMem_openWinPosInf_append_of_even (even_length_seqPrefix_two_mul x k) ih (x (2 * k))
      · rw [hx k, wellOrderedStrategyTwo, dite_eq_left ih]
        exact WellFounded.min_mem (wellFounded_lt (α := A))
          {b : A | seqPrefix x (2 * k + 1) ++ [b] ∉ openWinPosInf U}
          (exists_notMem_openWinPosInf_append_of_odd (odd_length_seqPrefix_two_mul_add_one x k) ih)
  obtain ⟨n, hn⟩ := exists_wordCylinder_seqPrefix_subset hU hxU
  exact havoid n ⟨0, by simpa [openWinPos_zero] using hn⟩

/-- **Well-ordered Gale–Stewart open determinacy** without Choice beyond the given `<` on `A`. -/
theorem _root_.IsOpen.isDetermined_of_wellFoundedLT {A : Type u} [TopologicalSpace A]
    [LinearOrder A] [WellFoundedLT A] {U : Set (ℕ → A)} (hU : IsOpen U) : IsDetermined U := by
  rcases isEmpty_or_nonempty A with hE | _
  · exact isDetermined_of_isEmpty U
  · by_cases h0 : ([] : List A) ∈ openWinPosInf U
    · exact (isWinningOne_wellOrderedStrategyOne h0).isDetermined
    · exact (isWinningTwo_wellOrderedStrategyTwo hU h0).isDetermined

/-- **Gale–Stewart Theorem (open sets)**: every open subset `U ⊆ (ℕ → A)` in the product topology is
determined. -/
theorem _root_.IsOpen.isDetermined {A : Type u} [TopologicalSpace A] {U : Set (ℕ → A)}
    (hU : IsOpen U) : IsDetermined U :=
  let ⟨lo, wf⟩ := exists_wellFoundedLT A
  @IsOpen.isDetermined_of_wellFoundedLT A _ lo wf U hU

/-- **Gale–Stewart Theorem (closed sets)**: every closed subset `F ⊆ (ℕ → A)` in the product
topology is determined. -/
theorem _root_.IsClosed.isDetermined {A : Type u} [TopologicalSpace A] {F : Set (ℕ → A)}
    (hF : IsClosed F) : IsDetermined F :=
  isDetermined_of_forall_firstMove fun a₀ ↦
    (hF.isOpen_compl.preimage (continuous_prependWord [a₀])).isDetermined

/-- **Gale–Stewart Theorem (clopen sets)**: every clopen subset `C ⊆ (ℕ → A)` in the product
topology is determined. -/
theorem _root_.IsClopen.isDetermined {A : Type u} [TopologicalSpace A] {C : Set (ℕ → A)}
    (hC : IsClopen C) : IsDetermined C := hC.isOpen.isDetermined

end MoschovakisAndGaleStewart

section ZFCUndetermined

private lemma card_parityHistory_bool {P : ℕ → Prop} (r : ℕ)
    (f : ℕ → {s : List Bool // P s.length}) (hf : ∀ k, (f k).val.length = 2 * k + r) :
    #{s : List Bool // P s.length} = ℵ₀ := by
  refine le_antisymm ((Cardinal.mk_subtype_le _).trans ((Cardinal.mk_list_le_max Bool).trans ?_)) ?_
  · rw [Cardinal.mk_bool]
    exact max_le le_rfl (by norm_cast; exact (Cardinal.natCast_lt_aleph0 (n := 2)).le)
  · simpa [Cardinal.mk_nat] using Cardinal.mk_le_of_injective (f := f) fun j₁ j₂ h ↦ by
      have hl := congrArg (fun s : {s : List Bool // P s.length} ↦ s.val.length) h
      rw [hf j₁, hf j₂] at hl; omega

private lemma card_evenHistory_bool : #(EvenHistory Bool) = ℵ₀ :=
  card_parityHistory_bool 0 (fun k ↦ ⟨List.replicate (2 * k) false, ⟨k, by simp [two_mul]⟩⟩)
    fun k ↦ by simp

private lemma card_oddHistory_bool : #(OddHistory Bool) = ℵ₀ :=
  card_parityHistory_bool 1 (fun k ↦ ⟨List.replicate (2 * k + 1) false, ⟨k, by simp⟩⟩)
    fun k ↦ by simp

private lemma card_cantor_bool : #(ℕ → Bool) = 𝔠 := by simp [Cardinal.two_power_aleph0]

private lemma card_Iio_continuum_lt (ξ : Cardinal.continuum.{0}.ord.ToType) :
    #{η : Cardinal.continuum.{0}.ord.ToType // η < ξ} < 𝔠 := by
  let e1 : {η : Cardinal.continuum.{0}.ord.ToType // η < ξ} ≃
      Iio (Ordinal.ToType.mk.symm ξ).val :=
    { toFun := fun η ↦ ⟨(Ordinal.ToType.mk.symm η.val).val, Ordinal.ToType.mk.symm.lt_iff_lt.mpr
        η.property⟩
      invFun := fun γ ↦
        ⟨Ordinal.ToType.mk ⟨γ.val, mem_Iio.mpr (γ.property.trans
            (Ordinal.ToType.mk.symm ξ).property)⟩, by
          rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]; exact γ.property⟩
      left_inv := fun η ↦ by ext; simp
      right_inv := fun γ ↦ by ext; simp }
  rw [Cardinal.mk_congr (e1.trans Ordinal.ToType.mk.toEquiv), Cardinal.mk_toType, ← Cardinal.lt_ord]
  exact (Ordinal.ToType.mk.symm ξ).property

private lemma exists_play_outside_small {S : Set (ℕ → Bool)} (hS : #S = 𝔠)
    {U : Set (ℕ → Bool)} (hU : #U < 𝔠) : ∃ x ∈ S, x ∉ U := by
  by_contra hall; push Not at hall
  exact not_lt_of_ge (hS ▸ Cardinal.mk_le_mk_of_subset hall) hU

private lemma card_followsOne_bool (σ : PlayerOneStrategy Bool) :
    #{x : ℕ → Bool | FollowsOne σ x} = 𝔠 :=
  le_antisymm ((Cardinal.mk_subtype_le _).trans card_cantor_bool.le) <|
    card_cantor_bool ▸ Cardinal.mk_le_of_injective
      (f := fun b : ℕ → Bool ↦ (⟨playAgainstOne σ b, followsOne_playAgainstOne σ b⟩ :
        {x : ℕ → Bool | FollowsOne σ x}))
      fun _ _ h ↦ playAgainstOne_injective σ (congrArg Subtype.val h)

private lemma card_followsTwo_bool (τ : PlayerTwoStrategy Bool) :
    #{x : ℕ → Bool | FollowsTwo τ x} = 𝔠 :=
  le_antisymm ((Cardinal.mk_subtype_le _).trans card_cantor_bool.le) <|
    card_cantor_bool ▸ Cardinal.mk_le_of_injective
      (f := fun a : ℕ → Bool ↦ (⟨playAgainstTwo τ a, followsTwo_playAgainstTwo τ a⟩ :
        {x : ℕ → Bool | FollowsTwo τ x}))
      fun _ _ h ↦ playAgainstTwo_injective τ (congrArg Subtype.val h)

/-- **Gale–Stewart Counterexample**: under Choice, some `X ⊆ (ℕ → Bool)` is not determined. -/
theorem exists_not_isDetermined_bool : ∃ X : Set (ℕ → Bool), ¬ IsDetermined X := by
  let T := Cardinal.continuum.{0}.ord.ToType
  have hT : #T = 𝔠 := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  obtain ⟨e1⟩ := Cardinal.eq.mp (show #(PlayerOneStrategy Bool) = #T by
    rw [hT]; simp [card_evenHistory_bool, Cardinal.two_power_aleph0])
  obtain ⟨e2⟩ := Cardinal.eq.mp (show #(PlayerTwoStrategy Bool) = #T by
    rw [hT]; simp [card_oddHistory_bool, Cardinal.two_power_aleph0])
  have hstep_ex (ξ : T) (prev : ∀ η : T, η < ξ → (ℕ → Bool) × (ℕ → Bool)) :
      let prevSet : Set (ℕ → Bool) :=
        range (fun η : {η : T // η < ξ} ↦ (prev η.val η.property).1) ∪
          range (fun η : {η : T // η < ξ} ↦ (prev η.val η.property).2)
      ∃ p : (ℕ → Bool) × (ℕ → Bool), FollowsOne (e1.symm ξ) p.1 ∧ p.1 ∉ prevSet ∧
        FollowsTwo (e2.symm ξ) p.2 ∧ p.2 ∉ insert p.1 prevSet := by
    intro prevSet
    have hι : #{η : T // η < ξ} < 𝔠 := card_Iio_continuum_lt ξ
    have hprev : #prevSet < 𝔠 := (Cardinal.mk_union_le _ _).trans_lt <|
      (add_le_add Cardinal.mk_range_le Cardinal.mk_range_le).trans_lt
        (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hι hι)
    obtain ⟨u, hu_fol, hu_not⟩ :=
      exists_play_outside_small (card_followsOne_bool (e1.symm ξ)) hprev
    have hins : #(insert u prevSet : Set (ℕ → Bool)) < 𝔠 := by
      rw [insert_eq]
      refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt
        Cardinal.aleph0_le_continuum ?_ hprev)
      rw [Cardinal.mk_singleton]; exact one_lt_aleph0.trans Cardinal.aleph0_lt_continuum
    obtain ⟨v, hv_fol, hv_not⟩ :=
      exists_play_outside_small (card_followsTwo_bool (e2.symm ξ)) hins
    exact ⟨(u, v), hu_fol, hu_not, hv_fol, hv_not⟩
  let step : ∀ ξ : T, (∀ η : T, η < ξ → (ℕ → Bool) × (ℕ → Bool)) → (ℕ → Bool) × (ℕ → Bool) :=
    fun ξ prev ↦ (hstep_ex ξ prev).choose
  let pairs : T → (ℕ → Bool) × (ℕ → Bool) := WellFoundedLT.fix step
  have hpairs_spec (ξ : T) :
      let prevSet : Set (ℕ → Bool) :=
        range (fun η : {η : T // η < ξ} ↦ (pairs η.val).1) ∪
          range (fun η : {η : T // η < ξ} ↦ (pairs η.val).2)
      FollowsOne (e1.symm ξ) (pairs ξ).1 ∧ (pairs ξ).1 ∉ prevSet ∧
      FollowsTwo (e2.symm ξ) (pairs ξ).2 ∧ (pairs ξ).2 ∉ insert (pairs ξ).1 prevSet := by
    dsimp only; rw [show pairs ξ = step ξ (fun η _ ↦ pairs η) from WellFoundedLT.fix_eq step ξ]
    exact (hstep_ex ξ (fun η _ ↦ pairs η)).choose_spec
  have hu_not (ξ : T) : (pairs ξ).1 ∉ range (fun ζ : T ↦ (pairs ζ).2) := by
    rintro ⟨ζ, hζ⟩; rcases lt_trichotomy ξ ζ with hlt | rfl | hgt
    · exact (hpairs_spec ζ).2.2.2 (Or.inr (Or.inl ⟨⟨ξ, hlt⟩, hζ.symm⟩))
    · exact (hpairs_spec ξ).2.2.2 (Or.inl hζ)
    · exact (hpairs_spec ξ).2.1 (Or.inr ⟨⟨ζ, hgt⟩, hζ⟩)
  refine ⟨range (fun ξ : T ↦ (pairs ξ).2), ?_⟩
  rintro (⟨σ, hσ⟩ | ⟨τ, hτ⟩)
  · obtain ⟨ξ, rfl⟩ := e1.symm.surjective σ; exact hu_not ξ (hσ (hpairs_spec ξ).1)
  · obtain ⟨ξ, rfl⟩ := e2.symm.surjective τ; exact hτ (hpairs_spec ξ).2.2.1 ⟨ξ, rfl⟩

/-- Over every `[Nontrivial A]`, there exists `X ⊆ (ℕ → A)` that is not determined. -/
theorem exists_not_isDetermined_of_nontrivial {A : Type*} [Nontrivial A] :
    ∃ X : Set (ℕ → A), ¬ IsDetermined X := by
  by_contra hall; push Not at hall
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  obtain ⟨X, hX⟩ := exists_not_isDetermined_bool
  have hf : Injective (fun b : Bool ↦ if b then a₁ else a₀) := by
    rintro (_ | _) (_ | _) h
    · rfl
    · exact False.elim (hne h)
    · exact False.elim (hne h.symm)
    · rfl
  exact hX (forall_isDetermined_of_injective hf hall X)

/-- **ZFC Characterization**: `(∀ X : Set (ℕ → A), IsDetermined X) ↔ Subsingleton A`. -/
theorem forall_isDetermined_iff_subsingleton {A : Type*} :
    (∀ X : Set (ℕ → A), IsDetermined X) ↔ Subsingleton A := by
  refine ⟨fun hall ↦ ?_, fun hsub X ↦ @isDetermined_of_subsingleton A hsub X⟩
  by_contra hns; have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hns
  obtain ⟨X, hX⟩ := exists_not_isDetermined_of_nontrivial (A := A); exact hX (hall X)

end ZFCUndetermined

section Witnesses

/-- Explicit open game on `ℕ → Bool` (`wordCylinder [true]`) won by Player I. -/
theorem exists_open_isWinningOne_bool :
    ∃ U : Set (ℕ → Bool), IsOpen U ∧ U.Nonempty ∧ U ≠ Set.univ ∧
      ∃ σ : PlayerOneStrategy Bool, IsWinningOne U σ := by
  refine ⟨wordCylinder [true], isOpen_wordCylinder [true],
    ⟨prependWord [true] (fun _ ↦ false), prependWord_mem_wordCylinder [true] _⟩, ?_,
    fun _ ↦ true, fun x hx ↦ mem_wordCylinder_iff.mpr fun i hi ↦ ?_⟩
  · intro huniv
    have h0 := mem_wordCylinder_iff.mp (huniv ▸ mem_univ (fun _ : ℕ ↦ false)) 0 (by simp)
    simp at h0
  · obtain rfl : i = 0 := by simpa using hi
    simpa using hx 0

/-- Explicit closed game on `ℕ → ℕ` (`{x | x 1 = x 0}`) won by Player II. -/
theorem exists_closed_isWinningTwo_nat :
    ∃ F : Set (ℕ → ℕ), IsClosed F ∧ F.Nonempty ∧ F ≠ Set.univ ∧
      ∃ τ : PlayerTwoStrategy ℕ, IsWinningTwo F τ := by
  let F : Set (ℕ → ℕ) := {x : ℕ → ℕ | x 1 = x 0}
  refine ⟨F, isClosed_eq (continuous_apply 1) (continuous_apply 0), ⟨fun _ ↦ 0, rfl⟩, ?_,
    fun s ↦ (s.val.head (by rintro h; rcases s.property with ⟨k, hk⟩; simp [h] at hk)) + 1,
    fun x hx hxF ↦ ?_⟩
  · intro huniv; have hmem : (fun n : ℕ ↦ n) ∈ F := huniv ▸ mem_univ _; simp [F] at hmem
  · have hx1 : x 1 = (seqPrefix x 1).head (by simp) + 1 := hx 0
    have hhead : (seqPrefix x 1).head (by simp) = x 0 := by simp
    have heq : x 1 = x 0 := hxF; omega

end Witnesses

end Descriptive
