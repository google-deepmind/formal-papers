module

public import PaperLib.Logic.ProofTheory.AbstractRewriting
public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Relation

/-!
# Abstract Rewriting: Reduction Powers, Normalization, Commutation, and Postponement

Extends `PaperLib.Logic.ProofTheory.Rewriting` in `namespace Relation` on universe-polymorphic
carriers using standard Lean axioms: exact-length reduction powers (`RelPow`), proof-relevant
reduction sequences (`ReductionSeq`, `LabeledSeq`), pointwise weak/strong normalization
(`IsWeaklyNormalizing`, `IsStronglyNormalizing`), determinism and the Dal Lago–Martini diamond
property (`IsDeterministic`, `IsDiamond`), commutation and the Hindley–Rosen lemma (`Commutes`,
`StronglyCommutes`, `StrictlyStronglyCommutes`, `hindley_rosen`), quantitative and
reflexive-transitive postponement, and postponement modulo a strong bisimulation
(`IsStrongBisimulation`).

## Main declarations

* `Relation.RelPow`, `Relation.reflTransGen_iff_exists_relPow`,
  `Relation.transGen_iff_exists_relPow`, `Relation.RelPow.eq_of_isNormalForm`
* `Relation.ReductionSeq`, `Relation.relPow_iff_nonempty_reductionSeq`, `Relation.LabeledSeq`,
  `Relation.LabeledSeq.countLabel`, `Relation.LabeledSeq.countLabel_add_countLabel_not`
* `Relation.IsWeaklyNormalizing`, `Relation.IsStronglyNormalizing`,
  `Relation.isTerminating_iff_forall_isStronglyNormalizing`, `Relation.isTerminating_of_measure`,
  `Relation.isStronglyNormalizing_of_bounded_steps`,
  `Relation.isStronglyNormalizing_iff_no_infinite_seq`
* `Relation.IsDeterministic`, `Relation.IsDiamond`, `Relation.IsDiamond.strip_relPow`,
  `Relation.IsDiamond.isConfluent`, `Relation.IsDiamond.length_eq_of_isNormalForm`,
  `Relation.IsDiamond.isWeaklyNormalizing_iff_isStronglyNormalizing`
* `Relation.Commutes`, `Relation.StronglyCommutes`, `Relation.StrictlyStronglyCommutes`,
  `Relation.StronglyCommutes.commutes`, `Relation.commutes_union_left`, `Relation.hindley_rosen`
* `Relation.linear_postponement_relPow`, `Relation.strong_postponement_relPow`,
  `Relation.postponement_reflTransGen`
* `Relation.IsStrongBisimulation`, `Relation.IsStrongBisimulation.postpone_relPow`
-/

public section

namespace Relation

universe u v

/-! ### Exact-length reduction powers -/

section RelPow
variable {α : Type u} {r r₁ r₂ : α → α → Prop}
/-- Exact `n`-step reduction relation: `a` reduces to `b` in `n` steps of `r`. -/
inductive RelPow (r : α → α → Prop) : ℕ → α → α → Prop
  /-- Zero reduction steps relate every element to itself. -/
  | zero (a : α) : RelPow r 0 a a
  /-- Prepending `r a b` to an `n`-step reduction yields an `(n + 1)`-step reduction. -/
  | succ {n : ℕ} {a b c : α} : r a b → RelPow r n b c → RelPow r (n + 1) a c

/-- Zero-step reduction is equality. -/
@[simp] theorem relPow_zero_iff {a b : α} : RelPow r 0 a b ↔ a = b :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ h ▸ .zero a⟩

/-- A single step `r a b` yields a one-step reduction `RelPow r 1 a b`. -/
theorem RelPow.single {a b : α} (h : r a b) : RelPow r 1 a b := .succ h (.zero b)

/-- One-step reduction is equivalent to `r`. -/
@[simp] theorem relPow_one_iff {a b : α} : RelPow r 1 a b ↔ r a b :=
  ⟨fun h ↦ by cases h with | succ hab hbc => cases hbc; exact hab, .single⟩

/-- Composing an `m`-step and an `n`-step reduction yields an `(m + n)`-step reduction. -/
theorem RelPow.trans {m n : ℕ} {a b c : α} (h₁ : RelPow r m a b) (h₂ : RelPow r n b c) :
    RelPow r (m + n) a c := by
  induction h₁ with
  | zero _ => simpa only [Nat.zero_add] using h₂
  | succ hab _ ih => rw [Nat.succ_add]; exact .succ hab (ih h₂)

/-- Appending a step `r b c` to an `n`-step reduction yields an `(n + 1)`-step reduction. -/
theorem RelPow.snoc {n : ℕ} {a b c : α} (h₁ : RelPow r n a b) (h₂ : r b c) :
    RelPow r (n + 1) a c := h₁.trans (.single h₂)

/-- Every exact-length reduction induces a reflexive-transitive reduction. -/
theorem RelPow.reflTransGen {n : ℕ} {a b : α} (h : RelPow r n a b) : ReflTransGen r a b := by
  induction h with | zero _ => exact .refl | succ hab _ ih => exact .head hab ih

/-- Every positive-length reduction induces a transitive reduction. -/
theorem RelPow.transGen {n : ℕ} {a b : α} (h : RelPow r n a b) (hn : 0 < n) : TransGen r a b := by
  induction h with
  | zero _ => cases hn
  | succ hab hbc ih =>
    cases hbc with | zero _ => exact .single hab | succ _ _ => exact .head hab (ih (Nat.succ_pos _))

/-- Reflexive-transitive closure coincides with existence of an exact-length reduction. -/
theorem reflTransGen_iff_exists_relPow {a b : α} : ReflTransGen r a b ↔ ∃ n, RelPow r n a b := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.reflTransGen⟩
  induction h with
  | refl => exact ⟨0, .zero a⟩
  | tail _ hbc ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, hn.snoc hbc⟩

/-- Transitive closure coincides with existence of a positive-length reduction. -/
theorem transGen_iff_exists_relPow {a b : α} : TransGen r a b ↔ ∃ n, 0 < n ∧ RelPow r n a b := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hn, h⟩ ↦ h.transGen hn⟩
  induction h with
  | single hab => exact ⟨1, Nat.zero_lt_one, .single hab⟩
  | tail _ hbc ih => rcases ih with ⟨n, _, hpow⟩; exact ⟨n + 1, Nat.succ_pos n, hpow.snoc hbc⟩

/-- Monotonicity of `RelPow` under relation inclusion. -/
theorem RelPow.mono (h : ∀ a b, r₁ a b → r₂ a b) {n : ℕ} {a b : α} (hr : RelPow r₁ n a b) :
    RelPow r₂ n a b := by
  induction hr with | zero a => exact .zero a | succ hab _ ih => exact .succ (h _ _ hab) ih

/-- From a normal form, any exact-length reduction has length `0` and ends at the same element. -/
theorem RelPow.eq_of_isNormalForm {n : ℕ} {a b : α} (hna : IsNormalForm r a) (h : RelPow r n a b) :
    n = 0 ∧ a = b := by
  cases h with | zero _ => exact ⟨rfl, rfl⟩ | succ hab _ => exact False.elim (hna _ hab)

end RelPow

/-! ### Reduction sequences and labeled reduction sequences -/

section ReductionSequences
variable {α : Type u} {L : Type v} {r : α → α → Prop} {step : L → α → α → Prop}
/-- Proof-relevant finite reduction sequence from `a` to `b` along `r`. -/
inductive ReductionSeq (r : α → α → Prop) : α → α → Type u
  /-- Empty reduction sequence from `a` to itself. -/
  | nil (a : α) : ReductionSeq r a a
  /-- Prepending a step `r a b` to a reduction sequence from `b` to `c`. -/
  | cons {a b c : α} : r a b → ReductionSeq r b c → ReductionSeq r a c

/-- Number of reduction steps in a `ReductionSeq`. -/
def ReductionSeq.length : {a b : α} → ReductionSeq r a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ d => d.length + 1

/-- The empty reduction sequence has length `0`. -/
@[simp] theorem ReductionSeq.length_nil (a : α) : (ReductionSeq.nil (r := r) a).length = 0 := by rfl

/-- Prepending a step increments the length of a reduction sequence by `1`. -/
@[simp] theorem ReductionSeq.length_cons {a b c : α} (h : r a b) (d : ReductionSeq r b c) :
    (ReductionSeq.cons h d).length = d.length + 1 := by rfl

/-- Concatenation of two composable reduction sequences. -/
def ReductionSeq.append :
    {a b c : α} → ReductionSeq r a b → ReductionSeq r b c → ReductionSeq r a c
  | _, _, _, .nil _, d₂ => d₂
  | _, _, _, .cons h d₁, d₂ => .cons h (d₁.append d₂)

/-- Appending to an empty reduction sequence on the left is the identity. -/
@[simp] theorem ReductionSeq.append_nil {a b : α} (d : ReductionSeq r a b) :
    (ReductionSeq.nil a).append d = d := by rfl

/-- Appending distributes over `ReductionSeq.cons`. -/
@[simp] theorem ReductionSeq.append_cons {a b c e : α} (h : r a b) (d₁ : ReductionSeq r b c)
    (d₂ : ReductionSeq r c e) :
    (ReductionSeq.cons h d₁).append d₂ = .cons h (d₁.append d₂) := by rfl

/-- Concatenation of reduction sequences adds lengths. -/
@[simp] theorem ReductionSeq.length_append {a b c : α} (d₁ : ReductionSeq r a b)
    (d₂ : ReductionSeq r b c) : (d₁.append d₂).length = d₁.length + d₂.length := by
  induction d₁ with
  | nil _ => simp only [append_nil, length_nil, Nat.zero_add]
  | cons _ _ ih => simp only [append_cons, length_cons, ih]; omega

/-- Forgetting intermediate witnesses yields an exact-length reduction `RelPow r d.length a b`. -/
theorem ReductionSeq.toRelPow {a b : α} (d : ReductionSeq r a b) : RelPow r d.length a b := by
  induction d with | nil a => exact .zero a | cons h _ ih => exact .succ h ih

/-- Every reduction sequence induces a reflexive-transitive reduction. -/
theorem ReductionSeq.toReflTransGen {a b : α} (d : ReductionSeq r a b) : ReflTransGen r a b :=
  d.toRelPow.reflTransGen

/-- Exact-length reduction is equivalent to existence of a reduction sequence of length `n`. -/
theorem relPow_iff_nonempty_reductionSeq {n : ℕ} {a b : α} :
    RelPow r n a b ↔ ∃ d : ReductionSeq r a b, d.length = n := by
  refine ⟨fun h ↦ ?_, fun ⟨d, hd⟩ ↦ hd ▸ d.toRelPow⟩
  induction h with
  | zero a => exact ⟨.nil a, by rfl⟩
  | succ hab _ ih => rcases ih with ⟨d, rfl⟩; exact ⟨.cons hab d, by rfl⟩

/-- Proof-relevant finite reduction sequence whose steps carry labels in `L`. -/
inductive LabeledSeq (step : L → α → α → Prop) : α → α → Type (max u v)
  /-- Empty labeled reduction sequence from `a` to itself. -/
  | nil (a : α) : LabeledSeq step a a
  /-- Prepending a step with label `l` to a labeled reduction sequence. -/
  | cons {l : L} {a b c : α} : step l a b → LabeledSeq step b c → LabeledSeq step a c

/-- Number of steps in a labeled reduction sequence. -/
def LabeledSeq.length : {a b : α} → LabeledSeq step a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ d => d.length + 1

/-- The empty labeled reduction sequence has length `0`. -/
@[simp] theorem LabeledSeq.length_nil (a : α) :
    (LabeledSeq.nil (step := step) a).length = 0 := by rfl

/-- Prepending a labeled step increments the length by `1`. -/
@[simp] theorem LabeledSeq.length_cons {l : L} {a b c : α} (h : step l a b)
    (d : LabeledSeq step b c) : (LabeledSeq.cons h d).length = d.length + 1 := by rfl

/-- Concatenation of two composable labeled reduction sequences. -/
def LabeledSeq.append :
    {a b c : α} → LabeledSeq step a b → LabeledSeq step b c → LabeledSeq step a c
  | _, _, _, .nil _, d₂ => d₂
  | _, _, _, .cons h d₁, d₂ => .cons h (d₁.append d₂)

/-- Appending to an empty labeled sequence on the left is the identity. -/
@[simp] theorem LabeledSeq.append_nil {a b : α} (d : LabeledSeq step a b) :
    (LabeledSeq.nil a).append d = d := by rfl

/-- Appending distributes over `LabeledSeq.cons`. -/
@[simp] theorem LabeledSeq.append_cons {l : L} {a b c e : α} (h : step l a b)
    (d₁ : LabeledSeq step b c) (d₂ : LabeledSeq step c e) :
    (LabeledSeq.cons h d₁).append d₂ = .cons h (d₁.append d₂) := by rfl

/-- Concatenation of labeled reduction sequences adds lengths. -/
@[simp] theorem LabeledSeq.length_append {a b c : α} (d₁ : LabeledSeq step a b)
    (d₂ : LabeledSeq step b c) : (d₁.append d₂).length = d₁.length + d₂.length := by
  induction d₁ with
  | nil _ => simp only [append_nil, length_nil, Nat.zero_add]
  | cons _ _ ih => simp only [append_cons, length_cons, ih]; omega

/-- Number of steps in a labeled reduction sequence whose label satisfies `P`. -/
def LabeledSeq.countLabel (P : L → Prop) [DecidablePred P] :
    {a b : α} → LabeledSeq step a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (l := l) _ d => (if P l then 1 else 0) + d.countLabel P

/-- The empty labeled sequence has `0` steps satisfying any predicate `P`. -/
@[simp] theorem LabeledSeq.countLabel_nil (P : L → Prop) [DecidablePred P] (a : α) :
    (LabeledSeq.nil (step := step) a).countLabel P = 0 := by rfl

/-- Counting steps satisfying `P` across `LabeledSeq.cons`. -/
@[simp] theorem LabeledSeq.countLabel_cons (P : L → Prop) [DecidablePred P] {l : L} {a b c : α}
    (h : step l a b) (d : LabeledSeq step b c) :
    (LabeledSeq.cons h d).countLabel P = (if P l then 1 else 0) + d.countLabel P := by rfl

/-- Label counts add under concatenation of labeled reduction sequences. -/
@[simp] theorem LabeledSeq.countLabel_append (P : L → Prop) [DecidablePred P] {a b c : α}
    (d₁ : LabeledSeq step a b) (d₂ : LabeledSeq step b c) :
    (d₁.append d₂).countLabel P = d₁.countLabel P + d₂.countLabel P := by
  induction d₁ with
  | nil _ => simp only [append_nil, countLabel_nil, Nat.zero_add]
  | cons _ _ ih => simp only [append_cons, countLabel_cons, ih, Nat.add_assoc]

/-- Partitioning steps by a decidable predicate `P` and its negation recovers total length. -/
theorem LabeledSeq.countLabel_add_countLabel_not (P : L → Prop) [DecidablePred P] {a b : α}
    (d : LabeledSeq step a b) : d.countLabel P + d.countLabel (fun l ↦ ¬ P l) = d.length := by
  induction d with
  | nil _ => simp only [countLabel_nil, length_nil]
  | @cons l _ _ _ _ _ ih =>
    simp only [countLabel_cons, length_cons]
    by_cases h : P l <;> simp only [h, ↓reduceIte, not_true_eq_false, not_false_eq_true] <;> omega

/-- Forgetting labels yields an exact-length reduction in `fun x y ↦ ∃ l, step l x y`. -/
theorem LabeledSeq.toRelPow {a b : α} (d : LabeledSeq step a b) :
    RelPow (fun x y ↦ ∃ l, step l x y) d.length a b := by
  induction d with | nil a => exact .zero a | @cons l _ _ _ h _ ih => exact .succ ⟨l, h⟩ ih

/-- Forgetting labels yields a reflexive-transitive reduction. -/
theorem LabeledSeq.toReflTransGen {a b : α} (d : LabeledSeq step a b) :
    ReflTransGen (fun x y ↦ ∃ l, step l x y) a b := d.toRelPow.reflTransGen

end ReductionSequences

/-! ### Weak and strong normalization -/

section Normalization
variable {α : Type u} {r r₁ r₂ : α → α → Prop}
/-- An element `a` is strongly normalizing under `r` if `Acc (fun y x ↦ r x y) a`. -/
def IsStronglyNormalizing (r : α → α → Prop) (a : α) : Prop := Acc (fun y x ↦ r x y) a

/-- Definitional expansion of `Relation.IsStronglyNormalizing`. -/
theorem isStronglyNormalizing_def (r : α → α → Prop) (a : α) :
    IsStronglyNormalizing r a = Acc (fun y x ↦ r x y) a := by rfl

/-- Characterization of `Relation.IsStronglyNormalizing`. -/
@[simp, grind =] theorem isStronglyNormalizing_iff {a : α} :
    IsStronglyNormalizing r a ↔ Acc (fun y x ↦ r x y) a := Iff.rfl

/-- An element is strongly normalizing iff every one-step reduct is strongly normalizing. -/
theorem isStronglyNormalizing_iff_forall_step {a : α} :
    IsStronglyNormalizing r a ↔ ∀ b, r a b → IsStronglyNormalizing r b :=
  ⟨fun h _ hab ↦ h.inv hab, fun h ↦ Acc.intro a h⟩

/-- Strong normalization is preserved by single-step reduction. -/
theorem IsStronglyNormalizing.step {a b : α} (ha : IsStronglyNormalizing r a) (hab : r a b) :
    IsStronglyNormalizing r b := ha.inv hab

/-- Strong normalization is preserved by multi-step reduction. -/
theorem IsStronglyNormalizing.reflTransGen {a b : α} (ha : IsStronglyNormalizing r a)
    (hab : ReflTransGen r a b) : IsStronglyNormalizing r b := by
  induction hab with | refl => exact ha | tail _ hbc ih => exact ih.step hbc

/-- Every strongly normalizing element is weakly normalizing. -/
theorem IsStronglyNormalizing.isWeaklyNormalizing {a : α} (ha : IsStronglyNormalizing r a) :
    IsWeaklyNormalizing r a := by
  classical
  induction ha with
  | intro x _ ih =>
    by_cases hred : IsReducible r x
    · rw [isWeaklyNormalizing_iff]
      rcases hred with ⟨y, hxy⟩; rcases isWeaklyNormalizing_iff.mp (ih y hxy) with ⟨b, hyb, hnb⟩
      exact ⟨b, .head hxy hyb, hnb⟩
    · exact isWeaklyNormalizing_iff.mpr
        ⟨x, .refl, (isNormalForm_iff_not_isReducible r x).mpr hred⟩

/-- Global termination is equivalent to every element being strongly normalizing. -/
theorem isTerminating_iff_forall_isStronglyNormalizing :
    IsTerminating r ↔ ∀ a, IsStronglyNormalizing r a := ⟨fun h a ↦ h.apply a, WellFounded.intro⟩

/-- Every normal form is strongly normalizing. -/
theorem isStronglyNormalizing_of_isNormalForm {a : α} (h : IsNormalForm r a) :
    IsStronglyNormalizing r a := Acc.intro a fun b hab ↦ False.elim (h b hab)

/-- A natural-number measure strictly decreasing along `r` implies termination. -/
theorem isTerminating_of_measure (f : α → ℕ) (h : ∀ a b, r a b → f b < f a) : IsTerminating r :=
  Subrelation.wf (fun {_ _} hab ↦ h _ _ hab) (InvImage.wf f wellFounded_lt)

/-- Bounded reduction length from `a` implies strong normalization of `a`. -/
theorem isStronglyNormalizing_of_bounded_steps {a : α}
    (h : ∃ N, ∀ n b, RelPow r n a b → n ≤ N) : IsStronglyNormalizing r a := by
  rcases h with ⟨N, hN⟩
  induction N generalizing a with
  | zero => exact Acc.intro a fun b hab ↦ absurd (hN 1 b (.single hab)) (by omega)
  | succ N ih =>
    exact Acc.intro a fun b hab ↦ ih fun n c hbc ↦ by have := hN (n + 1) c (.succ hab hbc); omega

/-- Strong normalization of `a` is equivalent to absence of an infinite reduction sequence. -/
theorem isStronglyNormalizing_iff_no_infinite_seq {a : α} :
    IsStronglyNormalizing r a ↔ ¬ ∃ f : ℕ → α, f 0 = a ∧ ∀ n, r (f n) (f (n + 1)) := by
  classical
  refine ⟨fun ha ⟨f, hf0, hstep⟩ ↦ ?_, fun hno ↦ ?_⟩
  · have haux : ∀ x, Acc (fun y x ↦ r x y) x → ∀ n, f n = x → False := by
      intro x hx; induction hx with
      | intro x _ ih => intro n hfn; exact ih (f (n + 1)) (hfn ▸ hstep n) (n + 1) rfl
    exact haux a ha 0 hf0
  · by_contra hnot
    have hex : ∀ x : {x : α // ¬ Acc (fun y x ↦ r x y) x},
        ∃ y : {x : α // ¬ Acc (fun y x ↦ r x y) x}, r x.val y.val := by
      rintro ⟨x, hx⟩; by_contra h; push Not at h
      exact hx (Acc.intro x fun y hxy ↦ by by_contra hy; exact h ⟨y, hy⟩ hxy)
    let g : ℕ → {x : α // ¬ Acc (fun y x ↦ r x y) x} :=
      Nat.rec ⟨a, hnot⟩ fun _ x ↦ (hex x).choose
    exact hno ⟨fun n ↦ (g n).val, rfl, fun n ↦ (hex (g n)).choose_spec⟩

/-- Strong normalization is inherited by subrelations. -/
theorem IsStronglyNormalizing.mono (h : ∀ a b, r₁ a b → r₂ a b) {a : α}
    (ha : IsStronglyNormalizing r₂ a) : IsStronglyNormalizing r₁ a :=
  Subrelation.accessible (fun hab ↦ h _ _ hab) ha

end Normalization

/-! ### Determinism and the Dal Lago–Martini diamond property -/

section Diamond
variable {α : Type u} {r : α → α → Prop}
/-- A reduction relation `r` has the Dal Lago–Martini diamond property if any two distinct
one-step reducts of a common element rejoin in one step. -/
def IsDiamond (r : α → α → Prop) : Prop :=
  ∀ a b₁ b₂, r a b₁ → r a b₂ → b₁ = b₂ ∨ ∃ c, r b₁ c ∧ r b₂ c

/-- Definitional expansion of `Relation.IsDiamond`. -/
theorem isDiamond_def (r : α → α → Prop) :
    IsDiamond r = ∀ a b₁ b₂, r a b₁ → r a b₂ → b₁ = b₂ ∨ ∃ c, r b₁ c ∧ r b₂ c := by rfl

/-- Characterization of `Relation.IsDiamond`. -/
@[simp, grind =] theorem isDiamond_iff :
    IsDiamond r ↔ ∀ a b₁ b₂, r a b₁ → r a b₂ → b₁ = b₂ ∨ ∃ c, r b₁ c ∧ r b₂ c := Iff.rfl

/-- Every deterministic reduction relation has the diamond property. -/
theorem IsDeterministic.isDiamond (h : IsDeterministic r) : IsDiamond r :=
  fun a b₁ b₂ h₁ h₂ ↦ Or.inl (isDeterministic_iff.mp h a b₁ b₂ h₁ h₂)

/-- Strip lemma for `IsDiamond` on exact-length reductions. -/
theorem IsDiamond.strip_relPow (hd : IsDiamond r) {n : ℕ} {a b c : α} (hab : r a b)
    (hac : RelPow r n a c) :
    ∃ d, (RelPow r n b d ∧ r c d) ∨ (0 < n ∧ RelPow r (n - 1) b d ∧ c = d) := by
  induction hac generalizing b with
  | zero a => exact ⟨b, Or.inl ⟨.zero b, hab⟩⟩
  | @succ m _ _ c' haa₁ ha₁c ih =>
    rcases hd _ _ _ hab haa₁ with rfl | ⟨e, hbe, ha₁e⟩
    · exact ⟨c', Or.inr ⟨Nat.succ_pos m, ha₁c, rfl⟩⟩
    · rcases ih ha₁e with ⟨d, ⟨hed, hcd⟩ | ⟨hm, hed, rfl⟩⟩
      · exact ⟨d, Or.inl ⟨.succ hbe hed, hcd⟩⟩
      · refine ⟨c', Or.inr ⟨Nat.succ_pos m, ?_, rfl⟩⟩
        have hstep : RelPow r (m - 1 + 1) b c' := .succ hbe hed
        rwa [Nat.sub_add_cancel hm] at hstep

/-- Every diamond relation is semi-confluent. -/
theorem IsDiamond.isSemiConfluent (hd : IsDiamond r) : IsSemiConfluent r := by
  intro a b c hab hac
  rcases reflTransGen_iff_exists_relPow.mp hac with ⟨n, hpow⟩
  rcases hd.strip_relPow hab hpow with ⟨d, ⟨hbd, hcd⟩ | ⟨_, hbd, rfl⟩⟩
  · exact ⟨d, hbd.reflTransGen, .single hcd⟩
  · exact ⟨c, hbd.reflTransGen, .refl⟩

/-- Every diamond relation is confluent. -/
theorem IsDiamond.isConfluent (hd : IsDiamond r) : IsConfluent r := strip_lemma hd.isSemiConfluent

/-- Under `IsDiamond`, any step `r a b` from an element reducing in `n` steps to a normal form `c`
yields a reduction of length `n - 1` from `b` to `c` with `0 < n`. -/
theorem IsDiamond.relPow_pred_of_step_of_isNormalForm (hd : IsDiamond r) {n : ℕ} {a b c : α}
    (hab : r a b) (hac : RelPow r n a c) (hnc : IsNormalForm r c) :
    0 < n ∧ RelPow r (n - 1) b c := by
  rcases hd.strip_relPow hab hac with ⟨d, ⟨_, hcd⟩ | ⟨hn, hbd, rfl⟩⟩
  · exact False.elim (hnc d hcd)
  · exact ⟨hn, hbd⟩

/-- **Length invariance under `IsDiamond`**: reductions to a normal form have equal length. -/
theorem IsDiamond.length_eq_of_isNormalForm (hd : IsDiamond r) {m n : ℕ} {a b : α}
    (hm : RelPow r m a b) (hn : RelPow r n a b) (hnb : IsNormalForm r b) : m = n := by
  induction hm generalizing n with
  | zero _ => exact (hn.eq_of_isNormalForm hnb).1.symm
  | succ hab _ ih =>
    rcases hd.relPow_pred_of_step_of_isNormalForm hab hn hnb with ⟨hpos, hpred⟩
    have := ih hpred hnb; omega

/-- Under `IsDiamond`, an element reducing in `n` steps to a normal form is strongly normalizing. -/
theorem IsDiamond.isStronglyNormalizing_of_relPow_isNormalForm (hd : IsDiamond r) {n : ℕ} {a b : α}
    (h : RelPow r n a b) (hnb : IsNormalForm r b) : IsStronglyNormalizing r a := by
  induction n generalizing a with
  | zero => rcases relPow_zero_iff.mp h with rfl; exact isStronglyNormalizing_of_isNormalForm hnb
  | succ n ih =>
    exact Acc.intro a fun x hax ↦ ih (hd.relPow_pred_of_step_of_isNormalForm hax h hnb).2

/-- **Uniform normalization under `IsDiamond`**: weak and strong normalization coincide. -/
theorem IsDiamond.isWeaklyNormalizing_iff_isStronglyNormalizing (hd : IsDiamond r) {a : α} :
    IsWeaklyNormalizing r a ↔ IsStronglyNormalizing r a := by
  refine ⟨fun hwn ↦ ?_, IsStronglyNormalizing.isWeaklyNormalizing⟩
  rcases isWeaklyNormalizing_iff.mp hwn with ⟨b, hab, hnb⟩
  rcases reflTransGen_iff_exists_relPow.mp hab with ⟨n, hpow⟩
  exact hd.isStronglyNormalizing_of_relPow_isNormalForm hpow hnb

end Diamond

/-! ### Commutation, Hindley's strong commutation, and the Hindley–Rosen lemma -/

section Commutation
variable {α : Type u} {r r₁ r₂ r₃ : α → α → Prop}
/-- Two relations `r₁`, `r₂` commute if `r₁* a b` and `r₂* a c` join via `r₂* b d` and `r₁* c d`. -/
def Commutes (r₁ r₂ : α → α → Prop) : Prop :=
  ∀ a b c, ReflTransGen r₁ a b → ReflTransGen r₂ a c →
    ∃ d, ReflTransGen r₂ b d ∧ ReflTransGen r₁ c d

/-- Definitional expansion of `Relation.Commutes`. -/
theorem commutes_def (r₁ r₂ : α → α → Prop) :
    Commutes r₁ r₂ = ∀ a b c, ReflTransGen r₁ a b → ReflTransGen r₂ a c →
      ∃ d, ReflTransGen r₂ b d ∧ ReflTransGen r₁ c d := by rfl

/-- Characterization of `Relation.Commutes`. -/
@[simp, grind =] theorem commutes_iff :
    Commutes r₁ r₂ ↔ ∀ a b c, ReflTransGen r₁ a b → ReflTransGen r₂ a c →
      ∃ d, ReflTransGen r₂ b d ∧ ReflTransGen r₁ c d := Iff.rfl

/-- Commutation is symmetric. -/
theorem Commutes.symm (h : Commutes r₁ r₂) : Commutes r₂ r₁ :=
  fun a b c hab hac ↦ let ⟨d, hcd, hbd⟩ := h a c b hac hab; ⟨d, hbd, hcd⟩

/-- A relation commutes with itself iff it is confluent. -/
theorem commutes_self_iff_isConfluent : Commutes r r ↔ IsConfluent r := Iff.rfl

/-- `r₁` strongly commutes with `r₂` (Hindley) if `r₁ a b₁` and `r₂ a b₂` join via `r₂*` and
`r₁?`. -/
def StronglyCommutes (r₁ r₂ : α → α → Prop) : Prop :=
  ∀ a b₁ b₂, r₁ a b₁ → r₂ a b₂ → ∃ c, ReflTransGen r₂ b₁ c ∧ ReflGen r₁ b₂ c

/-- Definitional expansion of `Relation.StronglyCommutes`. -/
theorem stronglyCommutes_def (r₁ r₂ : α → α → Prop) :
    StronglyCommutes r₁ r₂ =
      ∀ a b₁ b₂, r₁ a b₁ → r₂ a b₂ → ∃ c, ReflTransGen r₂ b₁ c ∧ ReflGen r₁ b₂ c := by rfl

/-- Characterization of `Relation.StronglyCommutes`. -/
@[simp, grind =] theorem stronglyCommutes_iff :
    StronglyCommutes r₁ r₂ ↔
      ∀ a b₁ b₂, r₁ a b₁ → r₂ a b₂ → ∃ c, ReflTransGen r₂ b₁ c ∧ ReflGen r₁ b₂ c := Iff.rfl

/-- `r₁` strictly strongly commutes with `r₂` if `r₁ a b₁` and `r₂ a b₂` join via `r₂⁺` and `r₁`. -/
def StrictlyStronglyCommutes (r₁ r₂ : α → α → Prop) : Prop :=
  ∀ a b₁ b₂, r₁ a b₁ → r₂ a b₂ → ∃ c, TransGen r₂ b₁ c ∧ r₁ b₂ c

/-- Definitional expansion of `Relation.StrictlyStronglyCommutes`. -/
theorem strictlyStronglyCommutes_def (r₁ r₂ : α → α → Prop) :
    StrictlyStronglyCommutes r₁ r₂ =
      ∀ a b₁ b₂, r₁ a b₁ → r₂ a b₂ → ∃ c, TransGen r₂ b₁ c ∧ r₁ b₂ c := by rfl

/-- Characterization of `Relation.StrictlyStronglyCommutes`. -/
@[simp, grind =] theorem strictlyStronglyCommutes_iff :
    StrictlyStronglyCommutes r₁ r₂ ↔
      ∀ a b₁ b₂, r₁ a b₁ → r₂ a b₂ → ∃ c, TransGen r₂ b₁ c ∧ r₁ b₂ c := Iff.rfl

/-- Strict strong commutation implies strong commutation. -/
theorem StrictlyStronglyCommutes.stronglyCommutes (h : StrictlyStronglyCommutes r₁ r₂) :
    StronglyCommutes r₁ r₂ :=
  fun a b₁ b₂ h₁ h₂ ↦ let ⟨c, hc₂, hc₁⟩ := h a b₁ b₂ h₁ h₂; ⟨c, hc₂.to_reflTransGen, .single hc₁⟩

private theorem stronglyCommutes_strip (h : StronglyCommutes r₁ r₂) {a b c : α} (hab : r₁ a b)
    (hac : ReflTransGen r₂ a c) : ∃ d, ReflTransGen r₂ b d ∧ ReflGen r₁ c d := by
  induction hac with
  | refl => exact ⟨b, .refl, .single hab⟩
  | tail _ hcc' ih =>
    rcases ih with ⟨d, hbd, hcd⟩
    cases hcd with
    | refl => exact ⟨_, hbd.tail hcc', .refl⟩
    | single hcd' => rcases h _ _ _ hcd' hcc' with ⟨e, hde, hc'e⟩; exact ⟨e, hbd.trans hde, hc'e⟩

/-- **Hindley's Strong Commutation Lemma**: strong commutation implies commutation. -/
theorem StronglyCommutes.commutes (h : StronglyCommutes r₁ r₂) : Commutes r₁ r₂ := by
  intro a b c hab; induction hab generalizing c with
  | refl => exact fun hac ↦ ⟨c, hac, .refl⟩
  | tail _ hbb' ih =>
    intro hac; rcases ih c hac with ⟨d, hbd, hcd⟩
    rcases stronglyCommutes_strip h hbb' hbd with ⟨e, hb'e, hde⟩
    exact ⟨e, hb'e, hcd.trans hde.to_reflTransGen⟩

/-- Strict strong commutation implies commutation. -/
theorem StrictlyStronglyCommutes.commutes (h : StrictlyStronglyCommutes r₁ r₂) : Commutes r₁ r₂ :=
  h.stronglyCommutes.commutes

/-- If `r₁` and `r₂` both commute with `r₃`, then `r₁ ∪ r₂` commutes with `r₃`. -/
theorem commutes_union_left (h₁ : Commutes r₁ r₃) (h₂ : Commutes r₂ r₃) :
    Commutes (fun a b ↦ r₁ a b ∨ r₂ a b) r₃ := by
  intro a b c hab; induction hab generalizing c with
  | refl => exact fun hac ↦ ⟨c, hac, .refl⟩
  | tail _ hbb' ih =>
    intro hac; rcases ih c hac with ⟨d, hbd, hcd⟩
    rcases hbb' with hstep | hstep
    · rcases h₁ _ _ _ (.single hstep) hbd with ⟨e, hb'e, hde⟩
      exact ⟨e, hb'e, hcd.trans (ReflTransGen.mono (fun _ _ ↦ Or.inl) _ _ hde)⟩
    · rcases h₂ _ _ _ (.single hstep) hbd with ⟨e, hb'e, hde⟩
      exact ⟨e, hb'e, hcd.trans (ReflTransGen.mono (fun _ _ ↦ Or.inr) _ _ hde)⟩

/-- If `r₁` commutes with both `r₂` and `r₃`, then `r₁` commutes with `r₂ ∪ r₃`. -/
theorem commutes_union_right (h₁ : Commutes r₁ r₂) (h₂ : Commutes r₁ r₃) :
    Commutes r₁ (fun a b ↦ r₂ a b ∨ r₃ a b) := (commutes_union_left h₁.symm h₂.symm).symm

/-- **Hindley–Rosen Lemma**: the union of two confluent commuting relations is confluent. -/
theorem hindley_rosen (h₁ : IsConfluent r₁) (h₂ : IsConfluent r₂) (h₁₂ : Commutes r₁ r₂) :
    IsConfluent (fun a b ↦ r₁ a b ∨ r₂ a b) :=
  commutes_self_iff_isConfluent.mp
    (commutes_union_right (commutes_union_left h₁ h₁₂.symm) (commutes_union_left h₁₂ h₂))

end Commutation

/-! ### Postponement -/

section Postponement
variable {α : Type u} {r₁ r₂ : α → α → Prop}
private theorem relPow_swap_linear (hpost : ∀ a b c, r₂ a b → r₁ b c → ∃ d, r₁ a d ∧ r₂ d c)
    {n : ℕ} {a b c : α} (hr₂ : r₂ a b) (hr₁ : RelPow r₁ n b c) :
    ∃ d, RelPow r₁ n a d ∧ r₂ d c := by
  induction hr₁ generalizing a with
  | zero _ => exact ⟨a, .zero a, hr₂⟩
  | succ hbx _ ih =>
    rcases hpost _ _ _ hr₂ hbx with ⟨u, hau, hux⟩
    rcases ih hux with ⟨d, hud, hdc⟩; exact ⟨d, .succ hau hud, hdc⟩

/-- **Linear postponement on labeled sequences**: local `r₂ · r₁ ⊆ r₁ · r₂` postpones any
`Bool`-labeled reduction while preserving exact `r₁`- and `r₂`-step counts. -/
theorem linear_postponement_relPow (hpost : ∀ a b c, r₂ a b → r₁ b c → ∃ d, r₁ a d ∧ r₂ d c)
    {a c : α} (d : LabeledSeq (fun b x y ↦ if b then r₁ x y else r₂ x y) a c) :
    ∃ b, RelPow r₁ (d.countLabel (· = true)) a b ∧ RelPow r₂ (d.countLabel (· = false)) b c := by
  induction d with
  | nil a => exact ⟨a, .zero a, .zero a⟩
  | @cons l _ _ _ hstep _ ih =>
    rcases ih with ⟨b, h₁, h₂⟩
    cases l
    · simp only [LabeledSeq.countLabel_cons, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rcases relPow_swap_linear hpost hstep h₁ with ⟨u, hau, hub⟩
      exact ⟨u, hau, Nat.add_comm 1 _ ▸ .succ hub h₂⟩
    · simp only [LabeledSeq.countLabel_cons, ↓reduceIte, Bool.true_eq_false, Nat.zero_add]
      exact ⟨b, Nat.add_comm 1 _ ▸ .succ hstep h₁, h₂⟩

private theorem relPow_r₂_swap_step_r₁
    (hpost : ∀ a b c, r₂ a b → r₁ b c → ∃ d, r₁ a d ∧ TransGen r₂ d c)
    {k : ℕ} {a b c : α} (hr₂ : RelPow r₂ k a b) (hr₁ : r₁ b c) :
    ∃ d h, k ≤ h ∧ r₁ a d ∧ RelPow r₂ h d c := by
  induction hr₂ with
  | zero _ => exact ⟨c, 0, le_rfl, hr₁, .zero c⟩
  | succ haa₁ _ ih =>
    rcases ih hr₁ with ⟨d, h', hk', ha₁d, hdc⟩
    rcases hpost _ _ _ haa₁ ha₁d with ⟨e, hae, hed⟩
    rcases transGen_iff_exists_relPow.mp hed with ⟨m, hm, hmed⟩
    exact ⟨e, m + h', by omega, hae, hmed.trans hdc⟩

private theorem relPow_r₂_swap_relPow_r₁
    (hpost : ∀ a b c, r₂ a b → r₁ b c → ∃ d, r₁ a d ∧ TransGen r₂ d c)
    {k n : ℕ} {a b c : α} (hr₂ : RelPow r₂ k a b) (hr₁ : RelPow r₁ n b c) :
    ∃ d h, k ≤ h ∧ RelPow r₁ n a d ∧ RelPow r₂ h d c := by
  induction hr₁ generalizing a k with
  | zero _ => exact ⟨a, k, le_rfl, .zero a, hr₂⟩
  | succ hbx _ ih =>
    rcases relPow_r₂_swap_step_r₁ hpost hr₂ hbx with ⟨u, h₁, hkh₁, hau, hux⟩
    rcases ih hux with ⟨d, h₂, hh₁h₂, hud, hdc⟩
    exact ⟨d, h₂, le_trans hkh₁ hh₁h₂, .succ hau hud, hdc⟩

/-- **Non-decreasing (strong) postponement on labeled sequences**: local `r₂ · r₁ ⊆ r₁ · r₂⁺`
postpones any `Bool`-labeled reduction preserving exact `r₁`-count and non-decreasing `r₂`-count. -/
theorem strong_postponement_relPow
    (hpost : ∀ a b c, r₂ a b → r₁ b c → ∃ d, r₁ a d ∧ TransGen r₂ d c)
    {a c : α} (d : LabeledSeq (fun b x y ↦ if b then r₁ x y else r₂ x y) a c) :
    ∃ b h, d.countLabel (· = false) ≤ h ∧
      RelPow r₁ (d.countLabel (· = true)) a b ∧ RelPow r₂ h b c := by
  induction d with
  | nil a => exact ⟨a, 0, le_rfl, .zero a, .zero a⟩
  | @cons l _ _ _ hstep _ ih =>
    rcases ih with ⟨b, h, hle, h₁, h₂⟩
    cases l
    · simp only [LabeledSeq.countLabel_cons, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rcases relPow_r₂_swap_relPow_r₁ hpost (.single hstep) h₁ with ⟨u, m, hm, hau, hub⟩
      exact ⟨u, m + h, by omega, hau, hub.trans h₂⟩
    · simp only [LabeledSeq.countLabel_cons, ↓reduceIte, Bool.true_eq_false, Nat.zero_add]
      exact ⟨b, h, hle, Nat.add_comm 1 _ ▸ .succ hstep h₁, h₂⟩

private theorem postpone_reflTransGen_step
    (hpost : ∀ a b c, r₂ a b → r₁ b c → ∃ d, r₁ a d ∧ ReflTransGen r₂ d c)
    {a b c : α} (hr₂ : ReflTransGen r₂ a b) (hr₁ : r₁ b c) :
    ∃ d, r₁ a d ∧ ReflTransGen r₂ d c := by
  induction hr₂ generalizing c with
  | refl => exact ⟨c, hr₁, .refl⟩
  | tail _ hstep ih =>
    rcases hpost _ _ _ hstep hr₁ with ⟨d, hd₁, hdc⟩
    rcases ih hd₁ with ⟨e, hae, hed⟩; exact ⟨e, hae, hed.trans hdc⟩

/-- **Reflexive-transitive postponement**: local `r₂ · r₁ ⊆ r₁ · r₂*` factors every
`(r₁ ∪ r₂)*`-reduction into `r₁* · r₂*`. -/
theorem postponement_reflTransGen
    (hpost : ∀ a b c, r₂ a b → r₁ b c → ∃ d, r₁ a d ∧ ReflTransGen r₂ d c)
    {a c : α} (h : ReflTransGen (fun x y ↦ r₁ x y ∨ r₂ x y) a c) :
    ∃ b, ReflTransGen r₁ a b ∧ ReflTransGen r₂ b c := by
  induction h with
  | refl => exact ⟨a, .refl, .refl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨b, h₁, h₂⟩
    rcases hstep with hr₁ | hr₂
    · rcases postpone_reflTransGen_step hpost h₂ hr₁ with ⟨d, hbd, hdc⟩; exact ⟨d, h₁.tail hbd, hdc⟩
    · exact ⟨b, h₁, h₂.tail hr₂⟩

end Postponement

/-! ### Strong bisimulation -/

section Bisimulation
variable {α : Type u} {s r : α → α → Prop}
/-- `s` is a strong bisimulation for `r` if `s`-related elements simulate each other's single
`r`-steps while preserving `s`. -/
def IsStrongBisimulation (s r : α → α → Prop) : Prop :=
  (∀ a b a', s a b → r a a' → ∃ b', r b b' ∧ s a' b') ∧
  (∀ a b b', s a b → r b b' → ∃ a', r a a' ∧ s a' b')

/-- Definitional expansion of `Relation.IsStrongBisimulation`. -/
theorem isStrongBisimulation_def (s r : α → α → Prop) :
    IsStrongBisimulation s r = ((∀ a b a', s a b → r a a' → ∃ b', r b b' ∧ s a' b') ∧
      (∀ a b b', s a b → r b b' → ∃ a', r a a' ∧ s a' b')) := by rfl

/-- Characterization of `Relation.IsStrongBisimulation`. -/
@[simp, grind =] theorem isStrongBisimulation_iff :
    IsStrongBisimulation s r ↔ (∀ a b a', s a b → r a a' → ∃ b', r b b' ∧ s a' b') ∧
      (∀ a b b', s a b → r b b' → ∃ a', r a a' ∧ s a' b') := Iff.rfl

/-- Right-to-left simulation of exact-length reductions by a strong bisimulation. -/
theorem IsStrongBisimulation.relPow_right (hbisim : IsStrongBisimulation s r) {k : ℕ} {a b b' : α}
    (hs : s a b) (h : RelPow r k b b') : ∃ a', RelPow r k a a' ∧ s a' b' := by
  induction h generalizing a with
  | zero _ => exact ⟨a, .zero a, hs⟩
  | succ hstep _ ih =>
    rcases hbisim.2 _ _ _ hs hstep with ⟨a₁, haa₁, hs₁⟩
    rcases ih hs₁ with ⟨a', ha₁a', hs'⟩; exact ⟨a', .succ haa₁ ha₁a', hs'⟩

/-- Left-to-right simulation of exact-length reductions by a strong bisimulation. -/
theorem IsStrongBisimulation.relPow_left (hbisim : IsStrongBisimulation s r) {k : ℕ} {a b a' : α}
    (hs : s a b) (h : RelPow r k a a') : ∃ b', RelPow r k b b' ∧ s a' b' := by
  induction h generalizing b with
  | zero _ => exact ⟨b, .zero b, hs⟩
  | succ hstep _ ih =>
    rcases hbisim.1 _ _ _ hs hstep with ⟨b₁, hbb₁, hs₁⟩
    rcases ih hs₁ with ⟨b', hb₁b', hs'⟩; exact ⟨b', .succ hbb₁ hb₁b', hs'⟩

/-- **Postponement modulo a strong bisimulation**: if `s` is reflexive, transitive, and a strong
bisimulation for `r`, every `k`-step reduction modulo `s` postpones to `RelPow r k` followed by
`s`. -/
theorem IsStrongBisimulation.postpone_relPow (hrefl : ∀ a, s a a)
    (htrans : ∀ a b c, s a b → s b c → s a c) (hbisim : IsStrongBisimulation s r) {k : ℕ}
    {a b : α} (h : RelPow (fun x y ↦ ∃ u v, s x u ∧ r u v ∧ s v y) k a b) :
    ∃ c, RelPow r k a c ∧ s c b := by
  induction h with
  | zero a => exact ⟨a, .zero a, hrefl a⟩
  | succ hstep _ ih =>
    rcases hstep with ⟨u, v, hsu, huv, hsv⟩; rcases ih with ⟨c₁, hb₁c₁, hc₁b⟩
    rcases hbisim.2 _ _ _ hsu huv with ⟨a', haa', ha'v⟩
    rcases hbisim.relPow_right (htrans _ _ _ ha'v hsv) hb₁c₁ with ⟨c, ha'c, hcc₁⟩
    exact ⟨c, .succ haa' ha'c, htrans _ _ _ hcc₁ hc₁b⟩

end Bisimulation

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses
/-- Positive witness on `Bool`: `true → false` is deterministic, diamond, and strongly normalizing
at `true`. -/
theorem exists_isDeterministic_and_isDiamond_bool :
    ∃ r : Bool → Bool → Prop,
      IsDeterministic r ∧ IsDiamond r ∧ RelPow r 1 true false ∧ IsStronglyNormalizing r true := by
  let r : Bool → Bool → Prop := fun x y ↦ x = true ∧ y = false
  have hdet : IsDeterministic r :=
    isDeterministic_iff.mpr fun _ _ _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ h₁.trans h₂.symm
  have hnf : IsNormalForm r false := fun _ ⟨h, _⟩ ↦ Bool.noConfusion h
  have hpow : RelPow r 1 true false := .single ⟨rfl, rfl⟩
  exact ⟨r, hdet, hdet.isDiamond, hpow,
    hdet.isDiamond.isStronglyNormalizing_of_relPow_isNormalForm hpow hnf⟩

/-- Sharpness witness on `Bool`: `true → true, true → false` is weakly but not strongly
normalizing at `true`. -/
theorem exists_isWeaklyNormalizing_and_not_isStronglyNormalizing_bool :
    ∃ r : Bool → Bool → Prop, IsWeaklyNormalizing r true ∧ ¬ IsStronglyNormalizing r true := by
  let r : Bool → Bool → Prop := fun x _ ↦ x = true
  refine ⟨r, isWeaklyNormalizing_iff.mpr ⟨false, .single rfl, fun _ h ↦ Bool.noConfusion h⟩,
    fun hsn ↦ ?_⟩
  exact (isStronglyNormalizing_iff_no_infinite_seq.mp hsn) ⟨fun _ ↦ true, rfl, fun _ ↦ rfl⟩

/-- Negative sharpness witness on `Fin 3`: strict order `<` is confluent yet fails `IsDiamond`. -/
theorem exists_isConfluent_and_not_isDiamond_fin3 :
    ∃ r : Fin 3 → Fin 3 → Prop, IsConfluent r ∧ ¬ IsDiamond r := by
  let r : Fin 3 → Fin 3 → Prop := fun x y ↦ x.val < y.val
  have hto2 : ∀ x : Fin 3, ReflTransGen r x 2 := fun x ↦ by
    match x with
    | ⟨0, _⟩ => exact .single (by change 0 < 2; omega)
    | ⟨1, _⟩ => exact .single (by change 1 < 2; omega)
    | ⟨2, _⟩ => exact .refl
  refine ⟨r, fun _ b c _ _ ↦ ⟨2, hto2 b, hto2 c⟩, fun hd ↦ ?_⟩
  rcases hd 0 1 2 (by change 0 < 1; omega) (by change 0 < 2; omega) with h | ⟨c, _, h2c⟩
  · exact absurd h (by decide)
  · have : c.val < 3 := c.isLt; change 2 < c.val at h2c; omega

/-- Positive witness on `Bool`: `x ≠ y` strictly strongly commutes with itself and admits `Eq` as
a strong bisimulation. -/
theorem exists_strictlyStronglyCommutes_and_bisimulation_bool :
    ∃ (r₁ r₂ s : Bool → Bool → Prop),
      (∃ a b, r₁ a b) ∧ StrictlyStronglyCommutes r₁ r₂ ∧ IsStrongBisimulation s r₁ := by
  let r : Bool → Bool → Prop := fun x y ↦ x ≠ y
  exact ⟨r, r, Eq, ⟨true, false, by decide⟩, fun a _ _ h₁ h₂ ↦ ⟨a, .single h₁.symm, h₂.symm⟩,
    ⟨fun _ _ a' h hr ↦ ⟨a', h ▸ hr, rfl⟩, fun _ _ b' h hr ↦ ⟨b', h.symm ▸ hr, rfl⟩⟩⟩

end Witnesses

end Relation
