module

public import Mathlib.Data.Set.Card
public import TauCeti.Computability.Approximation.Limit

import PaperLib.Computability.TuringDegree.Basic
import TauCeti.Computability.Enumeration.Code
import TauCeti.Computability.Partrec.FiniteSet
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn

/-!
# Mind-Change Complexity and Ershov's Difference Hierarchy

Stagewise mind-change complexity for limit approximations `f : ℕ → α → β`, equivalence between
pointwise convergence, finite mind-change sets, and mind-change bounds, Ershov's finite difference
hierarchy (`ershovDiff`, `IsNCE`) and `ω`-c.e. sets (`IsOmegaCE`), Ershov's representation theorem
via antitone chains of c.e. sets, and unconditional diagonal strictness across all finite levels
`n < n + 1` and strictly below `(∅ : Set ℕ).jump`. All public declarations live in
`PaperLib.Approximation` under standard Lean axioms.

## Main definitions
- `PaperLib.Approximation.mindChangeStages`, `PaperLib.Approximation.mindChangesUpTo`,
  `PaperLib.Approximation.HasMindChangeBound`.
- `PaperLib.Approximation.ershovDiff`, `PaperLib.Approximation.IsNCE`,
  `PaperLib.Approximation.IsOmegaCE`.

## Main results
- `PaperLib.Approximation.computableIn₂_mindChangesUpTo`,
  `PaperLib.Approximation.computable₂_mindChangesUpTo`,
  `PaperLib.Approximation.primrec₂_mindChangesUpTo`,
  `PaperLib.Approximation.bool_eq_xor_odd_mindChangesUpTo`.
- `PaperLib.Approximation.exists_converges_iff_forall_finite_mindChangeStages`,
  `PaperLib.Approximation.exists_converges_iff_exists_hasMindChangeBound`.
- `PaperLib.Approximation.isNCE_iff_exists_antitone_ershovDiff`,
  `PaperLib.Approximation.isOmegaCE_of_computablePred`,
  `PaperLib.Approximation.exists_isNCE_succ_and_not_isNCE`,
  `PaperLib.Approximation.exists_turingReducible_jump_empty_and_not_isOmegaCE`.

## References
- H. Putnam, *Trial and error predicates and the solution to a problem of Mostowski*,
  J. Symbolic Logic **30** (1965), 49–57, doi:10.2307/2270581.
- Yu. L. Ershov, *A hierarchy of sets. I*, Algebra and Logic **7** (1968), 25–43,
  doi:10.1007/bf02218750.
- R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987,
  doi:10.1007/978-3-662-02460-7.
-/

public section

open Encodable Denumerable TauCeti.Enumeration TauCeti.Approximation

namespace PaperLib.Approximation


/-! ### Mind-change stages and finite-horizon counters -/
section Counters
variable {α β : Type*}
/-- Stages `s` at which `f : ℕ → α → β` changes value at `x`: `f (s + 1) x ≠ f s x`. -/
def mindChangeStages (f : ℕ → α → β) (x : α) : Set ℕ := {s | f (s + 1) x ≠ f s x}

/-- Definitional unfolding of `mindChangeStages`. -/
theorem mindChangeStages_def (f : ℕ → α → β) (x : α) :
    mindChangeStages f x = {s | f (s + 1) x ≠ f s x} := (rfl)

/-- Membership in `mindChangeStages f x` characterizes a value change from stage `s` to `s + 1`. -/
@[simp, grind =] theorem mem_mindChangeStages_iff {f : ℕ → α → β} {x : α} {s : ℕ} :
    s ∈ mindChangeStages f x ↔ f (s + 1) x ≠ f s x := Iff.rfl

/-- Finite-horizon mind-change counter up to stage `S` at input `x`. -/
noncomputable def mindChangesUpTo (f : ℕ → α → β) (S : ℕ) (x : α) : ℕ := by
  classical exact ((Finset.range S).filter (fun s ↦ f (s + 1) x ≠ f s x)).card

/-- Cardinality characterization of `mindChangesUpTo` via `Set.ncard`. -/
theorem mindChangesUpTo_def (f : ℕ → α → β) (S : ℕ) (x : α) :
    mindChangesUpTo f S x = (mindChangeStages f x ∩ Set.Iio S).ncard := by
  classical
  have h : ((((Finset.range S).filter (fun s ↦ f (s + 1) x ≠ f s x)) : Finset ℕ) : Set ℕ) =
      mindChangeStages f x ∩ Set.Iio S := by ext s; simp [and_comm]
  rw [← h, Set.ncard_coe_finset, mindChangesUpTo]

/-- At horizon `0`, no mind changes have occurred. -/
@[simp, grind =] theorem mindChangesUpTo_zero (f : ℕ → α → β) (x : α) :
    mindChangesUpTo f 0 x = 0 := by simp [mindChangesUpTo]

/-- One-step recurrence for `mindChangesUpTo` adding the indicator of a mind change at stage `S`. -/
@[simp, grind =] theorem mindChangesUpTo_succ (f : ℕ → α → β) (S : ℕ) (x : α) :
    mindChangesUpTo f (S + 1) x = mindChangesUpTo f S x + (mindChangeStages f x).indicator 1 S := by
  classical
  simp only [mindChangesUpTo, Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp), Set.indicator_of_mem h, Pi.one_apply]
  · rw [Set.indicator_of_notMem h, Nat.add_zero]

private theorem mindChangesUpTo_succ_of_ne {f : ℕ → α → β} {S : ℕ} {x : α}
    (h : f (S + 1) x ≠ f S x) : mindChangesUpTo f (S + 1) x = mindChangesUpTo f S x + 1 := by
  rw [mindChangesUpTo_succ, Set.indicator_of_mem h, Pi.one_apply]

private theorem mindChangesUpTo_succ_of_eq {f : ℕ → α → β} {S : ℕ} {x : α}
    (h : f (S + 1) x = f S x) : mindChangesUpTo f (S + 1) x = mindChangesUpTo f S x := by
  have hnot : S ∉ mindChangeStages f x := by simp [h]
  rw [mindChangesUpTo_succ, Set.indicator_of_notMem hnot, Nat.add_zero]

/-- A stage-constant sequence undergoes `0` mind changes up to any horizon `S`. -/
@[simp] theorem mindChangesUpTo_const (g : α → β) (S : ℕ) (x : α) :
    mindChangesUpTo (fun _ ↦ g) S x = 0 := by
  induction S with | zero => simp | succ S ih => simp [ih]

/-- `mindChangesUpTo` is monotone in the horizon `S`. -/
theorem monotone_mindChangesUpTo (f : ℕ → α → β) (x : α) :
    Monotone (fun S ↦ mindChangesUpTo f S x) := monotone_nat_of_le_succ fun S ↦ by simp

/-- At most `S` mind changes occur prior to stage `S`. -/
theorem mindChangesUpTo_le (f : ℕ → α → β) (S : ℕ) (x : α) : mindChangesUpTo f S x ≤ S := by
  classical
  simpa [mindChangesUpTo] using Finset.card_filter_le (Finset.range S) fun s ↦ f (s + 1) x ≠ f s x

private theorem eq_of_mindChangesUpTo_eq {f : ℕ → α → β} {x : α} {s t : ℕ} (hst : s ≤ t)
    (h : mindChangesUpTo f s x = mindChangesUpTo f t x) : f t x = f s x := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih =>
    have hle : mindChangesUpTo f s x ≤ mindChangesUpTo f t x := monotone_mindChangesUpTo f x hst
    have hsucc := mindChangesUpTo_succ f t x
    have hind : (mindChangeStages f x).indicator (1 : ℕ → ℕ) t = 0 := by omega
    have ht : f (t + 1) x = f t x := by
      by_contra hne; rw [Set.indicator_of_mem hne, Pi.one_apply] at hind; omega
    exact ht.trans (ih (by omega))

private theorem mindChangesUpTo_eq_of_forall_ge (f : ℕ → α → β) (x : α) {s₀ : ℕ}
    (hst : ∀ s, s₀ ≤ s → f (s + 1) x = f s x) :
    ∀ s, s₀ ≤ s → mindChangesUpTo f s x = mindChangesUpTo f s₀ x := fun s hs ↦ by
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s hs ih => rw [mindChangesUpTo_succ_of_eq (hst s hs), ih]

/-- Pointwise mind-change bound `b : α → ℕ` on all finite horizons `S`. -/
def HasMindChangeBound (f : ℕ → α → β) (b : α → ℕ) : Prop := ∀ x S, mindChangesUpTo f S x ≤ b x

/-- Definitional unfolding of `HasMindChangeBound`. -/
theorem hasMindChangeBound_def (f : ℕ → α → β) (b : α → ℕ) :
    HasMindChangeBound f b = ∀ x S, mindChangesUpTo f S x ≤ b x := (rfl)

/-- Logical characterization of `HasMindChangeBound f b` as a uniform finite-horizon bound. -/
@[grind =] theorem hasMindChangeBound_iff {f : ℕ → α → β} {b : α → ℕ} :
    HasMindChangeBound f b ↔ ∀ x S, mindChangesUpTo f S x ≤ b x := Iff.rfl

/-- Increasing the bound preserves `HasMindChangeBound`. -/
theorem HasMindChangeBound.mono {f : ℕ → α → β} {b b' : α → ℕ}
    (hb : HasMindChangeBound f b) (h : b ≤ b') : HasMindChangeBound f b' :=
  fun x S ↦ (hb x S).trans (h x)

/-- A stage-constant sequence satisfies any mind-change bound `b`. -/
theorem hasMindChangeBound_const (g : α → β) (b : α → ℕ) :
    HasMindChangeBound (fun _ ↦ g) b := fun _ _ ↦ by simp

/-- Zero mind changes occur globally iff every stage agrees with stage `0`. -/
theorem hasMindChangeBound_zero_iff {f : ℕ → α → β} :
    HasMindChangeBound f 0 ↔ ∀ s x, f s x = f 0 x := by
  refine ⟨fun hb s x ↦ eq_of_mindChangesUpTo_eq (Nat.zero_le s)
    (by simp [Nat.eq_zero_of_le_zero (hb x s)]), fun hf ↦ hasMindChangeBound_iff.2 fun x S ↦ ?_⟩
  rw [mindChangesUpTo_eq_of_forall_ge f x (fun s _ ↦ (hf (s + 1) x).trans (hf s x).symm) S
    (Nat.zero_le S)]; simp

private theorem mindChangesUpTo_le_sub_of_monotone {c : ℕ → α → ℕ}
    (hc : ∀ x, Monotone (fun s ↦ c s x)) (S : ℕ) (x : α) :
    mindChangesUpTo c S x ≤ c S x - c 0 x := by
  induction S with
  | zero => simp
  | succ S ih =>
    by_cases h : c (S + 1) x = c S x
    · rw [mindChangesUpTo_succ_of_eq h, h]; exact ih
    · rw [mindChangesUpTo_succ_of_ne h]
      have hlt : c S x < c (S + 1) x := lt_of_le_of_ne (hc x (Nat.le_succ S)) (Ne.symm h)
      have h0 : c 0 x ≤ c S x := hc x (Nat.zero_le S)
      omega

/-- Subadditivity of `mindChangesUpTo` under binary post-composition. -/
theorem mindChangesUpTo_map₂_le {β₁ β₂ γ : Type*} (op : β₁ → β₂ → γ)
    (f₁ : ℕ → α → β₁) (f₂ : ℕ → α → β₂) (S : ℕ) (x : α) :
    mindChangesUpTo (fun s x ↦ op (f₁ s x) (f₂ s x)) S x ≤
      mindChangesUpTo f₁ S x + mindChangesUpTo f₂ S x := by
  classical
  simp only [mindChangesUpTo]
  refine (Finset.card_le_card fun s hs ↦ ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_union] at hs ⊢
  by_contra hnot; push Not at hnot; exact hs.2 (congrArg₂ op (hnot.1 hs.1) (hnot.2 hs.1))

/-- Post-composing with any map `k : β → γ` cannot increase finite-horizon mind changes. -/
theorem mindChangesUpTo_map_le {γ : Type*} (k : β → γ) (f : ℕ → α → β) (S : ℕ) (x : α) :
    mindChangesUpTo (fun s x ↦ k (f s x)) S x ≤ mindChangesUpTo f S x := by
  simpa using mindChangesUpTo_map₂_le (fun b (_ : Unit) ↦ k b) f (fun _ _ ↦ ()) S x

/-- Post-composing with any map `k : β → γ` shrinks or preserves `mindChangeStages`. -/
theorem mindChangeStages_map_subset {γ : Type*} (k : β → γ) (f : ℕ → α → β) (x : α) :
    mindChangeStages (fun s x ↦ k (f s x)) x ⊆ mindChangeStages f x :=
  fun _ hs h ↦ hs (congrArg k h)

/-- Injective post-composition preserves `mindChangeStages` identically. -/
theorem mindChangeStages_map_of_injective {γ : Type*} {k : β → γ} (hk : Function.Injective k)
    (f : ℕ → α → β) (x : α) :
    mindChangeStages (fun s x ↦ k (f s x)) x = mindChangeStages f x := by
  ext s; simp [hk.ne_iff]

/-- Invariance of `mindChangesUpTo` under injective post-composition. -/
theorem mindChangesUpTo_map_of_injective {γ : Type*} {k : β → γ} (hk : Function.Injective k)
    (f : ℕ → α → β) (S : ℕ) (x : α) :
    mindChangesUpTo (fun s x ↦ k (f s x)) S x = mindChangesUpTo f S x := by
  rw [mindChangesUpTo_def, mindChangesUpTo_def, mindChangeStages_map_of_injective hk]

/-- **Boolean Parity Law.** `p S x` equals the XOR of `p 0 x` with `Odd (mindChangesUpTo p S x)`. -/
theorem bool_eq_xor_odd_mindChangesUpTo (p : ℕ → α → Bool) (S : ℕ) (x : α) :
    p S x = Bool.xor (p 0 x) (decide (Odd (mindChangesUpTo p S x))) := by
  induction S with
  | zero =>
    have hno : ¬ Odd 0 := by simp [Nat.odd_iff]
    simp [hno]
  | succ S ih =>
    by_cases h : p (S + 1) x = p S x
    · rw [mindChangesUpTo_succ_of_eq h, h, ih]
    · rw [mindChangesUpTo_succ_of_ne h]
      have hflip : p (S + 1) x = !(p S x) := by
        cases h₁ : p (S + 1) x <;> cases h₂ : p S x <;> simp_all
      have hodd : decide (Odd (mindChangesUpTo p S x + 1)) =
          !decide (Odd (mindChangesUpTo p S x)) := by
        simp only [Nat.odd_iff]; cases h : decide (mindChangesUpTo p S x % 2 = 1) <;>
          simp_all [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
      rw [hflip, ih, hodd]
      cases p 0 x <;> cases decide (Odd (mindChangesUpTo p S x)) <;> rfl

/-- When `p 0 x = false`, `p S x = true` holds iff `mindChangesUpTo p S x` is odd. -/
theorem eq_true_iff_odd_mindChangesUpTo_of_zero_eq_false {p : ℕ → α → Bool} {x : α}
    (h0 : p 0 x = false) (S : ℕ) : p S x = true ↔ Odd (mindChangesUpTo p S x) := by
  rw [bool_eq_xor_odd_mindChangesUpTo p S x, h0, Bool.false_xor, decide_eq_true_eq]
end Counters


/-! ### Computability of finite-horizon mind-change counters -/
section ComputabilityRec
variable {α β : Type*} [Primcodable β]
private theorem mindChangesUpTo_eq_nat_rec (f : ℕ → α → β) (S : ℕ) (x : α) : mindChangesUpTo f S x =
      Nat.rec 0 (fun s c ↦ c + cond (encode (f (s + 1) x) != encode (f s x)) 1 0) S := by
  induction S with
  | zero => simp
  | succ S ih =>
    by_cases h : f (S + 1) x = f S x
    · rw [mindChangesUpTo_succ_of_eq h, ih]; simp [h]
    · rw [mindChangesUpTo_succ_of_ne h, ih]; simp [bne_iff_ne.2 (encode_injective.ne h)]
end ComputabilityRec
section Computability
variable {α β : Type*} [Primcodable α] [Primcodable β]
private theorem primrec_mcStepComb :
    Primrec fun t : (ℕ × ℕ) × ℕ ↦ t.2 + cond (t.1.1 != t.1.2) 1 0 :=
  Primrec.nat_add.comp Primrec.snd <| Primrec.cond
    (Primrec.not.comp <| Primrec.beq.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) (Primrec.const 1) (Primrec.const 0)

/-- If `f` is uniformly primitive recursive, then so is `mindChangesUpTo f`. -/
theorem primrec₂_mindChangesUpTo {f : ℕ → α → β} (hf : Primrec₂ f) :
    Primrec₂ (mindChangesUpTo f) := by
  have hf₁ : Primrec fun p : α × (ℕ × ℕ) ↦ encode (f (p.2.1 + 1) p.1) :=
    Primrec.encode.comp <| hf.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst
  have hf₀ : Primrec fun p : α × (ℕ × ℕ) ↦ encode (f p.2.1 p.1) :=
    Primrec.encode.comp <| hf.comp (Primrec.fst.comp Primrec.snd) Primrec.fst
  have hstep : Primrec₂ fun (a : α) (q : ℕ × ℕ) ↦
      q.2 + cond (encode (f (q.1 + 1) a) != encode (f q.1 a)) 1 0 :=
    primrec_mcStepComb.comp ((hf₁.pair hf₀).pair (Primrec.snd.comp Primrec.snd))
  exact ((Primrec.nat_rec (Primrec.const 0) hstep).comp Primrec.snd Primrec.fst).of_eq
    fun ⟨S, x⟩ ↦ (mindChangesUpTo_eq_nat_rec f S x).symm

/-- If `f` is uniformly computable in an oracle set `O`, then so is `mindChangesUpTo f`. -/
theorem computableIn₂_mindChangesUpTo {O : Set (ℕ →. ℕ)} {f : ℕ → α → β}
    (hf : ComputableIn₂ O f) : ComputableIn₂ O (mindChangesUpTo f) := by
  have hf₁ : ComputableIn O (fun r : (ℕ × α) × (ℕ × ℕ) ↦ encode (f (r.2.1 + 1) r.1.2)) :=
    Primrec.encode.computableIn.comp <| hf.comp <|
      (Primrec.succ.computableIn.comp (ComputableIn.fst.comp ComputableIn.snd)).pair
        (ComputableIn.snd.comp ComputableIn.fst)
  have hf₀ : ComputableIn O (fun r : (ℕ × α) × (ℕ × ℕ) ↦ encode (f r.2.1 r.1.2)) :=
    Primrec.encode.computableIn.comp <| hf.comp <|
      (ComputableIn.fst.comp ComputableIn.snd).pair (ComputableIn.snd.comp ComputableIn.fst)
  have hstep : ComputableIn₂ O (fun (p : ℕ × α) (q : ℕ × ℕ) ↦
      q.2 + cond (encode (f (q.1 + 1) p.2) != encode (f q.1 p.2)) 1 0) :=
    primrec_mcStepComb.computableIn.comp
      ((hf₁.pair hf₀).pair (ComputableIn.snd.comp ComputableIn.snd))
  exact RecursiveIn.of_eq (ComputableIn.nat_rec ComputableIn.fst (ComputableIn.const 0) hstep)
    fun ⟨S, x⟩ ↦ congrArg Part.some (mindChangesUpTo_eq_nat_rec f S x).symm

/-- If `f` is uniformly computable, then so is `mindChangesUpTo f`. -/
theorem computable₂_mindChangesUpTo {f : ℕ → α → β} (hf : Computable₂ f) :
    Computable₂ (mindChangesUpTo f) :=
  recursiveIn_empty_iff.1 (computableIn₂_mindChangesUpTo hf.computableIn)
end Computability


/-! ### Convergence and mind-change equivalence -/
section ConvergenceEquiv
variable {α β : Type*} {f : ℕ → α → β} {g : α → β} {m b : α → ℕ}
/-- Every mind-change stage at `x` lies strictly below any modulus `m x`. -/
theorem IsModulus.lt_of_mem_mindChangeStages (hm : IsModulus f g m) {x : α} {s : ℕ}
    (hs : s ∈ mindChangeStages f x) : s < m x := by
  by_contra hge
  have hms := Nat.not_lt.1 hge
  exact mem_mindChangeStages_iff.1 hs
    ((isModulus_iff.1 hm x (s + 1) (hms.trans s.le_succ)).trans (isModulus_iff.1 hm x s hms).symm)

/-- A sequence with a modulus has finitely many mind-change stages at every input. -/
theorem IsModulus.finite_mindChangeStages (hm : IsModulus f g m) (x : α) :
    (mindChangeStages f x).Finite :=
  (Set.finite_Iio (m x)).subset fun _ hs ↦ IsModulus.lt_of_mem_mindChangeStages hm hs

/-- A convergent sequence has finitely many mind-change stages at every input. -/
theorem mindChangeStages_finite_of_converges (h : Converges f g) (x : α) :
    (mindChangeStages f x).Finite :=
  let ⟨_, hm⟩ := h.exists_isModulus; IsModulus.finite_mindChangeStages hm x

/-- Beyond a modulus `m x`, `mindChangesUpTo f S x` equals `(mindChangeStages f x).ncard`. -/
theorem IsModulus.mindChangesUpTo_eq_ncard (hm : IsModulus f g m) {x : α} {S : ℕ}
    (hS : m x ≤ S) : mindChangesUpTo f S x = (mindChangeStages f x).ncard := by
  rw [mindChangesUpTo_def, Set.inter_eq_left.2 fun _ hs ↦
    (IsModulus.lt_of_mem_mindChangeStages hm hs).trans_le hS]

/-- Any modulus `m` of `f` is also a modulus of `mindChangesUpTo f`. -/
theorem IsModulus.mindChangesUpTo (hm : IsModulus f g m) :
    IsModulus (mindChangesUpTo f) (fun x ↦ (mindChangeStages f x).ncard) m :=
  isModulus_iff.2 fun _ _ hS ↦ IsModulus.mindChangesUpTo_eq_ncard hm hS

/-- A mind-change bound forces `mindChangeStages f x` to be finite at every `x`. -/
theorem HasMindChangeBound.finite_mindChangeStages (hb : HasMindChangeBound f b) (x : α) :
    (mindChangeStages f x).Finite := by
  by_contra hinf
  obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (b x + 1)
  let S := F.sup id + 1
  have hsub : (F : Set ℕ) ⊆ mindChangeStages f x ∩ Set.Iio S := fun s hs ↦
    ⟨hFsub hs, Nat.lt_succ_of_le (Finset.le_sup (f := id) hs)⟩
  have hle := Set.ncard_le_ncard hsub ((Set.finite_Iio S).inter_of_right _)
  rw [Set.ncard_coe_finset, hFcard, ← mindChangesUpTo_def] at hle
  exact Nat.not_succ_le_self (b x) (hle.trans (hb x S))

/-- Under `HasMindChangeBound f b`, `(mindChangeStages f x).ncard ≤ b x`. -/
theorem HasMindChangeBound.ncard_mindChangeStages_le (hb : HasMindChangeBound f b) (x : α) :
    (mindChangeStages f x).ncard ≤ b x := by
  have hfin := hb.finite_mindChangeStages x
  let S := hfin.toFinset.sup id + 1
  have hsub : mindChangeStages f x ⊆ Set.Iio S := fun _ hs ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) (hfin.mem_toFinset.2 hs))
  rw [← Set.inter_eq_left.2 hsub, ← mindChangesUpTo_def]
  exact hb x S

private theorem exists_converges_of_forall_finite_mindChangeStages
    (h : ∀ x, (mindChangeStages f x).Finite) : ∃ g, Converges f g := by
  let mx : α → ℕ := fun x ↦ (h x).toFinset.sup id + 1
  refine ⟨fun x ↦ f (mx x) x,
    (IsModulus.converges (m := mx) (isModulus_iff.2 fun x s hs ↦ ?_))⟩
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s hs ih =>
    have hnot : s ∉ mindChangeStages f x := fun hmem ↦ by
      have hle : s ≤ (h x).toFinset.sup id := Finset.le_sup (f := id) ((h x).mem_toFinset.2 hmem)
      have hmx : (h x).toFinset.sup id + 1 ≤ s := hs; omega
    exact (by simpa [mem_mindChangeStages_iff] using hnot : f (s + 1) x = f s x).trans ih

/-- Every sequence with a mind-change bound converges pointwise. -/
theorem HasMindChangeBound.exists_converges (hb : HasMindChangeBound f b) : ∃ g, Converges f g :=
  exists_converges_of_forall_finite_mindChangeStages hb.finite_mindChangeStages

/-- Pointwise convergence is equivalent to finiteness of `mindChangeStages f x` at every `x`. -/
theorem exists_converges_iff_forall_finite_mindChangeStages :
    (∃ g, Converges f g) ↔ ∀ x, (mindChangeStages f x).Finite :=
  ⟨fun ⟨_, hg⟩ x ↦ mindChangeStages_finite_of_converges hg x,
    exists_converges_of_forall_finite_mindChangeStages⟩

/-- Finiteness of `mindChangeStages f x` at every `x` is equivalent to a mind-change bound. -/
theorem forall_finite_mindChangeStages_iff_exists_hasMindChangeBound :
    (∀ x, (mindChangeStages f x).Finite) ↔ ∃ b, HasMindChangeBound f b :=
  ⟨fun h ↦ ⟨fun x ↦ (mindChangeStages f x).ncard, hasMindChangeBound_iff.2 fun x S ↦ by
      rw [mindChangesUpTo_def]; exact Set.ncard_inter_le_ncard_left _ _ (h x)⟩,
    fun ⟨_, hb⟩ x ↦ hb.finite_mindChangeStages x⟩

/-- Pointwise convergence is equivalent to the existence of a pointwise mind-change bound. -/
theorem exists_converges_iff_exists_hasMindChangeBound :
    (∃ g, Converges f g) ↔ ∃ b, HasMindChangeBound f b :=
  exists_converges_iff_forall_finite_mindChangeStages.trans
    forall_finite_mindChangeStages_iff_exists_hasMindChangeBound

/-- Non-vacuity witness: `(s, _) ↦ s % 2` on `ℕ` admits no mind-change bound. -/
theorem not_exists_hasMindChangeBound_mod_two :
    ¬ ∃ b : ℕ → ℕ, HasMindChangeBound (fun s (_ : ℕ) ↦ s % 2) b := by
  rw [← forall_finite_mindChangeStages_iff_exists_hasMindChangeBound]
  intro h
  have huniv : mindChangeStages (fun s (_ : ℕ) ↦ s % 2) 0 = Set.univ := by
    ext s; simp only [mem_mindChangeStages_iff, Set.mem_univ, iff_true]; omega
  exact Set.infinite_univ (huniv ▸ h 0)
end ConvergenceEquiv


/-! ### Ershov's finite difference hierarchy and `ω`-c.e. sets -/
/-- Ershov's alternating set-difference operator on `E : ℕ → Set α`. -/
def ershovDiff {α : Type*} (E : ℕ → Set α) : ℕ → Set α
  | 0 => ∅
  | n + 1 => E 0 \ ershovDiff (fun k ↦ E (k + 1)) n

/-- Definitional unfolding of `ershovDiff`. -/
theorem ershovDiff_def {α : Type*} (E : ℕ → Set α) (n : ℕ) : ershovDiff E n =
      match n with | 0 => ∅ | m + 1 => E 0 \ ershovDiff (fun k ↦ E (k + 1)) m := by
  cases n <;> rfl

/-- At level `0`, `ershovDiff E 0` is the empty set. -/
@[simp, grind =] theorem ershovDiff_zero {α : Type*} (E : ℕ → Set α) : ershovDiff E 0 = ∅ := (rfl)

/-- Recursive step of `ershovDiff` subtracting the shifted level-`n` difference from `E 0`. -/
@[simp, grind =] theorem ershovDiff_succ {α : Type*} (E : ℕ → Set α) (n : ℕ) :
    ershovDiff E (n + 1) = E 0 \ ershovDiff (fun k ↦ E (k + 1)) n := (rfl)

/-- At level `1`, `ershovDiff E 1` equals `E 0`. -/
theorem ershovDiff_one {α : Type*} (E : ℕ → Set α) : ershovDiff E 1 = E 0 := by simp

/-- At level `2`, `ershovDiff E 2` equals the set difference `E 0 \ E 1`. -/
theorem ershovDiff_two {α : Type*} (E : ℕ → Set α) : ershovDiff E 2 = E 0 \ E 1 := by simp

private theorem card_filter_range_add_one (Q : ℕ → Prop) [DecidablePred Q] (m : ℕ) :
    ((Finset.range (m + 1)).filter Q).card =
      ((Finset.range m).filter Q).card + if Q m then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]; split_ifs <;> simp [Finset.card_insert_of_notMem]

private theorem card_filter_range_succ' (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.range (n + 1)).filter P).card =
      (if P 0 then 1 else 0) + ((Finset.range n).filter (fun k ↦ P (k + 1))).card := by
  induction n with
  | zero =>
    rw [Finset.range_one, Finset.range_zero, Finset.filter_singleton, Finset.filter_empty]
    split_ifs <;> simp
  | succ n ih =>
    rw [card_filter_range_add_one P (n + 1), ih, card_filter_range_add_one (fun k ↦ P (k + 1)) n]
    omega

private theorem mem_ershovDiff_iff_odd_filter_card {α : Type*} {E : ℕ → Set α}
    (hE : Antitone E) (n : ℕ) (x : α) [DecidablePred (fun k ↦ x ∈ E k)] :
    x ∈ ershovDiff E n ↔ Odd (((Finset.range n).filter (fun k ↦ x ∈ E k)).card) := by
  induction n generalizing E with
  | zero => simp [Nat.odd_iff]
  | succ n ih =>
    rw [ershovDiff_succ, Set.mem_sdiff, ih fun a b hab ↦ hE (Nat.add_le_add_right hab 1),
      card_filter_range_succ']
    by_cases hx0 : x ∈ E 0
    · simp only [hx0, ↓reduceIte, true_and, Nat.odd_iff]; omega
    · simp [hx0, Finset.filter_eq_empty_iff.2 fun _ _ hxk ↦ hx0 (hE (Nat.zero_le _) hxk),
        Nat.odd_iff]

/-- **Antitone Parity-Counting Law.** For antitone `E : ℕ → Set α`, `x ∈ ershovDiff E n` iff the
cardinality `({k | k < n ∧ x ∈ E k}).ncard` is odd (requiring no decidability assumptions). -/
theorem mem_ershovDiff_iff_odd_card_of_antitone {α : Type*} {E : ℕ → Set α}
    (hE : Antitone E) (n : ℕ) (x : α) :
    x ∈ ershovDiff E n ↔ Odd ({k | k < n ∧ x ∈ E k}.ncard) := by
  classical
  have hset : ((((Finset.range n).filter (fun k ↦ x ∈ E k)) : Finset ℕ) : Set ℕ) =
      {k | k < n ∧ x ∈ E k} := by ext k; simp
  rw [← hset, Set.ncard_coe_finset]
  exact mem_ershovDiff_iff_odd_filter_card hE n x

/-- A set `A : Set ℕ` is **`n`-c.e.** (`IsNCE n A`) if its characteristic function is the limit of a
computable Boolean approximation starting at `false` with mind-change bound `n`. -/
def IsNCE (n : ℕ) (A : Set ℕ) : Prop :=
  ∃ p : ℕ → ℕ → Bool, Computable₂ p ∧ (∀ x, p 0 x = false) ∧
    Converges (fun s x ↦ cond (p s x) (1 : ℕ) 0) (A.indicator 1) ∧ HasMindChangeBound p (fun _ ↦ n)

/-- Definitional unfolding of `IsNCE`. -/
theorem isNCE_def (n : ℕ) (A : Set ℕ) : IsNCE n A =
      (∃ p : ℕ → ℕ → Bool, Computable₂ p ∧ (∀ x, p 0 x = false) ∧
        Converges (fun s x ↦ cond (p s x) (1 : ℕ) 0) (A.indicator 1) ∧
        HasMindChangeBound p (fun _ ↦ n)) := (rfl)

/-- Logical characterization of `IsNCE n A` via computable `false`-initialized approximations with
at most `n` mind changes. -/
@[grind =] theorem isNCE_iff {n : ℕ} {A : Set ℕ} : IsNCE n A ↔
      ∃ p : ℕ → ℕ → Bool, Computable₂ p ∧ (∀ x, p 0 x = false) ∧
        Converges (fun s x ↦ cond (p s x) (1 : ℕ) 0) (A.indicator 1) ∧
        HasMindChangeBound p (fun _ ↦ n) := Iff.rfl

/-- A set `A : Set ℕ` is **`ω`-c.e.** (`IsOmegaCE A`) if its characteristic function is the limit of
a computable Boolean approximation with a computable mind-change bound `b : ℕ → ℕ`. -/
def IsOmegaCE (A : Set ℕ) : Prop :=
  ∃ (p : ℕ → ℕ → Bool) (b : ℕ → ℕ), Computable₂ p ∧ Computable b ∧
    Converges (fun s x ↦ cond (p s x) (1 : ℕ) 0) (A.indicator 1) ∧ HasMindChangeBound p b

/-- Definitional unfolding of `IsOmegaCE`. -/
theorem isOmegaCE_def (A : Set ℕ) : IsOmegaCE A =
      (∃ (p : ℕ → ℕ → Bool) (b : ℕ → ℕ), Computable₂ p ∧ Computable b ∧
        Converges (fun s x ↦ cond (p s x) (1 : ℕ) 0) (A.indicator 1) ∧
        HasMindChangeBound p b) := (rfl)

/-- Logical characterization of `IsOmegaCE A` via computable Boolean approximations with a
computable mind-change bound. -/
@[grind =] theorem isOmegaCE_iff {A : Set ℕ} : IsOmegaCE A ↔
      ∃ (p : ℕ → ℕ → Bool) (b : ℕ → ℕ), Computable₂ p ∧ Computable b ∧
        Converges (fun s x ↦ cond (p s x) (1 : ℕ) 0) (A.indicator 1) ∧
        HasMindChangeBound p b := Iff.rfl

private theorem converges_cond_indicator_iff {p : ℕ → ℕ → Bool} {A : Set ℕ} :
    Converges (fun s x ↦ cond (p s x) (1 : ℕ) 0) (A.indicator 1) ↔
      ∀ x, ∃ s₀, ∀ s, s₀ ≤ s → (p s x = true ↔ x ∈ A) := by
  have hpt : ∀ (b : Bool) (x : ℕ), cond b (1 : ℕ) 0 = A.indicator 1 x ↔ (b = true ↔ x ∈ A) :=
    fun b x ↦ by by_cases hx : x ∈ A <;> cases b <;> simp [hx]
  simp only [converges_iff_forall_exists, hpt]

private def prependStage {α β : Type*} (v₀ : α → β) (f : ℕ → α → β) : ℕ → α → β
  | 0, x => v₀ x | s + 1, x => f s x

private theorem mindChangesUpTo_prependStage_succ {α β : Type*} (v₀ : α → β)
    (f : ℕ → α → β) (S : ℕ) (x : α) : mindChangesUpTo (prependStage v₀ f) (S + 1) x =
      mindChangesUpTo (prependStage v₀ f) 1 x + mindChangesUpTo f S x := by
  induction S with
  | zero => simp
  | succ S ih =>
    have hmem : S + 1 ∈ mindChangeStages (prependStage v₀ f) x ↔ S ∈ mindChangeStages f x := Iff.rfl
    have hind : (mindChangeStages (prependStage v₀ f) x).indicator (1 : ℕ → ℕ) (S + 1) =
        (mindChangeStages f x).indicator 1 S := by
      by_cases hs : S ∈ mindChangeStages f x
      · simp [hmem.2 hs, hs]
      · simp [mt hmem.1 hs, hs]
    rw [mindChangesUpTo_succ (prependStage v₀ f) (S + 1) x, ih, hind,
      mindChangesUpTo_succ f S x, Nat.add_assoc]

/-- Normal-form characterization of `IsOmegaCE` with initial stage `p 0 x = false`. -/
theorem isOmegaCE_iff_exists_zero_false {A : Set ℕ} : IsOmegaCE A ↔
      ∃ (p : ℕ → ℕ → Bool) (b : ℕ → ℕ), Computable₂ p ∧ Computable b ∧ (∀ x, p 0 x = false) ∧
        Converges (fun s x ↦ cond (p s x) (1 : ℕ) 0) (A.indicator 1) ∧ HasMindChangeBound p b := by
  refine ⟨?_, fun ⟨p, b, hp, hb, _, hconv, hbnd⟩ ↦ ⟨p, b, hp, hb, hconv, hbnd⟩⟩
  rintro ⟨p, b, hp, hb, hconv, hbnd⟩
  have hp' : Computable₂ (prependStage (fun _ ↦ false) p) :=
    (Computable.cond (Primrec.beq.to_comp.comp (@Computable.fst ℕ ℕ _ _) (Computable.const 0))
      (Computable.const false)
      (hp.comp (Primrec.pred.to_comp.comp Computable.fst) Computable.snd)).of_eq fun ⟨s, _⟩ ↦ by
        cases s <;> rfl
  refine ⟨prependStage (fun _ ↦ false) p, fun x ↦ b x + 1, hp', Primrec.succ.to_comp.comp hb,
    fun _ ↦ rfl, (converges_shift_iff 1).1 hconv, hasMindChangeBound_iff.2 fun x S ↦ ?_⟩
  cases S with
  | zero => simp
  | succ S =>
    rw [mindChangesUpTo_prependStage_succ]
    have := mindChangesUpTo_le (prependStage (fun _ ↦ false) p) 1 x; have := hbnd x S; omega


/-! ### Ershov's representation theorem -/
private theorem exists_monotone_counter_of_rePred {E : ℕ → Set ℕ} [∀ k, DecidablePred (· ∈ E k)] :
    ∀ n : ℕ, (∀ k < n, REPred (· ∈ E k)) →
      ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ (∀ x, c 0 x = 0) ∧
        (∀ x, Monotone (fun s ↦ c s x)) ∧ (∀ S x, c S x ≤ n) ∧
        ∀ x, ∃ s₀, ∀ s, s₀ ≤ s → c s x = ((Finset.range n).filter (fun k ↦ x ∈ E k)).card
  | 0, _ => ⟨fun _ _ ↦ 0, Computable.const 0, fun _ ↦ rfl, fun _ _ _ _ ↦ le_rfl,
      fun _ _ ↦ le_rfl, fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩
  | n + 1, hRE => by
    obtain ⟨c₀, hc₀, h0₀, hmono₀, hle₀, hstab₀⟩ :=
      exists_monotone_counter_of_rePred n fun k hk ↦ hRE k (Nat.lt_succ_of_lt hk)
    obtain ⟨St, hSt_mono, hSt_zero, hSt_comp, hSt_lim⟩ :=
      rePred_iff_exists_stages.1 (hRE n n.lt_succ_self)
    let r : ℕ → ℕ → ℕ := fun s x ↦ cond (decide (x ∈ St s)) 1 0
    have hr_comp : Computable₂ r := Computable.cond
      (TauCeti.computablePred_mem_of_computable_equivBitIndices hSt_comp).decide
      (Computable.const 1) (Computable.const 0)
    refine ⟨fun s x ↦ c₀ s x + r s x, Primrec.nat_add.to_comp.comp hc₀ hr_comp,
      fun x ↦ by simp [r, h0₀ x, hSt_zero],
      fun x s t hst ↦ Nat.add_le_add (hmono₀ x hst) ?_, fun S x ↦ ?_, fun x ↦ ?_⟩
    · simp only [r]; by_cases hx : x ∈ St s
      · simp [hx, hSt_mono hst hx]
      · simp [hx]
    · dsimp only; have := hle₀ S x
      have : r S x ≤ 1 := by simp only [r]; cases decide (x ∈ St S) <;> decide
      omega
    · dsimp only; obtain ⟨s₀, hs₀⟩ := hstab₀ x
      have hEn : x ∈ stageLimit St ↔ x ∈ E n := by rw [hSt_lim, Set.mem_ofPred_eq]
      by_cases hxn : x ∈ E n
      · obtain ⟨s₁, hs₁⟩ := (mem_stageLimit_iff_eventually hSt_mono).1 (hEn.2 hxn)
        exact ⟨max s₀ s₁, fun s hs ↦ by simp [card_filter_range_add_one, hxn,
          hs₀ s ((le_max_left _ _).trans hs), r, hs₁ s ((le_max_right _ _).trans hs)]⟩
      · exact ⟨s₀, fun s hs ↦ by simp [card_filter_range_add_one, hxn, hs₀ s hs, r,
          show x ∉ St s from fun hxs ↦ hxn (hEn.1 (subset_stageLimit St s hxs))]⟩

private theorem primrec_decide_odd : Primrec fun m : ℕ ↦ decide (Odd m) := by
  refine ((Primrec.nat_rec (α := Unit) (Primrec.const false)
    ((Primrec.not.comp (Primrec.snd.comp Primrec.snd)).to₂)).comp
    (Primrec.const ()) Primrec.id).of_eq fun m ↦ ?_
  simp only [id_eq]; induction m with
  | zero => simp [Nat.odd_iff]
  | succ m ih =>
    dsimp only at ih ⊢; rw [ih]; simp only [Nat.odd_iff]
    cases hd : decide (m % 2 = 1) <;>
      simp_all [decide_eq_true_eq, decide_eq_false_iff_not] <;> omega

/-- **Ershov's Representation Theorem.** `IsNCE n A` holds iff `A = ershovDiff E n` for an antitone
sequence `E : ℕ → Set ℕ` whose first `n` sets are c.e. -/
theorem isNCE_iff_exists_antitone_ershovDiff {n : ℕ} {A : Set ℕ} : IsNCE n A ↔
      ∃ E : ℕ → Set ℕ, Antitone E ∧ (∀ k < n, REPred (· ∈ E k)) ∧ A = ershovDiff E n := by
  classical
  constructor
  · rintro ⟨p, hp, h0, hconv, hbnd⟩
    let E : ℕ → Set ℕ := fun k ↦ {x | ∃ S, k + 1 ≤ mindChangesUpTo p S x}
    have hE_anti : Antitone E := fun _ _ hk _ ⟨S, hS⟩ ↦ ⟨S, (Nat.add_le_add_right hk 1).trans hS⟩
    refine ⟨E, hE_anti, fun k _ ↦ ComputablePred.rePred_exists <| Computable.computablePred <|
      Primrec.nat_le.computablePred.decide.comp ((Computable.const (k + 1)).pair
        ((computable₂_mindChangesUpTo hp).comp Computable.snd Computable.fst)), ?_⟩
    ext x; obtain ⟨s₀, hs₀⟩ := converges_cond_indicator_iff.1 hconv x
    let M := mindChangesUpTo p s₀ x
    have hM_le : M ≤ n := hbnd x s₀
    have hstab_mc : ∀ s, s₀ ≤ s → mindChangesUpTo p s x = M :=
      mindChangesUpTo_eq_of_forall_ge p x fun s hs ↦ by
        have h₁ := hs₀ (s + 1) (hs.trans s.le_succ); have h₂ := hs₀ s hs
        cases hp₁ : p (s + 1) x <;> cases hp₂ : p s x <;> simp_all
    have hmem_E : ∀ k, x ∈ E k ↔ k < M := fun k ↦ ⟨fun ⟨S, hS⟩ ↦ by
      rcases le_or_gt s₀ S with hs | hs
      · rw [hstab_mc S hs] at hS; omega
      · have : mindChangesUpTo p S x ≤ M := monotone_mindChangesUpTo p x hs.le; omega,
      fun hk ↦ ⟨s₀, hk⟩⟩
    have hfilter : (Finset.range n).filter (fun k ↦ x ∈ E k) = Finset.range M := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, hmem_E]; omega
    rw [mem_ershovDiff_iff_odd_filter_card hE_anti n x, hfilter, Finset.card_range,
      ← hs₀ s₀ le_rfl, eq_true_iff_odd_mindChangesUpTo_of_zero_eq_false (h0 x) s₀]
  · rintro ⟨E, hE_anti, hRE, rfl⟩
    obtain ⟨c, hc_comp, hc0, hc_mono, hc_le, hc_stab⟩ := exists_monotone_counter_of_rePred n hRE
    let p : ℕ → ℕ → Bool := fun s x ↦ decide (Odd (c s x))
    refine ⟨p, primrec_decide_odd.to_comp.comp hc_comp, fun x ↦ by simp [p, hc0 x, Nat.odd_iff],
      converges_cond_indicator_iff.2 fun x ↦ ?_, hasMindChangeBound_iff.2 fun x S ↦ ?_⟩
    · obtain ⟨s₀, hs₀⟩ := hc_stab x
      exact ⟨s₀, fun s hs ↦ by simp [p, hs₀ s hs,
        mem_ershovDiff_iff_odd_filter_card hE_anti n x]⟩
    · have := hc_le S x
      exact (mindChangesUpTo_map_le (fun m ↦ decide (Odd m)) c S x).trans
        ((mindChangesUpTo_le_sub_of_monotone hc_mono S x).trans (by omega))

private theorem ershovDiff_congr_lt {α : Type*} {E₁ E₂ : ℕ → Set α} :
    ∀ {n : ℕ}, (∀ k < n, E₁ k = E₂ k) → ershovDiff E₁ n = ershovDiff E₂ n
  | 0, _ => rfl
  | n + 1, h => by
    rw [ershovDiff_succ, ershovDiff_succ, h 0 (Nat.zero_lt_succ n),
      ershovDiff_congr_lt fun k hk ↦ h (k + 1) (Nat.succ_lt_succ hk)]

/-- **Ershov's Representation Theorem (all-level c.e. chain form).** `IsNCE n A` holds iff
`A = ershovDiff E n` for an antitone sequence `E : ℕ → Set ℕ` of c.e. sets supported below `n`
(`∀ k, n ≤ k → E k = ∅`). -/
theorem isNCE_iff_exists_antitone_rePred_ershovDiff {n : ℕ} {A : Set ℕ} : IsNCE n A ↔
    ∃ E : ℕ → Set ℕ, Antitone E ∧ (∀ k, REPred (· ∈ E k)) ∧
      (∀ k, n ≤ k → E k = ∅) ∧ A = ershovDiff E n := by
  rw [isNCE_iff_exists_antitone_ershovDiff]
  refine ⟨fun ⟨E, hE, hRE, hA⟩ ↦ ?_, fun ⟨E, hE, hRE, _, hA⟩ ↦ ⟨E, hE, fun k _ ↦ hRE k, hA⟩⟩
  let E' : ℕ → Set ℕ := fun k ↦ if k < n then E k else ∅
  have hempty : REPred (· ∈ (∅ : Set ℕ)) :=
    (Computable.computablePred ((Computable.const false).of_eq fun _ ↦ by simp)).to_re
  refine ⟨E', fun a b hab ↦ ?_, fun k ↦ ?_, fun k hk ↦ by simp [E', Nat.not_lt.2 hk],
    hA.trans (ershovDiff_congr_lt fun k hk ↦ by simp [E', hk])⟩
  · dsimp only [E']; split_ifs with hb ha
    · exact hE hab
    · omega
    · exact Set.empty_subset _
    · exact Set.Subset.rfl
  · dsimp only [E']; split_ifs with hk
    · exact hRE k hk
    · exact hempty


/-! ### Specializations and Boolean closure -/
/-- Level `0` of Ershov's hierarchy consists solely of the empty set `∅`. -/
theorem isNCE_zero_iff {A : Set ℕ} : IsNCE 0 A ↔ A = ∅ := by
  rw [isNCE_iff_exists_antitone_ershovDiff]
  exact ⟨fun ⟨_, _, _, hA⟩ ↦ by simpa using hA,
    fun hA ↦ ⟨fun _ ↦ ∅, fun _ _ _ ↦ Set.Subset.rfl, fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
      by simpa using hA⟩⟩

/-- Level `1` of Ershov's hierarchy consists precisely of the c.e. sets. -/
theorem isNCE_one_iff {A : Set ℕ} : IsNCE 1 A ↔ REPred (· ∈ A) := by
  rw [isNCE_iff_exists_antitone_ershovDiff]
  refine ⟨fun ⟨_, _, hRE, hA⟩ ↦ by simpa [hA] using hRE 0 Nat.zero_lt_one, fun hA ↦ ?_⟩
  let E : ℕ → Set ℕ := fun k ↦ if k = 0 then A else ∅
  refine ⟨E, fun a b hab ↦ by rcases a with _ | a <;> rcases b with _ | b <;> simp [E]; omega,
    fun k hk ↦ ?_, by simp [E]⟩
  obtain rfl : k = 0 := by omega
  simpa [E] using hA

private theorem rePred_inter {U V : Set ℕ} (hU : REPred (· ∈ U)) (hV : REPred (· ∈ V)) :
    REPred (· ∈ U ∩ V) :=
  (hU.bind (hV.comp Computable.fst).to₂).of_eq fun _ ↦ by ext u; cases u; simp [Part.mem_assert_iff]

/-- Level `2` of Ershov's hierarchy consists precisely of differences `U \ V` of c.e. sets. -/
theorem isNCE_two_iff {A : Set ℕ} :
    IsNCE 2 A ↔ ∃ U V : Set ℕ, REPred (· ∈ U) ∧ REPred (· ∈ V) ∧ A = U \ V := by
  rw [isNCE_iff_exists_antitone_ershovDiff]
  refine ⟨fun ⟨E, _, hRE, hA⟩ ↦ ⟨E 0, E 1, hRE 0 (by decide), hRE 1 (by decide), by simpa using hA⟩,
    fun ⟨U, V, hU, hV, hA⟩ ↦ ?_⟩
  let E : ℕ → Set ℕ := fun k ↦ if k = 0 then U else if k = 1 then U ∩ V else ∅
  refine ⟨E, fun a b hab ↦ by
      rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp [E]; all_goals omega,
    fun k hk ↦ by
      rcases k with _ | _ | k
      · exact hU
      · exact rePred_inter hU hV
      · omega, ?_⟩
  subst hA; ext x; simp only [ershovDiff_two, E, Set.mem_sdiff]; grind

/-- Monotonicity of Ershov's hierarchy in the level index. -/
theorem IsNCE.mono {m n : ℕ} {A : Set ℕ} (h : m ≤ n) (hA : IsNCE m A) : IsNCE n A :=
  let ⟨p, hp, h0, hconv, hbnd⟩ := hA; ⟨p, hp, h0, hconv, hbnd.mono fun _ ↦ h⟩

/-- Complementation shifts an `n`-c.e. set to level `n + 1`. -/
theorem IsNCE.compl {n : ℕ} {A : Set ℕ} (hA : IsNCE n A) : IsNCE (n + 1) Aᶜ := by
  obtain ⟨E, hanti, hRE, rfl⟩ := isNCE_iff_exists_antitone_ershovDiff.1 hA
  let E' : ℕ → Set ℕ | 0 => Set.univ | k + 1 => E k
  refine isNCE_iff_exists_antitone_ershovDiff.2 ⟨E', fun a b hab ↦ ?_, fun k hk ↦ ?_,
    by ext x; simp [E']⟩
  · rcases a with _ | a <;> rcases b with _ | b
    · exact Set.Subset.rfl
    · exact Set.subset_univ _
    · omega
    · exact hanti (Nat.le_of_succ_le_succ hab)
  · rcases k with _ | k
    · exact (Computable.computablePred (p := fun _ : ℕ ↦ True)
        (by simpa using Computable.const true)).to_re.of_eq fun _ ↦ by simp [E']
    · exact hRE k (Nat.lt_of_succ_lt_succ hk)

private theorem converges_and_bound_bool_op {op : Bool → Bool → Bool} {C : Set ℕ}
    {pA pB : ℕ → ℕ → Bool} {A B : Set ℕ} {bA bB : ℕ → ℕ}
    (hspec : ∀ (a b : Bool) (x : ℕ), (a = true ↔ x ∈ A) → (b = true ↔ x ∈ B) →
      (op a b = true ↔ x ∈ C))
    (hconvA : Converges (fun s x ↦ cond (pA s x) (1 : ℕ) 0) (A.indicator 1))
    (hconvB : Converges (fun s x ↦ cond (pB s x) (1 : ℕ) 0) (B.indicator 1))
    (hbndA : HasMindChangeBound pA bA) (hbndB : HasMindChangeBound pB bB) :
    Converges (fun s x ↦ cond (op (pA s x) (pB s x)) (1 : ℕ) 0) (C.indicator 1) ∧
      HasMindChangeBound (fun s x ↦ op (pA s x) (pB s x)) (fun x ↦ bA x + bB x) := by
  refine ⟨converges_cond_indicator_iff.2 fun x ↦ ?_, hasMindChangeBound_iff.2 fun x S ↦
    (mindChangesUpTo_map₂_le op pA pB S x).trans (Nat.add_le_add (hbndA x S) (hbndB x S))⟩
  obtain ⟨sA, hsA⟩ := converges_cond_indicator_iff.1 hconvA x
  obtain ⟨sB, hsB⟩ := converges_cond_indicator_iff.1 hconvB x
  exact ⟨max sA sB, fun s hs ↦ hspec _ _ x (hsA s ((le_max_left _ _).trans hs))
    (hsB s ((le_max_right _ _).trans hs))⟩

/-- Binary union adds Ershov levels: `IsNCE m A → IsNCE n B → IsNCE (m + n) (A ∪ B)`. -/
theorem IsNCE.union {m n : ℕ} {A B : Set ℕ} (hA : IsNCE m A) (hB : IsNCE n B) :
    IsNCE (m + n) (A ∪ B) := by
  obtain ⟨pA, hpA, h0A, hcA, hbA⟩ := hA
  obtain ⟨pB, hpB, h0B, hcB, hbB⟩ := hB
  obtain ⟨hc, hb⟩ := converges_and_bound_bool_op (op := Bool.or) (C := A ∪ B)
    (fun a b x ha hb ↦ by rw [Bool.or_eq_true, ha, hb, Set.mem_union]) hcA hcB hbA hbB
  exact ⟨_, (Primrec.or.to_comp.comp hpA hpB).to₂, fun x ↦ by simp [h0A x, h0B x], hc, hb⟩

/-- Binary intersection adds Ershov levels: `IsNCE m A → IsNCE n B → IsNCE (m + n) (A ∩ B)`. -/
theorem IsNCE.inter {m n : ℕ} {A B : Set ℕ} (hA : IsNCE m A) (hB : IsNCE n B) :
    IsNCE (m + n) (A ∩ B) := by
  obtain ⟨pA, hpA, h0A, hcA, hbA⟩ := hA
  obtain ⟨pB, hpB, h0B, hcB, hbB⟩ := hB
  obtain ⟨hc, hb⟩ := converges_and_bound_bool_op (op := Bool.and) (C := A ∩ B)
    (fun a b x ha hb ↦ by rw [Bool.and_eq_true, ha, hb, Set.mem_inter_iff]) hcA hcB hbA hbB
  exact ⟨_, (Primrec.and.to_comp.comp hpA hpB).to₂, fun x ↦ by simp [h0A x, h0B x], hc, hb⟩

/-- Every `n`-c.e. set is `ω`-c.e. with constant mind-change bound `n`. -/
theorem IsNCE.isOmegaCE {n : ℕ} {A : Set ℕ} (hA : IsNCE n A) : IsOmegaCE A :=
  let ⟨p, hp, _, hconv, hbnd⟩ := hA; ⟨p, fun _ ↦ n, hp, Computable.const n, hconv, hbnd⟩

/-- `ω`-c.e. sets are closed under complementation. -/
theorem IsOmegaCE.compl {A : Set ℕ} (hA : IsOmegaCE A) : IsOmegaCE Aᶜ := by
  obtain ⟨p, b, hp, hb, hconv, hbnd⟩ := hA
  refine ⟨fun s x ↦ !(p s x), b, Primrec.not.to_comp.comp hp, hb,
    converges_cond_indicator_iff.2 fun x ↦ ?_, hasMindChangeBound_iff.2 fun x S ↦ ?_⟩
  · obtain ⟨s₀, hs₀⟩ := converges_cond_indicator_iff.1 hconv x
    refine ⟨s₀, fun s hs ↦ ?_⟩
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hs₀ s hs, Set.mem_compl_iff]
  · rw [mindChangesUpTo_map_of_injective (fun _ _ ↦ Bool.not_inj)]; exact hbnd x S

/-- `ω`-c.e. sets are closed under binary union. -/
theorem IsOmegaCE.union {A B : Set ℕ} (hA : IsOmegaCE A) (hB : IsOmegaCE B) :
    IsOmegaCE (A ∪ B) := by
  obtain ⟨pA, bA, hpA, hbA, hcA, hbnA⟩ := hA
  obtain ⟨pB, bB, hpB, hbB, hcB, hbnB⟩ := hB
  obtain ⟨hc, hb⟩ := converges_and_bound_bool_op (op := Bool.or) (C := A ∪ B)
    (fun a b x ha hb ↦ by rw [Bool.or_eq_true, ha, hb, Set.mem_union]) hcA hcB hbnA hbnB
  exact ⟨_, _, (Primrec.or.to_comp.comp hpA hpB).to₂, Primrec.nat_add.to_comp.comp hbA hbB, hc, hb⟩

/-- `ω`-c.e. sets are closed under binary intersection. -/
theorem IsOmegaCE.inter {A B : Set ℕ} (hA : IsOmegaCE A) (hB : IsOmegaCE B) :
    IsOmegaCE (A ∩ B) := by
  obtain ⟨pA, bA, hpA, hbA, hcA, hbnA⟩ := hA
  obtain ⟨pB, bB, hpB, hbB, hcB, hbnB⟩ := hB
  obtain ⟨hc, hb⟩ := converges_and_bound_bool_op (op := Bool.and) (C := A ∩ B)
    (fun a b x ha hb ↦ by rw [Bool.and_eq_true, ha, hb, Set.mem_inter_iff]) hcA hcB hbnA hbnB
  exact ⟨_, _, (Primrec.and.to_comp.comp hpA hpB).to₂, Primrec.nat_add.to_comp.comp hbA hbB, hc, hb⟩

/-- `ω`-c.e. sets are closed under set difference. -/
theorem IsOmegaCE.sdiff {A B : Set ℕ} (hA : IsOmegaCE A) (hB : IsOmegaCE B) :
    IsOmegaCE (A \ B) := by rw [Set.sdiff_eq]; exact hA.inter hB.compl

/-- Every computable set is `ω`-c.e. (with zero mind changes). -/
theorem isOmegaCE_of_computablePred {A : Set ℕ} (hA : ComputablePred (· ∈ A)) :
    IsOmegaCE A := by
  classical
  exact ⟨fun _ x ↦ decide (x ∈ A), fun _ ↦ 0, hA.decide.comp Computable.snd, Computable.const 0,
    converges_cond_indicator_iff.2 fun _ ↦ ⟨0, fun _ _ ↦ decide_eq_true_iff⟩,
    hasMindChangeBound_const _ _⟩

/-- The empty set `∅` is `ω`-c.e. -/
theorem isOmegaCE_empty : IsOmegaCE ∅ :=
  isOmegaCE_of_computablePred
    (Computable.computablePred ((Computable.const false).of_eq fun _ ↦ by simp))

/-- The universal set `Set.univ : Set ℕ` is `ω`-c.e. -/
theorem isOmegaCE_univ : IsOmegaCE Set.univ :=
  isOmegaCE_of_computablePred
    (Computable.computablePred ((Computable.const true).of_eq fun _ ↦ by simp))

/-- The `ω`-c.e. subsets `{A : Set ℕ // IsOmegaCE A}` form a Boolean algebra under `∅`, `Set.univ`,
`∪`, `∩`, `\`, and `ᶜ`. -/
instance instBooleanAlgebraSubtypeIsOmegaCE : BooleanAlgebra {A : Set ℕ // IsOmegaCE A} where
  sup a b := ⟨a.val ∪ b.val, a.property.union b.property⟩
  le_sup_left _ _ := Subtype.mk_le_mk.2 Set.subset_union_left
  le_sup_right _ _ := Subtype.mk_le_mk.2 Set.subset_union_right
  sup_le _ _ _ h₁ h₂ := Subtype.mk_le_mk.2 (Set.union_subset h₁ h₂)
  inf a b := ⟨a.val ∩ b.val, a.property.inter b.property⟩
  inf_le_left _ _ := Subtype.mk_le_mk.2 Set.inter_subset_left
  inf_le_right _ _ := Subtype.mk_le_mk.2 Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Subtype.mk_le_mk.2 (Set.subset_inter h₁ h₂)
  le_sup_inf a b c := Subtype.mk_le_mk.2 (le_sup_inf (x := a.val) (y := b.val) (z := c.val))
  top := ⟨Set.univ, isOmegaCE_univ⟩; le_top a := Subtype.mk_le_mk.2 (Set.subset_univ a.val)
  bot := ⟨∅, isOmegaCE_empty⟩; bot_le a := Subtype.mk_le_mk.2 (Set.empty_subset a.val)
  compl a := ⟨a.valᶜ, a.property.compl⟩; sdiff a b := ⟨a.val \ b.val, a.property.sdiff b.property⟩
  himp a b := ⟨b.val ∪ a.valᶜ, b.property.union a.property.compl⟩
  inf_compl_le_bot _ := Subtype.mk_le_mk.2 (by simp)
  top_le_sup_compl _ := Subtype.mk_le_mk.2 (by simp)
  sdiff_eq a b := Subtype.ext (Set.sdiff_eq (s := a.val) (t := b.val)); himp_eq _ _ := rfl

/-- Every `ω`-c.e. set is Turing reducible to `(∅ : Set ℕ).jump`. -/
theorem IsOmegaCE.turingReducible_jump_empty {A : Set ℕ} (hA : IsOmegaCE A) :
    TuringReducible A.oracle (∅ : Set ℕ).jump.oracle :=
  let ⟨_, _, hp, _, hconv, _⟩ := hA
  hconv.turingReducible_jump_empty (Computable.cond hp (Computable.const 1) (Computable.const 0))


/-! ### Unconditional diagonal strictness theorems -/
/-- Concrete witness: `(∅ : Set ℕ).jumpᶜ` is `2`-c.e. -/
theorem isNCE_two_compl_jump_empty : IsNCE 2 (∅ : Set ℕ).jumpᶜ :=
  (isNCE_one_iff.2 Set.rePred_jump_empty).compl

/-- Concrete witness: `(∅ : Set ℕ).jumpᶜ` is not `1`-c.e. -/
theorem not_isNCE_one_compl_jump_empty : ¬ IsNCE 1 (∅ : Set ℕ).jumpᶜ :=
  fun h ↦ Set.not_rePred_compl_jump_empty (isNCE_one_iff.1 h)

private def haltPrefixAux (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => cond (haltPrefixAux p t == t && p t) (t + 1) (haltPrefixAux p t)

private theorem haltPrefixAux_le (p : ℕ → Bool) : ∀ N, haltPrefixAux p N ≤ N
  | 0 => le_rfl
  | t + 1 => by
    simp only [haltPrefixAux]; cases haltPrefixAux p t == t && p t
    · exact (haltPrefixAux_le p t).trans t.le_succ
    · exact le_rfl

private theorem haltPrefixAux_spec (p : ℕ → Bool) : ∀ N j, j < haltPrefixAux p N → p j = true
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | t + 1, j, hj => by
    simp only [haltPrefixAux] at hj; cases h : (haltPrefixAux p t == t && p t)
    · rw [h] at hj; exact haltPrefixAux_spec p t j hj
    · rw [h] at hj; simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | rfl
      · exact haltPrefixAux_spec p t j (h.1.symm ▸ hlt)
      · exact h.2

private theorem le_haltPrefixAux_of_forall_lt (p : ℕ → Bool) {t : ℕ}
    (hp : ∀ j < t, p j = true) : ∀ {N : ℕ}, t ≤ N → t ≤ haltPrefixAux p N
  | 0, hN => by omega
  | N + 1, hN => by
    rcases Nat.of_le_succ hN with hlt | rfl
    · simp only [haltPrefixAux]; have ih := le_haltPrefixAux_of_forall_lt p hp hlt
      cases haltPrefixAux p N == N && p N
      · exact ih
      · exact Nat.le_succ_of_le hlt
    · have heq := le_antisymm (haltPrefixAux_le p N)
        (le_haltPrefixAux_of_forall_lt p (fun j hj ↦ hp j (Nat.lt_succ_of_lt hj)) le_rfl)
      simp [haltPrefixAux, heq, hp N N.lt_succ_self]

private theorem haltPrefixAux_mono {p q : ℕ → Bool} {N M : ℕ}
    (hpq : ∀ j, p j = true → q j = true) (hNM : N ≤ M) :
    haltPrefixAux p N ≤ haltPrefixAux q M :=
  le_haltPrefixAux_of_forall_lt q (fun j hj ↦ hpq j (haltPrefixAux_spec p N j hj))
    ((haltPrefixAux_le p N).trans hNM)

private theorem primrec_haltPrefixAux {α : Type*} [Primcodable α] {p : α → ℕ → Bool}
    {f : α → ℕ} (hp : Primrec₂ p) (hf : Primrec f) : Primrec fun a ↦ haltPrefixAux (p a) (f a) := by
  have hstep : Primrec₂ fun (a : α) (st : ℕ × ℕ) ↦
      cond (st.2 == st.1 && p a st.1) (st.1 + 1) st.2 :=
    Primrec.cond (Primrec.and.comp
      (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
      (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  refine ((Primrec.nat_rec (Primrec.const 0) hstep).comp Primrec.id hf).of_eq fun a ↦ ?_
  simp only [id_eq]; generalize f a = N
  induction N with | zero => rfl | succ _ ih => simp only [ih, haltPrefixAux]

private def evalBit (c : Nat.Partrec.Code) (S e j : ℕ) : Bool :=
  ((c.evaln S (Nat.pair j e)).getD 0) != 0

private noncomputable def clampedDiagCount (c : Nat.Partrec.Code) (bound S e : ℕ) : ℕ :=
  let L := haltPrefixAux (fun j ↦ (c.evaln S (Nat.pair j e)).isSome) S
  cond (L == 0 || evalBit c S e 0) 0
    (min (bound + 1) (1 + mindChangesUpTo (fun j (_ : Unit) ↦ evalBit c S e j) (L - 1) ()))

private theorem clampedDiagCount_zero (c : Nat.Partrec.Code) (bound e : ℕ) :
    clampedDiagCount c bound 0 e = 0 := (rfl)

private theorem clampedDiagCount_le (c : Nat.Partrec.Code) (bound S e : ℕ) :
    clampedDiagCount c bound S e ≤ bound + 1 := by
  simp only [clampedDiagCount]
  cases (haltPrefixAux (fun j ↦ (c.evaln S (Nat.pair j e)).isSome) S == 0 || evalBit c S e 0)
  · exact Nat.min_le_left _ _
  · exact Nat.zero_le _

private theorem evalBit_eq_of_isSome {c : Nat.Partrec.Code} {S S' e j : ℕ} (hSS' : S ≤ S')
    (h : (c.evaln S (Nat.pair j e)).isSome = true) : evalBit c S e j = evalBit c S' e j := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  simp [evalBit, Option.mem_def.1 hv, Option.mem_def.1 (Nat.Partrec.Code.evaln_mono hSS' hv)]

private theorem mindChangesUpTo_unit_congr {v₁ v₂ : ℕ → Bool} {m : ℕ} (h : ∀ j ≤ m, v₁ j = v₂ j) :
    mindChangesUpTo (fun j (_ : Unit) ↦ v₁ j) m () =
      mindChangesUpTo (fun j (_ : Unit) ↦ v₂ j) m () := by
  rw [mindChangesUpTo_def, mindChangesUpTo_def]; congr 1; ext j
  simp only [Set.mem_inter_iff, mem_mindChangeStages_iff, Set.mem_Iio, and_congr_left_iff]
  exact fun hj ↦ by rw [h (j + 1) (by omega), h j (by omega)]

private theorem clampedDiagCount_mono (c : Nat.Partrec.Code) (bound : ℕ) {S S' : ℕ}
    (hSS' : S ≤ S') (e : ℕ) : clampedDiagCount c bound S e ≤ clampedDiagCount c bound S' e := by
  simp only [clampedDiagCount]
  let L := haltPrefixAux (fun j ↦ (c.evaln S (Nat.pair j e)).isSome) S
  let L' := haltPrefixAux (fun j ↦ (c.evaln S' (Nat.pair j e)).isSome) S'
  have hLL' : L ≤ L' := haltPrefixAux_mono (fun j hj ↦
    let ⟨v, hv⟩ := Option.isSome_iff_exists.1 hj
    Option.isSome_iff_exists.2 ⟨v, Nat.Partrec.Code.evaln_mono hSS' hv⟩) hSS'
  cases h₁ : (L == 0 || evalBit c S e 0)
  · simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h₁
    have hLpos := Nat.pos_of_ne_zero h₁.1
    have h₂ : (L' == 0 || evalBit c S' e 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨by omega, (evalBit_eq_of_isSome hSS' (haltPrefixAux_spec _ S 0 hLpos)).symm.trans h₁.2⟩
    rw [h₂, mindChangesUpTo_unit_congr fun j hj ↦ evalBit_eq_of_isSome hSS'
      (haltPrefixAux_spec _ S j (lt_of_le_of_lt hj (Nat.sub_lt hLpos Nat.zero_lt_one)))]
    exact min_le_min_left _ (Nat.add_le_add_left (monotone_mindChangesUpTo
      (fun j (_ : Unit) ↦ evalBit c S' e j) () (Nat.sub_le_sub_right hLL' 1)) 1)
  · exact Nat.zero_le _

private theorem primrec_clampedDiagCount : Primrec fun q : (Nat.Partrec.Code × ℕ) × (ℕ × ℕ) ↦
      clampedDiagCount q.1.1 q.1.2 q.2.1 q.2.2 := by
  have heval : Primrec₂ fun (q : (Nat.Partrec.Code × ℕ) × (ℕ × ℕ)) (j : ℕ) ↦
      q.1.1.evaln q.2.1 (Nat.pair j q.2.2) := Nat.Partrec.Code.primrec_evaln.comp <|
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec₂.natPair.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hbit : Primrec₂ fun (q : (Nat.Partrec.Code × ℕ) × (ℕ × ℕ)) (j : ℕ) ↦
      evalBit q.1.1 q.2.1 q.2.2 j := Primrec.not.comp <| Primrec.beq.comp
    (Primrec.option_getD.comp heval (Primrec.const 0)) (Primrec.const 0)
  have hL := primrec_haltPrefixAux (Primrec.option_isSome.comp heval).to₂
    (Primrec.fst.comp Primrec.snd)
  have hsc : Primrec fun q : (Nat.Partrec.Code × ℕ) × (ℕ × ℕ) ↦
      mindChangesUpTo (fun j (_ : Unit) ↦ evalBit q.1.1 q.2.1 q.2.2 j)
        (haltPrefixAux (fun j ↦ (q.1.1.evaln q.2.1 (Nat.pair j q.2.2)).isSome) q.2.1 - 1) () :=
    ((primrec₂_mindChangesUpTo (hbit.comp Primrec.snd Primrec.fst).to₂).comp
      (Primrec.nat_sub.comp hL (Primrec.const 1)) Primrec.id).of_eq fun _ ↦ by
        simp only [id_eq, mindChangesUpTo_def]; rfl
  exact Primrec.cond
    (Primrec.or.comp (Primrec.beq.comp hL (Primrec.const 0))
      (hbit.comp Primrec.id (Primrec.const 0)))
    (Primrec.const 0) (Primrec.nat_min.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.nat_add.comp (Primrec.const 1) hsc))

private theorem exists_code_of_computable_bool (p : ℕ → ℕ → Bool) (hp : Computable₂ p) :
    ∃ c : Nat.Partrec.Code, ∀ j x, c.eval (Nat.pair j x) = Part.some (cond (p j x) 1 0) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 <| Partrec.nat_iff.1 <| (Computable.cond
    (hp.comp (Primrec.fst.to_comp.comp Primrec.unpair.to_comp)
      (Primrec.snd.to_comp.comp Primrec.unpair.to_comp))
    (Computable.const 1) (Computable.const 0)).partrec
  exact ⟨c, fun j x ↦ by simp [hc]⟩

private theorem eventually_clampedDiagCount_eq {c : Nat.Partrec.Code} {p : ℕ → ℕ → Bool}
    {A : Set ℕ} {bound e : ℕ} (hc : ∀ j, c.eval (Nat.pair j e) = Part.some (cond (p j e) 1 0))
    (h0 : p 0 e = false) (hconv : Converges (fun s x ↦ cond (p s x) (1 : ℕ) 0) (A.indicator 1))
    (hbnd : ∀ S, mindChangesUpTo p S e ≤ bound) :
    ∃ (M S₁ : ℕ), (e ∈ A ↔ Odd M) ∧ ∀ S, S₁ ≤ S → clampedDiagCount c bound S e = 1 + M := by
  obtain ⟨t₀, ht₀⟩ := converges_cond_indicator_iff.1 hconv e
  let M := mindChangesUpTo p t₀ e
  have hM_le : M ≤ bound := hbnd t₀
  have hstab_mc : ∀ t, t₀ ≤ t → mindChangesUpTo p t e = M :=
    mindChangesUpTo_eq_of_forall_ge p e fun t ht ↦ by
      have h₁ := ht₀ (t + 1) (ht.trans t.le_succ); have h₂ := ht₀ t ht
      cases hp₁ : p (t + 1) e <;> cases hp₂ : p t e <;> simp_all
  choose kf hkf using fun j : Fin (t₀ + 1) ↦ Nat.Partrec.Code.evaln_complete.1
    (by simp [hc j] : cond (p j e) 1 0 ∈ c.eval (Nat.pair j e))
  let k₀ := Finset.univ.sup kf
  refine ⟨M, max k₀ (t₀ + 1), ?_, fun S hS ↦ ?_⟩
  · rw [← ht₀ t₀ le_rfl, eq_true_iff_odd_mindChangesUpTo_of_zero_eq_false h0 t₀]
  · let L := haltPrefixAux (fun j ↦ (c.evaln S (Nat.pair j e)).isSome) S
    have hL_ge : t₀ + 1 ≤ L := le_haltPrefixAux_of_forall_lt _ (fun j hj ↦
      Option.isSome_iff_exists.2 ⟨_, Nat.Partrec.Code.evaln_mono ((Finset.le_sup
        (Finset.mem_univ (⟨j, hj⟩ : Fin (t₀ + 1)))).trans ((le_max_left _ _).trans hS))
        (hkf ⟨j, hj⟩)⟩) ((le_max_right _ _).trans hS)
    have hbit_eq : ∀ j < L, evalBit c S e j = p j e := fun j hj ↦ by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (haltPrefixAux_spec _ S j hj)
      have hv_eval := Nat.Partrec.Code.evaln_sound hv
      rw [hc j, Part.mem_some_iff] at hv_eval; subst hv_eval
      rw [evalBit, Option.mem_def.1 hv]; cases p j e <;> rfl
    have hguard : (L == 0 || evalBit c S e 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨by omega, (hbit_eq 0 (by omega)).trans h0⟩
    have hsc : mindChangesUpTo (fun j (_ : Unit) ↦ evalBit c S e j) (L - 1) () = M := by
      rw [mindChangesUpTo_unit_congr fun j hj ↦ hbit_eq j (by omega)]
      exact (by simp only [mindChangesUpTo_def]; rfl :
        mindChangesUpTo (fun j (_ : Unit) ↦ p j e) (L - 1) () = mindChangesUpTo p (L - 1) e).trans
        (hstab_mc (L - 1) (by omega))
    change cond (L == 0 || evalBit c S e 0) 0
      (min (bound + 1) (1 + mindChangesUpTo (fun j (_ : Unit) ↦ evalBit c S e j) (L - 1) ())) =
        1 + M
    rw [hguard, Bool.cond_false, hsc]; omega

private theorem exists_diag_set_of_primrec_counter {K : ℕ → ℕ → ℕ} {b : ℕ → ℕ}
    (hK : Primrec₂ K) (hmono : ∀ e, Monotone (fun S ↦ K S e)) (hle : ∀ S e, K S e ≤ b e) :
    ∃ D : Set ℕ, Computable₂ (fun S e ↦ decide (Odd (K S e))) ∧
      Converges (fun s e ↦ cond (decide (Odd (K s e))) (1 : ℕ) 0) (D.indicator 1) ∧
      HasMindChangeBound (fun S e ↦ decide (Odd (K S e))) b := by
  have hbnd : HasMindChangeBound (fun S e ↦ decide (Odd (K S e))) b :=
    hasMindChangeBound_iff.2 fun e S ↦ by
      have := hle S e
      exact (mindChangesUpTo_map_le (fun m ↦ decide (Odd m)) K S e).trans
        ((mindChangesUpTo_le_sub_of_monotone hmono S e).trans (by omega))
  obtain ⟨g, hg⟩ := hbnd.exists_converges
  refine ⟨{e | g e = true}, (primrec_decide_odd.comp hK).to_comp,
    converges_cond_indicator_iff.2 fun e ↦ ?_, hbnd⟩
  obtain ⟨s₀, hs₀⟩ := converges_iff_forall_exists.1 hg e
  exact ⟨s₀, fun s hs ↦ by simp [hs₀ s hs]⟩

private theorem diag_parity_contradiction {K : ℕ → ℕ → ℕ} {D : Set ℕ} {e M S₀ : ℕ}
    (hconv : Converges (fun s x ↦ cond (decide (Odd (K s x))) (1 : ℕ) 0) (D.indicator 1))
    (hMe : e ∈ D ↔ Odd M) (hK : ∀ S, S₀ ≤ S → K S e = 1 + M) : False := by
  obtain ⟨S₂, hS₂⟩ := converges_cond_indicator_iff.1 hconv e
  let S := max S₀ S₂
  have hodd_diag : Odd (1 + M) ↔ Odd M :=
    (by simp [hK S (le_max_left _ _)] : Odd (1 + M) ↔ decide (Odd (K S e)) = true).trans
      ((hS₂ S (le_max_right _ _)).trans hMe)
  rw [Nat.odd_iff, Nat.odd_iff] at hodd_diag; omega

/-- **Strictness of Ershov's Finite Difference Hierarchy.** For every `n : ℕ`, there exists a set
`D : Set ℕ` with `IsNCE (n + 1) D` and `¬ IsNCE n D`. -/
theorem exists_isNCE_succ_and_not_isNCE (n : ℕ) : ∃ D : Set ℕ, IsNCE (n + 1) D ∧ ¬ IsNCE n D := by
  let K : ℕ → ℕ → ℕ := fun S e ↦ clampedDiagCount (ofNat Nat.Partrec.Code e) n S e
  have hK_prim : Primrec₂ K := primrec_clampedDiagCount.comp <|
    (((Primrec.ofNat Nat.Partrec.Code).comp Primrec.snd).pair (Primrec.const n)).pair
      (Primrec.fst.pair Primrec.snd)
  obtain ⟨D, hd_comp, hconv, hbnd⟩ := exists_diag_set_of_primrec_counter (b := fun _ ↦ n + 1)
    hK_prim (fun e _ _ h ↦ clampedDiagCount_mono _ n h e) (fun S e ↦ clampedDiagCount_le _ n S e)
  refine ⟨D, ⟨_, hd_comp, fun e ↦ by simp [K, clampedDiagCount_zero, Nat.odd_iff], hconv, hbnd⟩, ?_⟩
  rintro ⟨p, hp, h0p, hconvp, hbndp⟩
  obtain ⟨c, hc⟩ := exists_code_of_computable_bool p hp
  let e := encode c
  have hce : ofNat Nat.Partrec.Code e = c := by simp [e]
  obtain ⟨M, S₁, hMe, hK_eq⟩ := eventually_clampedDiagCount_eq (c := ofNat Nat.Partrec.Code e)
    (bound := n) (fun j ↦ by rw [hce]; exact hc j e) (h0p e) hconvp (fun S ↦ hbndp e S)
  exact diag_parity_contradiction hconv hMe hK_eq

/-- **Strictness below `Δ⁰₂`.** There exists `D : Set ℕ` Turing reducible to `(∅ : Set ℕ).jump`
with `¬ IsOmegaCE D`. -/
theorem exists_turingReducible_jump_empty_and_not_isOmegaCE :
    ∃ D : Set ℕ, TuringReducible D.oracle (∅ : Set ℕ).jump.oracle ∧ ¬ IsOmegaCE D := by
  classical
  let K : ℕ → ℕ → ℕ := fun S e ↦ match (ofNat Nat.Partrec.Code e.unpair.2).evaln S e with
    | none => 0 | some B => clampedDiagCount (ofNat Nat.Partrec.Code e.unpair.1) B S e
  have hK_prim : Primrec₂ K := by
    have hev := Nat.Partrec.Code.primrec_evaln.comp <|
      ((@Primrec.fst ℕ ℕ _ _).pair ((Primrec.ofNat Nat.Partrec.Code).comp
        (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))).pair Primrec.snd
    have hsome : Primrec₂ fun (q : ℕ × ℕ) (B : ℕ) ↦
        clampedDiagCount (ofNat Nat.Partrec.Code q.2.unpair.1) B q.1 q.2 :=
      primrec_clampedDiagCount.comp <|
        (((Primrec.ofNat Nat.Partrec.Code).comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst)))).pair
          Primrec.snd).pair ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.fst))
    refine (Primrec.option_casesOn hev (Primrec.const 0) hsome).of_eq fun ⟨S, e⟩ ↦ ?_
    dsimp only [K]; cases (ofNat Nat.Partrec.Code e.unpair.2).evaln S e <;> rfl
  have hK_mono : ∀ e, Monotone (fun S ↦ K S e) := fun e S S' hSS' ↦ by
    dsimp only [K]; cases h : (ofNat Nat.Partrec.Code e.unpair.2).evaln S e with
    | none => exact Nat.zero_le _
    | some B =>
      rw [Option.mem_def.1 (Nat.Partrec.Code.evaln_mono hSS' (Option.mem_def.2 h))]
      exact clampedDiagCount_mono _ B hSS' e
  have hK_le : ∀ S e, K S e ≤ ((ofNat Nat.Partrec.Code e.unpair.2).eval e).getOrElse 0 + 1 :=
    fun S e ↦ by
      dsimp only [K]; cases h : (ofNat Nat.Partrec.Code e.unpair.2).evaln S e with
      | none => exact Nat.zero_le _
      | some B =>
        rw [Part.eq_some_iff.2 (Nat.Partrec.Code.evaln_sound (Option.mem_def.2 h)),
          Part.getOrElse_some]
        exact clampedDiagCount_le _ B S e
  obtain ⟨D, hd_comp, hconv, -⟩ := exists_diag_set_of_primrec_counter hK_prim hK_mono hK_le
  refine ⟨D, hconv.turingReducible_jump_empty
    (Computable.cond hd_comp (Computable.const 1) (Computable.const 0)), fun hD ↦ ?_⟩
  obtain ⟨p, b, hp, hb, h0p, hconvp, hbndp⟩ := isOmegaCE_iff_exists_zero_false.1 hD
  obtain ⟨cp, hcp⟩ := exists_code_of_computable_bool p hp
  obtain ⟨cb, hcb⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hb.partrec)
  let e := Nat.pair (encode cp) (encode cb)
  have hcp_e : ofNat Nat.Partrec.Code e.unpair.1 = cp := by simp [e]
  obtain ⟨S₀, hS₀⟩ := Nat.Partrec.Code.evaln_complete.1
    (by simp [e, hcb] : b e ∈ (ofNat Nat.Partrec.Code e.unpair.2).eval e)
  obtain ⟨M, S₁, hMe, hK_eq⟩ := eventually_clampedDiagCount_eq
    (c := ofNat Nat.Partrec.Code e.unpair.1) (bound := b e)
    (fun j ↦ by rw [hcp_e]; exact hcp j e) (h0p e) hconvp (fun S ↦ hbndp e S)
  refine diag_parity_contradiction hconv hMe (S₀ := max S₀ S₁) fun S hS ↦ ?_
  have hev_S : (ofNat Nat.Partrec.Code e.unpair.2).evaln S e = some (b e) :=
    Option.mem_def.1 (Nat.Partrec.Code.evaln_mono ((le_max_left _ _).trans hS) hS₀)
  dsimp only [K]; rw [hev_S]; exact hK_eq S ((le_max_right _ _).trans hS)
end PaperLib.Approximation
