module

public import PaperLib.Computability.Complexity.PolynomialHierarchy

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fixed-Width One-Hot Alphabet Encoding and Space-Bounded Step Limits

Internal infrastructure for universal binary $\mathrm{PSPACE}$-hardness: space-bounded multi-stack
reachability (`Computability.PSPACEHardnessInternal.ReachesInSpace`), fixed-width one-hot binary
word encoding and linear-time multi-stack decoding (`wordBits`, `decodeWord`,
`computableInPolyTime_wordBits`, `computableInPolyTime_decodeWord`), and the exponential
configuration-counting step bound (`tm2OutputsInSpace_steps_le`) for space-bounded `Turing.FinTM2`
computations.

## Main declarations

- `Computability.PSPACEHardnessInternal.ReachesInSpace`,
  `Computability.PSPACEHardnessInternal.iterate_bind_some_step`
- `Computability.PSPACEHardnessInternal.wordBits`,
  `Computability.PSPACEHardnessInternal.decodeWord`,
  `Computability.PSPACEHardnessInternal.computableInPolyTime_wordBits`,
  `Computability.PSPACEHardnessInternal.computableInPolyTime_decodeWord`
- `Computability.PSPACEHardnessInternal.tm2OutputsInSpace_steps_le`

## References

* Kuize Zhang, *A remark on diagnosability verification*, arXiv:2606.07701 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability.PSPACEHardnessInternal

open Turing StateTransition

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with | zero => rfl | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma iterate_bind_some_step {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

lemma exists_iterate_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d :=
  let ⟨s, hs, hev⟩ := h
  ⟨s + 1, Nat.add_le_add_right hs 1, by rw [iterate_bind_some_step f s hstep, hev]⟩

lemma exists_iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c :=
  let ⟨s₁, hs₁, hev₁⟩ := h₁; let ⟨s₂, hs₂, hev₂⟩ := h₂
  ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

/-- Package an explicit step-bounded halting execution of `tm` into `TM2OutputsInTime`. -/
noncomputable def outputsInTimeOfExists (tm : FinTM2)
    (L : List (tm.Γ tm.k₀)) (L' : List (tm.Γ tm.k₁)) (t : ℕ) (c₀ c₁ : tm.Cfg)
    (hc₀ : c₀.l = some tm.main ∧ c₀.var = tm.initialState ∧ c₀.stk tm.k₀ = L ∧
      ∀ k, k ≠ tm.k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = tm.initialState ∧ c₁.stk tm.k₁ = L' ∧
      ∀ k, k ≠ tm.k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step tm.m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime tm L (some L') t := by
  have hinit : initList tm L = c₀ := cfg_ext hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = tm.k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : haltList tm L' = c₁ := cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = tm.k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step tm.m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

lemma iterate_halt_add {tm : FinTM2} {c₀ : TM2.Cfg tm.Γ tm.Λ tm.σ}
    {out : List (tm.Γ tm.k₁)} {s : ℕ}
    (hs : (flip bind (TM2.step tm.m))^[s] (some c₀) = some (haltList tm out)) (k : ℕ) :
    (flip bind (TM2.step tm.m))^[s + k] (some c₀) =
      if k = 0 then some (haltList tm out) else none := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [show s + (k + 1) = (s + k) + 1 by omega, Function.iterate_succ_apply', ih]; cases k <;> rfl

lemma tm2_halt_unique {tm : FinTM2} {c₀ : TM2.Cfg tm.Γ tm.Λ tm.σ}
    {u₁ u₂ : List (tm.Γ tm.k₁)} {s₁ s₂ : ℕ}
    (h₁ : (flip bind (TM2.step tm.m))^[s₁] (some c₀) = some (haltList tm u₁))
    (h₂ : (flip bind (TM2.step tm.m))^[s₂] (some c₀) = some (haltList tm u₂)) : u₁ = u₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · have h := iterate_halt_add h₁ (s₂ - s₁)
    rw [show s₁ + (s₂ - s₁) = s₂ by omega, h₂, ite_eq_right (by omega)] at h; cases h
  · simpa [haltList] using
      congrArg (fun c : tm.Cfg ↦ c.stk tm.k₁) (Option.some.inj (h₁.symm.trans h₂))
  · have h := iterate_halt_add h₂ (s₁ - s₂)
    rw [show s₂ + (s₁ - s₂) = s₁ by omega, h₁, ite_eq_right (by omega)] at h; cases h

/-- Space-bounded multi-stack reachability `c₁ →* c₂` within total stack space `S`. -/
def ReachesInSpace {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type} {Λ σ : Type}
    (M : Λ → TM2.Stmt Γ Λ σ) (c₁ c₂ : TM2.Cfg Γ Λ σ) (S : ℕ) : Prop :=
  ∃ steps : ℕ, (flip bind (TM2.step M))^[steps] (some c₁) = some c₂ ∧
    ∀ t ≤ steps, ∀ c, (flip bind (TM2.step M))^[t] (some c₁) = some c → c.totalSpace ≤ S

lemma ReachesInSpace.refl {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    {Λ σ : Type} {M : Λ → TM2.Stmt Γ Λ σ} {c : TM2.Cfg Γ Λ σ} {S : ℕ} (hc : c.totalSpace ≤ S) :
    ReachesInSpace M c c S :=
  ⟨0, rfl, fun _ ht _ heq ↦ by
    obtain rfl := Nat.eq_zero_of_le_zero ht; obtain rfl := Option.some.inj heq; exact hc⟩

lemma ReachesInSpace.mono {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    {Λ σ : Type} {M : Λ → TM2.Stmt Γ Λ σ} {c₁ c₂ : TM2.Cfg Γ Λ σ} {S₁ S₂ : ℕ}
    (h : ReachesInSpace M c₁ c₂ S₁) (hS : S₁ ≤ S₂) : ReachesInSpace M c₁ c₂ S₂ :=
  let ⟨s, hs, hsp⟩ := h; ⟨s, hs, fun t ht c hc ↦ (hsp t ht c hc).trans hS⟩

lemma ReachesInSpace.step {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    {Λ σ : Type} {M : Λ → TM2.Stmt Γ Λ σ} {c₁ c' c₂ : TM2.Cfg Γ Λ σ} {S : ℕ}
    (hc₁ : c₁.totalSpace ≤ S) (hstep : TM2.step M c₁ = some c')
    (hrest : ReachesInSpace M c' c₂ S) : ReachesInSpace M c₁ c₂ S := by
  rcases hrest with ⟨s, hs, hsp⟩
  refine ⟨s + 1, by rw [iterate_bind_some_step _ s hstep, hs], fun t ht c hc ↦ ?_⟩
  cases t with
  | zero => obtain rfl := Option.some.inj hc; exact hc₁
  | succ t => rw [iterate_bind_some_step _ t hstep] at hc; exact hsp t (by omega) c hc

lemma ReachesInSpace.step1 {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    {Λ σ : Type} {M : Λ → TM2.Stmt Γ Λ σ} {c₁ c₂ : TM2.Cfg Γ Λ σ} {S : ℕ}
    (hc₁ : c₁.totalSpace ≤ S) (hc₂ : c₂.totalSpace ≤ S) (hstep : TM2.step M c₁ = some c₂) :
    ReachesInSpace M c₁ c₂ S := ReachesInSpace.step hc₁ hstep (ReachesInSpace.refl hc₂)

lemma ReachesInSpace.trans {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    {Λ σ : Type} {M : Λ → TM2.Stmt Γ Λ σ} {c₁ c₂ c₃ : TM2.Cfg Γ Λ σ} {S : ℕ}
    (h₁ : ReachesInSpace M c₁ c₂ S) (h₂ : ReachesInSpace M c₂ c₃ S) : ReachesInSpace M c₁ c₃ S := by
  rcases h₁ with ⟨s₁, hs₁, hsp₁⟩; rcases h₂ with ⟨s₂, hs₂, hsp₂⟩
  refine ⟨s₂ + s₁, by rw [Function.iterate_add_apply, hs₁, hs₂], fun t ht c hc ↦ ?_⟩
  by_cases hle : t ≤ s₁
  · exact hsp₁ t hle c hc
  · rw [show t = (t - s₁) + s₁ by omega, Function.iterate_add_apply, hs₁] at hc
    exact hsp₂ (t - s₁) (by omega) c hc

lemma reachesInSpace_congr_right {K : Type} [DecidableEq K] [Fintype K] {Γ : K → Type}
    {Λ σ : Type} {M : Λ → TM2.Stmt Γ Λ σ} {c₁ c₂ c₂' : TM2.Cfg Γ Λ σ} {S : ℕ}
    (h : ReachesInSpace M c₁ c₂ S) (heq : c₂ = c₂') : ReachesInSpace M c₁ c₂' S :=
  heq ▸ h

lemma tm2OutputsInSpace_congr {tm : FinTM2} {L₁ L₂ : List (tm.Γ tm.k₀)}
    {R₁ R₂ : Option (List (tm.Γ tm.k₁))} {S : ℕ}
    (h : TM2OutputsInSpace tm L₁ R₁ S) (hL : L₁ = L₂) (hR : R₁ = R₂) :
    TM2OutputsInSpace tm L₂ R₂ S :=
  hL ▸ hR ▸ h

lemma sum_length_update {K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*}
    (stk : ∀ k, List (Γ k)) (k₀ : K) (u : List (Γ k₀)) :
    (∑ k, (Function.update stk k₀ u k).length) + (stk k₀).length =
      (∑ k, (stk k).length) + u.length := by
  have h1 := Finset.add_sum_erase Finset.univ (fun k ↦ (stk k).length) (Finset.mem_univ k₀)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun k ↦ (Function.update stk k₀ u k).length) (Finset.mem_univ k₀)
  have her : ∑ k ∈ Finset.univ.erase k₀, (Function.update stk k₀ u k).length =
      ∑ k ∈ Finset.univ.erase k₀, (stk k).length :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  simp only [Function.update_self] at h2; omega

lemma sum_length_stepAux_le {K : Type*} [DecidableEq K] [Fintype K] {Γ : K → Type*}
    {Λ σ : Type*} (s : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    (∑ k : K, ((TM2.stepAux s v S).stk k).length) ≤ (∑ k : K, (S k).length) + s.pushBound := by
  induction s generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, TM2.Stmt.pushBound_push]
    have := sum_length_update S k (f v :: S k); simp at this; exact (ih v _).trans (by omega)
  | peek _ _ q ih => simpa [TM2.stepAux] using ih _ S
  | pop k f q ih =>
    simp only [TM2.stepAux, TM2.Stmt.pushBound_pop]
    have := sum_length_update S k (S k).tail
    have htail : (S k).tail.length ≤ (S k).length := by cases S k <;> simp
    exact (ih _ _).trans (by omega)
  | load _ q ih => simpa [TM2.stepAux] using ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, TM2.Stmt.pushBound_branch]
    cases c v <;> [exact (ih₂ v S).trans (by omega); exact (ih₁ v S).trans (by omega)]
  | goto _ | halt => simp [TM2.stepAux]

/-! #### Fixed-Width One-Hot Binary Encoding and Decoding of Finite Alphabets -/

/-- Fixed-width one-hot binary bit-list of length `Fintype.card αΓ` for a symbol `c : αΓ`. -/
noncomputable def symBits {αΓ : Type} [Fintype αΓ] (c : αΓ) : List Bool :=
  (List.range (Fintype.card αΓ)).map (fun k ↦ decide (k = (Fintype.equivFin αΓ c).val))

/-- Fixed-width one-hot binary encoding of a finite-alphabet word `xs : List αΓ`. -/
noncomputable def wordBits {αΓ : Type} [Fintype αΓ] (xs : List αΓ) : List Bool :=
  xs.flatMap symBits

private def chunkAt {αΓ : Type} (g : αΓ → ℕ → Bool) : ℕ → List αΓ × ℕ → List Bool
  | 0, _ => []
  | k + 1, p => chunkAt g k p ++ [(p.1.map (fun c ↦ g c k)).getD p.2 false]

private lemma chunkAt_eq_map {αΓ : Type} (g : αΓ → ℕ → Bool) (k : ℕ) (xs : List αΓ) (i : ℕ) :
    chunkAt g k (xs, i) = (List.range k).map (fun r ↦ (xs.map (fun c ↦ g c r)).getD i false) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [chunkAt, ih, List.range_succ, List.map_append]; rfl

private lemma flatMap_chunkAt_eq {αΓ : Type} (g : αΓ → ℕ → Bool) (w : ℕ) (xs : List αΓ) :
    (List.range xs.length).flatMap (fun i ↦ chunkAt g w (xs, i)) =
      xs.flatMap (fun c ↦ (List.range w).map (g c)) := by
  induction xs with
  | nil => simp
  | cons c cs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_cons]
    congr 1
    · rw [chunkAt_eq_map]; exact List.map_congr_left fun r _ ↦ rfl
    · rw [List.flatMap_map]; refine (List.flatMap_congr fun i _ ↦ ?_).trans ih
      simp only [chunkAt_eq_map, List.map_cons, List.getD_cons_succ]

private lemma computableInPolyTime_chunkAt {αΓ : Type} [Finite αΓ] (g : αΓ → ℕ → Bool) (k : ℕ) :
    ComputableInPolyTime (encodeProdList (id : List αΓ → List αΓ) unaryUnit)
      (id : List Bool → List Bool) (chunkAt g k) := by
  let _ : Fintype αΓ := Fintype.ofFinite αΓ
  let enc := encodeProdList (id : List αΓ → List αΓ) unaryUnit
  induction k with
  | zero => exact computableInPolyTime_const enc (id : List Bool → List Bool) []
  | succ k ih =>
    have hmap := (computableInPolyTime_fst (id : List αΓ → List αΓ) unaryUnit).comp
      (computableInPolyTime_map (fun c ↦ g c k))
    have hget := (hmap.prodMk (computableInPolyTime_snd (id : List αΓ → List αΓ) unaryUnit)).comp
      computableInPolyTime_list_getD
    exact (ih.prodMk (hget.comp computableInPolyTime_list_encodeBool_to_list)).comp
      computableInPolyTime_list_append

lemma computableInPolyTime_wordBits {α αΓ : Type} [Fintype αΓ] (ea : α → List αΓ) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ wordBits (ea x)) := by
  let g : αΓ → ℕ → Bool := fun c k ↦ decide (k = (Fintype.equivFin αΓ c).val)
  have hea : ComputableInPolyTime ea (id : List αΓ → List αΓ) ea :=
    (computableInPolyTime_id (id : List αΓ → List αΓ)).reencode fun _ ↦ rfl
  have harg := ((computableInPolyTime_fst ea unaryUnit).comp hea).prodMk
    (computableInPolyTime_snd ea unaryUnit)
  exact ((computableInPolyTime_length ea).build_flatMap_bool
    (harg.comp (computableInPolyTime_chunkAt g (Fintype.card αΓ)))).of_eq fun x ↦
    flatMap_chunkAt_eq g (Fintype.card αΓ) (ea x)

/-- Linear-time decoder loop unpacking fixed-width `N`-bit one-hot chunks into symbols. -/
def oneHotLoop {αΓ : Type} (N : ℕ) (hN : 0 < N) (dec : Fin N → αΓ)
    (acc : List αΓ) (hit : Fin N) (k : Fin N) : List Bool → List αΓ
  | [] => acc
  | b :: bs =>
    let hit' := if b then k else hit
    if hk : k.val + 1 < N then oneHotLoop N hN dec acc hit' ⟨k.val + 1, hk⟩ bs
    else oneHotLoop N hN dec (dec hit' :: acc) ⟨0, hN⟩ ⟨0, hN⟩ bs

private lemma oneHotLoop_range_aux {αΓ : Type} (N : ℕ) (hN : 0 < N) (dec : Fin N → αΓ)
    (m : Fin N) (acc : List αΓ) (rest : List Bool) :
    ∀ (d j : ℕ) (hj : j < N) (_hjd : j + d + 1 = N) (hit : Fin N),
      (m.val < j → hit = m) →
      oneHotLoop N hN dec acc hit ⟨j, hj⟩
        ((List.range (d + 1)).map (fun r ↦ decide (j + r = m.val)) ++ rest) =
      oneHotLoop N hN dec (dec m :: acc) ⟨0, hN⟩ ⟨0, hN⟩ rest := by
  intro d; induction d with
  | zero =>
    intro j hj _hjd hit hhit
    rw [List.range_one, List.map_singleton, Nat.add_zero, List.singleton_append, oneHotLoop,
      dite_eq_right_of_eq_false (eq_false (Nat.not_lt.mpr (by dsimp only; omega)))]
    by_cases hjm : j = m.val
    · have : (⟨j, hj⟩ : Fin N) = m := Fin.ext hjm; rw [this]; simp [hjm]
    · have hm := m.isLt; simp [hjm, hhit (by omega)]
  | succ d ih =>
    intro j hj _hjd hit hhit
    have hj1 : j + 1 < N := by omega
    rw [List.range_succ_eq_map, List.map_cons, List.cons_append, oneHotLoop,
      dite_eq_left_of_eq_true (eq_true hj1)]
    have htail : ((List.range (d + 1)).map Nat.succ).map (fun r ↦ decide (j + r = m.val)) =
        (List.range (d + 1)).map (fun r ↦ decide ((j + 1) + r = m.val)) := by
      rw [List.map_map]; refine List.map_congr_left fun r _ ↦ ?_
      simp only [Function.comp_apply, decide_eq_decide]; omega
    rw [Nat.add_zero, htail]
    refine ih (j + 1) hj1 (by omega) (if decide (j = m.val) then ⟨j, hj⟩ else hit) fun hlt ↦ ?_
    by_cases hjm : j = m.val
    · have : (⟨j, hj⟩ : Fin N) = m := Fin.ext hjm; rw [this]; simp [hjm]
    · simp [hjm, hhit (by omega)]

/-- Decode a binary list of one-hot chunks back into `List αΓ` (left-inverse to `wordBits`). -/
noncomputable def decodeWord {αΓ : Type} [Fintype αΓ] (s : List Bool) : List αΓ :=
  let N := Fintype.card αΓ
  if hN : 0 < N then (oneHotLoop N hN (Fintype.equivFin αΓ).symm [] ⟨0, hN⟩ ⟨0, hN⟩ s).reverse
  else []

lemma decodeWord_wordBits {αΓ : Type} [Fintype αΓ] (a₀ : αΓ) (u : List αΓ) :
    decodeWord (wordBits u) = u := by
  let N := Fintype.card αΓ; have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨a₀⟩
  let dec : Fin N → αΓ := (Fintype.equivFin αΓ).symm
  have haux : ∀ (xs acc : List αΓ),
      oneHotLoop N hN dec acc ⟨0, hN⟩ ⟨0, hN⟩ (wordBits xs) = xs.reverse ++ acc := by
    intro xs; induction xs with
    | nil => intro acc; rfl
    | cons c cs ih =>
      intro acc
      have h1 := oneHotLoop_range_aux N hN dec (Fintype.equivFin αΓ c) acc (wordBits cs)
        (N - 1) 0 hN (by omega) ⟨0, hN⟩ (fun h ↦ by simp at h)
      have hrng : (List.range ((N - 1) + 1)).map
          (fun r ↦ decide (0 + r = (Fintype.equivFin αΓ c).val)) = symBits c := by
        rw [Nat.sub_add_cancel hN]; exact List.map_congr_left fun r _ ↦ by simp
      rw [hrng] at h1
      change oneHotLoop N hN dec acc ⟨0, hN⟩ ⟨0, hN⟩ (symBits c ++ wordBits cs) = _
      rw [h1]; simpa [dec, List.reverse_cons, List.append_assoc] using ih (c :: acc)
  dsimp only [decodeWord]
  rw [dite_eq_left_of_eq_true (eq_true hN), haux u [], List.append_nil, List.reverse_reverse]

private abbrev decWordΓ (αΓ : Type) : Fin 3 → Type | 0 => Bool | 1 | 2 => αΓ

private abbrev decWordσ (αΓ : Type) (N : ℕ) := Option (Bool ⊕ αΓ) × Fin N × Fin N

private def decWordProg {αΓ : Type} (a₀ : αΓ) (N : ℕ) (hN : 0 < N) (dec : Fin N → αΓ) :
    Bool → TM2.Stmt (decWordΓ αΓ) Bool (decWordσ αΓ N)
  | false =>
    .pop 0 (fun s o ↦ (o.map Sum.inl, s.2.1, s.2.2))
      (.branch (fun s ↦ s.1.isSome)
        (.branch (fun s ↦ decide (s.2.2.val + 1 < N))
          (.load (fun s ↦
            let b := match s.1 with | some (.inl b) => b | _ => false
            (none, if b then s.2.2 else s.2.1,
              if hk : s.2.2.val + 1 < N then ⟨s.2.2.val +
                  1, hk⟩ else ⟨0, hN⟩)) (.goto fun _ ↦ false))
          (.push 1 (fun s ↦
            let b := match s.1 with | some (.inl b) => b | _ => false
            dec (if b then s.2.2 else s.2.1))
            (.load (fun _ ↦ (none, ⟨0, hN⟩, ⟨0, hN⟩)) (.goto fun _ ↦ false))))
        (.load (fun _ ↦ (none, ⟨0, hN⟩, ⟨0, hN⟩)) (.goto fun _ ↦ true)))
  | true =>
    .pop 1 (fun s o ↦ (o.map Sum.inr, s.2.1, s.2.2))
      (.branch (fun s ↦ match s.1 with | some (.inr _) => true | _ => false)
        (.push 2 (fun s ↦ match s.1 with | some (.inr x) => x | _ => a₀)
          (.load (fun s ↦ (none, s.2.1, s.2.2)) (.goto fun _ ↦ true)))
        (.load (fun _ ↦ (none, ⟨0, hN⟩, ⟨0, hN⟩)) .halt))

private def decWordTM {αΓ : Type} [Fintype αΓ] (a₀ : αΓ) (N : ℕ) (hN : 0 < N) (dec : Fin N → αΓ) :
    FinTM2 where
  K := Fin 3; k₀ := 0; k₁ := 2; Γ := decWordΓ αΓ; Λ := Bool; main := false
  σ := decWordσ αΓ N; initialState := (none, ⟨0, hN⟩, ⟨0, hN⟩)
  Γk₀Fin := inferInstanceAs (Fintype Bool); m := decWordProg a₀ N hN dec

lemma computableInPolyTime_decodeWord {αΓ : Type} [Fintype αΓ] (a₀ : αΓ) :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List αΓ → List αΓ) decodeWord := by
  let N := Fintype.card αΓ; have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨a₀⟩
  let dec : Fin N → αΓ := (Fintype.equivFin αΓ).symm
  let prog := decWordProg a₀ N hN dec
  let cfg (l : Option Bool) (u₀ : List Bool) (u₁ u₂ : List αΓ) (hit k : Fin N) :
      TM2.Cfg (decWordΓ αΓ) Bool (decWordσ αΓ N) :=
    ⟨l, (none, hit, k), fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩
  have hphase0 : ∀ (s : List Bool) (acc : List αΓ) (hit k : Fin N),
      ∃ t ≤ s.length + 1,
        (flip bind (TM2.step prog))^[t] (some (cfg (some false) s acc [] hit k)) =
          some (cfg (some true) [] (oneHotLoop N hN dec acc hit k s) [] ⟨0, hN⟩ ⟨0, hN⟩) := by
    intro s; induction s with
    | nil =>
      intro acc hit k; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (prog false) _ _) = _
      simp only [prog, decWordProg, TM2.stepAux, cfg, List.head?_nil, Option.map_none,
        Option.isSome_none, Bool.cond_false, List.tail_nil]
      exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
    | cons b bs ih =>
      intro acc hit k; rw [List.length_cons, Nat.add_right_comm]; dsimp only [oneHotLoop]
      by_cases hk : k.val + 1 < N
      · rw [dite_eq_left_of_eq_true (eq_true hk)]
        refine exists_iterate_step ?_ (ih acc (if b then k else hit) ⟨k.val + 1, hk⟩)
        change some (TM2.stepAux (prog false) _ _) = _
        simp only [prog, decWordProg, TM2.stepAux, cfg, List.head?_cons, Option.map_some,
          Option.isSome_some, decide_eq_true hk, Bool.cond_true, dite_eq_left_of_eq_true
          (eq_true hk), List.tail_cons]
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
      · rw [dite_eq_right_of_eq_false (eq_false hk)]
        refine exists_iterate_step ?_ (ih (dec (if b then k else hit) :: acc) ⟨0, hN⟩ ⟨0, hN⟩)
        change some (TM2.stepAux (prog false) _ _) = _
        simp only [prog, decWordProg, TM2.stepAux, cfg, List.head?_cons, Option.map_some,
          Option.isSome_some, decide_eq_false hk, Bool.cond_false, List.tail_cons]
        exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
  have hphase1 : ∀ (u₁ u₂ : List αΓ),
      ∃ t ≤ u₁.length + 1,
        (flip bind (TM2.step prog))^[t] (some (cfg (some true) [] u₁ u₂ ⟨0, hN⟩ ⟨0, hN⟩)) =
          some (cfg none [] [] (u₁.reverse ++ u₂) ⟨0, hN⟩ ⟨0, hN⟩) := by
    intro u₁; induction u₁ with
    | nil =>
      intro u₂; refine exists_iterate_step ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (prog true) _ _) = _
      simp only [prog, decWordProg, TM2.stepAux, cfg, List.head?_nil,
        Option.map_none, List.tail_nil]
      exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
    | cons x xs ih =>
      intro u₂; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      refine exists_iterate_step ?_ (ih (x :: u₂))
      change some (TM2.stepAux (prog true) _ _) = _
      simp only [prog, decWordProg, TM2.stepAux, cfg, List.head?_cons,
        Option.map_some, List.tail_cons]
      exact congrArg some (cfg_ext rfl rfl fun i ↦ by fin_cases i <;> rfl)
  have hlen_aux : ∀ (bs : List Bool) (acc : List αΓ) (hit k : Fin N),
      (oneHotLoop N hN dec acc hit k bs).length ≤ acc.length + bs.length := by
    intro bs; induction bs with
    | nil => intro acc _ _; simp [oneHotLoop]
    | cons b bs ih =>
      intro acc hit k; dsimp only [oneHotLoop]
      by_cases hk : k.val + 1 < N
      · rw [dite_eq_left_of_eq_true (eq_true hk)]
        exact (ih _ _ _).trans (by simp)
      · rw [dite_eq_right_of_eq_false (eq_false hk)]
        exact (ih _ _ _).trans (by simp; omega)
  refine computableInPolyTime_iff.mpr ⟨{
    tm := decWordTM a₀ N hN dec, inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl αΓ,
    time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2,
    outputsFun := fun s ↦ by
      have hp0 := hphase0 s [] ⟨0, hN⟩ ⟨0, hN⟩
      have hp1 := hphase1 (oneHotLoop N hN dec [] ⟨0, hN⟩ ⟨0, hN⟩ s) []
      rw [List.append_nil] at hp1
      have hlen : (oneHotLoop N hN dec [] ⟨0, hN⟩ ⟨0, hN⟩ s).length ≤ s.length := by
        simpa using hlen_aux s [] ⟨0, hN⟩ ⟨0, hN⟩
      have hdec_eq : decodeWord s = (oneHotLoop N hN dec [] ⟨0, hN⟩ ⟨0, hN⟩ s).reverse := by
        dsimp only [decodeWord]; rw [dite_eq_left_of_eq_true (eq_true hN)]
      let hex := exists_iterate_trans hp0 hp1
      have hinit : initList (decWordTM a₀ N hN dec) (s.map (Equiv.refl Bool).invFun) =
          cfg (some false) s [] [] ⟨0, hN⟩ ⟨0, hN⟩ :=
        cfg_ext rfl rfl fun i ↦ by
          fin_cases i
          · simp only [initList, decWordTM, cfg]; exact List.map_id _
          · rfl
          · rfl
      have hhalt : haltList (decWordTM a₀ N hN dec) ((decodeWord s).map (Equiv.refl αΓ).invFun) =
          cfg none [] [] (oneHotLoop N hN dec [] ⟨0, hN⟩ ⟨0, hN⟩ s).reverse ⟨0, hN⟩ ⟨0, hN⟩ := by
        rw [hdec_eq]; exact cfg_ext rfl rfl fun i ↦ by
          fin_cases i
          · rfl
          · rfl
          · simp only [haltList, decWordTM, cfg]; exact List.map_id _
      refine ⟨⟨Classical.choose hex, ?_⟩, (Classical.choose_spec hex).1.trans (by simp; omega)⟩
      change (flip bind (TM2.step prog))^[Classical.choose hex]
        (some (initList (decWordTM a₀ N hN dec) (s.map (Equiv.refl Bool).invFun))) =
        some (haltList (decWordTM a₀ N hN dec) ((decodeWord s).map (Equiv.refl αΓ).invFun))
      rw [hinit, hhalt]; exact (Classical.choose_spec hex).2 }⟩

/-! #### Space-Bounded Configuration Counting -/

/-- List of state-dependent push functions targeting stack `k` inside a `TM2.Stmt`. -/
def stmtPushed {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (k : K) :
    TM2.Stmt Γ Λ σ → List (σ → Γ k)
  | .push k' f q => if h : k' = k then (h ▸ f) :: stmtPushed k q else stmtPushed k q
  | .peek _ _ q | .pop _ _ q | .load _ q => stmtPushed k q
  | .branch _ q₁ q₂ => stmtPushed k q₁ ++ stmtPushed k q₂
  | .goto _ | .halt => []

/-- Finite list of all symbols that can ever be pushed onto stack `k` by `tm`. -/
noncomputable def pushedList (tm : FinTM2) (k : tm.K) : List (tm.Γ k) :=
  (Finset.univ : Finset tm.Λ).toList.flatMap fun l ↦
    (stmtPushed k (tm.m l)).flatMap fun f ↦ (Finset.univ : Finset tm.σ).toList.map f

/-- Reachability invariant: every symbol on non-input stacks belongs to `pushedList tm k`. -/
def ValidStk (tm : FinTM2) (S : ∀ k, List (tm.Γ k)) : Prop :=
  ∀ k : tm.K, k ≠ tm.k₀ → ∀ x ∈ S k, x ∈ pushedList tm k

private lemma validStk_stepAux (tm : FinTM2) (l : tm.Λ) (stmt : TM2.Stmt tm.Γ tm.Λ tm.σ)
    (hsub : ∀ k f, f ∈ stmtPushed k stmt → f ∈ stmtPushed k (tm.m l))
    (v : tm.σ) (S : ∀ k, List (tm.Γ k)) (hS : ValidStk tm S) :
    ValidStk tm (TM2.stepAux stmt v S).stk := by
  induction stmt generalizing v S with
  | push k' f q ih =>
    refine ih (fun k g hg ↦ hsub k g ?_) v _ fun k hk₀ x hx ↦ ?_
    · dsimp only [stmtPushed]; split_ifs <;> [exact List.mem_cons_of_mem _ hg; exact hg]
    · by_cases hk : k = k'
      · subst hk; simp only [Function.update_self, List.mem_cons] at hx
        rcases hx with rfl | hx
        · have hf : f ∈ stmtPushed k (.push k f q) := by
            dsimp only [stmtPushed]; rw [dite_eq_left_of_eq_true (eq_true rfl)]; exact .head _
          simp only [pushedList, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ,
            true_and, List.mem_map]
          exact ⟨l, f, hsub k f hf, v, rfl⟩
        · exact hS k hk₀ x hx
      · rw [Function.update_of_ne hk] at hx; exact hS k hk₀ x hx
  | peek _ _ q ih => exact ih hsub _ S hS
  | pop k' _ q ih =>
    refine ih hsub _ _ fun k hk₀ x hx ↦ ?_
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self] at hx; exact hS k hk₀ x (List.mem_of_mem_tail hx)
    · rw [Function.update_of_ne hk] at hx; exact hS k hk₀ x hx
  | load _ q ih => exact ih hsub _ S hS
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux]; cases c v
    · exact ih₂ (fun k g hg ↦ hsub k g (List.mem_append_right _ hg)) v S hS
    · exact ih₁ (fun k g hg ↦ hsub k g (List.mem_append_left _ hg)) v S hS
  | goto _ | halt => exact hS

private lemma getElem?_idxOf_of_mem {α : Type*} [DecidableEq α] {x : α} :
    ∀ {L : List α}, x ∈ L → L[L.idxOf x]? = some x
  | [], hx => by simp at hx
  | y :: ys, hx => by
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [List.idxOf_cons, beq_eq_false_iff_ne.mpr hyx, Bool.false_eq_true, ↓reduceIte,
        List.getElem?_cons_succ]
      exact getElem?_idxOf_of_mem ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx))

/-- Uniform upper bound on the number of reachable symbols per stack of `tm`. -/
noncomputable def stepBoundBase (tm : FinTM2) : ℕ :=
  max (Fintype.card (tm.Γ tm.k₀)) (Finset.univ.sup fun k ↦ (pushedList tm k).length)

/-- Encode a symbol on stack `k` into `Fin (stepBoundBase tm + 1)`. -/
noncomputable def encodeSym (tm : FinTM2) (k : tm.K) (x : tm.Γ k) :
    Fin (stepBoundBase tm + 1) := by
  by_cases hk : k = tm.k₀
  · subst hk
    exact ⟨(Fintype.equivFin (tm.Γ tm.k₀) x).val,
      (Fintype.equivFin (tm.Γ tm.k₀) x).isLt.trans_le ((le_max_left _ _).trans (Nat.le_succ _))⟩
  · classical
    exact if hx : x ∈ pushedList tm k then
      ⟨(pushedList tm k).idxOf x, (List.idxOf_lt_length_iff.mpr hx).trans_le
        ((Finset.le_sup (f := fun k' ↦ (pushedList tm k').length)
          (Finset.mem_univ k)).trans ((le_max_right _ _).trans (Nat.le_succ _)))⟩
    else ⟨stepBoundBase tm, Nat.lt_succ_self _⟩

private lemma encodeSym_injective (tm : FinTM2) (k : tm.K) {x₁ x₂ : tm.Γ k}
    (hx₁ : k ≠ tm.k₀ → x₁ ∈ pushedList tm k) (hx₂ : k ≠ tm.k₀ → x₂ ∈ pushedList tm k)
    (heq : encodeSym tm k x₁ = encodeSym tm k x₂) : x₁ = x₂ := by
  by_cases hk : k = tm.k₀
  · subst hk; simp only [encodeSym, ↓reduceDIte, Fin.mk.injEq] at heq
    exact (Fintype.equivFin (tm.Γ tm.k₀)).injective (Fin.ext heq)
  · classical
    have h1 := hx₁ hk; have h2 := hx₂ hk
    simp only [encodeSym, dite_eq_right_of_eq_false (eq_false hk),
      dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2),
      Fin.mk.injEq] at heq
    have hget : (pushedList tm k)[(pushedList tm k).idxOf x₁]? =
        (pushedList tm k)[(pushedList tm k).idxOf x₂]? := by rw [heq]
    rw [getElem?_idxOf_of_mem h1, getElem?_idxOf_of_mem h2] at hget; exact Option.some.inj hget

/-- Inject configurations of `tm` of total stack space `≤ S` into a finite product type. -/
noncomputable def encodeCfg (tm : FinTM2) (S : ℕ) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) :
    Option tm.Λ × tm.σ × (tm.K → Fin S → Option (Fin (stepBoundBase tm + 1))) :=
  (c.l, c.var, fun k i ↦
    if hi : i.val < (c.stk k).length then some (encodeSym tm k ((c.stk k)[i.val]'hi)) else none)

private lemma encodeCfg_injective (tm : FinTM2) (S : ℕ) {c₁ c₂ : TM2.Cfg tm.Γ tm.Λ tm.σ}
    (hc₁ : c₁.totalSpace ≤ S) (hc₂ : c₂.totalSpace ≤ S)
    (hv₁ : ValidStk tm c₁.stk) (hv₂ : ValidStk tm c₂.stk)
    (heq : encodeCfg tm S c₁ = encodeCfg tm S c₂) : c₁ = c₂ := by
  rw [TM2.Cfg.totalSpace_def] at hc₁ hc₂
  have hstk := (Prod.mk.inj (Prod.mk.inj heq).2).2
  refine cfg_ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1 fun k ↦ ?_
  have hlen₁ : (c₁.stk k).length ≤ S :=
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (c₁.stk j).length) (Finset.mem_univ k)).trans hc₁
  have hlen₂ : (c₂.stk k).length ≤ S :=
    (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (c₂.stk j).length) (Finset.mem_univ k)).trans hc₂
  have hlen_eq : (c₁.stk k).length = (c₂.stk k).length := by
    rcases lt_trichotomy (c₁.stk k).length (c₂.stk k).length with hlt | he | hgt
    · have hi := congrFun (congrFun hstk k) ⟨(c₁.stk k).length, hlt.trans_le hlen₂⟩
      dsimp only [encodeCfg] at hi; simp [hlt] at hi
    · exact he
    · have hi := congrFun (congrFun hstk k) ⟨(c₂.stk k).length, hgt.trans_le hlen₁⟩
      dsimp only [encodeCfg] at hi; simp [hgt] at hi
  refine List.ext_getElem hlen_eq fun j hj₁ hj₂ ↦ ?_
  have hi := congrFun (congrFun hstk k) ⟨j, hj₁.trans_le hlen₁⟩
  dsimp only [encodeCfg] at hi
  simp only [hj₁, hj₂, ↓reduceDIte, Option.some.injEq] at hi
  exact encodeSym_injective tm k
    (fun hk ↦ hv₁ k hk _ (List.getElem_mem hj₁)) (fun hk ↦ hv₂ k hk _ (List.getElem_mem hj₂)) hi

lemma tm2OutputsInSpace_steps_le (tm : FinTM2)
    (u : List (tm.Γ tm.k₀)) (out : List (tm.Γ tm.k₁)) (S : ℕ)
    (h : TM2OutputsInSpace tm u (some out) S) :
    ∃ steps ≤ Fintype.card (Option tm.Λ) * Fintype.card tm.σ *
        (stepBoundBase tm + 2) ^ (Fintype.card tm.K * S),
      (flip bind (TM2.step tm.m))^[steps] (some (initList tm u)) = some (haltList tm out) ∧
        ∀ t ≤ steps, ∀ c, (flip bind (TM2.step tm.m))^[t] (some (initList tm u)) = some c →
          c.totalSpace ≤ S := by
  rw [tm2OutputsInSpace_iff] at h; rcases h with ⟨steps, heval, hspace⟩
  let N_cfg := Fintype.card (Option tm.Λ) * Fintype.card tm.σ *
    (stepBoundBase tm + 2) ^ (Fintype.card tm.K * S)
  by_cases hle : steps ≤ N_cfg
  · exact ⟨steps, hle, heval, hspace⟩
  · exfalso
    let cfgAt : ℕ → TM2.Cfg tm.Γ tm.Λ tm.σ := fun t ↦
      ((flip bind (TM2.step tm.m))^[t] (some (initList tm u))).getD (initList tm u)
    have hnone_imp : ∀ t ≤ steps,
        (flip bind (TM2.step tm.m))^[t] (some (initList tm u)) ≠ none := by
      intro t ht hopt
      have hnone : (flip bind (TM2.step tm.m))^[steps] (some (initList tm u)) = none := by
        rw [show steps = (steps - t) + t by omega, Function.iterate_add_apply, hopt,
          iterate_bind_none]
      rw [heval] at hnone; cases hnone
    have hcfgAt : ∀ t ≤ steps,
        (flip bind (TM2.step tm.m))^[t] (some (initList tm u)) = some (cfgAt t) ∧
          (cfgAt t).totalSpace ≤ S := fun t ht ↦ by
      rcases hopt : (flip bind (TM2.step tm.m))^[t] (some (initList tm u)) with _ | c
      · exact (hnone_imp t ht hopt).elim
      · have hc : cfgAt t = c := by dsimp only [cfgAt]; rw [hopt]; rfl
        rw [hc]; exact ⟨rfl, hspace t ht c hopt⟩
    have hvalidAt : ∀ t ≤ steps, ValidStk tm (cfgAt t).stk := fun t ht ↦ by
      induction t with
      | zero =>
        have h0 : initList tm u = cfgAt 0 := Option.some.inj (hcfgAt 0 (Nat.zero_le _)).1
        rw [← h0]
        intro k hk₀ x hx; simp [initList, hk₀] at hx
      | succ t ih =>
        have hcur := (hcfgAt (t + 1) ht).1
        rw [Function.iterate_succ_apply', (hcfgAt t (by omega)).1] at hcur
        rcases hc : cfgAt t with ⟨_ | l, v, stk⟩
        · rw [hc] at hcur; cases hcur
        · rw [hc] at hcur; rw [(Option.some.inj hcur).symm]
          have hst0 : ValidStk tm stk := by
            have h0 := ih (by omega); rw [hc] at h0; exact h0
          exact validStk_stepAux tm l (tm.m l) (fun _ _ hf ↦ hf) v stk hst0
    have hl_ne : ∀ t < steps, (cfgAt t).l ≠ none := fun t ht hl0 ↦ by
      refine hnone_imp (t + 1) ht ?_
      rw [Function.iterate_succ_apply', (hcfgAt t ht.le).1]
      rcases hc : cfgAt t with ⟨_ | _, _, _⟩ <;> [rfl; (rw [hc] at hl0; cases hl0)]
    have hcard : Fintype.card (Option tm.Λ × tm.σ ×
        (tm.K → Fin S → Option (Fin (stepBoundBase tm + 1)))) <
        Fintype.card (Fin (N_cfg + 1)) := by
      rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fun, Fintype.card_option (α := Fin (stepBoundBase tm + 1)),
        Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.mul_comm S, ← mul_assoc]
      exact Nat.lt_succ_self N_cfg
    obtain ⟨i₁, i₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (N_cfg + 1) ↦ encodeCfg tm S (cfgAt i.val)) hcard
    have hinj : ∀ a b : Fin (N_cfg + 1), a.val < b.val →
        encodeCfg tm S (cfgAt a.val) = encodeCfg tm S (cfgAt b.val) →
        ∃ t₁ t₂, t₁ < t₂ ∧ t₂ ≤ N_cfg ∧ cfgAt t₁ = cfgAt t₂ :=
      fun a b hab h ↦ ⟨a.val, b.val, hab, by have := b.isLt; omega, encodeCfg_injective tm S
        (hcfgAt a.val (by have := a.isLt; omega)).2 (hcfgAt b.val (by have := b.isLt; omega)).2
        (hvalidAt a.val (by have := a.isLt; omega)) (hvalidAt b.val (by have := b.isLt; omega)) h⟩
    rcases (Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))).elim
      (fun h12 ↦ hinj i₁ i₂ h12 heq) (fun h21 ↦ hinj i₂ i₁ h21 heq.symm) with
      ⟨t₁, t₂, ht12, ht2_le, hcfg_eq⟩
    let d := t₂ - t₁
    have hperiod : (flip bind (TM2.step tm.m))^[d] (some (cfgAt t₁)) = some (cfgAt t₁) := by
      have h1 := (hcfgAt t₁ (by omega)).1
      have h2 := (hcfgAt t₂ (by omega)).1
      have hadd : (flip bind (TM2.step tm.m))^[d + t₁] (some (initList tm u)) =
          (flip bind (TM2.step tm.m))^[d]
            ((flip bind (TM2.step tm.m))^[t₁] (some (initList tm u))) :=
        Function.iterate_add_apply _ d t₁ _
      rw [show d + t₁ = t₂ by omega, h2] at hadd
      rw [h1] at hadd
      exact hadd.symm.trans (congrArg some hcfg_eq.symm)
    have hmul : ∀ q : ℕ, (flip bind (TM2.step tm.m))^[q * d + t₁] (some (initList tm u)) =
        some (cfgAt t₁) := fun q ↦ by
      induction q with
      | zero => simpa using (hcfgAt t₁ (by omega)).1
      | succ q ih =>
        rw [show (q + 1) * d + t₁ = d + (q * d + t₁) by ring, Function.iterate_add_apply, ih,
          hperiod]
    let q := (steps - t₁) / d; let r := (steps - t₁) % d
    have hr_lt : r < d := Nat.mod_lt _ (by omega)
    have hsteps_eq : steps = r + (q * d + t₁) := by
      have hdiv := Nat.div_add_mod (steps - t₁) d
      have hcomm : q * d = d * ((steps - t₁) / d) := Nat.mul_comm _ _
      dsimp only [q, r] at *; omega
    have hloop : cfgAt (r + t₁) = haltList tm out := Option.some.inj ((by
      rw [hsteps_eq, Function.iterate_add_apply, hmul q, ← (hcfgAt t₁ (by omega)).1,
        ← Function.iterate_add_apply, (hcfgAt (r + t₁) (by omega)).1] :
      (flip bind (TM2.step tm.m))^[steps] (some (initList tm u)) =
        some (cfgAt (r + t₁))).symm.trans heval)
    exact hl_ne (r + t₁) (by omega) (by rw [hloop]; rfl)

/-! #### Space-and-Step-Guarded Multi-Stack Simulator `guardTM` -/


@[simp] lemma wordBits_nil {αΓ : Type} [Fintype αΓ] :
    wordBits ([] : List αΓ) = [] := rfl

end Computability.PSPACEHardnessInternal
