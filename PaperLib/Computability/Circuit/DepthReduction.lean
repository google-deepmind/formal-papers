module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PaperLib.Computability.Circuit.UnboundedFanIn
public import PaperLib.Computability.Complexity.SpaceComplexity

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constant-Depth Subexponential Circuits for Logspace and Padded `AC⁰` Closure

Every language in nondeterministic logarithmic space (`Computability.InNLOGSPACE id`), and hence
every language in deterministic logarithmic space (`PaperLib.Circuit.InDLOGSPACE`), is decided at
every input length $n$ by constant-depth unbounded-fan-in Boolean circuits (`UnboundedCircuit`) of
subexponential size $O(2^{n^\varepsilon})$ for each fixed $\varepsilon > 0$ (Allender, Buhrman,
Koucký, van Melkebeek, and Ronneburger 2006, Lemma 8.1; folklore divide-and-conquer on
polynomial-size configuration graphs). Consequently, any polylogarithmically padded version of a
language in `NL` or `L` lies in `BooleanCircuit.InAC0`, proved under standard Lean axioms.

## Main definitions

- `PaperLib.Circuit.intRoot`: integer $r$-th root $\lfloor n^{1/r} \rfloor$ for $r \ge 1$.
- `PaperLib.Circuit.langSlice`: $n$-bit Boolean slice of a binary language `A : Set (List Bool)`.
- `PaperLib.Circuit.InDLOGSPACE`: deterministic logarithmic-space languages on `List Bool`.
- `PaperLib.Circuit.paddedLanguage`: language obtained by evaluating a binary language on a prefix
  of length $m(N) \le N$ of an $N$-bit input.

## Main results

- `PaperLib.Circuit.nl_subexp_unbounded_circuits`,
  `PaperLib.Circuit.l_subexp_unbounded_circuits`:
  for every $r \ge 1$, languages in `NL` and `L` have constant-depth unbounded-fan-in circuits of
  size $O(2^{\lfloor n^{1/r} \rfloor})$.
- `PaperLib.Circuit.nl_subexp_unbounded_circuits_rpow`,
  `PaperLib.Circuit.l_subexp_unbounded_circuits_rpow`:
  real-exponent subexponential size bound $O(2^{n^\varepsilon})$ for every real $\varepsilon > 0$.
- `PaperLib.Circuit.mem_AC0_of_mem_NL_padded`,
  `PaperLib.Circuit.mem_AC0_of_mem_L_padded`:
  polylogarithmically padded languages from `NL` and `L` belong to `AC⁰`.

## References

- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, and Detlef Ronneburger,
  *Power from Random Strings*, SIAM Journal on Computing **35** (2006), no. 6, 1467–1493
  (journal version of FOCS 2002 / ECCC TR02-078; see Lemma 8.1), `doi:10.1137/050628994`.
- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge University
  Press, 2009, ISBN 978-0-521-42426-4.
-/

public section

namespace PaperLib

namespace Circuit

open BooleanCircuit Computability

/-! ### 1. Languages, slices, and deterministic logspace -/

/-- The $n$-bit Boolean slice of a binary language `A : Set (List Bool)`. -/
noncomputable def langSlice (A : Set (List Bool)) (n : ℕ) (x : Fin n → Bool) : Bool := by
  classical
  exact decide (List.ofFn x ∈ A)

@[simp]
theorem langSlice_eq_true_iff (A : Set (List Bool)) (n : ℕ) (x : Fin n → Bool) :
    langSlice A n x = true ↔ List.ofFn x ∈ A := by
  classical
  simp [langSlice]

/-- Deterministic logarithmic space `L` on binary strings (`List Bool`), defined via
`Computability.InWorkDSPACE`. -/
def InDLOGSPACE (A : Set (List Bool)) : Prop :=
  ∃ C : ℕ, InWorkDSPACE (id : List Bool → List Bool) (fun n ↦ C * (Nat.clog 2 (n + 2) + 1)) A

/-- Every language in deterministic logarithmic space lies in nondeterministic logarithmic space. -/
theorem InDLOGSPACE.inNLOGSPACE {A : Set (List Bool)} (hA : InDLOGSPACE A) :
    InNLOGSPACE (id : List Bool → List Bool) A := by
  obtain ⟨C, hC⟩ := hA
  exact inNLOGSPACE_iff.mpr ⟨C, hC.inNSPACE⟩

/-! ### 2. Integer $r$-th roots and exponent bounds -/

/-- The integer $r$-th root $\lfloor n^{1/r} \rfloor$ for $r \ge 1$ (`0` when `r = 0`). -/
def intRoot (r n : ℕ) : ℕ :=
  if hr : 1 ≤ r then
    ((Finset.range (n + 1)).filter fun m ↦ m ^ r ≤ n).max'
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), by
        rw [Nat.zero_pow (by omega)]; exact Nat.zero_le n⟩⟩
  else 0

/-- For $r \ge 1$, `(intRoot r n) ^ r ≤ n`. -/
theorem intRoot_pow_le {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : (intRoot r n) ^ r ≤ n := by
  unfold intRoot
  simp only [hr, ↓reduceDIte]
  exact (Finset.mem_filter.mp
    (Finset.max'_mem ((Finset.range (n + 1)).filter fun m ↦ m ^ r ≤ n) _)).2

/-- Galois connection for `intRoot`: when $r \ge 1$, `m ≤ intRoot r n ↔ m ^ r ≤ n`. -/
theorem le_intRoot_iff {r m n : ℕ} (hr : 1 ≤ r) : m ≤ intRoot r n ↔ m ^ r ≤ n := by
  constructor
  · intro hm
    exact (Nat.pow_le_pow_left hm r).trans (intRoot_pow_le hr n)
  · intro hpow
    have hmn : m ≤ n := by
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact Nat.zero_le n
      · calc m = m ^ 1 := (pow_one m).symm
          _ ≤ m ^ r := Nat.pow_le_pow_right hmpos hr
          _ ≤ n := hpow
    unfold intRoot
    simp only [hr, ↓reduceDIte]
    exact Finset.le_max' _ m
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmn), hpow⟩)

/-- Strict upper bound `n < (intRoot r n + 1) ^ r` for $r \ge 1$. -/
theorem lt_succ_intRoot_pow {r : ℕ} (hr : 1 ≤ r) (n : ℕ) : n < (intRoot r n + 1) ^ r := by
  by_contra hle
  push Not at hle
  have h := (le_intRoot_iff hr).mpr hle
  omega

/-- Squaring `(intRoot (2 * r) n)` stays at most `intRoot r n` for $r \ge 1$. -/
theorem intRoot_sq_le {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (intRoot (2 * r) n) ^ 2 ≤ intRoot r n := by
  rw [le_intRoot_iff hr, ← pow_mul]
  exact intRoot_pow_le (by omega) n

/-- Real upper bound `(intRoot r n : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ))` for $r \ge 1$. -/
theorem intRoot_cast_le_rpow {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (intRoot r n : ℝ) ≤ (n : ℝ) ^ (1 / (r : ℝ)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hpow : ((intRoot r n : ℝ)) ^ r ≤ (n : ℝ) := by exact_mod_cast intRoot_pow_le hr n
  have h1 := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
    mul_one_div_cancel hrpos.ne', Real.rpow_one] at h1

private lemma add_two_le_add_two_pow {d t : ℕ} (hd : 1 ≤ d) (n : ℕ)
    (hn : n < (t + 1) ^ d) : n + 2 ≤ (t + 2) ^ d := by
  have hsucc : ∀ k ≥ 1, ∀ a ≥ 1, a ^ k + 1 ≤ (a + 1) ^ k := by
    intro k hk a ha
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      calc a ^ (k + 1) + 1 = a ^ k * a + 1 := by rw [pow_succ]
        _ ≤ a ^ k * a + a := by omega
        _ = (a ^ k + 1) * a := by ring
        _ ≤ (a + 1) ^ k * (a + 1) := Nat.mul_le_mul ih (by omega)
        _ = (a + 1) ^ (k + 1) := (pow_succ (a + 1) k).symm
  have h1 : (t + 1) ^ d + 1 ≤ (t + 2) ^ d := hsucc d hd (t + 1) (by omega)
  linarith

private lemma mul_pred_le_two_pow (m : ℕ) : m * (m - 1) ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | _ | _ | m
    · decide
    · decide
    · decide
    · have h1 : (m + 4) * (m + 3) ≤ 2 * ((m + 3) * (m + 2)) := by nlinarith
      rw [show (m + 4) * (m + 4 - 1) = (m + 4) * (m + 3) from rfl,
        show 2 ^ (m + 4) = 2 * 2 ^ (m + 3) by rw [pow_succ, mul_comm]]
      exact h1.trans (Nat.mul_le_mul_left 2 ih)

private lemma mul_log_two_le_add_sq (k n : ℕ) : k * Nat.log 2 n ≤ n + k ^ 2 := by
  by_cases h : Nat.log 2 n ≤ k
  · calc k * Nat.log 2 n ≤ k * k := Nat.mul_le_mul_left k h
      _ = k ^ 2 := (sq k).symm
      _ ≤ n + k ^ 2 := Nat.le_add_left _ _
  · have hlt : k < Nat.log 2 n := Nat.lt_of_not_ge h
    have hn : n ≠ 0 := by rintro rfl; simp at hlt
    calc k * Nat.log 2 n ≤ (Nat.log 2 n - 1) * Nat.log 2 n := Nat.mul_le_mul_right _ (by omega)
      _ = Nat.log 2 n * (Nat.log 2 n - 1) := mul_comm _ _
      _ ≤ 2 ^ Nat.log 2 n := mul_pred_le_two_pow _
      _ ≤ n := Nat.pow_log_le_self 2 hn
      _ ≤ n + k ^ 2 := Nat.le_add_right _ _

private lemma mul_log_bound (A t : ℕ) :
    A * (t + 3) * (Nat.log 2 (t + 2) + 1) ≤
      t ^ 2 + ((5 + 16 * A ^ 2 + 4 * A) ^ 2 + 3 * (5 + 16 * A ^ 2 + 4 * A)) := by
  have hlog := mul_log_two_le_add_sq (4 * A) (t + 2)
  set B := 5 + 16 * A ^ 2 + 4 * A
  have h4 : 4 * (A * (t + 3) * (Nat.log 2 (t + 2) + 1)) ≤ 4 * (t ^ 2 + (B ^ 2 + 3 * B)) := by
    have hmul : 4 * A * (Nat.log 2 (t + 2) + 1) ≤ t + 2 + 16 * A ^ 2 + 4 * A := by nlinarith [hlog]
    have hprod : (t + 3) * (4 * A * (Nat.log 2 (t + 2) + 1)) ≤
        (t + 3) * (t + 2 + 16 * A ^ 2 + 4 * A) := Nat.mul_le_mul_left (t + 3) hmul
    have hquad : (t + 3) * (t + 2 + 16 * A ^ 2 + 4 * A) ≤ 4 * t ^ 2 + 4 * (B ^ 2 + 3 * B) := by
      have hsq : 0 ≤ (2 * (t : ℤ) - (B : ℤ)) ^ 2 := sq_nonneg _
      have hBZ : (B : ℤ) = 5 + 16 * (A : ℤ) ^ 2 + 4 * (A : ℤ) := by
        change ((5 + 16 * A ^ 2 + 4 * A : ℕ) : ℤ) = _; push_cast; ring
      zify; nlinarith
    nlinarith
  omega

private lemma two_pow_log2_succ_le (N : ℕ) : 2 ^ (Nat.log2 N + 1) ≤ 2 * (N + 1) := by
  rw [Nat.log2_eq_log_two, pow_succ']
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  · simp
  · have := Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos); omega

/-! ### 3. Bounded-step reflexive reachability and $b$-way divide-and-conquer circuits -/

section ReachCircuits

private def RelPow {α : Type*} (R : α → α → Prop) : ℕ → α → α → Prop
  | 0, u, v => u = v
  | m + 1, u, v => ∃ z, RelPow R m u z ∧ R z v

private lemma relPow_one_iff {α : Type*} {R : α → α → Prop} {u v : α} :
    RelPow R 1 u v ↔ R u v :=
  ⟨fun ⟨_, hz, hzv⟩ ↦ hz ▸ hzv, fun h ↦ ⟨u, rfl, h⟩⟩

private lemma relPow_add_iff {α : Type*} {R : α → α → Prop} (a b : ℕ) (u v : α) :
    RelPow R (a + b) u v ↔ ∃ z, RelPow R a u z ∧ RelPow R b z v := by
  induction b generalizing v with
  | zero => simp only [Nat.add_zero, RelPow, exists_eq_right]
  | succ b ih =>
    exact ⟨fun ⟨w, hw, hwv⟩ ↦ let ⟨z, huz, hzw⟩ := (ih w).mp hw; ⟨z, huz, w, hzw, hwv⟩,
      fun ⟨z, huz, w, hzw, hwv⟩ ↦ ⟨w, (ih w).mpr ⟨z, huz, hzw⟩, hwv⟩⟩

private lemma relPow_mono_of_refl {α : Type*} {R : α → α → Prop} (hrefl : ∀ x, R x x)
    {m m' : ℕ} (hle : m ≤ m') {u v : α} (h : RelPow R m u v) : RelPow R m' u v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simpa using h
  | succ k ih => exact ⟨v, ih (Nat.le_add_right m k), hrefl v⟩

private lemma relPow_iff_walk {α : Type*} {R : α → α → Prop} (m : ℕ) (u v : α) :
    RelPow R m u v ↔ ∃ p : Fin (m + 1) → α, p 0 = u ∧ p (Fin.last m) = v ∧
      ∀ i : Fin m, R (p i.castSucc) (p i.succ) := by
  induction m generalizing v with
  | zero =>
    exact ⟨fun h ↦ h ▸ ⟨fun _ ↦ u, rfl, rfl, fun i ↦ i.elim0⟩,
      fun ⟨_, h0, hl, _⟩ ↦ h0.symm.trans hl⟩
  | succ m ih =>
    constructor
    · rintro ⟨z, huz, hzv⟩
      obtain ⟨p, hp0, hplast, hstep⟩ := (ih z).mp huz
      refine ⟨Fin.snoc p v, by simpa [Fin.snoc] using hp0, by simp, fun i ↦
        Fin.lastCases (by rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, hplast]; exact hzv)
          (fun j ↦ by
            rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hstep j) i⟩
    · rintro ⟨p, hp0, hplast, hstep⟩
      refine ⟨p (Fin.castSucc (Fin.last m)), (ih _).mpr ⟨p ∘ Fin.castSucc, hp0, rfl, fun j ↦ ?_⟩,
        hplast ▸ hstep (Fin.last m)⟩
      simpa only [Function.comp_apply, Fin.succ_castSucc] using hstep j.castSucc

private lemma reflTransGen_iff_relPow_of_card_le {V : ℕ} {R : Fin V → Fin V → Prop}
    (hrefl : ∀ x, R x x) {L : ℕ} (hVL : V ≤ L) (u v : Fin V) :
    Relation.ReflTransGen R u v ↔ RelPow R L u v := by
  constructor
  · intro h
    have hex : ∃ m, RelPow R m u v := by
      induction h with
      | refl => exact ⟨0, rfl⟩
      | tail _ hstep ih =>
        obtain ⟨m, hm⟩ := ih
        exact ⟨m + 1, _, hm, hstep⟩
    classical
    let m := Nat.find hex
    have hm : RelPow R m u v := Nat.find_spec hex
    have hm_lt : m < V := by
      by_contra hge
      push Not at hge
      obtain ⟨p, hp0, hplast, hstep⟩ := (relPow_iff_walk m u v).mp hm
      have hcard : Fintype.card (Fin V) < Fintype.card (Fin (m + 1)) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨i, j, hij, hpij⟩ := Fintype.exists_ne_map_eq_of_card_lt p hcard
      wlog hlt : i < j generalizing i j
      · exact this j i hij.symm hpij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
      let d := j.val - i.val
      have hd_pos : 0 < d := by have := Fin.lt_def.mp hlt; omega
      let m' := m - d
      have hm'_lt : m' < m := by have := j.isLt; omega
      let q : Fin (m' + 1) → Fin V := fun k ↦
        if k.val ≤ i.val then p ⟨k.val, by have := k.isLt; omega⟩
        else p ⟨k.val + d, by have := k.isLt; have := j.isLt; omega⟩
      have hq0 : q 0 = u := by simp [q, hp0]
      have hqlast : q (Fin.last m') = v := by
        dsimp only [q, Fin.val_last]
        split_ifs with hle
        · have hj_eq : j.val = m := by have := j.isLt; omega
          have hi_eq : m' = i.val := by omega
          have hpj : p j = v := by rw [show j = Fin.last m from Fin.ext hj_eq, hplast]
          rw [show (⟨m', _⟩ : Fin (m + 1)) = i from Fin.ext hi_eq, hpij, hpj]
        · have hidx : m' + d = m := by have := j.isLt; omega
          have hFinEq : (⟨m' + d, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hidx
          rw [hFinEq, hplast]
      have hqstep : ∀ r : Fin m', R (q r.castSucc) (q r.succ) := fun r ↦ by
        dsimp only [q, Fin.val_castSucc, Fin.val_succ]
        by_cases hr1 : r.val + 1 ≤ i.val
        · have hr0 : r.val ≤ i.val := by omega
          simp only [hr0, hr1, ↓reduceIte]
          exact hstep ⟨r.val, by have := i.isLt; omega⟩
        · by_cases hr0 : r.val ≤ i.val
          · have hri : r.val = i.val := by omega
            simp only [hr0, hr1, ↓reduceIte]
            have h1 : (⟨r.val, by have := r.isLt; omega⟩ : Fin (m + 1)) = i := Fin.ext hri
            have h2 : r.val + 1 + d = j.val + 1 := by omega
            rw [h1, hpij]
            have hjlt : j.val < m := by have := r.isLt; have := j.isLt; omega
            have h3 : (⟨r.val + 1 + d, by omega⟩ : Fin (m + 1)) = (⟨j.val, hjlt⟩ : Fin m).succ :=
              Fin.ext h2
            rw [h3]
            have hstepj := hstep ⟨j.val, hjlt⟩
            rwa [show (⟨j.val, hjlt⟩ : Fin m).castSucc = j from Fin.ext rfl] at hstepj
          · simp only [hr0, hr1, ↓reduceIte]
            have hlt_m : r.val + d < m := by have := r.isLt; have := j.isLt; omega
            simpa [Nat.add_right_comm r.val 1 d] using hstep ⟨r.val + d, hlt_m⟩
      exact Nat.find_min hex hm'_lt ((relPow_iff_walk m' u v).mpr ⟨q, hq0, hqlast, hqstep⟩)
    exact relPow_mono_of_refl hrefl (hm_lt.le.trans hVL) hm
  · intro h
    have hgen : ∀ k {a b : Fin V}, RelPow R k a b → Relation.ReflTransGen R a b := by
      intro k
      induction k with
      | zero => rintro a b rfl; exact .refl
      | succ k ih => rintro a b ⟨z, haz, hzb⟩; exact (ih haz).tail hzb
    exact hgen L h

private def chainNode {V b : ℕ} (u v : Fin V) (mid : Fin (b - 1) → Fin V)
    (k : Fin (b + 1)) : Fin V :=
  if hk0 : k.val = 0 then u
  else if hkLast : k.val = b then v
  else mid ⟨k.val - 1, by omega⟩

private lemma relPow_mul_iff_exists_mid {V b L : ℕ} (hb : 2 ≤ b) {R : Fin V → Fin V → Prop}
    (u v : Fin V) :
    RelPow R (b * L) u v ↔
      ∃ mid : Fin (b - 1) → Fin V,
        ∀ j : Fin b, RelPow R L (chainNode u v mid j.castSucc) (chainNode u v mid j.succ) := by
  have hmul : ∀ (k : ℕ) (x y : Fin V),
      RelPow R (k * L) x y ↔ RelPow (RelPow R L) k x y := by
    intro k
    induction k with
    | zero => simp [RelPow]
    | succ k ih =>
      intro x y
      rw [Nat.succ_mul, relPow_add_iff]
      exact exists_congr fun z ↦ and_congr_left fun _ ↦ ih x z
  rw [hmul, relPow_iff_walk]
  constructor
  · rintro ⟨p, hp0, hplast, hstep⟩
    refine ⟨fun i ↦ p ⟨i.val + 1, by omega⟩, fun j ↦ ?_⟩
    have heq : ∀ k : Fin (b + 1), chainNode u v (fun i ↦ p ⟨i.val + 1, by omega⟩) k = p k := by
      intro k
      unfold chainNode
      split_ifs with hk0 hkLast
      · rw [show k = 0 from Fin.ext hk0, hp0]
      · rw [show k = Fin.last b from Fin.ext hkLast, hplast]
      · exact congrArg p (Fin.ext (by dsimp only; omega))
    rw [heq, heq]
    exact hstep j
  · rintro ⟨mid, hmid⟩
    refine ⟨chainNode u v mid, by simp [chainNode], ?_, hmid⟩
    simp [chainNode, show b ≠ 0 by omega]

/-! ### 4. Straight-line multi-output unbounded-fan-in circuit builders -/

private structure LayeredUnbounded (n m : ℕ) where
  size : ℕ
  gates : (k : Fin size) → UnboundedGate (Fin n) k.val
  outputs : Fin m → Wire (Fin n) size

private def LayeredUnbounded.toCircuit {n m : ℕ} (C : LayeredUnbounded n m)
    (out : Wire (Fin n) C.size) : UnboundedCircuit (Fin n) where
  size := C.size
  gates := C.gates
  output := out

private def LayeredUnbounded.wireVal {n m : ℕ} (C : LayeredUnbounded n m)
    (x : Fin n → Bool) {k : ℕ} (hk : k ≤ C.size) (w : Wire (Fin n) k) : Bool :=
  (C.toCircuit (.const false)).wireVal x hk w

private def LayeredUnbounded.wireDepth {n m : ℕ} (C : LayeredUnbounded n m)
    {k : ℕ} (hk : k ≤ C.size) (w : Wire (Fin n) k) : ℕ :=
  (C.toCircuit (.const false)).wireDepth hk w

private lemma gateVal_eq_of_prefix {n : ℕ} (C₁ C₂ : UnboundedCircuit (Fin n))
    (hle : C₁.size ≤ C₂.size)
    (hg : ∀ k : Fin C₁.size, C₂.gates ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = C₁.gates k)
    (x : Fin n → Bool) (k : Fin C₁.size) :
    C₂.gateVal x ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = C₁.gateVal x k := by
  suffices h : ∀ idx (h1 : idx < C₁.size),
      C₂.gateVal x ⟨idx, lt_of_lt_of_le h1 hle⟩ = C₁.gateVal x ⟨idx, h1⟩ from h k.val k.isLt
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro h1
    rw [UnboundedCircuit.gateVal_eq, UnboundedCircuit.gateVal_eq, hg ⟨idx, h1⟩]
    congr 1
    funext j
    exact ih j.val j.isLt (lt_trans j.isLt h1)

private lemma gateDepth_eq_of_prefix {n : ℕ} (C₁ C₂ : UnboundedCircuit (Fin n))
    (hle : C₁.size ≤ C₂.size)
    (hg : ∀ k : Fin C₁.size, C₂.gates ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = C₁.gates k)
    (k : Fin C₁.size) :
    C₂.gateDepth ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = C₁.gateDepth k := by
  suffices h : ∀ idx (h1 : idx < C₁.size),
      C₂.gateDepth ⟨idx, lt_of_lt_of_le h1 hle⟩ = C₁.gateDepth ⟨idx, h1⟩ from h k.val k.isLt
  intro idx
  induction idx using Nat.strong_induction_on with
  | ind idx ih =>
    intro h1
    rw [UnboundedCircuit.gateDepth_eq, UnboundedCircuit.gateDepth_eq, hg ⟨idx, h1⟩]
    congr 1
    funext j
    exact ih j.val j.isLt (lt_trans j.isLt h1)

private lemma wireVal_castLE_eq {n : ℕ} (C : UnboundedCircuit (Fin n)) (x : Fin n → Bool)
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ C.size) (w : Wire (Fin n) k) :
    C.wireVal x hm (w.castLE hkm) = C.wireVal x (hkm.trans hm) w := by
  cases w with
  | const b =>
    cases b <;> simp [UnboundedCircuit.wireVal_def, Wire.castLE, Wire.evalVal_def]
  | input a => simp [UnboundedCircuit.wireVal_def, Wire.castLE, Wire.evalVal_def]
  | gate j => simp [UnboundedCircuit.wireVal_def, Wire.castLE, Wire.evalVal_def]

private lemma wireDepth_castLE_eq {n : ℕ} (C : UnboundedCircuit (Fin n))
    {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ C.size) (w : Wire (Fin n) k) :
    C.wireDepth hm (w.castLE hkm) = C.wireDepth (hkm.trans hm) w := by
  cases w <;> simp [UnboundedCircuit.wireDepth_def, Wire.castLE, Wire.depthVal_def]

private lemma wireVal_eq_of_prefix {n : ℕ} (C₁ C₂ : UnboundedCircuit (Fin n))
    (hle : C₁.size ≤ C₂.size)
    (hg : ∀ k : Fin C₁.size, C₂.gates ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = C₁.gates k)
    (x : Fin n → Bool) {k : ℕ} (hk : k ≤ C₁.size) (w : Wire (Fin n) k) :
    C₂.wireVal x (hk.trans hle) w = C₁.wireVal x hk w := by
  cases w with
  | const b => cases b <;> simp [UnboundedCircuit.wireVal_def, Wire.evalVal_def]
  | input a => simp [UnboundedCircuit.wireVal_def, Wire.evalVal_def]
  | gate j =>
    simp only [UnboundedCircuit.wireVal_gate]
    exact gateVal_eq_of_prefix C₁ C₂ hle hg x ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

private lemma wireDepth_eq_of_prefix {n : ℕ} (C₁ C₂ : UnboundedCircuit (Fin n))
    (hle : C₁.size ≤ C₂.size)
    (hg : ∀ k : Fin C₁.size, C₂.gates ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = C₁.gates k)
    {k : ℕ} (hk : k ≤ C₁.size) (w : Wire (Fin n) k) :
    C₂.wireDepth (hk.trans hle) w = C₁.wireDepth hk w := by
  cases w with
  | const b => simp [UnboundedCircuit.wireDepth_def, Wire.depthVal_def]
  | input a => simp [UnboundedCircuit.wireDepth_def, Wire.depthVal_def]
  | gate j =>
    simp only [UnboundedCircuit.wireDepth_def, Wire.depthVal_def]
    exact gateDepth_eq_of_prefix C₁ C₂ hle hg ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

private lemma finset_inf_bool_eq_true_iff {α : Type*} (s : Finset α) (f : α → Bool) :
    s.inf f = true ↔ ∀ a ∈ s, f a = true := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.inf_cons, show (f a ⊓ s.inf f = true) ↔ f a = true ∧ s.inf f = true by
      cases f a <;> cases s.inf f <;> decide, ih]; simp

private lemma finset_sup_bool_eq_true_iff {α : Type*} (s : Finset α) (f : α → Bool) :
    s.sup f = true ↔ ∃ a ∈ s, f a = true := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sup_cons, show (f a ⊔ s.sup f = true) ↔ f a = true ∨ s.sup f = true by
      cases f a <;> cases s.sup f <;> decide, ih]; simp

private noncomputable def stepLayered {n V b : ℕ} (prev : LayeredUnbounded n (V * V)) :
    LayeredUnbounded n (V * V) :=
  let M_card := Fintype.card (Fin (b - 1) → Fin V)
  let enumMid := (Fintype.equivFin (Fin (b - 1) → Fin V)).symm
  let nAnd := (V * V) * M_card
  { size := prev.size + nAnd + V * V
    gates := fun k ↦
      if h1 : k.val < prev.size then
        prev.gates ⟨k.val, h1⟩
      else if h2 : k.val < prev.size + nAnd then
        let idx : Fin ((V * V) * M_card) := ⟨k.val - prev.size, by omega⟩
        let pm := finProdFinEquiv.symm idx
        let uv := finProdFinEquiv.symm pm.1
        let mid := enumMid pm.2
        .inf (Finset.univ.image fun j : Fin b ↦
          (prev.outputs (finProdFinEquiv (chainNode uv.1 uv.2 mid j.castSucc,
            chainNode uv.1 uv.2 mid j.succ))).castLE (by omega))
      else
        let p : Fin (V * V) := ⟨k.val - (prev.size + nAnd), by omega⟩
        .sup (Finset.univ.image fun m : Fin M_card ↦
          Wire.gate ⟨prev.size + (finProdFinEquiv (p, m)).val, by
            have := (finProdFinEquiv (p, m)).isLt; omega⟩)
    outputs := fun p ↦
      Wire.gate ⟨prev.size + nAnd + p.val, by have := p.isLt; omega⟩ }

private lemma stepLayered_gates_prefix {n V b : ℕ} (prev : LayeredUnbounded n (V * V))
    (k : Fin prev.size) :
    (stepLayered (b := b) prev).gates ⟨k.val, by dsimp [stepLayered]; omega⟩ = prev.gates k :=
  dite_eq_left k.isLt

private lemma stepLayered_gates_and {n V b : ℕ} (prev : LayeredUnbounded n (V * V))
    (p : Fin (V * V)) (m : Fin (Fintype.card (Fin (b - 1) → Fin V))) :
    (stepLayered (b := b) prev).gates
      ⟨prev.size + (finProdFinEquiv (p, m)).val, by
        dsimp [stepLayered]; have := (finProdFinEquiv (p, m)).isLt; omega⟩ =
      .inf (Finset.univ.image fun j : Fin b ↦
        (prev.outputs (finProdFinEquiv
          (chainNode (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
            ((Fintype.equivFin (Fin (b - 1) → Fin V)).symm m) j.castSucc,
           chainNode (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
            ((Fintype.equivFin (Fin (b - 1) → Fin V)).symm m) j.succ))).castLE
          (Nat.le_add_right prev.size _)) := by
  dsimp only [stepLayered]
  have hlt1 : ¬ (prev.size + (finProdFinEquiv (p, m)).val < prev.size) := by omega
  have hlt2 : prev.size + (finProdFinEquiv (p, m)).val <
      prev.size + V * V * Fintype.card (Fin (b - 1) → Fin V) := by
    have := (finProdFinEquiv (p, m)).isLt; omega
  rw [dite_eq_right hlt1, dite_eq_left hlt2]
  have hsub : (⟨prev.size + (finProdFinEquiv (p, m)).val - prev.size, by omega⟩ :
      Fin (V * V * Fintype.card (Fin (b - 1) → Fin V))) = finProdFinEquiv (p, m) := by
    ext; dsimp; omega
  simp only [hsub, Equiv.symm_apply_apply]

private lemma stepLayered_gates_or {n V b : ℕ} (prev : LayeredUnbounded n (V * V))
    (p : Fin (V * V)) :
    (stepLayered (b := b) prev).gates
      ⟨prev.size + V * V * Fintype.card (Fin (b - 1) → Fin V) + p.val, by
        dsimp [stepLayered]; have := p.isLt; omega⟩ =
      .sup (Finset.univ.image fun m : Fin (Fintype.card (Fin (b - 1) → Fin V)) ↦
        Wire.gate ⟨prev.size + (finProdFinEquiv (p, m)).val, by
          have := (finProdFinEquiv (p, m)).isLt; dsimp only; omega⟩) := by
  dsimp only [stepLayered]
  have hlt1 : ¬ (prev.size + V * V * Fintype.card (Fin (b - 1) → Fin V) + p.val < prev.size) := by
    omega
  have hlt2 : ¬ (prev.size + V * V * Fintype.card (Fin (b - 1) → Fin V) + p.val <
      prev.size + V * V * Fintype.card (Fin (b - 1) → Fin V)) := by omega
  rw [dite_eq_right hlt1, dite_eq_right hlt2]
  congr 1
  refine Finset.image_congr fun m _ ↦ ?_
  have hsub : (⟨prev.size + V * V * Fintype.card (Fin (b - 1) → Fin V) + p.val -
      (prev.size + V * V * Fintype.card (Fin (b - 1) → Fin V)), by omega⟩ : Fin (V * V)) = p := by
    ext; dsimp; omega
  simp only [hsub]

private lemma stepLayered_eval {n V b : ℕ} (prev : LayeredUnbounded n (V * V))
    (x : Fin n → Bool) (p : Fin (V * V)) :
    (stepLayered (b := b) prev).wireVal x le_rfl
      ((stepLayered (b := b) prev).outputs p) = true ↔
      ∃ mid : Fin (b - 1) → Fin V, ∀ j : Fin b,
        prev.wireVal x le_rfl (prev.outputs (finProdFinEquiv
          (chainNode (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 mid j.castSucc,
           chainNode (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 mid j.succ))) =
          true := by
  let C₁ := prev.toCircuit (.const false)
  let C₂ := (stepLayered (b := b) prev).toCircuit (.const false)
  let M_card := Fintype.card (Fin (b - 1) → Fin V)
  let enumMid := (Fintype.equivFin (Fin (b - 1) → Fin V)).symm
  let nAnd := (V * V) * M_card
  have hsz2 : C₂.size = prev.size + nAnd + V * V := rfl
  have hle : C₁.size ≤ C₂.size := by change prev.size ≤ _; omega
  have hg : ∀ k : Fin C₁.size, C₂.gates ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = C₁.gates k :=
    stepLayered_gates_prefix prev
  have hAndVal : ∀ (m : Fin M_card),
      C₂.gateVal x ⟨prev.size + (finProdFinEquiv (p, m)).val, by
        have := (finProdFinEquiv (p, m)).isLt; omega⟩ = true ↔
      ∀ j : Fin b, prev.wireVal x le_rfl (prev.outputs (finProdFinEquiv
        (chainNode (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 (enumMid m) j.castSucc,
         chainNode (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
           (enumMid m) j.succ))) = true := by
    intro m
    have hltm : prev.size + (finProdFinEquiv (p, m)).val < C₂.size := by
      have := (finProdFinEquiv (p, m)).isLt; omega
    rw [UnboundedCircuit.gateVal_eq]
    have hgate : C₂.gates ⟨prev.size + (finProdFinEquiv (p, m)).val, hltm⟩ = _ :=
      stepLayered_gates_and prev p m
    rw [hgate, UnboundedGate.evalVal_inf, finset_inf_bool_eq_true_iff]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    have hpt : ∀ j : Fin b,
        Wire.evalVal x (fun j' : Fin (prev.size + (finProdFinEquiv (p, m)).val) ↦
          C₂.gateVal x ⟨j'.val, lt_trans j'.isLt hltm⟩)
          ((prev.outputs (finProdFinEquiv
            (chainNode (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
              (enumMid m) j.castSucc,
             chainNode (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
              (enumMid m) j.succ))).castLE (Nat.le_add_right prev.size _)) =
        prev.wireVal x le_rfl (prev.outputs (finProdFinEquiv
          (chainNode (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 (enumMid m) j.castSucc,
           chainNode (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
             (enumMid m) j.succ))) := fun j ↦ by
      rw [← UnboundedCircuit.wireVal_def C₂ x hltm.le, wireVal_castLE_eq]
      exact wireVal_eq_of_prefix C₁ C₂ hle hg x (k := prev.size) le_rfl _
    exact ⟨fun h j ↦ (hpt j) ▸ h _ j rfl, fun h w j hw ↦ hw ▸ (hpt j).symm ▸ h j⟩
  have hltp : prev.size + nAnd + p.val < C₂.size := by have := p.isLt; omega
  change C₂.wireVal x le_rfl (Wire.gate ⟨prev.size + nAnd + p.val, hltp⟩) = true ↔ _
  rw [UnboundedCircuit.wireVal_gate, UnboundedCircuit.gateVal_eq]
  have hgate : C₂.gates ⟨prev.size + nAnd + p.val, hltp⟩ = _ := stepLayered_gates_or prev p
  rw [hgate, UnboundedGate.evalVal_sup, finset_sup_bool_eq_true_iff]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and, Wire.evalVal_def]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨enumMid m, (hAndVal m).mp hm⟩, fun ⟨mid, hmid⟩ ↦ ⟨Fintype.equivFin _ mid,
    (hAndVal _).mpr (by simpa only [enumMid, Equiv.symm_apply_apply] using hmid)⟩⟩

private lemma stepLayered_depth_le {n V b D : ℕ} (prev : LayeredUnbounded n (V * V))
    (hD : ∀ p : Fin (V * V), prev.wireDepth le_rfl (prev.outputs p) ≤ D) (p : Fin (V * V)) :
    (stepLayered (b := b) prev).wireDepth le_rfl
      ((stepLayered (b := b) prev).outputs p) ≤ D + 2 := by
  let C₁ := prev.toCircuit (.const false)
  let C₂ := (stepLayered (b := b) prev).toCircuit (.const false)
  let M_card := Fintype.card (Fin (b - 1) → Fin V)
  let nAnd := (V * V) * M_card
  have hsz2 : C₂.size = prev.size + nAnd + V * V := rfl
  have hle : C₁.size ≤ C₂.size := by change prev.size ≤ _; omega
  have hg : ∀ k : Fin C₁.size, C₂.gates ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = C₁.gates k :=
    stepLayered_gates_prefix prev
  have hAndDepth : ∀ (m : Fin M_card),
      C₂.gateDepth ⟨prev.size + (finProdFinEquiv (p, m)).val, by
        have := (finProdFinEquiv (p, m)).isLt; omega⟩ ≤ D + 1 := by
    intro m
    have hltm : prev.size + (finProdFinEquiv (p, m)).val < C₂.size := by
      have := (finProdFinEquiv (p, m)).isLt; omega
    rw [UnboundedCircuit.gateDepth_eq]
    have hgate : C₂.gates ⟨prev.size + (finProdFinEquiv (p, m)).val, hltm⟩ = _ :=
      stepLayered_gates_and prev p m
    rw [hgate, UnboundedGate.depthVal_inf]
    refine Nat.add_le_add_right (Finset.sup_le fun w hw ↦ ?_) 1
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
    rw [← UnboundedCircuit.wireDepth_def C₂ hltm.le, wireDepth_castLE_eq]
    exact (wireDepth_eq_of_prefix C₁ C₂ hle hg (k := prev.size) le_rfl _).trans_le (hD _)
  have hltp : prev.size + nAnd + p.val < C₂.size := by have := p.isLt; omega
  change C₂.wireDepth le_rfl (Wire.gate ⟨prev.size + nAnd + p.val, hltp⟩) ≤ D + 2
  rw [UnboundedCircuit.wireDepth_def, Wire.depthVal_def]
  change C₂.gateDepth ⟨prev.size + nAnd + p.val, hltp⟩ ≤ D + 2
  rw [UnboundedCircuit.gateDepth_eq]
  have hgate : C₂.gates ⟨prev.size + nAnd + p.val, hltp⟩ = _ := stepLayered_gates_or prev p
  rw [hgate, UnboundedGate.depthVal_sup]
  refine Nat.add_le_add_right (Finset.sup_le fun w hw ↦ ?_) 1
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hw
  simpa only [Wire.depthVal_def] using hAndDepth m

private lemma stepLayered_size_le {n V b : ℕ} (prev : LayeredUnbounded n (V * V))
    (hV : 1 ≤ V) (hb : 2 ≤ b) :
    (stepLayered (b := b) prev).size ≤ prev.size + 2 * V ^ (b + 1) := by
  dsimp only [stepLayered]
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hpow1 : V * V * V ^ (b - 1) = V ^ (b + 1) := by
    calc V * V * V ^ (b - 1) = V ^ 2 * V ^ (b - 1) := by ring
      _ = V ^ (2 + (b - 1)) := (pow_add V 2 (b - 1)).symm
      _ = V ^ (b + 1) := by congr 1; omega
  have hpow2 : V * V ≤ V ^ (b + 1) := by
    calc V * V = V ^ 2 := (sq V).symm
      _ ≤ V ^ (b + 1) := Nat.pow_le_pow_right hV (by omega)
  omega

private def mapInputGate {α β : Type*} [DecidableEq β] {k : ℕ} (f : α → β) :
    UnboundedGate α k → UnboundedGate β k
  | .compl w => .compl (w.mapInput f)
  | .inf s => .inf (s.image (Wire.mapInput f))
  | .sup s => .sup (s.image (Wire.mapInput f))

private def mapInputCircuit {α β : Type*} [DecidableEq β] (f : α → β)
    (C : UnboundedCircuit α) : UnboundedCircuit β where
  size := C.size
  gates k := mapInputGate f (C.gates k)
  output := C.output.mapInput f

private lemma eval_mapInputCircuit {α β : Type*} [DecidableEq β] (f : α → β)
    (C : UnboundedCircuit α) (v : β → Bool) :
    (mapInputCircuit f C).eval v = C.eval (v ∘ f) := by
  have hgate : ∀ idx (hidx : idx < C.size),
      (mapInputCircuit f C).gateVal v ⟨idx, hidx⟩ = C.gateVal (v ∘ f) ⟨idx, hidx⟩ := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      have hw : ∀ w : Wire α idx,
          Wire.evalVal v
            (fun j : Fin idx ↦ (mapInputCircuit f C).gateVal v ⟨j.val, lt_trans j.isLt hidx⟩)
            (w.mapInput f) =
          Wire.evalVal (v ∘ f)
            (fun j : Fin idx ↦ C.gateVal (v ∘ f) ⟨j.val, lt_trans j.isLt hidx⟩) w := by
        intro w
        cases w with
        | const b => cases b <;> rfl
        | input a => rfl
        | gate j => exact ih j.val j.isLt (lt_trans j.isLt hidx)
      rw [UnboundedCircuit.gateVal_eq, UnboundedCircuit.gateVal_eq]
      have hg : (mapInputCircuit f C).gates ⟨idx, hidx⟩ = mapInputGate f (C.gates ⟨idx, hidx⟩) :=
        rfl
      rw [hg]
      cases hcg : C.gates ⟨idx, hidx⟩ with
      | compl w => rw [mapInputGate, UnboundedGate.evalVal_compl, UnboundedGate.evalVal_compl, hw w]
      | inf s =>
        rw [mapInputGate, UnboundedGate.evalVal_inf, UnboundedGate.evalVal_inf, Finset.inf_image]
        exact Finset.inf_congr rfl fun w _ ↦ hw w
      | sup s =>
        rw [mapInputGate, UnboundedGate.evalVal_sup, UnboundedGate.evalVal_sup, Finset.sup_image]
        exact Finset.sup_congr rfl fun w _ ↦ hw w
  rw [UnboundedCircuit.eval_def, UnboundedCircuit.eval_def]
  have ho_eq : (mapInputCircuit f C).output = C.output.mapInput f := rfl
  rw [ho_eq]
  cases ho : C.output with
  | const b =>
    change (mapInputCircuit f C).wireVal v le_rfl (.const b) = C.wireVal (v ∘ f) le_rfl (.const b)
    simp [UnboundedCircuit.wireVal_const_bool]
  | input a =>
    change (mapInputCircuit f C).wireVal v le_rfl (.input (f a)) =
      C.wireVal (v ∘ f) le_rfl (.input a)
    simp [UnboundedCircuit.wireVal_input]
  | gate j =>
    change (mapInputCircuit f C).wireVal v le_rfl (.gate j) = C.wireVal (v ∘ f) le_rfl (.gate j)
    rw [UnboundedCircuit.wireVal_def, UnboundedCircuit.wireVal_def, Wire.evalVal_def,
      Wire.evalVal_def]
    exact hgate j.val j.isLt

private lemma depth_mapInputCircuit_eq {α β : Type*} [DecidableEq β] (f : α → β)
    (C : UnboundedCircuit α) : (mapInputCircuit f C).depth = C.depth := by
  have hgate : ∀ idx (hidx : idx < C.size),
      (mapInputCircuit f C).gateDepth ⟨idx, hidx⟩ = C.gateDepth ⟨idx, hidx⟩ := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      have hw : ∀ w : Wire α idx,
          Wire.depthVal
            (fun j : Fin idx ↦ (mapInputCircuit f C).gateDepth ⟨j.val, lt_trans j.isLt hidx⟩)
            (w.mapInput f) =
          Wire.depthVal (fun j : Fin idx ↦ C.gateDepth ⟨j.val, lt_trans j.isLt hidx⟩) w := by
        intro w
        cases w with
        | const b => rfl
        | input a => rfl
        | gate j => exact ih j.val j.isLt (lt_trans j.isLt hidx)
      rw [UnboundedCircuit.gateDepth_eq, UnboundedCircuit.gateDepth_eq]
      have hg : (mapInputCircuit f C).gates ⟨idx, hidx⟩ = mapInputGate f (C.gates ⟨idx, hidx⟩) :=
        rfl
      rw [hg]
      cases hcg : C.gates ⟨idx, hidx⟩ with
      | compl w =>
        rw [mapInputGate, UnboundedGate.depthVal_compl, UnboundedGate.depthVal_compl, hw w]
      | inf s =>
        rw [mapInputGate, UnboundedGate.depthVal_inf, UnboundedGate.depthVal_inf, Finset.sup_image]
        congr 1; exact Finset.sup_congr rfl fun w _ ↦ hw w
      | sup s =>
        rw [mapInputGate, UnboundedGate.depthVal_sup, UnboundedGate.depthVal_sup, Finset.sup_image]
        congr 1; exact Finset.sup_congr rfl fun w _ ↦ hw w
  rw [UnboundedCircuit.depth_def, UnboundedCircuit.depth_def]
  have ho_eq : (mapInputCircuit f C).output = C.output.mapInput f := rfl
  rw [ho_eq]
  cases ho : C.output with
  | const b =>
    change (mapInputCircuit f C).wireDepth le_rfl (.const b) = C.wireDepth le_rfl (.const b)
    simp [UnboundedCircuit.wireDepth_def, Wire.depthVal_def]
  | input a =>
    change (mapInputCircuit f C).wireDepth le_rfl (.input (f a)) = C.wireDepth le_rfl (.input a)
    simp [UnboundedCircuit.wireDepth_def, Wire.depthVal_def]
  | gate j =>
    change (mapInputCircuit f C).wireDepth le_rfl (.gate j) = C.wireDepth le_rfl (.gate j)
    rw [UnboundedCircuit.wireDepth_def, UnboundedCircuit.wireDepth_def,
      Wire.depthVal_def, Wire.depthVal_def]
    exact hgate j.val j.isLt

/-! ### 5. Configuration-graph encoding for `SpaceTM Bool` -/

private abbrev CfgTuple (M : SpaceTM Bool) (n S : ℕ) : Type :=
  M.Q × Fin (n + 1) × Fin (2 * S + 1) × (Fin (2 * S + 1) → Option M.W)

private def tupleToSpaceCfg (M : SpaceTM Bool) (n S : ℕ) (x : Fin n → Bool)
    (u : CfgTuple M n S) : M.SpaceCfg (List.ofFn x) S :=
  ⟨{ q := u.1
     inPos := u.2.1.val
     inPos_le := by rw [List.length_ofFn]; exact Nat.le_of_lt_succ u.2.1.isLt
     work := fun i ↦
       if h : |i| ≤ (S : ℤ) then
         u.2.2.2 ⟨(i + (S : ℤ)).toNat, by rw [abs_le] at h; omega⟩
       else none
     workPos := (u.2.2.1.val : ℤ) - (S : ℤ) },
   by
     rw [SpaceTM.usesSpaceAtMost_iff]
     refine ⟨?_, fun i hi ↦ ?_⟩
     · dsimp only; rw [abs_le]; have := u.2.2.1.isLt; omega
     · dsimp only; have hnot : ¬ |i| ≤ (S : ℤ) := not_le.mpr hi; simp [hnot]⟩

private def spaceCfgToTuple (M : SpaceTM Bool) (n S : ℕ) (x : Fin n → Bool)
    (c : M.SpaceCfg (List.ofFn x) S) : CfgTuple M n S :=
  (c.cfg.q,
   ⟨c.cfg.inPos, Nat.lt_succ_of_le (by simpa only [List.length_ofFn] using c.cfg.inPos_le)⟩,
   ⟨(c.cfg.workPos + (S : ℤ)).toNat, by
     have h := (SpaceTM.usesSpaceAtMost_iff.mp c.usesSpace).1; rw [abs_le] at h; omega⟩,
   fun k ↦ c.cfg.work ((k.val : ℤ) - (S : ℤ)))

private lemma tupleToSpaceCfg_left_inv (M : SpaceTM Bool) (n S : ℕ) (x : Fin n → Bool)
    (c : M.SpaceCfg (List.ofFn x) S) :
    tupleToSpaceCfg M n S x (spaceCfgToTuple M n S x c) = c := by
  have hcS := SpaceTM.usesSpaceAtMost_iff.mp c.usesSpace
  apply SpaceTM.SpaceCfg.ext
  apply SpaceTM.Cfg.ext
  · rfl
  · rfl
  · funext i
    dsimp only [tupleToSpaceCfg, spaceCfgToTuple]
    by_cases hi : |i| ≤ (S : ℤ)
    · simp only [hi, ↓reduceDIte]; congr 1; rw [abs_le] at hi; omega
    · simp only [hi, ↓reduceDIte]; exact (hcS.2 i (lt_of_not_ge hi)).symm
  · dsimp only [tupleToSpaceCfg, spaceCfgToTuple]
    have h := hcS.1; rw [abs_le] at h; omega

private lemma tupleToSpaceCfg_init (M : SpaceTM Bool) (n S : ℕ) (x : Fin n → Bool) :
    spaceCfgToTuple M n S x (M.initSpaceCfg (List.ofFn x) S) =
      (M.q₀, ⟨0, Nat.succ_pos n⟩, ⟨S, by omega⟩, fun _ ↦ none) := by
  refine Prod.ext (by simp [spaceCfgToTuple]) (Prod.ext (Fin.ext (by simp [spaceCfgToTuple]))
    (Prod.ext (Fin.ext ?_) ?_))
  · dsimp only [spaceCfgToTuple]
    simp only [SpaceTM.initSpaceCfg_cfg, SpaceTM.initCfg_workPos]
    omega
  · funext k
    simp [spaceCfgToTuple]

private def stepWithSym (M : SpaceTM Bool) (n S : ℕ) (u v : CfgTuple M n S)
    (sym : Option Bool) : Prop :=
  u.1 ∉ M.accept ∧ u.1 ∉ M.reject ∧
    ∃ w' dIn dW,
      M.trans u.1 sym (u.2.2.2 u.2.2.1) v.1 w' dIn dW ∧
      v.2.1.val = dIn.moveNat u.2.1.val n ∧
      (v.2.2.1.val : ℤ) - (S : ℤ) = ((u.2.2.1.val : ℤ) - (S : ℤ)) + dW.toInt ∧
      ∀ k : Fin (2 * S + 1), v.2.2.2 k = if k = u.2.2.1 then w' else u.2.2.2 k

private lemma stepWithinSpace_iff_stepWithSym (M : SpaceTM Bool) (n S : ℕ) (x : Fin n → Bool)
    (u v : CfgTuple M n S) :
    M.StepWithinSpace (List.ofFn x) S
        (tupleToSpaceCfg M n S x u).cfg (tupleToSpaceCfg M n S x v).cfg ↔
      stepWithSym M n S u v ((List.ofFn x)[u.2.1.val]?) := by
  set cu := tupleToSpaceCfg M n S x u
  set cv := tupleToSpaceCfg M n S x v
  rw [SpaceTM.stepWithinSpace_iff, SpaceTM.step_iff]
  have huS : M.UsesSpaceAtMost S cu.cfg := cu.usesSpace
  have hvS : M.UsesSpaceAtMost S cv.cfg := cv.usesSpace
  have huS' := SpaceTM.usesSpaceAtMost_iff.mp huS
  have hvS' := SpaceTM.usesSpaceAtMost_iff.mp hvS
  have huq : cu.cfg.q = u.1 := rfl
  have hvq : cv.cfg.q = v.1 := rfl
  have huin : cu.cfg.inPos = u.2.1.val := rfl
  have hvin : cv.cfg.inPos = v.2.1.val := rfl
  have huwp : cu.cfg.workPos = (u.2.2.1.val : ℤ) - (S : ℤ) := rfl
  have hvwp : cv.cfg.workPos = (v.2.2.1.val : ℤ) - (S : ℤ) := rfl
  have hcu_at : ∀ i : ℤ, (hi : |i| ≤ (S : ℤ)) →
      cu.cfg.work i = u.2.2.2 ⟨(i + (S : ℤ)).toNat, by rw [abs_le] at hi; omega⟩ := fun i hi ↦ by
    change (if h : |i| ≤ (S : ℤ) then _ else none) = _
    exact dite_eq_left hi
  have hcv_at : ∀ i : ℤ, (hi : |i| ≤ (S : ℤ)) →
      cv.cfg.work i = v.2.2.2 ⟨(i + (S : ℤ)).toNat, by rw [abs_le] at hi; omega⟩ := fun i hi ↦ by
    change (if h : |i| ≤ (S : ℤ) then _ else none) = _
    exact dite_eq_left hi
  have huwk : cu.cfg.work cu.cfg.workPos = u.2.2.2 u.2.2.1 := by
    have hle : |(u.2.2.1.val : ℤ) - (S : ℤ)| ≤ (S : ℤ) := by
      rw [abs_le]; have := u.2.2.1.isLt; omega
    rw [huwp, hcu_at _ hle]; simp
  have hwork_iff : ∀ w' : Option M.W,
      cv.cfg.work = Function.update cu.cfg.work cu.cfg.workPos w' ↔
        ∀ k : Fin (2 * S + 1), v.2.2.2 k = if k = u.2.2.1 then w' else u.2.2.2 k := by
    intro w'
    constructor
    · intro heq k
      have hk := congrFun heq ((k.val : ℤ) - (S : ℤ))
      have hkle : |(k.val : ℤ) - (S : ℤ)| ≤ (S : ℤ) := by
        rw [abs_le]; have := k.isLt; omega
      have hcv : cv.cfg.work ((k.val : ℤ) - (S : ℤ)) = v.2.2.2 k := by rw [hcv_at _ hkle]; simp
      have hcu : cu.cfg.work ((k.val : ℤ) - (S : ℤ)) = u.2.2.2 k := by rw [hcu_at _ hkle]; simp
      rw [hcv] at hk
      by_cases hku : k = u.2.2.1
      · subst hku
        rw [ite_eq_left rfl]
        have hpeq : (u.2.2.1.val : ℤ) - (S : ℤ) = cu.cfg.workPos := rfl
        rw [hpeq, Function.update_self] at hk
        exact hk
      · rw [ite_eq_right hku]
        have hpne : (k.val : ℤ) - (S : ℤ) ≠ cu.cfg.workPos := by
          rw [huwp]; intro h; apply hku; ext; omega
        rw [Function.update_of_ne hpne, hcu] at hk
        exact hk
    · intro hall
      funext i
      by_cases hi : |i| ≤ (S : ℤ)
      · let k : Fin (2 * S + 1) := ⟨(i + (S : ℤ)).toNat, by rw [abs_le] at hi; omega⟩
        have hki : (k.val : ℤ) - (S : ℤ) = i := by
          dsimp only [k]; rw [abs_le] at hi; omega
        rw [hcv_at i hi, hall k]
        by_cases hku : k = u.2.2.1
        · rw [ite_eq_left hku, ← hki, hku,
            show (u.2.2.1.val : ℤ) - (S : ℤ) = cu.cfg.workPos from rfl, Function.update_self]
        · have hpne : i ≠ cu.cfg.workPos := by
            rw [← hki, huwp]; intro h; apply hku; ext; omega
          rw [ite_eq_right hku, Function.update_of_ne hpne, hcu_at i hi]
      · have hgt : (S : ℤ) < |i| := lt_of_not_ge hi
        have hpne : i ≠ cu.cfg.workPos := by
          intro h; rw [h] at hgt; exact not_le.mpr hgt huS'.1
        rw [Function.update_of_ne hpne, huS'.2 i hgt, hvS'.2 i hgt]
  simp only [huS, hvS, true_and, huq, hvq, huin, hvin, huwk, hwork_iff]
  simp only [huwp, hvwp, List.length_ofFn, stepWithSym]

private noncomputable def baseLayered (M : SpaceTM Bool) (n S : ℕ) :
    LayeredUnbounded n (Fintype.card (CfgTuple M n S) * Fintype.card (CfgTuple M n S)) := by
  classical
  let V := Fintype.card (CfgTuple M n S)
  let eV := (Fintype.equivFin (CfgTuple M n S)).symm
  exact
    { size := n
      gates := fun k ↦ .compl (.input k)
      outputs := fun p ↦
        let uv := finProdFinEquiv.symm p
        let u := eV uv.1
        let v := eV uv.2
        if uv.1 = uv.2 then .const true
        else if hq : u.2.1.val < n then
          match decide (stepWithSym M n S u v (some true)),
                decide (stepWithSym M n S u v (some false)) with
          | true, true => .const true
          | false, false => .const false
          | true, false => .input ⟨u.2.1.val, hq⟩
          | false, true => .gate ⟨u.2.1.val, hq⟩
        else .const (decide (stepWithSym M n S u v none)) }

private lemma baseLayered_eval (M : SpaceTM Bool) (n S : ℕ) (x : Fin n → Bool)
    (p : Fin (Fintype.card (CfgTuple M n S) * Fintype.card (CfgTuple M n S))) :
    (baseLayered M n S).wireVal x le_rfl ((baseLayered M n S).outputs p) = true ↔
      ((finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm p).2 ∨
        stepWithSym M n S
          ((Fintype.equivFin (CfgTuple M n S)).symm (finProdFinEquiv.symm p).1)
          ((Fintype.equivFin (CfgTuple M n S)).symm (finProdFinEquiv.symm p).2)
          ((List.ofFn x)[((Fintype.equivFin (CfgTuple M n S)).symm
            (finProdFinEquiv.symm p).1).2.1.val]?)) := by
  classical
  set eV := (Fintype.equivFin (CfgTuple M n S)).symm
  set uv := finProdFinEquiv.symm p
  set u := eV uv.1
  set v := eV uv.2
  have hgateNeg : ∀ i : Fin n,
      (baseLayered M n S).wireVal x le_rfl (Wire.gate i) = !(x i) := by
    intro i
    let C := (baseLayered M n S).toCircuit (.const false)
    have hi : i.val < C.size := i.isLt
    change C.wireVal x le_rfl (Wire.gate i) = !(x i)
    rw [UnboundedCircuit.wireVal_def, Wire.evalVal_def]
    change C.gateVal x ⟨i.val, hi⟩ = !(x i)
    rw [UnboundedCircuit.gateVal_eq]
    have hgi : C.gates ⟨i.val, hi⟩ = .compl (.input i) := rfl
    rw [hgi, UnboundedGate.evalVal_compl, Wire.evalVal_def]
    rfl
  have hconst : ∀ b : Bool, (baseLayered M n S).wireVal x le_rfl (Wire.const b) = b := fun b ↦
    UnboundedCircuit.wireVal_const_bool _ _ _ b
  have hinput : ∀ i : Fin n, (baseLayered M n S).wireVal x le_rfl (Wire.input i) = x i := fun i ↦
    UnboundedCircuit.wireVal_input _ _ _ i
  change (baseLayered M n S).wireVal x le_rfl
    (if uv.1 = uv.2 then .const true
     else if hq : u.2.1.val < n then
       match decide (stepWithSym M n S u v (some true)),
             decide (stepWithSym M n S u v (some false)) with
       | true, true => .const true
       | false, false => .const false
       | true, false => .input ⟨u.2.1.val, hq⟩
       | false, true => .gate ⟨u.2.1.val, hq⟩
     else .const (decide (stepWithSym M n S u v none))) = true ↔ _
  split_ifs with huv hq
  · simp [huv, hconst]
  · have hget : (List.ofFn x)[u.2.1.val]? = some (x ⟨u.2.1.val, hq⟩) := by
      simp only [List.getElem?_ofFn, hq, ↓reduceDIte]
    rw [hget]
    simp only [huv, false_or]
    cases hbT : decide (stepWithSym M n S u v (some true)) <;>
      cases hbF : decide (stepWithSym M n S u v (some false)) <;>
      cases hx : x ⟨u.2.1.val, hq⟩
    all_goals
      dsimp only
      try rw [hconst]
      try rw [hinput]
      try rw [show (baseLayered M n S).wireVal x le_rfl (Wire.gate ⟨u.2.1.val, hq⟩) =
        !(x ⟨u.2.1.val, hq⟩) from hgateNeg ⟨u.2.1.val, hq⟩]
      simp_all
  · have hget : (List.ofFn x)[u.2.1.val]? = none := by
      simp only [List.getElem?_ofFn, hq, ↓reduceDIte]
    rw [hget]
    simp [huv, hconst]

private lemma baseLayered_depth_le (M : SpaceTM Bool) (n S : ℕ)
    (p : Fin (Fintype.card (CfgTuple M n S) * Fintype.card (CfgTuple M n S))) :
    (baseLayered M n S).wireDepth le_rfl ((baseLayered M n S).outputs p) ≤ 1 := by
  classical
  let C := (baseLayered M n S).toCircuit (.const false)
  have hle : n ≤ C.size := le_rfl
  have h0 : ∀ w : Wire (Fin n) n, C.wireDepth hle w ≤ 1 := by
    intro w
    cases w with
    | const b => rw [UnboundedCircuit.wireDepth_def, Wire.depthVal_def]; exact Nat.zero_le 1
    | input a => rw [UnboundedCircuit.wireDepth_def, Wire.depthVal_def]; exact Nat.zero_le 1
    | gate j =>
      rw [UnboundedCircuit.wireDepth_def, Wire.depthVal_def]
      change C.gateDepth ⟨j.val, j.isLt⟩ ≤ 1
      rw [UnboundedCircuit.gateDepth_eq]
      have hgi : C.gates ⟨j.val, j.isLt⟩ = .compl (.input j) := rfl
      rw [hgi, UnboundedGate.depthVal_compl, Wire.depthVal_def]
  exact h0 _

private noncomputable def reachLayered (M : SpaceTM Bool) (n S b : ℕ) :
    ℕ → LayeredUnbounded n (Fintype.card (CfgTuple M n S) * Fintype.card (CfgTuple M n S))
  | 0 => baseLayered M n S
  | K + 1 => stepLayered (b := b) (reachLayered M n S b K)

private lemma reachLayered_eval (M : SpaceTM Bool) (n S b : ℕ) (hb : 2 ≤ b) (K : ℕ)
    (x : Fin n → Bool)
    (p : Fin (Fintype.card (CfgTuple M n S) * Fintype.card (CfgTuple M n S))) :
    (reachLayered M n S b K).wireVal x le_rfl ((reachLayered M n S b K).outputs p) = true ↔
      RelPow (fun u v : Fin (Fintype.card (CfgTuple M n S)) ↦ u = v ∨
        stepWithSym M n S
          ((Fintype.equivFin (CfgTuple M n S)).symm u)
          ((Fintype.equivFin (CfgTuple M n S)).symm v)
          ((List.ofFn x)[((Fintype.equivFin (CfgTuple M n S)).symm u).2.1.val]?))
        (b ^ K) (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := by
  induction K generalizing p with
  | zero =>
    rw [reachLayered, baseLayered_eval, pow_zero, relPow_one_iff]
  | succ K ih =>
    rw [reachLayered, stepLayered_eval, pow_succ', relPow_mul_iff_exists_mid hb]
    refine exists_congr fun mid ↦ forall_congr' fun j ↦ ?_
    rw [ih, Equiv.symm_apply_apply]

private lemma reachLayered_depth_le (M : SpaceTM Bool) (n S b K : ℕ)
    (p : Fin (Fintype.card (CfgTuple M n S) * Fintype.card (CfgTuple M n S))) :
    (reachLayered M n S b K).wireDepth le_rfl ((reachLayered M n S b K).outputs p) ≤ 2 * K + 1 := by
  induction K generalizing p with
  | zero => exact baseLayered_depth_le M n S p
  | succ K ih =>
    have h := stepLayered_depth_le (b := b) (reachLayered M n S b K) ih p
    dsimp only [reachLayered]
    omega

private lemma reachLayered_size_le (M : SpaceTM Bool) (n S b K : ℕ)
    (hV : 1 ≤ Fintype.card (CfgTuple M n S)) (hb : 2 ≤ b)
    (hnV : n ≤ Fintype.card (CfgTuple M n S) ^ (b + 1)) :
    (reachLayered M n S b K).size ≤ (2 * K + 1) * Fintype.card (CfgTuple M n S) ^ (b + 1) := by
  induction K with
  | zero =>
    simpa [reachLayered, baseLayered] using hnV
  | succ K ih =>
    have h := stepLayered_size_le (b := b) (reachLayered M n S b K) hV hb
    dsimp only [reachLayered]
    nlinarith

private noncomputable def finalizeCircuit {n V : ℕ} (L : LayeredUnbounded n (V * V))
    (s₀ : Fin V) (targets : Finset (Fin V)) : UnboundedCircuit (Fin n) where
  size := L.size + 1
  gates k :=
    if hk : k.val < L.size then L.gates ⟨k.val, hk⟩
    else .sup (targets.image fun u ↦ (L.outputs (finProdFinEquiv (s₀, u))).castLE (by omega))
  output := Wire.gate ⟨L.size, Nat.lt_succ_self L.size⟩

private lemma finalizeCircuit_eval {n V : ℕ} (L : LayeredUnbounded n (V * V))
    (s₀ : Fin V) (targets : Finset (Fin V)) (x : Fin n → Bool) :
    (finalizeCircuit L s₀ targets).eval x = true ↔
      ∃ u ∈ targets, L.wireVal x le_rfl (L.outputs (finProdFinEquiv (s₀, u))) = true := by
  let C₁ := L.toCircuit (.const false)
  let C₂ := finalizeCircuit L s₀ targets
  have hle : C₁.size ≤ C₂.size := Nat.le_succ L.size
  have hg : ∀ k : Fin C₁.size, C₂.gates ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = C₁.gates k := fun k ↦
    dite_eq_left k.isLt
  rw [UnboundedCircuit.eval_def]
  change C₂.wireVal x le_rfl (Wire.gate ⟨L.size, Nat.lt_succ_self L.size⟩) = true ↔ _
  rw [UnboundedCircuit.wireVal_gate, UnboundedCircuit.gateVal_eq]
  have hgate : C₂.gates ⟨L.size, Nat.lt_succ_self L.size⟩ =
      .sup (targets.image fun u ↦ (L.outputs (finProdFinEquiv (s₀, u))).castLE le_rfl) :=
    dite_eq_right (Nat.lt_irrefl L.size)
  rw [hgate, UnboundedGate.evalVal_sup, finset_sup_bool_eq_true_iff]
  simp only [Finset.mem_image, exists_exists_and_eq_and]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  rw [Wire.castLE_rfl, ← UnboundedCircuit.wireVal_def C₂ x (k := L.size) (Nat.le_succ L.size)]
  exact Iff.of_eq (congrArg (· = true) (wireVal_eq_of_prefix C₁ C₂ hle hg x (k := L.size) le_rfl _))

private lemma finalizeCircuit_depth_le {n V D : ℕ} (L : LayeredUnbounded n (V * V))
    (s₀ : Fin V) (targets : Finset (Fin V))
    (hD : ∀ p : Fin (V * V), L.wireDepth le_rfl (L.outputs p) ≤ D) :
    (finalizeCircuit L s₀ targets).depth ≤ D + 1 := by
  let C₁ := L.toCircuit (.const false)
  let C₂ := finalizeCircuit L s₀ targets
  have hle : C₁.size ≤ C₂.size := Nat.le_succ L.size
  have hg : ∀ k : Fin C₁.size, C₂.gates ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = C₁.gates k := fun k ↦
    dite_eq_left k.isLt
  rw [UnboundedCircuit.depth_def]
  change C₂.wireDepth le_rfl (Wire.gate ⟨L.size, Nat.lt_succ_self L.size⟩) ≤ D + 1
  rw [UnboundedCircuit.wireDepth_def, Wire.depthVal_def]
  change C₂.gateDepth ⟨L.size, Nat.lt_succ_self L.size⟩ ≤ D + 1
  rw [UnboundedCircuit.gateDepth_eq]
  have hgate : C₂.gates ⟨L.size, Nat.lt_succ_self L.size⟩ =
      .sup (targets.image fun u ↦ (L.outputs (finProdFinEquiv (s₀, u))).castLE le_rfl) :=
    dite_eq_right (Nat.lt_irrefl L.size)
  rw [hgate, UnboundedGate.depthVal_sup]
  refine Nat.add_le_add_right (Finset.sup_le fun w hw ↦ ?_) 1
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hw
  rw [Wire.castLE_rfl, ← UnboundedCircuit.wireDepth_def C₂ (k := L.size) (Nat.le_succ L.size)]
  exact (wireDepth_eq_of_prefix C₁ C₂ hle hg (k := L.size) le_rfl _).trans_le (hD _)

end ReachCircuits

/-! ### 6. Main Subexponential Constant-Depth Simulation of `NL` and `L` -/

private lemma card_cfgTuple_le_pow (M : SpaceTM Bool) (c : ℕ) :
    ∃ M_exp : ℕ, 1 ≤ M_exp ∧ ∀ n : ℕ,
      Fintype.card (CfgTuple M n (c * (Nat.clog 2 (n + 2) + 1))) ≤ (n + 2) ^ M_exp := by
  let q := Fintype.card M.Q
  let w := Fintype.card M.W + 2
  refine ⟨q + 1 + (8 * c * w + 2 * (2 * c + 1) * w), by omega, fun n ↦ ?_⟩
  set S := c * (Nat.clog 2 (n + 2) + 1)
  have hcard : Fintype.card (CfgTuple M n S) =
      Fintype.card M.Q * (n + 1) * (2 * S + 1) * (Fintype.card M.W + 1) ^ (2 * S + 1) := by
    simp only [CfgTuple, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Fintype.card_option,
      Finset.prod_const, Finset.card_univ]
    ac_rfl
  rw [hcard]
  have hq_le : Fintype.card M.Q ≤ (n + 2) ^ q := by
    calc q ≤ 2 ^ q := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ (n + 2) ^ q := Nat.pow_le_pow_left (by omega) q
  have hn1 : n + 1 ≤ (n + 2) ^ 1 := by simp
  have hS_pow : (2 * S + 1) * (Fintype.card M.W + 1) ^ (2 * S + 1) ≤ w ^ (2 * (2 * S + 1)) := by
    have h1 : 2 * S + 1 ≤ 2 ^ (2 * S + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * S + 1) ≤ w ^ (2 * S + 1) := Nat.pow_le_pow_left (by omega) _
    have h3 : (Fintype.card M.W + 1) ^ (2 * S + 1) ≤ w ^ (2 * S + 1) :=
      Nat.pow_le_pow_left (by omega) _
    calc (2 * S + 1) * (Fintype.card M.W + 1) ^ (2 * S + 1)
        ≤ w ^ (2 * S + 1) * w ^ (2 * S + 1) := Nat.mul_le_mul (h1.trans h2) h3
      _ = w ^ (2 * (2 * S + 1)) := by rw [← pow_add]; congr 1; ring
  have hw2 : w ≤ 2 ^ w := Nat.le_of_lt Nat.lt_two_pow_self
  have hclog : 2 ^ Nat.clog 2 (n + 2) ≤ (n + 2) ^ 2 := by
    have hle : Nat.clog 2 (n + 2) ≤ Nat.log 2 (n + 2) + 1 :=
      Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self Nat.one_lt_two (n + 2)).le
    have h2 : 2 ^ (Nat.log 2 (n + 2) + 1) ≤ 2 * (n + 2) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    calc 2 ^ Nat.clog 2 (n + 2) ≤ 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.pow_le_pow_right (by omega) hle
      _ ≤ 2 * (n + 2) := h2
      _ ≤ (n + 2) ^ 2 := by nlinarith
  have hmain : w ^ (2 * (2 * S + 1)) ≤ (n + 2) ^ (8 * c * w + 2 * (2 * c + 1) * w) := by
    have h2S : 2 * (2 * S + 1) = 4 * c * Nat.clog 2 (n + 2) + 2 * (2 * c + 1) := by
      dsimp only [S]; ring
    calc w ^ (2 * (2 * S + 1))
        ≤ (2 ^ w) ^ (2 * (2 * S + 1)) := Nat.pow_le_pow_left hw2 _
      _ = 2 ^ (w * (4 * c * Nat.clog 2 (n + 2) + 2 * (2 * c + 1))) := by rw [← pow_mul, h2S]
      _ = (2 ^ Nat.clog 2 (n + 2)) ^ (4 * c * w) * (2 ^ (2 * (2 * c + 1) * w)) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ ((n + 2) ^ 2) ^ (4 * c * w) * (n + 2) ^ (2 * (2 * c + 1) * w) := by
          refine Nat.mul_le_mul (Nat.pow_le_pow_left hclog _) (Nat.pow_le_pow_left (by omega) _)
      _ = (n + 2) ^ (8 * c * w + 2 * (2 * c + 1) * w) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  calc Fintype.card M.Q * (n + 1) * (2 * S + 1) * (Fintype.card M.W + 1) ^ (2 * S + 1)
      = Fintype.card M.Q * (n + 1) * ((2 * S + 1) * (Fintype.card M.W + 1) ^ (2 * S + 1)) := by
        ring
    _ ≤ (n + 2) ^ q * (n + 2) ^ 1 * (n + 2) ^ (8 * c * w + 2 * (2 * c + 1) * w) :=
        Nat.mul_le_mul (Nat.mul_le_mul hq_le hn1) (hS_pow.trans hmain)
    _ = (n + 2) ^ (q + 1 + (8 * c * w + 2 * (2 * c + 1) * w)) := by rw [← pow_add, ← pow_add]

/-- **Subexponential constant-depth simulation of `NL`** (Allender et al. 2006, Lemma 8.1):
for every language `A` in `InNLOGSPACE id` and every integer $r \ge 1$, there exist a depth bound
$D$ and constant $C$ such that at every input length $n$, some `UnboundedCircuit (Fin n)` of depth
at most $D$ and size at most $C \cdot 2^{\lfloor n^{1/r} \rfloor}$ computes `langSlice A n`. -/
theorem nl_subexp_unbounded_circuits {A : Set (List Bool)}
    (hA : InNLOGSPACE (id : List Bool → List Bool) A) {r : ℕ} (hr : 1 ≤ r) :
    ∃ D C : ℕ, ∀ n : ℕ, ∃ cir : UnboundedCircuit (Fin n),
      cir.Computes (langSlice A n) ∧
      cir.depth ≤ D ∧
      cir.size ≤ C * 2 ^ intRoot r n := by
  classical
  obtain ⟨c, hAc⟩ := inNLOGSPACE_iff.mp hA
  obtain ⟨M, hM⟩ := inNSPACE_iff.mp hAc
  obtain ⟨M_exp, hM_pos, hV_bound⟩ := card_cfgTuple_le_pow M c
  let K := 2 * r * M_exp
  let A_const := 2 * r * M_exp
  let B_const := 5 + 16 * A_const ^ 2 + 4 * A_const
  let E_const := B_const ^ 2 + 3 * B_const
  refine ⟨2 * K + 2, (2 * K + 2) * 2 ^ E_const, fun n ↦ ?_⟩
  set S := c * (Nat.clog 2 (n + 2) + 1)
  set V := Fintype.card (CfgTuple M n S)
  let eV := Fintype.equivFin (CfgTuple M n S)
  have hV_le_pow : V ≤ (n + 2) ^ M_exp := hV_bound n
  have hV_ge_n : n + 1 ≤ V := by
    have hcard : V = Fintype.card M.Q * (n + 1) * (2 * S + 1) *
        (Fintype.card M.W + 1) ^ (2 * S + 1) := by
      simp only [V, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
        Fintype.card_option, Finset.prod_const, Finset.card_univ]
      ac_rfl
    have hQ : 1 ≤ Fintype.card M.Q := Fintype.card_pos_iff.mpr ⟨M.q₀⟩
    have hS : 1 ≤ 2 * S + 1 := Nat.succ_pos _
    have hW : 1 ≤ (Fintype.card M.W + 1) ^ (2 * S + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [hcard]
    calc n + 1 = 1 * (n + 1) * 1 * 1 := by ring
      _ ≤ Fintype.card M.Q * (n + 1) * (2 * S + 1) * (Fintype.card M.W + 1) ^ (2 * S + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ hQ) hS) hW
  have hV_pos : 1 ≤ V := by omega
  let t := intRoot (2 * r) n
  let b := t + 2
  have hb2 : 2 ≤ b := by omega
  have hV_le_bK : V ≤ b ^ K := by
    have ht_lt : n < (t + 1) ^ (2 * r) := lt_succ_intRoot_pow (by omega) n
    have hn2_le : n + 2 ≤ b ^ (2 * r) := add_two_le_add_two_pow (by omega) n ht_lt
    calc V ≤ (n + 2) ^ M_exp := hV_le_pow
      _ ≤ (b ^ (2 * r)) ^ M_exp := Nat.pow_le_pow_left hn2_le M_exp
      _ = b ^ K := (pow_mul b (2 * r) M_exp).symm
  let s₀ : Fin V := eV (M.q₀, ⟨0, Nat.succ_pos n⟩, ⟨S, by omega⟩, fun _ ↦ none)
  let targets : Finset (Fin V) := Finset.univ.filter fun u ↦ (eV.symm u).1 ∈ M.accept
  let reachCir := reachLayered M n S b K
  let cir := finalizeCircuit reachCir s₀ targets
  refine ⟨cir, UnboundedCircuit.computes_iff.mpr fun x ↦ ?_, ?_, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [langSlice_eq_true_iff, finalizeCircuit_eval]
    set w := List.ofFn x
    have hw_len : w.length = n := List.length_ofFn
    have hM_w := hM w
    have hiff_acc : w ∈ A ↔ M.AcceptsInSpace S w :=
      ⟨fun hwA ↦ by simpa only [id_eq, hw_len] using hM_w.1 hwA, fun hacc ↦ hM_w.2 hacc.accepts⟩
    rw [hiff_acc, SpaceTM.acceptsInSpace_iff]
    let StepRel : Fin V → Fin V → Prop :=
      fun u v ↦ u = v ∨ stepWithSym M n S (eV.symm u) (eV.symm v) (w[(eV.symm u).2.1.val]?)
    have hStepRefl : ∀ u : Fin V, StepRel u u := fun _ ↦ Or.inl rfl
    constructor
    · rintro ⟨u, hu_mem, hu_eval⟩
      have hu_acc : (eV.symm u).1 ∈ M.accept := (Finset.mem_filter.mp hu_mem).2
      have hiPow : RelPow StepRel (b ^ K) s₀ u := by
        have h := (reachLayered_eval M n S b hb2 K x (finProdFinEquiv (s₀, u))).mp hu_eval
        simpa only [Equiv.symm_apply_apply] using h
      have hiRefl : Relation.ReflTransGen StepRel s₀ u :=
        (reflTransGen_iff_relPow_of_card_le hStepRefl hV_le_bK s₀ u).mpr hiPow
      have hLiftBack : ∀ {z : Fin V}, Relation.ReflTransGen StepRel s₀ z →
          Relation.ReflTransGen (M.StepWithinSpace w S)
            (M.initCfg w) (tupleToSpaceCfg M n S x (eV.symm z)).cfg := by
        intro z hz
        induction hz with
        | refl =>
          have hs0 : tupleToSpaceCfg M n S x (eV.symm s₀) = M.initSpaceCfg w S := by
            dsimp only [s₀]
            rw [Equiv.symm_apply_apply, ← tupleToSpaceCfg_init M n S x, tupleToSpaceCfg_left_inv]
          rw [hs0, SpaceTM.initSpaceCfg_cfg]
        | @tail a d _ hstep ih =>
          rcases hstep with rfl | hedge
          · exact ih
          · exact ih.tail
              ((stepWithinSpace_iff_stepWithSym M n S x (eV.symm a) (eV.symm d)).mpr hedge)
      exact ⟨(tupleToSpaceCfg M n S x (eV.symm u)).cfg, hLiftBack hiRefl, hu_acc⟩
    · rintro ⟨c, hreach, hcacc⟩
      have hLiftFwd : ∀ {c' : M.Cfg w},
          Relation.ReflTransGen (M.StepWithinSpace w S) (M.initCfg w) c' →
          ∃ (hsp : M.UsesSpaceAtMost S c'),
            Relation.ReflTransGen StepRel s₀ (eV (spaceCfgToTuple M n S x ⟨c', hsp⟩)) := by
        intro c' hrc'
        induction hrc' with
        | refl =>
          refine ⟨M.usesSpaceAtMost_initCfg S w, ?_⟩
          have heqCfg : (⟨M.initCfg w, M.usesSpaceAtMost_initCfg S w⟩ : M.SpaceCfg w S) =
              M.initSpaceCfg w S := (SpaceTM.initSpaceCfg_def M w S).symm
          have hinit :
              eV (spaceCfgToTuple M n S x ⟨M.initCfg w, M.usesSpaceAtMost_initCfg S w⟩) = s₀ := by
            rw [heqCfg]; exact congrArg eV (tupleToSpaceCfg_init M n S x)
          rw [hinit]
        | @tail a d _ had ih =>
          obtain ⟨haS, hrel⟩ := ih
          have hdS : M.UsesSpaceAtMost S d := (SpaceTM.stepWithinSpace_iff.mp had).2.1
          refine ⟨hdS, hrel.tail (Or.inr ?_)⟩
          have ha' : tupleToSpaceCfg M n S x (eV.symm (eV (spaceCfgToTuple M n S x ⟨a, haS⟩))) =
              ⟨a, haS⟩ := by
            rw [Equiv.symm_apply_apply, tupleToSpaceCfg_left_inv]
          have hd' : tupleToSpaceCfg M n S x (eV.symm (eV (spaceCfgToTuple M n S x ⟨d, hdS⟩))) =
              ⟨d, hdS⟩ := by
            rw [Equiv.symm_apply_apply, tupleToSpaceCfg_left_inv]
          rw [← stepWithinSpace_iff_stepWithSym, ha', hd']
          exact had
      obtain ⟨hcS, hrel⟩ := hLiftFwd hreach
      let u : Fin V := eV (spaceCfgToTuple M n S x ⟨c, hcS⟩)
      have hu_acc : (eV.symm u).1 ∈ M.accept := by
        dsimp only [u]; rw [Equiv.symm_apply_apply]; exact hcacc
      have hu_mem : u ∈ targets := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_acc⟩
      have hu_pow : RelPow StepRel (b ^ K) s₀ u :=
        (reflTransGen_iff_relPow_of_card_le hStepRefl hV_le_bK s₀ u).mp hrel
      refine ⟨u, hu_mem, ?_⟩
      rw [reachLayered_eval M n S b hb2 K x, Equiv.symm_apply_apply]
      exact hu_pow
  · exact (finalizeCircuit_depth_le reachCir s₀ targets (reachLayered_depth_le M n S b K)).trans
      (by omega)
  · dsimp only [cir, finalizeCircuit, reachCir]
    have hnV : n ≤ V ^ (b + 1) := by
      calc n ≤ V := by omega
        _ = V ^ 1 := (pow_one V).symm
        _ ≤ V ^ (b + 1) := Nat.pow_le_pow_right hV_pos (by omega)
    have hsize := reachLayered_size_le M n S b K hV_pos hb2 hnV
    have hVb : V ^ (b + 1) ≤ 2 ^ E_const * 2 ^ intRoot r n := by
      have ht_lt : n < (t + 1) ^ (2 * r) := lt_succ_intRoot_pow (by omega) n
      have hn2_le : n + 2 ≤ (t + 2) ^ (2 * r) := add_two_le_add_two_pow (by omega) n ht_lt
      have ht2_pow : t + 2 ≤ 2 ^ (Nat.log 2 (t + 2) + 1) :=
        (Nat.lt_pow_succ_log_self Nat.one_lt_two (t + 2)).le
      have hV_le_2 : V ≤ 2 ^ (2 * r * M_exp * (Nat.log 2 (t + 2) + 1)) := by
        calc V ≤ (n + 2) ^ M_exp := hV_le_pow
          _ ≤ ((t + 2) ^ (2 * r)) ^ M_exp := Nat.pow_le_pow_left hn2_le M_exp
          _ ≤ ((2 ^ (Nat.log 2 (t + 2) + 1)) ^ (2 * r)) ^ M_exp :=
              Nat.pow_le_pow_left (Nat.pow_le_pow_left ht2_pow _) M_exp
          _ = 2 ^ (2 * r * M_exp * (Nat.log 2 (t + 2) + 1)) := by
              rw [← pow_mul, ← pow_mul]
              congr 1
              ring
      have hexp : A_const * (t + 3) * (Nat.log 2 (t + 2) + 1) ≤ t ^ 2 + E_const :=
        mul_log_bound A_const t
      have ht_sq : t ^ 2 ≤ intRoot r n := intRoot_sq_le hr n
      calc V ^ (b + 1)
          ≤ (2 ^ (2 * r * M_exp * (Nat.log 2 (t + 2) + 1))) ^ (t + 3) :=
            Nat.pow_le_pow_left hV_le_2 (t + 3)
        _ = 2 ^ (A_const * (t + 3) * (Nat.log 2 (t + 2) + 1)) := by
            rw [← pow_mul]
            congr 1
            dsimp only [A_const]
            ring
        _ ≤ 2 ^ (t ^ 2 + E_const) := Nat.pow_le_pow_right (by omega) hexp
        _ ≤ 2 ^ (intRoot r n + E_const) :=
            Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right ht_sq E_const)
        _ = 2 ^ E_const * 2 ^ intRoot r n := by rw [pow_add, mul_comm]
    have hpos2 : 1 ≤ V ^ (b + 1) := Nat.one_le_pow _ _ hV_pos
    have hstep1 : (reachLayered M n S b K).size + 1 ≤ (2 * K + 2) * V ^ (b + 1) := by
      nlinarith
    calc (reachLayered M n S b K).size + 1
        ≤ (2 * K + 2) * V ^ (b + 1) := hstep1
      _ ≤ (2 * K + 2) * (2 ^ E_const * 2 ^ intRoot r n) := Nat.mul_le_mul_left _ hVb
      _ = (2 * K + 2) * 2 ^ E_const * 2 ^ intRoot r n := (mul_assoc _ _ _).symm

/-- **Subexponential constant-depth simulation of `L`**: deterministic specialization of
`nl_subexp_unbounded_circuits` via `InDLOGSPACE.inNLOGSPACE`. -/
theorem l_subexp_unbounded_circuits {A : Set (List Bool)}
    (hA : InDLOGSPACE A) {r : ℕ} (hr : 1 ≤ r) :
    ∃ D C : ℕ, ∀ n : ℕ, ∃ cir : UnboundedCircuit (Fin n),
      cir.Computes (langSlice A n) ∧
      cir.depth ≤ D ∧
      cir.size ≤ C * 2 ^ intRoot r n :=
  nl_subexp_unbounded_circuits hA.inNLOGSPACE hr

/-- Real-exponent form of `nl_subexp_unbounded_circuits`: for every $\varepsilon > 0$, circuits of
constant depth and size at most $C \cdot 2^{n^\varepsilon}$ decide `A ∈ NL`. -/
theorem nl_subexp_unbounded_circuits_rpow {A : Set (List Bool)}
    (hA : InNLOGSPACE (id : List Bool → List Bool) A) {ε : ℝ} (hε : 0 < ε) :
    ∃ D C : ℕ, ∀ n : ℕ, ∃ cir : UnboundedCircuit (Fin n),
      cir.Computes (langSlice A n) ∧
      cir.depth ≤ D ∧
      (cir.size : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ε) := by
  let r : ℕ := max (Nat.ceil (1 / ε)) 1
  have hr1 : 1 ≤ r := le_max_right _ _
  obtain ⟨D, C, hDC⟩ := nl_subexp_unbounded_circuits hA hr1
  refine ⟨D, C + 1, fun n ↦ ?_⟩
  obtain ⟨cir, hcomp, hdepth, hsize⟩ := hDC n
  refine ⟨cir, hcomp, hdepth, ?_⟩
  have hcast : (cir.size : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ (intRoot r n : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hsize
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : intRoot r 0 = 0 := by
      have hpow0 := intRoot_pow_le hr1 0
      rcases Nat.eq_zero_or_pos (intRoot r 0) with h | hpos
      · exact h
      · have := Nat.one_le_pow r (intRoot r 0) hpos; omega
    rw [h0] at hcast
    have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((0 : ℝ) ^ ε) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    push_cast at hcast ⊢; nlinarith
  · have hr_ge : 1 / ε ≤ (r : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast le_max_left _ _)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hexp_le : 1 / (r : ℝ) ≤ ε := by
      rw [div_le_iff₀ hr_pos]
      have := mul_le_mul_of_nonneg_left hr_ge hε.le; rwa [mul_one_div_cancel hε.ne'] at this
    have hroot : (intRoot r n : ℝ) ≤ (n : ℝ) ^ ε :=
      (intRoot_cast_le_rpow hr1 n).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hexp_le)
    have h2 : (2 : ℝ) ^ (intRoot r n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hroot
    exact hcast.trans (mul_le_mul (by push_cast; linarith) h2 (by positivity) (by positivity))

/-- Real-exponent form of `l_subexp_unbounded_circuits` (Allender et al. 2006, Lemma 8.1). -/
theorem l_subexp_unbounded_circuits_rpow {A : Set (List Bool)}
    (hA : InDLOGSPACE A) {ε : ℝ} (hε : 0 < ε) :
    ∃ D C : ℕ, ∀ n : ℕ, ∃ cir : UnboundedCircuit (Fin n),
      cir.Computes (langSlice A n) ∧
      cir.depth ≤ D ∧
      (cir.size : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ ε) :=
  nl_subexp_unbounded_circuits_rpow hA.inNLOGSPACE hε

/-! ### 7. Polylogarithmically Padded `NL` and `L` Languages in `AC⁰` -/

/-- The padded language evaluating `A` on the $m(N)$-bit prefix of each $N$-bit input
(`m N ≤ N`). -/
def paddedLanguage (A : Set (List Bool)) (m : ℕ → ℕ) (hm : ∀ N, m N ≤ N) :
    Set (List Bool) :=
  { w | List.ofFn (fun i : Fin (m w.length) ↦ w[Fin.castLE (hm w.length) i]) ∈ A }

/-- Slice evaluation for `paddedLanguage`. -/
@[simp]
theorem slice_paddedLanguage (A : Set (List Bool)) (m : ℕ → ℕ) (hm : ∀ N, m N ≤ N)
    (N : ℕ) (x : Fin N → Bool) :
    langSlice (paddedLanguage A m hm) N x =
      langSlice A (m N) (fun i ↦ x (Fin.castLE (hm N) i)) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [langSlice_eq_true_iff, paddedLanguage, Set.mem_ofPred_eq]
  have hlen : (List.ofFn x).length = N := List.length_ofFn
  have hlist : List.ofFn (fun i : Fin (m (List.ofFn x).length) ↦
      (List.ofFn x)[Fin.castLE (hm (List.ofFn x).length) i]) =
      List.ofFn (fun i : Fin (m N) ↦ x (Fin.castLE (hm N) i)) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
    simp [hlen]
  rw [hlist]

/-- Word-membership characterization for `paddedLanguage`. -/
@[simp]
theorem mem_paddedLanguage (A : Set (List Bool)) (m : ℕ → ℕ) (hm : ∀ N, m N ≤ N)
    (w : List Bool) :
    w ∈ paddedLanguage A m hm ↔
      langSlice A (m w.length) (fun i ↦ w[Fin.castLE (hm w.length) i]) = true := by
  simp [paddedLanguage, langSlice_eq_true_iff]

/-- Prefix padding preserves monotonicity of slices. -/
theorem monotone_slice_paddedLanguage {A : Set (List Bool)} {m : ℕ → ℕ} (hm : ∀ N, m N ≤ N)
    {N : ℕ} (hmono : Monotone (langSlice A (m N))) :
    Monotone (langSlice (paddedLanguage A m hm) N) := by
  intro x y hxy
  rw [slice_paddedLanguage, slice_paddedLanguage]
  exact hmono fun i ↦ hxy (Fin.castLE (hm N) i)

/-- **Polylogarithmically padded `NL` is in `AC⁰`**: if `A ∈ InNLOGSPACE id` and
$m(N) \le \min(N,\; c (\lfloor \log_2 N \rfloor + 1)^d)$ for constants $c, d$, then the slice family
of `paddedLanguage A m hm` lies in `BooleanCircuit.InAC0`. -/
theorem mem_AC0_of_mem_NL_padded {A : Set (List Bool)}
    (hA : InNLOGSPACE (id : List Bool → List Bool) A)
    {m : ℕ → ℕ} (hm : ∀ N, m N ≤ N) {c d : ℕ}
    (hpolylog : ∀ N, m N ≤ c * (Nat.log2 N + 1) ^ d) :
    InAC0 (langSlice (paddedLanguage A m hm)) := by
  let r := max d 1
  have hr1 : 1 ≤ r := le_max_right _ _
  obtain ⟨D, C, hDC⟩ := nl_subexp_unbounded_circuits hA hr1
  refine inAC0_iff.mpr ⟨D, C * 2 ^ (c + 1), c + 1, fun N ↦ ?_⟩
  obtain ⟨cir, hcomp, hdepth, hsize⟩ := hDC (m N)
  let paddedCir := mapInputCircuit (Fin.castLE (hm N)) cir
  refine ⟨paddedCir, ?_, ?_, UnboundedCircuit.computes_iff.mpr fun x ↦ ?_⟩
  · rw [depth_mapInputCircuit_eq]; exact hdepth
  · change cir.size ≤ C * 2 ^ (c + 1) * (N + 1) ^ (c + 1)
    have hm_pow : m N ≤ ((c + 1) * (Nat.log2 N + 1)) ^ r := by
      have hc_le : c ≤ (c + 1) ^ r := by
        calc c ≤ c + 1 := Nat.le_succ c
          _ = (c + 1) ^ 1 := (pow_one _).symm
          _ ≤ (c + 1) ^ r := Nat.pow_le_pow_right (Nat.succ_pos c) hr1
      have hd_le : (Nat.log2 N + 1) ^ d ≤ (Nat.log2 N + 1) ^ r :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      calc m N ≤ c * (Nat.log2 N + 1) ^ d := hpolylog N
        _ ≤ (c + 1) ^ r * (Nat.log2 N + 1) ^ r := Nat.mul_le_mul hc_le hd_le
        _ = ((c + 1) * (Nat.log2 N + 1)) ^ r := (mul_pow _ _ _).symm
    have hroot_le : intRoot r (m N) ≤ (c + 1) * (Nat.log2 N + 1) := by
      by_contra hgt
      push Not at hgt
      have h1 : ((c + 1) * (Nat.log2 N + 1) + 1) ^ r ≤ m N :=
        (le_intRoot_iff hr1).mp hgt
      have h2 : ((c + 1) * (Nat.log2 N + 1)) ^ r < ((c + 1) * (Nat.log2 N + 1) + 1) ^ r :=
        Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)
      omega
    have hpow2 : 2 ^ intRoot r (m N) ≤ 2 ^ (c + 1) * (N + 1) ^ (c + 1) := by
      calc 2 ^ intRoot r (m N)
          ≤ 2 ^ ((c + 1) * (Nat.log2 N + 1)) := Nat.pow_le_pow_right (by omega) hroot_le
        _ = (2 ^ (Nat.log2 N + 1)) ^ (c + 1) := by rw [mul_comm, pow_mul]
        _ ≤ (2 * (N + 1)) ^ (c + 1) :=
            Nat.pow_le_pow_left (two_pow_log2_succ_le N) (c + 1)
        _ = 2 ^ (c + 1) * (N + 1) ^ (c + 1) := mul_pow _ _ _
    calc cir.size ≤ C * 2 ^ intRoot r (m N) := hsize
      _ ≤ C * (2 ^ (c + 1) * (N + 1) ^ (c + 1)) := Nat.mul_le_mul_left C hpow2
      _ = C * 2 ^ (c + 1) * (N + 1) ^ (c + 1) := (mul_assoc _ _ _).symm
  · rw [eval_mapInputCircuit, UnboundedCircuit.computes_iff.mp hcomp, slice_paddedLanguage]; rfl

/-- **Polylogarithmically padded `L` is in `AC⁰`**: specialization of `mem_AC0_of_mem_NL_padded`
via `InDLOGSPACE.inNLOGSPACE`. -/
theorem mem_AC0_of_mem_L_padded {A : Set (List Bool)}
    (hA : InDLOGSPACE A)
    {m : ℕ → ℕ} (hm : ∀ N, m N ≤ N) {c d : ℕ}
    (hpolylog : ∀ N, m N ≤ c * (Nat.log2 N + 1) ^ d) :
    InAC0 (langSlice (paddedLanguage A m hm)) :=
  mem_AC0_of_mem_NL_padded hA.inNLOGSPACE hm hpolylog

section SanityCheck

private lemma padded_univ_mem_AC0 :
    InAC0 (langSlice (paddedLanguage (Set.univ : Set (List Bool)) (fun N ↦ min (Nat.log2 N) N)
      (fun _ ↦ Nat.min_le_right _ _))) := by
  refine mem_AC0_of_mem_NL_padded (InNLOGSPACE.univ _)
    (fun _ ↦ Nat.min_le_right _ _) (c := 1) (d := 1) fun N ↦ ?_
  simp only [one_mul, pow_one]
  exact (Nat.min_le_left _ _).trans (Nat.le_succ _)

end SanityCheck

end Circuit

end PaperLib
