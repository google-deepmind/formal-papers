module

public import PaperLib.Combinatorics.Enumerative.RStirling

import Mathlib.GroupTheory.Perm.Option

/-!
# Broder's $r$-Stirling Numbers of the First Kind, Generating Series, and Transform Inversion

Complementing `PaperLib.Combinatorics.Enumerative.RStirling`, this module develops Broder's
unsigned and signed $r$-Stirling numbers of the first kind (A. Z. Broder, *The $r$-Stirling
numbers*, Discrete Math. 49 (1984), 241--259), their bijective characterization via restricted
permutation cycles, rising- and falling-factorial polynomial generating functions, formal column
power-series identities, Broder's monotone-tuple product formula, two-sided orthogonality with
`Nat.rStirlingSecond`, and bidirectional linear inversion over arbitrary additive commutative
groups.

## Main declarations

- `PaperLib.Nat.rStirlingFirst`, `PaperLib.Nat.signedRStirlingFirst`,
  `PaperLib.Nat.rStirlingSecond_succ_zero`: recursive definitions of $\genfrac{[}{]}{0pt}{}{n}{m}_r$
  and $s_r(n, m) = (-1)^{n - m} \genfrac{[}{]}{0pt}{}{n}{m}_r$, with boundary, diagonal, column,
  recurrence, and $r = 0, 1$ specialization APIs.
- `PaperLib.Fintype.instDecidablePairwise`,
  `PaperLib.Equiv.Perm.card_filter_orbitCount_pairwise_not_sameCycle`: decidability of `Pairwise`
  on finite types and bijective enumeration of $r$-cycle-separated permutations.
- `PaperLib.Nat.sum_rStirlingFirst_add_mul_X_pow`, `PaperLib.Nat.sum_rStirlingFirst_mul_X_pow`,
  `PaperLib.Nat.sum_signedRStirlingFirst_mul_X_pow`,
  `PaperLib.Nat.X_pow_eq_sum_rStirlingSecond_mul_prod`,
  `PaperLib.PowerSeries.rStirlingSecondColSeries`,
  `PaperLib.PowerSeries.prod_one_sub_mul_rStirlingSecondColSeries`: shifted Pochhammer polynomial
  expansions and formal column power-series identities.
- `PaperLib.Nat.sum_signedRStirlingFirst_mul_rStirlingSecond`,
  `PaperLib.Nat.sum_Icc_signedRStirlingFirst_mul_rStirlingSecond`,
  `PaperLib.Nat.sum_rStirlingSecond_mul_signedRStirlingFirst`,
  `PaperLib.Nat.sum_Icc_rStirlingSecond_mul_signedRStirlingFirst`,
  `PaperLib.Nat.sum_signedRStirlingFirst_succ_mul_rStirlingSecond_succ`,
  `PaperLib.Nat.sum_rStirlingSecond_succ_mul_signedRStirlingFirst_succ`,
  `PaperLib.Nat.rStirling_inversion_iff`, `PaperLib.Nat.rStirling_succ_inversion_iff`: two-sided
  orthogonality, successor-shifted orthogonality, and bidirectional $r$-Stirling linear inversion.
- `PaperLib.Nat.rStirlingSecond_add_eq_sum_monotone_prod`,
  `PaperLib.Nat.sum_monotone_prod_sub_eq_rStirlingSecond`: Broder's monotone-tuple product
  formulas.

## References

* Takao Komatsu, *Recurrence relations of poly-Cauchy numbers by the $r$-Stirling transform*,
  arXiv:2103.15291 (2021) (source licensed under CC0 1.0).
-/

public section

open scoped Finset PowerSeries
open Polynomial

namespace PaperLib.Fintype

/-- On a finite type with decidable equality, `Pairwise R` is decidable for any decidable binary
relation `R`. -/
scoped instance instDecidablePairwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) [DecidableRel R] : Decidable (Pairwise R) :=
  decidable_of_iff (∀ i j, i ≠ j → R i j) ⟨fun h _ _ hij ↦ h _ _ hij, fun h _ _ hij ↦ h hij⟩

end PaperLib.Fintype

open scoped PaperLib.Fintype

/-! ### Recursive definitions and elementary properties of Broder's $r$-Stirling numbers -/

namespace PaperLib.Nat

open _root_.Nat

/-- Boundary vanishing $\genfrac{\{}{\}}{0pt}{}{n + 1}{0}_r = 0$. -/
@[simp, grind =] theorem rStirlingSecond_succ_zero (r n : ℕ) :
    rStirlingSecond r (n + 1) 0 = 0 := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp
  · exact rStirlingSecond_eq_zero_of_lt_right hr

private lemma rStirlingSecond_zero (r m : ℕ) :
    rStirlingSecond r 0 m = if r = 0 ∧ m = 0 then 1 else 0 := by
  rcases r.eq_zero_or_pos with rfl | hr
  · cases m <;> simp
  · rw [rStirlingSecond_eq_zero_of_lt_left hr]; simp [hr.ne']

private lemma rStirlingSecond_succ_self_right {r n : ℕ} (h : r ≤ n) :
    rStirlingSecond r (n + 1) r = r * rStirlingSecond r n r := by
  rw [rStirlingSecond_self_left_eq_pow (Nat.le_succ_of_le h),
    rStirlingSecond_self_left_eq_pow h, show n + 1 - r = (n - r) + 1 by omega, _root_.pow_succ']

private lemma rTri_eq_of_ge {r₀ : ℕ} {F G c : ℕ → ℕ → ℕ}
    (hbase : ∀ m, F r₀ m = G r₀ m) (hsF : ∀ n, F (n + 1) 0 = 0) (hsG : ∀ n, G (n + 1) 0 = 0)
    (hrecF : ∀ n ≥ r₀, ∀ m, F (n + 1) (m + 1) = c n m * F n (m + 1) + F n m)
    (hrecG : ∀ n m, G (n + 1) (m + 1) = c n m * G n (m + 1) + G n m)
    {n : ℕ} (hn : r₀ ≤ n) (m : ℕ) : F n m = G n m := by
  induction n, hn using Nat.le_induction generalizing m with
  | base => exact hbase m
  | succ n hn ih => cases m with
    | zero => rw [hsF, hsG]
    | succ m => rw [hrecF n hn m, hrecG n m, ih (m + 1), ih m]

/-- Broder's unsigned $r$-Stirling number of the first kind $\genfrac{[}{]}{0pt}{}{n}{m}_r$,
counting permutations of an $n$-element set into $m$ disjoint cycles such that $r$ distinguished
elements lie in pairwise distinct cycles. -/
@[expose] def rStirlingFirst (r : ℕ) : ℕ → ℕ → ℕ
  | 0, m => if r = 0 ∧ m = 0 then 1 else 0
  | n + 1, m =>
    if n + 1 < r then 0 else if n + 1 = r then (if m = r then 1 else 0)
    else match m with | 0 => 0 | m' + 1 => n * rStirlingFirst r n (m' + 1) + rStirlingFirst r n m'

/-- Definitional unfolding of `PaperLib.Nat.rStirlingFirst`. -/
theorem rStirlingFirst_def (r n m : ℕ) :
    rStirlingFirst r n m = match n with
      | 0 => if r = 0 ∧ m = 0 then 1 else 0
      | n + 1 => if n + 1 < r then 0 else if n + 1 = r then (if m = r then 1 else 0)
        else match m with
          | 0 => 0 | m' + 1 => n * rStirlingFirst r n (m' + 1) + rStirlingFirst r n m' := by
  cases n <;> rfl

/-- Evaluation of `Nat.rStirlingFirst` at `n = 0`. -/
theorem rStirlingFirst_zero (r m : ℕ) :
    rStirlingFirst r 0 m = if r = 0 ∧ m = 0 then 1 else 0 := rfl

@[simp, grind =] theorem rStirlingFirst_succ_zero (r n : ℕ) : rStirlingFirst r (n + 1) 0 = 0 := by
  simp only [rStirlingFirst]; split_ifs <;> omega

/-- Boundary vanishing $\genfrac{[}{]}{0pt}{}{n}{0}_r = 0$ for $1 \le n$. -/
theorem rStirlingFirst_zero_right {r n : ℕ} (hn : 1 ≤ n) : rStirlingFirst r n 0 = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact rStirlingFirst_succ_zero r n

/-- Unsigned $r$-Stirling numbers of the first kind vanish when $n < r$. -/
theorem rStirlingFirst_eq_zero_of_lt_left {r n m : ℕ} (h : n < r) : rStirlingFirst r n m = 0 := by
  cases n <;> simp [rStirlingFirst, h, Nat.ne_of_gt h]

/-- Initial-row evaluation $\genfrac{[}{]}{0pt}{}{r}{m}_r = \delta_{m, r}$. -/
theorem rStirlingFirst_self_left (r m : ℕ) :
    rStirlingFirst r r m = if m = r then 1 else 0 := by cases r <;> simp [rStirlingFirst]

@[simp, grind =] theorem rStirlingFirst_self_self (r : ℕ) : rStirlingFirst r r r = 1 := by
  simp [rStirlingFirst_self_left]

/-- Triangular recurrence for `Nat.rStirlingFirst` when $r \le n$. -/
theorem rStirlingFirst_succ_succ_of_le {r n m : ℕ} (h : r ≤ n) :
    rStirlingFirst r (n + 1) (m + 1) = n * rStirlingFirst r n (m + 1) + rStirlingFirst r n m := by
  simp [rStirlingFirst, show ¬ n + 1 < r by omega, show ¬ n + 1 = r by omega]

/-- Predecessor recurrence for `Nat.rStirlingFirst` when $r < n$ and $1 \le m$. -/
theorem rStirlingFirst_of_gt {r n m : ℕ} (hn : r < n) (hm : 1 ≤ m) :
    rStirlingFirst r n m =
      (n - 1) * rStirlingFirst r (n - 1) m + rStirlingFirst r (n - 1) (m - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa using rStirlingFirst_succ_succ_of_le (m := m') (by omega : r ≤ n')

/-- Unsigned $r$-Stirling numbers of the first kind vanish when $m < r$. -/
theorem rStirlingFirst_eq_zero_of_lt_right :
    ∀ {r n m : ℕ}, m < r → rStirlingFirst r n m = 0
  | _, 0, m, h => by rw [rStirlingFirst_zero]; simp [Nat.ne_of_gt (Nat.lt_of_le_of_lt m.zero_le h)]
  | r, n + 1, m, h => by
    rcases lt_trichotomy (n + 1) r with hlt | heq | hgt
    · exact rStirlingFirst_eq_zero_of_lt_left hlt
    · rw [heq, rStirlingFirst_self_left, ite_eq_right (Nat.ne_of_lt h)]
    · cases m with
      | zero => exact rStirlingFirst_succ_zero r n
      | succ _ =>
        rw [rStirlingFirst_succ_succ_of_le (by omega), rStirlingFirst_eq_zero_of_lt_right h,
          rStirlingFirst_eq_zero_of_lt_right (Nat.lt_of_succ_lt h)]
        simp

/-- Unsigned $r$-Stirling numbers of the first kind vanish above the main diagonal ($n < m$). -/
theorem rStirlingFirst_eq_zero_of_lt :
    ∀ {r n m : ℕ}, n < m → rStirlingFirst r n m = 0
  | _, 0, _, h => by rw [rStirlingFirst_zero]; simp [Nat.ne_of_gt h]
  | r, n + 1, m, h => by
    rcases lt_trichotomy (n + 1) r with hlt | heq | hgt
    · exact rStirlingFirst_eq_zero_of_lt_left hlt
    · rw [heq] at h ⊢; rw [rStirlingFirst_self_left, ite_eq_right (Nat.ne_of_gt h)]
    · cases m with
      | zero => omega
      | succ _ =>
        rw [rStirlingFirst_succ_succ_of_le (by omega),
          rStirlingFirst_eq_zero_of_lt (Nat.lt_of_succ_lt h),
          rStirlingFirst_eq_zero_of_lt (Nat.lt_of_succ_lt_succ h)]
        simp

/-- Main-diagonal evaluation $\genfrac{[}{]}{0pt}{}{n}{n}_r = 1$ for $r \le n$. -/
theorem rStirlingFirst_self {r n : ℕ} (h : r ≤ n) : rStirlingFirst r n n = 1 := by
  induction n, h using Nat.le_induction with
  | base => exact rStirlingFirst_self_self r
  | succ n hn ih =>
    rw [rStirlingFirst_succ_succ_of_le hn, rStirlingFirst_eq_zero_of_lt n.lt_succ_self, ih]; simp

@[simp, grind =] theorem rStirlingFirst_zero_left (n m : ℕ) :
    rStirlingFirst 0 n m = Nat.stirlingFirst n m :=
  rTri_eq_of_ge (c := fun n _ ↦ n) (fun k ↦ by cases k <;> simp [rStirlingFirst])
    (rStirlingFirst_succ_zero 0) Nat.stirlingFirst_succ_zero
    (fun _ hn _ ↦ rStirlingFirst_succ_succ_of_le hn) Nat.stirlingFirst_succ_succ (Nat.zero_le n) m

/-- For $1 \le n$, `Nat.rStirlingFirst 1 n m` reduces to `Nat.stirlingFirst n m`. -/
theorem rStirlingFirst_one_left {n m : ℕ} (hn : 1 ≤ n) :
    rStirlingFirst 1 n m = Nat.stirlingFirst n m :=
  rTri_eq_of_ge (c := fun n _ ↦ n)
    (fun k ↦ by rw [rStirlingFirst_self_left]; rcases k with _ | _ | k <;>
      simp [Nat.stirlingFirst_self, Nat.stirlingFirst_eq_zero_of_lt])
    (rStirlingFirst_succ_zero 1) Nat.stirlingFirst_succ_zero
    (fun _ h _ ↦ rStirlingFirst_succ_succ_of_le h) Nat.stirlingFirst_succ_succ hn m

private lemma rStirlingFirst_succ_self_right {r n : ℕ} (h : r ≤ n) :
    rStirlingFirst r (n + 1) r = n * rStirlingFirst r n r := by
  cases r with
  | zero => cases n <;> simp
  | succ r' => rw [rStirlingFirst_succ_succ_of_le h,
      rStirlingFirst_eq_zero_of_lt_right (Nat.lt_succ_self r'), add_zero]

/-- Rising-factorial evaluation $\genfrac{[}{]}{0pt}{}{n}{r}_r = r^{\overline{n - r}}$ for
$1 \le r \le n$. -/
theorem rStirlingFirst_self_right {r n : ℕ} (hr : 1 ≤ r) (h : r ≤ n) :
    rStirlingFirst r n r = r.ascFactorial (n - r) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [rStirlingFirst_succ_self_right hn, ih, show n + 1 - (r' + 1) = (n - (r' + 1)) + 1 by omega,
      Nat.ascFactorial_succ, show r' + 1 + (n - (r' + 1)) = n by omega]

/-- The signed $r$-Stirling number of the first kind
$s_r(n, m) = (-1)^{n - m} \genfrac{[}{]}{0pt}{}{n}{m}_r \in \mathbb{Z}$. -/
@[expose] def signedRStirlingFirst (r n m : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n - m) * (rStirlingFirst r n m : ℤ)

/-- Definitional unfolding of `PaperLib.Nat.signedRStirlingFirst`. -/
theorem signedRStirlingFirst_def (r n m : ℕ) :
    signedRStirlingFirst r n m = (-1 : ℤ) ^ (n - m) * (rStirlingFirst r n m : ℤ) := rfl

@[simp, grind =] theorem signedRStirlingFirst_succ_zero (r n : ℕ) :
    signedRStirlingFirst r (n + 1) 0 = 0 := by simp [signedRStirlingFirst_def]

/-- Boundary vanishing $s_r(n, 0) = 0$ for $1 \le n$. -/
theorem signedRStirlingFirst_zero_right {r n : ℕ} (hn : 1 ≤ n) :
    signedRStirlingFirst r n 0 = 0 := by
  simp [signedRStirlingFirst_def, rStirlingFirst_zero_right hn]

/-- Signed $r$-Stirling numbers of the first kind vanish when $n < r$. -/
theorem signedRStirlingFirst_eq_zero_of_lt_left {r n m : ℕ} (h : n < r) :
    signedRStirlingFirst r n m = 0 := by
  simp [signedRStirlingFirst_def, rStirlingFirst_eq_zero_of_lt_left h]

/-- Signed $r$-Stirling numbers of the first kind vanish when $m < r$. -/
theorem signedRStirlingFirst_eq_zero_of_lt_right {r n m : ℕ} (h : m < r) :
    signedRStirlingFirst r n m = 0 := by
  simp [signedRStirlingFirst_def, rStirlingFirst_eq_zero_of_lt_right h]

/-- Signed $r$-Stirling numbers of the first kind vanish above the main diagonal ($n < m$). -/
theorem signedRStirlingFirst_eq_zero_of_lt {r n m : ℕ} (h : n < m) :
    signedRStirlingFirst r n m = 0 := by
  simp [signedRStirlingFirst_def, rStirlingFirst_eq_zero_of_lt h]

/-- Initial-row evaluation $s_r(r, m) = \delta_{m, r}$. -/
theorem signedRStirlingFirst_self_left (r m : ℕ) :
    signedRStirlingFirst r r m = if m = r then 1 else 0 := by
  rw [signedRStirlingFirst_def, rStirlingFirst_self_left]; split_ifs with h <;> simp [h]

@[simp, grind =] theorem signedRStirlingFirst_self_self (r : ℕ) :
    signedRStirlingFirst r r r = 1 := by simp [signedRStirlingFirst_def]

/-- Main-diagonal evaluation $s_r(n, n) = 1$ for $r \le n$. -/
theorem signedRStirlingFirst_self {r n : ℕ} (h : r ≤ n) : signedRStirlingFirst r n n = 1 := by
  simp [signedRStirlingFirst_def, rStirlingFirst_self h]

/-- Signed triangular recurrence $s_r(n + 1, m + 1) = s_r(n, m) - n\, s_r(n, m + 1)$ for
$r \le n$. -/
theorem signedRStirlingFirst_succ_succ_of_le {r n m : ℕ} (h : r ≤ n) :
    signedRStirlingFirst r (n + 1) (m + 1) =
      signedRStirlingFirst r n m - (n : ℤ) * signedRStirlingFirst r n (m + 1) := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · rw [signedRStirlingFirst_eq_zero_of_lt (Nat.succ_lt_succ hlt),
      signedRStirlingFirst_eq_zero_of_lt hlt,
      signedRStirlingFirst_eq_zero_of_lt (Nat.lt_succ_of_lt hlt)]; ring
  · rw [signedRStirlingFirst_self (Nat.le_succ_of_le h), signedRStirlingFirst_self h,
      signedRStirlingFirst_eq_zero_of_lt n.lt_succ_self]; ring
  · simp only [signedRStirlingFirst_def, Nat.succ_sub_succ_eq_sub,
      rStirlingFirst_succ_succ_of_le h, Nat.cast_add, Nat.cast_mul]
    rw [show n - m = (n - (m + 1)) + 1 by omega, _root_.pow_succ]; ring

/-- Predecessor recurrence for `Nat.signedRStirlingFirst` when $r < n$ and $1 \le m$. -/
theorem signedRStirlingFirst_of_gt {r n m : ℕ} (hn : r < n) (hm : 1 ≤ m) :
    signedRStirlingFirst r n m = signedRStirlingFirst r (n - 1) (m - 1) -
      ((n - 1 : ℕ) : ℤ) * signedRStirlingFirst r (n - 1) m := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa using signedRStirlingFirst_succ_succ_of_le (m := m') (by omega : r ≤ n')

@[simp, grind =] theorem signedRStirlingFirst_zero_left (n m : ℕ) :
    signedRStirlingFirst 0 n m = Nat.signedStirlingFirst n m := by
  rw [signedRStirlingFirst_def, rStirlingFirst_zero_left, ← Nat.signedStirlingFirst_def]

/-- For $1 \le n$, `Nat.signedRStirlingFirst 1 n m` reduces to `Nat.signedStirlingFirst n m`. -/
theorem signedRStirlingFirst_one_left {n m : ℕ} (hn : 1 ≤ n) :
    signedRStirlingFirst 1 n m = Nat.signedStirlingFirst n m := by
  rw [signedRStirlingFirst_def, rStirlingFirst_one_left hn, ← Nat.signedStirlingFirst_def]

/-- Signed $r$-th column evaluation $s_r(n, r) = (-1)^{n - r} r^{\overline{n - r}}$ for
$1 \le r \le n$. -/
theorem signedRStirlingFirst_self_right {r n : ℕ} (hr : 1 ≤ r) (h : r ≤ n) :
    signedRStirlingFirst r n r = (-1 : ℤ) ^ (n - r) * (r.ascFactorial (n - r) : ℤ) := by
  rw [signedRStirlingFirst_def, rStirlingFirst_self_right hr h]

end PaperLib.Nat

/-! ### Combinatorial characterization via restricted permutation cycles -/

namespace PaperLib.Equiv.Perm

open _root_.Equiv.Perm

private lemma orbitCount_optionCongrR {α : Type*} [Finite α] (σ : Equiv.Perm α) :
    TauCeti.orbitCount σ.optionCongr = TauCeti.orbitCount σ + 1 :=
  (TauCeti.orbitCount_add_one_eq_of_semiconj (f := Option.some) (p := none)
    (Option.some_injective α) (fun _ ↦ Option.some_ne_none _)
    (fun _ hy ↦ by obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 hy; exact ⟨x, rfl⟩)
    (fun _ ↦ rfl)).symm

private lemma orbitCount_decomposeOption_symm_noneR {α : Type*} [Finite α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    TauCeti.orbitCount (Equiv.Perm.decomposeOption.symm (none, σ)) =
      TauCeti.orbitCount σ + 1 := by
  rw [Equiv.Perm.decomposeOption_symm_apply]; dsimp only
  rw [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul, orbitCount_optionCongrR]

private lemma orbitCount_decomposeOption_symm_someR {α : Type*} [Finite α] [DecidableEq α]
    (y : α) (σ : Equiv.Perm α) :
    TauCeti.orbitCount (Equiv.Perm.decomposeOption.symm (some y, σ)) = TauCeti.orbitCount σ := by
  rw [Equiv.Perm.decomposeOption_symm_apply]; dsimp only
  have hmul : TauCeti.orbitCount (Equiv.swap none (some y) * σ.optionCongr) =
      TauCeti.orbitCount (σ.optionCongr * Equiv.swap (some y) none) := by
    rw [TauCeti.orbitCount_mul_comm, Equiv.swap_comm]
  have hstep := TauCeti.orbitCount_mul_swap_add_one (τ := σ.optionCongr) (p := none)
    (a := some y) rfl (Option.some_ne_none y)
  have hopt := orbitCount_optionCongrR σ; omega

private lemma sameCycle_optionCongr_some {α : Type*} (σ : Equiv.Perm α) (x y : α) :
    SameCycle (σ.optionCongr : Equiv.Perm (Option α)) (some x) (some y) ↔ σ.SameCycle x y := by
  refine ⟨fun h ↦ h.map_of_forall_sameCycle_apply (g := fun o ↦ o.getD x) ?_,
    SameCycle.map_of_forall_sameCycle_apply (g := Option.some) fun u ↦
      sameCycle_apply_right.2 (SameCycle.refl (σ.optionCongr : Equiv.Perm (Option α)) (some u))⟩
  rintro (_ | u); exacts [SameCycle.refl σ x, sameCycle_apply_right.2 (SameCycle.refl σ u)]

private lemma sameCycle_decomposeOption_symm_some {α : Type*} [DecidableEq α]
    (o : Option α) (σ₀ : Equiv.Perm α) (x y : α) :
    (Equiv.Perm.decomposeOption.symm (o, σ₀)).SameCycle (some x) (some y) ↔
      σ₀.SameCycle x y := by
  rcases o with _ | z
  · rw [Equiv.Perm.decomposeOption_symm_apply]; dsimp only
    rw [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul, sameCycle_optionCongr_some]
  · rw [Equiv.Perm.decomposeOption_symm_apply]; dsimp only
    let τ : Equiv.Perm (Option α) := σ₀.optionCongr
    let σ : Equiv.Perm (Option α) := Equiv.swap none (some z) * τ
    let G : Option α → Option α := fun w ↦ if w = none then some z else w
    have hG_step : ∀ w : Option α, τ.SameCycle (G w) (G (σ w)) := by
      rintro (_ | u)
      · have hnone : σ none = some z := by simp [σ, τ]
        rw [hnone]; exact SameCycle.refl τ (some z)
      · have hτu : τ.SameCycle (some u) (some (σ₀ u)) :=
          sameCycle_apply_right.2 (SameCycle.refl τ (some u))
        rcases eq_or_ne (σ₀ u) z with huz | huz
        · have hu : σ (some u) = none := by simp [σ, τ, huz]
          rw [hu]; rw [huz] at hτu; exact hτu
        · have hu : σ (some u) = some (σ₀ u) := by
            simp only [σ, τ, Equiv.Perm.mul_apply, Equiv.optionCongr_apply, Option.map_some]
            exact Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _)
              ((Option.some_injective α).ne huz)
          rw [hu]; exact hτu
    have hsome_step : ∀ u : α, σ.SameCycle (some u) (some (σ₀ u)) := fun u ↦ by
      rcases eq_or_ne (σ₀ u) z with huz | huz
      · have h1 : σ (some u) = none := by simp [σ, τ, huz]
        have h2 : σ none = some z := by simp [σ, τ]
        rw [huz]
        exact (show σ.SameCycle (some u) none from ⟨1, by simpa using h1⟩).trans
          ⟨1, by simpa using h2⟩
      · refine ⟨1, ?_⟩
        simp only [zpow_one, σ, τ, Equiv.Perm.mul_apply, Equiv.optionCongr_apply, Option.map_some]
        exact Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none _)
          ((Option.some_injective α).ne huz)
    exact ⟨fun hxy ↦ (sameCycle_optionCongr_some σ₀ x y).1
        (by simpa [G] using hxy.map_of_forall_sameCycle_apply hG_step),
      fun hxy ↦ hxy.map_of_forall_sameCycle_apply hsome_step⟩

private lemma pairwise_not_sameCycle_self_iff {r : ℕ} (σ : Equiv.Perm (Fin r)) (h : r ≤ r) :
    Pairwise (fun i j : Fin r ↦ ¬ σ.SameCycle (Fin.castLE h i) (Fin.castLE h j)) ↔ σ = 1 := by
  have hcast : ∀ i : Fin r, Fin.castLE h i = i := fun i ↦ by ext; rfl
  simp_rw [hcast]
  refine ⟨fun hp ↦ Equiv.ext fun i ↦ ?_, ?_⟩
  · by_contra hne; exact hp (Ne.symm hne) (sameCycle_apply_right.2 (SameCycle.refl σ i))
  · rintro rfl i j hij hsc; exact hij (sameCycle_one.1 hsc)

/-- For `r ≤ n`, the number of permutations `σ : Equiv.Perm (Fin n)` with `m` disjoint cycles
(counting fixed points as `1`-cycles) that place the first `r` elements `Fin.castLE h i`
(`i : Fin r`) into pairwise distinct cycles equals `PaperLib.Nat.rStirlingFirst r n m`. -/
theorem card_filter_orbitCount_pairwise_not_sameCycle {r n : ℕ} (h : r ≤ n) (m : ℕ) :
    #{σ : Equiv.Perm (Fin n) | TauCeti.orbitCount σ = m ∧
        Pairwise (fun i j : Fin r ↦ ¬ σ.SameCycle (Fin.castLE h i) (Fin.castLE h j))} =
      PaperLib.Nat.rStirlingFirst r n m := by
  induction n, h using Nat.le_induction generalizing m with
  | base =>
    rw [PaperLib.Nat.rStirlingFirst_self_left]; simp_rw [pairwise_not_sameCycle_self_iff]
    split_ifs with hm
    · subst m
      have hf : ({σ : Equiv.Perm (Fin r) | TauCeti.orbitCount σ = r ∧ σ = 1} : Finset _) = {1} :=
        Finset.ext fun σ ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h, TauCeti.orbitCount_one, Nat.card_fin], h⟩⟩
      rw [hf, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro σ - ⟨horb, rfl⟩; rw [TauCeti.orbitCount_one, Nat.card_fin] at horb
      exact hm horb.symm
  | succ n hn ih =>
    let hn' : r ≤ n + 1 := Nat.le_succ_of_le hn
    let ePerm : Option (Fin n) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) :=
      Equiv.Perm.decomposeOption.symm.trans (Equiv.permCongr finSuccEquivLast.symm)
    have hpair_ePerm (o : Option (Fin n)) (σ₀ : Equiv.Perm (Fin n)) :
        Pairwise (fun i j : Fin r ↦
            ¬ (ePerm (o, σ₀)).SameCycle (Fin.castLE hn' i) (Fin.castLE hn' j)) ↔
          Pairwise (fun i j : Fin r ↦
            ¬ σ₀.SameCycle (Fin.castLE hn i) (Fin.castLE hn j)) := by
      have hsc_eq (i j : Fin r) :
          (ePerm (o, σ₀)).SameCycle (Fin.castLE hn' i) (Fin.castLE hn' j) ↔
            σ₀.SameCycle (Fin.castLE hn i) (Fin.castLE hn j) := by
        have hcast (u : Fin r) : finSuccEquivLast (Fin.castLE hn' u) = some (Fin.castLE hn u) := by
          have hu : Fin.castLE hn' u = Fin.castSucc (Fin.castLE hn u) := by ext; rfl
          rw [hu, finSuccEquivLast_castSucc]
        simp only [ePerm, Equiv.trans_apply, sameCycle_permCongr_iff, Equiv.symm_symm, hcast]
        exact sameCycle_decomposeOption_symm_some o σ₀ _ _
      exact ⟨fun hp i j hij hsc ↦ hp hij ((hsc_eq i j).2 hsc),
        fun hp i j hij hsc ↦ hp hij ((hsc_eq i j).1 hsc)⟩
    have hcard_prod :
        #{σ : Equiv.Perm (Fin (n + 1)) | TauCeti.orbitCount σ = m ∧
            Pairwise (fun i j : Fin r ↦ ¬ σ.SameCycle (Fin.castLE hn' i) (Fin.castLE hn' j))} =
          ∑ o : Option (Fin n), #{σ₀ : Equiv.Perm (Fin n) |
            TauCeti.orbitCount (ePerm (o, σ₀)) = m ∧
              Pairwise (fun i j : Fin r ↦ ¬ σ₀.SameCycle (Fin.castLE hn i) (Fin.castLE hn j))} := by
      have hbij :
          #{p : Option (Fin n) × Equiv.Perm (Fin n) | TauCeti.orbitCount (ePerm p) = m ∧
              Pairwise (fun i j : Fin r ↦
                ¬ (ePerm p).SameCycle (Fin.castLE hn' i) (Fin.castLE hn' j))} =
            #{σ : Equiv.Perm (Fin (n + 1)) | TauCeti.orbitCount σ = m ∧
              Pairwise (fun i j : Fin r ↦ ¬ σ.SameCycle (Fin.castLE hn' i) (Fin.castLE hn' j))} :=
        Finset.card_bij (fun p _ ↦ ePerm p) (fun p hp ↦ by simpa using hp)
          (fun _ _ _ _ h ↦ ePerm.injective h)
          fun σ hσ ↦ ⟨ePerm.symm σ, by simpa using hσ, ePerm.apply_symm_apply σ⟩
      rw [← hbij, Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun o _ ↦ Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
      · rintro ⟨o', σ₀⟩ hp
        obtain ⟨hp1, rfl⟩ := Finset.mem_filter.1 hp
        obtain ⟨horb, hpair⟩ := (Finset.mem_filter.1 hp1).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, horb, (hpair_ePerm o' σ₀).1 hpair⟩
      · rintro ⟨_, _⟩ hp₁ ⟨_, _⟩ hp₂ hEq
        exact Prod.ext ((Finset.mem_filter.1 hp₁).2.trans (Finset.mem_filter.1 hp₂).2.symm) hEq
      · intro σ₀ hσ₀
        obtain ⟨horb, hpair⟩ := (Finset.mem_filter.1 hσ₀).2
        exact ⟨(o, σ₀), Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, horb, (hpair_ePerm o σ₀).2 hpair⟩, rfl⟩, rfl⟩
    rw [hcard_prod, Fintype.sum_option]
    simp only [ePerm, Equiv.trans_apply, Equiv.orbitCount_permCongr,
      orbitCount_decomposeOption_symm_noneR, orbitCount_decomposeOption_symm_someR,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ih m]
    cases m with
    | zero =>
      rw [(by ext σ₀; simp : (Finset.univ.filter fun σ₀ : Equiv.Perm (Fin n) ↦
          TauCeti.orbitCount σ₀ + 1 = 0 ∧
            Pairwise (fun i j : Fin r ↦ ¬ σ₀.SameCycle (Fin.castLE hn i) (Fin.castLE hn j))) = ∅),
        Finset.card_empty, zero_add]
      cases n <;> simp
    | succ k =>
      rw [(by ext σ₀; simp : (Finset.univ.filter fun σ₀ : Equiv.Perm (Fin n) ↦
          TauCeti.orbitCount σ₀ + 1 = k + 1 ∧
            Pairwise (fun i j : Fin r ↦ ¬ σ₀.SameCycle (Fin.castLE hn i) (Fin.castLE hn j))) =
        Finset.univ.filter fun σ₀ : Equiv.Perm (Fin n) ↦
          TauCeti.orbitCount σ₀ = k ∧
            Pairwise (fun i j : Fin r ↦ ¬ σ₀.SameCycle (Fin.castLE hn i) (Fin.castLE hn j))),
        ih k, PaperLib.Nat.rStirlingFirst_succ_succ_of_le hn, add_comm]

end PaperLib.Equiv.Perm

/-! ### Polynomial and formal power-series generating identities -/

namespace PaperLib.Nat

open _root_.Nat

private lemma sum_range_shift_of_top_zero {M : Type*} [AddCommMonoid M] (g : ℕ → M) (d : ℕ)
    (htop : g (d + 1) = 0) :
    ∑ s ∈ Finset.range (d + 1), g s = g 0 + ∑ s ∈ Finset.range (d + 1), g (s + 1) := by
  rw [← add_zero (∑ s ∈ Finset.range (d + 1), g s), ← htop,
    ← Finset.sum_range_succ g (d + 1), Finset.sum_range_succ', add_comm]

private lemma sum_rStirlingFirst_add_mul_X_pow_nat {r n : ℕ} (h : r ≤ n) :
    ∑ s ∈ Finset.range (n - r + 1), C (Nat.rStirlingFirst r n (r + s)) * (X : ℕ[X]) ^ s =
      ∏ j ∈ Finset.range (n - r), ((X : ℕ[X]) + C (r + j)) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hsub : n + 1 - r = (n - r) + 1 := by omega
    have hrn : r + (n - r) = n := by omega
    let g (s : ℕ) : ℕ[X] := C (n * Nat.rStirlingFirst r n (r + s)) * (X : ℕ[X]) ^ s
    have htop : g (n - r + 1) = 0 := by
      dsimp only [g]; rw [← add_assoc, hrn, Nat.rStirlingFirst_eq_zero_of_lt n.lt_succ_self]; simp
    have hshift : ∑ s ∈ Finset.range (n - r + 1), g s =
        C (n * Nat.rStirlingFirst r n r) + ∑ s ∈ Finset.range (n - r + 1), g (s + 1) := by
      simpa [g] using sum_range_shift_of_top_zero g (n - r) htop
    have hmul : ∑ s ∈ Finset.range (n - r + 1),
          C (Nat.rStirlingFirst r n (r + s)) * ((X : ℕ[X]) ^ s * C n) =
        ∑ s ∈ Finset.range (n - r + 1), g s :=
      Finset.sum_congr rfl fun s _ ↦ by
        dsimp only [g]; rw [← mul_assoc, mul_right_comm _ (X ^ s) (C n), ← C_mul, mul_comm _ n]
    rw [hsub, Finset.prod_range_succ, hrn, ← ih, Finset.sum_mul]
    simp_rw [mul_add, Finset.sum_add_distrib, mul_assoc, ← _root_.pow_succ]
    rw [hmul, hshift, Finset.sum_range_succ' _ (n - r + 1)]
    simp only [g, add_zero, _root_.pow_zero, mul_one, Nat.rStirlingFirst_succ_self_right hn]
    rw [add_comm _ (C (n * Nat.rStirlingFirst r n r)), ← add_assoc,
      add_comm (∑ s ∈ Finset.range (n - r + 1), C (Nat.rStirlingFirst r n (r + s)) * X ^ (s + 1)),
      add_assoc, ← Finset.sum_add_distrib]
    refine congrArg (C (n * Nat.rStirlingFirst r n r) + ·) (Finset.sum_congr rfl fun s _ ↦ ?_)
    rw [show r + (s + 1) = (r + s) + 1 by omega, Nat.rStirlingFirst_succ_succ_of_le hn, C_add,
      add_mul, add_comm]

/-- Over any commutative semiring $R$ and $r \le n$,
$\sum_{s=0}^{n - r} \genfrac{[}{]}{0pt}{}{n}{r + s}_r X^s = \prod_{j=0}^{n - r - 1} (X + r + j)$. -/
theorem sum_rStirlingFirst_add_mul_X_pow {R : Type*} [CommSemiring R] {r n : ℕ} (h : r ≤ n) :
    ∑ s ∈ Finset.range (n - r + 1),
        Polynomial.C (Nat.rStirlingFirst r n (r + s) : R) * (Polynomial.X : R[X]) ^ s =
      ∏ j ∈ Finset.range (n - r), (Polynomial.X + Polynomial.C ((r + j : ℕ) : R)) := by
  simpa [Polynomial.map_sum, Polynomial.map_prod] using
    congrArg (Polynomial.map (Nat.castRingHom R)) (sum_rStirlingFirst_add_mul_X_pow_nat h)

private lemma sum_range_C_mul_X_pow_of_shift {R : Type*} [CommSemiring R] {r n : ℕ} (h : r ≤ n)
    (a : ℕ → R) (hzero : ∀ k < r, a k = 0) :
    ∑ k ∈ Finset.range (n + 1), Polynomial.C (a k) * (Polynomial.X : R[X]) ^ k =
      Polynomial.X ^ r *
        ∑ s ∈ Finset.range (n - r + 1), Polynomial.C (a (r + s)) * (Polynomial.X : R[X]) ^ s := by
  rw [show n + 1 = r + (n - r + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun k hk ↦ by rw [hzero k (Finset.mem_range.1 hk)]; simp,
    zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [← mul_assoc, mul_comm (Polynomial.X ^ r), mul_assoc, ← _root_.pow_add]

/-- Over any commutative semiring $R$ and all $r, n \in \mathbb{N}$,
$\sum_{k=0}^{n} \genfrac{[}{]}{0pt}{}{n}{k}_r X^k$ equals
$X^r \prod_{j=0}^{n - r - 1} (X + r + j)$ when $r \le n$ and $0$ when $n < r$. -/
theorem sum_rStirlingFirst_mul_X_pow {R : Type*} [CommSemiring R] (r n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.rStirlingFirst r n k : R) * (Polynomial.X : R[X]) ^ k =
      if r ≤ n then
        Polynomial.X ^ r *
          ∏ j ∈ Finset.range (n - r), (Polynomial.X + Polynomial.C ((r + j : ℕ) : R))
      else 0 := by
  split_ifs with h
  · rw [sum_range_C_mul_X_pow_of_shift h _ fun k hk ↦ by
      rw [Nat.rStirlingFirst_eq_zero_of_lt_right hk]; simp, sum_rStirlingFirst_add_mul_X_pow h]
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Nat.rStirlingFirst_eq_zero_of_lt_left (Nat.lt_of_not_ge h)]; simp

private lemma sum_signedRStirlingFirst_mul_X_pow_int {r n : ℕ} (h : r ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.signedRStirlingFirst r n k) * (Polynomial.X : ℤ[X]) ^ k =
      Polynomial.X ^ r *
        ∏ j ∈ Finset.range (n - r), (Polynomial.X - Polynomial.C ((r + j : ℕ) : ℤ)) := by
  rw [sum_range_C_mul_X_pow_of_shift h _ fun k hk ↦
    Nat.signedRStirlingFirst_eq_zero_of_lt_right hk]
  refine congrArg (Polynomial.X ^ r * ·) ?_
  have hc := congrArg (fun p : ℤ[X] ↦ Polynomial.C ((-1 : ℤ) ^ (n - r)) * p.comp (-Polynomial.X))
    (sum_rStirlingFirst_add_mul_X_pow (R := ℤ) h)
  rw [Polynomial.sum_comp, Finset.mul_sum, Polynomial.prod_comp] at hc
  have hlhs :
      ∑ s ∈ Finset.range (n - r + 1), Polynomial.C ((-1 : ℤ) ^ (n - r)) *
          (Polynomial.C (Nat.rStirlingFirst r n (r + s) : ℤ) * (Polynomial.X : ℤ[X]) ^ s).comp
            (-Polynomial.X) =
        ∑ s ∈ Finset.range (n - r + 1),
          Polynomial.C (Nat.signedRStirlingFirst r n (r + s)) * (Polynomial.X : ℤ[X]) ^ s :=
    Finset.sum_congr rfl fun s hs ↦ by
      have hsn : s ≤ n - r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
      rw [mul_comp, C_comp, pow_comp, X_comp,
        show (-Polynomial.X : ℤ[X]) = Polynomial.C (-1 : ℤ) * Polynomial.X by simp, _root_.mul_pow,
        ← C_pow, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
      refine congrArg (· * (Polynomial.X : ℤ[X]) ^ s) (congrArg Polynomial.C ?_)
      rw [Nat.signedRStirlingFirst_def, show n - (r + s) = n - r - s by omega,
        show (-1 : ℤ) ^ (n - r) = (-1 : ℤ) ^ (n - r - s) * (-1 : ℤ) ^ s by
          rw [← _root_.pow_add, Nat.sub_add_cancel hsn]]
      calc
        ((-1 : ℤ) ^ (n - r - s) * (-1 : ℤ) ^ s) *
            (Nat.rStirlingFirst r n (r + s) : ℤ) * (-1 : ℤ) ^ s
            = (-1 : ℤ) ^ (n - r - s) * (Nat.rStirlingFirst r n (r + s) : ℤ) *
                ((-1 : ℤ) ^ s * (-1 : ℤ) ^ s) := by ring
        _ = _ := by rw [← _root_.mul_pow]; simp
  have hrhs : Polynomial.C ((-1 : ℤ) ^ (n - r)) *
        ∏ j ∈ Finset.range (n - r),
          (Polynomial.X + Polynomial.C ((r + j : ℕ) : ℤ)).comp (-Polynomial.X) =
      ∏ j ∈ Finset.range (n - r), (Polynomial.X - Polynomial.C ((r + j : ℕ) : ℤ)) := by
    rw [show Polynomial.C ((-1 : ℤ) ^ (n - r)) =
          ∏ _j ∈ Finset.range (n - r), Polynomial.C (-1 : ℤ) by
        rw [Finset.prod_const, Finset.card_range, ← C_pow], ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [add_comp, X_comp, C_comp, map_neg, map_one]; ring
  rwa [hlhs, hrhs] at hc

/-- Over any commutative ring $R$ and $r \le n$,
$\sum_{k=0}^{n} s_r(n, k) X^k = X^r \prod_{j=0}^{n - r - 1} (X - (r + j))$ holds in $R[X]$. -/
theorem sum_signedRStirlingFirst_mul_X_pow {R : Type*} [CommRing R] {r n : ℕ} (h : r ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.signedRStirlingFirst r n k : R) * (Polynomial.X : R[X]) ^ k =
      Polynomial.X ^ r *
        ∏ j ∈ Finset.range (n - r), (Polynomial.X - Polynomial.C ((r + j : ℕ) : R)) := by
  simpa [Polynomial.map_sum, Polynomial.map_prod] using
    congrArg (Polynomial.map (Int.castRingHom R)) (sum_signedRStirlingFirst_mul_X_pow_int h)

private noncomputable def rDescPoly (r k : ℕ) : ℤ[X] :=
  Polynomial.X ^ r * ∏ j ∈ Finset.range (k - r), (Polynomial.X - Polynomial.C ((r + j : ℕ) : ℤ))

private lemma X_pow_eq_sum_rStirlingSecond_int {r m : ℕ} (h : r ≤ m) :
    (Polynomial.X : ℤ[X]) ^ m =
      ∑ k ∈ Finset.range (m + 1), Polynomial.C (Nat.rStirlingSecond r m k : ℤ) * rDescPoly r k := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
        rw [Nat.rStirlingSecond_eq_zero_of_lt_right (Finset.mem_range.1 hk)]; simp,
      zero_add, Nat.rStirlingSecond_self_self]; simp [rDescPoly]
  | succ m hm ih =>
    have hmulX : ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (Nat.rStirlingSecond r m k : ℤ) * (rDescPoly r k * Polynomial.X) =
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (Nat.rStirlingSecond r m k : ℤ) * rDescPoly r (k + 1) +
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((k * Nat.rStirlingSecond r m k : ℕ) : ℤ) * rDescPoly r k := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hrk : r ≤ k
      · have hP : rDescPoly r k * Polynomial.X =
            rDescPoly r (k + 1) + Polynomial.C (k : ℤ) * rDescPoly r k := by
          simp only [rDescPoly, show k + 1 - r = (k - r) + 1 by omega, Finset.prod_range_succ,
            show r + (k - r) = k by omega]; ring
        rw [hP, mul_add, ← mul_assoc, ← C_mul, Nat.cast_mul, mul_comm (k : ℤ)]
      · rw [Nat.rStirlingSecond_eq_zero_of_lt_right (Nat.lt_of_not_ge hrk)]; simp
    have hshift : ∑ k ∈ Finset.range (m + 1),
          Polynomial.C ((k * Nat.rStirlingSecond r m k : ℕ) : ℤ) * rDescPoly r k =
        ∑ k ∈ Finset.range (m + 1),
          Polynomial.C (((k + 1) * Nat.rStirlingSecond r m (k + 1) : ℕ) : ℤ) *
            rDescPoly r (k + 1) := by
      simpa using sum_range_shift_of_top_zero
        (fun k ↦ Polynomial.C ((k * Nat.rStirlingSecond r m k : ℕ) : ℤ) * rDescPoly r k) m
        (by rw [Nat.rStirlingSecond_eq_zero_of_lt m.lt_succ_self]; simp)
    rw [_root_.pow_succ, ih, Finset.sum_mul]; simp_rw [mul_assoc]
    rw [hmulX, hshift, ← Finset.sum_add_distrib, Finset.sum_range_succ' _ (m + 1)]
    simp only [Nat.rStirlingSecond_succ_zero, Nat.cast_zero, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.rStirlingSecond_succ_succ hm, Nat.cast_add, C_add]; ring

/-- Over any commutative ring $R$ and $r \le m$,
$X^m = \sum_{k=0}^{m} \genfrac{\{}{\}}{0pt}{}{m}{k}_r X^r \prod_{j=0}^{k - r - 1} (X - (r + j))$. -/
theorem X_pow_eq_sum_rStirlingSecond_mul_prod {R : Type*} [CommRing R] {r m : ℕ} (h : r ≤ m) :
    (Polynomial.X : R[X]) ^ m = ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (Nat.rStirlingSecond r m k : R) * (Polynomial.X ^ r *
        ∏ j ∈ Finset.range (k - r), (Polynomial.X - Polynomial.C ((r + j : ℕ) : R))) := by
  simpa [rDescPoly, Polynomial.map_sum, Polynomial.map_prod] using
    congrArg (Polynomial.map (Int.castRingHom R)) (X_pow_eq_sum_rStirlingSecond_int h)

end PaperLib.Nat

namespace PaperLib.PowerSeries

open _root_.PowerSeries

/-- The $m$-th formal column generating series
$\sum_{k=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{k}{m}_r X^k \in R\llbracket X \rrbracket$ of Broder's
$r$-Stirling numbers of the second kind over a semiring $R$. -/
noncomputable def rStirlingSecondColSeries (R : Type*) [Semiring R] (r m : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ (Nat.rStirlingSecond r k m : R)

/-- Unfolding identity for `PaperLib.PowerSeries.rStirlingSecondColSeries`. -/
theorem rStirlingSecondColSeries_def {R : Type*} [Semiring R] (r m : ℕ) :
    rStirlingSecondColSeries R r m = PowerSeries.mk fun k ↦ (Nat.rStirlingSecond r k m : R) := by
  rfl

@[simp, grind =] theorem coeff_rStirlingSecondColSeries {R : Type*} [Semiring R] (r m k : ℕ) :
    PowerSeries.coeff k (rStirlingSecondColSeries R r m) = (Nat.rStirlingSecond r k m : R) := by
  exact PowerSeries.coeff_mk k _

@[simp] theorem map_rStirlingSecondColSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (r m : ℕ) :
    PowerSeries.map f (rStirlingSecondColSeries R r m) = rStirlingSecondColSeries S r m := by
  ext k; simp

/-- When $m < r$, the column series `PaperLib.PowerSeries.rStirlingSecondColSeries R r m`
vanishes. -/
theorem rStirlingSecondColSeries_of_lt {R : Type*} [Semiring R] {r m : ℕ} (h : m < r) :
    rStirlingSecondColSeries R r m = 0 := by ext k; simp [Nat.rStirlingSecond_eq_zero_of_lt_right h]

private lemma coeff_X_mul_rStirling {R : Type*} [Ring R] (p : R⟦X⟧) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * p) =
      if k = 0 then 0 else PowerSeries.coeff (k - 1) p := by cases k <;> simp

private lemma one_sub_mul_rStirlingSecondColSeries_self {R : Type*} [Ring R] (r : ℕ) :
    (1 - PowerSeries.C (r : R) * PowerSeries.X) * rStirlingSecondColSeries R r r =
      PowerSeries.X ^ r := by
  ext k; rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, coeff_X_mul_rStirling,
    PowerSeries.coeff_X_pow]
  cases k with
  | zero => cases r <;> simp [Nat.rStirlingSecond_zero]
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      coeff_rStirlingSecondColSeries]
    rcases lt_trichotomy (n + 1) r with hlt | heq | hgt
    · rw [Nat.rStirlingSecond_eq_zero_of_lt_left hlt,
        Nat.rStirlingSecond_eq_zero_of_lt_left (Nat.lt_of_succ_lt hlt)]; simp [Nat.ne_of_lt hlt]
    · rw [heq, Nat.rStirlingSecond_self_self,
        Nat.rStirlingSecond_eq_zero_of_lt_left (by omega : n < r)]; simp
    · rw [Nat.rStirlingSecond_succ_self_right (by omega : r ≤ n), Nat.cast_mul, sub_self,
        ite_eq_right (Nat.ne_of_gt hgt)]

private lemma one_sub_mul_rStirlingSecondColSeries_succ {R : Type*} [Ring R] {r m : ℕ}
    (h : r ≤ m) :
    (1 - PowerSeries.C ((m + 1 : ℕ) : R) * PowerSeries.X) *
        rStirlingSecondColSeries R r (m + 1) =
      PowerSeries.X * rStirlingSecondColSeries R r m := by
  ext k; rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, coeff_X_mul_rStirling,
    coeff_X_mul_rStirling]
  cases k with
  | zero => simp [Nat.rStirlingSecond_zero]
  | succ n =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      coeff_rStirlingSecondColSeries]
    by_cases hrn : r ≤ n
    · rw [Nat.rStirlingSecond_succ_succ hrn, Nat.cast_add, Nat.cast_mul, add_sub_cancel_left]
    · have hlt : n < r := Nat.lt_of_not_ge hrn
      rw [Nat.rStirlingSecond_eq_zero_of_lt_left hlt, Nat.rStirlingSecond_eq_zero_of_lt_left hlt,
        Nat.rStirlingSecond_eq_zero_of_lt (show n + 1 < m + 1 by omega)]; simp

/-- Rational column generating identity
$\bigl(\prod_{j=r}^{m} (1 - j X)\bigr) \sum_{k=0}^{\infty} \genfrac{\{}{\}}{0pt}{}{k}{m}_r X^k =
X^m$ in $R\llbracket X \rrbracket$ over any commutative ring $R$ for $r \le m$. -/
theorem prod_one_sub_mul_rStirlingSecondColSeries {R : Type*} [CommRing R] {r m : ℕ} (h : r ≤ m) :
    (∏ j ∈ Finset.Icc r m, (1 - PowerSeries.C (j : R) * PowerSeries.X)) *
        rStirlingSecondColSeries R r m = PowerSeries.X ^ m := by
  induction m, h using Nat.le_induction with
  | base => rw [Finset.Icc_self, Finset.prod_singleton, one_sub_mul_rStirlingSecondColSeries_self]
  | succ m hm ih =>
    have hIcc : Finset.Icc r (m + 1) = insert (m + 1) (Finset.Icc r m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), mul_comm (1 - PowerSeries.C ((m + 1 : ℕ) : R) * _),
      mul_assoc, one_sub_mul_rStirlingSecondColSeries_succ hm, mul_left_comm _ PowerSeries.X,
      ih, pow_succ']

end PaperLib.PowerSeries

/-! ### Two-sided orthogonality and bidirectional $r$-Stirling linear inversion -/

namespace PaperLib.Nat

open _root_.Nat

private lemma coeff_rDescPoly {r k : ℕ} (h : r ≤ k) (j : ℕ) :
    (rDescPoly r k).coeff j = Nat.signedRStirlingFirst r k j := by
  rw [rDescPoly, ← sum_signedRStirlingFirst_mul_X_pow (R := ℤ) h, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hj
  · rfl
  · exact (Nat.signedRStirlingFirst_eq_zero_of_lt (by omega : k < j)).symm

private lemma eq_of_sum_Icc_C_mul_rDescPoly_eq (r : ℕ) {n : ℕ} (hn : r ≤ n) :
    ∀ a b : ℕ → ℤ,
      ∑ j ∈ Finset.Icc r n, Polynomial.C (a j) * rDescPoly r j =
        ∑ j ∈ Finset.Icc r n, Polynomial.C (b j) * rDescPoly r j →
      ∀ m ∈ Finset.Icc r n, a m = b m := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro a b h m hm; have hmr : m = r := by simp only [Finset.mem_Icc] at hm; omega
    subst m; simpa [coeff_rDescPoly (r := r) le_rfl] using congrArg (fun p : ℤ[X] ↦ p.coeff r) h
  | succ n hn ih =>
    intro a b h m hm
    have hIcc : Finset.Icc r (n + 1) = insert (n + 1) (Finset.Icc r n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : n + 1 ∉ Finset.Icc r n := by simp
    have hc := congrArg (fun p : ℤ[X] ↦ p.coeff (n + 1)) h
    rw [hIcc, Finset.sum_insert hnotMem, Finset.sum_insert hnotMem] at hc
    simp only [coeff_add, finsetSum_coeff, coeff_C_mul,
      coeff_rDescPoly (Nat.le_succ_of_le hn) (n + 1),
      signedRStirlingFirst_self (Nat.le_succ_of_le hn), mul_one] at hc
    have hlow (c : ℕ → ℤ) : ∑ j ∈ Finset.Icc r n, c j * (rDescPoly r j).coeff (n + 1) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        obtain ⟨hrj, hjn⟩ := Finset.mem_Icc.1 hj
        rw [coeff_rDescPoly hrj, signedRStirlingFirst_eq_zero_of_lt (Nat.lt_succ_of_le hjn),
          mul_zero]
    rw [hlow a, hlow b, add_zero, add_zero] at hc
    obtain ⟨hrm, hmn1⟩ := Finset.mem_Icc.1 hm
    rcases eq_or_lt_of_le hmn1 with rfl | hlt
    · exact hc
    · rw [hIcc, Finset.sum_insert hnotMem, Finset.sum_insert hnotMem, hc] at h
      exact ih a b (add_left_cancel h) m (Finset.mem_Icc.2 ⟨hrm, Nat.lt_succ_iff.1 hlt⟩)

private lemma sum_Icc_eq_sum_range_of_lt_zero {M : Type*} [AddCommMonoid M] {r n : ℕ}
    (f : ℕ → M) (hzero : ∀ k < r, f k = 0) :
    ∑ k ∈ Finset.Icc r n, f k = ∑ k ∈ Finset.range (n + 1), f k :=
  Finset.sum_subset (fun k hk ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_Icc.1 hk).2))
    fun k hk hnot ↦ hzero k (by
      simp only [Finset.mem_range, Finset.mem_Icc, not_and_or, not_le] at hk hnot; omega)

/-- Second $r$-Stirling orthogonality identity for all $r, m, n \in \mathbb{N}$:
$\sum_{k=0}^{m} \genfrac{\{}{\}}{0pt}{}{m}{k}_r s_r(k, n)$ equals $\delta_{m, n}$ when $r \le n$
and $0$ when $n < r$. -/
theorem sum_rStirlingSecond_mul_signedRStirlingFirst (r m n : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
        (Nat.rStirlingSecond r m k : ℤ) * Nat.signedRStirlingFirst r k n =
      if r ≤ n then (if m = n then 1 else 0) else 0 := by
  by_cases hrm : r ≤ m
  · have hx := congrArg (fun p : ℤ[X] ↦ p.coeff n) (X_pow_eq_sum_rStirlingSecond_int hrm)
    rw [coeff_X_pow, finsetSum_coeff] at hx
    have hrhs : ∑ k ∈ Finset.range (m + 1),
          (Polynomial.C (Nat.rStirlingSecond r m k : ℤ) * rDescPoly r k).coeff n =
        ∑ k ∈ Finset.range (m + 1),
          (Nat.rStirlingSecond r m k : ℤ) * Nat.signedRStirlingFirst r k n :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [coeff_C_mul]
        by_cases hrk : r ≤ k
        · rw [coeff_rDescPoly hrk]
        · rw [Nat.rStirlingSecond_eq_zero_of_lt_right (Nat.lt_of_not_ge hrk)]; simp
    rw [hrhs] at hx; rw [← hx]
    by_cases hmn : m = n
    · subst m; simp [hrm]
    · simp [hmn, Ne.symm hmn]
  · have hmr : m < r := Nat.lt_of_not_ge hrm
    rw [Finset.sum_eq_zero fun k _ ↦ by rw [Nat.rStirlingSecond_eq_zero_of_lt_left hmr]; simp]
    by_cases hmn : m = n
    · subst m; simp [Nat.not_le_of_gt hmr]
    · simp [hmn]

/-- Restricted-interval second $r$-Stirling orthogonality identity: for $r \le m$ and any
$n \in \mathbb{N}$, $\sum_{k=r}^{m} \genfrac{\{}{\}}{0pt}{}{m}{k}_r s_r(k, n) = \delta_{m, n}$. -/
theorem sum_Icc_rStirlingSecond_mul_signedRStirlingFirst {r m n : ℕ} (h : r ≤ m) :
    ∑ k ∈ Finset.Icc r m, (Nat.rStirlingSecond r m k : ℤ) * Nat.signedRStirlingFirst r k n =
      if m = n then 1 else 0 := by
  rw [sum_Icc_eq_sum_range_of_lt_zero _ fun k hk ↦ by
      rw [Nat.rStirlingSecond_eq_zero_of_lt_right hk]; simp,
    sum_rStirlingSecond_mul_signedRStirlingFirst]
  by_cases hmn : m = n
  · subst n; simp [h]
  · simp [hmn]

/-- First $r$-Stirling orthogonality identity for all $r, n, m \in \mathbb{N}$:
$\sum_{k=0}^{n} s_r(n, k) \genfrac{\{}{\}}{0pt}{}{k}{m}_r$ equals $\delta_{m, n}$ when $r \le n$
and $0$ when $n < r$. -/
theorem sum_signedRStirlingFirst_mul_rStirlingSecond (r n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        Nat.signedRStirlingFirst r n k * (Nat.rStirlingSecond r k m : ℤ) =
      if r ≤ n then (if m = n then 1 else 0) else 0 := by
  by_cases hrn : r ≤ n
  · rw [ite_eq_left hrn]
    by_cases hrm : r ≤ m
    · by_cases hmn : m ≤ n
      · have hexp :
            ∑ j ∈ Finset.Icc r n, Polynomial.C (∑ k ∈ Finset.range (n + 1),
                Nat.signedRStirlingFirst r n k * (Nat.rStirlingSecond r k j : ℤ)) * rDescPoly r j =
              ∑ j ∈ Finset.Icc r n,
                Polynomial.C (if j = n then (1 : ℤ) else 0) * rDescPoly r j := by
          calc
            _ = ∑ k ∈ Finset.range (n + 1), Polynomial.C (Nat.signedRStirlingFirst r n k) *
                  ∑ j ∈ Finset.Icc r n,
                    Polynomial.C (Nat.rStirlingSecond r k j : ℤ) * rDescPoly r j := by
              simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, ← mul_assoc, ← C_mul]
              exact Finset.sum_comm
            _ = ∑ k ∈ Finset.range (n + 1),
                  Polynomial.C (Nat.signedRStirlingFirst r n k) * (Polynomial.X : ℤ[X]) ^ k := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
              by_cases hrk : r ≤ k
              · refine congrArg (Polynomial.C (Nat.signedRStirlingFirst r n k) * ·) ?_
                rw [X_pow_eq_sum_rStirlingSecond_int hrk, ← sum_Icc_eq_sum_range_of_lt_zero
                  (r := r) _ fun j hj ↦ by rw [Nat.rStirlingSecond_eq_zero_of_lt_right hj]; simp]
                refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hkn) fun j hj hnot ↦
                  ?_).symm
                have hkj : k < j := by
                  simp only [Finset.mem_Icc, not_and_or, not_le] at hj hnot; omega
                rw [Nat.rStirlingSecond_eq_zero_of_lt hkj]; simp
              · rw [Nat.signedRStirlingFirst_eq_zero_of_lt_right (Nat.lt_of_not_ge hrk)]; simp
            _ = rDescPoly r n := sum_signedRStirlingFirst_mul_X_pow (R := ℤ) hrn
            _ = _ := by simp [apply_ite Polynomial.C, Finset.sum_ite_eq', hrn]
        exact eq_of_sum_Icc_C_mul_rDescPoly_eq r hrn _ _ hexp m (Finset.mem_Icc.2 ⟨hrm, hmn⟩)
      · have hnm : n < m := Nat.lt_of_not_ge hmn
        rw [ite_eq_right hnm.ne']
        exact Finset.sum_eq_zero fun k hk ↦ by
          rw [Nat.rStirlingSecond_eq_zero_of_lt
            (lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hnm)]; simp
    · have hmr : m < r := Nat.lt_of_not_ge hrm
      rw [ite_eq_right (by omega : m ≠ n)]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [Nat.rStirlingSecond_eq_zero_of_lt_right hmr]; simp
  · rw [ite_eq_right hrn]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [Nat.signedRStirlingFirst_eq_zero_of_lt_left (Nat.lt_of_not_ge hrn)]; simp

/-- Restricted-interval first $r$-Stirling orthogonality identity: for $r \le n$ and any
$m \in \mathbb{N}$, $\sum_{k=r}^{n} s_r(n, k) \genfrac{\{}{\}}{0pt}{}{k}{m}_r = \delta_{m, n}$. -/
theorem sum_Icc_signedRStirlingFirst_mul_rStirlingSecond {r n m : ℕ} (h : r ≤ n) :
    ∑ k ∈ Finset.Icc r n, Nat.signedRStirlingFirst r n k * (Nat.rStirlingSecond r k m : ℤ) =
      if m = n then 1 else 0 := by
  rw [sum_Icc_eq_sum_range_of_lt_zero _ fun k hk ↦ by
      rw [Nat.signedRStirlingFirst_eq_zero_of_lt_right hk]; simp,
    sum_signedRStirlingFirst_mul_rStirlingSecond, ite_eq_left h]

/-- Successor-shifted first $r$-Stirling orthogonality identity: for $r \le n + 1$,
$\sum_{k=0}^{n} s_r(n + 1, k + 1) \genfrac{\{}{\}}{0pt}{}{k + 1}{m + 1}_r = \delta_{m, n}$. -/
theorem sum_signedRStirlingFirst_succ_mul_rStirlingSecond_succ {r n m : ℕ} (h : r ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1),
        Nat.signedRStirlingFirst r (n + 1) (k + 1) * (Nat.rStirlingSecond r (k + 1) (m + 1) : ℤ) =
      if m = n then 1 else 0 := by
  have hfull := sum_signedRStirlingFirst_mul_rStirlingSecond r (n + 1) (m + 1)
  rw [Finset.sum_range_succ', signedRStirlingFirst_succ_zero, zero_mul, add_zero,
    ite_eq_left h] at hfull
  simpa using hfull

/-- Successor-shifted second $r$-Stirling orthogonality identity: for $r \le n + 1$,
$\sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n + 1}{k + 1}_r s_r(k + 1, m + 1) = \delta_{m, n}$. -/
theorem sum_rStirlingSecond_succ_mul_signedRStirlingFirst_succ {r n m : ℕ} (h : r ≤ n + 1) :
    ∑ k ∈ Finset.range (n + 1),
        (Nat.rStirlingSecond r (n + 1) (k + 1) : ℤ) * Nat.signedRStirlingFirst r (k + 1) (m + 1) =
      if m = n then 1 else 0 := by
  have hfull := sum_rStirlingSecond_mul_signedRStirlingFirst r (n + 1) (m + 1)
  rw [Finset.sum_range_succ', rStirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
    at hfull
  rw [hfull]
  by_cases hmn : m = n
  · subst m; simp [h]
  · simp [hmn, Ne.symm hmn]

private lemma Icc_triangular_inv {M : Type*} [AddCommGroup M] {r N : ℕ} {A B : ℕ → ℕ → ℤ}
    {u v : ℕ → M} (hB0 : ∀ {k j}, k < j → B k j = 0)
    (horth : ∀ {n j}, r ≤ n → ∑ k ∈ Finset.Icc r n, A n k * B k j = if j = n then 1 else 0)
    (hv : ∀ n ∈ Finset.Icc r N, v n = ∑ k ∈ Finset.Icc r n, B n k • u k) :
    ∀ n ∈ Finset.Icc r N, u n = ∑ k ∈ Finset.Icc r n, A n k • v k := by
  intro n hn; obtain ⟨hrn, hnN⟩ := Finset.mem_Icc.1 hn; symm
  calc
    ∑ k ∈ Finset.Icc r n, A n k • v k
        = ∑ k ∈ Finset.Icc r n, A n k • ∑ j ∈ Finset.Icc r n, B k j • u j :=
      Finset.sum_congr rfl fun k hk ↦ congrArg (A n k • ·) <| by
        obtain ⟨hrk, hkn⟩ := Finset.mem_Icc.1 hk
        rw [hv k (Finset.mem_Icc.2 ⟨hrk, hkn.trans hnN⟩)]
        exact Finset.sum_subset (Finset.Icc_subset_Icc_right hkn) fun j hj hnot ↦ by
          rw [hB0 (by simp only [Finset.mem_Icc, not_and_or, not_le] at hj hnot; omega), zero_smul]
    _ = ∑ j ∈ Finset.Icc r n, (∑ k ∈ Finset.Icc r n, A n k * B k j) • u j := by
      simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc r n, (if j = n then (1 : ℤ) else 0) • u j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [horth hrn]
    _ = u n := by simp [ite_smul, Finset.sum_ite_eq', hrn]

/-- Bidirectional $r$-Stirling linear inversion on $[r, N]$ over any additive commutative group $M$:
$b(n) = \sum_{k=r}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_r \cdot a(k)$ for all $n \in [r, N]$ if and
only if $a(n) = \sum_{k=r}^{n} s_r(n, k) \cdot b(k)$ for all $n \in [r, N]$. -/
theorem rStirling_inversion_iff {M : Type*} [AddCommGroup M] (r N : ℕ) (a b : ℕ → M) :
    (∀ n ∈ Finset.Icc r N, b n = ∑ k ∈ Finset.Icc r n, Nat.rStirlingSecond r n k • a k) ↔
      (∀ n ∈ Finset.Icc r N, a n = ∑ k ∈ Finset.Icc r n, Nat.signedRStirlingFirst r n k • b k) := by
  simp_rw [← natCast_zsmul]
  exact ⟨Icc_triangular_inv (fun h ↦ by rw [Nat.rStirlingSecond_eq_zero_of_lt h]; rfl)
      (fun h ↦ sum_Icc_signedRStirlingFirst_mul_rStirlingSecond h),
    Icc_triangular_inv (fun h ↦ Nat.signedRStirlingFirst_eq_zero_of_lt h)
      fun {n j} h ↦ by rw [sum_Icc_rStirlingSecond_mul_signedRStirlingFirst h]; split_ifs <;> omega⟩

private lemma forall_Icc_pred_eq_sum_iff {M : Type*} [AddCommGroup M] {r : ℕ} (hr : 1 ≤ r)
    (N : ℕ) (w : ℕ → ℕ → ℤ) (u v : ℕ → M) :
    (∀ n ∈ Finset.Icc (r - 1) N, u n = ∑ k ∈ Finset.Icc (r - 1) n, w (n + 1) (k + 1) • v k) ↔
      (∀ m ∈ Finset.Icc r (N + 1), u (m - 1) = ∑ j ∈ Finset.Icc r m, w m j • v (j - 1)) := by
  have hshift (n : ℕ) : ∑ k ∈ Finset.Icc (r - 1) n, w (n + 1) (k + 1) • v k =
      ∑ j ∈ Finset.Icc r (n + 1), w (n + 1) j • v (j - 1) :=
    Finset.sum_nbij' (· + 1) (· - 1)
      (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun _ _ ↦ Nat.add_sub_cancel _ 1)
      (fun _ hj ↦ by simp only [Finset.mem_Icc] at hj; omega) (fun _ _ ↦ rfl)
  refine ⟨fun h m hm ↦ ?_, fun h n hn ↦ ?_⟩
  · obtain ⟨hrm, hmN⟩ := Finset.mem_Icc.1 hm
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    simpa using (h n (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).trans (hshift n)
  · obtain ⟨hrn, hnN⟩ := Finset.mem_Icc.1 hn
    exact (h (n + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).trans (hshift n).symm

/-- Successor-shifted bidirectional $r$-Stirling linear inversion on $[r - 1, N]$ for $1 \le r$
over any additive commutative group $M$. -/
theorem rStirling_succ_inversion_iff {M : Type*} [AddCommGroup M] {r : ℕ} (hr : 1 ≤ r) (N : ℕ)
    (a b : ℕ → M) :
    (∀ n ∈ Finset.Icc (r - 1) N,
        b n = ∑ k ∈ Finset.Icc (r - 1) n, Nat.rStirlingSecond r (n + 1) (k + 1) • a k) ↔
      (∀ n ∈ Finset.Icc (r - 1) N,
        a n = ∑ k ∈ Finset.Icc (r - 1) n, Nat.signedRStirlingFirst r (n + 1) (k + 1) • b k) := by
  have hmid : (∀ m ∈ Finset.Icc r (N + 1),
        b (m - 1) = ∑ j ∈ Finset.Icc r m, (Nat.rStirlingSecond r m j : ℤ) • a (j - 1)) ↔
      (∀ m ∈ Finset.Icc r (N + 1),
        a (m - 1) = ∑ j ∈ Finset.Icc r m, Nat.signedRStirlingFirst r m j • b (j - 1)) := by
    simpa only [natCast_zsmul] using
      rStirling_inversion_iff r (N + 1) (fun k ↦ a (k - 1)) (fun n ↦ b (n - 1))
  simp_rw [← natCast_zsmul]
  exact (forall_Icc_pred_eq_sum_iff hr N (fun m j ↦ (Nat.rStirlingSecond r m j : ℤ)) b a).trans
    (hmid.trans (forall_Icc_pred_eq_sum_iff hr N (Nat.signedRStirlingFirst r) a b).symm)

/-! ### Broder's monotone-tuple product identity -/

/-- Broder's monotone-tuple product formula: for $r \le n$ and any $m \in \mathbb{N}$,
$\genfrac{\{}{\}}{0pt}{}{n + m}{n}_r = \sum_{r \le i_0 \le \dots \le i_{m - 1} \le n}
\prod_{t = 0}^{m - 1} i_t$. -/
theorem rStirlingSecond_add_eq_sum_monotone_prod {r n : ℕ} (h : r ≤ n) (m : ℕ) :
    Nat.rStirlingSecond r (n + m) n =
      ∑ f ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc r n).filter Monotone,
        ∏ t : Fin m, f t := by
  induction m generalizing n with
  | zero =>
    have hf : ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.Icc r n).filter Monotone) = Finset.univ :=
      Finset.ext fun _ ↦ by simp [Monotone]
    rw [add_zero, Nat.rStirlingSecond_self_of_le h, hf]; simp
  | succ m ihm =>
    induction n, h using Nat.le_induction with
    | base =>
      have hconst : ((Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.Icc r r).filter Monotone) =
          {fun _ ↦ r} := Finset.ext fun f ↦ by
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.Icc_self, Finset.mem_singleton,
          Monotone]
        exact ⟨fun ⟨hf, _⟩ ↦ funext hf, by rintro rfl; exact ⟨fun _ ↦ rfl, fun _ _ _ ↦ le_rfl⟩⟩
      rw [Nat.rStirlingSecond_self_left_eq_pow (Nat.le_add_right r (m + 1)),
        Nat.add_sub_cancel_left, hconst, Finset.sum_singleton, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    | succ n hn ihn =>
      rw [show n + 1 + (m + 1) = (n + 1 + m) + 1 by omega,
        Nat.rStirlingSecond_succ_succ (by omega : r ≤ n + 1 + m),
        ihm (Nat.le_succ_of_le hn), show n + 1 + m = n + (m + 1) by omega, ihn]
      set M₁ := (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.Icc r (n + 1)).filter Monotone
      rw [← Finset.sum_filter_add_sum_filter_not M₁ (fun f ↦ f (Fin.last m) = n + 1)]
      have htop : ∑ f ∈ M₁.filter (fun f ↦ f (Fin.last m) = n + 1), ∏ t : Fin (m + 1), f t =
          (n + 1) * ∑ g ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc r (n + 1)).filter
            Monotone, ∏ i : Fin m, g i := by
        rw [Finset.mul_sum]; symm
        refine Finset.sum_nbij' (fun g ↦ Fin.snoc g (n + 1)) (fun f ↦ f ∘ Fin.castSucc)
          ?_ ?_ ?_ ?_ ?_
        · intro g hg; obtain ⟨hg_mem, hg_mono⟩ := Finset.mem_filter.1 hg
          rw [Fintype.mem_piFinset] at hg_mem
          refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 ?_, ?_⟩,
            Fin.snoc_last _ _⟩
          · intro t; induction t using Fin.lastCases with
            | last => rw [Fin.snoc_last]; exact Finset.mem_Icc.2 ⟨Nat.le_succ_of_le hn, le_rfl⟩
            | cast i => rw [Fin.snoc_castSucc]; exact hg_mem i
          · intro i j hij; induction i using Fin.lastCases with
            | last => obtain rfl : j = Fin.last m := le_antisymm (Fin.le_last j) hij; exact le_rfl
            | cast i' => induction j using Fin.lastCases with
              | last =>
                rw [Fin.snoc_castSucc, Fin.snoc_last]; exact (Finset.mem_Icc.1 (hg_mem i')).2
              | cast j' =>
                rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact hg_mono (Fin.castSucc_le_castSucc_iff.1 hij)
        · intro f hf; obtain ⟨hf_mem, hf_mono⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hf).1
          rw [Fintype.mem_piFinset] at hf_mem
          exact Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i ↦ hf_mem (Fin.castSucc i),
            fun _ _ hij ↦ hf_mono (Fin.castSucc_le_castSucc_iff.2 hij)⟩
        · intro g _; ext i; simp [Function.comp_apply]
        · intro f hf; have hflast : f (Fin.last m) = n + 1 := (Finset.mem_filter.1 hf).2
          ext t; refine Fin.lastCases (by simp [hflast]) (fun _ ↦ by simp) t
        · intro g _; rw [Fin.prod_univ_castSucc, Fin.snoc_last]; simp [Fin.snoc_castSucc, mul_comm]
      have hlow_set : M₁.filter (fun f ↦ ¬ f (Fin.last m) = n + 1) =
          (Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.Icc r n).filter Monotone := by
        ext f; simp only [M₁, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
        refine ⟨fun ⟨⟨hf_mem, hf_mono⟩, hne⟩ ↦ ⟨fun t ↦ ⟨(hf_mem t).1, ?_⟩, hf_mono⟩,
          fun ⟨hf_mem, hf_mono⟩ ↦ ⟨⟨fun t ↦ ⟨(hf_mem t).1, Nat.le_succ_of_le (hf_mem t).2⟩,
            hf_mono⟩, by have := (hf_mem (Fin.last m)).2; omega⟩⟩
        exact (hf_mono (Fin.le_last t)).trans (by have := (hf_mem (Fin.last m)).2; omega)
      rw [htop, hlow_set]

/-- Order-reversing dual of Broder's monotone-tuple product formula: for $a \le b \le N$ and any
$m \in \mathbb{N}$,
$\sum_{a \le i_0 \le \dots \le i_{m - 1} \le b} \prod_{t = 0}^{m - 1} (N - i_t) =
\genfrac{\{}{\}}{0pt}{}{N - a + m}{N - a}_{N - b}$. -/
theorem sum_monotone_prod_sub_eq_rStirlingSecond {a b N : ℕ} (hab : a ≤ b) (hbN : b ≤ N) (m : ℕ) :
    ∑ f ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc a b).filter Monotone,
        ∏ t : Fin m, (N - f t) = Nat.rStirlingSecond (N - b) (N - a + m) (N - a) := by
  rw [rStirlingSecond_add_eq_sum_monotone_prod (show N - b ≤ N - a by omega) m]
  let revSub : (Fin m → ℕ) → (Fin m → ℕ) := fun f t ↦ N - f (Fin.rev t)
  have hmaps : ∀ {u v : ℕ}, u ≤ v → v ≤ N → ∀ f ∈ (Fintype.piFinset fun _ : Fin m ↦
      Finset.Icc u v).filter Monotone,
      revSub f ∈ (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (N - v) (N - u)).filter Monotone := by
    intro u v huv hvN f hf; obtain ⟨hf_mem, hf_mono⟩ := Finset.mem_filter.1 hf
    rw [Fintype.mem_piFinset] at hf_mem
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun t ↦ ?_, fun i j hij ↦ ?_⟩
    · obtain ⟨_, _⟩ := Finset.mem_Icc.1 (hf_mem (Fin.rev t))
      dsimp only [revSub]; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · have hmon := hf_mono (Fin.rev_le_rev.2 hij); dsimp only [revSub]; omega
  have hinv : ∀ {u v : ℕ}, v ≤ N → ∀ f ∈ (Fintype.piFinset fun _ : Fin m ↦
      Finset.Icc u v).filter Monotone, revSub (revSub f) = f := by
    intro u v hvN f hf; obtain ⟨hf_mem, _⟩ := Finset.mem_filter.1 hf
    rw [Fintype.mem_piFinset] at hf_mem; ext t; obtain ⟨_, _⟩ := Finset.mem_Icc.1 (hf_mem t)
    dsimp only [revSub]; rw [Fin.rev_rev]; omega
  refine Finset.sum_nbij' revSub revSub (hmaps hab hbN) ?_ (hinv hbN)
    (hinv (Nat.sub_le N a)) (fun f _ ↦ (Equiv.prod_comp Fin.revPerm fun t ↦ N - f t).symm)
  intro g hg
  simpa [show N - (N - a) = a by omega, show N - (N - b) = b by omega] using
    hmaps (show N - b ≤ N - a by omega) (Nat.sub_le N a) g hg

/-! ### Concrete evaluations and sharpness witnesses -/

/-- Concrete evaluation $\genfrac{[}{]}{0pt}{}{6}{4}_2 = 71$. -/
theorem rStirlingFirst_two_six_four : Nat.rStirlingFirst 2 6 4 = 71 := by decide

/-- Concrete evaluation $\genfrac{[}{]}{0pt}{}{6}{3}_2 = 154$. -/
theorem rStirlingFirst_two_six_three : Nat.rStirlingFirst 2 6 3 = 154 := by decide

/-- Concrete evaluation $\genfrac{\{}{\}}{0pt}{}{4}{2}_2 = 4$. -/
theorem rStirlingSecond_two_four_two : Nat.rStirlingSecond 2 4 2 = 4 := by decide

/-- Separation $\genfrac{\{}{\}}{0pt}{}{3}{1}_0 = 1 \ne 2 = \genfrac{[}{]}{0pt}{}{3}{1}_0$ between
$r$-Stirling numbers of the second and first kinds. -/
theorem rStirlingSecond_zero_three_one_ne_rStirlingFirst :
    Nat.rStirlingSecond 0 3 1 ≠ Nat.rStirlingFirst 0 3 1 := by decide

/-- Comprehensive non-vacuity and sharpness witness for Broder's $r$-Stirling numbers: verifies
off-diagonal entries (`[6, 4]_2 = 71`, `[6, 3]_2 = 154`, `{4, 2}_2 = 4`, `{4, 3}_2 = 5`),
separation of the two kinds (`{3, 1}_0 ≠ [3, 1}_0`), sharpness of `1 ≤ n` in
`rStirlingFirst_one_left` and `rStirlingSecond_one_left` at `n = 0`, and nontrivial $2$-Stirling
inversion on `ℤ` over `[2, 4]`. -/
private theorem exists_rStirling_witness :
    Nat.rStirlingFirst 2 6 4 = 71 ∧ Nat.rStirlingFirst 2 6 3 = 154 ∧
      Nat.rStirlingSecond 2 4 2 = 4 ∧ Nat.rStirlingSecond 2 4 3 = 5 ∧
      Nat.rStirlingSecond 0 3 1 ≠ Nat.rStirlingFirst 0 3 1 ∧
      Nat.rStirlingFirst 1 0 0 ≠ Nat.stirlingFirst 0 0 ∧
      Nat.rStirlingSecond 1 0 0 ≠ Nat.stirlingSecond 0 0 ∧
      ∃ a b : ℕ → ℤ, a 3 ≠ b 3 ∧
        (∀ n ∈ Finset.Icc 2 4, b n = ∑ k ∈ Finset.Icc 2 n, Nat.rStirlingSecond 2 n k • a k) ∧
        (∀ n ∈ Finset.Icc 2 4,
          a n = ∑ k ∈ Finset.Icc 2 n, Nat.signedRStirlingFirst 2 n k • b k) := by
  refine ⟨rStirlingFirst_two_six_four, rStirlingFirst_two_six_three,
    rStirlingSecond_two_four_two, rStirlingSecond_two_four_three,
    rStirlingSecond_zero_three_one_ne_rStirlingFirst, by decide, by decide, ?_⟩
  let a : ℕ → ℤ := fun k ↦ (k : ℤ)
  let b : ℕ → ℤ := fun n ↦ ∑ k ∈ Finset.Icc 2 n, Nat.rStirlingSecond 2 n k • a k
  have hab : ∀ n ∈ Finset.Icc 2 4,
      b n = ∑ k ∈ Finset.Icc 2 n, Nat.rStirlingSecond 2 n k • a k := fun _ _ ↦ rfl
  exact ⟨a, b, by decide, hab, (rStirling_inversion_iff 2 4 a b).1 hab⟩

end PaperLib.Nat
