module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Data.Fintype.BigOperators

/-!
# Witt's Necklace Formula and Aperiodic Word Counting

This module develops Witt's combinatorial necklace formula on finite words of length $r$ over a
$d$-letter alphabet under cyclic shift, governing the graded ranks of the lower central series and
free Lie algebra of a free group of rank $d$. Using Möbius inversion on the divisor poset of $r$,
we prove that the Witt integer sum $W_r(d) = \sum_{a \mid r} \mu(a) d^{r / a}$ counts the aperiodic
words of length $r$, deduce nonnegativity $W_r(d) \ge 0$ and exact divisibility $r \mid W_r(d)$,
relate the natural necklace count $M_r(d)$ to its rational form, establish monotonicity in $d$ and
strict positivity for $d \ge 2$, $r \ge 1$, and evaluate low-degree and prime-degree closed forms
including Fermat's divisibility $r \mid d^r - d$.

## Main declarations

- `FreeGroup.wittSum`, `FreeGroup.wittNecklace`, `FreeGroup.wittRat`: Witt's integer aperiodic-word
  sum, natural necklace count, and rational necklace formula.
- `FreeGroup.shiftWord`, `FreeGroup.minPeriod`, `FreeGroup.periodicWords`,
  `FreeGroup.aperiodicWords`: cyclic word shifts, minimal positive periods, and finite sets of
  periodic and minimal-period words.
- `FreeGroup.wittSum_eq_card_aperiodicWords`, `FreeGroup.wittSum_nonneg`, `FreeGroup.dvd_wittSum`,
  `FreeGroup.wittSum_eq_mul_wittNecklace`, `FreeGroup.cast_wittNecklace_eq_wittRat`:
  Möbius-inversion combinatorial count, nonnegativity, exact divisibility, and rational agreement.
- `FreeGroup.wittSum_mono`, `FreeGroup.wittNecklace_mono`, `FreeGroup.one_le_wittNecklace`:
  alphabet monotonicity and positivity for $d \ge 2$ and $r \ge 1$.
- `FreeGroup.wittSum_prime`, `FreeGroup.wittNecklace_prime`,
  `FreeGroup.dvd_pow_sub_self_of_prime`: prime-degree specialization $W_p(d) = d^p - d$ and Fermat
  divisibility.
-/

public section

namespace FreeGroup

open scoped ArithmeticFunction.Moebius

/-! ### Witt Sum, Necklace Count, and Rational Formula -/

/-- The Witt integer necklace sum $W_r(d) = \sum_{a \mid r} \mu(a) d^{r / a}$ over positive
divisors $a$ of $r$ (with $W_0(d) = 0$). -/
def wittSum (d r : ℕ) : ℤ :=
  ∑ a ∈ Nat.divisors r, μ a * (d : ℤ) ^ (r / a)

/-- Unfolding lemma for `FreeGroup.wittSum`. -/
theorem wittSum_def (d r : ℕ) :
    wittSum d r = ∑ a ∈ Nat.divisors r, μ a * (d : ℤ) ^ (r / a) := by rfl

/-- Witt's natural necklace count $M_r(d) = W_r(d) / r \in \mathbb{N}$ (with $M_0(d) = 0$). By
`FreeGroup.wittSum_nonneg` and `FreeGroup.dvd_wittSum`, `wittSum d r` is nonnegative and divisible
by `r`, so `Int.toNat` and natural division are exact (`FreeGroup.wittSum_eq_mul_wittNecklace`). -/
def wittNecklace (d r : ℕ) : ℕ :=
  (wittSum d r).toNat / r

/-- Unfolding lemma for `FreeGroup.wittNecklace`. -/
theorem wittNecklace_def (d r : ℕ) : wittNecklace d r = (wittSum d r).toNat / r := by rfl

/-- Rational form $\frac{1}{r} \sum_{a \mid r} \mu(a) d^{r / a} \in \mathbb{Q}$ of Witt's necklace
count (evaluating to $0$ at $r = 0$). -/
def wittRat (d r : ℕ) : ℚ :=
  (1 / (r : ℚ)) * ∑ a ∈ Nat.divisors r, (μ a : ℚ) * (d : ℚ) ^ (r / a)

/-- Unfolding lemma for `FreeGroup.wittRat`. -/
theorem wittRat_def (d r : ℕ) :
    wittRat d r = (1 / (r : ℚ)) * ∑ a ∈ Nat.divisors r, (μ a : ℚ) * (d : ℚ) ^ (r / a) := by rfl

/-- At degree $r = 0$, the Witt integer sum vanishes: $W_0(d) = 0$. -/
@[simp, grind =]
theorem wittSum_zero (d : ℕ) : wittSum d 0 = 0 := by simp [wittSum]

/-- At degree $r = 0$, Witt's necklace count vanishes: $M_0(d) = 0$. -/
@[simp, grind =]
theorem wittNecklace_zero (d : ℕ) : wittNecklace d 0 = 0 := by simp [wittNecklace]

/-- At degree $r = 0$, the rational Witt formula vanishes: $M_0^{\mathbb{Q}}(d) = 0$. -/
@[simp, grind =]
theorem wittRat_zero (d : ℕ) : wittRat d 0 = 0 := by simp [wittRat]

/-- At degree $r = 1$, the Witt integer sum equals $W_1(d) = d$. -/
@[simp, grind =]
theorem wittSum_one (d : ℕ) : wittSum d 1 = d := by simp [wittSum]

/-- At degree $r = 1$, Witt's necklace count equals $M_1(d) = d$. -/
@[simp, grind =]
theorem wittNecklace_one (d : ℕ) : wittNecklace d 1 = d := by simp [wittNecklace]

/-- At degree $r = 1$, the rational Witt formula equals $M_1^{\mathbb{Q}}(d) = d$. -/
@[simp, grind =]
theorem wittRat_one (d : ℕ) : wittRat d 1 = d := by simp [wittRat]

/-! ### Cyclic Word Shifts, Minimal Periods, and Periodic/Aperiodic Words -/

/-- Cyclic shift of a word $w : \mathrm{Fin}\,r \to \mathrm{Fin}\,d$ ($r > 0$) by $k$ positions. -/
def shiftWord {d r : ℕ} (hr : 0 < r) (k : ℕ) (w : Fin r → Fin d) : Fin r → Fin d :=
  fun i ↦ w ⟨(i.val + k) % r, Nat.mod_lt _ hr⟩

/-- Unfolding lemma for `FreeGroup.shiftWord`. -/
theorem shiftWord_def {d r : ℕ} (hr : 0 < r) (k : ℕ) (w : Fin r → Fin d) :
    shiftWord hr k w = fun i ↦ w ⟨(i.val + k) % r, Nat.mod_lt _ hr⟩ := by rfl

/-- Coordinatewise evaluation of a cyclic word shift `FreeGroup.shiftWord`. -/
@[simp, grind =]
theorem shiftWord_apply {d r : ℕ} (hr : 0 < r) (k : ℕ) (w : Fin r → Fin d) (i : Fin r) :
    shiftWord hr k w i = w ⟨(i.val + k) % r, Nat.mod_lt _ hr⟩ := by rfl

/-- Shifting a word by `0` positions leaves it unchanged. -/
@[simp, grind =]
theorem shiftWord_zero {d r : ℕ} (hr : 0 < r) (w : Fin r → Fin d) :
    shiftWord hr 0 w = w := by
  ext i
  simp [shiftWord, Nat.mod_eq_of_lt i.isLt]

/-- Composition of cyclic word shifts adds shift amounts. -/
theorem shiftWord_shiftWord {d r : ℕ} (hr : 0 < r) (a b : ℕ) (w : Fin r → Fin d) :
    shiftWord hr a (shiftWord hr b w) = shiftWord hr (a + b) w := by
  ext i
  simp [shiftWord, Nat.add_assoc]

/-- Shifting a word of length $r$ by $r$ positions returns the original word. -/
@[simp, grind =]
theorem shiftWord_self {d r : ℕ} (hr : 0 < r) (w : Fin r → Fin d) :
    shiftWord hr r w = w := by
  ext i
  simp [shiftWord, Nat.mod_eq_of_lt i.isLt]

/-- Cyclic word shift depends only on the shift amount modulo the word length $r$. -/
theorem shiftWord_mod {d r : ℕ} (hr : 0 < r) (k : ℕ) (w : Fin r → Fin d) :
    shiftWord hr (k % r) w = shiftWord hr k w := by
  ext i
  simp [shiftWord]

/-- Any multiple of a period $a$ of $w$ is also a period of $w$. -/
theorem shiftWord_mul_of_eq {d r : ℕ} (hr : 0 < r) {a : ℕ} {w : Fin r → Fin d}
    (hw : shiftWord hr a w = w) (m : ℕ) :
    shiftWord hr (a * m) w = w := by
  induction m with
  | zero => rw [Nat.mul_zero, shiftWord_zero]
  | succ m ih => rw [Nat.mul_succ, ← shiftWord_shiftWord, hw, ih]

/-- Inverse cyclic shift by $r - (k \bmod r)$ cancels `FreeGroup.shiftWord hr k`. -/
theorem shiftWord_sub_mod {d r : ℕ} (hr : 0 < r) (k : ℕ) (w : Fin r → Fin d) :
    shiftWord hr (r - k % r) (shiftWord hr k w) = w := by
  rw [← shiftWord_mod hr k, shiftWord_shiftWord,
    Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt k hr)), shiftWord_self]

/-- The minimal positive period of a word $w : \mathrm{Fin}\,r \to \mathrm{Fin}\,d$ ($r > 0$) under
`FreeGroup.shiftWord`. -/
noncomputable def minPeriod {d r : ℕ} (hr : 0 < r) (w : Fin r → Fin d) : ℕ := by
  classical
  exact Nat.find (⟨r, hr, shiftWord_self hr w⟩ : ∃ a, 0 < a ∧ shiftWord hr a w = w)

/-- Defining specification of `FreeGroup.minPeriod`: it is positive and fixes `w` under cyclic
shift. -/
theorem minPeriod_spec {d r : ℕ} (hr : 0 < r) (w : Fin r → Fin d) :
    0 < minPeriod hr w ∧ shiftWord hr (minPeriod hr w) w = w := by
  classical
  simpa only [minPeriod] using
    Nat.find_spec (⟨r, hr, shiftWord_self hr w⟩ : ∃ a, 0 < a ∧ shiftWord hr a w = w)

/-- The minimal period `FreeGroup.minPeriod hr w` is strictly positive. -/
theorem minPeriod_pos {d r : ℕ} (hr : 0 < r) (w : Fin r → Fin d) : 0 < minPeriod hr w :=
  (minPeriod_spec hr w).1

/-- Shifting a word by its minimal period `FreeGroup.minPeriod hr w` fixes it. -/
@[simp, grind =]
theorem shiftWord_minPeriod {d r : ℕ} (hr : 0 < r) (w : Fin r → Fin d) :
    shiftWord hr (minPeriod hr w) w = w :=
  (minPeriod_spec hr w).2

/-- A shift length `a` fixes `w` if and only if `minPeriod hr w` divides `a`. -/
theorem minPeriod_dvd_iff {d r : ℕ} (hr : 0 < r) (w : Fin r → Fin d) (a : ℕ) :
    minPeriod hr w ∣ a ↔ shiftWord hr a w = w := by
  classical
  obtain ⟨hp_pos, hp_eq⟩ := minPeriod_spec hr w
  refine ⟨fun ⟨m, hm⟩ ↦ hm ▸ shiftWord_mul_of_eq hr hp_eq m, fun ha ↦ ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hmod
  have hmod_eq : shiftWord hr (a % minPeriod hr w) w = w := by
    have hdiv := shiftWord_mul_of_eq hr hp_eq (a / minPeriod hr w)
    have h1 : shiftWord hr (a % minPeriod hr w) w =
        shiftWord hr (a % minPeriod hr w + minPeriod hr w * (a / minPeriod hr w)) w := by
      rw [← shiftWord_shiftWord, hdiv]
    rwa [Nat.mod_add_div, ha] at h1
  have hle : minPeriod hr w ≤ a % minPeriod hr w := by
    simpa only [minPeriod] using
      Nat.find_min' (⟨r, hr, shiftWord_self hr w⟩ : ∃ k, 0 < k ∧ shiftWord hr k w = w)
        ⟨Nat.pos_of_ne_zero hmod, hmod_eq⟩
  exact Nat.not_lt.mpr hle (Nat.mod_lt a hp_pos)

/-- The minimal period of a word of length $r$ divides $r$. -/
theorem minPeriod_dvd_self {d r : ℕ} (hr : 0 < r) (w : Fin r → Fin d) : minPeriod hr w ∣ r :=
  (minPeriod_dvd_iff hr w r).mpr (shiftWord_self hr w)

/-- The minimal period of a word of length $r$ is at most $r$. -/
theorem minPeriod_le_self {d r : ℕ} (hr : 0 < r) (w : Fin r → Fin d) : minPeriod hr w ≤ r :=
  Nat.le_of_dvd hr (minPeriod_dvd_self hr w)

/-- Cyclic shifts preserve the minimal period of a word. -/
@[simp, grind =]
theorem minPeriod_shiftWord {d r : ℕ} (hr : 0 < r) (k : ℕ) (w : Fin r → Fin d) :
    minPeriod hr (shiftWord hr k w) = minPeriod hr w := by
  apply Nat.dvd_antisymm
  · rw [minPeriod_dvd_iff, shiftWord_shiftWord, Nat.add_comm, ← shiftWord_shiftWord,
      shiftWord_minPeriod]
  · rw [minPeriod_dvd_iff]
    have h2 := congrArg (shiftWord hr (r - k % r)) (shiftWord_minPeriod hr (shiftWord hr k w))
    rwa [shiftWord_shiftWord, Nat.add_comm, ← shiftWord_shiftWord, shiftWord_sub_mod] at h2

/-- The finite set of words of length $r$ ($r > 0$) over $\mathrm{Fin}\,d$ that are periodic of
period $a$ under `FreeGroup.shiftWord`. -/
noncomputable def periodicWords (d : ℕ) {r : ℕ} (hr : 0 < r) (a : ℕ) : Finset (Fin r → Fin d) := by
  classical
  exact Finset.univ.filter fun w ↦ shiftWord hr a w = w

/-- Membership characterization for `FreeGroup.periodicWords`. -/
@[simp, grind =]
theorem mem_periodicWords {d r a : ℕ} (hr : 0 < r) (w : Fin r → Fin d) :
    w ∈ periodicWords d hr a ↔ shiftWord hr a w = w := by
  classical
  simp [periodicWords]

/-- The finite set of words of length $r$ ($r > 0$) over $\mathrm{Fin}\,d$ whose minimal positive
period `FreeGroup.minPeriod` equals $a$; for $a = r$, these are the aperiodic words. -/
noncomputable def aperiodicWords (d : ℕ) {r : ℕ} (hr : 0 < r) (a : ℕ) :
    Finset (Fin r → Fin d) := by
  classical
  exact Finset.univ.filter fun w ↦ minPeriod hr w = a

/-- Membership characterization for `FreeGroup.aperiodicWords`. -/
@[simp, grind =]
theorem mem_aperiodicWords {d r a : ℕ} (hr : 0 < r) (w : Fin r → Fin d) :
    w ∈ aperiodicWords d hr a ↔ minPeriod hr w = a := by
  classical
  simp [aperiodicWords]

/-! ### Möbius Inversion, Necklace Divisibility, Monotonicity, and Specializations -/

/-- For every positive divisor $a \mid r$ ($r > 0$), the number of $a$-periodic words of length $r$
over $\mathrm{Fin}\,d$ equals $d^a$. -/
theorem card_periodicWords {d r a : ℕ} (hr : 0 < r) (ha : 0 < a) (hdvd : a ∣ r) :
    (periodicWords d hr a).card = d ^ a := by
  have ha_le : a ≤ r := Nat.le_of_dvd hr hdvd
  let extW : (Fin a → Fin d) → (Fin r → Fin d) := fun u i ↦ u ⟨i.val % a, Nat.mod_lt _ ha⟩
  have hbij : (periodicWords d hr a).card = (Finset.univ : Finset (Fin a → Fin d)).card := by
    refine Finset.card_bij (fun w _ j ↦ w ⟨j.val, lt_of_lt_of_le j.isLt ha_le⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro w₁ hw₁ w₂ hw₂ h
      rw [mem_periodicWords] at hw₁ hw₂
      funext i
      have hi1 := shiftWord_mul_of_eq hr hw₁ (i.val / a)
      have hi2 := shiftWord_mul_of_eq hr hw₂ (i.val / a)
      have hrem : (i.val % a + a * (i.val / a)) % r = i.val := by
        rw [Nat.mod_add_div, Nat.mod_eq_of_lt i.isLt]
      have h1 := congrFun hi1 ⟨i.val % a, lt_of_lt_of_le (Nat.mod_lt _ ha) ha_le⟩
      have h2 := congrFun hi2 ⟨i.val % a, lt_of_lt_of_le (Nat.mod_lt _ ha) ha_le⟩
      simp only [shiftWord_apply, hrem] at h1 h2
      exact h1.trans ((congrFun h ⟨i.val % a, Nat.mod_lt _ ha⟩).trans h2.symm)
    · intro u _
      refine ⟨extW u, (mem_periodicWords hr _).mpr (funext fun i ↦ ?_),
        funext fun j ↦ congrArg u (Fin.ext (Nat.mod_eq_of_lt j.isLt))⟩
      refine congrArg u (Fin.ext ?_)
      dsimp [extW]
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Partitioning $m$-periodic words by their minimal period yields
$\sum_{a \mid m} |A_r(d, a)| = d^m$ for every positive divisor $m \mid r$. -/
theorem sum_card_aperiodicWords {d r m : ℕ} (hr : 0 < r) (hm : 0 < m) (hdvd : m ∣ r) :
    ∑ a ∈ m.divisors, (aperiodicWords d hr a).card = d ^ m := by
  classical
  have hbi : periodicWords d hr m = m.divisors.biUnion (aperiodicWords d hr) := by
    ext w
    simp only [mem_periodicWords, Finset.mem_biUnion, Nat.mem_divisors, mem_aperiodicWords,
      ← minPeriod_dvd_iff]
    exact ⟨fun h ↦ ⟨minPeriod hr w, ⟨h, hm.ne'⟩, rfl⟩, by rintro ⟨a, ⟨ha, _⟩, rfl⟩; exact ha⟩
  have hdisj : (m.divisors : Set ℕ).PairwiseDisjoint (aperiodicWords d hr) := by
    intro a₁ _ a₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    exact hne (((mem_aperiodicWords hr w).mp hw₁).symm.trans ((mem_aperiodicWords hr w).mp hw₂))
  rw [← card_periodicWords hr hm hdvd, hbi, Finset.card_biUnion hdisj]

/-- **Möbius-Inversion Aperiodic-Word Count**: for every $r > 0$, `FreeGroup.wittSum d r` equals the
number of aperiodic words of length $r$ over $\mathrm{Fin}\,d$. -/
theorem wittSum_eq_card_aperiodicWords (d : ℕ) {r : ℕ} (hr : 0 < r) :
    wittSum d r = ((aperiodicWords d hr r).card : ℤ) := by
  let s : Set ℕ := {m : ℕ | m ∣ r}
  have hs : ∀ m k, m ∣ k → k ∈ s → m ∈ s := fun _ _ hmk hkr ↦ dvd_trans hmk hkr
  have hsum : ∀ m > 0, m ∈ s →
      (∑ a ∈ m.divisors, ((aperiodicWords d hr a).card : ℤ)) = (d : ℤ) ^ m :=
    fun _ hm hms ↦ by exact_mod_cast sum_card_aperiodicWords hr hm hms
  rw [wittSum, ← Nat.sum_divisorsAntidiagonal fun a k ↦ μ a * (d : ℤ) ^ k]
  exact (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on s hs).mp hsum r hr dvd_rfl

/-- For all $d, r \in \mathbb{N}$, the Witt integer sum $W_r(d)$ is nonnegative. -/
theorem wittSum_nonneg (d r : ℕ) : 0 ≤ wittSum d r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [wittSum_zero]
  · rw [wittSum_eq_card_aperiodicWords d hr]
    exact Nat.cast_nonneg _

private theorem shiftWord_injective_of_mem_aperiodicWords {d r : ℕ} (hr : 0 < r)
    {w : Fin r → Fin d} (hw : w ∈ aperiodicWords d hr r) :
    Function.Injective fun k : Fin r ↦ shiftWord hr k.val w := by
  rw [mem_aperiodicWords] at hw
  intro j k hjk
  ext
  by_contra hne
  wlog hlt : j.val < k.val generalizing j k
  · exact this hjk.symm (Ne.symm hne) (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne))
  have h1 := congrArg (shiftWord hr (r - j.val)) hjk
  rw [shiftWord_shiftWord, Nat.sub_add_cancel (Nat.le_of_lt j.isLt), shiftWord_self,
    shiftWord_shiftWord] at h1
  have hdvd : minPeriod hr w ∣ r - j.val + k.val := (minPeriod_dvd_iff hr w _).mpr h1.symm
  have hsub : r - j.val + k.val = r + (k.val - j.val) := by omega
  rw [hw, hsub, Nat.dvd_add_self_left] at hdvd
  have hle : r ≤ k.val - j.val := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem dvd_card_of_subset_aperiodicWords {d r : ℕ} (hr : 0 < r) :
    ∀ m : ℕ, ∀ s : Finset (Fin r → Fin d), s.card = m →
      s ⊆ aperiodicWords d hr r →
      (∀ w ∈ s, ∀ k : Fin r, shiftWord hr k.val w ∈ s) → r ∣ s.card := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro s hcard hsub hclosed
    rcases s.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · simp
    · let orb : Finset (Fin r → Fin d) := Finset.univ.image fun k : Fin r ↦ shiftWord hr k.val w
      have horb_sub : orb ⊆ s := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
        exact hclosed w hw k
      have horb_card : orb.card = r := by
        rw [Finset.card_image_of_injective _
          (shiftWord_injective_of_mem_aperiodicWords hr (hsub hw)),
          Finset.card_univ, Fintype.card_fin]
      have hsdiff_card : (s \ orb).card < m := by
        have := Finset.card_sdiff_add_card_eq_card horb_sub
        omega
      have hsdiff_closed : ∀ u ∈ s \ orb, ∀ k : Fin r, shiftWord hr k.val u ∈ s \ orb := by
        intro u hu k
        rw [Finset.mem_sdiff] at hu ⊢
        refine ⟨hclosed u hu.1 k, fun hmem ↦ hu.2 ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        have h1 := congrArg (shiftWord hr (r - k.val % r)) hj
        rw [shiftWord_sub_mod, shiftWord_shiftWord, ← shiftWord_mod] at h1
        exact h1 ▸ Finset.mem_image.mpr
          ⟨⟨(r - k.val % r + j.val) % r, Nat.mod_lt _ hr⟩, Finset.mem_univ _, rfl⟩
      rw [← Finset.card_sdiff_add_card_eq_card horb_sub, horb_card]
      exact dvd_add
        (ih (s \ orb).card hsdiff_card (s \ orb) rfl (Finset.sdiff_subset.trans hsub) hsdiff_closed)
        dvd_rfl

/-- **Witt Necklace Divisibility**: for all $d, r \in \mathbb{N}$, $r$ divides $W_r(d)$ in
$\mathbb{Z}$. -/
theorem dvd_wittSum (d r : ℕ) : (r : ℤ) ∣ wittSum d r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [wittSum_eq_card_aperiodicWords d hr]
    exact_mod_cast dvd_card_of_subset_aperiodicWords hr (aperiodicWords d hr r).card
      (aperiodicWords d hr r) rfl Finset.Subset.rfl fun w hw k ↦ by
        rw [mem_aperiodicWords] at hw ⊢
        rw [minPeriod_shiftWord, hw]

/-- Exact integer factorization $W_r(d) = r \cdot M_r(d)$ relating `FreeGroup.wittSum` and
`FreeGroup.wittNecklace`. -/
theorem wittSum_eq_mul_wittNecklace (d r : ℕ) :
    wittSum d r = (r : ℤ) * (wittNecklace d r : ℤ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hnonneg := wittSum_nonneg d r
    have hdvd : r ∣ (wittSum d r).toNat := by
      rw [← Int.ofNat_dvd, Int.toNat_of_nonneg hnonneg]
      exact dvd_wittSum d r
    have hcast : ((r * ((wittSum d r).toNat / r) : ℕ) : ℤ) = wittSum d r := by
      rw [Nat.mul_div_cancel' hdvd, Int.toNat_of_nonneg hnonneg]
    simpa only [wittNecklace, Nat.cast_mul] using hcast.symm

/-- Casting `FreeGroup.wittNecklace d r` to $\mathbb{Q}$ agrees with the rational Witt formula
`FreeGroup.wittRat d r` for all $d, r \in \mathbb{N}$. -/
theorem cast_wittNecklace_eq_wittRat (d r : ℕ) : (wittNecklace d r : ℚ) = wittRat d r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have hsum : (wittSum d r : ℚ) = (r : ℚ) * (wittNecklace d r : ℚ) := by
      exact_mod_cast wittSum_eq_mul_wittNecklace d r
    have hrat : wittRat d r = (1 / (r : ℚ)) * (wittSum d r : ℚ) := by
      simp [wittRat, wittSum]
    rw [hrat, hsum, ← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr hr.ne'), one_mul]

/-- Alphabet monotonicity of `FreeGroup.wittSum`: if $m \le n$, then $W_r(m) \le W_r(n)$. -/
theorem wittSum_mono {m n : ℕ} (hmn : m ≤ n) (r : ℕ) : wittSum m r ≤ wittSum n r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [wittSum_eq_card_aperiodicWords m hr, wittSum_eq_card_aperiodicWords n hr]
    refine Int.ofNat_le.mpr (Finset.card_le_card_of_injOn
      (f := fun (w : Fin r → Fin m) (i : Fin r) ↦ Fin.castLE hmn (w i)) (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ funext fun i ↦ (Fin.castLE_injective hmn) (congrFun h i)))
    rw [Finset.mem_coe, mem_aperiodicWords] at hw ⊢
    refine (Nat.dvd_antisymm ?_ ?_).trans hw
    · exact (minPeriod_dvd_iff hr _ _).mpr
        (funext fun i ↦ congrArg (Fin.castLE hmn) (congrFun (shiftWord_minPeriod hr w) i))
    · exact (minPeriod_dvd_iff hr _ _).mpr
        (funext fun i ↦ (Fin.castLE_injective hmn)
          (congrFun (shiftWord_minPeriod hr (fun j ↦ Fin.castLE hmn (w j))) i))

/-- Alphabet monotonicity of `FreeGroup.wittNecklace`: if $m \le n$, then $M_r(m) \le M_r(n)$. -/
theorem wittNecklace_mono {m n : ℕ} (hmn : m ≤ n) (r : ℕ) :
    wittNecklace m r ≤ wittNecklace n r :=
  Nat.div_le_div_right (Int.toNat_le_toNat (wittSum_mono hmn r))

/-- Strict positivity of Witt's necklace count: if $2 \le d$ and $1 \le r$, then
$1 \le M_r(d)$. -/
theorem one_le_wittNecklace {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) : 1 ≤ wittNecklace d r := by
  classical
  let w₀ : Fin r → Fin d := fun i ↦ if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hw₀ : w₀ ∈ aperiodicWords d hr r := by
    rw [mem_aperiodicWords]
    refine Nat.le_antisymm (minPeriod_le_self hr w₀) ?_
    by_contra hge
    obtain ⟨hp_pos, hp_eq⟩ := minPeriod_spec hr w₀
    have h0 := congrFun hp_eq ⟨0, hr⟩
    have hmod : (0 + minPeriod hr w₀) % r = minPeriod hr w₀ := by
      rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_of_not_ge hge)]
    simp only [shiftWord_apply, w₀, hmod, hp_pos.ne', ↓reduceIte, Fin.mk.injEq, zero_ne_one] at h0
  let orb : Finset (Fin r → Fin d) := Finset.univ.image fun k : Fin r ↦ shiftWord hr k.val w₀
  have horb_sub : orb ⊆ aperiodicWords d hr r := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
    rw [mem_aperiodicWords] at hw₀ ⊢
    rw [minPeriod_shiftWord, hw₀]
  have horb_card : orb.card = r := by
    rw [Finset.card_image_of_injective _ (shiftWord_injective_of_mem_aperiodicWords hr hw₀),
      Finset.card_univ, Fintype.card_fin]
  have hle : r ≤ (aperiodicWords d hr r).card :=
    le_trans (le_of_eq horb_card.symm) (Finset.card_le_card horb_sub)
  rw [wittNecklace, wittSum_eq_card_aperiodicWords d hr, Int.toNat_natCast]
  exact (Nat.le_div_iff_mul_le hr).mpr (by omega)

/-! ### Prime Specialization, Fermat Divisibility, and Low-Degree Closed Forms -/

private theorem int_pow_sub_self_eq_natCast (d : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    (d : ℤ) ^ r - d = ((d ^ r - d : ℕ) : ℤ) := by
  rcases d with _ | m
  · simp [zero_pow (by omega : r ≠ 0)]
  · rw [Nat.cast_sub (Nat.le_self_pow (by omega : r ≠ 0) (m + 1)), Nat.cast_pow]

/-- **Prime Specialization of Witt's Sum**: for every prime $r$, $W_r(d) = d^r - d$. -/
theorem wittSum_prime (d : ℕ) {r : ℕ} (hr : r.Prime) :
    wittSum d r = (d : ℤ) ^ r - d := by
  rw [wittSum, hr.divisors, Finset.sum_pair hr.one_lt.ne, ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime hr, Nat.div_one, Nat.div_self hr.pos]
  ring

/-- **Prime Specialization of Witt's Necklace Count**: for every prime $r$,
$M_r(d) = (d^r - d) / r$. -/
theorem wittNecklace_prime (d : ℕ) {r : ℕ} (hr : r.Prime) :
    wittNecklace d r = (d ^ r - d) / r := by
  rw [wittNecklace, wittSum_prime d hr, int_pow_sub_self_eq_natCast d hr.one_lt.le,
    Int.toNat_natCast]

/-- **Fermat Divisibility via Necklace Orbits**: for every prime $r$ and integer base $d \in
\mathbb{N}$, $r$ divides $d^r - d$ in $\mathbb{Z}$. -/
theorem dvd_pow_sub_self_of_prime (d : ℕ) {r : ℕ} (hr : r.Prime) :
    (r : ℤ) ∣ (d : ℤ) ^ r - d :=
  wittSum_prime d hr ▸ dvd_wittSum d r

/-- At degree $r = 2$, the Witt integer sum is $W_2(d) = d^2 - d$. -/
@[simp, grind =]
theorem wittSum_two (d : ℕ) : wittSum d 2 = (d : ℤ) ^ 2 - d :=
  wittSum_prime d Nat.prime_two

/-- At degree $r = 2$, Witt's necklace count is $M_2(d) = d (d - 1) / 2$. -/
@[simp, grind =]
theorem wittNecklace_two (d : ℕ) : wittNecklace d 2 = d * (d - 1) / 2 := by
  rw [wittNecklace_prime d Nat.prime_two]
  rcases d with _ | m
  · simp
  · congr 1
    rw [sq, Nat.mul_add_one, Nat.add_sub_cancel, Nat.add_sub_cancel]

/-- At degree $r = 3$, the Witt integer sum is $W_3(d) = d^3 - d$. -/
@[simp, grind =]
theorem wittSum_three (d : ℕ) : wittSum d 3 = (d : ℤ) ^ 3 - d :=
  wittSum_prime d Nat.prime_three

/-- At degree $r = 3$, Witt's necklace count is $M_3(d) = (d^3 - d) / 3$. -/
@[simp, grind =]
theorem wittNecklace_three (d : ℕ) : wittNecklace d 3 = (d ^ 3 - d) / 3 :=
  wittNecklace_prime d Nat.prime_three

/-- At degree $r = 4$, the Witt integer sum is $W_4(d) = d^4 - d^2$. -/
@[simp, grind =]
theorem wittSum_four (d : ℕ) : wittSum d 4 = (d : ℤ) ^ 4 - (d : ℤ) ^ 2 := by
  have hdiv : Nat.divisors 4 = {1, 2, 4} := by decide
  have h4 : ¬ Squarefree (4 : ℕ) := by decide
  rw [wittSum, hdiv, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_eq_zero_of_not_squarefree h4]
  ring

/-- At degree $r = 4$, Witt's necklace count is $M_4(d) = (d^4 - d^2) / 4$. -/
@[simp, grind =]
theorem wittNecklace_four (d : ℕ) : wittNecklace d 4 = (d ^ 4 - d ^ 2) / 4 := by
  rw [wittNecklace, wittSum_four]
  rcases d with _ | m
  · simp
  · have hcast : (((m + 1 : ℕ) : ℤ) ^ 4 - ((m + 1 : ℕ) : ℤ) ^ 2) =
        (((m + 1) ^ 4 - (m + 1) ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_sub (Nat.pow_le_pow_right (Nat.succ_pos m) (by decide : 2 ≤ 4)),
        Nat.cast_pow, Nat.cast_pow]
    rw [hcast, Int.toNat_natCast]

/-- Positive witness: over a $2$-letter alphabet at length $3$, there are $M_3(2) = 2$ aperiodic
necklaces. -/
theorem wittNecklace_two_three : wittNecklace 2 3 = 2 := by simp

/-- Contrast witness: over a $1$-letter alphabet at length $3$, every word has period $1 < 3$, so
$M_3(1) = 0$. -/
theorem wittNecklace_one_three : wittNecklace 1 3 = 0 := by simp

end FreeGroup
