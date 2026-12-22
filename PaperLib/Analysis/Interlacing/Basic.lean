module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Sort
public import TauCeti.Algebra.Polynomial.Coeff.Basic

/-!
# Real-Rooted Polynomials, Sorted Root Vectors, and Brändén Interlacing

Foundational definitions and algebraic properties of positive-leading and nonpositive real-rooted
polynomials over `ℝ`, descending sorted root vectors, `HasInterlacingRoots`, Brändén's interlacing
relation `f ≪ g`, and interlacing sequences `IsInterlacingSeq`.

## Main declarations

- `IsPosLeadRealRooted`, `IsNonposRealRooted`, nonnegative-coefficient helpers (`coeff_add_nonneg`,
  `coeff_X_mul_nonneg`, `leadingCoeff_pos_of_coeff_nonneg`,
  `add_ne_zero_of_coeff_nonneg_of_ne_zero`, `leadingCoeff_add_pos_of_coeff_nonneg`,
  `eval_pos_of_coeff_nonneg`, `IsPosLeadRealRooted.isNonposRealRooted_of_coeff_nonneg`)
- `sortedRootsDesc`, `HasInterlacingRoots`, `hasInterlacingRoots_iff_count_ge`,
  `hasInterlacingRoots_mul_iff`, `BrandenInterlaces`,
  `brandenInterlaces_mul_iff_of_isPosLeadRealRooted`, `IsInterlacingSeq`

## References

* Tamas Erdelyi, Joseph Rosenblatt, Rebecca Rosenblatt, *Asymptotic Directions for the Zero Sets
  of the Components of an Electrical Field from a Finite Number of Point Charges on the Plane
  Part II*, arXiv:2208.12857 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

/-! ### Real-rootedness and nonnegative-coefficient helpers -/

section RealRooted

/-- A real polynomial `f` is positive-leading real-rooted if it splits over `ℝ` and has a
strictly positive leading coefficient. -/
def IsPosLeadRealRooted (f : ℝ[X]) : Prop := f.Splits ∧ 0 < f.leadingCoeff

lemma isPosLeadRealRooted_def (f : ℝ[X]) :
    f.IsPosLeadRealRooted = (f.Splits ∧ 0 < f.leadingCoeff) := rfl

@[simp, grind =] lemma isPosLeadRealRooted_iff (f : ℝ[X]) :
    f.IsPosLeadRealRooted ↔ f.Splits ∧ 0 < f.leadingCoeff := Iff.rfl

/-- A positive-leading real-rooted polynomial splits over `ℝ`. -/
lemma IsPosLeadRealRooted.splits {f : ℝ[X]} (hf : f.IsPosLeadRealRooted) : f.Splits := hf.1

/-- A positive-leading real-rooted polynomial has strictly positive leading coefficient. -/
lemma IsPosLeadRealRooted.leadingCoeff_pos {f : ℝ[X]} (hf : f.IsPosLeadRealRooted) :
    0 < f.leadingCoeff := hf.2

/-- A positive-leading real-rooted polynomial is nonzero. -/
lemma IsPosLeadRealRooted.ne_zero {f : ℝ[X]} (hf : f.IsPosLeadRealRooted) : f ≠ 0 :=
  leadingCoeff_ne_zero.mp hf.2.ne'

/-- A positive-leading real-rooted polynomial has `natDegree` real roots counted with multiplicity.
-/
lemma IsPosLeadRealRooted.card_roots_eq_natDegree {f : ℝ[X]} (hf : f.IsPosLeadRealRooted) :
    f.roots.card = f.natDegree := hf.splits.natDegree_eq_card_roots.symm

/-- A strictly positive constant polynomial is positive-leading real-rooted. -/
lemma isPosLeadRealRooted_C_of_pos {c : ℝ} (hc : 0 < c) : (C c).IsPosLeadRealRooted :=
  ⟨Splits.C c, by simpa using hc⟩

/-- The constant polynomial `1` is positive-leading real-rooted. -/
lemma isPosLeadRealRooted_one : (1 : ℝ[X]).IsPosLeadRealRooted := ⟨Splits.one, by simp⟩

/-- The indeterminate `X` is positive-leading real-rooted. -/
lemma isPosLeadRealRooted_X : (X : ℝ[X]).IsPosLeadRealRooted := ⟨Splits.X, by simp⟩

/-- Every linear factor `X - C r` is positive-leading real-rooted. -/
lemma isPosLeadRealRooted_X_sub_C (r : ℝ) : (X - C r).IsPosLeadRealRooted :=
  ⟨Splits.X_sub_C r, by simp [Monic.leadingCoeff (monic_X_sub_C r)]⟩

/-- Every linear factor `X + C r` is positive-leading real-rooted. -/
lemma isPosLeadRealRooted_X_add_C (r : ℝ) : (X + C r).IsPosLeadRealRooted :=
  ⟨Splits.X_add_C r, by simp [Monic.leadingCoeff (monic_X_add_C r)]⟩

/-- Products of positive-leading real-rooted polynomials are positive-leading real-rooted. -/
lemma isPosLeadRealRooted_mul {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted) : (f * g).IsPosLeadRealRooted :=
  ⟨hf.splits.mul hg.splits, by rw [leadingCoeff_mul]; exact mul_pos hf.2 hg.2⟩

/-- Scaling by a positive constant preserves positive-leading real-rootedness. -/
lemma isPosLeadRealRooted_C_mul {c : ℝ} (hc : 0 < c) {f : ℝ[X]} (hf : f.IsPosLeadRealRooted) :
    (C c * f).IsPosLeadRealRooted := isPosLeadRealRooted_mul (isPosLeadRealRooted_C_of_pos hc) hf

/-- Any divisor with positive leading coefficient of a positive-leading real-rooted polynomial is
positive-leading real-rooted. -/
lemma isPosLeadRealRooted_of_dvd {f g : ℝ[X]} (hg : g.IsPosLeadRealRooted) (hfg : f ∣ g)
    (hf : 0 < f.leadingCoeff) : f.IsPosLeadRealRooted := ⟨hg.splits.of_dvd hg.ne_zero hfg, hf⟩

/-- A real polynomial `f` is nonpositive real-rooted if it splits over `ℝ`, has a strictly
positive leading coefficient, and all of its roots are nonpositive. -/
def IsNonposRealRooted (f : ℝ[X]) : Prop := f.IsPosLeadRealRooted ∧ ∀ r ∈ f.roots, r ≤ 0

lemma isNonposRealRooted_def (f : ℝ[X]) :
    f.IsNonposRealRooted = (f.IsPosLeadRealRooted ∧ ∀ r ∈ f.roots, r ≤ 0) := rfl

@[simp, grind =] lemma isNonposRealRooted_iff (f : ℝ[X]) :
    f.IsNonposRealRooted ↔ f.IsPosLeadRealRooted ∧ ∀ r ∈ f.roots, r ≤ 0 := Iff.rfl

/-- Every nonpositive real-rooted polynomial is positive-leading real-rooted. -/
lemma IsNonposRealRooted.isPosLeadRealRooted {f : ℝ[X]} (hf : f.IsNonposRealRooted) :
    f.IsPosLeadRealRooted := hf.1

/-- Every nonpositive real-rooted polynomial splits over `ℝ`. -/
lemma IsNonposRealRooted.splits {f : ℝ[X]} (hf : f.IsNonposRealRooted) : f.Splits := hf.1.splits

/-- Every nonpositive real-rooted polynomial has positive leading coefficient. -/
lemma IsNonposRealRooted.leadingCoeff_pos {f : ℝ[X]} (hf : f.IsNonposRealRooted) :
    0 < f.leadingCoeff := hf.1.leadingCoeff_pos

/-- Every nonpositive real-rooted polynomial is nonzero. -/
lemma IsNonposRealRooted.ne_zero {f : ℝ[X]} (hf : f.IsNonposRealRooted) : f ≠ 0 := hf.1.ne_zero

/-- Every real root of a nonpositive real-rooted polynomial is nonpositive. -/
lemma IsNonposRealRooted.root_le_zero {f : ℝ[X]} (hf : f.IsNonposRealRooted) {r : ℝ}
    (hr : r ∈ f.roots) : r ≤ 0 := hf.2 r hr

/-- A strictly positive constant polynomial is nonpositive real-rooted. -/
lemma isNonposRealRooted_C_of_pos {c : ℝ} (hc : 0 < c) : (C c).IsNonposRealRooted :=
  ⟨isPosLeadRealRooted_C_of_pos hc, by simp⟩

/-- Products of nonpositive real-rooted polynomials are nonpositive real-rooted. -/
lemma isNonposRealRooted_mul {f g : ℝ[X]}
    (hf : f.IsNonposRealRooted) (hg : g.IsNonposRealRooted) : (f * g).IsNonposRealRooted := by
  refine ⟨isPosLeadRealRooted_mul hf.1 hg.1, fun r hr ↦ ?_⟩
  rw [roots_mul (mul_ne_zero hf.ne_zero hg.ne_zero), Multiset.mem_add] at hr
  exact hr.elim hf.root_le_zero hg.root_le_zero

/-- Multiplying a nonpositive real-rooted polynomial by `X` preserves nonpositive real-rootedness.
-/
lemma isNonposRealRooted_X_mul {f : ℝ[X]} (hf : f.IsNonposRealRooted) :
    (X * f).IsNonposRealRooted :=
  isNonposRealRooted_mul
    ⟨isPosLeadRealRooted_X, fun r hr ↦ by simp [roots_X] at hr; linarith⟩ hf

/-- Every linear polynomial `X + C c` with `0 ≤ c` is nonpositive real-rooted. -/
lemma isNonposRealRooted_X_add_C_of_nonneg {c : ℝ} (hc : 0 ≤ c) :
    (X + C c).IsNonposRealRooted := by
  refine ⟨isPosLeadRealRooted_X_add_C c, fun r hr ↦ ?_⟩
  rw [show X + C c = X - C (-c) by simp [sub_eq_add_neg], roots_X_sub_C,
    Multiset.mem_singleton] at hr; linarith

/-- Sums of polynomials with nonnegative coefficients have nonnegative coefficients. -/
lemma coeff_add_nonneg {f g : ℝ[X]} (hf : ∀ k, 0 ≤ f.coeff k) (hg : ∀ k, 0 ≤ g.coeff k)
    (k : ℕ) : 0 ≤ (f + g).coeff k := by rw [coeff_add]; exact add_nonneg (hf k) (hg k)

/-- Multiplying a nonnegative-coefficient polynomial by `X` preserves nonnegative coefficients. -/
lemma coeff_X_mul_nonneg {f : ℝ[X]} (hf : ∀ k, 0 ≤ f.coeff k) (k : ℕ) :
    0 ≤ (X * f).coeff k := by cases k with | zero => simp | succ k => rw [coeff_X_mul]; exact hf k

/-- A nonzero polynomial with nonnegative coefficients has strictly positive leading coefficient. -/
lemma leadingCoeff_pos_of_coeff_nonneg {f : ℝ[X]} (hf0 : f ≠ 0) (hf : ∀ k, 0 ≤ f.coeff k) :
    0 < f.leadingCoeff := lt_of_le_of_ne (hf f.natDegree) (Ne.symm (leadingCoeff_ne_zero.mpr hf0))

/-- The sum of two nonnegative-coefficient polynomials is nonzero if either summand is nonzero. -/
lemma add_ne_zero_of_coeff_nonneg_of_ne_zero {f g : ℝ[X]}
    (hf : ∀ k, 0 ≤ f.coeff k) (hg : ∀ k, 0 ≤ g.coeff k) (h0 : f ≠ 0 ∨ g ≠ 0) :
    f + g ≠ 0 := by
  have aux : ∀ p q : ℝ[X],
      (∀ k, 0 ≤ p.coeff k) → (∀ k, 0 ≤ q.coeff k) → p ≠ 0 → p + q ≠ 0 :=
    fun p q hp hq hp0 hsum ↦ by
      have hpos : 0 < p.coeff p.natDegree := leadingCoeff_pos_of_coeff_nonneg hp0 hp
      have := congrArg (fun r : ℝ[X] ↦ r.coeff p.natDegree) hsum
      simp only [coeff_add, coeff_zero] at this; linarith [hq p.natDegree]
  exact h0.elim (aux f g hf hg) fun hg0 ↦ by rw [add_comm]; exact aux g f hg hf hg0

/-- The sum of two nonnegative-coefficient polynomials has positive leading coefficient if either
is nonzero. -/
lemma leadingCoeff_add_pos_of_coeff_nonneg {f g : ℝ[X]}
    (hf : ∀ k, 0 ≤ f.coeff k) (hg : ∀ k, 0 ≤ g.coeff k) (h0 : f ≠ 0 ∨ g ≠ 0) :
    0 < (f + g).leadingCoeff :=
  leadingCoeff_pos_of_coeff_nonneg (add_ne_zero_of_coeff_nonneg_of_ne_zero hf hg h0)
    (coeff_add_nonneg hf hg)

/-- A nonzero polynomial with nonnegative coefficients is strictly positive on `(0, ∞)`. -/
lemma eval_pos_of_coeff_nonneg {f : ℝ[X]} (hf0 : f ≠ 0) (hf : ∀ k, 0 ≤ f.coeff k)
    {x : ℝ} (hx : 0 < x) : 0 < f.eval x := by
  rw [eval_eq_sum_range]
  have hterm : 0 < f.coeff f.natDegree * x ^ f.natDegree :=
    mul_pos (leadingCoeff_pos_of_coeff_nonneg hf0 hf) (pow_pos hx _)
  have hle := Finset.single_le_sum (fun i _ ↦ mul_nonneg (hf i) (pow_nonneg hx.le i))
    (Finset.mem_range.mpr (Nat.lt_succ_self f.natDegree))
  linarith

/-- A positive-leading real-rooted polynomial with nonnegative coefficients has only nonpositive
roots. -/
lemma IsPosLeadRealRooted.isNonposRealRooted_of_coeff_nonneg {f : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hcoeff : ∀ k, 0 ≤ f.coeff k) : f.IsNonposRealRooted := by
  refine ⟨hf, fun r hr ↦ ?_⟩; by_contra hpos; push Not at hpos
  linarith [((mem_roots hf.ne_zero).mp hr).eq_zero, eval_pos_of_coeff_nonneg hf.ne_zero hcoeff hpos]

/-- Non-vacuity witness: `X + 1` is nonpositive real-rooted. -/
theorem isNonposRealRooted_X_add_one : (X + 1 : ℝ[X]).IsNonposRealRooted := by
  simpa using isNonposRealRooted_X_add_C_of_nonneg (c := 1) zero_le_one

/-- Witness: `X - 1` is positive-leading real-rooted. -/
theorem isPosLeadRealRooted_X_sub_one : (X - 1 : ℝ[X]).IsPosLeadRealRooted := by
  simpa using isPosLeadRealRooted_X_sub_C (1 : ℝ)

/-- Non-tautology witness: `X - 1` is not nonpositive real-rooted. -/
theorem not_isNonposRealRooted_X_sub_one : ¬ (X - 1 : ℝ[X]).IsNonposRealRooted := fun h ↦ by
  have hr : (1 : ℝ) ∈ (X - 1 : ℝ[X]).roots := by
    rw [show (X - 1 : ℝ[X]) = X - C 1 by simp, roots_X_sub_C]; exact Multiset.mem_singleton_self 1
  linarith [h.root_le_zero hr]

/-- Non-tautology witness: `X ^ 2 + 1` is not positive-leading real-rooted. -/
theorem not_isPosLeadRealRooted_X_sq_add_one :
    ¬ (X ^ 2 + 1 : ℝ[X]).IsPosLeadRealRooted := fun h ↦ by
  have hne : (X ^ 2 + 1 : ℝ[X]) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : ℝ[X] ↦ p.eval 0) h0; simp at this
  have hdeg : (X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hempty : (X ^ 2 + 1 : ℝ[X]).roots = 0 := Multiset.eq_zero_iff_forall_notMem.mpr
    fun r hr ↦ by have hev := (mem_roots hne).mp hr; simp at hev; nlinarith [sq_nonneg r]
  have hcard := h.card_roots_eq_natDegree; rw [hempty, hdeg] at hcard; simp at hcard

end RealRooted

/-! ### Sorted root vectors and Brändén interlacing -/

section SortedRootsAndInterlacing

/-- The real roots of `f` sorted in nonincreasing (descending) order, counted with
multiplicity. -/
noncomputable def sortedRootsDesc (f : ℝ[X]) : List ℝ := f.roots.sort (· ≥ ·)

lemma sortedRootsDesc_def (f : ℝ[X]) : f.sortedRootsDesc = f.roots.sort (· ≥ ·) := rfl

@[simp] lemma sortedRootsDesc_zero : (0 : ℝ[X]).sortedRootsDesc = [] := by simp [sortedRootsDesc]

@[simp] lemma sortedRootsDesc_C (c : ℝ) : (C c).sortedRootsDesc = [] := by simp [sortedRootsDesc]

@[simp] lemma sortedRootsDesc_X_sub_C (r : ℝ) : (X - C r).sortedRootsDesc = [r] := by
  simp [sortedRootsDesc, roots_X_sub_C]

@[simp] lemma sortedRootsDesc_X_add_C (r : ℝ) : (X + C r).sortedRootsDesc = [-r] := by
  rw [show X + C r = X - C (-r) by simp [sub_eq_add_neg], sortedRootsDesc_X_sub_C]

@[simp] lemma sortedRootsDesc_C_mul {c : ℝ} (hc : c ≠ 0) (f : ℝ[X]) :
    (C c * f).sortedRootsDesc = f.sortedRootsDesc := by simp [sortedRootsDesc, roots_C_mul f hc]

@[simp, grind =] lemma length_sortedRootsDesc (f : ℝ[X]) :
    f.sortedRootsDesc.length = f.roots.card := Multiset.length_sort _

/-- For a splitting polynomial, `sortedRootsDesc` has length equal to `natDegree`. -/
lemma length_sortedRootsDesc_of_splits {f : ℝ[X]} (hf : f.Splits) :
    f.sortedRootsDesc.length = f.natDegree := by
  rw [length_sortedRootsDesc, hf.natDegree_eq_card_roots]

/-- Converting `sortedRootsDesc` back to a `Multiset` recovers `f.roots`. -/
lemma coe_sortedRootsDesc (f : ℝ[X]) : (f.sortedRootsDesc : Multiset ℝ) = f.roots :=
  Multiset.sort_eq f.roots (· ≥ ·)

@[simp, grind =] lemma mem_sortedRootsDesc {f : ℝ[X]} {r : ℝ} :
    r ∈ f.sortedRootsDesc ↔ r ∈ f.roots := Multiset.mem_sort _

@[simp, grind =] lemma count_sortedRootsDesc (f : ℝ[X]) (r : ℝ) :
    f.sortedRootsDesc.count r = f.roots.count r := by
  rw [← Multiset.coe_count, coe_sortedRootsDesc]

/-- The list `sortedRootsDesc` is pairwise nonincreasing (`· ≥ ·`). -/
lemma pairwise_ge_sortedRootsDesc (f : ℝ[X]) : f.sortedRootsDesc.Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort f.roots (· ≥ ·)

/-- Indexing `sortedRootsDesc` is antitone. -/
lemma sortedRootsDesc_antitone {f : ℝ[X]} {i j : ℕ}
    (hi : i < f.sortedRootsDesc.length) (hj : j < f.sortedRootsDesc.length) (hij : i ≤ j) :
    f.sortedRootsDesc[j] ≤ f.sortedRootsDesc[i] :=
  (eq_or_lt_of_le hij).elim (fun h ↦ by subst h; exact le_rfl)
    (List.pairwise_iff_getElem.mp (pairwise_ge_sortedRootsDesc f) i j hi hj)

lemma nodup_sortedRootsDesc_iff (f : ℝ[X]) : f.sortedRootsDesc.Nodup ↔ f.roots.Nodup := by
  rw [← Multiset.coe_nodup, coe_sortedRootsDesc]

/-- When `f` has simple roots, `sortedRootsDesc` is strictly decreasing. -/
lemma sortedRootsDesc_strictAnti_of_nodup {f : ℝ[X]} (hnd : f.roots.Nodup) {i j : ℕ}
    (hi : i < f.sortedRootsDesc.length) (hj : j < f.sortedRootsDesc.length) (hij : i < j) :
    f.sortedRootsDesc[j] < f.sortedRootsDesc[i] := by
  refine lt_of_le_of_ne (sortedRootsDesc_antitone hi hj hij.le) fun heq ↦ ?_
  have := (List.Nodup.getElem_inj_iff ((nodup_sortedRootsDesc_iff f).mpr hnd)).mp heq.symm; omega

/-- Factored evaluation formula over `sortedRootsDesc` for a splitting polynomial. -/
lemma eval_eq_leadingCoeff_mul_prod_sortedRootsDesc {f : ℝ[X]} (hf : f.Splits) (x : ℝ) :
    f.eval x = f.leadingCoeff * (f.sortedRootsDesc.map fun r ↦ x - r).prod := by
  rw [hf.eval_eq_prod_roots x, ← coe_sortedRootsDesc f]
  simp [Multiset.map_coe, Multiset.prod_coe]

/-- Two real polynomials `f` and `g` have interlacing roots (`f.HasInterlacingRoots g`) if their
descending root lists `a = f.sortedRootsDesc` (length `m`) and `b = g.sortedRootsDesc`
(length `n`) satisfy `n = m ∨ n = m + 1` and `⋯ ≤ a[1] ≤ b[1] ≤ a[0] ≤ b[0]`. -/
def HasInterlacingRoots (f g : ℝ[X]) : Prop :=
  let a := f.sortedRootsDesc
  let b := g.sortedRootsDesc
  (b.length = a.length ∨ b.length = a.length + 1) ∧
    (∀ (i : ℕ) (hi : i < a.length) (hi' : i < b.length), a[i] ≤ b[i]) ∧
    (∀ (i : ℕ) (hi : i < a.length) (hi' : i + 1 < b.length), b[i + 1] ≤ a[i])

lemma hasInterlacingRoots_def (f g : ℝ[X]) :
    f.HasInterlacingRoots g =
      ((g.sortedRootsDesc.length = f.sortedRootsDesc.length ∨
          g.sortedRootsDesc.length = f.sortedRootsDesc.length + 1) ∧
        (∀ (i : ℕ) (hi : i < f.sortedRootsDesc.length) (hi' : i < g.sortedRootsDesc.length),
          f.sortedRootsDesc[i] ≤ g.sortedRootsDesc[i]) ∧
        (∀ (i : ℕ) (hi : i < f.sortedRootsDesc.length) (hi' : i + 1 < g.sortedRootsDesc.length),
          g.sortedRootsDesc[i + 1] ≤ f.sortedRootsDesc[i])) := rfl

@[simp, grind =] lemma hasInterlacingRoots_iff (f g : ℝ[X]) :
    f.HasInterlacingRoots g ↔
      (g.sortedRootsDesc.length = f.sortedRootsDesc.length ∨
        g.sortedRootsDesc.length = f.sortedRootsDesc.length + 1) ∧
      (∀ (i : ℕ) (hi : i < f.sortedRootsDesc.length) (hi' : i < g.sortedRootsDesc.length),
        f.sortedRootsDesc[i] ≤ g.sortedRootsDesc[i]) ∧
      (∀ (i : ℕ) (hi : i < f.sortedRootsDesc.length) (hi' : i + 1 < g.sortedRootsDesc.length),
        g.sortedRootsDesc[i + 1] ≤ f.sortedRootsDesc[i]) := Iff.rfl

private lemma card_fin_filter_lt {L k : ℕ} (hk : k ≤ L) :
    (Finset.univ.filter fun j : Fin L ↦ j.val < k).card = k := by
  rw [← Finset.card_image_of_injective _ Fin.val_injective, show (Finset.univ.filter
      fun j : Fin L ↦ j.val < k).image Fin.val = Finset.range k by
    ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨_, hj, h⟩ ↦ h ▸ hj, fun hm ↦ ⟨⟨m, by omega⟩, hm, rfl⟩⟩,
    Finset.card_range]

private lemma card_filter_roots_eq_finset_card (f : ℝ[X]) (p : ℝ → Prop) [DecidablePred p] :
    (f.roots.filter p).card = (Finset.univ.filter fun j : Fin f.sortedRootsDesc.length ↦
      p f.sortedRootsDesc[j.val]).card := by
  set S : Finset (Fin f.sortedRootsDesc.length) :=
    Finset.univ.filter fun j ↦ p f.sortedRootsDesc[j.val]
  rw [show (f.roots.filter p).card = (f.sortedRootsDesc.filter fun x ↦ decide (p x)).length by
      rw [← coe_sortedRootsDesc f, Multiset.filter_coe, Multiset.coe_card]]
  have hmap : f.sortedRootsDesc = (List.finRange f.sortedRootsDesc.length).map
      fun j ↦ f.sortedRootsDesc[j.val] := List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  conv_lhs => rw [hmap, List.filter_map, List.length_map]
  rw [← Finset.length_toList S]
  exact ((List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (Finset.nodup_toList S)).mpr fun j ↦ by simp [S]).length_eq

private lemma le_sortedRootsDesc_iff_lt_card_filter (f : ℝ[X]) (t : ℝ) {i : ℕ}
    (hi : i < f.sortedRootsDesc.length) :
    t ≤ f.sortedRootsDesc[i] ↔ i < (f.roots.filter fun x ↦ t ≤ x).card := by
  rw [card_filter_roots_eq_finset_card]
  set S := Finset.univ.filter
    fun j : Fin f.sortedRootsDesc.length ↦ t ≤ f.sortedRootsDesc[j.val]
  refine ⟨fun hti ↦ ?_, fun hilt ↦ ?_⟩
  · have hsub : (Finset.univ.filter
        fun j : Fin f.sortedRootsDesc.length ↦ j.val < i + 1) ⊆ S := fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hj ⊢
      exact hti.trans (sortedRootsDesc_antitone j.isLt hi (by omega))
    have := Finset.card_le_card hsub; rw [card_fin_filter_lt (by omega)] at this; omega
  · by_contra hnot; push Not at hnot
    have hsub : S ⊆ Finset.univ.filter fun j : Fin f.sortedRootsDesc.length ↦ j.val < i :=
      fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hj ⊢
        by_contra hge; push Not at hge; linarith [sortedRootsDesc_antitone hi j.isLt hge]
    have := Finset.card_le_card hsub; rw [card_fin_filter_lt hi.le] at this; omega

/-- Counting characterization of `HasInterlacingRoots`: given
`g.roots.card ∈ {f.roots.card, f.roots.card + 1}`, `f` and `g` have interlacing roots iff for
every `t ∈ ℝ`, the count of roots of `g` that are `≥ t` equals that for `f` or plus `1`. -/
theorem hasInterlacingRoots_iff_count_ge (f g : ℝ[X]) :
    f.HasInterlacingRoots g ↔
      (g.roots.card = f.roots.card ∨ g.roots.card = f.roots.card + 1) ∧
      ∀ t : ℝ,
        (f.roots.filter fun x ↦ t ≤ x).card ≤ (g.roots.filter fun x ↦ t ≤ x).card ∧
        (g.roots.filter fun x ↦ t ≤ x).card ≤
          (f.roots.filter fun x ↦ t ≤ x).card + 1 := by
  rw [hasInterlacingRoots_iff]
  refine ⟨fun ⟨hlen, h1, h2⟩ ↦ ?_, fun ⟨hlen, hcnt⟩ ↦ ?_⟩
  · rw [length_sortedRootsDesc, length_sortedRootsDesc] at hlen
    refine ⟨hlen, fun t ↦ ⟨?_, ?_⟩⟩
    · set cf := (f.roots.filter fun x ↦ t ≤ x).card; by_cases hcf : cf = 0; · omega
      have := Multiset.card_le_card (Multiset.filter_le (fun x ↦ t ≤ x) f.roots)
      have hi : cf - 1 < f.sortedRootsDesc.length := by rw [length_sortedRootsDesc]; omega
      have hi' : cf - 1 < g.sortedRootsDesc.length := by rw [length_sortedRootsDesc]; omega
      have := (le_sortedRootsDesc_iff_lt_card_filter g t hi').mp
        (((le_sortedRootsDesc_iff_lt_card_filter f t hi).mpr (by omega)).trans (h1 _ hi hi'))
      omega
    · set cg := (g.roots.filter fun x ↦ t ≤ x).card; by_cases hcg : cg ≤ 1; · omega
      have := Multiset.card_le_card (Multiset.filter_le (fun x ↦ t ≤ x) g.roots)
      have hi : cg - 2 < f.sortedRootsDesc.length := by rw [length_sortedRootsDesc]; omega
      have hi' : (cg - 2) + 1 < g.sortedRootsDesc.length := by rw [length_sortedRootsDesc]; omega
      have := (le_sortedRootsDesc_iff_lt_card_filter f t hi).mp
        (((le_sortedRootsDesc_iff_lt_card_filter g t hi').mpr (by omega)).trans (h2 _ hi hi'))
      omega
  · refine ⟨by rwa [length_sortedRootsDesc, length_sortedRootsDesc],
      fun i hi hi' ↦ (le_sortedRootsDesc_iff_lt_card_filter g f.sortedRootsDesc[i] hi').mpr
        (by have := (le_sortedRootsDesc_iff_lt_card_filter f f.sortedRootsDesc[i] hi).mp le_rfl
            have := (hcnt f.sortedRootsDesc[i]).1; omega),
      fun i hi hi' ↦ (le_sortedRootsDesc_iff_lt_card_filter f g.sortedRootsDesc[i + 1] hi).mpr
        (by have := (le_sortedRootsDesc_iff_lt_card_filter g g.sortedRootsDesc[i + 1] hi').mp le_rfl
            have := (hcnt g.sortedRootsDesc[i + 1]).2; omega)⟩

/-- Every polynomial has interlacing roots with itself. -/
lemma hasInterlacingRoots_self (f : ℝ[X]) : f.HasInterlacingRoots f :=
  (hasInterlacingRoots_iff_count_ge f f).mpr ⟨Or.inl rfl, fun _ ↦ ⟨le_rfl, Nat.le_succ _⟩⟩

/-- Scaling the left argument by a nonzero constant preserves `HasInterlacingRoots`. -/
lemma hasInterlacingRoots_C_mul_left {c : ℝ} (hc : c ≠ 0) (f g : ℝ[X]) :
    (C c * f).HasInterlacingRoots g ↔ f.HasInterlacingRoots g := by
  simp [hasInterlacingRoots_iff, sortedRootsDesc_C_mul hc]

/-- Scaling the right argument by a nonzero constant preserves `HasInterlacingRoots`. -/
lemma hasInterlacingRoots_C_mul_right {c : ℝ} (hc : c ≠ 0) (f g : ℝ[X]) :
    f.HasInterlacingRoots (C c * g) ↔ f.HasInterlacingRoots g := by
  simp [hasInterlacingRoots_iff, sortedRootsDesc_C_mul hc]

/-- Multiplying or cancelling a common nonzero factor preserves `HasInterlacingRoots`. -/
theorem hasInterlacingRoots_mul_iff {d f g : ℝ[X]} (hd : d ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0) :
    (d * f).HasInterlacingRoots (d * g) ↔ f.HasInterlacingRoots g := by
  rw [hasInterlacingRoots_iff_count_ge, hasInterlacingRoots_iff_count_ge,
    roots_mul (mul_ne_zero hd hf), roots_mul (mul_ne_zero hd hg)]
  simp only [Multiset.card_add, Multiset.filter_add]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, fun t ↦ by have := h2 t; omega⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by omega, fun t ↦ by have := h2 t; omega⟩⟩

/-- Interlacing splitting polynomials satisfy `deg g = deg f` or `deg g = deg f + 1`. -/
lemma HasInterlacingRoots.natDegree_eq_or_succ {f g : ℝ[X]} (hf : f.Splits) (hg : g.Splits)
    (h : f.HasInterlacingRoots g) :
    g.natDegree = f.natDegree ∨ g.natDegree = f.natDegree + 1 := by
  have h1 := h.1
  rwa [length_sortedRootsDesc_of_splits hf, length_sortedRootsDesc_of_splits hg] at h1

private lemma not_common_root_of_isCoprime {f g : ℝ[X]} (hcop : IsCoprime f g) (r : ℝ)
    (hf : f.eval r = 0) (hg : g.eval r = 0) : False := by
  rcases hcop with ⟨u, v, huv⟩
  have h1 := congrArg (fun p : ℝ[X] ↦ p.eval r) huv; simp [hf, hg] at h1

/-- In a coprime interlacing pair `f, g`, the left polynomial `f` has simple roots. -/
lemma HasInterlacingRoots.nodup_left_of_isCoprime {f g : ℝ[X]}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hcop : IsCoprime f g) (h : f.HasInterlacingRoots g) :
    f.roots.Nodup := by
  rw [← nodup_sortedRootsDesc_iff]
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij heq ↦ ?_
  have hlen := h.1; have hi' : i + 1 < g.sortedRootsDesc.length := by omega
  have hr_eq : g.sortedRootsDesc[i + 1] = f.sortedRootsDesc[i] := le_antisymm (h.2.2 i hi hi')
    (heq ▸ (sortedRootsDesc_antitone (by omega) hj (by omega)).trans
      (h.2.1 (i + 1) (by omega) hi'))
  exact not_common_root_of_isCoprime hcop f.sortedRootsDesc[i]
    ((mem_roots hf0).mp (mem_sortedRootsDesc.mp (List.getElem_mem hi)))
    ((mem_roots hg0).mp (mem_sortedRootsDesc.mp (hr_eq ▸ List.getElem_mem hi')))

/-- In a coprime interlacing pair `f, g`, the right polynomial `g` has simple roots. -/
lemma HasInterlacingRoots.nodup_right_of_isCoprime {f g : ℝ[X]}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hcop : IsCoprime f g) (h : f.HasInterlacingRoots g) :
    g.roots.Nodup := by
  rw [← nodup_sortedRootsDesc_iff]
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij heq ↦ ?_
  have hlen := h.1; have hi_f : i < f.sortedRootsDesc.length := by omega
  have hi1_g : i + 1 < g.sortedRootsDesc.length := by omega
  have hr_eq : f.sortedRootsDesc[i] = g.sortedRootsDesc[i] := le_antisymm (h.2.1 i hi_f hi)
    (heq ▸ (sortedRootsDesc_antitone hi1_g hj (by omega)).trans (h.2.2 i hi_f hi1_g))
  exact not_common_root_of_isCoprime hcop g.sortedRootsDesc[i]
    ((mem_roots hf0).mp (mem_sortedRootsDesc.mp (hr_eq ▸ List.getElem_mem hi_f)))
    ((mem_roots hg0).mp (mem_sortedRootsDesc.mp (List.getElem_mem hi)))

/-- Coprime interlacing polynomials satisfy strict root inequalities. -/
lemma HasInterlacingRoots.strict_lt_of_isCoprime {f g : ℝ[X]}
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hcop : IsCoprime f g) (h : f.HasInterlacingRoots g) :
    (∀ (i : ℕ) (hi : i < f.sortedRootsDesc.length) (hi' : i < g.sortedRootsDesc.length),
      f.sortedRootsDesc[i] < g.sortedRootsDesc[i]) ∧
    (∀ (i : ℕ) (hi : i < f.sortedRootsDesc.length) (hi' : i + 1 < g.sortedRootsDesc.length),
      g.sortedRootsDesc[i + 1] < f.sortedRootsDesc[i]) :=
  ⟨fun i hi hi' ↦ lt_of_le_of_ne (h.2.1 i hi hi') fun heq ↦
    not_common_root_of_isCoprime hcop f.sortedRootsDesc[i]
      ((mem_roots hf0).mp (mem_sortedRootsDesc.mp (List.getElem_mem hi)))
      ((mem_roots hg0).mp (mem_sortedRootsDesc.mp (heq ▸ List.getElem_mem hi'))),
   fun i hi hi' ↦ lt_of_le_of_ne (h.2.2 i hi hi') fun heq ↦
    not_common_root_of_isCoprime hcop g.sortedRootsDesc[i + 1]
      ((mem_roots hf0).mp (mem_sortedRootsDesc.mp (heq ▸ List.getElem_mem hi)))
      ((mem_roots hg0).mp (mem_sortedRootsDesc.mp (List.getElem_mem hi')))⟩

/-- Brändén's interlacing relation `f ≪ g` on `ℝ[X]`: either one of `f, g` is zero (with the
other zero or positive-leading real-rooted), or both are positive-leading real-rooted and
satisfy `f.HasInterlacingRoots g`. -/
def BrandenInterlaces (f g : ℝ[X]) : Prop :=
  (f = 0 ∧ (g = 0 ∨ g.IsPosLeadRealRooted)) ∨
    (g = 0 ∧ f.IsPosLeadRealRooted) ∨
    (f.IsPosLeadRealRooted ∧ g.IsPosLeadRealRooted ∧ f.HasInterlacingRoots g)

lemma brandenInterlaces_def (f g : ℝ[X]) :
    f.BrandenInterlaces g =
      ((f = 0 ∧ (g = 0 ∨ g.IsPosLeadRealRooted)) ∨
        (g = 0 ∧ f.IsPosLeadRealRooted) ∨
        (f.IsPosLeadRealRooted ∧ g.IsPosLeadRealRooted ∧ f.HasInterlacingRoots g)) := rfl

@[simp, grind =] lemma brandenInterlaces_iff (f g : ℝ[X]) :
    f.BrandenInterlaces g ↔
      (f = 0 ∧ (g = 0 ∨ g.IsPosLeadRealRooted)) ∨
        (g = 0 ∧ f.IsPosLeadRealRooted) ∨
        (f.IsPosLeadRealRooted ∧ g.IsPosLeadRealRooted ∧ f.HasInterlacingRoots g) := Iff.rfl

/-- By convention, `0 ≪ 0`. -/
lemma brandenInterlaces_zero_zero : (0 : ℝ[X]).BrandenInterlaces 0 := Or.inl ⟨rfl, Or.inl rfl⟩

/-- By convention, `0 ≪ g` for every positive-leading real-rooted `g`. -/
lemma brandenInterlaces_zero_left {g : ℝ[X]} (hg : g.IsPosLeadRealRooted) :
    (0 : ℝ[X]).BrandenInterlaces g := Or.inl ⟨rfl, Or.inr hg⟩

/-- By convention, `f ≪ 0` for every positive-leading real-rooted `f`. -/
lemma brandenInterlaces_zero_right {f : ℝ[X]} (hf : f.IsPosLeadRealRooted) :
    f.BrandenInterlaces 0 := Or.inr (Or.inl ⟨rfl, hf⟩)

/-- Every positive-leading real-rooted polynomial interlaces itself. -/
lemma brandenInterlaces_self {f : ℝ[X]} (hf : f.IsPosLeadRealRooted) :
    f.BrandenInterlaces f := Or.inr (Or.inr ⟨hf, hf, hasInterlacingRoots_self f⟩)

/-- Constructs `BrandenInterlaces` from `IsPosLeadRealRooted` and `HasInterlacingRoots`. -/
lemma brandenInterlaces_of_hasInterlacingRoots {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
    (h : f.HasInterlacingRoots g) : f.BrandenInterlaces g := Or.inr (Or.inr ⟨hf, hg, h⟩)

/-- Nonzero polynomials satisfying `f ≪ g` satisfy `f.HasInterlacingRoots g`. -/
lemma BrandenInterlaces.hasInterlacingRoots {f g : ℝ[X]}
    (h : f.BrandenInterlaces g) (hf0 : f ≠ 0) (hg0 : g ≠ 0) : f.HasInterlacingRoots g := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, hfg⟩ <;> [exact (hf0 rfl).elim;
    exact (hg0 rfl).elim; exact hfg]

/-- Positive scalar multiplication on the left preserves `BrandenInterlaces`. -/
lemma BrandenInterlaces.mul_C_left {f g : ℝ[X]} (h : f.BrandenInterlaces g)
    {c : ℝ} (hc : 0 < c) : (C c * f).BrandenInterlaces g := by
  rcases h with ⟨rfl, hg⟩ | ⟨rfl, hf⟩ | ⟨hf, hg, hfg⟩
  · exact Or.inl ⟨by simp, hg⟩
  · exact Or.inr (Or.inl ⟨rfl, isPosLeadRealRooted_C_mul hc hf⟩)
  · exact Or.inr (Or.inr ⟨isPosLeadRealRooted_C_mul hc hf, hg,
      (hasInterlacingRoots_C_mul_left hc.ne' f g).mpr hfg⟩)

/-- Positive scalar multiplication on the right preserves `BrandenInterlaces`. -/
lemma BrandenInterlaces.mul_C_right {f g : ℝ[X]} (h : f.BrandenInterlaces g)
    {c : ℝ} (hc : 0 < c) : f.BrandenInterlaces (C c * g) := by
  rcases h with ⟨rfl, rfl | hg⟩ | ⟨rfl, hf⟩ | ⟨hf, hg, hfg⟩
  · exact Or.inl ⟨rfl, Or.inl (by simp)⟩
  · exact Or.inl ⟨rfl, Or.inr (isPosLeadRealRooted_C_mul hc hg)⟩
  · exact Or.inr (Or.inl ⟨by simp, hf⟩)
  · exact Or.inr (Or.inr ⟨hf, isPosLeadRealRooted_C_mul hc hg,
      (hasInterlacingRoots_C_mul_right hc.ne' f g).mpr hfg⟩)

/-- Multiplying both sides by a common positive-leading real-rooted factor preserves `≪`. -/
lemma BrandenInterlaces.mul_common_left {d f g : ℝ[X]}
    (hd : d.IsPosLeadRealRooted) (h : f.BrandenInterlaces g) :
    (d * f).BrandenInterlaces (d * g) := by
  rcases h with ⟨rfl, rfl | hg⟩ | ⟨rfl, hf⟩ | ⟨hf, hg, hfg⟩
  · exact Or.inl ⟨by simp, Or.inl (by simp)⟩
  · exact Or.inl ⟨by simp, Or.inr (isPosLeadRealRooted_mul hd hg)⟩
  · exact Or.inr (Or.inl ⟨by simp, isPosLeadRealRooted_mul hd hf⟩)
  · exact Or.inr (Or.inr ⟨isPosLeadRealRooted_mul hd hf, isPosLeadRealRooted_mul hd hg,
      (hasInterlacingRoots_mul_iff hd.ne_zero hf.ne_zero hg.ne_zero).mpr hfg⟩)

/-- Multiplying or cancelling a common positive-leading real-rooted factor preserves
`BrandenInterlaces`. -/
theorem brandenInterlaces_mul_iff_of_isPosLeadRealRooted {d f g : ℝ[X]}
    (hd : d.IsPosLeadRealRooted) : (d * f).BrandenInterlaces (d * g) ↔ f.BrandenInterlaces g := by
  refine ⟨fun h ↦ ?_, BrandenInterlaces.mul_common_left hd⟩
  have cancel_pos : ∀ {p : ℝ[X]}, (d * p).IsPosLeadRealRooted → p.IsPosLeadRealRooted :=
    fun hdp ↦ isPosLeadRealRooted_of_dvd hdp (dvd_mul_left _ d)
      (pos_of_mul_pos_right (leadingCoeff_mul d _ ▸ hdp.leadingCoeff_pos) hd.leadingCoeff_pos.le)
  rcases h with ⟨hdf0, hdg⟩ | ⟨hdg0, hdf⟩ | ⟨hdf, hdg, hfg⟩
  · exact Or.inl ⟨(mul_eq_zero.mp hdf0).resolve_left hd.ne_zero,
      hdg.elim (fun h0 ↦ Or.inl ((mul_eq_zero.mp h0).resolve_left hd.ne_zero))
        (fun h1 ↦ Or.inr (cancel_pos h1))⟩
  · exact Or.inr (Or.inl ⟨(mul_eq_zero.mp hdg0).resolve_left hd.ne_zero, cancel_pos hdf⟩)
  · have hf := cancel_pos hdf; have hg := cancel_pos hdg
    exact Or.inr (Or.inr ⟨hf, hg,
      (hasInterlacingRoots_mul_iff hd.ne_zero hf.ne_zero hg.ne_zero).mp hfg⟩)

/-- Nonzero polynomials with `f ≪ g` satisfy `deg g = deg f` or `deg g = deg f + 1`. -/
lemma BrandenInterlaces.natDegree_eq_or_succ {f g : ℝ[X]}
    (h : f.BrandenInterlaces g) (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    g.natDegree = f.natDegree ∨ g.natDegree = f.natDegree + 1 := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨hf, hg, hfg⟩ <;> [exact (hf0 rfl).elim;
    exact (hg0 rfl).elim; exact hfg.natDegree_eq_or_succ hf.splits hg.splits]

/-- Any degree-`0` positive-leading real-rooted polynomial interlaces any degree-`1`
positive-leading real-rooted polynomial. -/
lemma BrandenInterlaces.of_natDegree_zero_one {f g : ℝ[X]}
    (hf : f.IsPosLeadRealRooted) (hg : g.IsPosLeadRealRooted)
    (hfd : f.natDegree = 0) (hgd : g.natDegree = 1) : f.BrandenInterlaces g := by
  have := length_sortedRootsDesc_of_splits hf.splits
  have := length_sortedRootsDesc_of_splits hg.splits
  exact Or.inr (Or.inr ⟨hf, hg, Or.inr (by omega), fun _ _ ↦ by omega, fun _ _ ↦ by omega⟩)

/-- A finite sequence of real polynomials `(f i)_{i : Fin n}` is an interlacing sequence if
`f i ≪ f j` for every `i < j`. -/
def IsInterlacingSeq {n : ℕ} (f : Fin n → ℝ[X]) : Prop :=
  ∀ ⦃i j : Fin n⦄, i < j → (f i).BrandenInterlaces (f j)

lemma isInterlacingSeq_def {n : ℕ} (f : Fin n → ℝ[X]) :
    IsInterlacingSeq f = ∀ ⦃i j : Fin n⦄, i < j → (f i).BrandenInterlaces (f j) := rfl

@[simp, grind =] lemma isInterlacingSeq_iff {n : ℕ} (f : Fin n → ℝ[X]) :
    IsInterlacingSeq f ↔ ∀ ⦃i j : Fin n⦄, i < j → (f i).BrandenInterlaces (f j) := Iff.rfl

private lemma roots_X_add_C_eq (c : ℝ) : (X + C c : ℝ[X]).roots = {-c} := by
  rw [show (X + C c : ℝ[X]) = X - C (-c) by simp [sub_eq_add_neg], roots_X_sub_C]

/-- Positive interlacing witness: `X + 2 ≪ (X + 1) * (X + 3)` since `-3 ≤ -2 ≤ -1`. -/
theorem brandenInterlaces_X_add_two_mul :
    (X + C 2 : ℝ[X]).BrandenInterlaces ((X + C 1) * (X + C 3)) := by
  refine Or.inr (Or.inr ⟨isPosLeadRealRooted_X_add_C 2,
    isPosLeadRealRooted_mul (isPosLeadRealRooted_X_add_C 1) (isPosLeadRealRooted_X_add_C 3), ?_⟩)
  rw [hasInterlacingRoots_iff_count_ge, roots_X_add_C_eq 2,
    roots_mul (mul_ne_zero (isPosLeadRealRooted_X_add_C 1).ne_zero
      (isPosLeadRealRooted_X_add_C 3).ne_zero), roots_X_add_C_eq 1, roots_X_add_C_eq 3]
  refine ⟨by simp, fun t ↦ ?_⟩
  simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton]
  split_ifs <;> simp <;> linarith

/-- Negative interlacing witness: `X + 1` does not interlace `(X + 2) * (X + 3)`. -/
theorem not_brandenInterlaces_X_add_one_mul :
    ¬ (X + C 1 : ℝ[X]).BrandenInterlaces ((X + C 2) * (X + C 3)) := fun h ↦ by
  have h1 := (((hasInterlacingRoots_iff_count_ge _ _).mp (h.hasInterlacingRoots
    (isPosLeadRealRooted_X_add_C 1).ne_zero (isPosLeadRealRooted_mul
      (isPosLeadRealRooted_X_add_C 2) (isPosLeadRealRooted_X_add_C 3)).ne_zero)).2 (-1)).1
  rw [roots_X_add_C_eq 1, roots_mul (mul_ne_zero (isPosLeadRealRooted_X_add_C 2).ne_zero
    (isPosLeadRealRooted_X_add_C 3).ne_zero), roots_X_add_C_eq 2, roots_X_add_C_eq 3] at h1
  simp only [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton] at h1
  split_ifs at h1 <;> simp at h1 <;> linarith

end SortedRootsAndInterlacing


end Polynomial
