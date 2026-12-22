/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Monotone.BalancingExtrema

/-!
# Separable Discrete Convexity and Strict Balancing Uniqueness

Separable sum evaluations, strict Robin-Hood balancing rigidity, and univariate discrete convexity
for fixed-sum discrete optimization on `Fin r → ℕ`, all proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Closed-form separable sums**: exact evaluations of `∑ i : Fin r, g (v i)` in any
  `AddCommMonoid M` when `0 < r`, giving `(r - S % r) • g (S / r) + (S % r) • g (S / r + 1)` on
  balanced tuples and `g S + (r - 1) • g 0` on concentrated tuples, with specializations to
  `balancedFinTuple` and `concentratedFinTuple`.
- **Strict balancing monotonicity and rigidity**: strict improvement `F v < F (balancingStep v i j)`
  across gaps `v i + 2 ≤ v j` (`i ≠ j`) into a `PartialOrder`, implication to weak balancing
  monotonicity under `IsPermInvariant`, strict balanced maximum and concentrated minimum
  inequalities, equality rigidity (`F v = F b ↔ IsBalancedFin v` and
  `F v = F c ↔ IsConcentratedFin v`), and multinomial rigidity.
- **Univariate discrete convexity**: second-order inequality
  `g (k + 1) + g (k + 1) ≤ g (k + 2) + g k` (and strict `<`), equivalence in partially ordered
  abelian groups with `Monotone` / `StrictMono` of forward differences `k ↦ g (k + 1) - g k`,
  two-point transfer inequalities, order-dual balancing monotonicity of `v ↦ ∑ i, g (v i)`, global
  balanced minima and concentrated maxima, and strict balanced uniqueness.
- **Canonical families and sharpness witnesses**: geometric sequences `k ↦ q ^ k` over strictly
  ordered linearly ordered rings, affine sequences `k ↦ a * (k : R) + b` over partially ordered
  semirings, `k ↦ (k : ℤ) ^ 2` versus `k ↦ -((k : ℤ) ^ 2)`, and a concrete `Fin 3` (`S = 4`)
  witness proving that `IsStrictDiscreteConvex` is sharp for balanced uniqueness.

## Main definitions

- `IsStrictBalancingMonotoneOn`, `IsStrictBalancingMonotone`: strict gap-two Robin-Hood balancing
  monotonicity on a fixed-sum slice and across all fixed-sum slices.
- `IsDiscreteConvex`, `IsStrictDiscreteConvex`: univariate discrete convexity and strict discrete
  convexity on `ℕ` via second differences.

## Main results

- `IsBalancedFin.sum_map`, `sum_map_balancedFinTuple`, `IsConcentratedFin.sum_map`,
  `sum_map_concentratedFinTuple`: closed-form separable sum evaluations.
- `IsStrictBalancingMonotoneOn.isBalancingMonotoneOn`,
  `IsStrictBalancingMonotone.isBalancingMonotone`,
  `lt_of_isBalancedFin_of_not_isBalancedFin`, `eq_of_isBalancedFin_iff`,
  `lt_of_isConcentratedFin_of_not_isConcentratedFin`, `eq_of_isConcentratedFin_iff`:
  strict extrema and equality rigidity for strictly balancing-monotone functions.
- `isStrictBalancingMonotone_multinomial`, `multinomial_lt_of_not_isBalancedFin`,
  `multinomial_eq_iff_isBalancedFin`, `one_lt_multinomial_of_not_isConcentratedFin`,
  `multinomial_eq_one_iff_isConcentratedFin`: multinomial rigidity.
- `IsStrictDiscreteConvex.isDiscreteConvex`, `isDiscreteConvex_iff_monotone_sub`,
  `isStrictDiscreteConvex_iff_strictMono_sub`, `IsDiscreteConvex.add_le_add_of_lt`,
  `IsStrictDiscreteConvex.add_lt_add_of_gap_two`: forward-difference and two-point transfer API.
- `isPermInvariant_sum_map`, `isPermInvariant_toDual_sum_map`,
  `IsDiscreteConvex.isBalancingMonotone_toDual_sum`,
  `IsStrictDiscreteConvex.isStrictBalancingMonotone_toDual_sum`,
  `IsDiscreteConvex.sum_le_of_isBalancedFin`, `IsDiscreteConvex.nsmul_div_mod_le_sum`,
  `IsDiscreteConvex.sum_le_of_isConcentratedFin`, `IsDiscreteConvex.sum_le_add_nsmul_zero`,
  `IsStrictDiscreteConvex.sum_lt_of_not_isBalancedFin`,
  `IsStrictDiscreteConvex.sum_eq_iff_isBalancedFin`,
  `IsStrictDiscreteConvex.sum_eq_nsmul_div_mod_iff`: separable discrete-convex optimization and
  strict balanced uniqueness.
- `isDiscreteConvex_pow`, `isStrictDiscreteConvex_pow`, `isDiscreteConvex_affine`,
  `not_isStrictDiscreteConvex_affine`, `isStrictDiscreteConvex_sq_int`,
  `not_isDiscreteConvex_neg_sq`, `exists_not_isBalancedFin_sum_affine_eq`,
  `not_isStrictBalancingMonotoneOn_sum_sq`, `not_isStrictBalancingMonotone_sum_sq`:
  canonical families and separation/sharpness witnesses.

## References

- K. Murota, *Discrete Convex Analysis*, SIAM, 2003, `doi:10.1137/1.9780898718508`.
- A. W. Marshall, I. Olkin, and B. C. Arnold, *Inequalities: Theory of Majorization and Its
  Applications*, 2nd ed., Springer, 2010 (1st ed. 1979), `doi:10.1007/978-0-387-68276-1`.
* Liang Hong, *On the problem of assigning multiple interceptors over multiple aerial threats*,
  arXiv:2608.31143 (2026) (source licensed under CC BY 4.0).

## Tags

discrete convexity, Schur convexity, Robin-Hood balancing, majorization, multinomial coefficient
-/

public section

private lemma sum_univ_eq_add_add_erase_map {M : Type*} [AddCommMonoid M] {r : ℕ}
    {i j : Fin r} (hij : i ≠ j) (f : Fin r → M) :
    ∑ k : Fin r, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
    ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]

section SeparableSumEvaluations

variable {M : Type*} [AddCommMonoid M] {r : ℕ}

/-- Closed-form evaluation of a separable sum `∑ i : Fin r, g (v i)` on any balanced tuple `v` of
coordinate sum `S` when `0 < r`: `r - S % r` terms equal `g (S / r)` and `S % r` terms equal
`g (S / r + 1)`. -/
theorem IsBalancedFin.sum_map {v : Fin r → ℕ} (hr : 0 < r) (hv : IsBalancedFin v)
    {S : ℕ} (hsum : ∑ i : Fin r, v i = S) (g : ℕ → M) :
    ∑ i : Fin r, g (v i) = (r - S % r) • g (S / r) + (S % r) • g (S / r + 1) := by
  have hconst (q c : ℕ) (hcard : (Finset.univ.filter fun i : Fin r ↦ v i = q).card = c) :
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ v i = q), g (v i) = c • g q := by
    rw [Finset.sum_congr rfl fun _ hi ↦ congrArg g (Finset.mem_filter.mp hi).2,
      Finset.sum_const, hcard]
  have hfilter : Finset.univ.filter (fun i : Fin r ↦ ¬ v i = S / r) =
      Finset.univ.filter (fun i : Fin r ↦ v i = S / r + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcases := hv.eq_div_or_eq_div_add_one hr i
    rw [hsum] at hcases
    rcases hcases with h | h <;> omega
  have hcard0 : (Finset.univ.filter fun i : Fin r ↦ v i = S / r).card = r - S % r := by
    simpa only [hsum] using hv.card_filter_eq_div hr
  have hcard1 : (Finset.univ.filter fun i : Fin r ↦ v i = S / r + 1).card = S % r := by
    simpa only [hsum] using hv.card_filter_eq_div_add_one hr
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin r ↦ v i = S / r)
    (fun i ↦ g (v i)), hfilter, hconst _ _ hcard0, hconst _ _ hcard1]

/-- Closed-form evaluation of `∑ i : Fin r, g (balancedFinTuple r S i)` for `0 < r`. -/
theorem sum_map_balancedFinTuple (hr : 0 < r) (S : ℕ) (g : ℕ → M) :
    ∑ i : Fin r, g (balancedFinTuple r S i) =
      (r - S % r) • g (S / r) + (S % r) • g (S / r + 1) :=
  (isBalancedFin_balancedFinTuple r S).sum_map hr (sum_balancedFinTuple hr S) g

/-- Closed-form evaluation of a separable sum `∑ i : Fin r, g (v i)` on any concentrated tuple `v`
of coordinate sum `S` when `0 < r`. -/
theorem IsConcentratedFin.sum_map {v : Fin r → ℕ} (hr : 0 < r) (hv : IsConcentratedFin v)
    {S : ℕ} (hsum : ∑ i : Fin r, v i = S) (g : ℕ → M) :
    ∑ i : Fin r, g (v i) = g S + (r - 1) • g 0 := by
  obtain ⟨i₀, hi₀, hzero⟩ := (isConcentratedFin_iff_exists_eq_sum hr).mp hv
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ g (v i)) (Finset.mem_univ i₀), hi₀, hsum,
    Finset.sum_congr rfl fun j hj ↦ congrArg g (hzero j (Finset.mem_erase.mp hj).1),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
    Fintype.card_fin]

/-- Closed-form evaluation of `∑ i : Fin r, g (concentratedFinTuple r S i)` for `0 < r`. -/
theorem sum_map_concentratedFinTuple (hr : 0 < r) (S : ℕ) (g : ℕ → M) :
    ∑ i : Fin r, g (concentratedFinTuple r S i) = g S + (r - 1) • g 0 :=
  (isConcentratedFin_concentratedFinTuple r S).sum_map hr (sum_concentratedFinTuple hr S) g

end SeparableSumEvaluations

section StrictBalancingMonotone

variable {α : Type*} [PartialOrder α] {r : ℕ}

/-- A function `F : (Fin r → ℕ) → α` valued in a partial order is *strictly balancing-monotone on
the slice of sum `S`* if every Robin-Hood move with `i ≠ j` and `v i + 2 ≤ v j` on
`{v | ∑ k, v k = S}` satisfies `F v < F (balancingStep v i j)`. -/
@[expose]
def IsStrictBalancingMonotoneOn (S : ℕ) (F : (Fin r → ℕ) → α) : Prop :=
  ∀ ⦃v : Fin r → ℕ⦄, ∑ k : Fin r, v k = S →
    ∀ ⦃i j : Fin r⦄, i ≠ j → v i + 2 ≤ v j → F v < F (balancingStep v i j)

/-- Definitional equality for `IsStrictBalancingMonotoneOn`. -/
lemma isStrictBalancingMonotoneOn_def (S : ℕ) (F : (Fin r → ℕ) → α) :
    IsStrictBalancingMonotoneOn S F = (∀ ⦃v : Fin r → ℕ⦄, ∑ k : Fin r, v k = S →
      ∀ ⦃i j : Fin r⦄, i ≠ j → v i + 2 ≤ v j → F v < F (balancingStep v i j)) := rfl

/-- Characterization of `IsStrictBalancingMonotoneOn`. -/
@[simp, grind =]
lemma isStrictBalancingMonotoneOn_iff {S : ℕ} {F : (Fin r → ℕ) → α} :
    IsStrictBalancingMonotoneOn S F ↔ ∀ ⦃v : Fin r → ℕ⦄, ∑ k : Fin r, v k = S →
      ∀ ⦃i j : Fin r⦄, i ≠ j → v i + 2 ≤ v j → F v < F (balancingStep v i j) := Iff.rfl

/-- `F` is *strictly balancing-monotone* if it is strictly balancing-monotone on every fixed-sum
slice `S : ℕ`. -/
@[expose]
def IsStrictBalancingMonotone (F : (Fin r → ℕ) → α) : Prop :=
  ∀ S : ℕ, IsStrictBalancingMonotoneOn S F

/-- Definitional equality for `IsStrictBalancingMonotone`. -/
lemma isStrictBalancingMonotone_def (F : (Fin r → ℕ) → α) :
    IsStrictBalancingMonotone F = (∀ S : ℕ, IsStrictBalancingMonotoneOn S F) := rfl

/-- Characterization of `IsStrictBalancingMonotone`. -/
@[simp, grind =]
lemma isStrictBalancingMonotone_iff {F : (Fin r → ℕ) → α} :
    IsStrictBalancingMonotone F ↔ ∀ S : ℕ, IsStrictBalancingMonotoneOn S F := Iff.rfl

/-- Unsliced characterization of `IsStrictBalancingMonotone`. -/
lemma isStrictBalancingMonotone_iff_forall {F : (Fin r → ℕ) → α} :
    IsStrictBalancingMonotone F ↔
      ∀ ⦃v : Fin r → ℕ⦄ ⦃i j : Fin r⦄, i ≠ j → v i + 2 ≤ v j → F v < F (balancingStep v i j) :=
  ⟨fun h v _ _ hij hgap ↦ h (∑ k, v k) rfl hij hgap, fun h _ _ _ _ _ hij hgap ↦ h hij hgap⟩

/-- Under permutation invariance, strict balancing monotonicity on the slice of sum `S` implies
weak balancing monotonicity on the slice of sum `S`. -/
theorem IsStrictBalancingMonotoneOn.isBalancingMonotoneOn {S : ℕ} {F : (Fin r → ℕ) → α}
    (hF : IsStrictBalancingMonotoneOn S F) (hperm : IsPermInvariant F) :
    IsBalancingMonotoneOn S F :=
  (isBalancingMonotoneOn_iff_gap_two hperm).mpr fun _ hv _ _ hij hgap ↦
    le_of_lt (hF hv hij hgap)

/-- Under permutation invariance, global strict balancing monotonicity implies global weak
balancing monotonicity. -/
theorem IsStrictBalancingMonotone.isBalancingMonotone {F : (Fin r → ℕ) → α}
    (hF : IsStrictBalancingMonotone F) (hperm : IsPermInvariant F) :
    IsBalancingMonotone F :=
  fun S ↦ (hF S).isBalancingMonotoneOn hperm

/-- **Strict Balanced Maximum Theorem**: if `F` is permutation-invariant and strictly
balancing-monotone on the slice of sum `S`, then `F v < F b` for every non-balanced tuple `v` and
balanced tuple `b` of sum `S`. -/
theorem lt_of_isBalancedFin_of_not_isBalancedFin {S : ℕ} {F : (Fin r → ℕ) → α}
    (hperm : IsPermInvariant F) (hbal : IsStrictBalancingMonotoneOn S F)
    {v b : Fin r → ℕ} (hv : ∑ k : Fin r, v k = S) (hb : ∑ k : Fin r, b k = S)
    (hbb : IsBalancedFin b) (hnv : ¬ IsBalancedFin v) : F v < F b := by
  rw [isBalancedFin_iff] at hnv; push Not at hnv
  obtain ⟨j, i, hlt⟩ := hnv
  have hij : i ≠ j := fun heq ↦ by subst heq; omega
  set w := balancingStep v i j
  have hw : ∑ k : Fin r, w k = S := (sum_balancingStep_of_lt (by omega)).trans hv
  exact lt_of_lt_of_le (hbal hv hij (by omega))
    (le_of_isBalancedFin hperm (hbal.isBalancingMonotoneOn hperm) hw hb hbb)

/-- **Balanced Equality Rigidity**: for a permutation-invariant strictly balancing-monotone
function `F` on the slice of sum `S` and a balanced tuple `b` of sum `S`, a tuple `v` of sum `S`
satisfies `F v = F b` if and only if `v` is balanced. -/
theorem eq_of_isBalancedFin_iff {S : ℕ} {F : (Fin r → ℕ) → α}
    (hperm : IsPermInvariant F) (hbal : IsStrictBalancingMonotoneOn S F)
    {v b : Fin r → ℕ} (hv : ∑ k : Fin r, v k = S) (hb : ∑ k : Fin r, b k = S)
    (hbb : IsBalancedFin b) : F v = F b ↔ IsBalancedFin v := by
  refine ⟨fun heq ↦ ?_, fun hvb ↦ eq_of_isBalancedFin_of_sum_eq hperm hvb hbb (hv.trans hb.symm)⟩
  by_contra hnv
  exact ne_of_lt (lt_of_isBalancedFin_of_not_isBalancedFin hperm hbal hv hb hbb hnv) heq

/-- **Strict Concentrated Minimum Theorem**: if `F` is permutation-invariant and strictly
balancing-monotone on the slice of sum `S`, then `F c < F v` for every concentrated tuple `c` and
non-concentrated tuple `v` of sum `S`. -/
theorem lt_of_isConcentratedFin_of_not_isConcentratedFin {S : ℕ} {F : (Fin r → ℕ) → α}
    (hperm : IsPermInvariant F) (hbal : IsStrictBalancingMonotoneOn S F)
    {v c : Fin r → ℕ} (hv : ∑ k : Fin r, v k = S) (hc : ∑ k : Fin r, c k = S)
    (hcc : IsConcentratedFin c) (hnv : ¬ IsConcentratedFin v) : F c < F v := by
  rw [isConcentratedFin_iff] at hnv; push Not at hnv
  obtain ⟨a, b, hab, ha0, hb0⟩ := hnv
  obtain ⟨i, j, hij, hi0, hij_le⟩ : ∃ i j : Fin r, i ≠ j ∧ 1 ≤ v i ∧ v i ≤ v j :=
    (le_total (v a) (v b)).elim (fun h ↦ ⟨a, b, hab, Nat.pos_of_ne_zero ha0, h⟩)
      fun h ↦ ⟨b, a, hab.symm, Nat.pos_of_ne_zero hb0, h⟩
  set w := balancingStep v j i
  have hw : ∑ k : Fin r, w k = S := (sum_balancingStep hi0).trans hv
  have hstep : balancingStep w i j = v := balancingStep_balancingStep_symm hij.symm hi0
  have hwi : w i = v i - 1 := balancingStep_apply_right hij.symm
  have hwj : w j = v j + 1 := balancingStep_apply_left hij.symm
  have hcw : F c ≤ F w :=
    le_of_isConcentratedFin hperm (hbal.isBalancingMonotoneOn hperm) hw hc hcc
  have hwv : F w < F v := by simpa only [hstep] using hbal hw hij (by omega)
  exact lt_of_le_of_lt hcw hwv

/-- **Concentrated Equality Rigidity**: for a permutation-invariant strictly balancing-monotone
function `F` on the slice of sum `S` and a concentrated tuple `c` of sum `S`, a tuple `v` of sum
`S` satisfies `F v = F c` if and only if `v` is concentrated. -/
theorem eq_of_isConcentratedFin_iff {S : ℕ} {F : (Fin r → ℕ) → α}
    (hperm : IsPermInvariant F) (hbal : IsStrictBalancingMonotoneOn S F)
    {v c : Fin r → ℕ} (hv : ∑ k : Fin r, v k = S) (hc : ∑ k : Fin r, c k = S)
    (hcc : IsConcentratedFin c) : F v = F c ↔ IsConcentratedFin v := by
  refine ⟨fun heq ↦ ?_,
    fun hvc ↦ eq_of_isConcentratedFin_of_sum_eq hperm hvc hcc (hv.trans hc.symm)⟩
  by_contra hnv
  exact ne_of_gt (lt_of_isConcentratedFin_of_not_isConcentratedFin hperm hbal hv hc hcc hnv) heq

end StrictBalancingMonotone

section MultinomialRigidity

variable {r : ℕ}

/-- The multinomial functional `fun v : Fin r → ℕ ↦ Nat.multinomial Finset.univ v` is strictly
balancing-monotone across every fixed-sum slice. -/
theorem isStrictBalancingMonotone_multinomial (r : ℕ) :
    IsStrictBalancingMonotone (fun v : Fin r → ℕ ↦ Nat.multinomial Finset.univ v) :=
  isStrictBalancingMonotone_iff_forall.mpr fun _ _ _ hij hgap ↦
    multinomial_lt_balancingStep hij hgap

/-- On any fixed-sum slice, a non-balanced tuple has strictly smaller multinomial coefficient than
every balanced tuple of the same sum. -/
theorem multinomial_lt_of_not_isBalancedFin {S : ℕ} {v b : Fin r → ℕ}
    (hv : ∑ k : Fin r, v k = S) (hb : ∑ k : Fin r, b k = S)
    (hbb : IsBalancedFin b) (hnv : ¬ IsBalancedFin v) :
    Nat.multinomial Finset.univ v < Nat.multinomial Finset.univ b :=
  lt_of_isBalancedFin_of_not_isBalancedFin (isPermInvariant_multinomial r)
    (isStrictBalancingMonotone_multinomial r S) hv hb hbb hnv

/-- On any fixed-sum slice, a tuple attains the balanced maximum multinomial coefficient if and
only if it is balanced. -/
theorem multinomial_eq_iff_isBalancedFin {S : ℕ} {v b : Fin r → ℕ}
    (hv : ∑ k : Fin r, v k = S) (hb : ∑ k : Fin r, b k = S) (hbb : IsBalancedFin b) :
    Nat.multinomial Finset.univ v = Nat.multinomial Finset.univ b ↔ IsBalancedFin v :=
  eq_of_isBalancedFin_iff (isPermInvariant_multinomial r)
    (isStrictBalancingMonotone_multinomial r S) hv hb hbb

/-- Every non-concentrated tuple has multinomial coefficient strictly greater than `1`. -/
theorem one_lt_multinomial_of_not_isConcentratedFin {v : Fin r → ℕ}
    (hnv : ¬ IsConcentratedFin v) : 1 < Nat.multinomial Finset.univ v := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (fun i _ _ ↦ i.elim0) hnv
  · set S := ∑ k : Fin r, v k
    have hc : ∑ k : Fin r, concentratedFinTuple r S k = S := sum_concentratedFinTuple hr S
    have hcc : IsConcentratedFin (concentratedFinTuple r S) :=
      isConcentratedFin_concentratedFinTuple r S
    simpa only [multinomial_eq_one_of_isConcentratedFin hcc] using
      lt_of_isConcentratedFin_of_not_isConcentratedFin (isPermInvariant_multinomial r)
        (isStrictBalancingMonotone_multinomial r S) rfl hc hcc hnv

/-- A tuple on `Fin r` has multinomial coefficient `1` if and only if it is concentrated. -/
theorem multinomial_eq_one_iff_isConcentratedFin {v : Fin r → ℕ} :
    Nat.multinomial Finset.univ v = 1 ↔ IsConcentratedFin v := by
  refine ⟨fun heq ↦ ?_, multinomial_eq_one_of_isConcentratedFin⟩
  by_contra hnv
  exact ne_of_gt (one_lt_multinomial_of_not_isConcentratedFin hnv) heq

end MultinomialRigidity

section DiscreteConvexMonoid

variable {M : Type*} [AddCommMonoid M] [PartialOrder M]

/-- A sequence `g : ℕ → M` into a partially ordered additive commutative monoid is *discretely
convex* if `g (k + 1) + g (k + 1) ≤ g (k + 2) + g k` for all `k : ℕ`. -/
@[expose]
def IsDiscreteConvex (g : ℕ → M) : Prop :=
  ∀ k : ℕ, g (k + 1) + g (k + 1) ≤ g (k + 2) + g k

/-- Definitional equality for `IsDiscreteConvex`. -/
lemma isDiscreteConvex_def (g : ℕ → M) :
    IsDiscreteConvex g = (∀ k : ℕ, g (k + 1) + g (k + 1) ≤ g (k + 2) + g k) := rfl

/-- Characterization of `IsDiscreteConvex`. -/
@[simp, grind =]
lemma isDiscreteConvex_iff {g : ℕ → M} :
    IsDiscreteConvex g ↔ ∀ k : ℕ, g (k + 1) + g (k + 1) ≤ g (k + 2) + g k := Iff.rfl

/-- A sequence `g : ℕ → M` into a partially ordered additive commutative monoid is *strictly
discretely convex* if `g (k + 1) + g (k + 1) < g (k + 2) + g k` for all `k : ℕ`. -/
@[expose]
def IsStrictDiscreteConvex (g : ℕ → M) : Prop :=
  ∀ k : ℕ, g (k + 1) + g (k + 1) < g (k + 2) + g k

/-- Definitional equality for `IsStrictDiscreteConvex`. -/
lemma isStrictDiscreteConvex_def (g : ℕ → M) :
    IsStrictDiscreteConvex g = (∀ k : ℕ, g (k + 1) + g (k + 1) < g (k + 2) + g k) := rfl

/-- Characterization of `IsStrictDiscreteConvex`. -/
@[simp, grind =]
lemma isStrictDiscreteConvex_iff {g : ℕ → M} :
    IsStrictDiscreteConvex g ↔ ∀ k : ℕ, g (k + 1) + g (k + 1) < g (k + 2) + g k := Iff.rfl

/-- Every strictly discretely convex sequence is discretely convex. -/
theorem IsStrictDiscreteConvex.isDiscreteConvex {g : ℕ → M} (hg : IsStrictDiscreteConvex g) :
    IsDiscreteConvex g :=
  fun k ↦ le_of_lt (hg k)

end DiscreteConvexMonoid

section SeparablePermInvariant

variable {M : Type*} [AddCommMonoid M] [Preorder M] {r : ℕ}

/-- Any separable sum functional `fun v : Fin r → ℕ ↦ ∑ i : Fin r, g (v i)` into a preordered
additive commutative monoid is permutation-invariant. -/
theorem isPermInvariant_sum_map (g : ℕ → M) :
    IsPermInvariant fun v : Fin r → ℕ ↦ ∑ i : Fin r, g (v i) :=
  isPermInvariant_of_eq fun v σ ↦ Equiv.sum_comp σ (fun i ↦ g (v i))

/-- Any separable sum functional viewed in the order dual `Mᵒᵈ` is permutation-invariant. -/
theorem isPermInvariant_toDual_sum_map (g : ℕ → M) :
    IsPermInvariant fun v : Fin r → ℕ ↦ OrderDual.toDual (∑ i : Fin r, g (v i)) :=
  isPermInvariant_of_eq fun v σ ↦
    congrArg OrderDual.toDual (Equiv.sum_comp σ (fun i ↦ g (v i)))

end SeparablePermInvariant

private lemma add_le_add_iff_sub_le {G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] (a b c d : G) : b + c ≤ d + a ↔ b - a ≤ d - c := by
  rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le, add_comm d a]

private lemma add_lt_add_iff_sub_lt {G : Type*} [AddCommGroup G] [PartialOrder G]
    [IsOrderedAddMonoid G] (a b c d : G) : b + c < d + a ↔ b - a < d - c := by
  rw [sub_lt_iff_lt_add, sub_add_eq_add_sub, lt_sub_iff_add_lt, add_comm d a]

section DiscreteConvexGroupUnivariate

variable {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- In a partially ordered abelian group, `g : ℕ → G` is discretely convex if and only if its
forward difference `fun k : ℕ ↦ g (k + 1) - g k` is monotone. -/
theorem isDiscreteConvex_iff_monotone_sub {g : ℕ → G} :
    IsDiscreteConvex g ↔ Monotone (fun k : ℕ ↦ g (k + 1) - g k) :=
  ⟨fun h ↦ monotone_nat_of_le_succ fun k ↦
      (add_le_add_iff_sub_le (g k) (g (k + 1)) (g (k + 1)) (g (k + 2))).mp (h k),
    fun hm k ↦
      (add_le_add_iff_sub_le (g k) (g (k + 1)) (g (k + 1)) (g (k + 2))).mpr
        (hm (Nat.le_succ k))⟩

/-- In a partially ordered abelian group, `g : ℕ → G` is strictly discretely convex if and only if
its forward difference `fun k : ℕ ↦ g (k + 1) - g k` is strictly monotone. -/
theorem isStrictDiscreteConvex_iff_strictMono_sub {g : ℕ → G} :
    IsStrictDiscreteConvex g ↔ StrictMono (fun k : ℕ ↦ g (k + 1) - g k) :=
  ⟨fun h ↦ strictMono_nat_of_lt_succ fun k ↦
      (add_lt_add_iff_sub_lt (g k) (g (k + 1)) (g (k + 1)) (g (k + 2))).mp (h k),
    fun hm k ↦
      (add_lt_add_iff_sub_lt (g k) (g (k + 1)) (g (k + 1)) (g (k + 2))).mpr
        (hm (Nat.lt_succ_self k))⟩

/-- Two-point Robin-Hood transfer inequality for a discretely convex sequence in an ordered
abelian group: `g (a + 1) + g (b - 1) ≤ g a + g b` whenever `a < b`. -/
theorem IsDiscreteConvex.add_le_add_of_lt {g : ℕ → G} (hg : IsDiscreteConvex g)
    {a b : ℕ} (hab : a < b) : g (a + 1) + g (b - 1) ≤ g a + g b := by
  rw [add_comm (g a) (g b), add_le_add_iff_sub_le]
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ b)] using
    isDiscreteConvex_iff_monotone_sub.mp hg (Nat.le_sub_one_of_lt hab)

/-- Strict two-point Robin-Hood transfer inequality for a strictly discretely convex sequence in
an ordered abelian group: `g (a + 1) + g (b - 1) < g a + g b` whenever `a + 2 ≤ b`. -/
theorem IsStrictDiscreteConvex.add_lt_add_of_gap_two {g : ℕ → G}
    (hg : IsStrictDiscreteConvex g) {a b : ℕ} (hgap : a + 2 ≤ b) :
    g (a + 1) + g (b - 1) < g a + g b := by
  rw [add_comm (g a) (g b), add_lt_add_iff_sub_lt]
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ b)] using
    isStrictDiscreteConvex_iff_strictMono_sub.mp hg (by omega : a < b - 1)

end DiscreteConvexGroupUnivariate

private lemma sum_map_balancingStep_eq {M : Type*} [AddCommMonoid M] {r : ℕ}
    {v : Fin r → ℕ} {i j : Fin r} (hij : i ≠ j) (g : ℕ → M) :
    ∑ k : Fin r, g (balancingStep v i j k) =
      g (v i + 1) + g (v j - 1) + ∑ k ∈ (Finset.univ.erase i).erase j, g (v k) := by
  rw [sum_univ_eq_add_add_erase_map hij (fun k ↦ g (balancingStep v i j k)),
    balancingStep_apply_left hij, balancingStep_apply_right hij,
    Finset.sum_congr rfl fun _ hk ↦ congrArg g (balancingStep_apply_of_ne
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1)]

section DiscreteConvexSeparableExtrema

variable {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G] {r : ℕ}

/-- Viewed in the order dual `Gᵒᵈ`, the separable sum of a discretely convex sequence is
balancing-monotone. -/
theorem IsDiscreteConvex.isBalancingMonotone_toDual_sum {g : ℕ → G} (hg : IsDiscreteConvex g) :
    IsBalancingMonotone fun v : Fin r → ℕ ↦ OrderDual.toDual (∑ i : Fin r, g (v i)) := by
  rw [isBalancingMonotone_iff_forall]
  intro v i j hij hlt
  change ∑ k : Fin r, g (balancingStep v i j k) ≤ ∑ k : Fin r, g (v k)
  rw [sum_map_balancingStep_eq hij g, sum_univ_eq_add_add_erase_map hij (fun k ↦ g (v k))]
  exact add_le_add_left (hg.add_le_add_of_lt hlt) _

/-- Viewed in the order dual `Gᵒᵈ`, the separable sum of a strictly discretely convex sequence is
strictly balancing-monotone. -/
theorem IsStrictDiscreteConvex.isStrictBalancingMonotone_toDual_sum {g : ℕ → G}
    (hg : IsStrictDiscreteConvex g) :
    IsStrictBalancingMonotone fun v : Fin r → ℕ ↦ OrderDual.toDual (∑ i : Fin r, g (v i)) := by
  rw [isStrictBalancingMonotone_iff_forall]
  intro v i j hij hgap
  change ∑ k : Fin r, g (balancingStep v i j k) < ∑ k : Fin r, g (v k)
  rw [sum_map_balancingStep_eq hij g, sum_univ_eq_add_add_erase_map hij (fun k ↦ g (v k))]
  exact add_lt_add_of_lt_of_le (hg.add_lt_add_of_gap_two hgap) le_rfl

/-- Balanced tuples attain the global fixed-sum minimum of `∑ i : Fin r, g (v i)` for every
discretely convex sequence `g : ℕ → G`. -/
theorem IsDiscreteConvex.sum_le_of_isBalancedFin {g : ℕ → G} (hg : IsDiscreteConvex g)
    {S : ℕ} {v b : Fin r → ℕ} (hv : ∑ k : Fin r, v k = S) (hb : ∑ k : Fin r, b k = S)
    (hbb : IsBalancedFin b) :
    ∑ i : Fin r, g (b i) ≤ ∑ i : Fin r, g (v i) :=
  le_of_isBalancedFin (isPermInvariant_toDual_sum_map g)
    (hg.isBalancingMonotone_toDual_sum S) hv hb hbb

/-- Closed-form quotient-remainder lower bound on `∑ i : Fin r, g (v i)` for a discretely convex
sequence `g : ℕ → G` when `0 < r` and `∑ k, v k = S`. -/
theorem IsDiscreteConvex.nsmul_div_mod_le_sum {g : ℕ → G} (hg : IsDiscreteConvex g)
    {S : ℕ} (hr : 0 < r) {v : Fin r → ℕ} (hv : ∑ k : Fin r, v k = S) :
    (r - S % r) • g (S / r) + (S % r) • g (S / r + 1) ≤ ∑ i : Fin r, g (v i) := by
  rw [← sum_map_balancedFinTuple hr S g]
  exact hg.sum_le_of_isBalancedFin hv (sum_balancedFinTuple hr S)
    (isBalancedFin_balancedFinTuple r S)

/-- Concentrated tuples attain the global fixed-sum maximum of `∑ i : Fin r, g (v i)` for every
discretely convex sequence `g : ℕ → G`. -/
theorem IsDiscreteConvex.sum_le_of_isConcentratedFin {g : ℕ → G} (hg : IsDiscreteConvex g)
    {S : ℕ} {v c : Fin r → ℕ} (hv : ∑ k : Fin r, v k = S) (hc : ∑ k : Fin r, c k = S)
    (hcc : IsConcentratedFin c) :
    ∑ i : Fin r, g (v i) ≤ ∑ i : Fin r, g (c i) :=
  le_of_isConcentratedFin (isPermInvariant_toDual_sum_map g)
    (hg.isBalancingMonotone_toDual_sum S) hv hc hcc

/-- Closed-form concentrated upper bound `∑ i : Fin r, g (v i) ≤ g S + (r - 1) • g 0` for a
discretely convex sequence `g : ℕ → G` when `0 < r` and `∑ k, v k = S`. -/
theorem IsDiscreteConvex.sum_le_add_nsmul_zero {g : ℕ → G} (hg : IsDiscreteConvex g)
    {S : ℕ} (hr : 0 < r) {v : Fin r → ℕ} (hv : ∑ k : Fin r, v k = S) :
    ∑ i : Fin r, g (v i) ≤ g S + (r - 1) • g 0 := by
  rw [← sum_map_concentratedFinTuple hr S g]
  exact hg.sum_le_of_isConcentratedFin hv (sum_concentratedFinTuple hr S)
    (isConcentratedFin_concentratedFinTuple r S)

/-- For a strictly discretely convex sequence `g : ℕ → G`, every non-balanced tuple `v` of sum `S`
has strictly larger separable sum than every balanced tuple `b` of sum `S`. -/
theorem IsStrictDiscreteConvex.sum_lt_of_not_isBalancedFin {g : ℕ → G}
    (hg : IsStrictDiscreteConvex g) {S : ℕ} {v b : Fin r → ℕ}
    (hv : ∑ k : Fin r, v k = S) (hb : ∑ k : Fin r, b k = S)
    (hbb : IsBalancedFin b) (hnv : ¬ IsBalancedFin v) :
    ∑ i : Fin r, g (b i) < ∑ i : Fin r, g (v i) :=
  lt_of_isBalancedFin_of_not_isBalancedFin (isPermInvariant_toDual_sum_map g)
    (hg.isStrictBalancingMonotone_toDual_sum S) hv hb hbb hnv

/-- Equality characterization at the balanced minimum: for a strictly discretely convex sequence
`g : ℕ → G` and a balanced tuple `b` of sum `S`, a tuple `v` of sum `S` satisfies
`∑ i, g (v i) = ∑ i, g (b i)` if and only if `v` is balanced. -/
theorem IsStrictDiscreteConvex.sum_eq_iff_isBalancedFin {g : ℕ → G}
    (hg : IsStrictDiscreteConvex g) {S : ℕ} {v b : Fin r → ℕ}
    (hv : ∑ k : Fin r, v k = S) (hb : ∑ k : Fin r, b k = S) (hbb : IsBalancedFin b) :
    ∑ i : Fin r, g (v i) = ∑ i : Fin r, g (b i) ↔ IsBalancedFin v := by
  simpa only [OrderDual.toDual.injective.eq_iff] using
    eq_of_isBalancedFin_iff (isPermInvariant_toDual_sum_map g)
      (hg.isStrictBalancingMonotone_toDual_sum S) hv hb hbb

/-- Closed-form equality characterization at the balanced minimum when `0 < r`: for a strictly
discretely convex sequence `g : ℕ → G`, a tuple `v` of sum `S` attains
`(r - S % r) • g (S / r) + (S % r) • g (S / r + 1)` if and only if `v` is balanced. -/
theorem IsStrictDiscreteConvex.sum_eq_nsmul_div_mod_iff {g : ℕ → G}
    (hg : IsStrictDiscreteConvex g) {S : ℕ} (hr : 0 < r) {v : Fin r → ℕ}
    (hv : ∑ k : Fin r, v k = S) :
    ∑ i : Fin r, g (v i) =
      (r - S % r) • g (S / r) + (S % r) • g (S / r + 1) ↔ IsBalancedFin v := by
  rw [← sum_map_balancedFinTuple hr S g]
  exact hg.sum_eq_iff_isBalancedFin hv (sum_balancedFinTuple hr S)
    (isBalancedFin_balancedFinTuple r S)

end DiscreteConvexSeparableExtrema

private lemma pow_second_diff_eq {R : Type*} [Ring R] {q : R} (k : ℕ) :
    q ^ (k + 2) + q ^ k - (q ^ (k + 1) + q ^ (k + 1)) = q ^ k * (1 - q) ^ 2 := by
  have h1 : q ^ k * (1 - q) = q ^ k - q ^ (k + 1) := by
    rw [mul_sub, mul_one, ← pow_succ]
  calc q ^ (k + 2) + q ^ k - (q ^ (k + 1) + q ^ (k + 1))
      = (q ^ k - q ^ (k + 1)) - (q ^ (k + 1) - q ^ (k + 2)) := by
        simp only [sub_eq_add_neg, neg_add_rev, neg_neg]; ac_rfl
    _ = (q ^ k - q ^ (k + 1)) * 1 - (q ^ k - q ^ (k + 1)) * q := by
        rw [mul_one, sub_mul, ← pow_succ, ← pow_succ]
    _ = (q ^ k - q ^ (k + 1)) * (1 - q) := (mul_sub _ 1 q).symm
    _ = q ^ k * (1 - q) ^ 2 := by rw [← h1, sq, mul_assoc]

section GeometricInstances

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Over a linearly ordered strict ring `R`, the geometric sequence `fun k : ℕ ↦ q ^ k` is
discretely convex whenever `0 ≤ q`. -/
theorem isDiscreteConvex_pow {q : R} (hq : 0 ≤ q) :
    IsDiscreteConvex fun k : ℕ ↦ q ^ k := by
  intro k
  refine sub_nonneg.mp ?_
  rw [pow_second_diff_eq]
  exact mul_nonneg (pow_nonneg hq k) (sq_nonneg (1 - q))

/-- Over a linearly ordered strict ring `R`, the geometric sequence `fun k : ℕ ↦ q ^ k` is strictly
discretely convex whenever `0 < q` and `q ≠ 1`. -/
theorem isStrictDiscreteConvex_pow {q : R} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    IsStrictDiscreteConvex fun k : ℕ ↦ q ^ k := by
  intro k
  refine sub_pos.mp ?_
  rw [pow_second_diff_eq]
  exact mul_pos (pow_pos hq0 k) (sq_pos_of_ne_zero (sub_ne_zero.mpr hq1.symm))

end GeometricInstances

private lemma affine_second_diff_eq {R : Type*} [Semiring R] (a b : R) (k : ℕ) :
    (a * ((k + 1 : ℕ) : R) + b) + (a * ((k + 1 : ℕ) : R) + b) =
      (a * ((k + 2 : ℕ) : R) + b) + (a * (k : R) + b) := by
  have h2 : ((k + 2 : ℕ) : R) = (k : R) + 1 + 1 := by
    rw [show k + 2 = (k + 1) + 1 from rfl, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  rw [Nat.cast_add, Nat.cast_one, h2, mul_add, mul_add, mul_add]
  ac_rfl

section AffineInstances

variable {R : Type*} [Semiring R] [PartialOrder R]

/-- Over any partially ordered semiring `R`, every affine sequence `fun k : ℕ ↦ a * (k : R) + b`
is discretely convex. -/
theorem isDiscreteConvex_affine (a b : R) :
    IsDiscreteConvex fun k : ℕ ↦ a * (k : R) + b :=
  fun k ↦ le_of_eq (affine_second_diff_eq a b k)

/-- Over any partially ordered semiring `R`, no affine sequence `fun k : ℕ ↦ a * (k : R) + b` is
strictly discretely convex. -/
theorem not_isStrictDiscreteConvex_affine (a b : R) :
    ¬ IsStrictDiscreteConvex fun k : ℕ ↦ a * (k : R) + b := by
  intro h
  have h0 := h 0
  rw [affine_second_diff_eq a b 0] at h0
  exact lt_irrefl _ h0

end AffineInstances

section SeparationAndSharpnessWitnesses

/-- The integer quadratic sequence `fun k : ℕ ↦ (k : ℤ) ^ 2` is strictly discretely convex. -/
theorem isStrictDiscreteConvex_sq_int :
    IsStrictDiscreteConvex fun k : ℕ ↦ (k : ℤ) ^ 2 := by
  intro k
  refine sub_pos.mp ?_
  dsimp only
  have hid : ((k + 2 : ℕ) : ℤ) ^ 2 + (k : ℤ) ^ 2 -
      (((k + 1 : ℕ) : ℤ) ^ 2 + ((k + 1 : ℕ) : ℤ) ^ 2) = 2 := by push_cast; ring
  rw [hid]
  decide

/-- Negative witness: the concave quadratic sequence `fun k : ℕ ↦ -((k : ℤ) ^ 2)` is not
discretely convex. -/
theorem not_isDiscreteConvex_neg_sq :
    ¬ IsDiscreteConvex fun k : ℕ ↦ -((k : ℤ) ^ 2) := by
  intro h
  have h0 := h 0
  norm_num at h0

/-- Sharpness witness on `Fin 3` at fixed sum `S = 4`: for the discretely convex affine sequence
`fun k : ℕ ↦ (2 : ℤ) * (k : ℤ) + 1`, the non-balanced tuple `![4, 0, 0]` of sum `4` attains the
same separable sum `11` as `balancedFinTuple 3 4`, showing `IsStrictDiscreteConvex` cannot be
relaxed to `IsDiscreteConvex` in `IsStrictDiscreteConvex.sum_eq_iff_isBalancedFin`. -/
theorem exists_not_isBalancedFin_sum_affine_eq :
    ∃ v : Fin 3 → ℕ,
      ∑ i : Fin 3, v i = 4 ∧
      ¬ IsBalancedFin v ∧
      IsDiscreteConvex (fun k : ℕ ↦ (2 : ℤ) * (k : ℤ) + 1) ∧
      ∑ i : Fin 3, ((2 : ℤ) * (v i : ℤ) + 1) =
        ∑ i : Fin 3, ((2 : ℤ) * (balancedFinTuple 3 4 i : ℤ) + 1) :=
  ⟨![4, 0, 0], by decide, by rw [isBalancedFin_iff]; decide, isDiscreteConvex_affine 2 1,
    by decide⟩

/-- Negative witness: for `2 ≤ r` and `2 ≤ S`, `∑ i, (v i) ^ 2` fails
`IsStrictBalancingMonotoneOn S`. -/
theorem not_isStrictBalancingMonotoneOn_sum_sq {r S : ℕ} (hr : 2 ≤ r) (hS : 2 ≤ S) :
    ¬ IsStrictBalancingMonotoneOn S (fun v : Fin r → ℕ ↦ ∑ i : Fin r, (v i) ^ 2) :=
  fun h ↦ not_isBalancingMonotoneOn_sum_sq hr hS
    (h.isBalancingMonotoneOn (isPermInvariant_sum_sq r))

/-- Negative witness: for `2 ≤ r`, `∑ i, (v i) ^ 2` is not strictly balancing-monotone. -/
theorem not_isStrictBalancingMonotone_sum_sq {r : ℕ} (hr : 2 ≤ r) :
    ¬ IsStrictBalancingMonotone (fun v : Fin r → ℕ ↦ ∑ i : Fin r, (v i) ^ 2) :=
  fun h ↦ not_isStrictBalancingMonotoneOn_sum_sq hr (le_refl 2) (h 2)

/-- Positive `[Nontrivial]` witness for `IsStrictBalancingMonotoneOn`. -/
theorem exists_nontrivial_isStrictBalancingMonotoneOn :
    ∃ (r S : ℕ) (F : (Fin r → ℕ) → ℕ), Nontrivial (Fin r) ∧ IsStrictBalancingMonotoneOn S F :=
  ⟨3, 4, fun v ↦ Nat.multinomial Finset.univ v, inferInstance,
    isStrictBalancingMonotone_multinomial 3 4⟩

/-- Negative `[Nontrivial]` witness for `IsStrictBalancingMonotoneOn`. -/
theorem exists_nontrivial_not_isStrictBalancingMonotoneOn :
    ∃ (r S : ℕ) (F : (Fin r → ℕ) → ℕ), Nontrivial (Fin r) ∧ ¬ IsStrictBalancingMonotoneOn S F :=
  ⟨3, 4, fun v ↦ ∑ i, (v i) ^ 2, inferInstance,
    not_isStrictBalancingMonotoneOn_sum_sq (by decide) (by decide)⟩

/-- Positive `[Nontrivial]` witness for `IsStrictBalancingMonotone`. -/
theorem exists_nontrivial_isStrictBalancingMonotone :
    ∃ (r : ℕ) (F : (Fin r → ℕ) → ℕ), Nontrivial (Fin r) ∧ IsStrictBalancingMonotone F :=
  ⟨3, fun v ↦ Nat.multinomial Finset.univ v, inferInstance,
    isStrictBalancingMonotone_multinomial 3⟩

/-- Negative `[Nontrivial]` witness for `IsStrictBalancingMonotone`. -/
theorem exists_nontrivial_not_isStrictBalancingMonotone :
    ∃ (r : ℕ) (F : (Fin r → ℕ) → ℕ), Nontrivial (Fin r) ∧ ¬ IsStrictBalancingMonotone F :=
  ⟨3, fun v ↦ ∑ i, (v i) ^ 2, inferInstance, not_isStrictBalancingMonotone_sum_sq (by decide)⟩

end SeparationAndSharpnessWitnesses
