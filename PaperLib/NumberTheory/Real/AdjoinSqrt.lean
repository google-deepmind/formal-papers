module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import PaperLib.NumberTheory.Real.Irrational
import TauCeti.Algebra.Field.Subfield.Quadratic

/-!
# Real Quadratic Radical Extensions and Prime-Root Towers

Given a subfield `F` of `ℝ` and a nonnegative element `r ∈ F` whose real square root `√r` does not
lie in `F`, the set `{a + b * √r | a, b ∈ F}` forms a subfield `F.adjoinSqrt hrF hr0 hd` of `ℝ`
equal to the subfield closure of `F ∪ {√r}` and having unique `F`-coordinates `(a, b)`. Iterating
this construction along any finite set `S` of prime numbers produces a subfield tower `F_S ⊆ ℝ`
that contains the square roots of precisely those squarefree natural numbers whose prime factors
all belong to `S`. Inducting along these prime-root towers yields the `ℚ`-linear independence of
the `2 ^ |S|` squarefree radical products `T ↦ √(∏ q ∈ T, q)` for `T ⊆ S`.

## Main declarations

* `Subfield.right_eq_zero_of_add_mul_sqrt_eq_zero`,
  `Subfield.left_eq_zero_of_add_mul_sqrt_eq_zero`, `Subfield.add_mul_sqrt_eq_zero_iff`,
  `Subfield.add_mul_sqrt_eq_iff`: uniqueness of `F`-linear coordinates in `{a + b * √r | a, b ∈ F}`
  when `√r ∉ F`.
* `Subfield.sq_sub_mul_sq_eq_zero_iff`, `Subfield.inv_add_mul_sqrt`: nonvanishing of the quadratic
  norm `a ^ 2 - b ^ 2 * r` and explicit rationalized inverse of `a + b * √r`.
* `Subfield.adjoinSqrt`, `Subfield.mem_adjoinSqrt_iff`, `Subfield.le_adjoinSqrt`,
  `Subfield.subset_adjoinSqrt`, `Subfield.sqrt_mem_adjoinSqrt`, `Subfield.adjoinSqrt_eq_closure`:
  the quadratic extension subfield `F(√r) ⊆ ℝ` and its universal closure characterization.
* `Subfield.adjoinSqrtNat`, `Subfield.adjoinSqrtNat_def`, `Subfield.mem_adjoinSqrtNat_iff`,
  `Subfield.le_adjoinSqrtNat`, `Subfield.subset_adjoinSqrtNat`, `Subfield.sqrt_mem_adjoinSqrtNat`,
  `Subfield.adjoinSqrtNat_eq_closure`: specialization of `Subfield.adjoinSqrt` to natural radicands
  `d : ℕ`.
* `Subfield.sqrt_natCast_notMem_of_prime_notMem`,
  `Subfield.prime_dvd_of_squarefree_of_sqrt_mem_adjoinSqrtNat`: non-membership of `√p` in `F` for a
  prime `p ∉ S` and squarefree radical descent across a prime quadratic step `F(√p) / F`.
* `Real.sqrt_prod_natCast`, `Real.sqrt_prod_mem_of_subset`, `Real.exists_subfield_of_primes`,
  `Real.exists_subfield_sqrt_primes_iff`: prime-root subfield towers controlling squarefree square
  roots in `ℝ`.
* `Real.sum_powerset_insert_sqrt_prod`, `Real.eq_zero_of_sum_powerset_sqrt_prod_eq_zero`,
  `Real.linearIndependent_sqrt_prod_powerset`: `ℚ`-linear independence of subset-product square
  roots over a finite set of primes.
-/

public section

namespace Subfield

/-- If `F` is a subfield of `ℝ` with `√r ∉ F`, then `a + b * √r = 0` with `a, b ∈ F` forces
`b = 0`. -/
theorem right_eq_zero_of_add_mul_sqrt_eq_zero {F : Subfield ℝ} {r : ℝ} (hd : √r ∉ F)
    {a b : ℝ} (ha : a ∈ F) (hb : b ∈ F) (h : a + b * √r = 0) : b = 0 := by
  by_contra hne
  apply hd
  have hsqrt : √r = -a / b := by
    rw [eq_div_iff hne]
    calc √r * b = a + b * √r - a := by ring
      _ = 0 - a := by rw [h]
      _ = -a := zero_sub a
  rw [hsqrt]
  exact F.div_mem (F.neg_mem ha) hb

/-- If `F` is a subfield of `ℝ` with `√r ∉ F`, then `a + b * √r = 0` with `a, b ∈ F` forces
`a = 0`. -/
theorem left_eq_zero_of_add_mul_sqrt_eq_zero {F : Subfield ℝ} {r : ℝ} (hd : √r ∉ F)
    {a b : ℝ} (ha : a ∈ F) (hb : b ∈ F) (h : a + b * √r = 0) : a = 0 := by
  have hb0 : b = 0 := right_eq_zero_of_add_mul_sqrt_eq_zero hd ha hb h
  simpa [hb0] using h

/-- For a subfield `F` of `ℝ` with `√r ∉ F` and `a, b ∈ F`, the linear combination `a + b * √r`
vanishes if and only if both `a = 0` and `b = 0`. -/
theorem add_mul_sqrt_eq_zero_iff {F : Subfield ℝ} {r : ℝ} (hd : √r ∉ F) {a b : ℝ}
    (ha : a ∈ F) (hb : b ∈ F) : a + b * √r = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ⟨left_eq_zero_of_add_mul_sqrt_eq_zero hd ha hb h,
    right_eq_zero_of_add_mul_sqrt_eq_zero hd ha hb h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩
  simp

/-- Elements of the form `a + b * √r` with `a, b ∈ F` have unique `F`-coordinates whenever
`√r ∉ F`. -/
theorem add_mul_sqrt_eq_iff {F : Subfield ℝ} {r : ℝ} (hd : √r ∉ F) {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ∈ F) (hb₁ : b₁ ∈ F) (ha₂ : a₂ ∈ F) (hb₂ : b₂ ∈ F) :
    a₁ + b₁ * √r = a₂ + b₂ * √r ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  rw [← sub_eq_zero, show a₁ + b₁ * √r - (a₂ + b₂ * √r) = (a₁ - a₂) + (b₁ - b₂) * √r by ring,
    add_mul_sqrt_eq_zero_iff hd (F.sub_mem ha₁ ha₂) (F.sub_mem hb₁ hb₂), sub_eq_zero, sub_eq_zero]

/-- For `0 ≤ r`, `√r ∉ F`, and `a, b ∈ F`, the norm `a ^ 2 - b ^ 2 * r` vanishes if and only if
`a = 0` and `b = 0`. -/
theorem sq_sub_mul_sq_eq_zero_iff {F : Subfield ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hd : √r ∉ F)
    {a b : ℝ} (ha : a ∈ F) (hb : b ∈ F) : a ^ 2 - b ^ 2 * r = 0 ↔ a = 0 ∧ b = 0 := by
  have hfac : a ^ 2 - b ^ 2 * r = (a + b * √r) * (a + (-b) * √r) := by
    calc a ^ 2 - b ^ 2 * r
      _ = a ^ 2 - b ^ 2 * (√r * √r) := by rw [Real.mul_self_sqrt hr0]
      _ = (a + b * √r) * (a + (-b) * √r) := by ring
  rw [hfac, mul_eq_zero, add_mul_sqrt_eq_zero_iff hd ha hb,
    add_mul_sqrt_eq_zero_iff hd ha (F.neg_mem hb), neg_eq_zero, or_self]

/-- Explicit `F`-coordinate formula for `(a + b * √r)⁻¹` in `ℝ` when `0 ≤ r`, `√r ∉ F`, and
`a, b ∈ F` (valid at `(0, 0)` as well since both sides evaluate to `0`). -/
theorem inv_add_mul_sqrt {F : Subfield ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hd : √r ∉ F) {a b : ℝ}
    (ha : a ∈ F) (hb : b ∈ F) :
    (a + b * √r)⁻¹ = a / (a ^ 2 - b ^ 2 * r) + (-b / (a ^ 2 - b ^ 2 * r)) * √r := by
  rcases eq_or_ne (a + b * √r) 0 with h0 | hne
  · obtain ⟨rfl, rfl⟩ := (add_mul_sqrt_eq_zero_iff hd ha hb).mp h0
    simp
  · have hden : a ^ 2 - b ^ 2 * r ≠ 0 := by
      rw [ne_eq, sq_sub_mul_sq_eq_zero_iff hr0 hd ha hb, ← add_mul_sqrt_eq_zero_iff hd ha hb]
      exact hne
    apply inv_eq_of_mul_eq_one_right
    calc (a + b * √r) * (a / (a ^ 2 - b ^ 2 * r) + (-b / (a ^ 2 - b ^ 2 * r)) * √r)
      _ = (a ^ 2 - b ^ 2 * (√r * √r)) / (a ^ 2 - b ^ 2 * r) := by ring
      _ = (a ^ 2 - b ^ 2 * r) / (a ^ 2 - b ^ 2 * r) := by rw [Real.mul_self_sqrt hr0]
      _ = 1 := div_self hden

/-- The quadratic radical extension subfield `F(√r) = {a + b * √r | a, b ∈ F}` of `ℝ` obtained by
adjoining `√r` to a subfield `F ⊆ ℝ` for `0 ≤ r`, `r ∈ F`, and `√r ∉ F`. -/
noncomputable def adjoinSqrt (F : Subfield ℝ) {r : ℝ} (hrF : r ∈ F) (hr0 : 0 ≤ r)
    (hd : √r ∉ F) : Subfield ℝ where
  carrier := {x : ℝ | ∃ a ∈ F, ∃ b ∈ F, x = a + b * √r}
  mul_mem' := by
    rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    refine ⟨a₁ * a₂ + b₁ * b₂ * r,
      F.add_mem (F.mul_mem ha₁ ha₂) (F.mul_mem (F.mul_mem hb₁ hb₂) hrF),
      a₁ * b₂ + b₁ * a₂,
      F.add_mem (F.mul_mem ha₁ hb₂) (F.mul_mem hb₁ ha₂), ?_⟩
    calc (a₁ + b₁ * √r) * (a₂ + b₂ * √r)
      _ = a₁ * a₂ + b₁ * b₂ * (√r * √r) + (a₁ * b₂ + b₁ * a₂) * √r := by ring
      _ = a₁ * a₂ + b₁ * b₂ * r + (a₁ * b₂ + b₁ * a₂) * √r := by rw [Real.mul_self_sqrt hr0]
  one_mem' := ⟨1, F.one_mem, 0, F.zero_mem, by ring⟩
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
    exact ⟨a₁ + a₂, F.add_mem ha₁ ha₂, b₁ + b₂, F.add_mem hb₁ hb₂, by ring⟩
  zero_mem' := ⟨0, F.zero_mem, 0, F.zero_mem, by ring⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨-a, F.neg_mem ha, -b, F.neg_mem hb, by ring⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hden : a ^ 2 - b ^ 2 * r ∈ F :=
      F.sub_mem (F.pow_mem ha 2) (F.mul_mem (F.pow_mem hb 2) hrF)
    exact ⟨a / (a ^ 2 - b ^ 2 * r), F.div_mem ha hden,
      -b / (a ^ 2 - b ^ 2 * r), F.div_mem (F.neg_mem hb) hden,
      inv_add_mul_sqrt hr0 hd ha hb⟩

/-- Membership in `F.adjoinSqrt hrF hr0 hd` is decomposition as `a + b * √r` with `a, b ∈ F`. -/
@[simp, grind =]
theorem mem_adjoinSqrt_iff {F : Subfield ℝ} {r : ℝ} {hrF : r ∈ F} {hr0 : 0 ≤ r}
    (hd : √r ∉ F) {x : ℝ} :
    x ∈ F.adjoinSqrt hrF hr0 hd ↔ ∃ a ∈ F, ∃ b ∈ F, x = a + b * √r :=
  Iff.refl (x ∈ F.adjoinSqrt hrF hr0 hd)

/-- Every subfield `F ⊆ ℝ` is contained in its quadratic radical extension
`F.adjoinSqrt hrF hr0 hd`. -/
theorem le_adjoinSqrt (F : Subfield ℝ) {r : ℝ} (hrF : r ∈ F) (hr0 : 0 ≤ r) (hd : √r ∉ F) :
    F ≤ F.adjoinSqrt hrF hr0 hd :=
  fun x hx ↦ (mem_adjoinSqrt_iff (hrF := hrF) (hr0 := hr0) hd).mpr ⟨x, hx, 0, F.zero_mem, by ring⟩

/-- Every element of `F` belongs to `F.adjoinSqrt hrF hr0 hd`. -/
theorem subset_adjoinSqrt (F : Subfield ℝ) {r : ℝ} (hrF : r ∈ F) (hr0 : 0 ≤ r) (hd : √r ∉ F)
    {x : ℝ} (hx : x ∈ F) : x ∈ F.adjoinSqrt hrF hr0 hd :=
  le_adjoinSqrt F hrF hr0 hd hx

/-- The adjoined square root `√r` belongs to `F.adjoinSqrt hrF hr0 hd`. -/
theorem sqrt_mem_adjoinSqrt (F : Subfield ℝ) {r : ℝ} (hrF : r ∈ F) (hr0 : 0 ≤ r)
    (hd : √r ∉ F) : √r ∈ F.adjoinSqrt hrF hr0 hd :=
  (mem_adjoinSqrt_iff (hrF := hrF) (hr0 := hr0) hd).mpr ⟨0, F.zero_mem, 1, F.one_mem, by ring⟩

/-- `F.adjoinSqrt hrF hr0 hd` coincides with the subfield closure of `F ∪ {√r}` in `ℝ`. -/
theorem adjoinSqrt_eq_closure (F : Subfield ℝ) {r : ℝ} (hrF : r ∈ F) (hr0 : 0 ≤ r)
    (hd : √r ∉ F) : F.adjoinSqrt hrF hr0 hd = Subfield.closure ((F : Set ℝ) ∪ {√r}) := by
  refine le_antisymm (fun x hx ↦ ?_)
    (Subfield.closure_le.mpr (Set.union_subset (le_adjoinSqrt F hrF hr0 hd)
      (Set.singleton_subset_iff.mpr (sqrt_mem_adjoinSqrt F hrF hr0 hd))))
  rcases (mem_adjoinSqrt_iff (hrF := hrF) (hr0 := hr0) hd).mp hx with ⟨a, ha, b, hb, rfl⟩
  exact add_mem (Subfield.subset_closure (Set.mem_union_left _ ha))
    (mul_mem (Subfield.subset_closure (Set.mem_union_left _ hb))
      (Subfield.subset_closure (Set.mem_union_right _ (Set.mem_singleton √r))))

/-- Specialization of `Subfield.adjoinSqrt` adjoining `√d` for a natural number `d : ℕ` with
`√(d : ℝ) ∉ F`. -/
noncomputable def adjoinSqrtNat (F : Subfield ℝ) (d : ℕ) (hd : √(d : ℝ) ∉ F) : Subfield ℝ :=
  F.adjoinSqrt (natCast_mem F d) d.cast_nonneg hd

/-- Definitional unfolding of `Subfield.adjoinSqrtNat` in terms of `Subfield.adjoinSqrt`. -/
theorem adjoinSqrtNat_def (F : Subfield ℝ) (d : ℕ) (hd : √(d : ℝ) ∉ F) :
    F.adjoinSqrtNat d hd = F.adjoinSqrt (natCast_mem F d) d.cast_nonneg hd :=
  Eq.refl (F.adjoinSqrtNat d hd)

/-- Membership in `F.adjoinSqrtNat d hd` is decomposition as `a + b * √d` with `a, b ∈ F`. -/
@[simp, grind =]
theorem mem_adjoinSqrtNat_iff {F : Subfield ℝ} {d : ℕ} (hd : √(d : ℝ) ∉ F) {x : ℝ} :
    x ∈ F.adjoinSqrtNat d hd ↔ ∃ a ∈ F, ∃ b ∈ F, x = a + b * √(d : ℝ) :=
  mem_adjoinSqrt_iff (hrF := natCast_mem F d) (hr0 := d.cast_nonneg) hd

/-- Every subfield `F ⊆ ℝ` is contained in `F.adjoinSqrtNat d hd`. -/
theorem le_adjoinSqrtNat (F : Subfield ℝ) (d : ℕ) (hd : √(d : ℝ) ∉ F) :
    F ≤ F.adjoinSqrtNat d hd :=
  le_adjoinSqrt F (natCast_mem F d) d.cast_nonneg hd

/-- Every element of `F` belongs to `F.adjoinSqrtNat d hd`. -/
theorem subset_adjoinSqrtNat (F : Subfield ℝ) (d : ℕ) (hd : √(d : ℝ) ∉ F) {x : ℝ}
    (hx : x ∈ F) : x ∈ F.adjoinSqrtNat d hd :=
  subset_adjoinSqrt F (natCast_mem F d) d.cast_nonneg hd hx

/-- The square root `√(d : ℝ)` belongs to `F.adjoinSqrtNat d hd`. -/
theorem sqrt_mem_adjoinSqrtNat (F : Subfield ℝ) (d : ℕ) (hd : √(d : ℝ) ∉ F) :
    √(d : ℝ) ∈ F.adjoinSqrtNat d hd :=
  sqrt_mem_adjoinSqrt F (natCast_mem F d) d.cast_nonneg hd

/-- `F.adjoinSqrtNat d hd` coincides with the subfield closure of `F ∪ {√(d : ℝ)}` in `ℝ`. -/
theorem adjoinSqrtNat_eq_closure (F : Subfield ℝ) (d : ℕ) (hd : √(d : ℝ) ∉ F) :
    F.adjoinSqrtNat d hd = Subfield.closure ((F : Set ℝ) ∪ {√(d : ℝ)}) :=
  adjoinSqrt_eq_closure F (natCast_mem F d) d.cast_nonneg hd

/-- Let `F` be a subfield of `ℝ` and `S ⊆ ℕ` a set such that every square-free natural number `n`
with `√(n : ℝ) ∈ F` has all its prime divisors in `S`. For any prime `p ∉ S`, `√(p : ℝ) ∉ F`. -/
theorem sqrt_natCast_notMem_of_prime_notMem {F : Subfield ℝ} {S : Set ℕ} {p : ℕ}
    (hp : p.Prime) (hpS : p ∉ S)
    (hF : ∀ n : ℕ, Squarefree n → √(n : ℝ) ∈ F → ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S) :
    √(p : ℝ) ∉ F :=
  fun h ↦ hpS (hF p hp.squarefree h p hp dvd_rfl)

/-- Let `F` be a subfield of `ℝ` and `S ⊆ ℕ` a set. If `p ∉ S` is prime with `√(p : ℝ) ∉ F` and
every square-free `n : ℕ` with `√(n : ℝ) ∈ F` has all its prime divisors in `S`, then every
square-free `n : ℕ` with `√(n : ℝ) ∈ F.adjoinSqrtNat p hd` has all its prime divisors in
`insert p S`. -/
theorem prime_dvd_of_squarefree_of_sqrt_mem_adjoinSqrtNat {F : Subfield ℝ} {S : Set ℕ}
    {p : ℕ} (hp : p.Prime) (hpS : p ∉ S)
    (hF : ∀ n : ℕ, Squarefree n → √(n : ℝ) ∈ F → ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S)
    (hd : √(p : ℝ) ∉ F) {n : ℕ} (hn : Squarefree n)
    (hnF : √(n : ℝ) ∈ F.adjoinSqrtNat p hd) {q : ℕ} (hq : q.Prime) (hqn : q ∣ n) :
    q ∈ insert p S := by
  rcases (mem_adjoinSqrtNat_iff hd).mp hnF with ⟨a, ha, b, hb, h⟩
  have hp2 : √(p : ℝ) ^ 2 ∈ F := by
    rw [Real.sq_sqrt p.cast_nonneg]
    exact natCast_mem F p
  have hn2 : (a + b * √(p : ℝ)) ^ 2 ∈ F := by
    rw [← h, Real.sq_sqrt n.cast_nonneg]
    exact natCast_mem F n
  rcases mul_eq_zero.mp ((TauCeti.add_mul_sq_mem_iff_mul_eq_zero hp2 hd ha hb).mp hn2) with
    rfl | rfl
  · rw [zero_add] at h
    by_cases hpn : p ∣ n
    · rcases hpn with ⟨m, rfl⟩
      have hm_sq : Squarefree m := hn.of_mul_right
      have hsqrt_m : √(m : ℝ) = b := by
        have hp_pos : (0 : ℝ) < √(p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)
        apply mul_right_cancel₀ hp_pos.ne'
        rw [← Real.sqrt_mul m.cast_nonneg, mul_comm (m : ℝ) p, ← Nat.cast_mul, h]
      rcases hq.dvd_mul.mp hqn with hqp | hqm
      · obtain rfl : q = p := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
        exact Set.mem_insert q S
      · exact Set.mem_insert_of_mem p (hF m hm_sq (hsqrt_m ▸ hb) q hq hqm)
    · exfalso
      have hcop : p.Coprime n := hp.coprime_iff_not_dvd.mpr hpn
      have hpn_sq : Squarefree (p * n) := Nat.squarefree_mul_iff.mpr ⟨hcop, hp.squarefree, hn⟩
      have hsqrt_pn : √((p * n : ℕ) : ℝ) = b * p := by
        rw [Nat.cast_mul, Real.sqrt_mul p.cast_nonneg, h]
        calc √(p : ℝ) * (b * √(p : ℝ))
          _ = b * (√(p : ℝ) * √(p : ℝ)) := by ring
          _ = b * p := by rw [Real.mul_self_sqrt p.cast_nonneg]
      exact hpS (hF (p * n) hpn_sq (hsqrt_pn ▸ F.mul_mem hb (natCast_mem F p)) p hp
        (dvd_mul_right p n))
  · rw [zero_mul, add_zero] at h
    exact Set.mem_insert_of_mem p (hF n hn (h ▸ ha) q hq hqn)

end Subfield

namespace Real

/-- The real square root of the product of a finite set of natural numbers equals the product of
their real square roots. -/
theorem sqrt_prod_natCast (T : Finset ℕ) : √(∏ q ∈ T, q : ℕ) = ∏ q ∈ T, √(q : ℝ) := by
  rw [Nat.cast_prod, Real.sqrt_prod _ fun _ _ ↦ Nat.cast_nonneg _]

/-- If a subfield `F ⊆ ℝ` contains `√(p : ℝ)` for every `p ∈ S`, then `√(∏ q ∈ T, q)` lies in `F`
for every subset `T ⊆ S`. -/
theorem sqrt_prod_mem_of_subset {F : Subfield ℝ} {S T : Finset ℕ}
    (hFS : ∀ p ∈ S, √(p : ℝ) ∈ F) (hTS : T ⊆ S) : √(∏ q ∈ T, q : ℕ) ∈ F := by
  rw [sqrt_prod_natCast]
  exact prod_mem fun q hq ↦ hFS q (hTS hq)

/-- For every finite set `S` of prime numbers, there exists a subfield `F ⊆ ℝ` containing
`√(p : ℝ)` for all `p ∈ S` such that every squarefree `n : ℕ` with `√(n : ℝ) ∈ F` has all its
prime divisors in `S`. -/
theorem exists_subfield_of_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ F : Subfield ℝ, (∀ p ∈ S, √(p : ℝ) ∈ F) ∧
      ∀ n : ℕ, Squarefree n → √(n : ℝ) ∈ F → ∀ q : ℕ, q.Prime → q ∣ n → q ∈ S := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⊥, by simp, fun n hn hnF q hq hqn ↦ ?_⟩
    obtain rfl : n = 1 := hn.eq_one_of_sqrt_mem_bot hnF
    exact (hq.not_dvd_one hqn).elim
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    obtain ⟨F, hFS, hF⟩ := ih (fun q hq ↦ hS q (Finset.mem_insert_of_mem hq))
    have hpS' : p ∉ (S : Set ℕ) := Finset.mem_coe.not.mpr hpS
    have hF' : ∀ n : ℕ, Squarefree n → √(n : ℝ) ∈ F →
        ∀ q : ℕ, q.Prime → q ∣ n → q ∈ (S : Set ℕ) :=
      fun n hn hnF q hq hqn ↦ Finset.mem_coe.mpr (hF n hn hnF q hq hqn)
    have hpF : √(p : ℝ) ∉ F := Subfield.sqrt_natCast_notMem_of_prime_notMem hp hpS' hF'
    refine ⟨F.adjoinSqrtNat p hpF, ?_, fun n hn hnF q hq hqn ↦ by
      rw [← Finset.mem_coe, Finset.coe_insert]
      exact Subfield.prime_dvd_of_squarefree_of_sqrt_mem_adjoinSqrtNat hp hpS' hF' hpF hn hnF
        hq hqn⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact F.sqrt_mem_adjoinSqrtNat q hpF
    · exact F.subset_adjoinSqrtNat p hpF (hFS q hqS)

/-- For every finite set `S` of prime numbers, there exists a subfield `F ⊆ ℝ` containing
`√(p : ℝ)` for all `p ∈ S` such that for any squarefree `n : ℕ`, `√(n : ℝ) ∈ F` if and only if
`n.primeFactors ⊆ S`. -/
theorem exists_subfield_sqrt_primes_iff (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ F : Subfield ℝ, (∀ p ∈ S, √(p : ℝ) ∈ F) ∧
      ∀ ⦃n : ℕ⦄, Squarefree n → (√(n : ℝ) ∈ F ↔ n.primeFactors ⊆ S) := by
  obtain ⟨F, hFS, hF⟩ := exists_subfield_of_primes S hS
  refine ⟨F, hFS, fun n hn ↦ ⟨fun hnF q hq ↦ ?_, fun hnS ↦ ?_⟩⟩
  · exact hF n hn hnF q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)
  · rw [← Nat.prod_primeFactors_of_squarefree hn]
    exact sqrt_prod_mem_of_subset hFS hnS

/-- Splitting a powerset linear combination of subset-product square roots over `insert p S` (for
`p ∉ S`) into its `S`-powerset component and its `√(p : ℝ)`-multiple component. -/
theorem sum_powerset_insert_sqrt_prod {S : Finset ℕ} {p : ℕ} (hpS : p ∉ S)
    (c : Finset ℕ → ℚ) :
    ∑ T ∈ (insert p S).powerset, (c T : ℝ) * √(∏ q ∈ T, q : ℕ) =
      (∑ T ∈ S.powerset, (c T : ℝ) * √(∏ q ∈ T, q : ℕ)) +
        (∑ T ∈ S.powerset, (c (insert p T) : ℝ) * √(∏ q ∈ T, q : ℕ)) * √(p : ℝ) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hpT : p ∉ T := fun h ↦ hpS (Finset.mem_powerset.mp hT h)
      rw [Finset.prod_insert hpT, Nat.cast_mul, Real.sqrt_mul p.cast_nonneg]
      ring
    · intro T₁ hT₁ T₂ hT₂ h_eq
      have hpT₁ : p ∉ T₁ := fun h ↦ hpS (Finset.mem_powerset.mp hT₁ h)
      have hpT₂ : p ∉ T₂ := fun h ↦ hpS (Finset.mem_powerset.mp hT₂ h)
      rw [← Finset.erase_insert hpT₁, h_eq, Finset.erase_insert hpT₂]
  · rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    rcases Finset.mem_image.mp hT₂ with ⟨T₀, _, rfl⟩
    exact hpS (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self p T₀))

/-- If `S` is a finite set of prime numbers and a `ℚ`-linear combination of `√(∏ q ∈ U, q)` over
`U ∈ S.powerset` vanishes in `ℝ`, then every coefficient `c T` for `T ∈ S.powerset` vanishes. -/
theorem eq_zero_of_sum_powerset_sqrt_prod_eq_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {c : Finset ℕ → ℚ} (hc : ∑ U ∈ S.powerset, (c U : ℝ) * √(∏ q ∈ U, q : ℕ) = 0)
    {T : Finset ℕ} (hT : T ∈ S.powerset) : c T = 0 := by
  induction S using Finset.induction_on generalizing c T with
  | empty =>
    rcases Finset.subset_empty.mp (Finset.mem_powerset.mp hT) with rfl
    simpa using hc
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨F, hFS, hF⟩ := exists_subfield_of_primes S hS'
    have hpF : √(p : ℝ) ∉ F :=
      Subfield.sqrt_natCast_notMem_of_prime_notMem (S := (S : Set ℕ)) hp
        (Finset.mem_coe.not.mpr hpS)
        (fun n hn hnF q hq hqn ↦ Finset.mem_coe.mpr (hF n hn hnF q hq hqn))
    rw [sum_powerset_insert_sqrt_prod hpS] at hc
    have hu_mem : ∑ U ∈ S.powerset, (c U : ℝ) * √(∏ q ∈ U, q : ℕ) ∈ F :=
      sum_mem fun U hU ↦ F.mul_mem (SubfieldClass.ratCast_mem F (c U))
        (sqrt_prod_mem_of_subset hFS (Finset.mem_powerset.mp hU))
    have hv_mem : ∑ U ∈ S.powerset, (c (insert p U) : ℝ) * √(∏ q ∈ U, q : ℕ) ∈ F :=
      sum_mem fun U hU ↦ F.mul_mem (SubfieldClass.ratCast_mem F (c (insert p U)))
        (sqrt_prod_mem_of_subset hFS (Finset.mem_powerset.mp hU))
    obtain ⟨hu0, hv0⟩ := (Subfield.add_mul_sqrt_eq_zero_iff hpF hu_mem hv_mem).mp hc
    rw [Finset.powerset_insert, Finset.mem_union, Finset.mem_image] at hT
    rcases hT with hTS | ⟨T₀, hT₀, rfl⟩
    · exact ih hS' hu0 hTS
    · exact ih (c := fun T' ↦ c (insert p T')) hS' hv0 hT₀

/-- For any finite set `S` of prime numbers, the `2 ^ |S|` squarefree radical products
`T ↦ √(∏ q ∈ T.1, q)` indexed by `T : S.powerset` are linearly independent over `ℚ`. -/
theorem linearIndependent_sqrt_prod_powerset {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    LinearIndependent ℚ (fun T : S.powerset ↦ √(∏ q ∈ T.val, q : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg ⟨T, hT⟩
  let c : Finset ℕ → ℚ := fun U ↦ if hU : U ∈ S.powerset then g ⟨U, hU⟩ else 0
  have hc_sum : ∑ U ∈ S.powerset, (c U : ℝ) * √(∏ q ∈ U, q : ℕ) = 0 := by
    rw [← Finset.sum_attach S.powerset]
    refine Eq.trans (Finset.sum_congr rfl fun ⟨U, hU⟩ _ ↦ ?_) hg
    simp only [c, hU, ↓reduceDIte, Rat.smul_def]
  simpa only [c, hT, ↓reduceDIte] using eq_zero_of_sum_powerset_sqrt_prod_eq_zero hS hc_sum hT

end Real

end
