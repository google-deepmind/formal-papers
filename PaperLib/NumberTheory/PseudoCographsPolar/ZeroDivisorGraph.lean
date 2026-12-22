module

public import PaperLib.GroupTheory.Semigroup.ZeroDivisor
public import PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import PaperLib.RingTheory.Artinian.PolynomialZeroDivisor
public import Mathlib.Data.Nat.Totient

/-!
# Zero-Divisor Graphs, Totient Strata, and Prime-Power / Semiprime Structure

This module develops the structural, polar, cograph, and pseudo-cograph theory of zero-divisor
graphs `SimpleGraph.zeroDivisorGraph M` on `Ring.nonZeroZeroDivisors M` for commutative monoids
with zero `M` (factored onto `Semigroup.zeroDivisorGraph`) and integer residue rings `ZMod n`,
covering functoriality, proper-divisor gcd strata of size `φ(n / d)` (`ZMod.zeroDivisorStratum`),
four-divisor and four-quotient `P₄` obstructions, prime-power valuation threshold structure,
semiprime bipartite isomorphisms `Γ(ℤ/(pq)ℤ) ≃g K_{q-1, p-1}`, and `ZMod (p ^ 2 * q)`
monopolarity and `2 ∈ {p, q}` pseudo-cograph dichotomy.

## Main declarations

* `SimpleGraph.zeroDivisorGraph`, `SimpleGraph.semigroupZeroDivisorGraphIsoRing`,
  `MulEquiv.zeroDivisorGraphIso`, `RingEquiv.zeroDivisorGraphIso`,
  `Ring.isEmpty_nonZeroZeroDivisors_iff_noZeroDivisors`, `ZMod.zeroDivisorStratum`,
  `ZMod.card_zeroDivisorStratum`, `ZMod.zeroDivisorGraph_adj_iff_dvd_mul`,
  `ZMod.card_zeroDivisorStratum_eq_one_iff`, `ZMod.zeroDivisorStratum_half_eq_singleton`.
* `SimpleGraph.not_zeroDivisorGraph_zmod_isCograph_of_four_divisors`,
  `SimpleGraph.not_zeroDivisorGraph_zmod_isPseudoCograph_of_four_divisors`,
  `SimpleGraph.divisorQuotientGraph`,
  `SimpleGraph.induce_compl_singleton_isCograph_of_divisorQuotient`,
  `SimpleGraph.not_zeroDivisorGraph_zmod_isPseudoCograph_of_four_quotients`,
  `SimpleGraph.zeroDivisorGraph_zmod_prime_pow_isSplitGraph`,
  `SimpleGraph.zeroDivisorGraphSemiprimeIso`,
  `SimpleGraph.zeroDivisorGraph_zmod_sq_mul_prime_isPseudoCograph_iff`.
-/

public section

/-! ### 1. Zero-Divisor Graph, Domain Triviality, and Functoriality -/

namespace Ring

/-- `Ring.nonZeroZeroDivisors M` is empty iff `NoZeroDivisors M` holds. -/
theorem isEmpty_nonZeroZeroDivisors_iff_noZeroDivisors {M : Type*} [CommMonoidWithZero M] :
    IsEmpty (Ring.nonZeroZeroDivisors M) ↔ NoZeroDivisors M := by
  rw [Set.isEmpty_coe_sort, Ring.nonZeroZeroDivisors_eq_empty_iff_noZeroDivisors]

/-- When `NoZeroDivisors M` holds, `Ring.nonZeroZeroDivisors M` is empty. -/
instance instIsEmptyNonZeroZeroDivisors {M : Type*} [CommMonoidWithZero M] [NoZeroDivisors M] :
    IsEmpty (Ring.nonZeroZeroDivisors M) :=
  isEmpty_nonZeroZeroDivisors_iff_noZeroDivisors.mpr ‹_›

end Ring

namespace SimpleGraph

/-- The zero-divisor graph `Γ(M)` on `Ring.nonZeroZeroDivisors M`
(`x ~ y ↔ x ≠ y ∧ x * y = 0`), factored onto `Semigroup.zeroDivisorGraph M`. -/
@[expose] def zeroDivisorGraph (M : Type*) [CommMonoidWithZero M] :
    SimpleGraph (Ring.nonZeroZeroDivisors M) :=
  Semigroup.zeroDivisorGraph M

/-- Definitional characterization of adjacency in `SimpleGraph.zeroDivisorGraph`. -/
theorem zeroDivisorGraph_def (M : Type*) [CommMonoidWithZero M]
    (x y : Ring.nonZeroZeroDivisors M) :
    (zeroDivisorGraph M).Adj x y = (x ≠ y ∧ x.val * y.val = 0) := rfl

/-- Logical characterization of adjacency in `SimpleGraph.zeroDivisorGraph`. -/
@[simp, grind =] theorem zeroDivisorGraph_adj {M : Type*} [CommMonoidWithZero M]
    {x y : Ring.nonZeroZeroDivisors M} :
    (zeroDivisorGraph M).Adj x y ↔ x ≠ y ∧ x.val * y.val = 0 := Iff.rfl

/-- Adjacency in `SimpleGraph.zeroDivisorGraph M` in terms of underlying elements of `M`. -/
theorem zeroDivisorGraph_adj_iff_val_ne {M : Type*} [CommMonoidWithZero M]
    {x y : Ring.nonZeroZeroDivisors M} :
    (zeroDivisorGraph M).Adj x y ↔ x.val ≠ y.val ∧ x.val * y.val = 0 :=
  Semigroup.zeroDivisorGraph_adj_iff_val_ne

/-- Decidability of adjacency in `SimpleGraph.zeroDivisorGraph M` for `[DecidableEq M]`. -/
instance instDecidableRelZeroDivisorGraphAdj (M : Type*) [CommMonoidWithZero M]
    [DecidableEq M] :
    DecidableRel (zeroDivisorGraph M).Adj :=
  Semigroup.instDecidableRelZeroDivisorGraphAdj M

/-- Canonical compatibility isomorphism identifying `Semigroup.zeroDivisorGraph M` with
`SimpleGraph.zeroDivisorGraph M` whenever `M` is a `[CommMonoidWithZero M]`. -/
@[expose] def semigroupZeroDivisorGraphIsoRing (M : Type*) [CommMonoidWithZero M] :
    Semigroup.zeroDivisorGraph M ≃g SimpleGraph.zeroDivisorGraph M :=
  SimpleGraph.Iso.refl

/-- Evaluation of `SimpleGraph.semigroupZeroDivisorGraphIsoRing`. -/
@[simp]
theorem semigroupZeroDivisorGraphIsoRing_apply (M : Type*) [CommMonoidWithZero M]
    (x : Semigroup.nonZeroZeroDivisors M) :
    (semigroupZeroDivisorGraphIsoRing M x).val = x.val :=
  rfl

/-- Inverse evaluation of `SimpleGraph.semigroupZeroDivisorGraphIsoRing`. -/
@[simp]
theorem semigroupZeroDivisorGraphIsoRing_symm_apply (M : Type*) [CommMonoidWithZero M]
    (y : Ring.nonZeroZeroDivisors M) :
    ((semigroupZeroDivisorGraphIsoRing M).symm y).val = y.val :=
  rfl

/-- Whenever `M` has no nonzero zero divisors, `SimpleGraph.zeroDivisorGraph M` is a cograph. -/
theorem zeroDivisorGraph_isCograph_of_noZeroDivisors (M : Type*) [CommMonoidWithZero M]
    [NoZeroDivisors M] : (zeroDivisorGraph M).IsCograph :=
  isCograph_of_subsingleton

end SimpleGraph

namespace MulEquiv

variable {M N P : Type*} [CommMonoidWithZero M] [CommMonoidWithZero N] [CommMonoidWithZero P]

/-- A multiplicative equivalence `e : M ≃* N` induces an isomorphism of zero-divisor graphs. -/
@[expose] def zeroDivisorGraphIso (e : M ≃* N) :
    SimpleGraph.zeroDivisorGraph M ≃g SimpleGraph.zeroDivisorGraph N :=
  e.semigroupZeroDivisorGraphIso

/-- Evaluation of `MulEquiv.zeroDivisorGraphIso` on a nonzero zero divisor. -/
@[simp] theorem zeroDivisorGraphIso_apply (e : M ≃* N) (x : Ring.nonZeroZeroDivisors M) :
    e.zeroDivisorGraphIso x = ⟨e x.val, e.mem_nonZeroZeroDivisors_iff.mpr x.property⟩ := rfl

/-- Inverse evaluation of `MulEquiv.zeroDivisorGraphIso` on a nonzero zero divisor. -/
@[simp] theorem zeroDivisorGraphIso_symm_apply (e : M ≃* N) (y : Ring.nonZeroZeroDivisors N) :
    e.zeroDivisorGraphIso.symm y =
      ⟨e.symm y.val, e.symm.mem_nonZeroZeroDivisors_iff.mpr y.property⟩ := rfl

/-- The identity multiplicative equivalence induces the identity zero-divisor graph isomorphism. -/
@[simp] theorem zeroDivisorGraphIso_refl :
    (MulEquiv.refl M).zeroDivisorGraphIso = SimpleGraph.Iso.refl :=
  MulEquiv.semigroupZeroDivisorGraphIso_refl

/-- The inverse of `e.zeroDivisorGraphIso` agrees with `e.symm.zeroDivisorGraphIso`. -/
theorem zeroDivisorGraphIso_symm (e : M ≃* N) :
    e.zeroDivisorGraphIso.symm = e.symm.zeroDivisorGraphIso :=
  e.semigroupZeroDivisorGraphIso_symm

/-- `MulEquiv.zeroDivisorGraphIso` respects composition of multiplicative equivalences. -/
theorem zeroDivisorGraphIso_trans (e₁ : M ≃* N) (e₂ : N ≃* P) :
    (e₁.trans e₂).zeroDivisorGraphIso =
      e₁.zeroDivisorGraphIso.trans e₂.zeroDivisorGraphIso :=
  e₁.semigroupZeroDivisorGraphIso_trans e₂

end MulEquiv

namespace RingEquiv

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- A ring equivalence `e : R ≃+* S` induces an isomorphism of zero-divisor graphs. -/
@[expose] def zeroDivisorGraphIso (e : R ≃+* S) :
    SimpleGraph.zeroDivisorGraph R ≃g SimpleGraph.zeroDivisorGraph S :=
  e.toMulEquiv.zeroDivisorGraphIso

/-- Evaluation of `RingEquiv.zeroDivisorGraphIso` on a nonzero zero divisor. -/
@[simp] theorem zeroDivisorGraphIso_apply (e : R ≃+* S) (x : Ring.nonZeroZeroDivisors R) :
    e.zeroDivisorGraphIso x =
        ⟨e x.val, e.toMulEquiv.mem_nonZeroZeroDivisors_iff.mpr x.property⟩ := rfl

/-- Inverse evaluation of `RingEquiv.zeroDivisorGraphIso` on a nonzero zero divisor. -/
@[simp] theorem zeroDivisorGraphIso_symm_apply (e : R ≃+* S) (y : Ring.nonZeroZeroDivisors S) :
    e.zeroDivisorGraphIso.symm y =
      ⟨e.symm y.val, e.symm.toMulEquiv.mem_nonZeroZeroDivisors_iff.mpr y.property⟩ := rfl

end RingEquiv

/-! ### 2. Proper-Divisor Strata, Totient Cardinality, and Four-Divisor Obstructions -/

namespace ZMod

/-- The `d`-stratum `S_d = {x ∈ Z(ℤ/nℤ)^* | gcd(x.val, n) = d}` of nonzero zero divisors of
`ZMod n`. -/
@[expose, nolint unusedArguments]
def zeroDivisorStratum (n : ℕ) [NeZero n] (d : ℕ) : Set (Ring.nonZeroZeroDivisors (ZMod n)) :=
  {x | Nat.gcd x.val.val n = d}

/-- Definitional equality for `ZMod.zeroDivisorStratum`. -/
theorem zeroDivisorStratum_def (n : ℕ) [NeZero n] (d : ℕ) :
    ZMod.zeroDivisorStratum n d = {x | Nat.gcd x.val.val n = d} := rfl

variable {n : ℕ} [NeZero n] {d d' : ℕ}

/-- Membership characterization for `ZMod.zeroDivisorStratum`. -/
@[simp, grind =] theorem mem_zeroDivisorStratum_iff {x : Ring.nonZeroZeroDivisors (ZMod n)} :
    x ∈ ZMod.zeroDivisorStratum n d ↔ Nat.gcd x.val.val n = d := Iff.rfl

/-- Distinct nonzero zero divisors `x ≠ y` in `ZMod n` are adjacent iff
`n ∣ x.1.val * y.1.val`. -/
theorem zeroDivisorGraph_adj_iff_dvd_val_mul {x y : Ring.nonZeroZeroDivisors (ZMod n)}
    (hxy : x ≠ y) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).Adj x y ↔ n ∣ x.val.val * y.val.val := by
  rw [SimpleGraph.zeroDivisorGraph_adj, and_iff_right hxy]
  have hcast : x.val * y.val = ((x.val.val * y.val.val : ℕ) : ZMod n) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.natCast_eq_zero_iff]

/-- An element `x : ZMod n` is a nonzero zero divisor iff `1 < Nat.gcd x.val n < n`. -/
theorem mem_nonZeroZeroDivisors_iff_gcd {x : ZMod n} :
    x ∈ Ring.nonZeroZeroDivisors (ZMod n) ↔ 1 < Nat.gcd x.val n ∧ Nat.gcd x.val n < n := by
  rw [Ring.mem_nonZeroZeroDivisors_iff]
  refine ⟨fun ⟨hx0, hex⟩ ↦ ?_, fun ⟨hgt, hlt⟩ ↦ ?_⟩
  · have hv : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 ((ZMod.val_eq_zero x).mp h)
    have hlt := (Nat.le_of_dvd hv (Nat.gcd_dvd_left x.val n)).trans_lt (ZMod.val_lt x)
    have hpos := Nat.gcd_pos_of_pos_left n hv
    have hnc : ¬ x.val.Coprime n := fun hc ↦
      Ring.not_isUnit_of_mem_zeroDivisors (Ring.mem_zeroDivisors_iff.mpr hex)
        (ZMod.natCast_zmod_val x ▸ (ZMod.isUnit_iff_coprime x.val n).mpr hc)
    rw [Nat.coprime_iff_gcd_eq_one] at hnc; exact ⟨by omega, hlt⟩
  · have hx0 : x ≠ 0 := by rintro rfl; rw [ZMod.val_zero, Nat.gcd_zero_left] at hlt; omega
    let g := Nat.gcd x.val n
    refine ⟨hx0, ((n / g : ℕ) : ZMod n), (ZMod.natCast_eq_zero_iff _ _).not.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.div_pos (le_of_lt hlt) (by omega))
        (Nat.div_lt_self (by omega) hgt)), ?_⟩
    obtain ⟨u, hu⟩ : g ∣ x.val := Nat.gcd_dvd_left x.val n
    have hmul : x.val * (n / g) = n * u := by
      calc x.val * (n / g) = u * (g * (n / g)) := by rw [hu]; ring
        _ = n * u := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right x.val n), mul_comm]
    calc x * ((n / g : ℕ) : ZMod n) = ((x.val * (n / g) : ℕ) : ZMod n) := by
          push_cast; rw [ZMod.natCast_zmod_val]
      _ = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ⟨u, hmul⟩

/-- For every `x : Ring.nonZeroZeroDivisors (ZMod n)`, `Nat.gcd x.1.val n` is a proper divisor of
`n`. -/
theorem mem_proper_divisors_of_zeroDivisor (x : Ring.nonZeroZeroDivisors (ZMod n)) :
    Nat.gcd x.val.val n ∣ n ∧ 1 < Nat.gcd x.val.val n ∧ Nat.gcd x.val.val n < n :=
  ⟨Nat.gcd_dvd_right x.val.val n, mem_nonZeroZeroDivisors_iff_gcd.mp x.property⟩

/-- Proper-divisor strata `ZMod.zeroDivisorStratum n d` cover all nonzero zero divisors. -/
theorem biUnion_zeroDivisorStratum_eq_univ :
    (⋃ d ∈ {d : ℕ | d ∣ n ∧ 1 < d ∧ d < n}, ZMod.zeroDivisorStratum n d) =
      Set.univ := by
  ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_zeroDivisorStratum_iff, Set.mem_univ,
    iff_true]
  exact ⟨Nat.gcd x.val.val n, mem_proper_divisors_of_zeroDivisor x, rfl⟩

/-- Distinct divisors define disjoint strata in `Ring.nonZeroZeroDivisors (ZMod n)`. -/
theorem disjoint_zeroDivisorStratum_of_ne (hne : d ≠ d') :
    Disjoint (ZMod.zeroDivisorStratum n d) (ZMod.zeroDivisorStratum n d') :=
  Set.disjoint_left.mpr fun _ hxd hxd' ↦ hne (hxd.symm.trans hxd')

/-- The proper-divisor strata `ZMod.zeroDivisorStratum n d` are pairwise disjoint. -/
theorem pairwiseDisjoint_zeroDivisorStratum :
    {d : ℕ | d ∣ n ∧ 1 < d ∧ d < n}.PairwiseDisjoint (ZMod.zeroDivisorStratum n) :=
  fun _ _ _ _ hne ↦ disjoint_zeroDivisorStratum_of_ne hne

/-- Any proper divisor `d` of `n` casts to a nonzero zero divisor in `ZMod n`. -/
theorem natCast_mem_nonZeroZeroDivisors (hd : d ∣ n) (hd1 : 1 < d) (hdn : d < n) :
    (d : ZMod n) ∈ Ring.nonZeroZeroDivisors (ZMod n) := by
  rw [mem_nonZeroZeroDivisors_iff_gcd, ZMod.val_natCast_of_lt hdn, Nat.gcd_eq_left hd]
  exact ⟨hd1, hdn⟩

/-- The canonical cast `⟨(d : ZMod n), ...⟩` of a proper divisor `d` lies in `S_d`. -/
theorem natCast_mem_zeroDivisorStratum (hd : d ∣ n) (hd1 : 1 < d) (hdn : d < n) :
    (⟨(d : ZMod n), natCast_mem_nonZeroZeroDivisors hd hd1 hdn⟩ :
      Ring.nonZeroZeroDivisors (ZMod n)) ∈ ZMod.zeroDivisorStratum n d := by
  rw [mem_zeroDivisorStratum_iff, ZMod.val_natCast_of_lt hdn, Nat.gcd_eq_left hd]

private lemma gcd_mul_eq_of_dvd_coprime {a g k : ℕ} (hg : g ∣ a) (hcop : k.Coprime (a / g)) :
    Nat.gcd (g * k) a = g := by
  calc Nat.gcd (g * k) a = Nat.gcd (g * k) (g * (a / g)) := by rw [Nat.mul_div_cancel' hg]
    _ = g := by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]

private def zeroDivisorStratumEquivCoprime (hd : d ∣ n) (hd1 : 1 < d) (hdn : d < n) :
    ZMod.zeroDivisorStratum n d ≃
      {u : ℕ // u ∈ (Finset.range (n / d)).filter (n / d).Coprime} where
  toFun x := ⟨x.val.val.val / d, by
    have hlt : x.val.val.val < d * (n / d) := by
        rw [Nat.mul_div_cancel' hd]; exact ZMod.val_lt x.val.val
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hlt),
      (x.property ▸ Nat.coprime_div_gcd_div_gcd (x.property.symm ▸ (by omega : 0 < d))).symm⟩⟩
  invFun u := ⟨⟨((d * u.val : ℕ) : ZMod n), by
    obtain ⟨hr, hc⟩ := Finset.mem_filter.mp u.property
    have hlt := (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hr) (by omega)).trans_eq
      (Nat.mul_div_cancel' hd)
    rw [mem_nonZeroZeroDivisors_iff_gcd, ZMod.val_natCast_of_lt hlt,
      gcd_mul_eq_of_dvd_coprime hd hc.symm]
    exact ⟨hd1, hdn⟩⟩, by
    obtain ⟨hr, hc⟩ := Finset.mem_filter.mp u.property
    have hlt := (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hr) (by omega)).trans_eq
      (Nat.mul_div_cancel' hd)
    rw [mem_zeroDivisorStratum_iff, ZMod.val_natCast_of_lt hlt,
      gcd_mul_eq_of_dvd_coprime hd hc.symm]⟩
  left_inv x := by
    ext1; ext1
    have hd_val : d ∣ x.val.val.val := by
        have h := Nat.gcd_dvd_left x.val.val.val n; rwa [x.property] at h
    change ((d * (x.val.val.val / d) : ℕ) : ZMod n) = x.val.val
    rw [Nat.mul_div_cancel' hd_val, ZMod.natCast_zmod_val]
  right_inv u := by
    ext1; obtain ⟨hr, _⟩ := Finset.mem_filter.mp u.property
    have hlt := (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hr) (by omega)).trans_eq
      (Nat.mul_div_cancel' hd)
    change ((d * u.val : ℕ) : ZMod n).val / d = u.val
    rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right u.val (by omega)]

/-- For a proper divisor `d` of `n`, `Nat.card (ZMod.zeroDivisorStratum n d) = (n / d).totient`. -/
theorem card_zeroDivisorStratum (hd : d ∣ n) (hd1 : 1 < d) (hdn : d < n) :
    Nat.card (ZMod.zeroDivisorStratum n d) = (n / d).totient := by
  rw [Nat.card_congr (zeroDivisorStratumEquivCoprime hd hd1 hdn), Nat.card_eq_fintype_card,
    Fintype.card_coe, ← Nat.totient_eq_card_coprime]

/-- **Twin adjacency on proper-divisor strata**: distinct `x ∈ S_d` and `y ∈ S_{d'}` are
adjacent in `SimpleGraph.zeroDivisorGraph (ZMod n)` iff `n ∣ d * d'`. -/
theorem zeroDivisorGraph_adj_iff_dvd_mul {x y : Ring.nonZeroZeroDivisors (ZMod n)}
    (hx : x ∈ ZMod.zeroDivisorStratum n d) (hy : y ∈ ZMod.zeroDivisorStratum n d')
    (hxy : x ≠ y) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).Adj x y ↔ n ∣ d * d' := by
  rw [zeroDivisorGraph_adj_iff_dvd_val_mul hxy]
  have hn_pos : 0 < n := NeZero.pos n
  have hd_eq : Nat.gcd x.val.val n = d := hx; have hd'_eq : Nat.gcd y.val.val n = d' := hy
  refine ⟨fun hdvd ↦ ?_, fun hdvd ↦ dvd_trans hdvd
    (mul_dvd_mul (hd_eq ▸ Nat.gcd_dvd_left _ _) (hd'_eq ▸ Nat.gcd_dvd_left _ _))⟩
  have hd_pos : 0 < d := hd_eq ▸ Nat.gcd_pos_of_pos_right x.val.val hn_pos
  have hd'_pos : 0 < d' := hd'_eq ▸ Nat.gcd_pos_of_pos_right y.val.val hn_pos
  have hd_n : d ∣ n := hd_eq ▸ Nat.gcd_dvd_right x.val.val n
  have hd'_n : d' ∣ n := hd'_eq ▸ Nat.gcd_dvd_right y.val.val n
  have hd_x : d ∣ x.val.val := hd_eq ▸ Nat.gcd_dvd_left x.val.val n
  have hd'_y : d' ∣ y.val.val := hd'_eq ▸ Nat.gcd_dvd_left y.val.val n
  have h1 : d * (n / d) ∣ d * (y.val.val * (x.val.val / d)) := by
    calc d * (n / d) = n := Nat.mul_div_cancel' hd_n
      _ ∣ x.val.val * y.val.val := hdvd
      _ = d * (y.val.val * (x.val.val / d)) := by nth_rw 1 [← Nat.mul_div_cancel' hd_x]; ring
  have h3 : n / d ∣ y.val.val :=
    (hd_eq ▸ Nat.coprime_div_gcd_div_gcd (hd_eq.symm ▸ hd_pos)).symm.dvd_of_dvd_mul_right
      ((Nat.mul_dvd_mul_iff_left hd_pos).mp h1)
  have h4 : d' * (n / d') ∣ d' * (d * (y.val.val / d')) := by
    calc d' * (n / d') = d * (n / d) := by rw [Nat.mul_div_cancel' hd'_n, Nat.mul_div_cancel' hd_n]
      _ ∣ d * y.val.val := mul_dvd_mul_left d h3
      _ = d' * (d * (y.val.val / d')) := by nth_rw 1 [← Nat.mul_div_cancel' hd'_y]; ring
  have h6 : n / d' ∣ d :=
    (hd'_eq ▸ Nat.coprime_div_gcd_div_gcd (hd'_eq.symm ▸ hd'_pos)).symm.dvd_of_dvd_mul_right
      ((Nat.mul_dvd_mul_iff_left hd'_pos).mp h4)
  calc n = (n / d') * d' := by rw [mul_comm, Nat.mul_div_cancel' hd'_n]
    _ ∣ d * d' := mul_dvd_mul_right h6 d'

/-- When `n ∣ d ^ 2`, `ZMod.zeroDivisorStratum n d` is a clique in `zeroDivisorGraph (ZMod n)`. -/
theorem isClique_zeroDivisorStratum_of_dvd_sq (h : n ∣ d ^ 2) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).IsClique (ZMod.zeroDivisorStratum n d) :=
  fun _ hx _ hy hxy ↦ (zeroDivisorGraph_adj_iff_dvd_mul hx hy hxy).mpr (sq d ▸ h)

/-- When `¬ n ∣ d ^ 2`, `ZMod.zeroDivisorStratum n d` is an independent set. -/
theorem isIndepSet_zeroDivisorStratum_of_not_dvd_sq (h : ¬ n ∣ d ^ 2) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).IsIndepSet (ZMod.zeroDivisorStratum n d) :=
  fun _ hx _ hy hxy ↦ mt (zeroDivisorGraph_adj_iff_dvd_mul hx hy hxy).mp (sq d ▸ h)

/-- Every proper-divisor stratum induces a cluster graph in `zeroDivisorGraph (ZMod n)`. -/
theorem isClusterGraph_induce_zeroDivisorStratum (d : ℕ) :
    ((SimpleGraph.zeroDivisorGraph (ZMod n)).induce (ZMod.zeroDivisorStratum n d)).IsClusterGraph :=
  if h : n ∣ d ^ 2 then (isClique_zeroDivisorStratum_of_dvd_sq h).isClusterGraph_induce
  else (isIndepSet_zeroDivisorStratum_of_not_dvd_sq h).isClusterGraph_induce

/-- **Singleton totient criterion**: for a proper divisor `d` of `n`, `Nat.card S_d = 1` iff
`2 ∣ n ∧ d = n / 2`. -/
theorem card_zeroDivisorStratum_eq_one_iff (hd : d ∣ n) (hd1 : 1 < d) (hdn : d < n) :
    Nat.card (ZMod.zeroDivisorStratum n d) = 1 ↔ 2 ∣ n ∧ d = n / 2 := by
  rw [card_zeroDivisorStratum hd hd1 hdn, Nat.totient_eq_one_iff]
  have hm_gt : 1 < n / d := (Nat.lt_div_iff_mul_lt' hd 1).mpr (by omega)
  refine ⟨?_, fun ⟨h2n, h⟩ ↦ Or.inr (by
    rw [h]; calc n / (n / 2) = (2 * (n / 2)) / (n / 2) := by rw [Nat.mul_div_cancel' h2n]
      _ = 2 := Nat.mul_div_left 2 (by omega))⟩
  rintro (h1 | h2)
  · omega
  · have hn_eq : n = 2 * d := by rw [← Nat.mul_div_cancel' hd, h2, mul_comm]
    exact ⟨⟨d, hn_eq⟩, by rw [hn_eq, Nat.mul_div_right d (by omega)]⟩

/-- When `2 ∣ n` and `2 < n`, `((n / 2 : ℕ) : ZMod n)` is a nonzero zero divisor of `ZMod n`. -/
theorem half_mem_nonZeroZeroDivisors (h2 : 2 ∣ n) (hn : 2 < n) :
    ((n / 2 : ℕ) : ZMod n) ∈ Ring.nonZeroZeroDivisors (ZMod n) :=
  natCast_mem_nonZeroZeroDivisors (Nat.div_dvd_of_dvd h2)
    ((Nat.lt_div_iff_mul_lt' h2 1).mpr (by omega)) (Nat.div_lt_self (by omega) (by omega))

/-- When `2 ∣ n` and `2 < n`, `S_{n/2}` is the singleton `{((n / 2 : ℕ) : ZMod n)}`. -/
theorem zeroDivisorStratum_half_eq_singleton (h2 : 2 ∣ n) (hn : 2 < n) :
    ZMod.zeroDivisorStratum n (n / 2) =
      {⟨((n / 2 : ℕ) : ZMod n), half_mem_nonZeroZeroDivisors h2 hn⟩} := by
  ext x; simp only [mem_zeroDivisorStratum_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  refine ⟨fun hgcd ↦ ?_, fun hx ↦ by
    rw [hx, ZMod.val_natCast_of_lt (Nat.div_lt_self (by omega) (by omega)),
      Nat.gcd_eq_left (Nat.div_dvd_of_dvd h2)]⟩
  obtain ⟨k, hk⟩ : n / 2 ∣ x.val.val := by have h := Nat.gcd_dvd_left x.val.val n; rwa [hgcd] at h
  have hpos : 0 < x.val.val :=
      Nat.pos_of_ne_zero fun h ↦ x.property.1 ((ZMod.val_eq_zero x.val).mp h)
  have hlt : x.val.val < (n / 2) * 2 := by
      rw [mul_comm, Nat.mul_div_cancel' h2]; exact ZMod.val_lt _
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by rw [hk0, mul_zero] at hk; omega
  have hk_lt : k < 2 := lt_of_mul_lt_mul_left (hk ▸ hlt) (Nat.zero_le _)
  rw [← ZMod.natCast_zmod_val x.val, hk, (by omega : k = 1), mul_one]

end ZMod

namespace SimpleGraph

private lemma isInducedP4_of_four_strata {n d₁ d₂ d₃ d₄ : ℕ} [NeZero n]
    (h12 : n ∣ d₁ * d₂) (h23 : n ∣ d₂ * d₃) (h34 : n ∣ d₃ * d₄)
    (hn13 : ¬ n ∣ d₁ * d₃) (hn24 : ¬ n ∣ d₂ * d₄) (hn14 : ¬ n ∣ d₁ * d₄)
    {x₁ x₂ x₃ x₄ : Ring.nonZeroZeroDivisors (ZMod n)}
    (hx₁ : x₁ ∈ ZMod.zeroDivisorStratum n d₁)
    (hx₂ : x₂ ∈ ZMod.zeroDivisorStratum n d₂)
    (hx₃ : x₃ ∈ ZMod.zeroDivisorStratum n d₃)
    (hx₄ : x₄ ∈ ZMod.zeroDivisorStratum n d₄) :
    (zeroDivisorGraph (ZMod n)).IsInducedP4 x₁ x₂ x₃ x₄ := by
  have hne : ∀ {a b : ℕ} {u v : Ring.nonZeroZeroDivisors (ZMod n)},
      a ≠ b → u ∈ ZMod.zeroDivisorStratum n a →
        v ∈ ZMod.zeroDivisorStratum n b → u ≠ v :=
    fun hab hu hv huv ↦ hab (hu.symm.trans (huv ▸ hv))
  rw [isInducedP4_iff]
  have hd12 : d₁ ≠ d₂ := fun h ↦ hn13 (h ▸ h23)
  have hd13 : d₁ ≠ d₃ := fun h ↦ hn14 (h ▸ h34)
  have hd14 : d₁ ≠ d₄ := fun h ↦ hn24 (by rw [← h, mul_comm]; exact h12)
  have hd23 : d₂ ≠ d₃ := fun h ↦ hn13 (h ▸ h12)
  have hd24 : d₂ ≠ d₄ := fun h ↦ hn14 (h ▸ h12)
  have hd34 : d₃ ≠ d₄ := fun h ↦ hn24 (h ▸ h23)
  exact ⟨(ZMod.zeroDivisorGraph_adj_iff_dvd_mul hx₁ hx₂ (hne hd12 hx₁ hx₂)).mpr h12,
    (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hx₂ hx₃ (hne hd23 hx₂ hx₃)).mpr h23,
    (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hx₃ hx₄ (hne hd34 hx₃ hx₄)).mpr h34,
    mt (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hx₁ hx₃ (hne hd13 hx₁ hx₃)).mp hn13,
    mt (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hx₂ hx₄ (hne hd24 hx₂ hx₄)).mp hn24,
    mt (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hx₁ hx₄ (hne hd14 hx₁ hx₄)).mp hn14⟩

/-- **Four-divisor obstruction to cographs**: proper divisors `d₁, d₂, d₃, d₄` of `n` with
`n ∣ d₁ * d₂`, `n ∣ d₂ * d₃`, `n ∣ d₃ * d₄` and `¬ n ∣ d₁ * d₃`, `¬ n ∣ d₂ * d₄`, `¬ n ∣ d₁ * d₄`
rule out `IsCograph`. -/
theorem not_zeroDivisorGraph_zmod_isCograph_of_four_divisors {n d₁ d₂ d₃ d₄ : ℕ}
    (hd₁ : d₁ ∣ n) (hd₁_gt : 1 < d₁) (hd₁_lt : d₁ < n)
    (hd₂ : d₂ ∣ n) (hd₂_gt : 1 < d₂) (hd₂_lt : d₂ < n)
    (hd₃ : d₃ ∣ n) (hd₃_gt : 1 < d₃) (hd₃_lt : d₃ < n)
    (hd₄ : d₄ ∣ n) (hd₄_gt : 1 < d₄) (hd₄_lt : d₄ < n)
    (h12 : n ∣ d₁ * d₂) (h23 : n ∣ d₂ * d₃) (h34 : n ∣ d₃ * d₄)
    (hn13 : ¬ n ∣ d₁ * d₃) (hn24 : ¬ n ∣ d₂ * d₄) (hn14 : ¬ n ∣ d₁ * d₄) :
    ¬ (zeroDivisorGraph (ZMod n)).IsCograph := by
  have : NeZero n := ⟨by omega⟩
  exact fun hcog ↦ isCograph_iff_forall_not_isInducedP4.mp hcog
    (isInducedP4_of_four_strata h12 h23 h34 hn13 hn24 hn14
      (ZMod.natCast_mem_zeroDivisorStratum hd₁ hd₁_gt hd₁_lt)
      (ZMod.natCast_mem_zeroDivisorStratum hd₂ hd₂_gt hd₂_lt)
      (ZMod.natCast_mem_zeroDivisorStratum hd₃ hd₃_gt hd₃_lt)
      (ZMod.natCast_mem_zeroDivisorStratum hd₄ hd₄_gt hd₄_lt))

private lemma exists_mem_stratum_ne_of_div_ne_two {n d : ℕ} [NeZero n]
    (hd : d ∣ n) (hd_gt : 1 < d) (hd_lt : d < n) (hq : n / d ≠ 2)
    (v : Ring.nonZeroZeroDivisors (ZMod n)) :
    ∃ x ∈ ZMod.zeroDivisorStratum n d, x ≠ v := by
  classical
  have hcard : 1 < Fintype.card (ZMod.zeroDivisorStratum n d) := by
    rw [← Nat.card_eq_fintype_card, ZMod.card_zeroDivisorStratum hd hd_gt hd_lt]
    have hm_gt : 1 < n / d := (Nat.lt_div_iff_mul_lt' hd 1).mpr (by omega)
    have hpos : 0 < (n / d).totient := Nat.totient_pos.mpr (by omega)
    have hne1 : (n / d).totient ≠ 1 := fun hc ↦ by rw [Nat.totient_eq_one_iff] at hc; omega
    omega
  have : Nontrivial (ZMod.zeroDivisorStratum n d) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  by_cases hv : v ∈ ZMod.zeroDivisorStratum n d
  · obtain ⟨⟨x, hx⟩, hne⟩ := exists_ne (⟨v, hv⟩ : ZMod.zeroDivisorStratum n d)
    exact ⟨x, hx, fun h ↦ hne (Subtype.ext h)⟩
  · exact ⟨⟨(d : ZMod n), ZMod.natCast_mem_nonZeroZeroDivisors hd hd_gt hd_lt⟩,
      ZMod.natCast_mem_zeroDivisorStratum hd hd_gt hd_lt,
      fun h ↦ hv (h ▸ ZMod.natCast_mem_zeroDivisorStratum hd hd_gt hd_lt)⟩

/-- **Four-divisor obstruction to pseudo-cographs**: proper divisors `d₁, d₂, d₃, d₄` of `n`
with `n / dᵢ ≠ 2`, `n ∣ d₁ * d₂`, `n ∣ d₂ * d₃`, `n ∣ d₃ * d₄`,
`¬ n ∣ d₁ * d₃`, `¬ n ∣ d₂ * d₄`, and `¬ n ∣ d₁ * d₄` rule out `IsPseudoCograph`. -/
theorem not_zeroDivisorGraph_zmod_isPseudoCograph_of_four_divisors {n d₁ d₂ d₃ d₄ : ℕ}
    (hd₁ : d₁ ∣ n) (hd₁_gt : 1 < d₁) (hd₁_lt : d₁ < n)
    (hd₂ : d₂ ∣ n) (hd₂_gt : 1 < d₂) (hd₂_lt : d₂ < n)
    (hd₃ : d₃ ∣ n) (hd₃_gt : 1 < d₃) (hd₃_lt : d₃ < n)
    (hd₄ : d₄ ∣ n) (hd₄_gt : 1 < d₄) (hd₄_lt : d₄ < n)
    (h12 : n ∣ d₁ * d₂) (h23 : n ∣ d₂ * d₃) (h34 : n ∣ d₃ * d₄)
    (hn13 : ¬ n ∣ d₁ * d₃) (hn24 : ¬ n ∣ d₂ * d₄) (hn14 : ¬ n ∣ d₁ * d₄)
    (hq₁ : n / d₁ ≠ 2) (hq₂ : n / d₂ ≠ 2)
    (hq₃ : n / d₃ ≠ 2) (hq₄ : n / d₄ ≠ 2) :
    ¬ (zeroDivisorGraph (ZMod n)).IsPseudoCograph := by
  have : NeZero n := ⟨by omega⟩
  rw [isPseudoCograph_iff_isCograph_or_exists_piercing]
  rintro (hcog | ⟨v, hv⟩)
  · exact not_zeroDivisorGraph_zmod_isCograph_of_four_divisors
      hd₁ hd₁_gt hd₁_lt hd₂ hd₂_gt hd₂_lt hd₃ hd₃_gt
      hd₃_lt hd₄ hd₄_gt hd₄_lt h12 h23 h34 hn13 hn24 hn14 hcog
  · obtain ⟨x₁, hx₁, hne₁⟩ :=
      exists_mem_stratum_ne_of_div_ne_two hd₁ hd₁_gt hd₁_lt hq₁ v
    obtain ⟨x₂, hx₂, hne₂⟩ :=
      exists_mem_stratum_ne_of_div_ne_two hd₂ hd₂_gt hd₂_lt hq₂ v
    obtain ⟨x₃, hx₃, hne₃⟩ :=
      exists_mem_stratum_ne_of_div_ne_two hd₃ hd₃_gt hd₃_lt hq₃ v
    obtain ⟨x₄, hx₄, hne₄⟩ :=
      exists_mem_stratum_ne_of_div_ne_two hd₄ hd₄_gt hd₄_lt hq₄ v
    rcases hv (isInducedP4_of_four_strata h12 h23 h34 hn13 hn24 hn14 hx₁ hx₂ hx₃ hx₄) with
      rfl | rfl | rfl | rfl <;> contradiction

/-- The divisor quotient graph on an index type `ι` with labels `d : ι → ℕ` relative to
modulus `n : ℕ`: distinct indices `i ≠ j` are adjacent iff `n ∣ d i * d j`. -/
@[expose] def divisorQuotientGraph (n : ℕ) {ι : Type*} (d : ι → ℕ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ n ∣ d i * d j
  symm := ⟨fun _ _ ⟨hne, hdvd⟩ ↦ ⟨hne.symm, mul_comm (d _) (d _) ▸ hdvd⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional characterization of adjacency in `SimpleGraph.divisorQuotientGraph`. -/
theorem divisorQuotientGraph_def (n : ℕ) {ι : Type*} (d : ι → ℕ) (i j : ι) :
    (divisorQuotientGraph n d).Adj i j = (i ≠ j ∧ n ∣ d i * d j) := rfl

/-- Logical characterization of adjacency in `SimpleGraph.divisorQuotientGraph`. -/
@[simp, grind =] theorem divisorQuotientGraph_adj {n : ℕ} {ι : Type*} {d : ι → ℕ}
    {i j : ι} :
    (divisorQuotientGraph n d).Adj i j ↔ i ≠ j ∧ n ∣ d i * d j := Iff.rfl

/-- If every vertex of `zeroDivisorGraph (ZMod n)` other than `v₀` lies in a divisor stratum
`d i` whose quotient graph `divisorQuotientGraph n d` is a cograph, then deleting `v₀` yields a
cograph. -/
theorem induce_compl_singleton_isCograph_of_divisorQuotient {n : ℕ} {ι : Type*} [NeZero n]
    (v₀ : Ring.nonZeroZeroDivisors (ZMod n)) (d : ι → ℕ)
    (hH : (divisorQuotientGraph n d).IsCograph)
    (hcov : ∀ w : ({v₀}ᶜ : Set (Ring.nonZeroZeroDivisors (ZMod n))),
      ∃ i : ι, Nat.gcd w.val.val.val n = d i) :
    ((zeroDivisorGraph (ZMod n)).induce {v₀}ᶜ).IsCograph := by
  let f : ({v₀}ᶜ : Set (Ring.nonZeroZeroDivisors (ZMod n))) → ι :=
    fun w ↦ Classical.choose (hcov w)
  have hf : ∀ w, w.val ∈ ZMod.zeroDivisorStratum n (d (f w)) :=
    fun w ↦ Classical.choose_spec (hcov w)
  refine isCograph_of_adj_iff_rel f (fun i ↦ n ∣ d i * d i) hH fun {u v} huv ↦ ?_
  change (zeroDivisorGraph (ZMod n)).Adj u.val v.val ↔ _
  rw [ZMod.zeroDivisorGraph_adj_iff_dvd_mul (hf u) (hf v) (Subtype.coe_ne_coe.mpr huv)]
  by_cases hfu : f u = f v <;> simp [hfu]

/-- Quotient-divisor obstruction criterion: if four quotients `3 ≤ A₁, A₂, A₃, A₄` of
`n ≠ 0` satisfy `A₁ * A₂ ∣ n`, `A₂ * A₃ ∣ n`, `A₃ * A₄ ∣ n`,
`¬ A₁ * A₃ ∣ n`, `¬ A₂ * A₄ ∣ n`, and `¬ A₁ * A₄ ∣ n`, then
`SimpleGraph.zeroDivisorGraph (ZMod n)` is not a pseudo-cograph. -/
theorem not_zeroDivisorGraph_zmod_isPseudoCograph_of_four_quotients {n A₁ A₂ A₃ A₄ : ℕ}
    (hn0 : n ≠ 0)
    (hA₁_ge : 3 ≤ A₁) (hA₂_ge : 3 ≤ A₂) (hA₃_ge : 3 ≤ A₃) (hA₄_ge : 3 ≤ A₄)
    (h12 : A₁ * A₂ ∣ n) (h23 : A₂ * A₃ ∣ n) (h34 : A₃ * A₄ ∣ n)
    (hn13 : ¬ A₁ * A₃ ∣ n) (hn24 : ¬ A₂ * A₄ ∣ n) (hn14 : ¬ A₁ * A₄ ∣ n) :
    ¬ (zeroDivisorGraph (ZMod n)).IsPseudoCograph := by
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hle12 := Nat.le_of_dvd hn_pos h12; have hle34 := Nat.le_of_dvd hn_pos h34
  have hA₁_lt : A₁ < n := by nlinarith
  have hA₂_lt : A₂ < n := by nlinarith
  have hA₃_lt : A₃ < n := by nlinarith
  have hA₄_lt : A₄ < n := by nlinarith
  have hA₁ := dvd_of_mul_right_dvd h12; have hA₂ := dvd_of_mul_left_dvd h12
  have hA₃ := dvd_of_mul_right_dvd h34; have hA₄ := dvd_of_mul_left_dvd h34
  have hquot_iff : ∀ {A B : ℕ}, 0 < A → 0 < B → A ∣ n → B ∣ n →
      (n ∣ (n / A) * (n / B) ↔ A * B ∣ n) := fun {A B} hAp hBp hAn hBn ↦ by
    have hid : ((n / A) * (n / B)) * (A * B) = n * n := by
      calc ((n / A) * (n / B)) * (A * B) = ((n / A) * A) * ((n / B) * B) := by ring
        _ = n * n := by rw [Nat.div_mul_cancel hAn, Nat.div_mul_cancel hBn]
    refine ⟨fun h ↦ (Nat.mul_dvd_mul_iff_left hn_pos).mp (hid ▸ mul_dvd_mul_right h (A * B)),
      fun h ↦ (Nat.mul_dvd_mul_iff_right (mul_pos hAp hBp)).mp ?_⟩
    rw [hid, mul_comm n (A * B)]; exact mul_dvd_mul_right h n
  have hdiv : ∀ {A : ℕ}, 3 ≤ A → A < n → A ∣ n → n / (n / A) ≠ 2 :=
    fun {A} _ hAlt hAn ↦ by
      have hq : n / (n / A) = A := by
        conv_lhs => arg 1; rw [← Nat.div_mul_cancel hAn]
        exact Nat.mul_div_right A (Nat.div_pos (le_of_lt hAlt) (by omega))
      omega
  have hgt : ∀ {A : ℕ}, A ∣ n → A < n → 1 < n / A :=
    fun hAn hAlt ↦ (Nat.lt_div_iff_mul_lt' hAn 1).mpr (by omega)
  have hlt : ∀ {A : ℕ}, 3 ≤ A → n / A < n := fun _ ↦ Nat.div_lt_self hn_pos (by omega)
  exact not_zeroDivisorGraph_zmod_isPseudoCograph_of_four_divisors
    (Nat.div_dvd_of_dvd hA₁) (hgt hA₁ hA₁_lt) (hlt hA₁_ge)
    (Nat.div_dvd_of_dvd hA₂) (hgt hA₂ hA₂_lt) (hlt hA₂_ge)
    (Nat.div_dvd_of_dvd hA₃) (hgt hA₃ hA₃_lt) (hlt hA₃_ge)
    (Nat.div_dvd_of_dvd hA₄) (hgt hA₄ hA₄_lt) (hlt hA₄_ge)
    ((hquot_iff (by omega) (by omega) hA₁ hA₂).mpr h12)
    ((hquot_iff (by omega) (by omega) hA₂ hA₃).mpr h23)
    ((hquot_iff (by omega) (by omega) hA₃ hA₄).mpr h34)
    (mt (hquot_iff (by omega) (by omega) hA₁ hA₃).mp hn13)
    (mt (hquot_iff (by omega) (by omega) hA₂ hA₄).mp hn24)
    (mt (hquot_iff (by omega) (by omega) hA₁ hA₄).mp hn14)
    (hdiv hA₁_ge hA₁_lt hA₁) (hdiv hA₂_ge hA₂_lt hA₂)
    (hdiv hA₃_ge hA₃_lt hA₃) (hdiv hA₄_ge hA₄_lt hA₄)

/-! ### 3. Prime Powers, Semiprimes, and `p²q` -/

/-- **Prime-power `p`-adic valuation threshold**: distinct `x ≠ y` in `ZMod (p ^ k)` are adjacent
iff `k ≤ x.1.val.factorization p + y.1.val.factorization p`. -/
theorem zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add {p k : ℕ} (hp : p.Prime)
    [NeZero (p ^ k)] {x y : Ring.nonZeroZeroDivisors (ZMod (p ^ k))} (hxy : x ≠ y) :
    (zeroDivisorGraph (ZMod (p ^ k))).Adj x y ↔
      k ≤ x.val.val.factorization p + y.val.val.factorization p := by
  have hx0 : x.val.val ≠ 0 := fun h ↦ x.property.1 ((ZMod.val_eq_zero x.val).mp h)
  have hy0 : y.val.val ≠ 0 := fun h ↦ y.property.1 ((ZMod.val_eq_zero y.val).mp h)
  rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul hxy,
    hp.pow_dvd_iff_le_factorization (mul_ne_zero hx0 hy0), Nat.factorization_mul hx0 hy0,
    add_apply]

/-- For every prime `p` and `k : ℕ`, `SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))` is split. -/
theorem zeroDivisorGraph_zmod_prime_pow_isSplitGraph {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (zeroDivisorGraph (ZMod (p ^ k))).IsSplitGraph := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  exact isSplitGraph_of_adj_iff_le_add (fun x ↦ x.val.val.factorization p) k
    fun _ _ hxy ↦ zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hxy

/-- For every prime `p` and `k : ℕ`, `SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))` is
monopolar. -/
theorem zeroDivisorGraph_zmod_prime_pow_isMonopolar {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (zeroDivisorGraph (ZMod (p ^ k))).IsMonopolar :=
  (zeroDivisorGraph_zmod_prime_pow_isSplitGraph hp k).isMonopolar

/-- For every prime `p` and `k : ℕ`, `SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))` is polar. -/
theorem zeroDivisorGraph_zmod_prime_pow_isPolar {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (zeroDivisorGraph (ZMod (p ^ k))).IsPolar :=
  (zeroDivisorGraph_zmod_prime_pow_isSplitGraph hp k).isPolar

/-- For every prime `p` and `k : ℕ`, `SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))` is a
cograph. -/
theorem zeroDivisorGraph_zmod_prime_pow_isCograph {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (zeroDivisorGraph (ZMod (p ^ k))).IsCograph := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  exact isCograph_of_adj_iff_le_add (fun x ↦ x.val.val.factorization p) k
    fun _ _ hxy ↦ zeroDivisorGraph_zmod_prime_pow_adj_iff_le_add hp hxy

private lemma eq_prime_or_prime_of_proper_dvd_mul {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : d ∣ p * q) (hd1 : 1 < d) (hdlt : d < p * q) : d = p ∨ d = q := by
  by_cases hpd : p ∣ d
  · obtain ⟨c, rfl⟩ := hpd
    rcases hq.eq_one_or_self_of_dvd c ((Nat.mul_dvd_mul_iff_left hp.pos).mp hd) with rfl | rfl
    · exact Or.inl (mul_one p)
    · exact absurd rfl (ne_of_lt hdlt)
  · rcases hq.eq_one_or_self_of_dvd d
      ((hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd) with rfl | rfl
    · omega
    · exact Or.inr rfl

private lemma semiprime_mul_mem {n p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : n = p * q)
    (hk_pos : 0 < k) (hk_lt : k < q) :
    ((p * k : ℕ) : ZMod n) ∈ Ring.nonZeroZeroDivisors (ZMod n) := by
  subst hn; have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hcop := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk_pos hk_lt)).symm
  rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd,
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left hk_lt hp.pos),
    Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  exact ⟨hp.one_lt, (Nat.lt_mul_iff_one_lt_right hp.pos).mpr hq.one_lt⟩

private lemma semiprime_dvd_right_of_not_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {x : Ring.nonZeroZeroDivisors (ZMod (p * q))} (hpx : ¬ p ∣ x.val.val) : q ∣ x.val.val := by
  have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  obtain ⟨hd, hd1, hdlt⟩ := ZMod.mem_proper_divisors_of_zeroDivisor x
  have hg := Nat.gcd_dvd_left x.val.val (p * q)
  rcases eq_prime_or_prime_of_proper_dvd_mul hp hq hd hd1 hdlt with h | h
  · rw [h] at hg; exact absurd hg hpx
  · rwa [h] at hg

private lemma semiprime_not_adj_same {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : n = p * q) {x y : Ring.nonZeroZeroDivisors (ZMod n)} {a b : ℕ}
    (hx : x.val = ((p * a : ℕ) : ZMod n)) (hy : y.val = ((p * b : ℕ) : ZMod n))
    (ha0 : 0 < a) (ha : a < q) (hb0 : 0 < b) (hb : b < q) :
    ¬ (zeroDivisorGraph (ZMod n)).Adj x y := fun hadj ↦ by
  subst hn; have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hdvd := (ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul hadj.ne).mp hadj
  rw [hx, hy, ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left ha hp.pos),
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left hb hp.pos)] at hdvd
  have hq_p : q ∣ a * b * p :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp (by convert hdvd using 1; ring)
  rcases hq.dvd_mul.mp (((Nat.coprime_primes hq hp).mpr hpq.symm).dvd_of_dvd_mul_right hq_p) with
    h | h
  · exact Nat.not_dvd_of_pos_of_lt ha0 ha h
  · exact Nat.not_dvd_of_pos_of_lt hb0 hb h

private lemma semiprime_adj_cross {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {x y : Ring.nonZeroZeroDivisors (ZMod (p * q))} {a b : ℕ}
    (hx : x.val = ((p * a : ℕ) : ZMod (p * q))) (hy : y.val = ((q * b : ℕ) : ZMod (p * q)))
    (ha : a < q) (hb0 : 0 < b) (hb : b < p) :
    (zeroDivisorGraph (ZMod (p * q))).Adj x y := by
  rw [zeroDivisorGraph_adj_iff_val_ne, hx, hy]
  refine ⟨fun heq ↦ ?_,
    by rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]; exact ⟨a * b, by ring⟩⟩
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left ha hp.pos),
    ZMod.val_natCast_of_lt (mul_comm q p ▸ Nat.mul_lt_mul_of_pos_left hb hq.pos)] at hval
  exact Nat.not_dvd_of_pos_of_lt hb0 hb
    (((Nat.coprime_primes hp hq).mpr hpq).dvd_of_dvd_mul_left ⟨a, hval.symm⟩)

/-- Explicit graph isomorphism `Γ(ℤ/(pq)ℤ) ≃g K_{q-1, p-1}` for distinct primes `p ≠ q`. -/
@[expose] def zeroDivisorGraphSemiprimeIso {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    zeroDivisorGraph (ZMod (p * q)) ≃g completeBipartiteGraph (Fin (q - 1)) (Fin (p - 1)) :=
  Iso.symm
    { toFun := fun
        | .inl i => ⟨((p * (i.val + 1) : ℕ) : ZMod (p * q)),
            by exact semiprime_mul_mem hp hq rfl (by omega) (by have := hq.two_le; omega)⟩
        | .inr j => ⟨((q * (j.val + 1) : ℕ) : ZMod (p * q)),
            by
              exact semiprime_mul_mem hq hp (mul_comm p q) (by omega)
                (by have := hp.two_le; omega)⟩
      invFun := fun x ↦
        if hpx : p ∣ x.val.val then
          .inl ⟨x.val.val / p - 1, by
            have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
            have hx0 : 0 < x.val.val :=
                Nat.pos_of_ne_zero fun h ↦ x.property.1 ((ZMod.val_eq_zero _).mp h)
            have := Nat.div_pos (Nat.le_of_dvd hx0 hpx) hp.pos
            have := Nat.div_lt_of_lt_mul (ZMod.val_lt x.val); omega⟩
        else
          .inr ⟨x.val.val / q - 1, by
            have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
            have hx0 : 0 < x.val.val :=
                Nat.pos_of_ne_zero fun h ↦ x.property.1 ((ZMod.val_eq_zero _).mp h)
            have hqx := semiprime_dvd_right_of_not_dvd hp hq hpx
            have := Nat.div_pos (Nat.le_of_dvd hx0 hqx) hq.pos
            have := Nat.div_lt_of_lt_mul
              (show x.val.val < q * p from mul_comm p q ▸ ZMod.val_lt x.val)
            omega⟩
      left_inv := fun s ↦ by
        rcases s with i | j
        · have hlt := Nat.mul_lt_mul_of_pos_left
            (show i.val + 1 < q by have := hq.two_le; omega) hp.pos
          have hdvd : p ∣ ((p * (i.val + 1) : ℕ) : ZMod (p * q)).val := by
            rw [ZMod.val_natCast_of_lt hlt]; exact dvd_mul_right p _
          simp only [hdvd, ↓reduceDIte, Sum.inl.injEq]; ext1
          change ((p * (i.val + 1) : ℕ) : ZMod (p * q)).val / p - 1 = i.val
          rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ hp.pos]; omega
        · have hj_lt : j.val + 1 < p := by have := hp.two_le; omega
          have hlt : q * (j.val + 1) < p * q :=
            mul_comm q p ▸ Nat.mul_lt_mul_of_pos_left hj_lt hq.pos
          have hndvd : ¬ p ∣ ((q * (j.val + 1) : ℕ) : ZMod (p * q)).val := by
            rw [ZMod.val_natCast_of_lt hlt]; intro h
            exact (hp.dvd_mul.mp h).elim
              (fun hpq' ↦ hpq ((hq.eq_one_or_self_of_dvd p hpq').resolve_left hp.ne_one))
              (Nat.not_dvd_of_pos_of_lt (by omega) hj_lt)
          simp only [hndvd, ↓reduceDIte, Sum.inr.injEq]; ext1
          change ((q * (j.val + 1) : ℕ) : ZMod (p * q)).val / q - 1 = j.val
          rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ hq.pos]; omega
      right_inv := fun x ↦ by
        have : NeZero (p * q) := ⟨mul_ne_zero hp.ne_zero hq.ne_zero⟩
        have hx0 : 0 < x.val.val :=
            Nat.pos_of_ne_zero fun h ↦ x.property.1 ((ZMod.val_eq_zero _).mp h)
        by_cases hpx : p ∣ x.val.val
        · simp only [hpx, ↓reduceDIte]; ext1
          change ((p * (x.val.val / p - 1 + 1) : ℕ) : ZMod (p * q)) = x.val
          rw [Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd hx0 hpx) hp.pos),
            Nat.mul_div_cancel' hpx, ZMod.natCast_zmod_val]
        · have hqx := semiprime_dvd_right_of_not_dvd hp hq hpx
          simp only [hpx, ↓reduceDIte]; ext1
          change ((q * (x.val.val / q - 1 + 1) : ℕ) : ZMod (p * q)) = x.val
          rw [Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd hx0 hqx) hq.pos),
            Nat.mul_div_cancel' hqx, ZMod.natCast_zmod_val]
      map_rel_iff' := fun {s t} ↦ by
        rcases s with i | j <;> rcases t with i' | j'
        · exact ⟨fun h ↦ False.elim (semiprime_not_adj_same hp hq hpq rfl rfl rfl
            (by omega) (by have := hq.two_le; omega) (by omega) (by have := hq.two_le; omega) h),
            fun h ↦ False.elim (by simp at h)⟩
        · exact ⟨fun _ ↦ by simp, fun _ ↦ semiprime_adj_cross hp hq hpq rfl rfl
            (by have := hq.two_le; omega) (by omega) (by have := hp.two_le; omega)⟩
        · exact ⟨fun _ ↦ by simp, fun _ ↦ (semiprime_adj_cross hp hq hpq rfl rfl
            (by have := hq.two_le; omega) (by omega) (by have := hp.two_le; omega)).symm⟩
        · exact ⟨fun h ↦ False.elim (semiprime_not_adj_same hq hp hpq.symm (mul_comm p q)
            rfl rfl (by omega) (by have := hp.two_le; omega) (by omega)
            (by have := hp.two_le; omega) h),
            fun h ↦ False.elim (by simp at h)⟩ }

/-- Inverse evaluation of `zeroDivisorGraphSemiprimeIso` on a left-part vertex `Sum.inl i`. -/
@[simp] theorem zeroDivisorGraphSemiprimeIso_symm_inl {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (i : Fin (q - 1)) :
    ((zeroDivisorGraphSemiprimeIso hp hq hpq).symm (Sum.inl i) : ZMod (p * q)) =
      (p * (i.val + 1) : ℕ) := rfl

/-- Inverse evaluation of `zeroDivisorGraphSemiprimeIso` on a right-part vertex `Sum.inr j`. -/
@[simp] theorem zeroDivisorGraphSemiprimeIso_symm_inr {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (j : Fin (p - 1)) :
    ((zeroDivisorGraphSemiprimeIso hp hq hpq).symm (Sum.inr j) : ZMod (p * q)) =
      (q * (j.val + 1) : ℕ) := rfl

/-- Forward evaluation of `zeroDivisorGraphSemiprimeIso` on a `p`-multiple zero divisor. -/
@[simp] theorem zeroDivisorGraphSemiprimeIso_apply_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {x : Ring.nonZeroZeroDivisors (ZMod (p * q))} (hpx : p ∣ x.val.val) :
    (zeroDivisorGraphSemiprimeIso hp hq hpq x).map Fin.val Fin.val =
        Sum.inl (x.val.val / p - 1) := by
  change (if h : p ∣ x.val.val then Sum.inl _ else Sum.inr _).map Fin.val Fin.val = _
  simp [hpx]

/-- Forward evaluation of `zeroDivisorGraphSemiprimeIso` on a zero divisor not divisible by `p`. -/
@[simp] theorem zeroDivisorGraphSemiprimeIso_apply_of_not_dvd {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) {x : Ring.nonZeroZeroDivisors (ZMod (p * q))}
    (hpx : ¬ p ∣ x.val.val) :
    (zeroDivisorGraphSemiprimeIso hp hq hpq x).map Fin.val Fin.val =
        Sum.inr (x.val.val / q - 1) := by
  change (if h : p ∣ x.val.val then Sum.inl _ else Sum.inr _).map Fin.val Fin.val = _
  simp [hpx]

/-- For distinct primes `p ≠ q`, `SimpleGraph.zeroDivisorGraph (ZMod (p * q))` is bipartite. -/
theorem zeroDivisorGraph_zmod_mul_primes_isBipartite {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : (zeroDivisorGraph (ZMod (p * q))).IsBipartite :=
  by
  have hcol : (completeBipartiteGraph (Fin (q - 1)) (Fin (p - 1))).IsBipartite :=
    ⟨Coloring.mk (Sum.elim (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (1 : Fin 2)))
      (by rintro (a | a) (b | b) <;> simp)⟩
  exact hcol.of_hom (zeroDivisorGraphSemiprimeIso hp hq hpq).toHom

/-- For distinct primes `p ≠ q`, `zeroDivisorGraph (ZMod (p * q))` is complete multipartite. -/
theorem zeroDivisorGraph_zmod_mul_primes_isCompleteMultipartite {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) :
    (zeroDivisorGraph (ZMod (p * q))).IsCompleteMultipartite :=
  IsCompleteMultipartite.comap (zeroDivisorGraphSemiprimeIso hp hq hpq).toEmbedding
    ⟨by rintro (a | a) (b | b) (c | c) <;> simp⟩

/-- For distinct primes `p ≠ q`, `SimpleGraph.zeroDivisorGraph (ZMod (p * q))` is a cograph. -/
theorem zeroDivisorGraph_zmod_mul_primes_isCograph {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : (zeroDivisorGraph (ZMod (p * q))).IsCograph :=
  (zeroDivisorGraph_zmod_mul_primes_isCompleteMultipartite hp hq hpq).isCograph

/-- For distinct primes `p ≠ q`, `SimpleGraph.zeroDivisorGraph (ZMod (p * q))` is monopolar. -/
theorem zeroDivisorGraph_zmod_mul_primes_isMonopolar {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : (zeroDivisorGraph (ZMod (p * q))).IsMonopolar :=
  (zeroDivisorGraph_zmod_mul_primes_isBipartite hp hq hpq).isMonopolar

/-- For distinct primes `p ≠ q`, `SimpleGraph.zeroDivisorGraph (ZMod (p * q))` is polar. -/
theorem zeroDivisorGraph_zmod_mul_primes_isPolar {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : (zeroDivisorGraph (ZMod (p * q))).IsPolar :=
  (zeroDivisorGraph_zmod_mul_primes_isMonopolar hp hq hpq).isPolar

private lemma mem_proper_divisors_sq_mul_prime {p q d : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : d ∣ p ^ 2 * q) (hd1 : 1 < d) (hdlt : d < p ^ 2 * q) :
    d = p ∨ d = p ^ 2 ∨ d = q ∨ d = p * q := by
  by_cases hqd : q ∣ d
  · obtain ⟨c, rfl⟩ := hqd
    obtain ⟨k, hk_le, rfl⟩ :=
      (Nat.dvd_prime_pow hp).mp ((Nat.mul_dvd_mul_iff_left hq.pos).mp (mul_comm (p ^ 2) q ▸ hd))
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (mul_one q)))
    · exact Or.inr (Or.inr (Or.inr (by ring)))
    · exfalso; rw [mul_comm] at hdlt; exact lt_irrefl _ hdlt
  · obtain ⟨k, hk_le, rfl⟩ :=
      (Nat.dvd_prime_pow hp).mp ((hq.coprime_iff_not_dvd.mpr hqd).symm.dvd_of_dvd_mul_right hd)
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [pow_zero] at hd1; omega
    · exact Or.inl (pow_one p)
    · exact Or.inr (Or.inl rfl)

/-- For distinct primes `p ≠ q`, `SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))` is monopolar.
-/
theorem zeroDivisorGraph_zmod_sq_mul_prime_isMonopolar {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : (zeroDivisorGraph (ZMod (p ^ 2 * q))).IsMonopolar := by
  have : NeZero (p ^ 2 * q) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero⟩
  have hcop_pq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  let A : Set (Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q))) := {x | ¬ q ∣ x.val.val}
  refine isMonopolar_iff.mpr ⟨A, fun x hx y hy hxy hadj ↦
    (hq.dvd_mul.mp (dvd_trans (dvd_mul_left q _)
      ((ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul hxy).mp hadj))).elim hx hy,
    isClusterGraph_iff.mpr ?_⟩
  rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huv hvw huw
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, A] at hu hv hw
  have hadj_p : ∀ {x y : Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q))},
      q ∣ x.val.val → (zeroDivisorGraph (ZMod (p ^ 2 * q))).Adj x y → p ∣ y.val.val :=
    fun {x y} hqx hadj ↦ by
      by_contra hnpy
      have hx0 : 0 < x.val.val :=
          Nat.pos_of_ne_zero fun h ↦ x.property.1 ((ZMod.val_eq_zero x.val).mp h)
      have hp2_x : p ^ 2 ∣ x.val.val :=
        ((hp.coprime_iff_not_dvd.mpr hnpy).pow_left 2).dvd_of_dvd_mul_right
          (dvd_trans (dvd_mul_right (p ^ 2) q)
            ((ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul hadj.ne).mp hadj))
      exact not_le_of_gt (ZMod.val_lt x.val)
        (Nat.le_of_dvd hx0 ((hcop_pq.pow_left 2).mul_dvd_of_dvd_of_dvd hp2_x hqx))
  change (zeroDivisorGraph (ZMod (p ^ 2 * q))).Adj u w
  exact (ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul (Subtype.coe_ne_coe.mpr huw)).mpr
    (dvd_trans ⟨q, by ring⟩ (mul_dvd_mul
      (hcop_pq.mul_dvd_of_dvd_of_dvd (hadj_p hv huv.symm) hu)
      (hcop_pq.mul_dvd_of_dvd_of_dvd (hadj_p hv hvw) hw)))

/-- For distinct primes `p ≠ q`, `SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))` is polar. -/
theorem zeroDivisorGraph_zmod_sq_mul_prime_isPolar {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : (zeroDivisorGraph (ZMod (p ^ 2 * q))).IsPolar :=
  (zeroDivisorGraph_zmod_sq_mul_prime_isMonopolar hp hq hpq).isPolar

private lemma sq_mul_prime_four_divisors_props {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (q ∣ p ^ 2 * q ∧ 1 < q ∧ q < p ^ 2 * q) ∧
    (p ^ 2 ∣ p ^ 2 * q ∧ 1 < p ^ 2 ∧ p ^ 2 < p ^ 2 * q) ∧
    (p * q ∣ p ^ 2 * q ∧ 1 < p * q ∧ p * q < p ^ 2 * q) ∧
    (p ∣ p ^ 2 * q ∧ 1 < p ∧ p < p ^ 2 * q) ∧
    (p ^ 2 * q ∣ q * p ^ 2 ∧ p ^ 2 * q ∣ p ^ 2 * (p * q) ∧ p ^ 2 * q ∣ (p * q) * p) ∧
    (¬ p ^ 2 * q ∣ q * (p * q) ∧ ¬ p ^ 2 * q ∣ p ^ 2 * p ∧ ¬ p ^ 2 * q ∣ q * p) := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hp_sq : 4 ≤ p ^ 2 := by rw [sq]; nlinarith
  have hlt_pq : p * q < p ^ 2 * q := by
    rw [sq, mul_assoc]; exact (Nat.lt_mul_iff_one_lt_left (mul_pos hp.pos hq.pos)).mpr hp.one_lt
  refine ⟨⟨dvd_mul_left q _, hq.one_lt, by nlinarith⟩,
    ⟨dvd_mul_right _ q, by omega, by nlinarith⟩,
    ⟨⟨p, by ring⟩, by nlinarith, hlt_pq⟩,
    ⟨⟨p * q, by ring⟩, hp.one_lt, by nlinarith⟩,
    ⟨⟨1, by ring⟩, ⟨p, by ring⟩, ⟨1, by ring⟩⟩,
    ⟨fun h ↦ hpq ((hq.eq_one_or_self_of_dvd p ((Nat.mul_dvd_mul_iff_left
      (mul_pos hp.pos hq.pos)).mp (by convert h using 1 <;> ring))).resolve_left hp.ne_one),
     fun h ↦ hpq.symm ((hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow (by
      convert dvd_trans (dvd_mul_left q (p ^ 2)) h using 1; ring : q ∣ p ^ 3))).resolve_left
      hq.ne_one),
     Nat.not_dvd_of_pos_of_lt (mul_pos hq.pos hp.pos) (mul_comm q p ▸ hlt_pq)⟩⟩

/-- For distinct primes `p ≠ q`, `zeroDivisorGraph (ZMod (p ^ 2 * q))` is not a cograph. -/
theorem not_zeroDivisorGraph_zmod_sq_mul_prime_isCograph {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : ¬ (zeroDivisorGraph (ZMod (p ^ 2 * q))).IsCograph := by
  obtain ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩, ⟨h3a, h3b, h3c⟩, ⟨h4a, h4b, h4c⟩,
    ⟨h12, h23, h34⟩, ⟨hn13, hn24, hn14⟩⟩ := sq_mul_prime_four_divisors_props hp hq hpq
  exact not_zeroDivisorGraph_zmod_isCograph_of_four_divisors
    h1a h1b h1c h2a h2b h2c h3a h3b h3c h4a h4b h4c h12 h23 h34 hn13 hn24 hn14

private lemma isPseudoCograph_of_even_three_strata {n : ℕ} [NeZero n] (h2 : 2 ∣ n) (hn : 2 < n)
    (d : Fin 3 → ℕ)
    (hcov : ∀ {g : ℕ}, g ∣ n → 1 < g → g < n → g ≠ n / 2 → ∃ i : Fin 3, g = d i) :
    (zeroDivisorGraph (ZMod n)).IsPseudoCograph := by
  let v₀ : Ring.nonZeroZeroDivisors (ZMod n) :=
    ⟨((n / 2 : ℕ) : ZMod n), ZMod.half_mem_nonZeroZeroDivisors h2 hn⟩
  refine IsPseudoCograph.of_induce_compl_singleton
    (induce_compl_singleton_isCograph_of_divisorQuotient v₀ d
      (isCograph_of_ncard_le_three (by simp)) fun w ↦ ?_)
  obtain ⟨hd, hd1, hdlt⟩ := ZMod.mem_proper_divisors_of_zeroDivisor w.val
  refine hcov hd hd1 hdlt fun heq ↦ w.property (Set.mem_singleton_iff.mpr ?_)
  have hw : w.val ∈ ZMod.zeroDivisorStratum n (n / 2) := heq
  rwa [ZMod.zeroDivisorStratum_half_eq_singleton h2 hn, Set.mem_singleton_iff] at hw

/-- For distinct primes `p ≠ q`, `SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))` is a
pseudo-cograph iff `p = 2` or `q = 2`. -/
theorem zeroDivisorGraph_zmod_sq_mul_prime_isPseudoCograph_iff {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) :
    (zeroDivisorGraph (ZMod (p ^ 2 * q))).IsPseudoCograph ↔ p = 2 ∨ q = 2 := by
  constructor
  · intro hps; by_contra hnot; rcases not_or.mp hnot with ⟨hp2, hq2⟩
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hp_sq : 9 ≤ p ^ 2 := by rw [sq]; nlinarith
    obtain ⟨⟨h1a, h1b, h1c⟩, ⟨h2a, h2b, h2c⟩, ⟨h3a, h3b, h3c⟩, ⟨h4a, h4b, h4c⟩,
      ⟨h12, h23, h34⟩, ⟨hn13, hn24, hn14⟩⟩ := sq_mul_prime_four_divisors_props hp hq hpq
    refine not_zeroDivisorGraph_zmod_isPseudoCograph_of_four_divisors
      h1a h1b h1c h2a h2b h2c h3a h3b h3c h4a h4b h4c h12 h23 h34 hn13 hn24 hn14 ?_ ?_ ?_ ?_ hps
    · rw [Nat.mul_div_cancel _ hq.pos]; omega
    · rw [Nat.mul_div_right q (by positivity)]; exact hq2
    · rw [show p ^ 2 * q = p * (p * q) by ring, Nat.mul_div_left p (mul_pos hp.pos hq.pos)]
      exact hp2
    · rw [show p ^ 2 * q = (p * q) * p by ring, Nat.mul_div_cancel _ hp.pos]; nlinarith
  · rintro (rfl | rfl)
    · have hq3 : 3 ≤ q := by have := hq.two_le; omega
      have : NeZero (2 ^ 2 * q) := ⟨by omega⟩
      refine isPseudoCograph_of_even_three_strata ⟨2 * q, by ring⟩ (by omega) ![2, 4, q]
        fun hd hd1 hdlt hne ↦ ?_
      rcases mem_proper_divisors_sq_mul_prime Nat.prime_two hq hd hd1 hdlt with h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · omega
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hp_sq : 9 ≤ p ^ 2 := by rw [sq]; nlinarith
      have : NeZero (p ^ 2 * 2) := ⟨by positivity⟩
      refine isPseudoCograph_of_even_three_strata ⟨p ^ 2, by ring⟩ (by omega) ![2, p, p * 2]
        fun hd hd1 hdlt hne ↦ ?_
      rcases mem_proper_divisors_sq_mul_prime hp Nat.prime_two hd hd1 hdlt with h | h | h | h
      · exact ⟨1, h⟩
      · exact absurd (h.trans (Nat.mul_div_left (p ^ 2) (by decide)).symm) hne
      · exact ⟨0, h⟩
      · exact ⟨2, h⟩


/-- Concrete witness (`6 = 2 * 3`): `SimpleGraph.zeroDivisorGraph (ZMod 6)` is a cograph. -/
theorem zeroDivisorGraph_zmod_six_isCograph : (zeroDivisorGraph (ZMod 6)).IsCograph :=
  zeroDivisorGraph_zmod_mul_primes_isCograph (p := 2) (q := 3) Nat.prime_two Nat.prime_three
    (by decide)

/-- Concrete witness (`6 = 2 * 3`): `SimpleGraph.zeroDivisorGraph (ZMod 6)` is polar. -/
theorem zeroDivisorGraph_zmod_six_isPolar : (zeroDivisorGraph (ZMod 6)).IsPolar :=
  zeroDivisorGraph_zmod_mul_primes_isPolar (p := 2) (q := 3) Nat.prime_two Nat.prime_three
    (by decide)

/-- Nontrivial edge/non-edge witness on `ZMod 6`. -/
theorem exists_adj_and_not_adj_zeroDivisorGraph_zmod_six :
    (∃ u v : Ring.nonZeroZeroDivisors (ZMod 6), (zeroDivisorGraph (ZMod 6)).Adj u v) ∧
    (∃ u v : Ring.nonZeroZeroDivisors (ZMod 6),
      u ≠ v ∧ ¬ (zeroDivisorGraph (ZMod 6)).Adj u v) := by
  let v2 : Ring.nonZeroZeroDivisors (ZMod 6) :=
    ⟨2, ZMod.natCast_mem_nonZeroZeroDivisors (d := 2) ⟨3, rfl⟩ (by decide) (by decide)⟩
  let v3 : Ring.nonZeroZeroDivisors (ZMod 6) :=
    ⟨3, ZMod.natCast_mem_nonZeroZeroDivisors (d := 3) ⟨2, rfl⟩ (by decide) (by decide)⟩
  let v4 : Ring.nonZeroZeroDivisors (ZMod 6) :=
    ⟨4, by rw [Ring.mem_nonZeroZeroDivisors_iff]
           exact ⟨by decide, 3, by decide, by decide⟩⟩
  exact ⟨⟨v2, v3, by rw [zeroDivisorGraph_adj_iff_val_ne]; exact ⟨by decide, by decide⟩⟩,
    ⟨v2, v4, fun h ↦ absurd (congrArg Subtype.val h) (by decide),
      by rw [zeroDivisorGraph_adj_iff_val_ne]; decide⟩⟩

/-- Nontrivial positive and negative membership witness for `ZMod.zeroDivisorStratum` on `ZMod 6`.
-/
theorem exists_mem_and_notMem_zeroDivisorStratum_zmod_six :
    (∃ x : Ring.nonZeroZeroDivisors (ZMod 6), x ∈ ZMod.zeroDivisorStratum 6 2) ∧
    (∃ x : Ring.nonZeroZeroDivisors (ZMod 6), x ∉ ZMod.zeroDivisorStratum 6 2) :=
  ⟨⟨⟨2, ZMod.natCast_mem_nonZeroZeroDivisors (d := 2) ⟨3, rfl⟩ (by decide) (by decide)⟩,
    ZMod.natCast_mem_zeroDivisorStratum (d := 2) ⟨3, rfl⟩ (by decide) (by decide)⟩,
   ⟨⟨3, ZMod.natCast_mem_nonZeroZeroDivisors (d := 3) ⟨2, rfl⟩ (by decide) (by decide)⟩,
    by rw [ZMod.mem_zeroDivisorStratum_iff]; decide⟩⟩

end SimpleGraph
