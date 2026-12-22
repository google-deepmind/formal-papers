module

public import PaperLib.Algebra.Order.QuadraticModule.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Real Ideals, Real Radicals, Marshall's Minimal-Prime Convexity, and Semiorderings

This module develops real ideals and real radicals over commutative rings, proves the intersection
representation of the real radical via support ideals of ring orderings, establishes Marshall's
theorem that minimal primes over `M`-convex ideals are `M`-convex and real, and constructs the
order-bounded valuation subring associated to a semiordering on a field.

## Main declarations

- `Ideal.IsReal`, `Ideal.realRadical`, `Ideal.isReal_realRadical`,
  `Ideal.sInf_supportIdeal_eq_realRadical`: real ideals, the real radical, and its representation as
  the intersection of support ideals of ring orderings.
- `Ideal.IsConvexWith`, `Ideal.IsConvexWith.radical`, `Ideal.IsConvexWith.of_mem_minimalPrimes`,
  `Ideal.IsConvexWith.isReal_of_mem_minimalPrimes`: `M`-convex ideals and Marshall's convexity
  theorem for minimal primes.
- `AddSubmonoid.IsSemiordering`, `AddSubmonoid.IsQuadraticModule.exists_le_isSemiordering`,
  `AddSubmonoid.IsSemiordering.valuationSubring`,
  `AddSubmonoid.IsSemiordering.mem_valuationSubring_iff`: semiorderings on fields and their
  order-bounded `ValuationSubring K`.

## References

* Jakob Cimprič, *Semiprime and real submodules of arbitrary modules are intersections of prime
  and real prime submodules*, arXiv:2610.15869 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Real ideals, the real radical, and Marshall's `M`-convex minimal-prime theorem -/

namespace Ideal

section RealRadical

variable {R : Type*} [CommRing R]

/-- An ideal `I` of a commutative ring `R` is *real* if `a ^ 2 + s ∈ I` for a sum of squares `s`
always implies `a ∈ I`. -/
def IsReal (I : Ideal R) : Prop :=
  ∀ ⦃a s : R⦄, IsSumSq s → a ^ 2 + s ∈ I → a ∈ I

/-- Explicit definitional formula for `Ideal.IsReal`. -/
theorem isReal_def (I : Ideal R) :
    I.IsReal = ∀ ⦃a s : R⦄, IsSumSq s → a ^ 2 + s ∈ I → a ∈ I := rfl

/-- Unfolding characterization of `Ideal.IsReal`. -/
@[simp, grind =] theorem isReal_iff {I : Ideal R} :
    I.IsReal ↔ ∀ ⦃a s : R⦄, IsSumSq s → a ^ 2 + s ∈ I → a ∈ I := Iff.rfl

/-- Every real ideal is radical (`I.IsRadical`). -/
theorem IsReal.isRadical {I : Ideal R} (hI : I.IsReal) : I.IsRadical := by
  have h2pow : ∀ (k : ℕ) {a : R}, a ^ (2 ^ k) ∈ I → a ∈ I := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => intro a ha; rw [pow_succ, pow_mul] at ha; exact ih (hI IsSumSq.zero (by simpa))
  rintro a ⟨n, han⟩
  have hlt : n ≤ 2 ^ n := (Nat.lt_pow_self (by decide : 1 < 2)).le
  exact h2pow n (by rw [← Nat.sub_add_cancel hlt, pow_add]; exact I.mul_mem_left _ han)

/-- Non-vacuity witness: `(⊥ : Ideal ℤ)` is a real ideal on the nontrivial ring `ℤ`. -/
theorem isReal_bot_int : (⊥ : Ideal ℤ).IsReal := by
  intro a s hs has
  rw [Ideal.mem_bot] at has ⊢
  have hs0 : 0 ≤ s := hs.nonneg
  have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
  nlinarith

/-- Non-tautology witness: `Ideal.span {(4 : ℤ)}` is not a real ideal on `ℤ`. -/
theorem not_isReal_span_four_int : ¬ (Ideal.span {(4 : ℤ)}).IsReal := by
  intro h
  have hmem : (2 : ℤ) ∈ Ideal.span {(4 : ℤ)} :=
    h (a := 2) (s := 0) IsSumSq.zero (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem; omega

/-- For any ring ordering `P`, its prime support ideal `P.supportIdeal hP.isSpanning` is real. -/
theorem _root_.Subsemiring.IsOrdering.isReal_supportIdeal {P : Subsemiring R}
    (hP : P.IsOrdering) : (P.supportIdeal hP.isSpanning).IsReal := by
  intro a s hs has
  have hneg : -(a ^ 2 + s) ∈ P :=
    (Subsemiring.mem_support.mp ((Subsemiring.mem_supportIdeal hP.isSpanning).mp has)).2
  have hna2 : -(a ^ 2) ∈ P := by simpa using P.add_mem hneg (hP.isPreordering.mem_of_isSumSq hs)
  have ha2 : a ^ 2 ∈ P.supportIdeal hP.isSpanning :=
    (Subsemiring.mem_supportIdeal hP.isSpanning).mpr
      (Subsemiring.mem_support.mpr ⟨hP.isPreordering.pow_two_mem a, hna2⟩)
  exact hP.isPrime_supportIdeal.mem_of_pow_mem 2 ha2

private lemma pow_succ_add_eq_pow_add_isSumSq {x y : R} (hx : IsSumSq x) (hy : IsSumSq y) :
    ∀ n : ℕ, ∃ s : R, IsSumSq s ∧ (x + y) ^ (n + 1) = x ^ (n + 1) + s
  | 0 => ⟨y, hy, by ring⟩
  | n + 1 => by
    obtain ⟨s, hs, ih⟩ := pow_succ_add_eq_pow_add_isSumSq hx hy n
    have hxn : IsSumSq (x ^ (n + 1)) :=
      Subsemiring.mem_sumSq.mp ((Subsemiring.sumSq R).pow_mem (Subsemiring.mem_sumSq.mpr hx) _)
    refine ⟨x ^ (n + 1) * y + s * x + s * y, ((hxn.mul hy).add (hs.mul hx)).add (hs.mul hy), ?_⟩
    calc (x + y) ^ (n + 2) = (x + y) ^ (n + 1) * (x + y) := pow_succ (x + y) (n + 1)
      _ = (x ^ (n + 1) + s) * (x + y) := by rw [ih]
      _ = x ^ (n + 2) + (x ^ (n + 1) * y + s * x + s * y) := by ring

private lemma mul_pow_add_mem_aux {I : Ideal R} {u v : R} (hu : IsSumSq u) (hv : IsSumSq v) :
    ∀ (k m n : ℕ), m + n = k → ∀ {c σ₁ σ₂ : R}, IsSumSq c → IsSumSq σ₁ → IsSumSq σ₂ →
      c * u ^ m + σ₁ ∈ I → c * v ^ n + σ₂ ∈ I →
      ∃ σ₃ : R, IsSumSq σ₃ ∧ c * (u + v) ^ (m + n) + σ₃ ∈ I
  | _, 0, n, _, c, σ₁, _, _, hσ₁, _, hm, _ => by
    have huv : IsSumSq ((u + v) ^ n) := Subsemiring.mem_sumSq.mp
      ((Subsemiring.sumSq R).pow_mem (Subsemiring.mem_sumSq.mpr (hu.add hv)) n)
    refine ⟨(u + v) ^ n * σ₁, huv.mul hσ₁, ?_⟩
    exact (show c * (u + v) ^ (0 + n) + (u + v) ^ n * σ₁ =
      (u + v) ^ n * (c * u ^ 0 + σ₁) by ring) ▸ I.mul_mem_left _ hm
  | _, m + 1, 0, _, c, _, σ₂, _, _, hσ₂, _, hn => by
    have huv : IsSumSq ((u + v) ^ (m + 1)) := Subsemiring.mem_sumSq.mp
      ((Subsemiring.sumSq R).pow_mem (Subsemiring.mem_sumSq.mpr (hu.add hv)) (m + 1))
    refine ⟨(u + v) ^ (m + 1) * σ₂, huv.mul hσ₂, ?_⟩
    exact (show c * (u + v) ^ (m + 1 + 0) + (u + v) ^ (m + 1) * σ₂ =
      (u + v) ^ (m + 1) * (c * v ^ 0 + σ₂) by ring) ▸ I.mul_mem_left _ hn
  | k + 1, m + 1, n + 1, hk, c, σ₁, σ₂, hc, hσ₁, hσ₂, hm, hn => by
    obtain ⟨τ₁, hτ₁, ih₁⟩ := mul_pow_add_mem_aux hu hv k m (n + 1) (by omega) (hc.mul hu) hσ₁
      (hu.mul hσ₂) (by simpa [pow_succ', mul_assoc] using hm)
      ((show c * u * v ^ (n + 1) + u * σ₂ = u * (c * v ^ (n + 1) + σ₂) by ring) ▸
        I.mul_mem_left u hn)
    obtain ⟨τ₂, hτ₂, ih₂⟩ := mul_pow_add_mem_aux hu hv k (m + 1) n (by omega) (hc.mul hv)
      (hv.mul hσ₁) hσ₂
      ((show c * v * u ^ (m + 1) + v * σ₁ = v * (c * u ^ (m + 1) + σ₁) by ring) ▸
        I.mul_mem_left v hm)
      (by simpa [pow_succ', mul_assoc] using hn)
    refine ⟨τ₁ + τ₂, hτ₁.add hτ₂, ?_⟩
    have hrew : c * (u + v) ^ (m + 1 + (n + 1)) + (τ₁ + τ₂) =
        (c * u * (u + v) ^ (m + (n + 1)) + τ₁) + (c * v * (u + v) ^ (m + 1 + n) + τ₂) := by
      rw [show m + 1 + n = m + (n + 1) by omega,
        show m + 1 + (n + 1) = (m + (n + 1)) + 1 by omega, pow_succ]
      ring
    exact hrew ▸ I.add_mem ih₁ ih₂

/-- The *real radical* `{a ∈ R | ∃ m : ℕ, ∃ s : R, IsSumSq s ∧ a ^ (2 * m) + s ∈ I}` of an ideal
`I` of a commutative ring `R`. -/
def realRadical (I : Ideal R) : Ideal R where
  carrier := {a : R | ∃ (m : ℕ) (s : R), IsSumSq s ∧ a ^ (2 * m) + s ∈ I}
  zero_mem' := ⟨1, 0, IsSumSq.zero, by simp⟩
  add_mem' {a b} := by
    rintro ⟨m, s₁, hs₁, ha⟩ ⟨n, s₂, hs₂, hb⟩
    have ha' : a ^ (2 * (m + 1)) + a ^ 2 * s₁ ∈ I :=
      (show a ^ (2 * (m + 1)) + a ^ 2 * s₁ = a ^ 2 * (a ^ (2 * m) + s₁) by ring) ▸
        I.mul_mem_left _ ha
    have hb' : b ^ (2 * (n + 1)) + b ^ 2 * s₂ ∈ I :=
      (show b ^ (2 * (n + 1)) + b ^ 2 * s₂ = b ^ 2 * (b ^ (2 * n) + s₂) by ring) ▸
        I.mul_mem_left _ hb
    let u : R := 2 * a ^ 2
    let v : R := 2 * b ^ 2
    have hu : IsSumSq u := (IsSumSq.natCast 2).mul (IsSquare.sq a).isSumSq
    have hv : IsSumSq v := (IsSumSq.natCast 2).mul (IsSquare.sq b).isSumSq
    have hu_mem : 1 * u ^ (m + 1) + (2 ^ (m + 1) : ℕ) * (a ^ 2 * s₁) ∈ I :=
      (show 1 * u ^ (m + 1) + ((2 ^ (m + 1) : ℕ) : R) * (a ^ 2 * s₁) =
        ((2 ^ (m + 1) : ℕ) : R) * (a ^ (2 * (m + 1)) + a ^ 2 * s₁) by push_cast; dsimp [u]; ring) ▸
        I.mul_mem_left _ ha'
    have hv_mem : 1 * v ^ (n + 1) + (2 ^ (n + 1) : ℕ) * (b ^ 2 * s₂) ∈ I :=
      (show 1 * v ^ (n + 1) + ((2 ^ (n + 1) : ℕ) : R) * (b ^ 2 * s₂) =
        ((2 ^ (n + 1) : ℕ) : R) * (b ^ (2 * (n + 1)) + b ^ 2 * s₂) by push_cast; dsimp [v]; ring) ▸
        I.mul_mem_left _ hb'
    obtain ⟨σ₃, hσ₃, hsum⟩ := mul_pow_add_mem_aux hu hv (m + 1 + (n + 1)) (m + 1) (n + 1) rfl
      IsSumSq.one ((IsSumSq.natCast _).mul ((IsSquare.sq a).isSumSq.mul hs₁))
      ((IsSumSq.natCast _).mul ((IsSquare.sq b).isSumSq.mul hs₂)) hu_mem hv_mem
    obtain ⟨s', hs', hexp⟩ := pow_succ_add_eq_pow_add_isSumSq (IsSquare.sq (a + b)).isSumSq
      (IsSquare.sq (a - b)).isSumSq (m + n + 1)
    refine ⟨m + n + 2, s' + σ₃, hs'.add hσ₃, ?_⟩
    have huv_eq : u + v = (a + b) ^ 2 + (a - b) ^ 2 := by dsimp [u, v]; ring
    have hpow_eq : (1 : R) * (u + v) ^ (m + 1 + (n + 1)) = (a + b) ^ (2 * (m + n + 2)) + s' := by
      rw [one_mul, huv_eq, show m + 1 + (n + 1) = (m + n + 1) + 1 by omega, hexp, ← pow_mul]
    exact (show (a + b) ^ (2 * (m + n + 2)) + (s' + σ₃) =
      1 * (u + v) ^ (m + 1 + (n + 1)) + σ₃ by linear_combination -hpow_eq) ▸ hsum
  smul_mem' c {a} := by
    rintro ⟨m, s, hs, ha⟩
    refine ⟨m, (c ^ m) ^ 2 * s, (IsSquare.sq (c ^ m)).isSumSq.mul hs, ?_⟩
    exact (show (c • a) ^ (2 * m) + (c ^ m) ^ 2 * s = c ^ (2 * m) * (a ^ (2 * m) + s) by
      rw [smul_eq_mul]; ring) ▸ I.mul_mem_left _ ha

/-- Explicit carrier formula for `Ideal.realRadical`. -/
theorem realRadical_def (I : Ideal R) :
    (I.realRadical : Set R) = {a : R | ∃ (m : ℕ) (s : R), IsSumSq s ∧ a ^ (2 * m) + s ∈ I} := rfl

/-- Membership characterization for `Ideal.realRadical`. -/
@[simp, grind =] theorem mem_realRadical_iff {I : Ideal R} {a : R} :
    a ∈ I.realRadical ↔ ∃ (m : ℕ) (s : R), IsSumSq s ∧ a ^ (2 * m) + s ∈ I := Iff.rfl

/-- Every ideal is contained in its real radical. -/
theorem le_realRadical {I : Ideal R} : I ≤ I.realRadical :=
  fun a ha ↦ ⟨1, 0, IsSumSq.zero, by simpa [sq] using I.mul_mem_left a ha⟩

/-- The classical nilradical `I.radical` is contained in `I.realRadical`. -/
theorem radical_le_realRadical {I : Ideal R} : I.radical ≤ I.realRadical := by
  rintro a ⟨n, han⟩
  refine ⟨n, 0, IsSumSq.zero, ?_⟩
  rw [add_zero, mul_comm, pow_mul]
  exact Ideal.pow_mem_of_mem I han _ (by decide)

/-- Monotonicity of `Ideal.realRadical`. -/
theorem realRadical_mono {I J : Ideal R} (h : I ≤ J) : I.realRadical ≤ J.realRadical :=
  fun _ ⟨m, s, hs, ha⟩ ↦ ⟨m, s, hs, h ha⟩

/-- For every ideal `I`, `I.realRadical` is a real ideal. -/
theorem isReal_realRadical (I : Ideal R) : I.realRadical.IsReal := by
  rintro a s hs ⟨m, s₀, hs₀, hmem⟩
  rcases eq_or_ne m 0 with rfl | hm
  · refine ⟨1, a ^ 2 * s₀, (IsSquare.sq a).isSumSq.mul hs₀, ?_⟩
    exact (show a ^ (2 * 1) + a ^ 2 * s₀ = a ^ 2 * ((a ^ 2 + s) ^ (2 * 0) + s₀) by ring) ▸
      I.mul_mem_left _ hmem
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    obtain ⟨s', hs', hexp⟩ := pow_succ_add_eq_pow_add_isSumSq (IsSquare.sq a).isSumSq hs
      (2 * k + 1)
    refine ⟨2 * (k + 1), s' + s₀, hs'.add hs₀, ?_⟩
    have hrew : a ^ (2 * (2 * (k + 1))) + (s' + s₀) = (a ^ 2 + s) ^ (2 * (k + 1)) + s₀ := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, hexp, ← pow_mul]; ring
    exact hrew ▸ hmem

/-- `I.realRadical` is the smallest real ideal containing `I`. -/
theorem realRadical_le_of_isReal {I J : Ideal R} (hJ : J.IsReal) (hIJ : I ≤ J) :
    I.realRadical ≤ J := by
  rintro a ⟨m, s, hs, hmem⟩
  have hmemJ : a ^ (2 * m) + s ∈ J := hIJ hmem
  rcases eq_or_ne m 0 with rfl | hm
  · exact hJ ((IsSquare.sq a).isSumSq.mul hs)
      (by simpa [mul_add] using J.mul_mem_left (a ^ 2) hmemJ)
  · exact hJ.isRadical ⟨m, hJ hs (by simpa [pow_mul'] using hmemJ)⟩

/-- Idempotence of `Ideal.realRadical`. -/
@[simp] theorem realRadical_idem (I : Ideal R) : I.realRadical.realRadical = I.realRadical :=
  le_antisymm (realRadical_le_of_isReal (isReal_realRadical I) le_rfl) le_realRadical

/-- An ideal is real if and only if it equals its real radical. -/
theorem isReal_iff_realRadical_eq_self {I : Ideal R} : I.IsReal ↔ I.realRadical = I :=
  ⟨fun h ↦ le_antisymm (realRadical_le_of_isReal h le_rfl) le_realRadical,
    fun h ↦ h ▸ isReal_realRadical I⟩

/-- **Real Radical Representation Theorem**: the intersection of the support ideals
`P.supportIdeal hP.isSpanning` over all ring orderings `P` of `R` satisfying
`(I : Set R) ⊆ P.supportIdeal hP.isSpanning` equals `I.realRadical`. -/
theorem sInf_supportIdeal_eq_realRadical (I : Ideal R) :
    sInf {J : Ideal R | ∃ (P : Subsemiring R) (hP : P.IsOrdering),
      (I : Set R) ⊆ (P.supportIdeal hP.isSpanning : Set R) ∧
        P.supportIdeal hP.isSpanning = J} = I.realRadical := by
  refine le_antisymm ?_ (le_sInf ?_)
  · intro f hf
    by_contra hf_rad
    let π := Ideal.Quotient.mk I
    have hnot_even : ∀ k : ℕ, -((π f) ^ (2 * k)) ∉ Subsemiring.sumSq (R ⧸ I) := by
      intro k hk
      have his : IsSumSq (-((π f) ^ (2 * k))) := Subsemiring.mem_sumSq.mp hk
      have hlift : ∀ {q : R ⧸ I}, IsSumSq q → ∃ s : R, IsSumSq s ∧ π s = q := by
        intro q hq
        induction hq with
        | zero => exact ⟨0, IsSumSq.zero, map_zero π⟩
        | sq_add x _ ih =>
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          obtain ⟨s, hs, rfl⟩ := ih
          exact ⟨a * a + s, IsSumSq.sq_add a hs, by simp [π]⟩
      obtain ⟨s, hs, hs_eq⟩ := hlift his
      have hmemI : f ^ (2 * k) + s ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_pow, hs_eq, add_neg_cancel]
      exact hf_rad ⟨k, s, hs, hmemI⟩
    have hnot_all : ¬ ∀ (Q : Subsemiring (R ⧸ I)) (hQ : Q.IsOrdering),
        Subsemiring.sumSq (R ⧸ I) ≤ Q → π f ∈ Q.supportIdeal hQ.isSpanning := by
      rw [Subsemiring.forall_mem_supportIdeal_iff_exists_neg_even_pow_mem le_rfl (π f)]
      push Not; exact hnot_even
    push Not at hnot_all
    obtain ⟨Q, hQ, -, hfQ⟩ := hnot_all
    let P : Subsemiring R := Q.comap π
    have hP : P.IsOrdering := hQ.comap π
    have hIP : (I : Set R) ⊆ (P.supportIdeal hP.isSpanning : Set R) := by
      intro x hx
      rw [SetLike.mem_coe, Subsemiring.supportIdeal_comap Q hQ.isSpanning π, Ideal.mem_comap,
        Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact (Q.supportIdeal hQ.isSpanning).zero_mem
    have hfP : f ∈ P.supportIdeal hP.isSpanning := Ideal.mem_sInf.mp hf ⟨P, hP, hIP, rfl⟩
    rw [Subsemiring.supportIdeal_comap Q hQ.isSpanning π, Ideal.mem_comap] at hfP
    exact hfQ hfP
  · rintro J ⟨P, hP, hIP, rfl⟩
    exact realRadical_le_of_isReal hP.isReal_supportIdeal hIP

end RealRadical

section ConvexMinimalPrimes

variable {R : Type*} [CommRing R]

/-- An ideal `I` is *convex with respect to* an additive submonoid `M` if `x + y ∈ I` for
`x, y ∈ M` implies `x ∈ I`. -/
def IsConvexWith (M : AddSubmonoid R) (I : Ideal R) : Prop :=
  ∀ ⦃x y : R⦄, x ∈ M → y ∈ M → x + y ∈ I → x ∈ I

/-- Explicit definitional formula for `Ideal.IsConvexWith`. -/
theorem isConvexWith_def (M : AddSubmonoid R) (I : Ideal R) :
    I.IsConvexWith M = ∀ ⦃x y : R⦄, x ∈ M → y ∈ M → x + y ∈ I → x ∈ I := rfl

/-- Unfolding characterization of `Ideal.IsConvexWith`. -/
@[simp, grind =] theorem isConvexWith_iff {M : AddSubmonoid R} {I : Ideal R} :
    I.IsConvexWith M ↔ ∀ ⦃x y : R⦄, x ∈ M → y ∈ M → x + y ∈ I → x ∈ I := Iff.rfl

/-- Antitonicity of `Ideal.IsConvexWith` in the cone `M`. -/
theorem IsConvexWith.anti {M₁ M₂ : AddSubmonoid R} {I : Ideal R} (h : M₁ ≤ M₂)
    (hI : I.IsConvexWith M₂) : I.IsConvexWith M₁ :=
  fun _ _ hx hy hxy ↦ hI (h hx) (h hy) hxy

/-- An ideal is real if and only if it is radical and convex with respect to `AddSubmonoid.sumSq R`.
-/
theorem isReal_iff_isRadical_and_isConvexWith_sumSq {I : Ideal R} :
    I.IsReal ↔ I.IsRadical ∧ I.IsConvexWith (AddSubmonoid.sumSq R) := by
  refine ⟨fun hI ↦ ⟨hI.isRadical, fun x y hx hy hxy ↦ ?_⟩, fun ⟨hrad, hconv⟩ a s hs has ↦ ?_⟩
  · have hx' : IsSumSq x := AddSubmonoid.mem_sumSq.mp hx
    have hy' : IsSumSq y := AddSubmonoid.mem_sumSq.mp hy
    induction hx' with
    | zero => exact I.zero_mem
    | sq_add c hs' ih =>
      rename_i s'
      have hc : c ∈ I := hI (hs'.add hy') (by simpa [sq, add_assoc] using hxy)
      have hrem : s' + y ∈ I :=
        (show s' + y = (c * c + s' + y) - c * c by ring) ▸ I.sub_mem hxy (I.mul_mem_left c hc)
      exact I.add_mem (I.mul_mem_left c hc) (ih (AddSubmonoid.mem_sumSq.mpr hs') hrem)
  · exact hrad ⟨2, hconv (AddSubmonoid.mem_sumSq.mpr (IsSquare.sq a).isSumSq)
      (AddSubmonoid.mem_sumSq.mpr hs) has⟩

private lemma pow_three_pow_mem_of_isConvexWith {M : AddSubmonoid R}
    (hM : M.IsQuadraticModule) {I : Ideal R} (hI : I.IsConvexWith M) :
    ∀ (k : ℕ) {a b : R}, a ∈ M → b ∈ M → (a + b) ^ (3 ^ k) ∈ I → a ^ (3 ^ k) ∈ I
  | 0, a, b, ha, hb, hab => by simpa using hI ha hb (by simpa using hab)
  | k + 1, a, b, ha, hb, hab => by
    have ha3 : a ^ 3 ∈ M := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ]; exact hM.sq_mul_mem a ha
    have hrem : (a + b) ^ 3 - a ^ 3 ∈ M := by
      have hrew : (a + b) ^ 3 - a ^ 3 = 3 • (a ^ 2 * b) + 3 • (b ^ 2 * a) + b ^ 2 * b := by
        rw [nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
      rw [hrew]
      exact M.add_mem (M.add_mem (M.nsmul_mem (hM.sq_mul_mem a hb) 3)
        (M.nsmul_mem (hM.sq_mul_mem b ha) 3)) (hM.sq_mul_mem b hb)
    have hab' : (a ^ 3 + ((a + b) ^ 3 - a ^ 3)) ^ (3 ^ k) ∈ I := by
      simpa [pow_succ', pow_mul] using hab
    simpa [pow_succ', pow_mul] using pow_three_pow_mem_of_isConvexWith hM hI k ha3 hrem hab'

/-- If `M` is a quadratic module and `I` is `M`-convex, then `I.radical` is `M`-convex. -/
theorem IsConvexWith.radical {M : AddSubmonoid R} (hM : M.IsQuadraticModule) {I : Ideal R}
    (hI : I.IsConvexWith M) : I.radical.IsConvexWith M := by
  rintro a b ha hb ⟨n, hab⟩
  have hle : n ≤ 3 ^ n := (Nat.lt_pow_self (by decide : 1 < 3)).le
  exact ⟨3 ^ n, pow_three_pow_mem_of_isConvexWith hM hI n ha hb
    (by rw [← Nat.sub_add_cancel hle, pow_add]; exact I.mul_mem_left _ hab)⟩

/-- **Marshall's Minimal-Prime Convexity Theorem**: if `M` is a quadratic module and `I` is an
`M`-convex ideal, then every minimal prime `p ∈ I.minimalPrimes` is `M`-convex. -/
theorem IsConvexWith.of_mem_minimalPrimes {M : AddSubmonoid R} (hM : M.IsQuadraticModule)
    {I p : Ideal R} (hI : I.IsConvexWith M) (hp : p ∈ I.minimalPrimes) :
    p.IsConvexWith M := by
  have _ : p.IsPrime := hp.isPrime
  intro a b ha hb hab
  let A := Localization.AtPrime p
  have hmem_rad : algebraMap R A (a + b) ∈ (I.map (algebraMap R A)).radical := by
    rw [IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes A p I hp]
    exact Ideal.mem_map_of_mem _ hab
  obtain ⟨n, hn⟩ := hmem_rad
  rw [IsLocalization.mem_map_algebraMap_iff p.primeCompl A] at hn
  obtain ⟨⟨i, s⟩, hn⟩ := hn
  rw [← map_pow, ← map_mul, IsLocalization.eq_iff_exists p.primeCompl] at hn
  obtain ⟨t, ht⟩ := hn
  let y : R := (t * s : p.primeCompl)
  have hy_notMem : y ∉ p := (t * s).property
  have hy_mul : y * (a + b) ^ n ∈ I :=
    (show y * (a + b) ^ n = (t : R) * (i : R) by dsimp [y]; linear_combination ht) ▸
      I.mul_mem_left _ i.property
  have hle : n ≤ 3 ^ n := (Nat.lt_pow_self (by decide : 1 < 3)).le
  have hy_3n : y * (a + b) ^ (3 ^ n) ∈ I := by
    have hrew : y * (a + b) ^ (3 ^ n) = (a + b) ^ (3 ^ n - n) * (y * (a + b) ^ n) := by
      calc y * (a + b) ^ (3 ^ n) = y * ((a + b) ^ (3 ^ n - n) * (a + b) ^ n) := by
            rw [← pow_add, Nat.sub_add_cancel hle]
        _ = (a + b) ^ (3 ^ n - n) * (y * (a + b) ^ n) := by ring
    exact hrew ▸ I.mul_mem_left _ hy_mul
  have hpos : 1 ≤ 2 * 3 ^ n := by have := Nat.one_le_pow n 3 (by decide); omega
  have hscaled : (y ^ 2 * a + y ^ 2 * b) ^ (3 ^ n) ∈ I := by
    have hrew : (y ^ 2 * a + y ^ 2 * b) ^ (3 ^ n) =
        y ^ (2 * 3 ^ n - 1) * (y * (a + b) ^ (3 ^ n)) := by
      calc (y ^ 2 * a + y ^ 2 * b) ^ (3 ^ n)
        _ = (y ^ 2) ^ (3 ^ n) * (a + b) ^ (3 ^ n) := by rw [← mul_add, mul_pow]
        _ = y ^ (2 * 3 ^ n) * (a + b) ^ (3 ^ n) := by rw [← pow_mul]
        _ = y ^ (2 * 3 ^ n - 1) * y * (a + b) ^ (3 ^ n) := by
            rw [← pow_succ, Nat.sub_add_cancel hpos]
        _ = y ^ (2 * 3 ^ n - 1) * (y * (a + b) ^ (3 ^ n)) := by ring
    exact hrew ▸ I.mul_mem_left _ hy_3n
  have hya_pow : (y ^ 2 * a) ^ (3 ^ n) ∈ p :=
    hp.le (pow_three_pow_mem_of_isConvexWith hM hI n (hM.sq_mul_mem y ha) (hM.sq_mul_mem y hb)
      hscaled)
  rcases hp.isPrime.mem_or_mem (hp.isPrime.mem_of_pow_mem (3 ^ n) hya_pow) with hy2 | ha_mem
  · exact False.elim (hy_notMem (hp.isPrime.mem_of_pow_mem 2 hy2))
  · exact ha_mem

/-- Every minimal prime over an `M`-convex ideal (for a quadratic module `M`) is a real ideal. -/
theorem IsConvexWith.isReal_of_mem_minimalPrimes {M : AddSubmonoid R} (hM : M.IsQuadraticModule)
    {I p : Ideal R} (hI : I.IsConvexWith M) (hp : p ∈ I.minimalPrimes) :
    p.IsReal :=
  isReal_iff_isRadical_and_isConvexWith_sumSq.mpr
    ⟨hp.isPrime.isRadical, (hI.of_mem_minimalPrimes hM hp).anti hM.sumSq_le⟩

/-- Non-vacuity witness: `(⊥ : Ideal ℤ)` is convex with respect to `AddSubmonoid.sumSq ℤ`. -/
theorem isConvexWith_sumSq_bot_int : (⊥ : Ideal ℤ).IsConvexWith (AddSubmonoid.sumSq ℤ) :=
  (isReal_iff_isRadical_and_isConvexWith_sumSq.mp isReal_bot_int).2

/-- Non-tautology witness: `Ideal.span {(2 : ℤ)}` is not convex with respect to
`AddSubmonoid.sumSq ℤ`. -/
theorem not_isConvexWith_sumSq_span_two_int :
    ¬ (Ideal.span {(2 : ℤ)}).IsConvexWith (AddSubmonoid.sumSq ℤ) := by
  intro h
  have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := h (AddSubmonoid.mem_sumSq.mpr IsSumSq.one)
    (AddSubmonoid.mem_sumSq.mpr IsSumSq.one) (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1; omega

end ConvexMinimalPrimes

end Ideal

/-! ### Semiorderings on fields and their bounded valuation subrings -/

namespace AddSubmonoid

section Semiordering

variable {K : Type*} [Field K]

/-- An additive submonoid `S` of a field `K` is a *semiordering* if `S` is a pointed, spanning
quadratic module. -/
def IsSemiordering (S : AddSubmonoid K) : Prop :=
  S.IsQuadraticModule ∧ S.IsPointed ∧ S.IsSpanning

/-- Explicit definitional formula for `AddSubmonoid.IsSemiordering`. -/
theorem isSemiordering_def (S : AddSubmonoid K) :
    S.IsSemiordering = (S.IsQuadraticModule ∧ S.IsPointed ∧ S.IsSpanning) := rfl

/-- Unfolding characterization of `AddSubmonoid.IsSemiordering`. -/
@[simp, grind =] theorem isSemiordering_iff {S : AddSubmonoid K} :
    S.IsSemiordering ↔ S.IsQuadraticModule ∧ S.IsPointed ∧ S.IsSpanning := Iff.rfl

/-- In a field `K`, a quadratic module `S` is pointed if and only if `-1 ∉ S`. -/
theorem IsQuadraticModule.isPointed_iff_neg_one_notMem {S : AddSubmonoid K}
    (hQ : S.IsQuadraticModule) : S.IsPointed ↔ (-1 : K) ∉ S := by
  refine ⟨fun hp hneg ↦ one_ne_zero (hp.eq_zero_of_mem_of_neg_mem hQ.one_mem hneg), fun hneg ↦ ?_⟩
  have h2 : (2 : K) ≠ 0 := fun h20 ↦ by
    have heq : (1 : K) = -1 := by linear_combination h20
    exact hneg (heq ▸ hQ.one_mem)
  intro x hx hnx
  by_contra hx0
  have hid : (-1 : K) = ((1 - x⁻¹) * 2⁻¹) ^ 2 * x + ((1 + x⁻¹) * 2⁻¹) ^ 2 * (-x) := by
    field_simp; ring
  exact hneg (hid ▸ S.add_mem (hQ.sq_mul_mem _ hx) (hQ.sq_mul_mem _ hnx))

/-- Every proper quadratic module (`-1 ∉ S₀`) of a field `K` extends to a semiordering. -/
theorem IsQuadraticModule.exists_le_isSemiordering {S₀ : AddSubmonoid K}
    (hQ₀ : S₀.IsQuadraticModule) (hneg₀ : (-1 : K) ∉ S₀) :
    ∃ S : AddSubmonoid K, S₀ ≤ S ∧ S.IsSemiordering := by
  obtain ⟨S, hS₀, hmax⟩ := zorn_le_nonempty₀
    {T : AddSubmonoid K | T.IsQuadraticModule ∧ (-1 : K) ∉ T}
    (fun c hc hchain y hy ↦ by
      have _ : Nonempty c := ⟨⟨y, hy⟩⟩
      refine ⟨⨆ T : c, T.val, ⟨⟨le_iSup (fun T : c ↦ T.val) ⟨y, hy⟩ (hc hy).1.one_mem,
        fun a x hx ↦ ?_⟩, fun hneg ↦ ?_⟩, fun z hz ↦ le_iSup (fun T : c ↦ T.val) ⟨z, hz⟩⟩
      · obtain ⟨T, hT⟩ := (AddSubmonoid.mem_iSup_of_directed hchain.directed).mp hx
        exact le_iSup (fun U : c ↦ U.val) T ((hc T.property).1.sq_mul_mem a hT)
      · obtain ⟨T, hT⟩ := (AddSubmonoid.mem_iSup_of_directed hchain.directed).mp hneg
        exact (hc T.property).2 hT) S₀ ⟨hQ₀, hneg₀⟩
  obtain ⟨hQS, hnegS⟩ := hmax.prop
  have hpS : S.IsPointed := hQS.isPointed_iff_neg_one_notMem.mpr hnegS
  refine ⟨S, hS₀, hQS, hpS, fun x ↦ ?_⟩
  by_contra! hnot
  obtain ⟨hxS, hnxS⟩ := hnot
  let adjoinQM (y : K) : AddSubmonoid K :=
    { carrier := {z : K | ∃ u ∈ S, ∃ σ : K, IsSumSq σ ∧ z = u + σ * y}
      zero_mem' := ⟨0, S.zero_mem, 0, IsSumSq.zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨u₁, hu₁, σ₁, hσ₁, rfl⟩ ⟨u₂, hu₂, σ₂, hσ₂, rfl⟩
        exact ⟨u₁ + u₂, S.add_mem hu₁ hu₂, σ₁ + σ₂, hσ₁.add hσ₂, by ring⟩ }
  have hadj_qm : ∀ y : K, (adjoinQM y).IsQuadraticModule := fun y ↦
    ⟨⟨1, hQS.one_mem, 0, IsSumSq.zero, by simp⟩, by
      rintro a _ ⟨u, hu, σ, hσ, rfl⟩
      exact ⟨a ^ 2 * u, hQS.sq_mul_mem a hu, a ^ 2 * σ, (IsSquare.sq a).isSumSq.mul hσ, by ring⟩⟩
  have hadj_neg : ∀ y : K, y ∉ S → (-1 : K) ∈ adjoinQM y := fun y hy ↦ by
    by_contra h1
    have hlt : S < adjoinQM y := lt_of_le_of_ne (fun u hu ↦ ⟨u, hu, 0, IsSumSq.zero, by simp⟩)
      fun heq ↦ hy (heq ▸ ⟨0, S.zero_mem, 1, IsSumSq.one, by simp⟩)
    exact hmax.not_prop_of_gt hlt ⟨hadj_qm y, h1⟩
  obtain ⟨u₁, hu₁, σ₁, hσ₁, eq₁⟩ := hadj_neg x hxS
  have hσ₁_ne : σ₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, add_zero] at eq₁; exact hnegS (eq₁ ▸ hu₁)
  obtain ⟨u₂, hu₂, σ₂, hσ₂, eq₂⟩ := hadj_neg (-x) hnxS
  have hsum_neg : -(σ₁ + σ₂) ∈ S :=
    (show -(σ₁ + σ₂) = σ₂ * u₁ + σ₁ * u₂ by linear_combination σ₂ * eq₁ + σ₁ * eq₂) ▸
      S.add_mem (hQS.isSumSq_mul_mem hσ₂ hu₁) (hQS.isSumSq_mul_mem hσ₁ hu₂)
  have hsum_zero : σ₁ + σ₂ = 0 :=
    hpS.eq_zero_of_mem_of_neg_mem (hQS.mem_of_isSumSq (hσ₁.add hσ₂)) hsum_neg
  have hnσ₁ : -σ₁ ∈ S := (show -σ₁ = σ₂ by linear_combination -hsum_zero) ▸ hQS.mem_of_isSumSq hσ₂
  exact hσ₁_ne (hpS.eq_zero_of_mem_of_neg_mem (hQS.mem_of_isSumSq hσ₁) hnσ₁)

/-- Every field ordering is a semiordering as an additive submonoid. -/
theorem _root_.Subsemiring.IsOrdering.isSemiordering {P : Subsemiring K} (hP : P.IsOrdering) :
    P.toAddSubmonoid.IsSemiordering :=
  ⟨hP.isPreordering.isQuadraticModule, hP.isPreordering.isPointed, hP.isSpanning⟩

/-- Non-vacuity witness: `(AddSubmonoid.nonneg ℚ)` is a semiordering on `ℚ`. -/
theorem isSemiordering_nonneg_rat : (AddSubmonoid.nonneg ℚ).IsSemiordering :=
  ⟨⟨AddSubmonoid.mem_nonneg.mpr zero_le_one, fun a _ hx ↦ mul_nonneg (sq_nonneg a) hx⟩,
    AddSubmonoid.IsPointed.nonneg ℚ, AddSubmonoid.IsSpanning.nonneg ℚ⟩

/-- Non-tautology witnesses: neither `⊤` nor `⊥` is a semiordering on `ℚ`. -/
theorem not_isSemiordering_top_and_bot_rat :
    ¬ (⊤ : AddSubmonoid ℚ).IsSemiordering ∧ ¬ (⊥ : AddSubmonoid ℚ).IsSemiordering :=
  ⟨fun h ↦ one_ne_zero (h.2.1.eq_zero_of_mem_of_neg_mem (x := 1) trivial trivial),
    fun h ↦ not_isQuadraticModule_bot h.1⟩

namespace IsSemiordering

/-- Inversion antitonicity in a semiordering: if `a, b ≠ 0`, `a ∈ S`, and `b - a ∈ S`, then
`a⁻¹ - b⁻¹ ∈ S`. -/
theorem inv_sub_inv_mem {S : AddSubmonoid K} (hS : S.IsSemiordering) {a b : K} (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (ha : a ∈ S) (hba : b - a ∈ S) : a⁻¹ - b⁻¹ ∈ S := by
  have hid : a⁻¹ - b⁻¹ = (a⁻¹ - b⁻¹) ^ 2 * a + (b⁻¹) ^ 2 * (b - a) := by field_simp; ring
  exact hid ▸ S.add_mem (hS.1.sq_mul_mem _ ha) (hS.1.sq_mul_mem _ hba)

private theorem succ_cube_sub_sq_mem {S : AddSubmonoid K} (hS : S.IsSemiordering) {n : ℕ} {x : K}
    (hsub : (n : K) - x ∈ S) (hadd : (n : K) + x ∈ S) :
    (((n + 1 : ℕ) : K) ^ 3 - x ^ 2) ∈ S := by
  have hcore : ∀ y : K, y ∈ S → (n : K) - y ∈ S → (((n + 1 : ℕ) : K) ^ 3 - y ^ 2) ∈ S := by
    intro y hy hny
    let M : K := ((n + 1 : ℕ) : K)
    have hMy : M - y ∈ S :=
      (show M - y = ((n : K) - y) + 1 by dsimp [M]; push_cast; ring) ▸ S.add_mem hny hS.1.one_mem
    have hid : M ^ 3 - y ^ 2 =
        M ^ 2 * (M - y) + (M - y) ^ 2 * y + y ^ 2 * (M - y) + y ^ 2 * (n : K) := by
      dsimp [M]; push_cast; ring
    rw [hid]
    exact S.add_mem (S.add_mem (S.add_mem (hS.1.sq_mul_mem M hMy)
      (hS.1.sq_mul_mem (M - y) hy)) (hS.1.sq_mul_mem y hMy))
      (hS.1.sq_mul_mem y (hS.1.natCast_mem n))
  rcases hS.2.2 x with hx | hnx
  · exact hcore x hx hsub
  · simpa using hcore (-x) hnx (by simpa [sub_neg_eq_add] using hadd)

private def boundedAddSubgroup (S : AddSubmonoid K) : AddSubgroup K where
  carrier := {x : K | ∃ n : ℕ, (n : K) - x ∈ S ∧ (n : K) + x ∈ S}
  zero_mem' := ⟨0, by simp [S.zero_mem]⟩
  add_mem' := by
    rintro x y ⟨n₁, hx₁, hx₂⟩ ⟨n₂, hy₁, hy₂⟩
    exact ⟨n₁ + n₂,
      (show ((n₁ + n₂ : ℕ) : K) - (x + y) = ((n₁ : K) - x) + ((n₂ : K) - y) by push_cast; ring) ▸
        S.add_mem hx₁ hy₁,
      (show ((n₁ + n₂ : ℕ) : K) + (x + y) = ((n₁ : K) + x) + ((n₂ : K) + y) by push_cast; ring) ▸
        S.add_mem hx₂ hy₂⟩
  neg_mem' := by
    rintro x ⟨n, hx₁, hx₂⟩
    exact ⟨n, by simpa [sub_neg_eq_add] using hx₂, by simpa [← sub_eq_add_neg] using hx₁⟩

/-- The order-bounded *valuation subring* `{x ∈ K | ∃ n : ℕ, (n : K) - x ∈ S ∧ (n : K) + x ∈ S}`
associated to a semiordering `S` of a field `K`. -/
def valuationSubring {S : AddSubmonoid K} (hS : S.IsSemiordering) : ValuationSubring K where
  carrier := {x : K | ∃ n : ℕ, (n : K) - x ∈ S ∧ (n : K) + x ∈ S}
  zero_mem' := by exact (boundedAddSubgroup S).zero_mem'
  add_mem' := by exact (boundedAddSubgroup S).add_mem'
  neg_mem' := by exact (boundedAddSubgroup S).neg_mem'
  one_mem' := ⟨1, by simp [S.zero_mem, S.add_mem hS.1.one_mem hS.1.one_mem]⟩
  mul_mem' {x y} hx hy := by
    let A := boundedAddSubgroup S
    have hneg1 : (-1 : K) ∉ S := hS.1.isPointed_iff_neg_one_notMem.mp hS.2.1
    have h2 : (2 : K) ≠ 0 := fun h20 ↦ hneg1 ((show (1 : K) = -1 by linear_combination h20) ▸
      hS.1.one_mem)
    have hsq_mem : ∀ {z : K}, z ∈ A → z ^ 2 ∈ A := by
      rintro z ⟨n, hz₁, hz₂⟩
      refine ⟨(n + 1) ^ 3, ?_, S.add_mem (hS.1.natCast_mem ((n + 1) ^ 3)) (hS.1.sq_mem z)⟩
      have h1 := hS.succ_cube_sub_sq_mem hz₁ hz₂; push_cast at h1 ⊢; exact h1
    have h4 : ∀ {a b : K}, a ∈ A → b ∈ A → ∃ N : ℕ, (N : K) - a * b ∈ S := by
      intro a b ha hb
      obtain ⟨N, hN_sub, -⟩ := A.sub_mem (hsq_mem (A.add_mem ha hb)) (hsq_mem (A.sub_mem ha hb))
      have h4N : ((4 * N : ℕ) : K) - ((a + b) ^ 2 - (a - b) ^ 2) ∈ S :=
        (show ((4 * N : ℕ) : K) - ((a + b) ^ 2 - (a - b) ^ 2) =
          ((3 * N : ℕ) : K) + ((N : K) - ((a + b) ^ 2 - (a - b) ^ 2)) by push_cast; ring) ▸
          S.add_mem (hS.1.natCast_mem (3 * N)) hN_sub
      exact ⟨N, (show (N : K) - a * b =
        (2⁻¹ : K) ^ 2 * (((4 * N : ℕ) : K) - ((a + b) ^ 2 - (a - b) ^ 2)) by
          push_cast; field_simp; ring) ▸ hS.1.sq_mul_mem 2⁻¹ h4N⟩
    obtain ⟨N₁, hN₁⟩ := h4 hx hy
    obtain ⟨N₂, hN₂⟩ := h4 hx (A.neg_mem hy)
    exact ⟨N₁ + N₂,
      (show ((N₁ + N₂ : ℕ) : K) - x * y = (N₂ : K) + ((N₁ : K) - x * y) by push_cast; ring) ▸
        S.add_mem (hS.1.natCast_mem N₂) hN₁,
      (show ((N₁ + N₂ : ℕ) : K) + x * y = (N₁ : K) + ((N₂ : K) - x * -y) by push_cast; ring) ▸
        S.add_mem (hS.1.natCast_mem N₁) hN₂⟩
  mem_or_inv_mem' x := by
    by_cases hx : ∃ n : ℕ, (n : K) - x ∈ S ∧ (n : K) + x ∈ S
    · exact Or.inl hx
    · right
      have hx0 : x ≠ 0 := fun h0 ↦ hx ⟨0, by simp [h0, S.zero_mem]⟩
      have hpos_inv : ∀ y : K, y ≠ 0 → y - 1 ∈ S → (1 : K) - y⁻¹ ∈ S ∧ (1 : K) + y⁻¹ ∈ S := by
        intro y hy0 hy1
        have hyS : y ∈ S := by simpa using S.add_mem hy1 hS.1.one_mem
        have hinvS : y⁻¹ ∈ S := (show y⁻¹ = (y⁻¹) ^ 2 * y by field_simp) ▸ hS.1.sq_mul_mem y⁻¹ hyS
        exact ⟨by simpa using hS.inv_sub_inv_mem one_ne_zero hy0 hS.1.one_mem hy1,
          S.add_mem hS.1.one_mem hinvS⟩
      have hnot1 : ¬ ((1 : K) - x ∈ S ∧ (1 : K) + x ∈ S) :=
        fun h1 ↦ hx ⟨1, by simpa using h1.1, by simpa using h1.2⟩
      by_cases h1x : (1 : K) - x ∈ S
      · have hn1x : (1 : K) + x ∉ S := fun h2 ↦ hnot1 ⟨h1x, h2⟩
        have hnx1 : -x - 1 ∈ S := by
          simpa [show -(1 + x) = -x - 1 by ring] using (hS.2.2 (1 + x)).resolve_left hn1x
        obtain ⟨hsub, hadd⟩ := hpos_inv (-x) (neg_ne_zero.mpr hx0) hnx1
        have h1 : ((1 : ℕ) : K) - x⁻¹ ∈ S := by
          push_cast; convert hadd using 1; rw [inv_neg]; ring
        have h2 : ((1 : ℕ) : K) + x⁻¹ ∈ S := by
          push_cast; convert hsub using 1; rw [inv_neg]; ring
        exact ⟨1, h1, h2⟩
      · have hx1 : x - 1 ∈ S := by simpa using (hS.2.2 (1 - x)).resolve_left h1x
        obtain ⟨hsub, hadd⟩ := hpos_inv x hx0 hx1
        exact ⟨1, by simpa using hsub, by simpa using hadd⟩

/-- Explicit carrier formula for `AddSubmonoid.IsSemiordering.valuationSubring`. -/
theorem valuationSubring_def {S : AddSubmonoid K} (hS : S.IsSemiordering) :
    (hS.valuationSubring : Set K) = {x : K | ∃ n : ℕ, (n : K) - x ∈ S ∧ (n : K) + x ∈ S} := rfl

/-- Membership characterization for `AddSubmonoid.IsSemiordering.valuationSubring`. -/
@[simp, grind =]
theorem mem_valuationSubring_iff {S : AddSubmonoid K} (hS : S.IsSemiordering) {x : K} :
    x ∈ hS.valuationSubring ↔ ∃ n : ℕ, (n : K) - x ∈ S ∧ (n : K) + x ∈ S := Iff.rfl

end IsSemiordering

end Semiordering

end AddSubmonoid
