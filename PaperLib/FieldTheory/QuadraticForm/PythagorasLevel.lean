module

public import PaperLib.LinearAlgebra.QuadraticForm.Round
public import PaperLib.NumberTheory.HilbertSymbol.KaplanskyRadical
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.FieldTheory.IsRealClosed.Real

import PaperLib.FieldTheory.IsRealClosed.Basic
import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Defs
import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre
import PaperLib.NumberTheory.QuadraticForm.ThreeSquares.Reduction
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.SumFourSquares

/-!
# Stufe (Level), Pythagoras Number, Pythagorean Fields, and Kaplansky's Radical

Quantitative invariants of sums of squares in commutative semirings, commutative rings, and fields,
Pfister's multiplicative closure and power-of-two level theorem, characterizations of Pythagorean
fields, and the quadratic-form theory of Kaplansky's radical.

## Main declarations

- `Ring.sumSqBounded`, `Ring.iUnion_sumSqBounded_eq_sumSq`, `Ring.stufe`, `Ring.stufe_eq_top_iff`,
  `Ring.pythagorasNumber`, `IsPythagorean`, `TauCeti.kaplanskyRadical_eq_iInf_unitValueSubgroup`.
- `Ring.mul_mem_sumSqBounded_two_pow`, `Field.sumSqPowTwoSubgroup`,
  `Field.stufe_eq_top_or_exists_two_pow`, `Field.existsUnique_two_pow_eq_stufe`,
  `Ring.stufe_le_of_ringHom`, `TauCeti.WittRing.two_pow_succ_nsmul_eq_zero_of_stufe_eq`,
  `Field.sumSqBounded_succ_eq_univ_of_stufe_eq_nat`, `Field.stufe_le_pythagorasNumber_and_le_succ`.
- `Field.isPythagorean_tfae`, `Field.isPythagorean_iff_forall_isSquare_of_not_isFormallyReal`,
  `TauCeti.RegularFormClass.mk_rankOne_eq_one_of_isSquare`,
  `TauCeti.RegularFormClass.mk_rankOne_add_mk_rankOne_eq_two`,
  `TauCeti.WittRing.wittClass_rankOne_sq`, `TauCeti.WittRing.equivZModTwoOfPythagorean`,
  `TauCeti.mem_kaplanskyRadical_iff_forall_pfisterClass_eq_zero`,
  `TauCeti.neg_one_mem_kaplanskyRadical_iff_sumSqBounded`.
- `Ring.stufe_complex`, `Ring.pythagorasNumber_real`, `Ring.pythagorasNumber_rat`,
  `Ring.stufe_zmod_three`, `Ring.stufe_zmod_five`, `Ring.pythagorasNumber_zmod_five`.
-/

@[expose] public section

open QuadraticForm TauCeti

/-! ### 1. Bounded sums of squares, level (Stufe), Pythagoras number, and Pythagorean semirings -/

namespace Ring

section SumSqBoundedDefs

/-- The *sum-of-`n`-squares set* $\Sigma_n(R) \subseteq R$ in a commutative semiring `R`. -/
def sumSqBounded (R : Type*) [CommSemiring R] (n : ℕ) : Set R :=
  {x : R | ∃ f : Fin n → R, x = ∑ i, f i ^ 2}

/-- Definitional expansion of `Ring.sumSqBounded`. -/
theorem sumSqBounded_def (R : Type*) [CommSemiring R] (n : ℕ) :
    sumSqBounded R n = {x : R | ∃ f : Fin n → R, x = ∑ i, f i ^ 2} := rfl

/-- The empty sum-of-squares set $\Sigma_0(R)$ is `{0}`. -/
@[simp]
theorem sumSqBounded_zero (R : Type*) [CommSemiring R] : sumSqBounded R 0 = {(0 : R)} := by
  ext x; simp [sumSqBounded]

/-- The sum-of-one-square set $\Sigma_1(R)$ is the set of squares in `R`. -/
theorem sumSqBounded_one (R : Type*) [CommSemiring R] :
    sumSqBounded R 1 = {x : R | IsSquare x} := by
  ext x
  simp only [sumSqBounded, Set.mem_ofPred_eq, Fin.sum_univ_one, IsSquare, pow_two]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f 0, hf⟩, fun ⟨r, hr⟩ ↦ ⟨fun _ ↦ r, hr⟩⟩

end SumSqBoundedDefs

section SumSqBounded

variable {R : Type*} [CommSemiring R]

/-- Membership in `Ring.sumSqBounded R n` unfolds to an `n`-tuple of square summands. -/
@[simp, grind =]
theorem mem_sumSqBounded_iff {n : ℕ} {x : R} :
    x ∈ sumSqBounded R n ↔ ∃ f : Fin n → R, x = ∑ i, f i ^ 2 := Iff.rfl

/-- Zero belongs to $\Sigma_n(R)$ for every $n \in \mathbb{N}$ in a commutative semiring `R`. -/
theorem zero_mem_sumSqBounded (n : ℕ) : (0 : R) ∈ sumSqBounded R n := ⟨0, by simp⟩

/-- In a commutative semiring `R`, $x \in \Sigma_1(R)$ if and only if `IsSquare x`. -/
theorem mem_sumSqBounded_one_iff {x : R} : x ∈ sumSqBounded R 1 ↔ IsSquare x := by
  rw [sumSqBounded_one, Set.mem_ofPred_eq]

/-- Every square belongs to $\Sigma_n(R)$ when $1 \le n$. -/
theorem mem_sumSqBounded_of_isSquare {x : R} (hx : IsSquare x) {n : ℕ} (hn : 1 ≤ n) :
    x ∈ sumSqBounded R n := by
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact ⟨Fin.cons r 0, by simp [Fin.sum_univ_succ, pow_two]⟩

/-- One belongs to $\Sigma_n(R)$ whenever $1 \le n$. -/
theorem one_mem_sumSqBounded {n : ℕ} (hn : 1 ≤ n) : (1 : R) ∈ sumSqBounded R n :=
  mem_sumSqBounded_of_isSquare IsSquare.one hn

/-- In a commutative semiring `R`, $x \in \Sigma_2(R)$ iff $x = a^2 + b^2$ for some $a, b \in R$. -/
theorem mem_sumSqBounded_two_iff {x : R} :
    x ∈ sumSqBounded R 2 ↔ ∃ a b : R, x = a ^ 2 + b ^ 2 := by
  rw [mem_sumSqBounded_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f 0, f 1, by simpa only [Fin.sum_univ_two] using hf⟩,
    fun ⟨a, b, hab⟩ ↦ ⟨![a, b], by rw [Fin.sum_univ_two]; simpa using hab⟩⟩

/-- Monotonicity of $\Sigma_n(R)$ in $n$: if $m \le n$, then $\Sigma_m(R) \subseteq \Sigma_n(R)$. -/
theorem sumSqBounded_mono {m n : ℕ} (hmn : m ≤ n) : sumSqBounded R m ⊆ sumSqBounded R n := by
  rintro x ⟨f, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  exact ⟨Fin.append f (0 : Fin k → R), by rw [Fin.sum_univ_add]; simp⟩

/-- Additive closure: $\Sigma_m(R) + \Sigma_n(R) \subseteq \Sigma_{m+n}(R)$. -/
theorem sumSqBounded_add {m n : ℕ} {x y : R} (hx : x ∈ sumSqBounded R m)
    (hy : y ∈ sumSqBounded R n) : x + y ∈ sumSqBounded R (m + n) := by
  obtain ⟨f, rfl⟩ := hx
  obtain ⟨g, rfl⟩ := hy
  exact ⟨Fin.append f g, by rw [Fin.sum_univ_add]; simp⟩

/-- Scaling any element of $\Sigma_n(R)$ by a square $c^2$ keeps it in $\Sigma_n(R)$. -/
theorem mul_sq_mem_sumSqBounded {n : ℕ} {x : R} (hx : x ∈ sumSqBounded R n) (c : R) :
    x * c ^ 2 ∈ sumSqBounded R n := by
  obtain ⟨f, rfl⟩ := hx
  exact ⟨fun i ↦ f i * c, (Finset.sum_mul Finset.univ _ (c ^ 2)).trans
    (Finset.sum_congr rfl fun i _ ↦ (mul_pow (f i) c 2).symm)⟩

/-- Every ring homomorphism maps $\Sigma_n(R)$ into $\Sigma_n(S)$. -/
theorem map_mem_sumSqBounded {S : Type*} [CommSemiring S] (φ : R →+* S) {n : ℕ} {x : R}
    (hx : x ∈ sumSqBounded R n) : φ x ∈ sumSqBounded S n := by
  obtain ⟨f, rfl⟩ := hx
  exact ⟨fun i ↦ φ (f i), by simp⟩

/-- Every element of $\Sigma_n(R)$ is a sum of squares in `R` (`IsSumSq`). -/
theorem isSumSq_of_mem_sumSqBounded {n : ℕ} {x : R} (hx : x ∈ sumSqBounded R n) : IsSumSq x := by
  obtain ⟨f, rfl⟩ := hx
  exact IsSumSq.sum_sq Finset.univ f

/-- Every sum of squares in `R` belongs to $\Sigma_n(R)$ for some $n \ge 1$. -/
theorem exists_pos_mem_sumSqBounded_of_isSumSq {x : R} (hx : IsSumSq x) :
    ∃ n : ℕ, 1 ≤ n ∧ x ∈ sumSqBounded R n := by
  induction hx using IsSumSq.rec' with
  | zero => exact ⟨1, le_rfl, zero_mem_sumSqBounded 1⟩
  | sq_add ha _ ih =>
    obtain ⟨n, hn, hs⟩ := ih
    exact ⟨1 + n, by omega, sumSqBounded_add (mem_sumSqBounded_of_isSquare ha le_rfl) hs⟩

/-- In a commutative semiring `R`, $x \in \Sigma_n(R)$ iff the `n`-ary identity form
`weightedSumSquares R (fun _ : Fin n ↦ 1)` represents `x`. -/
theorem mem_sumSqBounded_iff_represents_weightedSumSquares {n : ℕ} {x : R} :
    x ∈ sumSqBounded R n ↔
      (QuadraticMap.weightedSumSquares R (fun _ : Fin n ↦ (1 : R))).Represents x := by
  simp only [mem_sumSqBounded_iff, QuadraticMap.represents_iff, Set.mem_range,
    QuadraticMap.weightedSumSquares_apply, smul_eq_mul, one_mul, pow_two]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, hf.symm⟩, fun ⟨f, hf⟩ ↦ ⟨f, hf.symm⟩⟩

/-- In a commutative semiring `R`, a unit `u : Rˣ` satisfies `(u : R) ∈ Σ_n(R)` iff `u` belongs to
the `unitValueSet` of `weightedSumSquares R (fun _ : Fin n ↦ 1)`. -/
theorem unit_mem_sumSqBounded_iff_mem_unitValueSet {n : ℕ} {u : Rˣ} :
    (u : R) ∈ sumSqBounded R n ↔
      u ∈ (QuadraticMap.weightedSumSquares R (fun _ : Fin n ↦ (1 : R))).unitValueSet := by
  rw [QuadraticMap.mem_unitValueSet, mem_sumSqBounded_iff_represents_weightedSumSquares]

end SumSqBounded

section SumSqBoundedBridges

/-- The ascending union $\bigcup_{n \ge 0} \Sigma_n(R)$ equals `(Subsemiring.sumSq R : Set R)`. -/
theorem iUnion_sumSqBounded_eq_sumSq (R : Type*) [CommSemiring R] :
    (⋃ n : ℕ, sumSqBounded R n) = (Subsemiring.sumSq R : Set R) := by
  ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe, Subsemiring.mem_sumSq]
  exact ⟨fun ⟨_, hx⟩ ↦ isSumSq_of_mem_sumSqBounded hx,
    fun hx ↦ let ⟨n, _, hxn⟩ := exists_pos_mem_sumSqBounded_of_isSumSq hx; ⟨n, hxn⟩⟩

/-- Bridge from `Ring.sumSqBounded R n` to the range of `weightedSumSquares R (fun _ ↦ 1)`. -/
theorem sumSqBounded_eq_range_weightedSumSquares (R : Type*) [CommSemiring R] (n : ℕ) :
    sumSqBounded R n = Set.range (QuadraticMap.weightedSumSquares R (fun _ : Fin n ↦ (1 : R))) := by
  ext x
  exact (mem_sumSqBounded_iff_represents_weightedSumSquares (R := R)).trans
    (QuadraticMap.represents_iff _ x)

end SumSqBoundedBridges

private lemma sInf_pos_nat_le_nat_iff {P : ℕ → Prop} (hmono : ∀ ⦃k m : ℕ⦄, k ≤ m → P k → P m)
    {m : ℕ} (hm : 1 ≤ m) :
    sInf {(n : ℕ∞) | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = n ∧ P k} ≤ (m : ℕ∞) ↔ P m := by
  refine ⟨fun hle ↦ ?_, fun hP ↦ sInf_le ⟨m, hm, rfl, hP⟩⟩
  have hlt : sInf {(n : ℕ∞) | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = n ∧ P k} < ((m + 1 : ℕ) : ℕ∞) :=
    lt_of_le_of_lt hle (by exact_mod_cast Nat.lt_succ_self m)
  obtain ⟨_, ⟨k, _, rfl, hk⟩, hk_lt⟩ := sInf_lt_iff.mp hlt
  have hkm : k < m + 1 := by exact_mod_cast hk_lt
  exact hmono (by omega) hk

private lemma sInf_pos_nat_le_iff {P : ℕ → Prop} (hmono : ∀ ⦃k m : ℕ⦄, k ≤ m → P k → P m)
    {b : ℕ∞} :
    sInf {(x : ℕ∞) | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = x ∧ P k} ≤ b ↔
      b = ⊤ ∨ ∃ m : ℕ, 1 ≤ m ∧ (m : ℕ∞) ≤ b ∧ P m := by
  have hge1 : 1 ≤ sInf {(x : ℕ∞) | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = x ∧ P k} :=
    le_sInf fun _ ⟨_, hk, h, _⟩ ↦ h ▸ Nat.one_le_cast.mpr hk
  cases b with
  | top => simp
  | coe n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨fun h0 ↦ absurd (nonpos_iff_eq_zero.mp h0 ▸ hge1) (not_le_of_gt zero_lt_one), ?_⟩
      rintro (htop | ⟨_, _, hm0, _⟩)
      · exact absurd htop (ENat.natCast_ne_top 0)
      · exact absurd (Nat.cast_le.mp hm0) (by omega)
    · rw [sInf_pos_nat_le_nat_iff hmono hn]
      simp only [ENat.natCast_ne_top, Nat.cast_le, false_or]
      exact ⟨fun h ↦ ⟨n, hn, le_rfl, h⟩, fun ⟨m, _, hmn, hm⟩ ↦ hmono hmn hm⟩

private lemma sInf_pos_nat_eq_nat_iff {P : ℕ → Prop} (hmono : ∀ ⦃k m : ℕ⦄, k ≤ m → P k → P m)
    {n : ℕ} :
    sInf {(x : ℕ∞) | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = x ∧ P k} = (n : ℕ∞) ↔
      1 ≤ n ∧ P n ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ P k := by
  have hge1 : 1 ≤ sInf {(x : ℕ∞) | ∃ k : ℕ, 1 ≤ k ∧ (k : ℕ∞) = x ∧ P k} :=
    le_sInf fun _ ⟨_, hk, h, _⟩ ↦ h ▸ Nat.one_le_cast.mpr hk
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun h0 ↦ absurd (h0 ▸ hge1) (not_le_of_gt zero_lt_one), fun ⟨h1, _, _⟩ ↦ by omega⟩
  · refine ⟨fun heq ↦ ⟨hn, (sInf_pos_nat_le_nat_iff hmono hn).mp heq.le,
      fun k hk1 hkn hPk ↦
        absurd (Nat.cast_le.mp (heq ▸ (sInf_pos_nat_le_nat_iff hmono hk1).mpr hPk)) (by omega)⟩,
      fun ⟨_, hPn, hmin⟩ ↦ le_antisymm ((sInf_pos_nat_le_nat_iff hmono hn).mpr hPn)
        (le_sInf fun _ ⟨k, hk1, h, hPk⟩ ↦ by
          by_contra! hlt; exact hmin k hk1 (Nat.cast_lt.mp (h ▸ hlt)) hPk)⟩

section Stufe

/-- The *level* (*Stufe*) $s(R) \in \mathbb{N} \cup \{\infty\}$ of a commutative ring `R`, defined
as the infimum in `ℕ∞` of positive integers $m \ge 1$ with $-1 \in \Sigma_m(R)$. -/
noncomputable def stufe (R : Type*) [CommRing R] : ℕ∞ :=
  sInf {(n : ℕ∞) | ∃ m : ℕ, 1 ≤ m ∧ (m : ℕ∞) = n ∧ (-1 : R) ∈ sumSqBounded R m}

/-- Definitional expansion of `Ring.stufe`. -/
theorem stufe_def (R : Type*) [CommRing R] :
    stufe R = sInf {(n : ℕ∞) | ∃ m : ℕ, 1 ≤ m ∧ (m : ℕ∞) = n ∧ (-1 : R) ∈ sumSqBounded R m} := rfl

/-- The level $s(R)$ of any commutative ring satisfies $1 \le s(R)$. -/
theorem one_le_stufe (R : Type*) [CommRing R] : 1 ≤ stufe R :=
  le_sInf fun _ ⟨_, hm, h, _⟩ ↦ h ▸ Nat.one_le_cast.mpr hm

/-- The level `Ring.stufe R` of any commutative ring `R` is nonzero. -/
@[simp]
theorem stufe_ne_zero (R : Type*) [CommRing R] : stufe R ≠ 0 :=
  fun h0 ↦ not_le_of_gt zero_lt_one (h0 ▸ one_le_stufe R)

section GeneralCommRing

variable {R : Type*} [CommRing R]

/-- For $m \ge 1$, $s(R) \le m$ if and only if $-1 \in \Sigma_m(R)$. -/
theorem stufe_le_nat_iff {m : ℕ} (hm : 1 ≤ m) :
    stufe R ≤ (m : ℕ∞) ↔ (-1 : R) ∈ sumSqBounded R m :=
  sInf_pos_nat_le_nat_iff (fun _ _ hle hmem ↦ sumSqBounded_mono hle hmem) hm

/-- Upper-bound characterization of `Ring.stufe` against any `b : ℕ∞`. -/
theorem stufe_le_iff {b : ℕ∞} :
    stufe R ≤ b ↔ b = ⊤ ∨ ∃ m : ℕ, 1 ≤ m ∧ (m : ℕ∞) ≤ b ∧ (-1 : R) ∈ sumSqBounded R m :=
  sInf_pos_nat_le_iff fun _ _ hle hmem ↦ sumSqBounded_mono hle hmem

/-- Exact finite-value characterization of `Ring.stufe`. -/
theorem stufe_eq_nat_iff {n : ℕ} :
    stufe R = (n : ℕ∞) ↔
      1 ≤ n ∧ (-1 : R) ∈ sumSqBounded R n ∧
        ∀ k : ℕ, 1 ≤ k → k < n → (-1 : R) ∉ sumSqBounded R k :=
  sInf_pos_nat_eq_nat_iff fun _ _ hle hmem ↦ sumSqBounded_mono hle hmem

/-- Over a commutative ring `R`, $s(R) = \infty$ if and only if `IsSemireal R`. -/
theorem stufe_eq_top_iff : stufe R = ⊤ ↔ IsSemireal R := by
  rw [isSemireal_iff_not_isSumSq_neg_one, stufe_def, sInf_eq_top]
  refine ⟨fun h hsum ↦ ?_, fun hnot _ ⟨_, _, _, hmem⟩ ↦
    False.elim (hnot (isSumSq_of_mem_sumSqBounded hmem))⟩
  obtain ⟨m, hm1, hmem⟩ := exists_pos_mem_sumSqBounded_of_isSumSq hsum
  exact ENat.natCast_ne_top m (h (m : ℕ∞) ⟨m, hm1, rfl, hmem⟩)

/-- Over a commutative ring `R`, $s(R) = 1$ if and only if $-1$ is a square in `R`. -/
theorem stufe_eq_one_iff_isSquare_neg_one :
    stufe R = 1 ↔ IsSquare (-1 : R) := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, stufe_eq_nat_iff, mem_sumSqBounded_one_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨le_rfl, h, fun k hk1 hkl ↦ by omega⟩⟩

/-- Ring-homomorphism monotonicity: for $\varphi : R \to+* S$, $s(S) \le s(R)$. -/
theorem stufe_le_of_ringHom {S : Type*} [CommRing S] (φ : R →+* S) : stufe S ≤ stufe R :=
  le_sInf fun _ ⟨m, hm1, h, hmem⟩ ↦ h ▸ (stufe_le_nat_iff hm1).mpr
    (by simpa using map_mem_sumSqBounded φ hmem)

/-- Ring isomorphisms preserve the level $s(R)$. -/
theorem stufe_congr {S : Type*} [CommRing S] (e : R ≃+* S) : stufe R = stufe S :=
  le_antisymm (stufe_le_of_ringHom e.symm.toRingHom) (stufe_le_of_ringHom e.toRingHom)

end GeneralCommRing

end Stufe

section PythagorasNumber

/-- The *Pythagoras number* $p(R) \in \mathbb{N} \cup \{\infty\}$ of a commutative semiring `R`,
defined as the infimum in `ℕ∞` of positive $m \ge 1$ with $\Sigma(R) \subseteq \Sigma_m(R)$. -/
noncomputable def pythagorasNumber (R : Type*) [CommSemiring R] : ℕ∞ :=
  sInf {(n : ℕ∞) | ∃ m : ℕ, 1 ≤ m ∧ (m : ℕ∞) = n ∧
    (Subsemiring.sumSq R : Set R) ⊆ sumSqBounded R m}

/-- Definitional expansion of `Ring.pythagorasNumber`. -/
theorem pythagorasNumber_def (R : Type*) [CommSemiring R] :
    pythagorasNumber R = sInf {(n : ℕ∞) | ∃ m : ℕ, 1 ≤ m ∧ (m : ℕ∞) = n ∧
      (Subsemiring.sumSq R : Set R) ⊆ sumSqBounded R m} := rfl

/-- The Pythagoras number $p(R)$ of any commutative semiring satisfies $1 \le p(R)$. -/
theorem one_le_pythagorasNumber (R : Type*) [CommSemiring R] : 1 ≤ pythagorasNumber R :=
  le_sInf fun _ ⟨_, hm, h, _⟩ ↦ h ▸ Nat.one_le_cast.mpr hm

/-- The Pythagoras number `Ring.pythagorasNumber R` of any commutative semiring `R` is nonzero. -/
@[simp]
theorem pythagorasNumber_ne_zero (R : Type*) [CommSemiring R] : pythagorasNumber R ≠ 0 :=
  fun h0 ↦ not_le_of_gt zero_lt_one (h0 ▸ one_le_pythagorasNumber R)

section GeneralCommSemiring

variable {R : Type*} [CommSemiring R]

/-- For $m \ge 1$, $p(R) \le m$ if and only if $\Sigma(R) \subseteq \Sigma_m(R)$. -/
theorem pythagorasNumber_le_nat_iff {m : ℕ} (hm : 1 ≤ m) :
    pythagorasNumber R ≤ (m : ℕ∞) ↔ (Subsemiring.sumSq R : Set R) ⊆ sumSqBounded R m :=
  sInf_pos_nat_le_nat_iff (fun _ _ hle hsub ↦ hsub.trans (sumSqBounded_mono hle)) hm

/-- Upper-bound characterization of `Ring.pythagorasNumber` against any `b : ℕ∞`. -/
theorem pythagorasNumber_le_iff {b : ℕ∞} :
    pythagorasNumber R ≤ b ↔
      b = ⊤ ∨ ∃ m : ℕ, 1 ≤ m ∧ (m : ℕ∞) ≤ b ∧
        (Subsemiring.sumSq R : Set R) ⊆ sumSqBounded R m :=
  sInf_pos_nat_le_iff fun _ _ hle hsub ↦ hsub.trans (sumSqBounded_mono hle)

/-- Exact finite-value characterization of `Ring.pythagorasNumber`. -/
theorem pythagorasNumber_eq_nat_iff {n : ℕ} :
    pythagorasNumber R = (n : ℕ∞) ↔
      1 ≤ n ∧ (Subsemiring.sumSq R : Set R) ⊆ sumSqBounded R n ∧
        ∀ k : ℕ, 1 ≤ k → k < n → ¬ ((Subsemiring.sumSq R : Set R) ⊆ sumSqBounded R k) :=
  sInf_pos_nat_eq_nat_iff fun _ _ hle hsub ↦ hsub.trans (sumSqBounded_mono hle)

private lemma pythagorasNumber_le_of_ringEquiv {S : Type*} [CommSemiring S] (f : R ≃+* S) :
    pythagorasNumber S ≤ pythagorasNumber R :=
  le_sInf fun _ ⟨m, hm1, h, hsub⟩ ↦ h ▸ (pythagorasNumber_le_nat_iff hm1).mpr fun y hy ↦ by
    obtain ⟨k, _, hky⟩ := exists_pos_mem_sumSqBounded_of_isSumSq (Subsemiring.mem_sumSq.mp hy)
    have hx : f.symm y ∈ Subsemiring.sumSq R := Subsemiring.mem_sumSq.mpr
      (isSumSq_of_mem_sumSqBounded (map_mem_sumSqBounded f.symm.toRingHom hky))
    simpa using map_mem_sumSqBounded f.toRingHom (hsub hx)

/-- Ring isomorphisms preserve the Pythagoras number $p(R)$. -/
theorem pythagorasNumber_congr {S : Type*} [CommSemiring S] (e : R ≃+* S) :
    pythagorasNumber R = pythagorasNumber S :=
  le_antisymm (pythagorasNumber_le_of_ringEquiv e.symm) (pythagorasNumber_le_of_ringEquiv e)

end GeneralCommSemiring

end PythagorasNumber

end Ring

section PythagoreanSemiring

/-- A commutative semiring `R` is *Pythagorean* when every sum of two squares in `R` is a square. -/
class IsPythagorean (R : Type*) [CommSemiring R] : Prop where
  /-- Every sum of two squares in `R` is a square. -/
  add_sq_isSquare : ∀ a b : R, IsSquare (a ^ 2 + b ^ 2)

/-- Unpacking equivalence for `IsPythagorean R`. -/
@[simp, grind =]
theorem isPythagorean_iff {R : Type*} [CommSemiring R] :
    IsPythagorean R ↔ ∀ a b : R, IsSquare (a ^ 2 + b ^ 2) :=
  ⟨fun h ↦ h.add_sq_isSquare, fun h ↦ ⟨h⟩⟩

/-- `R` is Pythagorean if and only if $\Sigma_2(R) \subseteq \Sigma_1(R)$. -/
theorem isPythagorean_iff_sumSqBounded_two_subset_one {R : Type*} [CommSemiring R] :
    IsPythagorean R ↔ Ring.sumSqBounded R 2 ⊆ Ring.sumSqBounded R 1 := by
  rw [isPythagorean_iff]
  exact ⟨fun h _ hx ↦ let ⟨a, b, hab⟩ := Ring.mem_sumSqBounded_two_iff.mp hx
      hab ▸ Ring.mem_sumSqBounded_one_iff.mpr (h a b),
    fun h a b ↦ Ring.mem_sumSqBounded_one_iff.mp
      (h (Ring.mem_sumSqBounded_two_iff.mpr ⟨a, b, rfl⟩))⟩

/-- `R` is Pythagorean if and only if every sum of squares in `R` is a square. -/
theorem isPythagorean_iff_forall_isSumSq_isSquare {R : Type*} [CommSemiring R] :
    IsPythagorean R ↔ ∀ x : R, IsSumSq x → IsSquare x := by
  rw [isPythagorean_iff]
  refine ⟨fun h x hx ↦ ?_, fun h a b ↦ h (a ^ 2 + b ^ 2) ?_⟩
  · induction hx using IsSumSq.rec' with
    | zero => exact IsSquare.zero
    | sq_add ha _ ih =>
      obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := ih
      simpa only [pow_two] using h a b
  · rw [pow_two, pow_two]
    exact (IsSquare.mul_self a).isSumSq.add (IsSquare.mul_self b).isSumSq

/-- `R` is Pythagorean if and only if its Pythagoras number equals `1`. -/
theorem isPythagorean_iff_pythagorasNumber_eq_one {R : Type*} [CommSemiring R] :
    IsPythagorean R ↔ Ring.pythagorasNumber R = 1 := by
  rw [isPythagorean_iff_forall_isSumSq_isSquare,
    show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Ring.pythagorasNumber_eq_nat_iff]
  exact ⟨fun h ↦ ⟨le_rfl, fun x hx ↦ Ring.mem_sumSqBounded_one_iff.mpr
      (h x (Subsemiring.mem_sumSq.mp hx)), fun k hk1 hkl ↦ by omega⟩,
    fun ⟨_, hsub, _⟩ x hx ↦
      Ring.mem_sumSqBounded_one_iff.mp (hsub (Subsemiring.mem_sumSq.mpr hx))⟩

/-- Ring equivalences transport `IsPythagorean`. -/
theorem RingEquiv.isPythagorean_iff {R S : Type*} [CommSemiring R] [CommSemiring S]
    (e : R ≃+* S) : IsPythagorean R ↔ IsPythagorean S := by
  rw [isPythagorean_iff_pythagorasNumber_eq_one, isPythagorean_iff_pythagorasNumber_eq_one,
    Ring.pythagorasNumber_congr e]

end PythagoreanSemiring

/-! ### 2. Kaplansky's radical of a field ($\mathrm{char}(K) \neq 2$) -/

namespace Field

section KaplanskyRadicalLemmas

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- Symmetry of binary Pfister unit representation: $b \in D_K\langle 1, -a \rangle \iff
\langle\langle a, b \rangle\rangle = 0 \in W(K)$. -/
theorem mem_unitValueSet_one_neg_iff_pfisterClass_eq_zero (a b : Kˣ) :
    b ∈ QuadraticMap.unitValueSet (QuadraticMap.weightedSumSquares K ![(1 : K), -(a : K)]) ↔
      pfisterClass ![a, b] = 0 := by
  have hp : QuadraticMap.weightedSumSquares K ![(1 : K), -(a : K)] =
      presentedForm ⟨2 ^ 1, pfisterForm ![a]⟩ := by
    change QuadraticMap.weightedSumSquares K ![(1 : K), -(a : K)] =
      presentedForm ⟨2, pfisterForm ![a]⟩
    rw [pfisterForm_one, presentedForm_two]; simp
  have h1 : 1 + Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -a⟩ = pfisterFormClass ![a] := by
    rw [pfisterFormClass_def, Fin.prod_univ_one]; rfl
  rw [hp, ← mk_rankOne_mul_pfisterFormClass_eq_iff]
  refine ⟨fun h ↦ ?_, fun h0 ↦ ?_⟩
  · have hw1 : oneFoldPfisterClass a = wittClass (pfisterFormClass ![a]) := by
      rw [oneFoldPfisterClass_eq, ← h1, map_add, map_one]
    have hneg : pfisterFormClass ![a] * Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩ =
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ (-1 : Kˣ)⟩ * pfisterFormClass ![a] := by
      calc
        pfisterFormClass ![a] * Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩
          = Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩ * pfisterFormClass ![a] :=
            mul_comm _ _
        _ = Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ (-1 : Kˣ)⟩ *
              (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ b⟩ * pfisterFormClass ![a]) := by
            rw [← mul_assoc, RegularFormClass.mk_rankOne_mul_mk_rankOne, neg_one_mul]
        _ = Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ (-1 : Kˣ)⟩ * pfisterFormClass ![a] := by
            rw [h]
    rw [pfisterClass_two, oneFoldPfisterClass_eq b, mul_add, mul_one, hw1, ← map_mul, hneg,
      ← map_add, RegularFormClass.add_neg_one_mul, map_nsmul, wittClass_hyperbolicClass, smul_zero]
  · have hswap : pfisterClass ![b, a] = 0 := by
      rw [pfisterClass_two, mul_comm, ← pfisterClass_two, h0]
    have hhyp : pfisterFormClass ![b, a] = 2 • hyperbolicClass K := by
      simpa using ((not_anisotropic_pfisterFormClass_iff ![b, a]).mp
        ((pfisterClass_eq_zero_iff_not_anisotropic ![b, a]).mp hswap)).2
    have hcons : pfisterFormClass ![b, a] = pfisterFormClass ![a] +
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ -b⟩ * pfisterFormClass ![a] := by
      rw [show (![b, a] : Fin 2 → Kˣ) = Fin.cons b ![a] by ext i; fin_cases i <;> rfl,
        pfisterFormClass_cons, add_mul, one_mul]
    have hsum : pfisterFormClass ![a] +
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ (-1 : Kˣ)⟩ *
          (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ b⟩ * pfisterFormClass ![a]) =
        pfisterFormClass ![a] +
          Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ (-1 : Kˣ)⟩ * pfisterFormClass ![a] := by
      rw [← mul_assoc, RegularFormClass.mk_rankOne_mul_mk_rankOne, neg_one_mul, ← hcons, hhyp,
        RegularFormClass.add_neg_one_mul, rank_pfisterFormClass]
      rfl
    simpa only [← mul_assoc, RegularFormClass.mk_rankOne_mul_mk_rankOne, neg_one_mul, neg_neg,
      RegularFormClass.mk_rankOne_one, one_mul] using
      congrArg (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ (-1 : Kˣ)⟩ * ·)
        (add_left_cancel hsum)

/-- Norm-form reciprocity: $b \in D_K\langle 1, -a \rangle \iff a \in D_K\langle 1, -b \rangle$. -/
theorem mem_unitValueSet_one_neg_comm (a b : Kˣ) :
    b ∈ QuadraticMap.unitValueSet (QuadraticMap.weightedSumSquares K ![(1 : K), -(a : K)]) ↔
      a ∈ QuadraticMap.unitValueSet (QuadraticMap.weightedSumSquares K ![(1 : K), -(b : K)]) := by
  rw [mem_unitValueSet_one_neg_iff_pfisterClass_eq_zero,
    mem_unitValueSet_one_neg_iff_pfisterClass_eq_zero, pfisterClass_two, pfisterClass_two, mul_comm]

end KaplanskyRadicalLemmas

end Field

namespace TauCeti

/-- Over any field `K`, Kaplansky's radical `TauCeti.kaplanskyRadical K` equals the intersection
$\bigcap_{b \in K^\times} D_K\langle 1, -b \rangle$ of the unit value subgroups of the binary norm
forms $\langle 1, -b \rangle$. -/
theorem kaplanskyRadical_eq_iInf_unitValueSubgroup (K : Type*) [Field K] :
    kaplanskyRadical K =
      ⨅ b : Kˣ, (isRound_weightedSumSquares_one_neg (b : K)).unitValueSubgroup := by
  ext a
  simp only [mem_kaplanskyRadical_iff_forall_left, Subgroup.mem_iInf,
    QuadraticMap.IsRound.mem_unitValueSubgroup_iff,
    mem_unitValueSet_binary_one_neg_iff_hilbertSymbol_eq_one]

/-- When $2 \in K^\times$, a unit $a \in K^\times$ belongs to `TauCeti.kaplanskyRadical K` if and
only if the binary form $\langle 1, -a \rangle$ represents every unit $b \in K^\times$. -/
theorem mem_kaplanskyRadical_iff_forall_mem_unitValueSet {K : Type*} [Field K]
    [Invertible (2 : K)] {a : Kˣ} :
    a ∈ kaplanskyRadical K ↔
      ∀ b : Kˣ, b ∈ (QuadraticMap.weightedSumSquares K ![(1 : K), -(a : K)]).unitValueSet := by
  rw [kaplanskyRadical_eq_iInf_unitValueSubgroup, Subgroup.mem_iInf]
  exact forall_congr' fun b ↦
    (QuadraticMap.IsRound.mem_unitValueSubgroup_iff _).trans
      (Field.mem_unitValueSet_one_neg_comm b a)

end TauCeti

/-! ### 3. Pfister's multiplicative closure and power-of-two level theorem -/

section PfisterLevelTheorem

private lemma sigma_snd_eq_of_eq {K : Type*} [Field K] {p₁ p₂ : RegularFormPresentation K}
    (h : p₁ = p₂) (i : Fin p₁.1) : p₁.2 i = p₂.2 (Fin.cast (congrArg Sigma.fst h) i) := by
  subst h; rfl

private lemma pfisterForm_const_neg_one {K : Type*} [Field K] :
    ∀ k : ℕ, pfisterForm (fun _ : Fin k ↦ (-1 : Kˣ)) = fun _ ↦ 1
  | 0 => pfisterForm_zero _
  | k + 1 => by
    let a : Fin (k + 1) → Kˣ := fun _ ↦ -1
    let p : RegularFormPresentation K := ⟨2 ^ k, pfisterForm (Fin.tail a)⟩
    let q : RegularFormPresentation K := ⟨2, ![1, -(a 0)]⟩
    have hcons := pfisterPresentation_cons a
    funext j
    change (⟨2 ^ (k + 1), pfisterForm a⟩ : RegularFormPresentation K).2 j = 1
    rw [sigma_snd_eq_of_eq hcons j]
    let ij := finProdFinEquiv.symm (Fin.cast (pow_succ 2 k) j)
    have hidx : Fin.cast (congrArg Sigma.fst hcons) j =
        Fin.cast (RegularFormPresentation.fst_tmul p q).symm (finProdFinEquiv ij) := by
      apply Fin.ext
      simp [ij, p, q]
      omega
    rw [hidx, RegularFormPresentation.tmul_apply]
    change pfisterForm (Fin.tail a) ij.1 * ![1, -(a 0)] ij.2 = 1
    rw [show Fin.tail a = fun _ : Fin k ↦ (-1 : Kˣ) from rfl, pfisterForm_const_neg_one k]
    rcases ij with ⟨_, j₂⟩; fin_cases j₂ <;> simp [a]

private lemma presentedForm_neg_one_eq_weightedSumSquares {K : Type*} [Field K] (k : ℕ) :
    presentedForm ⟨2 ^ k, pfisterForm (fun _ : Fin k ↦ (-1 : Kˣ))⟩ =
      QuadraticMap.weightedSumSquares K (fun _ : Fin (2 ^ k) ↦ (1 : K)) := by
  rw [presentedForm_eq_weightedSumSquares_coe, pfisterForm_const_neg_one]; rfl

private lemma sumSqBounded_eq_one_of_char_two {K : Type*} [Field K] (h2 : (2 : K) = 0)
    {n : ℕ} (hn : 1 ≤ n) : Ring.sumSqBounded K n = Ring.sumSqBounded K 1 := by
  have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
  refine Set.Subset.antisymm (fun x ⟨f, hx⟩ ↦ ?_) (Ring.sumSqBounded_mono hn)
  rw [hx, Ring.mem_sumSqBounded_one_iff]
  exact ⟨∑ i, f i, (CharTwo.sum_sq Finset.univ f).symm.trans (pow_two _)⟩

namespace Field

/-- Over an arbitrary field `K` (in any characteristic), the units belonging to $\Sigma_{2^k}(K)$
form a subgroup of $K^\times$. -/
def sumSqPowTwoSubgroup (K : Type*) [Field K] (k : ℕ) : Subgroup Kˣ where
  carrier := {u : Kˣ | (u : K) ∈ Ring.sumSqBounded K (2 ^ k)}
  one_mem' := Ring.one_mem_sumSqBounded (Nat.one_le_pow k 2 (by omega))
  mul_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    by_cases h2 : (2 : K) = 0
    · rw [sumSqBounded_eq_one_of_char_two h2 (Nat.one_le_pow k 2 (by omega)),
        Ring.mem_sumSqBounded_one_iff] at hu hv ⊢
      exact Units.val_mul u v ▸ hu.mul hv
    · let : Invertible (2 : K) := invertibleOfNonzero h2
      rw [Ring.unit_mem_sumSqBounded_iff_mem_unitValueSet,
        ← presentedForm_neg_one_eq_weightedSumSquares] at hu hv ⊢
      exact (isRound_pfisterForm (fun _ : Fin k ↦ (-1 : Kˣ))).unitValueSubgroup.mul_mem hu hv
  inv_mem' {u} hu := by
    rw [Set.mem_ofPred_eq] at hu ⊢
    by_cases h2 : (2 : K) = 0
    · rw [sumSqBounded_eq_one_of_char_two h2 (Nat.one_le_pow k 2 (by omega)),
        Ring.mem_sumSqBounded_one_iff] at hu ⊢
      obtain ⟨r, hr⟩ := hu
      exact ⟨r⁻¹, by rw [Units.val_inv_eq_inv_val, hr, mul_inv_rev]⟩
    · let : Invertible (2 : K) := invertibleOfNonzero h2
      rw [Ring.unit_mem_sumSqBounded_iff_mem_unitValueSet,
        ← presentedForm_neg_one_eq_weightedSumSquares] at hu ⊢
      exact (isRound_pfisterForm (fun _ : Fin k ↦ (-1 : Kˣ))).unitValueSubgroup.inv_mem hu

/-- Definitional carrier expansion of `Field.sumSqPowTwoSubgroup`. -/
theorem sumSqPowTwoSubgroup_def (K : Type*) [Field K] (k : ℕ) :
    (sumSqPowTwoSubgroup K k : Set Kˣ) = {u : Kˣ | (u : K) ∈ Ring.sumSqBounded K (2 ^ k)} := rfl

/-- A unit `u : Kˣ` belongs to `Field.sumSqPowTwoSubgroup K k` iff `(u : K) ∈ Σ_{2^k}(K)`. -/
@[simp, grind =]
theorem mem_sumSqPowTwoSubgroup_iff {K : Type*} [Field K] {k : ℕ} {u : Kˣ} :
    u ∈ sumSqPowTwoSubgroup K k ↔ (u : K) ∈ Ring.sumSqBounded K (2 ^ k) := Iff.rfl

end Field

namespace Ring

/-- **Pfister's multiplicative closure theorem**: over an arbitrary field `K` (in any
characteristic) and for every $k \ge 0$, $\Sigma_{2^k}(K)$ is closed under multiplication. -/
theorem mul_mem_sumSqBounded_two_pow {K : Type*} [Field K] {k : ℕ} {x y : K}
    (hx : x ∈ sumSqBounded K (2 ^ k)) (hy : y ∈ sumSqBounded K (2 ^ k)) :
    x * y ∈ sumSqBounded K (2 ^ k) := by
  by_cases hx0 : x = 0
  · exact hx0 ▸ (zero_mul y).symm ▸ zero_mem_sumSqBounded _
  · by_cases hy0 : y = 0
    · exact hy0 ▸ (mul_zero x).symm ▸ zero_mem_sumSqBounded _
    · let ux : Kˣ := Units.mk0 x hx0
      let uy : Kˣ := Units.mk0 y hy0
      have hux : ux ∈ Field.sumSqPowTwoSubgroup K k := Field.mem_sumSqPowTwoSubgroup_iff.mpr hx
      have huy : uy ∈ Field.sumSqPowTwoSubgroup K k := Field.mem_sumSqPowTwoSubgroup_iff.mpr hy
      simpa only [Field.mem_sumSqPowTwoSubgroup_iff, Units.val_mul, ux, uy, Units.val_mk0]
        using (Field.sumSqPowTwoSubgroup K k).mul_mem hux huy

end Ring

namespace Field

/-- Over a field `K`, `IsFormallyReal K` and `IsSemireal K` are equivalent. -/
theorem isFormallyReal_iff_isSemireal {K : Type*} [Field K] : IsFormallyReal K ↔ IsSemireal K := by
  refine ⟨fun _ ↦ isSemireal_iff_not_isSumSq_neg_one.mpr fun hneg ↦ neg_ne_zero.mpr one_ne_zero
    (IsFormallyReal.eq_zero_of_add_right hneg IsSumSq.one (neg_add_cancel 1)), fun _ ↦ ?_⟩
  obtain ⟨o, _⟩ := IsSemireal.exists_linearOrder (K := K)
  let := o; exact inferInstance

/-- Over a field `K`, $s(K) = \infty$ if and only if `IsFormallyReal K`. -/
theorem stufe_eq_top_iff_isFormallyReal {K : Type*} [Field K] :
    Ring.stufe K = ⊤ ↔ IsFormallyReal K :=
  Ring.stufe_eq_top_iff.trans isFormallyReal_iff_isSemireal.symm

/-- **Pfister's Level Theorem**: over any field `K` (of arbitrary characteristic), either
`Ring.stufe K = ⊤` (when `K` is formally real) or `Ring.stufe K = 2 ^ k` for some `k : ℕ`. -/
theorem stufe_eq_top_or_exists_two_pow (K : Type*) [Field K] :
    Ring.stufe K = ⊤ ∨ ∃ k : ℕ, Ring.stufe K = (2 ^ k : ℕ∞) := by
  rcases eq_or_ne (Ring.stufe K) ⊤ with htop | hfin
  · exact .inl htop
  · right
    lift Ring.stufe K to ℕ using hfin with n hn
    obtain ⟨hn1, hmem, hmin⟩ := Ring.stufe_eq_nat_iff.mp hn.symm
    rcases eq_or_lt_of_le hn1 with rfl | hn_gt1
    · exact ⟨0, by simp⟩
    · let k : ℕ := Nat.log 2 (n - 1)
      have hk_lo : 2 ^ k ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
      have hk_hi : n - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) (n - 1)
      refine ⟨k + 1, ?_⟩
      by_contra hne
      have hn_lt : n < 2 ^ (k + 1) :=
        lt_of_le_of_ne (by omega) fun heq ↦ hne (by rw [heq]; simp)
      obtain ⟨f, hf⟩ := hmem
      let m : ℕ := n - 2 ^ k
      have hm1 : 1 ≤ m := by omega
      have hsplit : n = 2 ^ k + m := by omega
      let f' : Fin (2 ^ k + m) → K := f ∘ Fin.cast hsplit.symm
      have hf' : (-1 : K) = (∑ i : Fin (2 ^ k), f' (Fin.castAdd m i) ^ 2) +
          ∑ j : Fin m, f' (Fin.natAdd (2 ^ k) j) ^ 2 := by
        rw [← Fin.sum_univ_add fun t ↦ f' t ^ 2, hf]
        exact (Equiv.sum_comp (Fin.castOrderIso hsplit.symm).toEquiv fun i ↦ f i ^ 2).symm
      set a : K := ∑ i : Fin (2 ^ k), f' (Fin.castAdd m i) ^ 2
      set b : K := 1 + ∑ j : Fin m, f' (Fin.natAdd (2 ^ k) j) ^ 2
      have hab : a = -b := by dsimp only [b]; linear_combination -hf'
      have hb_ne : b ≠ 0 := fun hb0 ↦ hmin m hm1 (by omega)
        ⟨fun j ↦ f' (Fin.natAdd (2 ^ k) j), by dsimp only [b] at hb0; linear_combination -hb0⟩
      have ha_ne : a ≠ 0 := hab ▸ neg_ne_zero.mpr hb_ne
      have h1m_le : 1 + m ≤ 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      have hb_mem : b ∈ Ring.sumSqBounded K (2 ^ k) := Ring.sumSqBounded_mono h1m_le
        (Ring.sumSqBounded_add (Ring.one_mem_sumSqBounded le_rfl)
          ⟨fun j ↦ f' (Fin.natAdd (2 ^ k) j), rfl⟩)
      let ua : Kˣ := Units.mk0 a ha_ne
      let ub : Kˣ := Units.mk0 b hb_ne
      have hua : ua ∈ sumSqPowTwoSubgroup K k :=
        mem_sumSqPowTwoSubgroup_iff.mpr ⟨fun i ↦ f' (Fin.castAdd m i), rfl⟩
      have hub : ub ∈ sumSqPowTwoSubgroup K k := mem_sumSqPowTwoSubgroup_iff.mpr hb_mem
      have hquo_mem := (sumSqPowTwoSubgroup K k).mul_mem hua ((sumSqPowTwoSubgroup K k).inv_mem hub)
      have hquo_val : ((ua * ub⁻¹ : Kˣ) : K) = -1 := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val]
        simp only [ua, ub, Units.val_mk0, hab, neg_mul, mul_inv_cancel₀ hb_ne]
      exact hmin (2 ^ k) (Nat.one_le_pow k 2 (by omega)) (by omega)
        (hquo_val ▸ mem_sumSqPowTwoSubgroup_iff.mp hquo_mem)

/-- When `Ring.stufe K ≠ ⊤`, there exists a *unique* `k : ℕ` with `Ring.stufe K = (2 ^ k : ℕ∞)`. -/
theorem existsUnique_two_pow_eq_stufe {K : Type*} [Field K] (hfin : Ring.stufe K ≠ ⊤) :
    ∃! k : ℕ, Ring.stufe K = (2 ^ k : ℕ∞) := by
  obtain ⟨k, hk⟩ := (stufe_eq_top_or_exists_two_pow K).resolve_left hfin
  refine ⟨k, hk, fun m hm ↦ ?_⟩
  have heq : ((2 ^ m : ℕ) : ℕ∞) = ((2 ^ k : ℕ) : ℕ∞) := by simpa using hm.symm.trans hk
  exact Nat.pow_right_injective (by omega : 2 ≤ 2) (Nat.cast_injective heq)

/-- Over a field `K` with `Invertible (2 : K)` and `Ring.stufe K = n`, every element of `K` is a
sum of `n + 1` squares: `Ring.sumSqBounded K (n + 1) = Set.univ`. -/
theorem sumSqBounded_succ_eq_univ_of_stufe_eq_nat {K : Type*} [Field K] [Invertible (2 : K)]
    {n : ℕ} (hn : Ring.stufe K = (n : ℕ∞)) : Ring.sumSqBounded K (n + 1) = Set.univ := by
  obtain ⟨_, hmem, _⟩ := Ring.stufe_eq_nat_iff.mp hn
  refine Set.eq_univ_of_forall fun c ↦ ?_
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero (2 : K)
  have hneg : -((c - 1) / 2) ^ 2 ∈ Ring.sumSqBounded K n := by
    simpa only [neg_one_mul] using Ring.mul_sq_mem_sumSqBounded hmem ((c - 1) / 2)
  have hpos : ((c + 1) / 2) ^ 2 ∈ Ring.sumSqBounded K 1 :=
    Ring.mem_sumSqBounded_one_iff.mpr ⟨(c + 1) / 2, pow_two ((c + 1) / 2)⟩
  have hsum := Ring.sumSqBounded_add hpos hneg
  have hid : ((c + 1) / 2) ^ 2 + -((c - 1) / 2) ^ 2 = c := by field_simp; ring
  rwa [hid, Nat.add_comm 1 n] at hsum

/-- If `Ring.stufe K = n`, every `c : K` lies in `Ring.sumSqBounded K (n + 1)`. -/
theorem mem_sumSqBounded_succ_of_stufe_eq_nat {K : Type*} [Field K] [Invertible (2 : K)]
    {n : ℕ} (hn : Ring.stufe K = (n : ℕ∞)) (c : K) : c ∈ Ring.sumSqBounded K (n + 1) := by
  rw [sumSqBounded_succ_eq_univ_of_stufe_eq_nat hn]; trivial

/-- **Sharp Pythagoras bounds** ($\mathrm{char}(K) \neq 2$): if `Ring.stufe K = n`, then
`(n : ℕ∞) ≤ Ring.pythagorasNumber K ∧ Ring.pythagorasNumber K ≤ (n + 1 : ℕ∞)`. -/
theorem stufe_le_pythagorasNumber_and_le_succ {K : Type*} [Field K] [Invertible (2 : K)]
    {n : ℕ} (hn : Ring.stufe K = (n : ℕ∞)) :
    (n : ℕ∞) ≤ Ring.pythagorasNumber K ∧ Ring.pythagorasNumber K ≤ (n + 1 : ℕ∞) := by
  have huniv := sumSqBounded_succ_eq_univ_of_stufe_eq_nat hn
  have hle_succ : Ring.pythagorasNumber K ≤ ((n + 1 : ℕ) : ℕ∞) :=
    (Ring.pythagorasNumber_le_nat_iff (by omega)).mpr (huniv ▸ Set.subset_univ _)
  refine ⟨le_sInf fun _ ⟨m, hm1, h, hsub⟩ ↦ ?_, by simpa using hle_succ⟩
  obtain ⟨_, hneg_mem, _⟩ := Ring.stufe_eq_nat_iff.mp hn
  have hle_m : Ring.stufe K ≤ (m : ℕ∞) := (Ring.stufe_le_nat_iff hm1).mpr
    (hsub (Subsemiring.mem_sumSq.mpr (Ring.isSumSq_of_mem_sumSqBounded hneg_mem)))
  rwa [hn, h] at hle_m

/-- Unconditional inequality $s(K) \le p(K) \le s(K) + 1$ for non-formally-real fields with
`Invertible (2 : K)`. -/
theorem stufe_le_pythagorasNumber_of_not_isFormallyReal {K : Type*} [Field K]
    [Invertible (2 : K)] (hnot : ¬ IsFormallyReal K) :
    Ring.stufe K ≤ Ring.pythagorasNumber K ∧ Ring.pythagorasNumber K ≤ Ring.stufe K + 1 := by
  lift Ring.stufe K to ℕ using fun htop ↦ hnot (stufe_eq_top_iff_isFormallyReal.mp htop) with n hn
  exact stufe_le_pythagorasNumber_and_le_succ hn.symm

end Field

namespace TauCeti.WittRing

/-- **Witt-ring torsion bound from finite level**: if $2 \in K^\times$ and `Ring.stufe K = 2 ^ k`,
then $(2^{k + 1} : \mathbb{N}) \bullet x = 0$ for every $x \in W(K)$. -/
theorem two_pow_succ_nsmul_eq_zero_of_stufe_eq {K : Type*} [Field K] [Invertible (2 : K)]
    {k : ℕ} (hs : Ring.stufe K = (2 ^ k : ℕ∞)) (x : WittRing K) :
    (2 ^ (k + 1) : ℕ) • x = 0 := by
  let a : Fin k → Kˣ := fun _ ↦ -1
  have hmem : (-1 : Kˣ) ∈ QuadraticMap.unitValueSet (presentedForm ⟨2 ^ k, pfisterForm a⟩) := by
    rw [presentedForm_neg_one_eq_weightedSumSquares,
      ← Ring.unit_mem_sumSqBounded_iff_mem_unitValueSet]
    exact (Ring.stufe_le_nat_iff (Nat.one_le_pow k 2 (by omega))).mp (by simpa using hs.le)
  have hsim : Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ (-1 : Kˣ)⟩ * pfisterFormClass a =
      pfisterFormClass a := (mk_rankOne_mul_pfisterFormClass_eq_iff a (-1)).mpr hmem
  have hwitt_a : wittClass (pfisterFormClass a) = (2 ^ k : ℕ) • (1 : WittRing K) := by
    rw [wittClass_pfisterFormClass, pfisterClass_eq_prod]
    simp only [a, oneFoldPfisterClass_neg_one, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_pow]
  have hsum : pfisterFormClass a + pfisterFormClass a = (2 ^ k) • hyperbolicClass K := by
    calc
      pfisterFormClass a + pfisterFormClass a
        = pfisterFormClass a +
            Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ (-1 : Kˣ)⟩ * pfisterFormClass a := by
          conv_lhs => rhs; rw [← hsim]
      _ = (pfisterFormClass a).rank • hyperbolicClass K := RegularFormClass.add_neg_one_mul _
      _ = (2 ^ k) • hyperbolicClass K := by rw [rank_pfisterFormClass]
  have hw := congrArg wittClass hsum
  rw [map_add, hwitt_a, map_nsmul, wittClass_hyperbolicClass, smul_zero,
    ← add_nsmul, ← two_mul, mul_comm 2 (2 ^ k), ← pow_succ] at hw
  rw [← one_mul x, ← smul_mul_assoc, hw, zero_mul]

end TauCeti.WittRing

end PfisterLevelTheorem

/-! ### 4. Characterizations of Pythagorean fields and properties of Kaplansky's radical -/

section PythagoreanFieldInstances

namespace IsPythagorean

/-- Every real closed field is Pythagorean. -/
instance instIsPythagoreanOfIsRealClosed {K : Type*} [Field K] [IsRealClosed K] :
    IsPythagorean K :=
  isPythagorean_iff_forall_isSumSq_isSquare.mpr fun _ hx ↦ IsSquare.of_isSumSq hx

/-- Every field of characteristic `2` is Pythagorean, because $a^2 + b^2 = (a + b)^2$. -/
instance instIsPythagoreanOfCharTwo {K : Type*} [Field K] [CharP K 2] : IsPythagorean K where
  add_sq_isSquare a b := ⟨a + b, by rw [← pow_two, CharTwo.add_sq]⟩

end IsPythagorean

end PythagoreanFieldInstances

namespace Field

section PythagoreanCharacterizations

/-- **Equivalent characterizations of Pythagorean fields** (in arbitrary characteristic):
1. `IsPythagorean K`; 2. `Ring.pythagorasNumber K = 1`; 3. `∀ a : K, IsSquare (1 + a ^ 2)`. -/
theorem isPythagorean_tfae (K : Type*) [Field K] :
    [IsPythagorean K, Ring.pythagorasNumber K = 1, ∀ a : K, IsSquare (1 + a ^ 2)].TFAE := by
  tfae_have 1 ↔ 2 := isPythagorean_iff_pythagorasNumber_eq_one
  tfae_have 1 → 3 := fun h a ↦ by simpa only [one_pow] using h.add_sq_isSquare 1 a
  tfae_have 3 → 1 := fun h ↦ ⟨fun x y ↦ by
    by_cases hx : x = 0
    · rw [hx, zero_pow two_ne_zero, zero_add]; exact ⟨y, pow_two y⟩
    · obtain ⟨r, hr⟩ := h (y / x)
      refine ⟨x * r, ?_⟩
      have hdiv : x ^ 2 * (1 + (y / x) ^ 2) = x ^ 2 + y ^ 2 := by field_simp
      rw [← hdiv, hr]; ring⟩
  tfae_finish

/-- Over any field `K`, `IsPythagorean K` iff `IsSquare (1 + a ^ 2)` for all `a : K`. -/
theorem isPythagorean_iff_forall_one_add_sq_isSquare {K : Type*} [Field K] :
    IsPythagorean K ↔ ∀ a : K, IsSquare (1 + a ^ 2) := (isPythagorean_tfae K).out 1 3

/-- When $2 \in K^\times$ and `K` is not formally real, `K` is Pythagorean if and only if every
element of `K` is a square. -/
theorem isPythagorean_iff_forall_isSquare_of_not_isFormallyReal {K : Type*} [Field K]
    [Invertible (2 : K)] (hnot : ¬ IsFormallyReal K) :
    IsPythagorean K ↔ ∀ c : K, IsSquare c := by
  refine ⟨fun hpyth c ↦ ?_, fun hsq ↦ ⟨fun a b ↦ hsq (a ^ 2 + b ^ 2)⟩⟩
  lift Ring.stufe K to ℕ using fun htop ↦ hnot (stufe_eq_top_iff_isFormallyReal.mp htop) with n hn
  obtain ⟨hle, _⟩ := stufe_le_pythagorasNumber_and_le_succ hn.symm
  rw [isPythagorean_iff_pythagorasNumber_eq_one.mp hpyth] at hle
  have hn1 : n ≤ 1 := by exact_mod_cast hle
  have hn_pos : 1 ≤ n := (Ring.stufe_eq_nat_iff.mp hn.symm).1
  have hn_eq : n = 1 := by omega
  exact Ring.mem_sumSqBounded_one_iff.mp
    (isPythagorean_iff_sumSqBounded_two_subset_one.mp hpyth
      (mem_sumSqBounded_succ_of_stufe_eq_nat (hn_eq ▸ hn.symm) c))

/-- Every non-formally-real Pythagorean field `K` ($\mathrm{char}(K) \neq 2$) has `stufe K = 1`. -/
theorem stufe_eq_one_of_isPythagorean_of_not_isFormallyReal {K : Type*} [Field K]
    [Invertible (2 : K)] [IsPythagorean K] (hnot : ¬ IsFormallyReal K) : Ring.stufe K = 1 :=
  Ring.stufe_eq_one_iff_isSquare_neg_one.mpr
    ((isPythagorean_iff_forall_isSquare_of_not_isFormallyReal hnot).mp inferInstance (-1))

end PythagoreanCharacterizations

end Field

namespace TauCeti

/-- Over any field `K`, `1 : Kˣ` belongs to `TauCeti.kaplanskyRadical K`. -/
theorem one_mem_kaplanskyRadical (K : Type*) [Field K] :
    (1 : Kˣ) ∈ kaplanskyRadical K := (kaplanskyRadical K).one_mem

/-- Over any field `K`, if `(a : K)` is a square in `K`, then `a ∈ TauCeti.kaplanskyRadical K`. -/
theorem mem_kaplanskyRadical_of_isSquare {K : Type*} [Field K] {a : Kˣ} (ha : IsSquare (a : K)) :
    a ∈ kaplanskyRadical K :=
  square_le_kaplanskyRadical K (Subgroup.mem_square.mpr (Units.isSquare_coe_iff.mp ha))

section KaplanskyRadicalProperties

variable {K : Type*} [Field K] [Invertible (2 : K)]

/-- When $2 \in K^\times$, $a \in R(K)$ if and only if $\langle 1, -a \rangle$ has
`unitValueSet = Set.univ`. -/
theorem mem_kaplanskyRadical_iff_unitValueSet_eq_univ {a : Kˣ} :
    a ∈ kaplanskyRadical K ↔
      (QuadraticMap.weightedSumSquares K ![(1 : K), -(a : K)]).unitValueSet = Set.univ := by
  rw [mem_kaplanskyRadical_iff_forall_mem_unitValueSet]
  exact ⟨fun ha ↦ Set.eq_univ_of_forall ha, fun huniv b ↦ huniv ▸ Set.mem_univ b⟩

/-- Witt-ring Pfister characterization ($2 \in K^\times$):
$a \in R(K) \iff \forall b \in K^\times, \langle\langle a, b \rangle\rangle = 0 \in W(K)$. -/
theorem mem_kaplanskyRadical_iff_forall_pfisterClass_eq_zero {a : Kˣ} :
    a ∈ kaplanskyRadical K ↔ ∀ b : Kˣ, pfisterClass ![a, b] = 0 := by
  rw [mem_kaplanskyRadical_iff_forall_mem_unitValueSet]
  exact forall_congr' fun b ↦ Field.mem_unitValueSet_one_neg_iff_pfisterClass_eq_zero a b

/-- When $2 \in K^\times$, `-1 : Kˣ` lies in `TauCeti.kaplanskyRadical K` iff every unit of `K`
lies in $\Sigma_2(K)$ (`Ring.sumSqBounded K 2`). -/
theorem neg_one_mem_kaplanskyRadical_iff_sumSqBounded :
    (-1 : Kˣ) ∈ kaplanskyRadical K ↔ ∀ b : Kˣ, (b : K) ∈ Ring.sumSqBounded K 2 := by
  rw [mem_kaplanskyRadical_iff_forall_mem_unitValueSet]
  refine forall_congr' fun b ↦ ?_
  have hw : (![(1 : K), -((-1 : Kˣ) : K)] : Fin 2 → K) = fun _ ↦ 1 := by
    ext i; fin_cases i <;> simp
  rw [hw, ← Ring.unit_mem_sumSqBounded_iff_mem_unitValueSet]

end KaplanskyRadicalProperties

section RankOneHelpers

/-- A rank-one regular-form class $\langle a \rangle$ with $a \in (K^\times)^2$ equals
`1 : RegularFormClass K`. -/
theorem RegularFormClass.mk_rankOne_eq_one_of_isSquare {K : Type*} [Field K] [Invertible (2 : K)]
    {a : Kˣ} (ha : IsSquare a) :
    Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩ = (1 : RegularFormClass K) := by
  obtain ⟨u, rfl⟩ := ha
  rw [← RegularFormClass.mk_rankOne_mul_mk_rankOne, RegularFormClass.mk_rankOne_mul_self]

/-- Orthogonal sum of two rank-one classes $\langle a \rangle \perp \langle b \rangle$ equals the
binary presentation class $\langle a, b \rangle$. -/
theorem RegularFormClass.mk_rankOne_add_mk_rankOne_eq_two {K : Type*} [Field K] (a b : Kˣ) :
    Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩ +
        Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ b⟩ =
      Quotient.mk (regularFormSetoid K) ⟨2, ![a, b]⟩ := by
  rw [RegularFormClass.mk_add_mk, RegularFormPresentation.append_def]
  exact congrArg (Quotient.mk (regularFormSetoid K))
    (RegularFormPresentation.ext rfl fun i ↦ by fin_cases i <;> rfl)

end RankOneHelpers

end TauCeti

namespace TauCeti.WittRing

/-- Every rank-one Witt class $\langle a \rangle$ ($a \in K^\times$) squares to `1` in `W(K)`. -/
@[simp]
theorem wittClass_rankOne_sq {K : Type*} [Field K] [Invertible (2 : K)] (a : Kˣ) :
    wittClass (Quotient.mk (regularFormSetoid K) ⟨1, fun _ ↦ a⟩) ^ 2 = 1 := by
  rw [sq, ← map_mul, RegularFormClass.mk_rankOne_mul_self, map_one]

/-- Over a non-formally-real Pythagorean field `K` (`Invertible (2 : K)`), `WittRing.dimMod2` is
bijective. -/
theorem bijective_dimMod2_of_pythagorean {K : Type*} [Field K] [Invertible (2 : K)]
    [IsPythagorean K] (hnot : ¬ IsFormallyReal K) :
    Function.Bijective (WittRing.dimMod2 (K := K)) := by
  refine ⟨?_, ZMod.ringHom_surjective WittRing.dimMod2⟩
  have hsq : ∀ c : K, IsSquare c :=
    (Field.isPythagorean_iff_forall_isSquare_of_not_isFormallyReal hnot).mp inferInstance
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hsub : x ∈ (fundamentalIdeal K).toAddSubgroup := mem_fundamentalIdeal_iff.mpr hx
  rw [fundamentalIdeal_toAddSubgroup_eq_closure_oneFoldPfisterClass] at hsub
  refine AddSubgroup.closure_induction ?_ rfl (fun _ _ _ _ ha hb ↦ by rw [ha, hb, add_zero])
    (fun _ _ ha ↦ by rw [ha, neg_zero]) hsub
  rintro _ ⟨a, rfl⟩
  rw [oneFoldPfisterClass_eq, wittClass_rankOne_neg,
    RegularFormClass.mk_rankOne_eq_one_of_isSquare (Units.isSquare_coe_iff.mp (hsq (a : K))),
    map_one, add_neg_cancel]

/-- Over a non-formally-real Pythagorean field `K` (`Invertible (2 : K)`), `WittRing.dimMod2`
upgrades to a ring isomorphism `WittRing K ≃+* ZMod 2`. -/
noncomputable def equivZModTwoOfPythagorean {K : Type*} [Field K] [Invertible (2 : K)]
    [IsPythagorean K] (hnot : ¬ IsFormallyReal K) : WittRing K ≃+* ZMod 2 :=
  RingEquiv.ofBijective WittRing.dimMod2 (bijective_dimMod2_of_pythagorean hnot)

/-- Underlying ring homomorphism of `equivZModTwoOfPythagorean`. -/
theorem equivZModTwoOfPythagorean_def {K : Type*} [Field K] [Invertible (2 : K)]
    [IsPythagorean K] (hnot : ¬ IsFormallyReal K) :
    (equivZModTwoOfPythagorean hnot).toRingHom = WittRing.dimMod2 := by
  ext x
  exact RingEquiv.ofBijective_apply WittRing.dimMod2 (bijective_dimMod2_of_pythagorean hnot) x

/-- Evaluation of `equivZModTwoOfPythagorean hnot` agrees with `WittRing.dimMod2`. -/
@[simp]
theorem equivZModTwoOfPythagorean_apply {K : Type*} [Field K] [Invertible (2 : K)]
    [IsPythagorean K] (hnot : ¬ IsFormallyReal K) (x : WittRing K) :
    equivZModTwoOfPythagorean hnot x = WittRing.dimMod2 x :=
  RingEquiv.ofBijective_apply WittRing.dimMod2 (bijective_dimMod2_of_pythagorean hnot) x

/-- Evaluation of `(equivZModTwoOfPythagorean hnot).symm` sends `0` to `0` and `1` to `1`. -/
@[simp]
theorem equivZModTwoOfPythagorean_symm_apply {K : Type*} [Field K] [Invertible (2 : K)]
    [IsPythagorean K] (hnot : ¬ IsFormallyReal K) (z : ZMod 2) :
    (equivZModTwoOfPythagorean hnot).symm z = if z = 0 then 0 else 1 := by
  apply (equivZModTwoOfPythagorean hnot).injective
  rw [RingEquiv.apply_symm_apply]
  by_cases hz : z = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hz h, map_zero, hz]
  · have hz1 : z = 1 := by fin_cases z; exacts [absurd rfl hz, rfl]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz, map_one, hz1]

end TauCeti.WittRing

/-! ### 5. Concrete non-vacuity and separating witnesses (`ℂ`, `ℝ`, `ℚ`, `ZMod 3`, `ZMod 5`) -/

section ConcreteWitnesses

namespace IsPythagorean

/-- `ℂ` is Pythagorean (every complex number is a square). -/
instance instIsPythagoreanComplex : IsPythagorean ℂ where
  add_sq_isSquare a b := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 + b ^ 2) (by omega : 0 < 2)
    exact ⟨z, by simpa [pow_two] using hz.symm⟩

end IsPythagorean

namespace Ring

/-- Over `ℂ`, the level is `1` (`-1 = i ^ 2`). -/
@[simp]
theorem stufe_complex : stufe ℂ = 1 := stufe_eq_one_iff_isSquare_neg_one.mpr ⟨Complex.I, by simp⟩

/-- Over `ℂ`, the Pythagoras number is `1`. -/
@[simp]
theorem pythagorasNumber_complex : pythagorasNumber ℂ = 1 :=
  isPythagorean_iff_pythagorasNumber_eq_one.mp inferInstance

/-- Over `ℝ`, the level is `⊤`. -/
@[simp]
theorem stufe_real : stufe ℝ = ⊤ := Field.stufe_eq_top_iff_isFormallyReal.mpr inferInstance

/-- Over `ℝ`, the Pythagoras number is `1` (via `IsRealClosed ℝ`). -/
@[simp]
theorem pythagorasNumber_real : pythagorasNumber ℝ = 1 :=
  isPythagorean_iff_pythagorasNumber_eq_one.mp inferInstance

/-- Over `ℚ`, `stufe ℚ = ⊤` because `ℚ` is formally real. -/
@[simp]
theorem stufe_rat : stufe ℚ = ⊤ := Field.stufe_eq_top_iff_isFormallyReal.mpr inferInstance

/-- Negative witness: `ℚ` is *not* Pythagorean (`1 ^ 2 + 1 ^ 2 = 2` is not a rational square). -/
theorem not_isPythagorean_rat : ¬ IsPythagorean ℚ := fun h ↦
  QuadraticForm.not_isSquare_two_rat
    (by simpa only [one_pow, one_add_one_eq_two] using h.add_sq_isSquare (1 : ℚ) 1)

private lemma seven_notMem_sumSqBounded_three_rat : (7 : ℚ) ∉ sumSqBounded ℚ 3 := by
  rintro ⟨f, hf⟩
  rw [Fin.sum_univ_three] at hf
  let d : ℕ := (f 0).den * (f 1).den * (f 2).den
  let x : ℤ := (f 0).num * ((f 1).den * (f 2).den)
  let y : ℤ := (f 1).num * ((f 0).den * (f 2).den)
  let z : ℤ := (f 2).num * ((f 0).den * (f 1).den)
  have hmul (q : ℚ) (m n : ℕ) (h : q.den * m * n = d) :
      ((q.num * (m * n) : ℤ) : ℚ) = q * d := by
    rw [← h]; push_cast; rw [← Rat.mul_den_eq_num]; ring
  refine Int.not_exists_sq_add_sq_add_sq_of_isThreeSquareExceptional
    ((Nat.sq_mul_isThreeSquareExceptional_iff (by positivity : d ≠ 0) 7).mpr
      Nat.isThreeSquareExceptional_seven) ⟨x, y, z, ?_⟩
  have h0 : (x : ℚ) = f 0 * d := hmul (f 0) (f 1).den (f 2).den rfl
  have h1 : (y : ℚ) = f 1 * d := hmul (f 1) (f 0).den (f 2).den (by dsimp [d]; ring)
  have h2 : (z : ℚ) = f 2 * d := hmul (f 2) (f 0).den (f 1).den (by dsimp [d]; ring)
  exact_mod_cast (show (x : ℚ) ^ 2 + (y : ℚ) ^ 2 + (z : ℚ) ^ 2 = ((d ^ 2 * 7 : ℕ) : ℚ) by
    rw [h0, h1, h2]; push_cast; linear_combination -(d : ℚ) ^ 2 * hf)

/-- **Lagrange's four-square theorem over `ℚ`**: the Pythagoras number of `ℚ` is `4`. -/
@[simp]
theorem pythagorasNumber_rat : pythagorasNumber ℚ = 4 := by
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, pythagorasNumber_eq_nat_iff]
  refine ⟨by omega, fun q hq ↦ ?_, fun k _ hk4 hsub ↦ ?_⟩
  · lift q.num to ℕ using Rat.num_nonneg.mpr (Subsemiring.mem_sumSq.mp hq).nonneg with n hn
    obtain ⟨x, y, z, w, hxyzw⟩ := Nat.sum_four_squares (n * q.den)
    refine ⟨![x / q.den, y / q.den, z / q.den, w / q.den], ?_⟩
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hcast : (x : ℚ) ^ 2 + (y : ℚ) ^ 2 + (z : ℚ) ^ 2 + (w : ℚ) ^ 2 = (n : ℚ) * q.den := by
      exact_mod_cast hxyzw
    have hqn : (n : ℚ) = q * q.den := by
      have h1 : ((n : ℤ) : ℚ) = (q.num : ℚ) := by rw [← hn]
      simpa only [Int.cast_natCast] using h1.trans (Rat.mul_den_eq_num q).symm
    rw [hqn] at hcast
    field_simp
    linear_combination -hcast
  · have h7_sum : (7 : ℚ) ∈ (Subsemiring.sumSq ℚ : Set ℚ) :=
      Subsemiring.mem_sumSq.mpr (by exact_mod_cast IsSumSq.natCast 7)
    exact seven_notMem_sumSqBounded_three_rat (sumSqBounded_mono (by omega : k ≤ 3) (hsub h7_sum))

/-- Over `ZMod 3`, `-1 = 1 ^ 2 + 1 ^ 2` is not a square, so `stufe (ZMod 3) = 2`. -/
@[simp]
theorem stufe_zmod_three : stufe (ZMod 3) = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, stufe_eq_nat_iff]
  refine ⟨by omega, mem_sumSqBounded_two_iff.mpr ⟨1, 1, by decide⟩, fun k hk1 hk2 hmem ↦ ?_⟩
  obtain ⟨r, hr⟩ := mem_sumSqBounded_one_iff.mp ((by omega : k = 1) ▸ hmem)
  exact (by decide : ∀ x : ZMod 3, -1 ≠ x * x) r hr

/-- Over `ZMod 5`, `-1 = 2 ^ 2` is a square, so `stufe (ZMod 5) = 1`. -/
@[simp]
theorem stufe_zmod_five : stufe (ZMod 5) = 1 :=
  stufe_eq_one_iff_isSquare_neg_one.mpr ⟨2, by decide⟩

/-- Over `ZMod 5`, `pythagorasNumber (ZMod 5) = 2` (attaining the upper bound $p(K) = s(K) + 1$). -/
theorem pythagorasNumber_zmod_five : pythagorasNumber (ZMod 5) = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, pythagorasNumber_eq_nat_iff]
  refine ⟨by omega, fun x _ ↦ mem_sumSqBounded_two_iff.mpr
      ((by decide : ∀ y : ZMod 5, ∃ a b : ZMod 5, y = a ^ 2 + b ^ 2) x),
    fun k hk1 hk2 hsub ↦ ?_⟩
  have h2 : (2 : ZMod 5) ∈ (Subsemiring.sumSq (ZMod 5) : Set (ZMod 5)) :=
    Subsemiring.mem_sumSq.mpr (by exact_mod_cast IsSumSq.natCast 2)
  obtain ⟨r, hr⟩ := mem_sumSqBounded_one_iff.mp ((by omega : k = 1) ▸ hsub h2)
  exact (by decide : ∀ x : ZMod 5, (2 : ZMod 5) ≠ x * x) r hr

end Ring

end ConcreteWitnesses
