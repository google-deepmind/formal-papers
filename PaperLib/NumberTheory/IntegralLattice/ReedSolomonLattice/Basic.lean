module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Algebra.Module.ZLattice.Rank
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Reed–Solomon Lattices, Craig Lattices, and Minimum Distance Bounds

This module formalizes Reed–Solomon lattices and Craig lattices in $\mathbb{R}^q$ as
`Submodule ℤ (Fin q → ℝ)` objects, establishes their topological discreteness and exact integer
ranks, proves the $\ell_1$ and $\ell_p$ minimum distance lower bounds via Newton's identities and
Vieta's formula, and introduces the prefix binary target vector and Reed–Solomon binary coset used
for local-density bounds on binary cosets of Reed–Solomon lattices.

## Main definitions

- `PaperLib.ReedSolomonLattice.rsLattice`: the Reed–Solomon lattice
  $\Lambda_{q, m} \subseteq \mathbb{Z}^q$ of vectors satisfying
  $\sum_{i=1}^q i^j x_i \equiv 0 \pmod{q}$ for $0 \le j < m$.
- `PaperLib.ReedSolomonLattice.sumZero`: the zero-sum hyperplane submodule in $\mathbb{R}^q$.
- `PaperLib.ReedSolomonLattice.craigLattice`: the Craig lattice
  $A_{q-1}^{(m)} = \Lambda_{q, m} \cap \{x : \sum_i x_i = 0\}$.
- `PaperLib.ReedSolomonLattice.prefixBinaryVec`: the prefix binary vector
  $(1, \dots, 1, 0, \dots, 0) \in \{0, 1\}^q$ of Hamming weight $h$.
- `PaperLib.ReedSolomonLattice.rsBinaryCoset`: the binary coset set
  $S_2(\vec{y}, h) = \{x \in (\Lambda_{q, k} + \vec{y}) \cap \{0, 1\}^q : \|x\|_1 = h\}$
  for the prefix binary target vector $\vec{y} = \mathrm{prefixBinaryVec}(q, h)$.

## Main results

- `PaperLib.ReedSolomonLattice.mem_rsLattice_iff`,
  `PaperLib.ReedSolomonLattice.mem_rsLattice_iff_modEq`,
  `PaperLib.ReedSolomonLattice.intCast_mem_rsLattice_iff`,
  `PaperLib.ReedSolomonLattice.rsLattice_antitone`,
  `PaperLib.ReedSolomonLattice.q_smul_mem_rsLattice`: membership characterizations, antitonicity,
  and $q \mathbb{Z}^q$ containment for $\Lambda_{q, m}$.
- `PaperLib.ReedSolomonLattice.mem_sumZero_iff`,
  `PaperLib.ReedSolomonLattice.mem_craigLattice_iff`,
  `PaperLib.ReedSolomonLattice.mem_craigLattice_iff_modEq`,
  `PaperLib.ReedSolomonLattice.craigLattice_eq_rsLattice_inf_sumZero`,
  `PaperLib.ReedSolomonLattice.craigLattice_le_rsLattice`: membership and intersection identities
  for the Craig lattice $A_{q-1}^{(m)}$.
- `PaperLib.ReedSolomonLattice.rsBinaryCoset_finite`,
  `PaperLib.ReedSolomonLattice.prefixBinaryVec_mem_rsBinaryCoset`,
  `PaperLib.ReedSolomonLattice.one_le_ncard_rsBinaryCoset`,
  `PaperLib.ReedSolomonLattice.sub_prefixBinaryVec_mem_craigLattice_of_mem_rsBinaryCoset`,
  `PaperLib.ReedSolomonLattice.ncard_rsBinaryCoset_one`: finiteness, nonemptiness for $h \le q$,
  Craig-lattice difference membership, and exact cardinality $\binom{q}{h}$ at $k = 1$.
- `PaperLib.ReedSolomonLattice.discreteTopology_rsLattice`,
  `PaperLib.ReedSolomonLattice.discreteTopology_craigLattice`,
  `PaperLib.ReedSolomonLattice.finrank_rsLattice`,
  `PaperLib.ReedSolomonLattice.finrank_craigLattice`: discreteness and exact integer ranks
  $\mathrm{rank}(\Lambda_{q, m}) = q$ and $\mathrm{rank}(A_{q-1}^{(m)}) = q - 1$.
- `PaperLib.ReedSolomonLattice.sum_abs_ge_two_mul_of_mem_rsLattice`,
  `PaperLib.ReedSolomonLattice.sum_abs_rpow_ge_two_mul_of_mem_rsLattice`,
  `PaperLib.ReedSolomonLattice.rpow_sum_abs_rpow_ge_of_mem_rsLattice`,
  `PaperLib.ReedSolomonLattice.sqrt_sum_sq_ge_of_mem_rsLattice`,
  `PaperLib.ReedSolomonLattice.sum_abs_ge_two_mul_of_mem_craigLattice`,
  `PaperLib.ReedSolomonLattice.sum_abs_rpow_ge_two_mul_of_mem_craigLattice`,
  `PaperLib.ReedSolomonLattice.rpow_sum_abs_rpow_ge_of_mem_craigLattice`: minimum distance lower
  bounds $\lambda_1^{(p)}(\Lambda_{q, m}) \ge (2 m)^{1 / p}$ and
  $\lambda_1^{(p)}(A_{q-1}^{(m)}) \ge (2 m)^{1 / p}$ for prime $q$ and $1 \le m \le q / 2$.
- `PaperLib.ReedSolomonLattice.rsLattice_sharpness_two_mul_gt`,
  `PaperLib.ReedSolomonLattice.craigLattice_sharpness_not_prime`,
  `PaperLib.ReedSolomonLattice.rsLattice_sharpness_not_prime`: sharpness counterexamples showing
  that neither $2 m \le q$ nor primality of $q$ can be dropped.

## References

- I. S. Reed and G. Solomon, *Polynomial Codes Over Certain Finite Fields*, J. Soc. Indust. Appl.
  Math. **8** (1960), 300–304. DOI: `10.1137/0108018`.
- M. Craig, *Extreme forms and cyclotomy*, Mathematika **25** (1978), 44–56.
  DOI: `10.1112/s0025579300009256`.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977. DOI: `10.1016/s0924-6509(08)x7030-8`.
- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999. DOI: `10.1007/978-1-4757-6568-7`.
- J. Martinet, *Perfect Lattices in Euclidean Spaces*, Springer, 2003.
  DOI: `10.1007/978-3-662-05167-2`.
* Huck Bennett, Minki Hhan, Zihan Li, Noah Stephens-Davidowitz, *Lattices with Large Kissing
  Number from Local Density*, arXiv:2610.14380 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ReedSolomonLattice

/-! ### Reed–Solomon and Craig Lattices -/

section LatticeDefinitions

/-- The Reed–Solomon lattice $\Lambda_{q, m} \subseteq \mathbb{Z}^q$ consisting of integer vectors
$v \in \mathbb{Z}^q$ (embedded into $\mathbb{R}^q$) satisfying the $m$ power-sum congruences
$\sum_{i=1}^q i^j v_i \equiv 0 \pmod{q}$ for $0 \le j < m$. -/
def rsLattice (q m : ℕ) : Submodule ℤ (Fin q → ℝ) where
  carrier := {x : Fin q → ℝ | ∃ v : Fin q → ℤ, (∀ i, x i = (v i : ℝ)) ∧
    ∀ j : Fin m, ∑ i : Fin q, (((i.val + 1 : ℕ) : ZMod q) ^ j.val) * (v i : ZMod q) = 0}
  zero_mem' := ⟨0, fun _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' := by
    rintro x y ⟨vx, hxv, hxmod⟩ ⟨vy, hyv, hymod⟩
    refine ⟨vx + vy, fun i ↦ by simp [hxv i, hyv i], fun j ↦ ?_⟩
    simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, hxmod j, hymod j,
      add_zero]
  smul_mem' := by
    rintro c x ⟨v, hxv, hxmod⟩
    refine ⟨c • v, fun i ↦ by simp [hxv i, zsmul_eq_mul], fun j ↦ ?_⟩
    calc ∑ i : Fin q, (((i.val + 1 : ℕ) : ZMod q) ^ j.val) * ((c • v) i : ZMod q)
      _ = ∑ i : Fin q, (c : ZMod q) * ((((i.val + 1 : ℕ) : ZMod q) ^ j.val) * (v i : ZMod q)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
        ring
      _ = (c : ZMod q) * ∑ i : Fin q, (((i.val + 1 : ℕ) : ZMod q) ^ j.val) * (v i : ZMod q) :=
        (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hxmod j, mul_zero]

/-- Definitional characterization of membership in `PaperLib.ReedSolomonLattice.rsLattice`. -/
theorem mem_rsLattice_iff {q m : ℕ} {x : Fin q → ℝ} :
    x ∈ rsLattice q m ↔ ∃ v : Fin q → ℤ, (∀ i, x i = (v i : ℝ)) ∧
      ∀ j : Fin m, ∑ i : Fin q, (((i.val + 1 : ℕ) : ZMod q) ^ j.val) * (v i : ZMod q) = 0 :=
  Iff.rfl

/-- Bridge characterizing membership in `PaperLib.ReedSolomonLattice.rsLattice` via integer
congruences modulo `q`. -/
theorem mem_rsLattice_iff_modEq {q m : ℕ} {x : Fin q → ℝ} :
    x ∈ rsLattice q m ↔ ∃ v : Fin q → ℤ, (∀ i, x i = (v i : ℝ)) ∧
      ∀ j : Fin m, (∑ i : Fin q, (((i.val + 1 : ℕ) : ℤ) ^ j.val) * v i) ≡ 0 [ZMOD q] := by
  rw [mem_rsLattice_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

/-- Membership of an integer vector coerced to `Fin q → ℝ` in
`PaperLib.ReedSolomonLattice.rsLattice`. -/
theorem intCast_mem_rsLattice_iff {q m : ℕ} (v : Fin q → ℤ) :
    (fun i ↦ (v i : ℝ)) ∈ rsLattice q m ↔
      ∀ j : Fin m, ∑ i : Fin q, (((i.val + 1 : ℕ) : ZMod q) ^ j.val) * (v i : ZMod q) = 0 := by
  rw [mem_rsLattice_iff]
  constructor
  · rintro ⟨w, hvw, hw⟩
    have hEq : v = w := funext fun i ↦ Int.cast_injective (hvw i)
    rwa [hEq]
  · intro hv
    exact ⟨v, fun _ ↦ rfl, hv⟩

/-- `PaperLib.ReedSolomonLattice.rsLattice` is antitone in the number of congruence equations
`m`. -/
theorem rsLattice_antitone {q m₁ m₂ : ℕ} (h : m₁ ≤ m₂) : rsLattice q m₂ ≤ rsLattice q m₁ := by
  intro x hx
  rcases mem_rsLattice_iff.mp hx with ⟨v, hxv, hv⟩
  exact mem_rsLattice_iff.mpr ⟨v, hxv, fun j ↦ hv ⟨j.val, lt_of_lt_of_le j.isLt h⟩⟩

/-- Every multiple of `q` in $\mathbb{Z}^q$ belongs to
`PaperLib.ReedSolomonLattice.rsLattice q m`. -/
theorem q_smul_mem_rsLattice (q m : ℕ) (v : Fin q → ℤ) :
    (q : ℤ) • (fun i ↦ (v i : ℝ)) ∈ rsLattice q m := by
  have hcast : (q : ℤ) • (fun i ↦ (v i : ℝ)) = fun i ↦ (((q : ℤ) * v i : ℤ) : ℝ) := by
    ext i
    simp [zsmul_eq_mul]
  rw [hcast, intCast_mem_rsLattice_iff]
  intro j
  simp

/-- The `ℤ`-submodule of vectors in `Fin q → ℝ` whose coordinates sum to `0`. -/
def sumZero (q : ℕ) : Submodule ℤ (Fin q → ℝ) where
  carrier := {x : Fin q → ℝ | ∑ i : Fin q, x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hx hy ⊢
    rw [hx, hy, add_zero]
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    calc ∑ i : Fin q, (c • x) i
      _ = ∑ i : Fin q, (c : ℝ) * x i := Finset.sum_congr rfl fun i _ ↦ zsmul_eq_mul _ _
      _ = (c : ℝ) * ∑ i : Fin q, x i := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hx, mul_zero]

/-- Membership characterization for `PaperLib.ReedSolomonLattice.sumZero`. -/
@[simp]
theorem mem_sumZero_iff {q : ℕ} {x : Fin q → ℝ} : x ∈ sumZero q ↔ ∑ i : Fin q, x i = 0 :=
  Iff.rfl

/-- The Craig lattice $A_{q-1}^{(m)} \subseteq \mathbb{Z}^q$ consisting of integer vectors
$v \in \mathbb{Z}^q$ (embedded into $\mathbb{R}^q$) satisfying $\sum_{i=1}^q v_i = 0$ and
$\sum_{i=1}^q i^j v_i \equiv 0 \pmod{q}$ for $1 \le j < m$. -/
def craigLattice (q m : ℕ) : Submodule ℤ (Fin q → ℝ) where
  carrier := {x : Fin q → ℝ | ∃ v : Fin q → ℤ, (∀ i, x i = (v i : ℝ)) ∧
    (∑ i : Fin q, v i = 0) ∧
    ∀ j : Fin m, 1 ≤ j.val →
      ∑ i : Fin q, (((i.val + 1 : ℕ) : ZMod q) ^ j.val) * (v i : ZMod q) = 0}
  zero_mem' := ⟨0, fun _ ↦ by simp, by simp, fun _ _ ↦ by simp⟩
  add_mem' := by
    rintro x y ⟨vx, hxv, hxsum, hxmod⟩ ⟨vy, hyv, hysum, hymod⟩
    refine ⟨vx + vy, fun i ↦ by simp [hxv i, hyv i], ?_, fun j hj ↦ ?_⟩
    · simp [Finset.sum_add_distrib, hxsum, hysum]
    · simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib, hxmod j hj,
        hymod j hj, add_zero]
  smul_mem' := by
    rintro c x ⟨v, hxv, hvsum, hxmod⟩
    refine ⟨c • v, fun i ↦ by simp [hxv i, zsmul_eq_mul], ?_, fun j hj ↦ ?_⟩
    · calc ∑ i : Fin q, (c • v) i
        _ = ∑ i : Fin q, c * v i := Finset.sum_congr rfl fun i _ ↦ rfl
        _ = c * ∑ i : Fin q, v i := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hvsum, mul_zero]
    · calc ∑ i : Fin q, (((i.val + 1 : ℕ) : ZMod q) ^ j.val) * ((c • v) i : ZMod q)
        _ = ∑ i : Fin q, (c : ZMod q) * ((((i.val +
          1 : ℕ) : ZMod q) ^ j.val) * (v i : ZMod q)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
          ring
        _ = (c : ZMod q) * ∑ i : Fin q, (((i.val + 1 : ℕ) : ZMod q) ^ j.val) * (v i : ZMod q) :=
          (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hxmod j hj, mul_zero]

/-- Definitional characterization of membership in `PaperLib.ReedSolomonLattice.craigLattice`. -/
theorem mem_craigLattice_iff {q m : ℕ} {x : Fin q → ℝ} :
    x ∈ craigLattice q m ↔ ∃ v : Fin q → ℤ, (∀ i, x i = (v i : ℝ)) ∧
      (∑ i : Fin q, v i = 0) ∧
      ∀ j : Fin m, 1 ≤ j.val →
        ∑ i : Fin q, (((i.val + 1 : ℕ) : ZMod q) ^ j.val) * (v i : ZMod q) = 0 :=
  Iff.rfl

/-- Bridge characterizing membership in `PaperLib.ReedSolomonLattice.craigLattice` via integer
congruences modulo `q`. -/
theorem mem_craigLattice_iff_modEq {q m : ℕ} {x : Fin q → ℝ} :
    x ∈ craigLattice q m ↔ ∃ v : Fin q → ℤ, (∀ i, x i = (v i : ℝ)) ∧
      (∑ i : Fin q, v i = 0) ∧
      ∀ j : Fin m, 1 ≤ j.val →
        (∑ i : Fin q, (((i.val + 1 : ℕ) : ℤ) ^ j.val) * v i) ≡ 0 [ZMOD q] := by
  rw [mem_craigLattice_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun j _ ↦ ?_
  rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

/-- The Craig lattice is the intersection of the Reed–Solomon lattice with the zero-sum
hyperplane `PaperLib.ReedSolomonLattice.sumZero q`. -/
theorem craigLattice_eq_rsLattice_inf_sumZero (q m : ℕ) :
    craigLattice q m = rsLattice q m ⊓ sumZero q := by
  ext x
  simp only [Submodule.mem_inf, mem_craigLattice_iff, mem_rsLattice_iff, mem_sumZero_iff]
  constructor
  · rintro ⟨v, hxv, hvsum, hvmod⟩
    refine ⟨⟨v, hxv, fun j ↦ ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos j.val with hj0 | hj1
      · simp only [hj0, pow_zero, one_mul, ← Int.cast_sum, hvsum, Int.cast_zero]
      · exact hvmod j hj1
    · calc ∑ i : Fin q, x i
        _ = ∑ i : Fin q, (v i : ℝ) := Finset.sum_congr rfl fun i _ ↦ hxv i
        _ = ((∑ i : Fin q, v i : ℤ) : ℝ) := (Int.cast_sum _ _).symm
        _ = 0 := by rw [hvsum, Int.cast_zero]
  · rintro ⟨⟨v, hxv, hvmod⟩, hxsum⟩
    refine ⟨v, hxv, ?_, fun j _ ↦ hvmod j⟩
    have hcast : ((∑ i : Fin q, v i : ℤ) : ℝ) = 0 := by
      rw [Int.cast_sum]
      calc ∑ i : Fin q, (v i : ℝ)
        _ = ∑ i : Fin q, x i := Finset.sum_congr rfl fun i _ ↦ (hxv i).symm
        _ = 0 := hxsum
    exact Int.cast_injective (hcast.trans Int.cast_zero.symm)

/-- Every Craig lattice is contained in the corresponding Reed–Solomon lattice. -/
theorem craigLattice_le_rsLattice (q m : ℕ) : craigLattice q m ≤ rsLattice q m := by
  rw [craigLattice_eq_rsLattice_inf_sumZero]
  exact inf_le_left

/-- Every vector in `PaperLib.ReedSolomonLattice.craigLattice q m` has coordinate sum zero. -/
theorem sum_eq_zero_of_mem_craigLattice {q m : ℕ} {x : Fin q → ℝ} (hx : x ∈ craigLattice q m) :
    ∑ i : Fin q, x i = 0 := by
  rw [craigLattice_eq_rsLattice_inf_sumZero] at hx
  exact hx.2

end LatticeDefinitions

/-! ### Prefix Binary Vectors and Reed–Solomon Binary Cosets -/

section BinaryCosets

/-- The prefix binary vector $(1, \dots, 1, 0, \dots, 0) \in \{0, 1\}^q$ having `1` in coordinates
`i < h` and `0` elsewhere. When `h ≤ q`, its Hamming weight is `h`. -/
@[expose]
def prefixBinaryVec (q h : ℕ) : Fin q → ℝ :=
  fun i ↦ if i.val < h then 1 else 0

/-- Definitional expansion of `PaperLib.ReedSolomonLattice.prefixBinaryVec`. -/
theorem prefixBinaryVec_def (q h : ℕ) :
    prefixBinaryVec q h = fun i ↦ if i.val < h then 1 else 0 := by
  rfl

/-- Coordinatewise evaluation of `PaperLib.ReedSolomonLattice.prefixBinaryVec`. -/
@[simp]
theorem prefixBinaryVec_apply (q h : ℕ) (i : Fin q) :
    prefixBinaryVec q h i = if i.val < h then 1 else 0 := by
  rfl

/-- Every coordinate of `PaperLib.ReedSolomonLattice.prefixBinaryVec` is `0` or `1`. -/
theorem prefixBinaryVec_zero_or_one (q h : ℕ) (i : Fin q) :
    prefixBinaryVec q h i = 0 ∨ prefixBinaryVec q h i = 1 := by
  by_cases hi : i.val < h <;> simp [prefixBinaryVec_apply, hi]

/-- When `h ≤ q`, the coordinate sum of `PaperLib.ReedSolomonLattice.prefixBinaryVec q h`
equals `h`. -/
theorem sum_prefixBinaryVec {q h : ℕ} (hq : h ≤ q) :
    ∑ i : Fin q, prefixBinaryVec q h i = (h : ℝ) := by
  have hcard : (Finset.univ.filter (fun i : Fin q ↦ i.val < h)).card = h := by
    have hbij : Finset.image Fin.val (Finset.univ.filter (fun i : Fin q ↦ i.val < h)) =
        Finset.range h := by
      ext n
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hn; exact ⟨⟨n, lt_of_lt_of_le hn hq⟩, hn, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
  calc ∑ i : Fin q, prefixBinaryVec q h i
    _ = ∑ i : Fin q, (if i.val < h then (1 : ℝ) else 0) := rfl
    _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin q ↦ i.val < h), (1 : ℝ) := by
      rw [← Finset.sum_filter]
    _ = ((Finset.univ.filter (fun i : Fin q ↦ i.val < h)).card : ℝ) := by
      simp
    _ = (h : ℝ) := by rw [hcard]

/-- The set $S_2(\vec{y}, h) = \{x \in (\Lambda_{q, k} + \vec{y}) \cap \{0, 1\}^q : \|x\|_1 = h\}$
of weight-`h` binary vectors in the coset $\Lambda_{q, k} + \vec{y}$ of the prefix binary target
vector $\vec{y} = \mathrm{prefixBinaryVec}(q, h)$. -/
def rsBinaryCoset (q k h : ℕ) : Set (Fin q → ℝ) :=
  {x : Fin q → ℝ | x - prefixBinaryVec q h ∈ rsLattice q k ∧
    (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i : Fin q, x i = (h : ℝ)}

/-- Definitional characterization of membership in `PaperLib.ReedSolomonLattice.rsBinaryCoset`. -/
theorem mem_rsBinaryCoset_iff {q k h : ℕ} {x : Fin q → ℝ} :
    x ∈ rsBinaryCoset q k h ↔ x - prefixBinaryVec q h ∈ rsLattice q k ∧
      (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i : Fin q, x i = (h : ℝ) :=
  Iff.rfl

/-- Every `PaperLib.ReedSolomonLattice.rsBinaryCoset q k h` is finite, as a subset of `{0, 1}^q`. -/
theorem rsBinaryCoset_finite (q k h : ℕ) : (rsBinaryCoset q k h).Finite := by
  have hsub : rsBinaryCoset q k h ⊆ Set.pi Set.univ fun _ : Fin q ↦ ({0, 1} : Set ℝ) := by
    intro x hx i _
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hx.2.1 i
  refine Set.Finite.subset ?_ hsub
  exact Set.Finite.pi fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0

/-- For `h ≤ q`, the target vector `PaperLib.ReedSolomonLattice.prefixBinaryVec q h` itself
belongs to `PaperLib.ReedSolomonLattice.rsBinaryCoset q k h`. -/
theorem prefixBinaryVec_mem_rsBinaryCoset {q k h : ℕ} (hq : h ≤ q) :
    prefixBinaryVec q h ∈ rsBinaryCoset q k h := by
  refine ⟨?_, prefixBinaryVec_zero_or_one q h, sum_prefixBinaryVec hq⟩
  rw [sub_self]
  exact (rsLattice q k).zero_mem

/-- For `h ≤ q`, `PaperLib.ReedSolomonLattice.rsBinaryCoset q k h` has cardinality at least `1`. -/
theorem one_le_ncard_rsBinaryCoset {q k h : ℕ} (hq : h ≤ q) :
    1 ≤ (rsBinaryCoset q k h).ncard := by
  have hpos : 0 < (rsBinaryCoset q k h).ncard :=
    (Set.ncard_pos (rsBinaryCoset_finite q k h)).mpr ⟨prefixBinaryVec q h,
      prefixBinaryVec_mem_rsBinaryCoset hq⟩
  omega

/-- Differences `x - prefixBinaryVec q h` for `x ∈ rsBinaryCoset q k h` (when `h ≤ q`) have sum
zero and therefore lie in the Craig lattice `PaperLib.ReedSolomonLattice.craigLattice q k`. -/
theorem sub_prefixBinaryVec_mem_craigLattice_of_mem_rsBinaryCoset {q k h : ℕ} (hq : h ≤ q)
    {x : Fin q → ℝ} (hx : x ∈ rsBinaryCoset q k h) :
    x - prefixBinaryVec q h ∈ craigLattice q k := by
  rw [craigLattice_eq_rsLattice_inf_sumZero, Submodule.mem_inf, mem_sumZero_iff]
  refine ⟨hx.1, ?_⟩
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, hx.2.2, sum_prefixBinaryVec hq, sub_self]

/-- At `k = 1`, the single congruence $j = 0$ is automatic from fixed Hamming weight `h`, so
`PaperLib.ReedSolomonLattice.rsBinaryCoset q 1 h` has exact cardinality $\binom{q}{h}$. -/
theorem ncard_rsBinaryCoset_one (q h : ℕ) :
    (rsBinaryCoset q 1 h).ncard = Nat.choose q h := by
  classical
  by_cases hq : h ≤ q
  · let f : Finset (Fin q) → Fin q → ℝ := fun s i ↦ if i ∈ s then 1 else 0
    have hf_inj : Function.Injective f := by
      intro s t hst
      ext i
      have hi := congrFun hst i
      by_cases his : i ∈ s <;> by_cases hit : i ∈ t <;> simp [f, his, hit] at hi ⊢
    have himg : f '' ((Finset.univ : Finset (Fin q)).powersetCard h : Set (Finset (Fin q))) =
        rsBinaryCoset q 1 h := by
      ext x
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, mem_rsBinaryCoset_iff]
      constructor
      · rintro ⟨s, hscard, rfl⟩
        have hsum_f : ∑ i : Fin q, f s i = (h : ℝ) := by
          simp only [f, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one, hscard]
        refine ⟨?_, fun i ↦ by by_cases hi : i ∈ s <;> simp [f, hi], hsum_f⟩
        let v : Fin q → ℤ := fun i ↦ (if i ∈ s then 1 else 0) - (if i.val < h then 1 else 0)
        have hsub : f s - prefixBinaryVec q h = fun i ↦ (v i : ℝ) := by
          ext i
          simp only [Pi.sub_apply, f, prefixBinaryVec_apply, v, Int.cast_sub]
          by_cases hi : i ∈ s <;> by_cases hih : i.val < h <;> simp [hi, hih]
        rw [hsub, intCast_mem_rsLattice_iff]
        intro j
        have hj0 : j.val = 0 := Nat.lt_one_iff.mp j.isLt
        simp only [hj0, pow_zero, one_mul]
        have hv_sum : ∑ i : Fin q, v i = 0 := by
          have hreal : ((∑ i : Fin q, v i : ℤ) : ℝ) = 0 := by
            rw [Int.cast_sum]
            calc ∑ i : Fin q, (v i : ℝ)
              _ = ∑ i : Fin q, (f s i - prefixBinaryVec q h i) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have := congrFun hsub i
                simpa using this.symm
              _ = ∑ i : Fin q, f s i - ∑ i : Fin q, prefixBinaryVec q h i :=
                Finset.sum_sub_distrib _ _
              _ = (h : ℝ) - (h : ℝ) := by rw [hsum_f, sum_prefixBinaryVec hq]
              _ = 0 := sub_self _
          exact Int.cast_injective (hreal.trans Int.cast_zero.symm)
        rw [← Int.cast_sum, hv_sum, Int.cast_zero]
      · rintro ⟨_, hx01, hxsum⟩
        let s : Finset (Fin q) := Finset.univ.filter fun i ↦ x i = 1
        refine ⟨s, ?_, ?_⟩
        · have hsum_s : (s.card : ℝ) = (h : ℝ) := by
            calc (s.card : ℝ)
              _ = ∑ _i ∈ s, (1 : ℝ) := by simp
              _ = ∑ i : Fin q, (if x i = 1 then (1 : ℝ) else 0) := by
                rw [Finset.sum_filter]
              _ = ∑ i : Fin q, x i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rcases hx01 i with hi | hi <;> simp [hi]
              _ = (h : ℝ) := hxsum
          exact Nat.cast_injective hsum_s
        · ext i
          rcases hx01 i with hi | hi <;> simp [f, s, hi]
    rw [← himg, Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · have hlt : q < h := Nat.lt_of_not_ge hq
    have hempty : rsBinaryCoset q 1 h = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false, mem_rsBinaryCoset_iff, not_and]
      intro _ hx01 hxsum
      have hle : ∑ i : Fin q, x i ≤ (q : ℝ) := by
        calc ∑ i : Fin q, x i
          _ ≤ ∑ _i : Fin q, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rcases hx01 i with hi | hi <;> simp [hi]
          _ = (q : ℝ) := by simp
      have hltR : (q : ℝ) < (h : ℝ) := Nat.cast_lt.mpr hlt
      linarith
    rw [hempty, Set.ncard_empty, Nat.choose_eq_zero_of_lt hlt]

end BinaryCosets

/-! ### Topological Discreteness and Exact Integer Ranks -/

section DiscretenessAndRank

private lemma rsLattice_le_zspan (q m : ℕ) :
    rsLattice q m ≤ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin q))) := by
  intro x hx
  rcases mem_rsLattice_iff.mp hx with ⟨v, hxv, _⟩
  rw [(Pi.basisFun ℝ (Fin q)).mem_span_iff_repr_mem ℤ x]
  intro i
  simp only [Pi.basisFun_repr, eq_intCast, Set.mem_range]
  exact ⟨v i, (hxv i).symm⟩

/-- Every Reed–Solomon lattice `PaperLib.ReedSolomonLattice.rsLattice q m` is discrete in
`Fin q → ℝ`. -/
instance discreteTopology_rsLattice (q m : ℕ) : DiscreteTopology (rsLattice q m) := by
  have hle := rsLattice_le_zspan q m
  let ι : rsLattice q m → Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin q))) :=
    Submodule.inclusion hle
  have hcont : Continuous ι := continuous_subtypeVal.subtype_mk _
  have hinj : Function.Injective ι := Submodule.inclusion_injective hle
  have : DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin q)))) :=
    ZSpan.discreteTopology_pi_basisFun
  exact DiscreteTopology.of_continuous_injective hcont hinj

/-- Every Craig lattice `PaperLib.ReedSolomonLattice.craigLattice q m` is discrete in
`Fin q → ℝ`. -/
instance discreteTopology_craigLattice (q m : ℕ) : DiscreteTopology (craigLattice q m) := by
  have hle := craigLattice_le_rsLattice q m
  let ι : craigLattice q m → rsLattice q m := Submodule.inclusion hle
  have hcont : Continuous ι := continuous_subtypeVal.subtype_mk _
  have hinj : Function.Injective ι := Submodule.inclusion_injective hle
  exact DiscreteTopology.of_continuous_injective hcont hinj

private lemma isZLattice_rsLattice (q m : ℕ) : IsZLattice ℝ (rsLattice q m) := by
  refine ⟨?_⟩
  rw [eq_top_iff]
  intro x _
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0]
    exact Submodule.zero_mem _
  · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hx_sum : x = ∑ i : Fin q, x i • Pi.basisFun ℝ (Fin q) i := by
      ext j
      simp [Pi.basisFun_apply, Pi.single_apply]
    rw [hx_sum]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    let e : Fin q → ℤ := fun j ↦ if j = i then 1 else 0
    have hmem : (q : ℤ) • (fun j ↦ (e j : ℝ)) ∈ rsLattice q m := q_smul_mem_rsLattice q m e
    have hvec : Pi.basisFun ℝ (Fin q) i = (q : ℝ)⁻¹ • ((q : ℤ) • (fun j ↦ (e j : ℝ))) := by
      ext j
      simp only [Pi.basisFun_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, e]
      by_cases hj : j = i
      · subst hj; simp [hqR]
      · simp [hj]
    rw [hvec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

/-- Every Reed–Solomon lattice `PaperLib.ReedSolomonLattice.rsLattice q m` has integer rank `q`. -/
theorem finrank_rsLattice (q m : ℕ) : Module.finrank ℤ (rsLattice q m) = q := by
  have : IsZLattice ℝ (rsLattice q m) := isZLattice_rsLattice q m
  rw [ZLattice.rank ℝ (rsLattice q m), Module.finrank_fin_fun]

private noncomputable def sumCoordLinearMap (q : ℕ) : (Fin q → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i : Fin q, LinearMap.proj i

private lemma sumCoordLinearMap_apply {q : ℕ} (x : Fin q → ℝ) :
    sumCoordLinearMap q x = ∑ i : Fin q, x i := by
  simp [sumCoordLinearMap]

private lemma span_craigLattice_eq_ker (q m : ℕ) :
    Submodule.span ℝ (craigLattice q m : Set (Fin q → ℝ)) =
      LinearMap.ker (sumCoordLinearMap q) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker, sumCoordLinearMap_apply]
    exact sum_eq_zero_of_mem_craigLattice hx
  · intro x hx
    rw [LinearMap.mem_ker, sumCoordLinearMap_apply] at hx
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0]
      exact Submodule.zero_mem _
    · have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      let i0 : Fin q := ⟨0, hq⟩
      let u : Fin q → Fin q → ℝ := fun i ↦ Pi.single i (1 : ℝ) - Pi.single i0 (1 : ℝ)
      have hx_eq : x = ∑ i : Fin q, x i • u i := by
        calc x
          _ = ∑ i : Fin q, x i • Pi.single i (1 : ℝ) := by
            ext j
            simp [Pi.single_apply]
          _ = ∑ i : Fin q, x i • Pi.single i (1 : ℝ) -
              (∑ i : Fin q, x i) • Pi.single i0 (1 : ℝ) := by
            rw [hx, zero_smul, sub_zero]
          _ = ∑ i : Fin q, (x i • Pi.single i (1 : ℝ) - x i • Pi.single i0 (1 : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_smul]
          _ = ∑ i : Fin q, x i • u i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [u, smul_sub]
      rw [hx_eq]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      let w : Fin q → ℤ := fun j ↦
        (q : ℤ) * ((if j = i then 1 else 0) - (if j = i0 then 1 else 0))
      have hw_mem : (fun j ↦ (w j : ℝ)) ∈ craigLattice q m := by
        rw [mem_craigLattice_iff]
        refine ⟨w, fun _ ↦ rfl, ?_, fun j _ ↦ ?_⟩
        · calc ∑ k : Fin q, w k
            _ = (q : ℤ) * ∑ k : Fin q, ((if k = i then (1 : ℤ) else 0) -
                (if k = i0 then (1 : ℤ) else 0)) := by
              rw [Finset.mul_sum]
            _ = (q : ℤ) * (1 - 1) := by
              simp [Finset.sum_sub_distrib]
            _ = 0 := by ring
        · calc ∑ k : Fin q, (((k.val + 1 : ℕ) : ZMod q) ^ j.val) * (w k : ZMod q)
            _ = ∑ k : Fin q, 0 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [w]
            _ = 0 := by simp
      have hu_eq : u i = (q : ℝ)⁻¹ • (fun j ↦ (w j : ℝ)) := by
        ext j
        simp only [u, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
        by_cases hji : j = i <;> by_cases hji0 : j = i0 <;> simp [hji, hji0, hqR]
      rw [hu_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hw_mem)

/-- Every Craig lattice `PaperLib.ReedSolomonLattice.craigLattice q m` has integer rank `q - 1`. -/
theorem finrank_craigLattice (q m : ℕ) : Module.finrank ℤ (craigLattice q m) = q - 1 := by
  have hrank := (TauCeti.discreteTopology_iff_finrank_eq_finrank_span
    (L := craigLattice q m)).mp inferInstance
  rw [hrank, span_craigLattice_eq_ker]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have hker : LinearMap.ker (sumCoordLinearMap 0) = ⊥ := Subsingleton.elim _ _
    rw [hker, finrank_bot]
  · have hsurj : LinearMap.range (sumCoordLinearMap q) = ⊤ := by
      rw [eq_top_iff]
      intro r _
      refine ⟨r • Pi.single ⟨0, hq⟩ (1 : ℝ), ?_⟩
      simp [sumCoordLinearMap_apply, Pi.single_apply]
    have hrn := LinearMap.finrank_range_add_finrank_ker (sumCoordLinearMap q)
    rw [hsurj, finrank_top, Module.finrank_fin_fun] at hrn
    have : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    omega

end DiscretenessAndRank

/-! ### Minimum Distance Lower Bounds and Sharpness -/

section MinimumDistance

/-- For any prime `q`, any `m` with `1 ≤ m` and `2 * m ≤ q`, and any nonzero vector `x` in the
Reed–Solomon lattice `PaperLib.ReedSolomonLattice.rsLattice q m`, the $\ell_1$-norm satisfies
`2 * m ≤ ∑ i, |x i|`.

Proved by decomposing `x` into positive and negative coordinate multisets over `ZMod q`, using
Newton's identities (`Multiset.mul_esymm_eq_sum`), Vieta's formula
(`Multiset.prod_X_sub_X_eq_sum_esymm`), and `Polynomial.roots_multiset_prod_X_sub_C`.
-/
theorem sum_abs_ge_two_mul_of_mem_rsLattice {q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m)
    (hmq : 2 * m ≤ q) {x : Fin q → ℝ} (hx : x ∈ rsLattice q m) (hx0 : x ≠ 0) :
    2 * (m : ℝ) ≤ ∑ i : Fin q, |x i| := by
  rcases mem_rsLattice_iff.mp hx with ⟨v, hxv, hvmod⟩
  have hv0 : v ≠ 0 := by
    intro hvz
    apply hx0
    ext i
    simp [hxv i, hvz]
  have hsum_eq : ∑ i : Fin q, |x i| = ((∑ i : Fin q, (v i).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hxv i, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hsum_eq]
  norm_cast
  by_contra! hlt
  have : Fact q.Prime := ⟨hq⟩
  let f : Fin q → ZMod q := fun i ↦ ((i.val + 1 : ℕ) : ZMod q)
  have hf_inj : Function.Injective f := by
    intro i i' hii'
    have h1 : (i.val : ZMod q) + 1 = (i'.val : ZMod q) + 1 := by simpa [f] using hii'
    have h2 : (i.val : ZMod q) = (i'.val : ZMod q) := add_right_cancel h1
    have h3 := congrArg ZMod.val h2
    rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt i'.isLt] at h3
    exact Fin.ext h3
  let P₀ : Multiset (Fin q) := ∑ i : Fin q, Multiset.replicate (v i).toNat i
  let N₀ : Multiset (Fin q) := ∑ i : Fin q, Multiset.replicate (-v i).toNat i
  let P : Multiset (ZMod q) := P₀.map f
  let N : Multiset (ZMod q) := N₀.map f
  have hPcard : P.card = ∑ i : Fin q, (v i).toNat := by
    simp [P, P₀, Multiset.card_map]
  have hNcard : N.card = ∑ i : Fin q, (-v i).toNat := by
    simp [N, N₀, Multiset.card_map]
  have hcard_add : P.card + N.card = ∑ i : Fin q, (v i).natAbs := by
    rw [hPcard, hNcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    omega
  have hP_lt_q : P.card < q := by omega
  have hN_lt_q : N.card < q := by omega
  have h_psum : ∀ j : ℕ, j < m → (P.map (· ^ j)).sum = (N.map (· ^ j)).sum := by
    intro j hj
    have hmap_sum : ∀ (c : Fin q → ℕ),
        ((Multiset.map f (∑ i : Fin q, Multiset.replicate (c i) i)).map (· ^ j)).sum =
          ∑ i : Fin q, (c i : ZMod q) * (f i) ^ j := by
      intro c
      rw [Multiset.map_map]
      induction (Finset.univ : Finset (Fin q)) using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Multiset.map_add, Multiset.sum_add, ih,
          Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, Finset.sum_insert has]
        rfl
    have hP_eval : (P.map (· ^ j)).sum = ∑ i : Fin q, ((v i).toNat : ZMod q) * (f i) ^ j :=
      hmap_sum (fun i ↦ (v i).toNat)
    have hN_eval : (N.map (· ^ j)).sum = ∑ i : Fin q, ((-v i).toNat : ZMod q) * (f i) ^ j :=
      hmap_sum (fun i ↦ (-v i).toNat)
    rw [← sub_eq_zero, hP_eval, hN_eval, ← Finset.sum_sub_distrib]
    have hdiff : ∑ i : Fin q, (((v i).toNat : ZMod q) * (f i) ^ j -
        ((-v i).toNat : ZMod q) * (f i) ^ j) =
        ∑ i : Fin q, (f i) ^ j * (v i : ZMod q) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hvi : ((v i).toNat : ℤ) - ((-v i).toNat : ℤ) = v i := by omega
      have hvi' : ((v i).toNat : ZMod q) - ((-v i).toNat : ZMod q) = (v i : ZMod q) := by
        calc ((v i).toNat : ZMod q) - ((-v i).toNat : ZMod q)
          _ = (((((v i).toNat : ℤ) - ((-v i).toNat : ℤ)) : ℤ) : ZMod q) := by
            push_cast; rfl
          _ = (v i : ZMod q) := by rw [hvi]
      rw [← sub_mul, hvi', mul_comm]
    rw [hdiff]
    exact hvmod ⟨j, hj⟩
  have hcard_eq : P.card = N.card := by
    have h0 := h_psum 0 hm
    have hP0 : (P.map (· ^ 0)).sum = (P.card : ZMod q) := by
      simp [pow_zero]
    have hN0 : (N.map (· ^ 0)).sum = (N.card : ZMod q) := by
      simp [pow_zero]
    rw [hP0, hN0] at h0
    have hval := congrArg ZMod.val h0
    rwa [ZMod.val_natCast_of_lt hP_lt_q, ZMod.val_natCast_of_lt hN_lt_q] at hval
  have hesymm : ∀ k : ℕ, P.esymm k = N.esymm k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases lt_or_ge P.card k with hk_gt | hk_le
      · have hN_gt : N.card < k := by rw [← hcard_eq]; exact hk_gt
        rw [Multiset.esymm_of_card_lt hk_gt, Multiset.esymm_of_card_lt hN_gt]
      · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp
        · have hk_lt_q : k < q := by omega
          have hk_ne : (k : ZMod q) ≠ 0 := by
            intro hkz
            rw [ZMod.natCast_eq_zero_iff] at hkz
            exact absurd (Nat.le_of_dvd hk_pos hkz) (not_le.mpr hk_lt_q)
          have hmul : (k : ZMod q) * P.esymm k = (k : ZMod q) * N.esymm k := by
            rw [Multiset.mul_esymm_eq_sum P k, Multiset.mul_esymm_eq_sum N k]
            congr 1
            refine Finset.sum_congr rfl fun a ha ↦ ?_
            rw [Finset.mem_filter, Finset.mem_antidiagonal] at ha
            have ha1 : P.esymm a.1 = N.esymm a.1 := ih a.1 ha.2
            have ha2 : (P.map (· ^ a.2)).sum = (N.map (· ^ a.2)).sum :=
              h_psum a.2 (by omega)
            rw [ha1, ha2]
          exact mul_left_cancel₀ hk_ne hmul
  have hpoly : (P.map fun t ↦ Polynomial.X - Polynomial.C t).prod =
      (N.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm P, Multiset.prod_X_sub_X_eq_sum_esymm N, hcard_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hesymm j]
  have hPN : P = N := by
    have hroots := congrArg Polynomial.roots hpoly
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hroots
  have hP₀N₀ : P₀ = N₀ := Multiset.map_injective hf_inj hPN
  apply hv0
  ext i
  have hcnt := congrArg (Multiset.count i) hP₀N₀
  have hcntP : Multiset.count i P₀ = (v i).toNat := by
    simp [P₀, Multiset.count_sum', Multiset.count_replicate]
  have hcntN : Multiset.count i N₀ = (-v i).toNat := by
    simp [N₀, Multiset.count_sum', Multiset.count_replicate]
  rw [hcntP, hcntN] at hcnt
  dsimp only [Pi.zero_apply]
  omega

/-- For any prime `q`, `1 ≤ m` with `2 * m ≤ q`, any `1 ≤ p`, and any nonzero vector `x` in
`PaperLib.ReedSolomonLattice.rsLattice q m`, the `p`-th power sum satisfies
`2 * m ≤ ∑ i, |x i| ^ p`. -/
theorem sum_abs_rpow_ge_two_mul_of_mem_rsLattice {q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m)
    (hmq : 2 * m ≤ q) {p : ℝ} (hp : 1 ≤ p) {x : Fin q → ℝ} (hx : x ∈ rsLattice q m)
    (hx0 : x ≠ 0) :
    2 * (m : ℝ) ≤ ∑ i : Fin q, |x i| ^ p := by
  rcases mem_rsLattice_iff.mp hx with ⟨v, hxv, _⟩
  have h1 := sum_abs_ge_two_mul_of_mem_rsLattice hq hm hmq hx hx0
  refine h1.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rcases eq_or_ne (v i) 0 with hvi | hvi
  · have hxi : |x i| = 0 := by simp [hxv i, hvi]
    rw [hxi, Real.zero_rpow (by linarith)]
  · have hxi_ge : (1 : ℝ) ≤ |x i| := by
      have hnat : (1 : ℕ) ≤ (v i).natAbs := Int.natAbs_pos.mpr hvi
      have hcast : (1 : ℝ) ≤ ((v i).natAbs : ℝ) := by exact_mod_cast hnat
      rwa [hxv i, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    calc |x i|
      _ = |x i| ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ |x i| ^ p := Real.rpow_le_rpow_of_exponent_le hxi_ge hp

/-- For any prime `q`, `1 ≤ m` with `2 * m ≤ q`, any `1 ≤ p`, and any nonzero vector `x` in
`PaperLib.ReedSolomonLattice.rsLattice q m`, the $\ell_p$-norm satisfies
`(2 * m) ^ (1 / p) ≤ (∑ i, |x i| ^ p) ^ (1 / p)`. -/
theorem rpow_sum_abs_rpow_ge_of_mem_rsLattice {q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m)
    (hmq : 2 * m ≤ q) {p : ℝ} (hp : 1 ≤ p) {x : Fin q → ℝ} (hx : x ∈ rsLattice q m)
    (hx0 : x ≠ 0) :
    (2 * (m : ℝ)) ^ (1 / p) ≤ (∑ i : Fin q, |x i| ^ p) ^ (1 / p) := by
  refine Real.rpow_le_rpow (by positivity)
    (sum_abs_rpow_ge_two_mul_of_mem_rsLattice hq hm hmq hp hx hx0) (by positivity)

/-- Euclidean ($\ell_2$) minimum distance lower bound for
`PaperLib.ReedSolomonLattice.rsLattice q m`: `√(2 * m) ≤ √(∑ i, x i ^ 2)`. -/
theorem sqrt_sum_sq_ge_of_mem_rsLattice {q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m)
    (hmq : 2 * m ≤ q) {x : Fin q → ℝ} (hx : x ∈ rsLattice q m) (hx0 : x ≠ 0) :
    Real.sqrt (2 * (m : ℝ)) ≤ Real.sqrt (∑ i : Fin q, x i ^ 2) := by
  have h2 := sum_abs_rpow_ge_two_mul_of_mem_rsLattice hq hm hmq (p := 2) (by norm_num) hx hx0
  have hsq : ∑ i : Fin q, |x i| ^ (2 : ℝ) = ∑ i : Fin q, x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_two, sq_abs]
  rw [hsq] at h2
  exact Real.sqrt_le_sqrt h2

/-- $\ell_1$ minimum distance lower bound for `PaperLib.ReedSolomonLattice.craigLattice q m`. -/
theorem sum_abs_ge_two_mul_of_mem_craigLattice {q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m)
    (hmq : 2 * m ≤ q) {x : Fin q → ℝ} (hx : x ∈ craigLattice q m) (hx0 : x ≠ 0) :
    2 * (m : ℝ) ≤ ∑ i : Fin q, |x i| :=
  sum_abs_ge_two_mul_of_mem_rsLattice hq hm hmq (craigLattice_le_rsLattice q m hx) hx0

/-- $p$-th power sum lower bound for `PaperLib.ReedSolomonLattice.craigLattice q m` with `1 ≤ p`. -/
theorem sum_abs_rpow_ge_two_mul_of_mem_craigLattice {q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m)
    (hmq : 2 * m ≤ q) {p : ℝ} (hp : 1 ≤ p) {x : Fin q → ℝ} (hx : x ∈ craigLattice q m)
    (hx0 : x ≠ 0) :
    2 * (m : ℝ) ≤ ∑ i : Fin q, |x i| ^ p :=
  sum_abs_rpow_ge_two_mul_of_mem_rsLattice hq hm hmq hp (craigLattice_le_rsLattice q m hx) hx0

/-- $\ell_p$ minimum distance lower bound for `PaperLib.ReedSolomonLattice.craigLattice q m` with
`1 ≤ p`. -/
theorem rpow_sum_abs_rpow_ge_of_mem_craigLattice {q m : ℕ} (hq : q.Prime) (hm : 1 ≤ m)
    (hmq : 2 * m ≤ q) {p : ℝ} (hp : 1 ≤ p) {x : Fin q → ℝ} (hx : x ∈ craigLattice q m)
    (hx0 : x ≠ 0) :
    (2 * (m : ℝ)) ^ (1 / p) ≤ (∑ i : Fin q, |x i| ^ p) ^ (1 / p) :=
  rpow_sum_abs_rpow_ge_of_mem_rsLattice hq hm hmq hp (craigLattice_le_rsLattice q m hx) hx0

/-- Sharpness of `2 * m ≤ q`: for the prime `q = 3` and `m = 2` (so `2 * m = 4 > 3`), the
all-ones vector belongs to `PaperLib.ReedSolomonLattice.rsLattice 3 2` and is nonzero, yet has
$\ell_1$-norm `3 < 4`. -/
theorem rsLattice_sharpness_two_mul_gt :
    let x : Fin 3 → ℝ := fun _ ↦ 1
    x ∈ rsLattice 3 2 ∧ x ≠ 0 ∧ ∑ i : Fin 3, |x i| < 2 * (2 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hx : (fun _ : Fin 3 ↦ (1 : ℝ)) = fun i ↦ (((fun _ : Fin 3 ↦ (1 : ℤ)) i) : ℝ) := by
      ext i; simp
    rw [hx, intCast_mem_rsLattice_iff]
    intro j
    fin_cases j <;> decide
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · norm_num

/-- Sharpness of `q.Prime` for `PaperLib.ReedSolomonLattice.craigLattice`: for the composite
modulus `q = 6` and `m = 3` (so `1 ≤ m` and `2 * m = 6 ≤ q`), the vector `(2, 0, 0, -2, 0, 0)`
belongs to `PaperLib.ReedSolomonLattice.craigLattice 6 3` and is nonzero, yet has $\ell_1$-norm
`4 < 6`. -/
theorem craigLattice_sharpness_not_prime :
    let v : Fin 6 → ℤ := ![2, 0, 0, -2, 0, 0]
    let x : Fin 6 → ℝ := fun i ↦ (v i : ℝ)
    x ∈ craigLattice 6 3 ∧ x ≠ 0 ∧ ∑ i : Fin 6, |x i| < 2 * (3 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_craigLattice_iff]
    refine ⟨![2, 0, 0, -2, 0, 0], fun _ ↦ rfl, by decide, fun j _ ↦ ?_⟩
    fin_cases j <;> decide
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · norm_num [Fin.sum_univ_six]

/-- Sharpness of `q.Prime` for `PaperLib.ReedSolomonLattice.rsLattice`: the same composite
witness at `q = 6`, `m = 3` lies in `PaperLib.ReedSolomonLattice.rsLattice 6 3` with
$\ell_1$-norm `4 < 6`. -/
theorem rsLattice_sharpness_not_prime :
    let v : Fin 6 → ℤ := ![2, 0, 0, -2, 0, 0]
    let x : Fin 6 → ℝ := fun i ↦ (v i : ℝ)
    x ∈ rsLattice 6 3 ∧ x ≠ 0 ∧ ∑ i : Fin 6, |x i| < 2 * (3 : ℝ) := by
  obtain ⟨hc, hx0, hlt⟩ := craigLattice_sharpness_not_prime
  exact ⟨craigLattice_le_rsLattice 6 3 hc, hx0, hlt⟩

end MinimumDistance

end PaperLib.ReedSolomonLattice
