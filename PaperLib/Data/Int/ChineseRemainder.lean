module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Data.Int.ChineseRemainder

/-!
# Generalized Finite-Family Chinese Remainder Theorem

Extends `TauCeti.Data.Int.ChineseRemainder` (the two-modulus Bézout compatibility criterion) to
arbitrary finite families of possibly non-coprime moduli:

1. `Nat.gcd_lcm_right` and `Nat.gcd_finset_lcm`: distributivity of `Nat.gcd` over `Nat.lcm` and
   `Finset.lcm`;
2. `Int.exists_forall_modEq_iff_pairwise_modEq_gcd`: an arbitrary finite system of integer
   congruences `x ≡ v i [ZMOD (m i : ℤ)]` (`i ∈ s`) is simultaneously solvable if and only if
   `v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]` for all `i ≠ j` in `s`;
3. `Int.existsUnique_modEq_lt_lcm_iff` and `Int.chineseRemainderFinset`: when every modulus in `s`
   is positive, pairwise compatibility is equivalent to the existence of a unique canonical solution
   in `[0, s.lcm m) ∩ ℤ` (plus `Int.existsUnique_modEq_lt_lcm_int_iff` for integer moduli `> 1`).

## Main declarations

- `Nat.gcd_lcm_right`, `Nat.gcd_finset_lcm`: distributivity of `Nat.gcd` over `lcm`
- `Int.exists_forall_modEq_iff_pairwise_modEq_gcd`: general solvability criterion over `Finset ι`
- `Int.chineseRemainderFinset`, `Int.existsUnique_modEq_lt_lcm_iff`,
  `Int.existsUnique_modEq_lt_lcm_int_iff`: canonical solution in `[0, lcm)` and uniqueness
- `Int.exists_sol_four_six_ten_three_five_nine`, `Int.not_exists_sol_four_six_zero_one`: nontrivial
  non-coprime positive and sharpness witnesses

## References

* Felix Christian Clemen, Peter Kaiser, *Crossing Numbers of Billiard Curves in the
  Multidimensional Box via Translation Surfaces*, arXiv:2406.01119 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-- Greatest common divisor distributes over least common multiple:
`Nat.gcd a (Nat.lcm b c) = Nat.lcm (Nat.gcd a b) (Nat.gcd a c)`. -/
theorem gcd_lcm_right (a b c : ℕ) :
    Nat.gcd a (Nat.lcm b c) = Nat.lcm (Nat.gcd a b) (Nat.gcd a c) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [Nat.lcm_zero_left, Nat.gcd_zero_right]
    exact (Nat.lcm_eq_left (Nat.gcd_dvd_left a c)).symm
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [Nat.lcm_zero_right, Nat.gcd_zero_right]
    exact (Nat.lcm_eq_right (Nat.gcd_dvd_left a b)).symm
  have hgcd_ab : Nat.gcd a b ≠ 0 := mt (fun h ↦ (Nat.gcd_eq_zero_iff.mp h).1) ha
  have hgcd_ac : Nat.gcd a c ≠ 0 := mt (fun h ↦ (Nat.gcd_eq_zero_iff.mp h).1) ha
  have hlcm_bc : Nat.lcm b c ≠ 0 := Nat.lcm_ne_zero hb hc
  have hl_ne : Nat.gcd a (Nat.lcm b c) ≠ 0 :=
    mt (fun h ↦ (Nat.gcd_eq_zero_iff.mp h).1) ha
  have hr_ne : Nat.lcm (Nat.gcd a b) (Nat.gcd a c) ≠ 0 := Nat.lcm_ne_zero hgcd_ab hgcd_ac
  refine Nat.eq_of_factorization_eq hl_ne hr_ne fun p ↦ ?_
  rw [Nat.factorization_gcd ha hlcm_bc, Nat.factorization_lcm hb hc,
    Nat.factorization_lcm hgcd_ab hgcd_ac, Nat.factorization_gcd ha hb,
    Nat.factorization_gcd ha hc]
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  exact min_max_distrib_left (a.factorization p) (b.factorization p) (c.factorization p)

/-- Greatest common divisor distributes over finite least common multiples:
`Nat.gcd b (s.lcm f) = s.lcm (fun i ↦ Nat.gcd b (f i))`. -/
theorem gcd_finset_lcm {ι : Type*} (b : ℕ) (s : Finset ι) (f : ι → ℕ) :
    Nat.gcd b (s.lcm f) = s.lcm (fun i ↦ Nat.gcd b (f i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.lcm_insert, Finset.lcm_insert]
    change Nat.gcd b (Nat.lcm (f a) (s.lcm f)) = Nat.lcm (Nat.gcd b (f a)) (s.lcm _)
    rw [Nat.gcd_lcm_right, ih]

end Nat

namespace Int

section FiniteCRT

variable {ι : Type*}

/-- **Generalized finite-family Chinese Remainder Theorem (solvability).**
A finite system `x ≡ v i [ZMOD m i]` (`i ∈ s`) admits an integer solution if and only if
`v i ≡ v j [ZMOD Nat.gcd (m i) (m j)]` for all `i ≠ j` in `s`. -/
theorem exists_forall_modEq_iff_pairwise_modEq_gcd (s : Finset ι) (m : ι → ℕ) (v : ι → ℤ) :
    (∃ x : ℤ, ∀ i ∈ s, x ≡ v i [ZMOD (m i : ℤ)]) ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)] := by
  classical
  constructor
  · rintro ⟨x, hx⟩ i hi j hj _
    have hxi := (hx i hi).of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (m i) (m j)))
    have hxj := (hx j hj).of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (m i) (m j)))
    exact hxi.symm.trans hxj
  · induction s using Finset.induction with
    | empty => intro _; exact ⟨0, by simp⟩
    | @insert a s has ih =>
      intro hcompat
      have hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
          v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)] :=
        fun i hi j hj hij ↦ hcompat i (Finset.mem_insert_of_mem hi)
          j (Finset.mem_insert_of_mem hj) hij
      obtain ⟨y, hy⟩ := ih hs
      have hdvd_each : ∀ i ∈ s,
          (Nat.gcd (m a) (m i) : ℤ) ∣ v a - y := by
        intro i hi
        have hai : a ≠ i := fun h ↦ has (h ▸ hi)
        have hcomp := hcompat a (Finset.mem_insert_self a s)
          i (Finset.mem_insert_of_mem hi) hai
        have hyi := (hy i hi).of_dvd
          (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (m a) (m i)))
        exact Int.modEq_iff_dvd.mp (hyi.trans hcomp.symm)
      have hlcm_dvd :
          ((s.lcm (fun i ↦ Nat.gcd (m a) (m i)) : ℕ) : ℤ) ∣ v a - y := by
        have hlcm_nat : s.lcm (fun i ↦ Nat.gcd (m a) (m i)) ∣ (v a - y).natAbs :=
          Finset.lcm_dvd fun i hi ↦ Int.natCast_dvd.mp (hdvd_each i hi)
        exact Int.natCast_dvd.mpr hlcm_nat
      have hgcd_lcm : (Int.gcd (m a : ℤ) ((s.lcm m : ℕ) : ℤ) : ℤ) ∣ v a - y := by
        rw [Int.gcd_natCast_natCast, Nat.gcd_finset_lcm]
        exact hlcm_dvd
      have hmod_gcd : v a ≡ y [ZMOD (Int.gcd (m a : ℤ) ((s.lcm m : ℕ) : ℤ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr (dvd_neg.mp (by simpa [neg_sub] using hgcd_lcm))
      obtain ⟨x, hxa, hxs⟩ := Int.exists_modEq_and_modEq_of_modEq_gcd hmod_gcd
      refine ⟨x, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hxa
      · have hdvd_mi : (m i : ℤ) ∣ ((s.lcm m : ℕ) : ℤ) :=
          Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm his)
        exact (hxs.of_dvd hdvd_mi).trans (hy i his)

/-- For a finite family of positive natural moduli, their least common multiple is positive. -/
theorem finset_lcm_pos {s : Finset ι} {m : ι → ℕ} (hm : ∀ i ∈ s, 0 < m i) : 0 < s.lcm m :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i hi ↦ (hm i hi).ne')

/-- **Generalized finite-family Chinese Remainder Theorem (canonical solution in `[0, lcm)`).**
For positive natural moduli `m i > 0`, there is a unique `x ∈ [0, s.lcm m) ∩ ℤ` satisfying
`x ≡ v i [ZMOD m i]` for all `i ∈ s` if and only if all pairs in `s` are compatible modulo
`Nat.gcd (m i) (m j)`. -/
theorem existsUnique_modEq_lt_lcm_iff (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (v : ι → ℤ) :
    (∃! x : ℤ, 0 ≤ x ∧ x < ((s.lcm m : ℕ) : ℤ) ∧ ∀ i ∈ s, x ≡ v i [ZMOD (m i : ℤ)]) ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)] := by
  have hlcm_pos : (0 : ℤ) < ((s.lcm m : ℕ) : ℤ) := Nat.cast_pos.mpr (finset_lcm_pos hm)
  constructor
  · rintro ⟨x, ⟨_, _, hx⟩, _⟩
    exact (exists_forall_modEq_iff_pairwise_modEq_gcd s m v).mp ⟨x, hx⟩
  · intro hcompat
    obtain ⟨x₀, hx₀⟩ := (exists_forall_modEq_iff_pairwise_modEq_gcd s m v).mpr hcompat
    set L : ℤ := ((s.lcm m : ℕ) : ℤ)
    refine ⟨x₀ % L, ⟨Int.emod_nonneg x₀ hlcm_pos.ne', Int.emod_lt_of_pos x₀ hlcm_pos, ?_⟩, ?_⟩
    · intro i hi
      have hdvd : (m i : ℤ) ∣ L := Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm hi)
      exact ((Int.mod_modEq x₀ L).of_dvd hdvd).trans (hx₀ i hi)
    · intro y ⟨hy0, hyL, hy⟩
      have hdvd_all : ∀ i ∈ s, (m i : ℤ) ∣ y - x₀ % L := by
        intro i hi
        have hxy : x₀ % L ≡ y [ZMOD (m i : ℤ)] :=
          (((Int.mod_modEq x₀ L).of_dvd (Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm hi))).trans
            (hx₀ i hi)).trans (hy i hi).symm
        exact Int.modEq_iff_dvd.mp hxy
      have hdvd_L : L ∣ y - x₀ % L := by
        have hnat : s.lcm m ∣ (y - x₀ % L).natAbs :=
          Finset.lcm_dvd fun i hi ↦ Int.natCast_dvd.mp (hdvd_all i hi)
        exact Int.natCast_dvd.mpr hnat
      obtain ⟨k, hk⟩ := hdvd_L
      have hx0_nonneg : 0 ≤ x₀ % L := Int.emod_nonneg x₀ hlcm_pos.ne'
      have hx0_lt : x₀ % L < L := Int.emod_lt_of_pos x₀ hlcm_pos
      have hk0 : k = 0 := by nlinarith
      subst hk0
      omega

/-- Canonical solution in `[0, s.lcm m) ∩ ℤ` to a compatible finite system of congruences
with positive natural moduli. -/
noncomputable def chineseRemainderFinset (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (v : ι → ℤ)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]) :
    { x : ℤ // 0 ≤ x ∧ x < ((s.lcm m : ℕ) : ℤ) ∧ ∀ i ∈ s, x ≡ v i [ZMOD (m i : ℤ)] } :=
  let h := ((existsUnique_modEq_lt_lcm_iff s m hm v).mpr hcompat).exists
  ⟨Classical.choose h, Classical.choose_spec h⟩

/-- Definitional specification of `Int.chineseRemainderFinset`. -/
theorem chineseRemainderFinset_spec (s : Finset ι) (m : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i) (v : ι → ℤ)
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]) :
    let x := (chineseRemainderFinset s m hm v hcompat).val
    0 ≤ x ∧ x < ((s.lcm m : ℕ) : ℤ) ∧ ∀ i ∈ s, x ≡ v i [ZMOD (m i : ℤ)] :=
  (chineseRemainderFinset s m hm v hcompat).property

/-- Uniqueness of any solution in `[0, s.lcm m)` relative to `Int.chineseRemainderFinset`. -/
theorem eq_chineseRemainderFinset {s : Finset ι} {m : ι → ℕ} (hm : ∀ i ∈ s, 0 < m i)
    {v : ι → ℤ}
    (hcompat : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)])
    {y : ℤ} (hy0 : 0 ≤ y) (hyL : y < ((s.lcm m : ℕ) : ℤ))
    (hy : ∀ i ∈ s, y ≡ v i [ZMOD (m i : ℤ)]) :
    y = (chineseRemainderFinset s m hm v hcompat).val := by
  obtain ⟨x, _, huniq⟩ := (existsUnique_modEq_lt_lcm_iff s m hm v).mpr hcompat
  exact (huniq y ⟨hy0, hyL, hy⟩).trans
    (huniq _ (chineseRemainderFinset_spec s m hm v hcompat)).symm

/-- Integer-modulus specialization of `Int.existsUnique_modEq_lt_lcm_iff` for `a i > 1`
(covering `Finset ι` with `m i := (a i).toNat`). -/
theorem existsUnique_modEq_lt_lcm_int_iff (s : Finset ι) (a : ι → ℤ)
    (ha : ∀ i ∈ s, 1 < a i) (v : ι → ℤ) :
    (∃! x : ℤ, 0 ≤ x ∧ x < ((s.lcm fun i ↦ (a i).toNat : ℕ) : ℤ) ∧
        ∀ i ∈ s, x ≡ v i [ZMOD a i]) ↔
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Int.gcd (a i) (a j) : ℤ)] := by
  have hm : ∀ i ∈ s, 0 < (a i).toNat := fun i hi ↦ by have := ha i hi; omega
  have ha_eq : ∀ i ∈ s, ((a i).toNat : ℤ) = a i := fun i hi ↦ by
    have := ha i hi; exact Int.toNat_of_nonneg (by omega)
  have hbase := existsUnique_modEq_lt_lcm_iff s (fun i ↦ (a i).toNat) hm v
  have hlhs :
      (∃! x : ℤ, 0 ≤ x ∧ x < ((s.lcm fun i ↦ (a i).toNat : ℕ) : ℤ) ∧
          ∀ i ∈ s, x ≡ v i [ZMOD a i]) ↔
        (∃! x : ℤ, 0 ≤ x ∧ x < ((s.lcm fun i ↦ (a i).toNat : ℕ) : ℤ) ∧
          ∀ i ∈ s, x ≡ v i [ZMOD ((a i).toNat : ℤ)]) := by
    refine existsUnique_congr fun x ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    exact forall₂_congr fun i hi ↦ by rw [ha_eq i hi]
  have hrhs :
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (a i).toNat (a j).toNat : ℤ)]) ↔
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≡ v j [ZMOD (Int.gcd (a i) (a j) : ℤ)]) := by
    refine forall₅_congr fun i hi j hj _ ↦ ?_
    rw [← ha_eq i hi, ← ha_eq j hj, Int.gcd_natCast_natCast]
    simp only [Int.toNat_natCast]
  exact hlhs.trans (hbase.trans hrhs)

end FiniteCRT

section Witnesses

/-- Nontrivial non-coprime CRT witness: moduli `(4, 6, 10)` and residues `(3, 5, 9)` have the
unique canonical solution `59 < 60`. -/
theorem exists_sol_four_six_ten_three_five_nine :
    let m : Fin 3 → ℕ := fun i ↦ match i with | 0 => 4 | 1 => 6 | 2 => 10
    let v : Fin 3 → ℤ := fun i ↦ match i with | 0 => 3 | 1 => 5 | 2 => 9
    ∃! x : ℤ, 0 ≤ x ∧
      x < ((({0, 1, 2} : Finset (Fin 3)).lcm m : ℕ) : ℤ) ∧
      ∀ i : Fin 3, x ≡ v i [ZMOD (m i : ℤ)] := by
  intro m v
  refine ⟨59, ⟨by norm_num, by decide, fun i ↦ by fin_cases i <;> decide⟩, ?_⟩
  rintro y ⟨hy0, hyL, hy⟩
  have hcompat : ∀ i ∈ ({0, 1, 2} : Finset (Fin 3)), ∀ j ∈ ({0, 1, 2} : Finset (Fin 3)),
      i ≠ j → v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)] := by
    decide
  have hm : ∀ i ∈ ({0, 1, 2} : Finset (Fin 3)), 0 < m i := by decide
  obtain ⟨_, _, huniq⟩ := (existsUnique_modEq_lt_lcm_iff {0, 1, 2} m hm v).mpr hcompat
  exact (huniq y ⟨hy0, hyL, fun i _ ↦ hy i⟩).trans
    (huniq 59 ⟨by norm_num, by decide, fun i _ ↦ by fin_cases i <;> decide⟩).symm

/-- Sharpness witness: incompatible residues `(0, 1)` modulo `(4, 6)` admit no simultaneous
integer solution. -/
theorem not_exists_sol_four_six_zero_one :
    let m : Fin 2 → ℕ := fun i ↦ match i with | 0 => 4 | 1 => 6
    let v : Fin 2 → ℤ := fun i ↦ match i with | 0 => 0 | 1 => 1
    ¬ ∃ x : ℤ, ∀ i : Fin 2, x ≡ v i [ZMOD (m i : ℤ)] := by
  intro m v h
  have h0 : (∀ i ∈ ({0, 1} : Finset (Fin 2)),
      ∀ j ∈ ({0, 1} : Finset (Fin 2)), i ≠ j →
        v i ≡ v j [ZMOD (Nat.gcd (m i) (m j) : ℤ)]) :=
    (exists_forall_modEq_iff_pairwise_modEq_gcd {0, 1} m v).mp
      ⟨h.choose, fun i _ ↦ h.choose_spec i⟩
  exact absurd (h0 0 (by decide) 1 (by decide) (by decide)) (by decide)

end Witnesses

end Int
