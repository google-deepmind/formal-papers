module

public import PaperLib.GroupTheory.Perm.CycleCount.Conjugacy
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Fixed-Point Divisor Formula and Möbius Inversion for Permutations

This module develops the relationship between fixed-point counts `Equiv.Perm.fixedPointEncard` and
cycle-length multiplicities `Equiv.Perm.cycleEncard` on arbitrary types, together with Möbius
inversion under finite multiplicity and the characterization of realizable arithmetic fixed-point
functions:

1. **Divisor-sum decomposition**: `Equiv.Perm.fixedPointEncard_eq_sum_divisors` expresses
   `σ.fixedPointEncard k` for every `σ : Perm α` and `k : ℕ+` (even with infinite cycles or
   infinite multiplicities) as `∑ d ∣ k, d * σ.cycleEncard (some d)` in `ℕ∞`.
2. **Vanishing and finiteness criteria**: `Equiv.Perm.fixedPointEncard_eq_zero_iff`,
   `Equiv.Perm.fixedPointEncard_eq_zero_forall_iff_isInfiniteType`,
   `Equiv.Perm.fixedPointEncard_eq_top_iff`,
   `Equiv.Perm.hasFiniteMultiplicity_iff_forall_fixedPointEncard_lt_top`, and
   `Equiv.Perm.fixedPointEncard_eq_mul_cycleEncard_of_forall_lt_eq_zero`.
3. **Möbius inversion and conjugacy determination**: `Equiv.Perm.cycleNatCount`,
   `Equiv.Perm.fixedPointNatCount`, `Equiv.Perm.pnat_mul_cycleNatCount_eq_sum_moebius`,
   `Equiv.Perm.cycleEncard_eq_of_fixedPointEncard_eq`,
   `Equiv.Perm.exists_equiv_finitePart_permCongr_eq_of_fixedPointEncard_eq`, and
   `Equiv.Perm.isConj_of_isFiniteType_of_hasFiniteMultiplicity_of_fixedPointEncard_eq`.
4. **Characterization of realizable arithmetic functions**:
   `Equiv.Perm.moebiusCycleSum`,
   `Equiv.Perm.exists_finiteType_finiteMult_perm_fixedPointEncard_eq_iff`,
   `Equiv.Perm.exists_fin_or_pnat_finiteType_finiteMult_perm_fixedPointEncard_eq_iff`.
5. **Cycle-length peeling**: `Equiv.Perm.omitCycleLengthSet`, `Equiv.Perm.minimalPeriodEqSet`,
   `Equiv.Perm.omitCycleLength`, and fixed-point deletion formulas
   (`Equiv.Perm.fixedPointEncard_omitCycleLength_of_not_dvd`,
   `Equiv.Perm.fixedPointEncard_eq_omitCycleLength_add_of_dvd`,
   `Equiv.Perm.fixedPointEncard_omitCycleLength_of_le_of_forall_lt_eq_zero`,
   `Equiv.Perm.fixedPointNatCount_omitCycleLength_add_mul`,
   `Equiv.Perm.fixedPointNatCount_omitCycleLength`).
6. **Fixed-point periodicity**: `Equiv.Perm.zpowFixedPointEncard_add_of_pow_eq_one`,
   `Equiv.Perm.fixedPointEncard_add_of_pow_eq_one`,
   `Equiv.Perm.fixedPointEncard_periodic_of_isCycleBounded`,
   `Equiv.Perm.isCycleBounded_of_periodic_fixedPointEncard`,
   `Equiv.Perm.periodic_fixedPointEncard_iff_isCycleBounded`, and the sharpness witness
   `Equiv.Perm.exists_not_isCycleBounded_periodic_fixedPointEncard`.

## Main declarations

- `Equiv.Perm.fixedPointEncard_eq_sum_divisors`, `Equiv.Perm.fixedPointEncard_eq_zero_iff`,
  `Equiv.Perm.fixedPointEncard_eq_zero_forall_iff_isInfiniteType`,
  `Equiv.Perm.fixedPointEncard_eq_top_iff`,
  `Equiv.Perm.hasFiniteMultiplicity_iff_forall_fixedPointEncard_lt_top`,
  `Equiv.Perm.fixedPointEncard_eq_mul_cycleEncard_of_forall_lt_eq_zero`: exact `ℕ∞` fixed-point
  divisor formula and vanishing/finiteness criteria.
- `Equiv.Perm.cycleNatCount`, `Equiv.Perm.fixedPointNatCount`,
  `Equiv.Perm.fixedPointNatCount_eq_sum_divisors`,
  `Equiv.Perm.pnat_mul_cycleNatCount_eq_sum_moebius`: natural/integer Möbius inversion under finite
  multiplicity.
- `Equiv.Perm.cycleEncard_eq_of_fixedPointEncard_eq`,
  `Equiv.Perm.exists_equiv_finitePart_permCongr_eq_of_fixedPointEncard_eq`,
  `Equiv.Perm.exists_equiv_permCongr_eq_of_isFiniteType_of_hasFiniteMultiplicity`,
  `Equiv.Perm.isConj_of_isFiniteType_of_hasFiniteMultiplicity_of_fixedPointEncard_eq`:
  reconstruction of finite-cycle counts and conjugacy class of `σ.finitePart` (and of `σ` when of
  finite type).
- `Equiv.Perm.moebiusCycleSum`,
  `Equiv.Perm.exists_finiteType_finiteMult_perm_fixedPointEncard_eq_iff`,
  `Equiv.Perm.exists_fin_or_pnat_finiteType_finiteMult_perm_fixedPointEncard_eq_iff`: necessary and
  sufficient Möbius divisibility, nonnegativity, and nonvanishing conditions for an arithmetic
  function to arise as `σ.fixedPointEncard`.
- `Equiv.Perm.omitCycleLengthSet`, `Equiv.Perm.minimalPeriodEqSet`, `Equiv.Perm.omitCycleLength`,
  `Equiv.Perm.encard_minimalPeriodEqSet`, `Equiv.Perm.minimalPeriod_omitCycleLength`,
  `Equiv.Perm.cycleEncard_omitCycleLength_self`, `Equiv.Perm.cycleEncard_omitCycleLength_ne`,
  `Equiv.Perm.isFiniteType_omitCycleLength`, `Equiv.Perm.hasFiniteMultiplicity_omitCycleLength`,
  `Equiv.Perm.fixedPointEncard_omitCycleLength_of_not_dvd`,
  `Equiv.Perm.fixedPointEncard_eq_omitCycleLength_add_of_dvd`,
  `Equiv.Perm.fixedPointEncard_omitCycleLength_of_le_of_forall_lt_eq_zero`,
  `Equiv.Perm.fixedPointNatCount_omitCycleLength_add_mul`,
  `Equiv.Perm.fixedPointNatCount_omitCycleLength`: cycle-length deletion and fixed-point peeling.
- `Equiv.Perm.zpowFixedPointEncard_add_of_pow_eq_one`,
  `Equiv.Perm.fixedPointEncard_add_of_pow_eq_one`,
  `Equiv.Perm.fixedPointEncard_periodic_of_isCycleBounded`,
  `Equiv.Perm.isCycleBounded_of_periodic_fixedPointEncard`,
  `Equiv.Perm.periodic_fixedPointEncard_iff_isCycleBounded`,
  `Equiv.Perm.exists_not_isCycleBounded_periodic_fixedPointEncard`: periodicity of fixed-point
  counts, equivalence with `IsCycleBounded` under `HasFiniteMultiplicity`, and sharpness witness.

## References

* Melvyn B. Nathanson, *Arithmetic functions and fixed points of powers of permutations*,
  arXiv:2206.04021 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

section DivisorFormula

variable {α β : Type*}

private lemma minimalPeriod_dvd_of_mem_fixedPointSet {σ : Perm α} {k : ℕ+} {x : α}
    (hx : x ∈ σ.fixedPointSet k) : Function.minimalPeriod σ x ∣ (k : ℕ) := by
  rw [mem_fixedPointSet_iff] at hx
  exact Function.isPeriodicPt_iff_minimalPeriod_dvd.mp
    (by simpa [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow] using hx)

private lemma mem_fixedPointSet_of_orbitLength_dvd {σ : Perm α} {k ℓ : ℕ+} {x : α}
    (hlen : orbitLength σ (mkOrbitQuotient σ x) = some ℓ) (hdvd : (ℓ : ℕ) ∣ (k : ℕ)) :
    x ∈ σ.fixedPointSet k := by
  rw [mem_fixedPointSet_iff]
  rw [orbitLength_mkOrbitQuotient_eq_some_iff] at hlen
  have hper : Function.IsPeriodicPt σ (k : ℕ) x :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (hlen ▸ hdvd)
  simpa [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow] using hper

private noncomputable def pnatOfDivisor {k : ℕ+} (d : (k : ℕ).divisors) : ℕ+ :=
  ⟨d.val, Nat.pos_of_mem_divisors d.property⟩

private noncomputable def fixedPointSetEquivSigmaDivisors (σ : Perm α) (k : ℕ+) :
    σ.fixedPointSet k ≃
      Σ (d : (k : ℕ).divisors) (o : σ.orbitClassSet (some (pnatOfDivisor d))),
        σ.orbitSet (Quotient.out o.val) where
  toFun p :=
    let x := p.val
    let hx := p.property
    let hdvd : Function.minimalPeriod σ x ∣ (k : ℕ) := minimalPeriod_dvd_of_mem_fixedPointSet hx
    let hdmem : Function.minimalPeriod σ x ∈ (k : ℕ).divisors :=
      Nat.mem_divisors.mpr ⟨hdvd, k.ne_zero⟩
    let d : (k : ℕ).divisors := ⟨Function.minimalPeriod σ x, hdmem⟩
    let o := mkOrbitQuotient σ x
    let ho : o ∈ σ.orbitClassSet (some (pnatOfDivisor d)) := by
      rw [mem_orbitClassSet_iff, orbitLength_mkOrbitQuotient_eq_some_iff]
      rfl
    let hxOrb : x ∈ σ.orbitSet (Quotient.out o) := by
      have hout : mkOrbitQuotient σ (Quotient.out o) = o := Quotient.out_eq o
      rw [mem_orbitSet_iff, sameCycle_comm, ← mkOrbitQuotient_eq_iff, hout]
    ⟨d, ⟨⟨o, ho⟩, ⟨x, hxOrb⟩⟩⟩
  invFun q :=
    let d := q.1
    let o := q.2.1
    let x := q.2.2.val
    let hxOrb := q.2.2.property
    let hsc : σ.SameCycle (Quotient.out o.val) x := mem_orbitSet_iff.mp hxOrb
    let hout : mkOrbitQuotient σ (Quotient.out o.val) = o.val := Quotient.out_eq o.val
    let hmk : mkOrbitQuotient σ x = o.val := by
      rw [← hout, mkOrbitQuotient_eq_iff]
      exact sameCycle_comm.mp hsc
    let hlen : orbitLength σ (mkOrbitQuotient σ x) = some (pnatOfDivisor d) := by
      rw [hmk]
      exact o.property
    let hdvd : d.val ∣ (k : ℕ) := (Nat.mem_divisors.mp d.property).1
    ⟨x, mem_fixedPointSet_of_orbitLength_dvd hlen hdvd⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨d, ⟨⟨o, ho⟩, ⟨x, hxOrb⟩⟩⟩ ↦ by
    have hsc : σ.SameCycle (Quotient.out o) x := mem_orbitSet_iff.mp hxOrb
    have hout : mkOrbitQuotient σ (Quotient.out o) = o := Quotient.out_eq o
    have hmk : mkOrbitQuotient σ x = o := by
      rw [← hout, mkOrbitQuotient_eq_iff]
      exact sameCycle_comm.mp hsc
    have hlen : orbitLength σ (mkOrbitQuotient σ x) = some (pnatOfDivisor d) := by
      rw [hmk]
      exact ho
    have hper : Function.minimalPeriod σ x = d.val :=
      orbitLength_mkOrbitQuotient_eq_some_iff.mp hlen
    dsimp only
    rcases d with ⟨dval, hdmem⟩
    dsimp only at hper
    subst hper
    subst hmk
    rfl

/-- Exact divisor-sum formula for `fixedPointEncard`: for every permutation `σ : Perm α` and
every `k : ℕ+`, `σ.fixedPointEncard k = ∑ d ∣ k, d * σ.cycleEncard (some d)` in `ℕ∞` (valid
even in the presence of infinite cycles or infinite multiplicities). -/
theorem fixedPointEncard_eq_sum_divisors (σ : Perm α) (k : ℕ+) :
    σ.fixedPointEncard k =
      ∑ d ∈ (k : ℕ).divisors,
        if hd : 0 < d then (d : ℕ∞) * σ.cycleEncard (some (⟨d, hd⟩ : ℕ+)) else 0 := by
  rw [fixedPointEncard_def, _root_.Set.encard,
    ENat.card_congr (fixedPointSetEquivSigmaDivisors σ k), ENat.card_sigma, tsum_fintype,
    ← Finset.sum_attach (k : ℕ).divisors]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hd : 0 < d.val := Nat.pos_of_mem_divisors d.property
  rw [dite_eq_left hd, ENat.card_sigma]
  have hfiber : ∀ o : σ.orbitClassSet (some (pnatOfDivisor d)),
      ENat.card (σ.orbitSet (Quotient.out o.val)) = (d.val : ℕ∞) := by
    intro o
    have hout : mkOrbitQuotient σ (Quotient.out o.val) = o.val := Quotient.out_eq o.val
    have hlen : orbitLength σ (mkOrbitQuotient σ (Quotient.out o.val)) =
        some (pnatOfDivisor d) := by
      rw [hout]
      exact o.property
    have henc := encard_orbitSet_eq σ (Quotient.out o.val)
    rw [hlen, Option.elim_some] at henc
    exact henc
  have hsum : (∑' o : σ.orbitClassSet (some (pnatOfDivisor d)),
      ENat.card (σ.orbitSet (Quotient.out o.val))) =
      ∑' _ : σ.orbitClassSet (some (pnatOfDivisor d)), (d.val : ℕ∞) :=
    tsum_congr hfiber
  have hmul : (∑' _ : σ.orbitClassSet (some (pnatOfDivisor d)), (d.val : ℕ∞)) =
      (d.val : ℕ∞) * ∑' _ : σ.orbitClassSet (some (pnatOfDivisor d)), (1 : ℕ∞) := by
    rw [ENat.mul_tsum]
    exact tsum_congr fun _ ↦ (mul_one _).symm
  rw [hsum, hmul, ← ENat.card_eq_tsum_one]
  rfl

private lemma enat_add_eq_zero_iff (a b : ℕ∞) : a + b = 0 ↔ a = 0 ∧ b = 0 := by
  cases a using ENat.recTopCoe <;> cases b using ENat.recTopCoe <;> simp [← Nat.cast_add]

private lemma enat_add_eq_top_iff (a b : ℕ∞) : a + b = ⊤ ↔ a = ⊤ ∨ b = ⊤ := by
  cases a using ENat.recTopCoe <;> cases b using ENat.recTopCoe <;>
    simp [← Nat.cast_add, ENat.natCast_ne_top]

private lemma finset_sum_enat_eq_zero_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    (∑ i ∈ s, f i) = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, enat_add_eq_zero_iff, ih]
    constructor
    · rintro ⟨ha0, hs0⟩ i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact ha0
      · exact hs0 i his
    · intro h
      exact ⟨h a (Finset.mem_insert_self a s), fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩

private lemma finset_sum_enat_eq_top_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    (∑ i ∈ s, f i) = ⊤ ↔ ∃ i ∈ s, f i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, enat_add_eq_top_iff, ih]
    constructor
    · rintro (hat | ⟨i, hi, hit⟩)
      · exact ⟨a, Finset.mem_insert_self a s, hat⟩
      · exact ⟨i, Finset.mem_insert_of_mem hi, hit⟩
    · rintro ⟨i, hi, hit⟩
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact Or.inl hit
      · exact Or.inr ⟨i, his, hit⟩

private lemma natCast_mul_enat_eq_zero_iff {d : ℕ} (hd : 0 < d) (c : ℕ∞) :
    (d : ℕ∞) * c = 0 ↔ c = 0 := by
  cases c using ENat.recTopCoe with
  | top => simp [hd.ne']
  | coe n =>
    simp only [← Nat.cast_mul, Nat.cast_eq_zero, mul_eq_zero, hd.ne', false_or]

private lemma natCast_mul_enat_eq_top_iff {d : ℕ} (hd : 0 < d) (c : ℕ∞) :
    (d : ℕ∞) * c = ⊤ ↔ c = ⊤ := by
  cases c using ENat.recTopCoe with
  | top => simp [hd.ne']
  | coe n =>
    rw [← Nat.cast_mul]
    simp only [ENat.natCast_ne_top]

/-- `σ.fixedPointEncard k = 0` if and only if `σ` has no finite cycle of length dividing `k`. -/
theorem fixedPointEncard_eq_zero_iff (σ : Perm α) (k : ℕ+) :
    σ.fixedPointEncard k = 0 ↔
      ∀ ℓ : ℕ+, (ℓ : ℕ) ∣ (k : ℕ) → σ.cycleEncard (some ℓ) = 0 := by
  rw [fixedPointEncard_eq_sum_divisors, finset_sum_enat_eq_zero_iff]
  constructor
  · intro h ℓ hdvd
    have hmem : (ℓ : ℕ) ∈ (k : ℕ).divisors := Nat.mem_divisors.mpr ⟨hdvd, k.ne_zero⟩
    have hterm := h (ℓ : ℕ) hmem
    rw [dite_eq_left ℓ.pos, natCast_mul_enat_eq_zero_iff ℓ.pos] at hterm
    exact hterm
  · intro h d hdmem
    have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
    rw [dite_eq_left hd, natCast_mul_enat_eq_zero_iff hd]
    exact h (⟨d, hd⟩ : ℕ+) (Nat.mem_divisors.mp hdmem).1

/-- `σ.fixedPointEncard k = 0` for all `k : ℕ+` if and only if `σ` has no finite cycles. -/
theorem fixedPointEncard_eq_zero_forall_iff (σ : Perm α) :
    (∀ k : ℕ+, σ.fixedPointEncard k = 0) ↔ ∀ ℓ : ℕ+, σ.cycleEncard (some ℓ) = 0 := by
  constructor
  · intro h ℓ
    exact (fixedPointEncard_eq_zero_iff σ ℓ).mp (h ℓ) ℓ dvd_rfl
  · intro h k
    exact (fixedPointEncard_eq_zero_iff σ k).mpr fun ℓ _ ↦ h ℓ

/-- On a nonempty type `α`, `σ.fixedPointEncard k = 0` for all `k : ℕ+` if and only if `σ` is of
infinite type. -/
theorem fixedPointEncard_eq_zero_forall_iff_isInfiniteType [Nonempty α] (σ : Perm α) :
    (∀ k : ℕ+, σ.fixedPointEncard k = 0) ↔ σ.IsInfiniteType := by
  rw [fixedPointEncard_eq_zero_forall_iff, isInfiniteType_iff]
  refine ⟨fun h0 ↦ ⟨?_, h0⟩, fun h ↦ h.2⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty α)
  have hmin0 : Function.minimalPeriod σ x = 0 := by
    rw [orbitMinPeriod_eq_zero_iff]
    intro k hk
    have hpos : 0 < Function.minimalPeriod σ x := (orbitMinPeriod_pos_iff σ x).mpr ⟨k, hk⟩
    have hmem : mkOrbitQuotient σ x ∈ σ.orbitClassSet (some ⟨Function.minimalPeriod σ x, hpos⟩) :=
      orbitLength_mkOrbitQuotient_eq_some_iff.mpr rfl
    have hposC : 0 < σ.cycleEncard (some ⟨Function.minimalPeriod σ x, hpos⟩) := by
      rw [cycleEncard_def, _root_.Set.encard_pos]
      exact ⟨_, hmem⟩
    exact hposC.ne' (h0 _)
  rw [cycleEncard_def, _root_.Set.encard_pos]
  exact ⟨mkOrbitQuotient σ x, orbitLength_mkOrbitQuotient_eq_none_iff.mpr hmin0⟩

/-- `σ.fixedPointEncard k = ⊤` if and only if `σ` has infinitely many cycles of some length `ℓ`
dividing `k`. -/
theorem fixedPointEncard_eq_top_iff (σ : Perm α) (k : ℕ+) :
    σ.fixedPointEncard k = ⊤ ↔
      ∃ ℓ : ℕ+, (ℓ : ℕ) ∣ (k : ℕ) ∧ σ.cycleEncard (some ℓ) = ⊤ := by
  rw [fixedPointEncard_eq_sum_divisors, finset_sum_enat_eq_top_iff]
  constructor
  · rintro ⟨d, hdmem, hterm⟩
    have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
    rw [dite_eq_left hd, natCast_mul_enat_eq_top_iff hd] at hterm
    exact ⟨(⟨d, hd⟩ : ℕ+), (Nat.mem_divisors.mp hdmem).1, hterm⟩
  · rintro ⟨ℓ, hdvd, htop⟩
    refine ⟨(ℓ : ℕ), Nat.mem_divisors.mpr ⟨hdvd, k.ne_zero⟩, ?_⟩
    rw [dite_eq_left ℓ.pos, natCast_mul_enat_eq_top_iff ℓ.pos]
    exact htop

/-- `σ` has finite multiplicity if and only if `σ.fixedPointEncard k < ⊤` for every `k : ℕ+`. -/
theorem hasFiniteMultiplicity_iff_forall_fixedPointEncard_lt_top (σ : Perm α) :
    σ.HasFiniteMultiplicity ↔ ∀ k : ℕ+, σ.fixedPointEncard k < ⊤ := by
  rw [hasFiniteMultiplicity_iff]
  constructor
  · intro h k
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    obtain ⟨ℓ, _, hℓ⟩ := (fixedPointEncard_eq_top_iff σ k).mp htop
    exact (hℓ ▸ h ℓ).false
  · intro h ℓ
    refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
    have hk : σ.fixedPointEncard ℓ = ⊤ :=
      (fixedPointEncard_eq_top_iff σ ℓ).mpr ⟨ℓ, dvd_rfl, htop⟩
    exact (hk ▸ h ℓ).false

/-- If `σ` has no fixed points for positive powers strictly less than `ℓ`, then all fixed points
of `σ ^ ℓ` lie on `ℓ`-cycles, so `σ.fixedPointEncard ℓ = ℓ * σ.cycleEncard (some ℓ)`. -/
theorem fixedPointEncard_eq_mul_cycleEncard_of_forall_lt_eq_zero (σ : Perm α) {ℓ : ℕ+}
    (hlt : ∀ k : ℕ+, k < ℓ → σ.fixedPointEncard k = 0) :
    σ.fixedPointEncard ℓ = (ℓ : ℕ∞) * σ.cycleEncard (some ℓ) := by
  rw [fixedPointEncard_eq_sum_divisors,
    Finset.sum_eq_single (ℓ : ℕ) ?_
      fun hnot ↦ False.elim (hnot (Nat.mem_divisors.mpr ⟨dvd_rfl, ℓ.ne_zero⟩))]
  · exact dite_eq_left ℓ.pos
  · intro d hdmem hne
    have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
    have hdvd : d ∣ (ℓ : ℕ) := (Nat.mem_divisors.mp hdmem).1
    have hlt_d : (⟨d, hd⟩ : ℕ+) < ℓ :=
      lt_of_le_of_ne (Nat.le_of_dvd ℓ.pos hdvd) (fun h ↦ hne (congrArg PNat.val h))
    have hfd : σ.fixedPointEncard (⟨d, hd⟩ : ℕ+) = 0 := hlt (⟨d, hd⟩ : ℕ+) hlt_d
    have hcd : σ.cycleEncard (some (⟨d, hd⟩ : ℕ+)) = 0 :=
      (fixedPointEncard_eq_zero_iff σ (⟨d, hd⟩ : ℕ+)).mp hfd (⟨d, hd⟩ : ℕ+) dvd_rfl
    rw [dite_eq_left hd, hcd, mul_zero]

end DivisorFormula

section MoebiusInversion

variable {α β : Type*}

/-- Natural-number cycle count `C_σ(ℓ) : ℕ`, faithful whenever `σ` has finite multiplicity (and
defaulting to `0` if `σ.cycleEncard (some ℓ) = ⊤`). -/
noncomputable def cycleNatCount (σ : Perm α) (ℓ : ℕ+) : ℕ :=
  (σ.cycleEncard (some ℓ)).toNat

/-- Definitional unfolding of `Equiv.Perm.cycleNatCount`. -/
lemma cycleNatCount_def (σ : Perm α) (ℓ : ℕ+) :
    cycleNatCount σ ℓ = (σ.cycleEncard (some ℓ)).toNat :=
  rfl

/-- Natural-number fixed-point count `F_X(σ^k) : ℕ`, faithful whenever `σ` has finite
multiplicity (and defaulting to `0` if `σ.fixedPointEncard k = ⊤`). -/
noncomputable def fixedPointNatCount (σ : Perm α) (k : ℕ+) : ℕ :=
  (σ.fixedPointEncard k).toNat

/-- Definitional unfolding of `Equiv.Perm.fixedPointNatCount`. -/
lemma fixedPointNatCount_def (σ : Perm α) (k : ℕ+) :
    fixedPointNatCount σ k = (σ.fixedPointEncard k).toNat :=
  rfl

lemma coe_cycleNatCount {σ : Perm α} (hmult : σ.HasFiniteMultiplicity) (ℓ : ℕ+) :
    ((σ.cycleNatCount ℓ : ℕ) : ℕ∞) = σ.cycleEncard (some ℓ) :=
  ENat.natCast_toNat (hmult ℓ).ne

lemma coe_fixedPointNatCount {σ : Perm α} (hmult : σ.HasFiniteMultiplicity) (k : ℕ+) :
    ((σ.fixedPointNatCount k : ℕ) : ℕ∞) = σ.fixedPointEncard k :=
  ENat.natCast_toNat ((hasFiniteMultiplicity_iff_forall_fixedPointEncard_lt_top σ).mp hmult k).ne

@[simp]
theorem cycleNatCount_permCongr (e : α ≃ β) (σ : Perm α) (ℓ : ℕ+) :
    cycleNatCount (e.permCongr σ) ℓ = cycleNatCount σ ℓ := by
  simp [cycleNatCount_def]

@[simp]
theorem cycleNatCount_conj (g σ : Perm α) (ℓ : ℕ+) :
    cycleNatCount (g * σ * g⁻¹) ℓ = cycleNatCount σ ℓ := by
  simp [cycleNatCount_def]

@[simp]
theorem cycleNatCount_inv (σ : Perm α) (ℓ : ℕ+) :
    cycleNatCount σ⁻¹ ℓ = cycleNatCount σ ℓ := by
  simp [cycleNatCount_def]

@[simp]
theorem fixedPointNatCount_permCongr (e : α ≃ β) (σ : Perm α) (k : ℕ+) :
    fixedPointNatCount (e.permCongr σ) k = fixedPointNatCount σ k := by
  simp [fixedPointNatCount_def]

@[simp]
theorem fixedPointNatCount_conj (g σ : Perm α) (k : ℕ+) :
    fixedPointNatCount (g * σ * g⁻¹) k = fixedPointNatCount σ k := by
  simp [fixedPointNatCount_def]

@[simp]
theorem fixedPointNatCount_inv (σ : Perm α) (k : ℕ+) :
    fixedPointNatCount σ⁻¹ k = fixedPointNatCount σ k := by
  simp [fixedPointNatCount_def]

/-- Natural-number divisor-sum formula under finite multiplicity:
`σ.fixedPointNatCount k = ∑ d ∣ k, d * σ.cycleNatCount d`. -/
theorem fixedPointNatCount_eq_sum_divisors {σ : Perm α} (hmult : σ.HasFiniteMultiplicity)
    (k : ℕ+) :
    σ.fixedPointNatCount k =
      ∑ d ∈ (k : ℕ).divisors,
        if hd : 0 < d then d * σ.cycleNatCount (⟨d, hd⟩ : ℕ+) else 0 := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [coe_fixedPointNatCount hmult k, fixedPointEncard_eq_sum_divisors, Nat.cast_sum]
  refine Finset.sum_congr rfl fun d hdmem ↦ ?_
  have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
  rw [dite_eq_left hd, dite_eq_left hd, Nat.cast_mul]
  exact congrArg ((d : ℕ∞) * ·) (coe_cycleNatCount hmult ⟨d, hd⟩).symm

/-- Möbius inversion formula for `cycleNatCount` under finite multiplicity:
`(ℓ : ℤ) * σ.cycleNatCount ℓ = ∑ d ∣ ℓ, μ (ℓ / d) * σ.fixedPointNatCount d` in `ℤ`. -/
theorem pnat_mul_cycleNatCount_eq_sum_moebius {σ : Perm α} (hmult : σ.HasFiniteMultiplicity)
    (ℓ : ℕ+) :
    (ℓ : ℤ) * (σ.cycleNatCount ℓ : ℤ) =
      ∑ d ∈ (ℓ : ℕ).divisors,
        ArithmeticFunction.moebius ((ℓ : ℕ) / d) *
          if hd : 0 < d then (σ.fixedPointNatCount (⟨d, hd⟩ : ℕ+) : ℤ) else 0 := by
  let f : ℕ → ℤ := fun n ↦
    if hn : 0 < n then (n : ℤ) * (σ.cycleNatCount (⟨n, hn⟩ : ℕ+) : ℤ) else 0
  let g : ℕ → ℤ := fun n ↦
    if hn : 0 < n then (σ.fixedPointNatCount (⟨n, hn⟩ : ℕ+) : ℤ) else 0
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := f) (g := g)).mp
    (fun n hn ↦ by
      have hnat := fixedPointNatCount_eq_sum_divisors hmult (⟨n, hn⟩ : ℕ+)
      change (∑ d ∈ n.divisors, f d) = g n
      simp only [g, dite_eq_left hn, hnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun d hdmem ↦ ?_
      have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
      simp only [f, dite_eq_left hd, Nat.cast_mul])
    (ℓ : ℕ) ℓ.pos
  simp only [Int.cast_id] at hinv
  have hanti :
      (∑ x ∈ (ℓ : ℕ).divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * g x.2) =
        ∑ d ∈ (ℓ : ℕ).divisors, ArithmeticFunction.moebius ((ℓ : ℕ) / d) * g d :=
    Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ ArithmeticFunction.moebius x * g y)
  have hinv' :
      (∑ d ∈ (ℓ : ℕ).divisors, ArithmeticFunction.moebius ((ℓ : ℕ) / d) * g d) =
        (ℓ : ℤ) * (σ.cycleNatCount ℓ : ℤ) := by
    rw [← hanti]
    have hfℓ : f (ℓ : ℕ) = (ℓ : ℤ) * (σ.cycleNatCount ℓ : ℤ) := dite_eq_left ℓ.pos
    exact hinv.trans hfℓ
  rw [← hinv']

/-- Equality of `fixedPointEncard` forces equality of finite-cycle multiplicities `cycleEncard`
whenever both permutations have finite multiplicity. -/
theorem cycleEncard_eq_of_fixedPointEncard_eq {σ₁ : Perm α} {σ₂ : Perm β}
    (h₁ : σ₁.HasFiniteMultiplicity) (h₂ : σ₂.HasFiniteMultiplicity)
    (hf : ∀ k : ℕ+, σ₁.fixedPointEncard k = σ₂.fixedPointEncard k) (ℓ : ℕ+) :
    σ₁.cycleEncard (some ℓ) = σ₂.cycleEncard (some ℓ) := by
  rw [← coe_cycleNatCount h₁ ℓ, ← coe_cycleNatCount h₂ ℓ]
  congr 1
  apply Nat.cast_injective (R := ℤ)
  apply mul_left_cancel₀ (show ((ℓ : ℕ) : ℤ) ≠ 0 from Int.natCast_ne_zero.mpr ℓ.ne_zero)
  rw [pnat_mul_cycleNatCount_eq_sum_moebius h₁ ℓ, pnat_mul_cycleNatCount_eq_sum_moebius h₂ ℓ]
  refine Finset.sum_congr rfl fun d hdmem ↦ ?_
  have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
  rw [dite_eq_left hd, dite_eq_left hd]
  congr 2
  exact congrArg ENat.toNat (hf (⟨d, hd⟩ : ℕ+))

private lemma lift_ofENat_eq.{u, v} {c₁ c₂ : ℕ∞} (h : c₁ = c₂) :
    Cardinal.lift.{v, u} (c₁ : Cardinal.{u}) = Cardinal.lift.{u, v} (c₂ : Cardinal.{v}) := by
  subst h
  cases c₁ using ENat.recTopCoe <;> simp

/-- Reconstruction of the finite part: on countable carriers, two finite-multiplicity permutations
with the same `fixedPointEncard` have equivalence-conjugate finite parts. -/
theorem exists_equiv_finitePart_permCongr_eq_of_fixedPointEncard_eq
    [Countable α] [Countable β] {σ₁ : Perm α} {σ₂ : Perm β}
    (h₁ : σ₁.HasFiniteMultiplicity) (h₂ : σ₂.HasFiniteMultiplicity)
    (hf : ∀ k : ℕ+, σ₁.fixedPointEncard k = σ₂.fixedPointEncard k) :
    ∃ e : σ₁.finitePartSet ≃ σ₂.finitePartSet, e.permCongr σ₁.finitePart = σ₂.finitePart := by
  refine exists_equiv_permCongr_eq_of_lift_cardinalCycleCount_eq σ₁.finitePart σ₂.finitePart
    fun L ↦ ?_
  rw [cardinalCycleCount_eq_ofENat, cardinalCycleCount_eq_ofENat]
  refine lift_ofENat_eq ?_
  cases L with
  | none =>
    rw [cycleEncard_finitePart_none, cycleEncard_finitePart_none]
  | some ℓ =>
    rw [cycleEncard_finitePart_some, cycleEncard_finitePart_some,
      cycleEncard_eq_of_fixedPointEncard_eq h₁ h₂ hf ℓ]

/-- On countable carriers, two permutations of finite type and finite multiplicity with the same
`fixedPointEncard` are equivalence-conjugate. -/
theorem exists_equiv_permCongr_eq_of_isFiniteType_of_hasFiniteMultiplicity
    [Countable α] [Countable β] {σ₁ : Perm α} {σ₂ : Perm β}
    (hft₁ : σ₁.IsFiniteType) (hft₂ : σ₂.IsFiniteType)
    (hm₁ : σ₁.HasFiniteMultiplicity) (hm₂ : σ₂.HasFiniteMultiplicity)
    (hf : ∀ k : ℕ+, σ₁.fixedPointEncard k = σ₂.fixedPointEncard k) :
    ∃ e : α ≃ β, e.permCongr σ₁ = σ₂ := by
  refine exists_equiv_permCongr_eq_of_lift_cardinalCycleCount_eq σ₁ σ₂ fun L ↦ ?_
  rw [cardinalCycleCount_eq_ofENat, cardinalCycleCount_eq_ofENat]
  refine lift_ofENat_eq ?_
  cases L with
  | none => exact hft₁.trans hft₂.symm
  | some ℓ => exact cycleEncard_eq_of_fixedPointEncard_eq hm₁ hm₂ hf ℓ

/-- On a countable type `α`, two permutations of finite type and finite multiplicity are conjugate
in `Perm α` if and only if they have the same `fixedPointEncard`. -/
theorem isConj_of_isFiniteType_of_hasFiniteMultiplicity_of_fixedPointEncard_eq
    [Countable α] {σ₁ σ₂ : Perm α}
    (hft₁ : σ₁.IsFiniteType) (hft₂ : σ₂.IsFiniteType)
    (hm₁ : σ₁.HasFiniteMultiplicity) (hm₂ : σ₂.HasFiniteMultiplicity)
    (hf : ∀ k : ℕ+, σ₁.fixedPointEncard k = σ₂.fixedPointEncard k) :
    IsConj σ₁ σ₂ := by
  rw [isConj_iff_cycleEncard_eq]
  intro L
  cases L with
  | none => exact hft₁.trans hft₂.symm
  | some ℓ => exact cycleEncard_eq_of_fixedPointEncard_eq hm₁ hm₂ hf ℓ

end MoebiusInversion

section RealizableArithmeticFunctions

/-- Möbius cycle-sum transform `∑ k ∣ ℓ, μ(ℓ / k) * f(k)` in `ℤ` for `f : ℕ+ → ℕ`. -/
def moebiusCycleSum (f : ℕ+ → ℕ) (ℓ : ℕ+) : ℤ :=
  ∑ d ∈ (ℓ : ℕ).divisors,
    ArithmeticFunction.moebius ((ℓ : ℕ) / d) *
      if hd : 0 < d then (f (⟨d, hd⟩ : ℕ+) : ℤ) else 0

/-- Definitional unfolding of `Equiv.Perm.moebiusCycleSum`. -/
lemma moebiusCycleSum_def (f : ℕ+ → ℕ) (ℓ : ℕ+) :
    moebiusCycleSum f ℓ =
      ∑ d ∈ (ℓ : ℕ).divisors,
        ArithmeticFunction.moebius ((ℓ : ℕ) / d) *
          if hd : 0 < d then (f (⟨d, hd⟩ : ℕ+) : ℤ) else 0 :=
  rfl

@[simp]
theorem moebiusCycleSum_one (f : ℕ+ → ℕ) :
    moebiusCycleSum f 1 = (f 1 : ℤ) := by
  simp [moebiusCycleSum_def]

@[simp]
theorem moebiusCycleSum_zero (ℓ : ℕ+) :
    moebiusCycleSum (fun _ ↦ 0) ℓ = 0 := by
  simp [moebiusCycleSum_def]

private lemma moebiusCycleSum_conditions_of_perm {α : Type*} [Nonempty α] {σ : Perm α}
    (hft : σ.IsFiniteType) (hm : σ.HasFiniteMultiplicity)
    {f : ℕ+ → ℕ} (hf : ∀ k : ℕ+, σ.fixedPointEncard k = f k) :
    (∃ k₀ : ℕ+, 0 < f k₀) ∧
      ∀ ℓ : ℕ+, 0 ≤ moebiusCycleSum f ℓ ∧ (ℓ : ℤ) ∣ moebiusCycleSum f ℓ := by
  constructor
  · obtain ⟨x⟩ := (inferInstance : Nonempty α)
    have hpos : 0 < Function.minimalPeriod σ x :=
      (isFiniteType_iff_forall_minimalPeriod_pos σ).mp hft x
    let k₀ : ℕ+ := ⟨Function.minimalPeriod σ x, hpos⟩
    have hfix : x ∈ σ.fixedPointSet k₀ := by
      rw [mem_fixedPointSet_iff]
      exact pow_minimalPeriod σ x
    have hposF : 0 < σ.fixedPointEncard k₀ := by
      rw [fixedPointEncard_def, _root_.Set.encard_pos]
      exact ⟨x, hfix⟩
    rw [hf k₀, Nat.cast_pos] at hposF
    exact ⟨k₀, hposF⟩
  · intro ℓ
    have hnat : ∀ k : ℕ+, σ.fixedPointNatCount k = f k := fun k ↦ by
      rw [fixedPointNatCount_def, hf k, ENat.toNat_natCast]
    have hsum : moebiusCycleSum f ℓ = (ℓ : ℤ) * (σ.cycleNatCount ℓ : ℤ) := by
      rw [moebiusCycleSum_def, pnat_mul_cycleNatCount_eq_sum_moebius hm ℓ]
      refine Finset.sum_congr rfl fun d hdmem ↦ ?_
      have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
      rw [dite_eq_left hd, dite_eq_left hd]
      have hd_eq : σ.fixedPointNatCount (⟨d, hd⟩ : ℕ+) = f (⟨d, hd⟩ : ℕ+) := hnat ⟨d, hd⟩
      rw [hd_eq]
    rw [hsum]
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), dvd_mul_right _ _⟩

/-- Characterization of arithmetic functions `f : ℕ+ → ℕ` realized as fixed-point counting
functions of permutations of finite type and finite multiplicity on a finite set `Fin n` (`n > 0`)
or on `ℕ+`. -/
theorem exists_fin_or_pnat_finiteType_finiteMult_perm_fixedPointEncard_eq_iff (f : ℕ+ → ℕ) :
    ((∃ n : ℕ, 0 < n ∧ ∃ σ : Perm (Fin n),
        IsFiniteType σ ∧ HasFiniteMultiplicity σ ∧ ∀ k : ℕ+, σ.fixedPointEncard k = f k) ∨
      (∃ σ : Perm ℕ+,
        IsFiniteType σ ∧ HasFiniteMultiplicity σ ∧ ∀ k : ℕ+, σ.fixedPointEncard k = f k)) ↔
      (∃ k₀ : ℕ+, 0 < f k₀) ∧
        ∀ ℓ : ℕ+, 0 ≤ moebiusCycleSum f ℓ ∧ (ℓ : ℤ) ∣ moebiusCycleSum f ℓ := by
  constructor
  · rintro (⟨n, hn, σ, hft, hm, hf⟩ | ⟨σ, hft, hm, hf⟩)
    · let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact moebiusCycleSum_conditions_of_perm hft hm hf
    · exact moebiusCycleSum_conditions_of_perm hft hm hf
  · rintro ⟨⟨k₀, hk₀⟩, hcond⟩
    let c : ℕ+ → ℕ := fun ℓ ↦ (moebiusCycleSum f ℓ / (ℓ : ℤ)).toNat
    have hc_mul : ∀ ℓ : ℕ+, (ℓ : ℤ) * (c ℓ : ℤ) = moebiusCycleSum f ℓ := by
      intro ℓ
      have h0 : 0 ≤ moebiusCycleSum f ℓ := (hcond ℓ).1
      have hdvd : (ℓ : ℤ) ∣ moebiusCycleSum f ℓ := (hcond ℓ).2
      have hdiv0 : 0 ≤ moebiusCycleSum f ℓ / (ℓ : ℤ) :=
        Int.ediv_nonneg h0 (Nat.cast_nonneg _)
      rw [Int.toNat_of_nonneg hdiv0, Int.mul_ediv_cancel' hdvd]
    let fZ : ℕ → ℤ := fun n ↦ if hn : 0 < n then (n : ℤ) * (c (⟨n, hn⟩ : ℕ+) : ℤ) else 0
    let gZ : ℕ → ℤ := fun n ↦ if hn : 0 < n then (f (⟨n, hn⟩ : ℕ+) : ℤ) else 0
    have hsumZ : ∀ n > 0, (∑ i ∈ n.divisors, fZ i) = gZ n := by
      refine (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := fZ) (g := gZ)).mpr
        fun n hn ↦ ?_
      simp only [Int.cast_id]
      have hanti :
          (∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * gZ x.2) =
            ∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * gZ d :=
        Nat.sum_divisorsAntidiagonal' (f := fun x y ↦ ArithmeticFunction.moebius x * gZ y)
      have hlhs : (∑ d ∈ n.divisors, ArithmeticFunction.moebius (n / d) * gZ d) =
          moebiusCycleSum f (⟨n, hn⟩ : ℕ+) := by
        refine Eq.trans (Finset.sum_congr rfl fun d hdmem ↦ ?_)
          (moebiusCycleSum_def f ⟨n, hn⟩).symm
        have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
        simp only [gZ, dite_eq_left hd]
        rfl
      rw [hanti, hlhs]
      simp only [fZ, dite_eq_left hn]
      exact (hc_mul (⟨n, hn⟩ : ℕ+)).symm
    have hsumNat : ∀ k : ℕ+,
        (∑ d ∈ (k : ℕ).divisors, if hd : 0 < d then d * c (⟨d, hd⟩ : ℕ+) else 0) = f k := by
      intro k
      apply Nat.cast_injective (R := ℤ)
      have hkZ := hsumZ (k : ℕ) k.pos
      have hg : gZ (k : ℕ) = (f k : ℤ) := dite_eq_left k.pos
      rw [hg] at hkZ
      rw [← hkZ, Nat.cast_sum]
      refine Finset.sum_congr rfl fun d hdmem ↦ ?_
      have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
      simp only [fZ, dite_eq_left hd, Nat.cast_mul]
    have hc_pos : ∃ ℓ : ℕ+, 0 < c ℓ := by
      by_contra hnone
      push Not at hnone
      have hc0 : ∀ ℓ : ℕ+, c ℓ = 0 := fun ℓ ↦ Nat.eq_zero_of_le_zero (hnone ℓ)
      have fk0 : f k₀ = 0 := by
        rw [← hsumNat k₀]
        refine Finset.sum_eq_zero fun d hdmem ↦ ?_
        have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
        rw [dite_eq_left hd]
        have hc0_d : c (⟨d, hd⟩ : ℕ+) = 0 := hc0 ⟨d, hd⟩
        rw [hc0_d, mul_zero]
      omega
    let C : Option ℕ+ → ℕ∞ := fun L ↦ match L with
      | none => 0
      | some ℓ => (c ℓ : ℕ∞)
    have hCpos : ∃ L : Option ℕ+, 0 < C L := by
      obtain ⟨ℓ, hℓ⟩ := hc_pos
      exact ⟨some ℓ, by simpa [C] using hℓ⟩
    rcases exists_nonempty_fin_or_pnat_perm_cycleEncard_eq C hCpos with
      ⟨n, hn, σ, hσ⟩ | ⟨σ, hσ⟩
    · refine Or.inl ⟨n, hn, σ, ?_, ?_, fun k ↦ ?_⟩
      · exact hσ none
      · intro ℓ
        rw [hσ (some ℓ)]
        exact ENat.natCast_lt_top _
      · rw [fixedPointEncard_eq_sum_divisors, ← hsumNat k, Nat.cast_sum]
        refine Finset.sum_congr rfl fun d hdmem ↦ ?_
        have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
        rw [dite_eq_left hd, dite_eq_left hd, Nat.cast_mul, hσ (some (⟨d, hd⟩ : ℕ+))]
    · refine Or.inr ⟨σ, ?_, ?_, fun k ↦ ?_⟩
      · exact hσ none
      · intro ℓ
        rw [hσ (some ℓ)]
        exact ENat.natCast_lt_top _
      · rw [fixedPointEncard_eq_sum_divisors, ← hsumNat k, Nat.cast_sum]
        refine Finset.sum_congr rfl fun d hdmem ↦ ?_
        have hd : 0 < d := Nat.pos_of_mem_divisors hdmem
        rw [dite_eq_left hd, dite_eq_left hd, Nat.cast_mul, hσ (some (⟨d, hd⟩ : ℕ+))]

/-- Characterization of arithmetic functions `f : ℕ+ → ℕ` realized as fixed-point counting
functions of finite-type, finite-multiplicity permutations on nonempty countable sets. -/
theorem exists_finiteType_finiteMult_perm_fixedPointEncard_eq_iff (f : ℕ+ → ℕ) :
    (∃ (α : Type) (_ : Countable α) (_ : Nonempty α) (σ : Perm α),
        IsFiniteType σ ∧ HasFiniteMultiplicity σ ∧ ∀ k : ℕ+, σ.fixedPointEncard k = f k) ↔
      (∃ k₀ : ℕ+, 0 < f k₀) ∧
        ∀ ℓ : ℕ+, 0 ≤ moebiusCycleSum f ℓ ∧ (ℓ : ℤ) ∣ moebiusCycleSum f ℓ := by
  constructor
  · rintro ⟨α, _, _, σ, hft, hm, hf⟩
    exact moebiusCycleSum_conditions_of_perm hft hm hf
  · intro hcond
    rcases (exists_fin_or_pnat_finiteType_finiteMult_perm_fixedPointEncard_eq_iff f).mpr hcond
      with ⟨n, hn, σ, hft, hm, hf⟩ | ⟨σ, hft, hm, hf⟩
    · exact ⟨Fin n, inferInstance, ⟨⟨0, hn⟩⟩, σ, hft, hm, hf⟩
    · exact ⟨ℕ+, inferInstance, inferInstance, σ, hft, hm, hf⟩

end RealizableArithmeticFunctions

section CycleLengthDeletion

variable {α : Type*}

/-- Subset of `α` consisting of points whose `σ`-minimal period is not `ℓ`. -/
def omitCycleLengthSet (σ : Perm α) (ℓ : ℕ+) : _root_.Set α :=
  {x : α | Function.minimalPeriod σ x ≠ (ℓ : ℕ)}

/-- Definitional unfolding of `Equiv.Perm.omitCycleLengthSet`. -/
lemma omitCycleLengthSet_def (σ : Perm α) (ℓ : ℕ+) :
    omitCycleLengthSet σ ℓ = {x : α | Function.minimalPeriod σ x ≠ (ℓ : ℕ)} :=
  rfl

@[simp, grind =]
lemma mem_omitCycleLengthSet_iff {σ : Perm α} {ℓ : ℕ+} {x : α} :
    x ∈ σ.omitCycleLengthSet ℓ ↔ Function.minimalPeriod σ x ≠ (ℓ : ℕ) :=
  Iff.rfl

private lemma minimalPeriod_apply_self (σ : Perm α) (x : α) :
    Function.minimalPeriod σ (σ x) = Function.minimalPeriod σ x := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow]
  rw [← mul_apply, ← pow_succ, pow_succ', mul_apply, σ.apply_eq_iff_eq]

/-- `σ.omitCycleLengthSet ℓ` is `σ`-invariant. -/
lemma apply_mem_omitCycleLengthSet_iff (σ : Perm α) (ℓ : ℕ+) (x : α) :
    σ x ∈ σ.omitCycleLengthSet ℓ ↔ x ∈ σ.omitCycleLengthSet ℓ := by
  rw [mem_omitCycleLengthSet_iff, mem_omitCycleLengthSet_iff, minimalPeriod_apply_self]

/-- Subset of `α` consisting of points whose `σ`-minimal period equals `ℓ`. -/
def minimalPeriodEqSet (σ : Perm α) (ℓ : ℕ+) : _root_.Set α :=
  {x : α | Function.minimalPeriod σ x = (ℓ : ℕ)}

/-- Definitional unfolding of `Equiv.Perm.minimalPeriodEqSet`. -/
lemma minimalPeriodEqSet_def (σ : Perm α) (ℓ : ℕ+) :
    minimalPeriodEqSet σ ℓ = {x : α | Function.minimalPeriod σ x = (ℓ : ℕ)} :=
  rfl

@[simp, grind =]
lemma mem_minimalPeriodEqSet_iff {σ : Perm α} {ℓ : ℕ+} {x : α} :
    x ∈ σ.minimalPeriodEqSet ℓ ↔ Function.minimalPeriod σ x = (ℓ : ℕ) :=
  Iff.rfl

private lemma apply_mem_minimalPeriodEqSet_iff (σ : Perm α) (ℓ : ℕ+) (x : α) :
    σ x ∈ σ.minimalPeriodEqSet ℓ ↔ x ∈ σ.minimalPeriodEqSet ℓ := by
  rw [mem_minimalPeriodEqSet_iff, mem_minimalPeriodEqSet_iff, minimalPeriod_apply_self]

/-- `σ.minimalPeriodEqSet ℓ` and `σ.omitCycleLengthSet ℓ` are disjoint. -/
theorem disjoint_minimalPeriodEqSet_omitCycleLengthSet (σ : Perm α) (ℓ : ℕ+) :
    _root_.Disjoint (σ.minimalPeriodEqSet ℓ) (σ.omitCycleLengthSet ℓ) :=
  _root_.Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1

/-- `σ.minimalPeriodEqSet ℓ` and `σ.omitCycleLengthSet ℓ` cover the entire carrier `α`. -/
theorem union_minimalPeriodEqSet_omitCycleLengthSet (σ : Perm α) (ℓ : ℕ+) :
    σ.minimalPeriodEqSet ℓ ∪ σ.omitCycleLengthSet ℓ = _root_.Set.univ :=
  _root_.Set.eq_univ_iff_forall.mpr fun x ↦ by
    rw [_root_.Set.mem_union, mem_minimalPeriodEqSet_iff, mem_omitCycleLengthSet_iff]
    exact eq_or_ne _ _

private noncomputable def minimalPeriodEqSetEquivSigmaOrbit (σ : Perm α) (ℓ : ℕ+) :
    σ.minimalPeriodEqSet ℓ ≃
      Σ o : σ.orbitClassSet (some ℓ), σ.orbitSet (Quotient.out o.val) where
  toFun p :=
    let x := p.val
    let hx : Function.minimalPeriod σ x = (ℓ : ℕ) := p.property
    let o := mkOrbitQuotient σ x
    let ho : o ∈ σ.orbitClassSet (some ℓ) := by
      rw [mem_orbitClassSet_iff, orbitLength_mkOrbitQuotient_eq_some_iff]
      exact hx
    let hxOrb : x ∈ σ.orbitSet (Quotient.out o) := by
      have hout : mkOrbitQuotient σ (Quotient.out o) = o := Quotient.out_eq o
      rw [mem_orbitSet_iff, sameCycle_comm, ← mkOrbitQuotient_eq_iff, hout]
    ⟨⟨o, ho⟩, ⟨x, hxOrb⟩⟩
  invFun q :=
    let o := q.1
    let x := q.2.val
    let hxOrb := q.2.property
    let hsc : σ.SameCycle (Quotient.out o.val) x := mem_orbitSet_iff.mp hxOrb
    let hout : mkOrbitQuotient σ (Quotient.out o.val) = o.val := Quotient.out_eq o.val
    let hmk : mkOrbitQuotient σ x = o.val := by
      rw [← hout, mkOrbitQuotient_eq_iff]
      exact sameCycle_comm.mp hsc
    let hx : Function.minimalPeriod σ x = (ℓ : ℕ) := by
      rw [← orbitLength_mkOrbitQuotient_eq_some_iff, hmk]
      exact o.property
    ⟨x, hx⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨⟨o, ho⟩, ⟨x, hxOrb⟩⟩ ↦ by
    have hsc : σ.SameCycle (Quotient.out o) x := mem_orbitSet_iff.mp hxOrb
    have hout : mkOrbitQuotient σ (Quotient.out o) = o := Quotient.out_eq o
    have hmk : mkOrbitQuotient σ x = o := by
      rw [← hout, mkOrbitQuotient_eq_iff]
      exact sameCycle_comm.mp hsc
    dsimp only
    subst hmk
    rfl

/-- The extended-natural cardinality of `σ.minimalPeriodEqSet ℓ` equals
`ℓ * σ.cycleEncard (some ℓ)`. -/
theorem encard_minimalPeriodEqSet (σ : Perm α) (ℓ : ℕ+) :
    (σ.minimalPeriodEqSet ℓ).encard = (ℓ : ℕ∞) * σ.cycleEncard (some ℓ) := by
  rw [_root_.Set.encard, ENat.card_congr (minimalPeriodEqSetEquivSigmaOrbit σ ℓ), ENat.card_sigma]
  have hfiber (o : σ.orbitClassSet (some ℓ)) :
      ENat.card (σ.orbitSet (Quotient.out o.val)) = (ℓ : ℕ∞) := by
    have hout : mkOrbitQuotient σ (Quotient.out o.val) = o.val := Quotient.out_eq o.val
    have hlen : orbitLength σ (mkOrbitQuotient σ (Quotient.out o.val)) = some ℓ := by
      rw [hout]
      exact o.property
    have henc := encard_orbitSet_eq σ (Quotient.out o.val)
    rwa [hlen, Option.elim_some] at henc
  rw [tsum_congr hfiber, show (∑' _ : σ.orbitClassSet (some ℓ), (ℓ : ℕ∞)) =
      (ℓ : ℕ∞) * ∑' _ : σ.orbitClassSet (some ℓ), (1 : ℕ∞) from by
    rw [ENat.mul_tsum]
    exact tsum_congr fun _ ↦ (mul_one _).symm, ← ENat.card_eq_tsum_one]
  rfl

/-- Restriction of `σ : Perm α` to `σ.omitCycleLengthSet ℓ`, obtained by deleting all `ℓ`-cycles
of `σ`. -/
def omitCycleLength (σ : Perm α) (ℓ : ℕ+) : Perm (σ.omitCycleLengthSet ℓ) :=
  σ.subtypePerm (apply_mem_omitCycleLengthSet_iff σ ℓ)

@[simp]
lemma coe_omitCycleLength_apply (σ : Perm α) (ℓ : ℕ+) (x : σ.omitCycleLengthSet ℓ) :
    (σ.omitCycleLength ℓ x : α) = σ x.val :=
  rfl

@[simp]
lemma coe_omitCycleLength_pow_apply (σ : Perm α) (ℓ : ℕ+) (n : ℕ)
    (x : σ.omitCycleLengthSet ℓ) :
    (((σ.omitCycleLength ℓ) ^ n) x : α) = (σ ^ n) x.val := by
  simp [omitCycleLength, subtypePerm_pow]

/-- Restricting `σ` to `σ.omitCycleLengthSet ℓ` preserves the `σ`-minimal period of every
remaining point. -/
theorem minimalPeriod_omitCycleLength (σ : Perm α) (ℓ : ℕ+) (x : σ.omitCycleLengthSet ℓ) :
    Function.minimalPeriod (σ.omitCycleLength ℓ) x = Function.minimalPeriod σ x.val := by
  refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_
  simp [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, ← Subtype.coe_inj]

/-- Deleting all `ℓ`-cycles leaves zero cycles of length `ℓ`. -/
theorem cycleEncard_omitCycleLength_self (σ : Perm α) (ℓ : ℕ+) :
    (σ.omitCycleLength ℓ).cycleEncard (some ℓ) = 0 := by
  rw [cycleEncard_def, _root_.Set.encard_eq_zero, _root_.Set.eq_empty_iff_forall_notMem]
  rintro o ho
  obtain ⟨⟨x, hx⟩, rfl⟩ := mkOrbitQuotient_surjective (σ.omitCycleLength ℓ) o
  rw [mem_orbitClassSet_iff, orbitLength_mkOrbitQuotient_eq_some_iff,
    minimalPeriod_omitCycleLength] at ho
  exact hx ho

private def minimalPeriodEqPerm (σ : Perm α) (ℓ : ℕ+) : Perm (σ.minimalPeriodEqSet ℓ) :=
  σ.subtypePerm (apply_mem_minimalPeriodEqSet_iff σ ℓ)

private lemma coe_minimalPeriodEqPerm_pow_apply (σ : Perm α) (ℓ : ℕ+) (n : ℕ)
    (x : σ.minimalPeriodEqSet ℓ) :
    (((minimalPeriodEqPerm σ ℓ) ^ n) x : α) = (σ ^ n) x.val := by
  simp [minimalPeriodEqPerm, subtypePerm_pow]

private lemma minimalPeriod_minimalPeriodEqPerm (σ : Perm α) (ℓ : ℕ+)
    (x : σ.minimalPeriodEqSet ℓ) :
    Function.minimalPeriod (minimalPeriodEqPerm σ ℓ) x = (ℓ : ℕ) := by
  have hper :
      Function.minimalPeriod (minimalPeriodEqPerm σ ℓ) x = Function.minimalPeriod σ x.val := by
    refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_
    simp [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow, ← Subtype.coe_inj,
      coe_minimalPeriodEqPerm_pow_apply]
  exact hper.trans x.property

private noncomputable def equivSumMinimalPeriodSplit (σ : Perm α) (ℓ : ℕ+) :
    α ≃ σ.minimalPeriodEqSet ℓ ⊕ σ.omitCycleLengthSet ℓ where
  toFun x :=
    @dite _ (x ∈ σ.minimalPeriodEqSet ℓ) (Classical.decPred _ x)
      (fun hx ↦ Sum.inl ⟨x, hx⟩) (fun hx ↦ Sum.inr ⟨x, hx⟩)
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv x := by
    dsimp only
    split_ifs <;> rfl
  right_inv s := by
    rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact dite_eq_left hx
    · exact dite_eq_right (fun hmem ↦ hx hmem)

private lemma permCongr_equivSumMinimalPeriodSplit (σ : Perm α) (ℓ : ℕ+) :
    (equivSumMinimalPeriodSplit σ ℓ).permCongr σ =
      Perm.sumCongr (minimalPeriodEqPerm σ ℓ) (σ.omitCycleLength ℓ) := by
  ext s
  rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
  · rw [Equiv.permCongr_apply]
    change equivSumMinimalPeriodSplit σ ℓ (σ x) = Sum.inl ⟨σ x, _⟩
    exact dite_eq_left ((apply_mem_minimalPeriodEqSet_iff σ ℓ x).mpr hx)
  · rw [Equiv.permCongr_apply]
    change equivSumMinimalPeriodSplit σ ℓ (σ x) = Sum.inr ⟨σ x, _⟩
    exact dite_eq_right (fun hmem ↦ (apply_mem_omitCycleLengthSet_iff σ ℓ x).mpr hx hmem)

private lemma cycleEncard_minimalPeriodEqPerm_ne (σ : Perm α) (ℓ : ℕ+) {L : Option ℕ+}
    (hL : L ≠ some ℓ) :
    (minimalPeriodEqPerm σ ℓ).cycleEncard L = 0 := by
  rw [cycleEncard_def, _root_.Set.encard_eq_zero, _root_.Set.eq_empty_iff_forall_notMem]
  intro o ho
  obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective (minimalPeriodEqPerm σ ℓ) o
  have hsome : orbitLength (minimalPeriodEqPerm σ ℓ)
      (mkOrbitQuotient (minimalPeriodEqPerm σ ℓ) x) = some ℓ :=
    orbitLength_mkOrbitQuotient_eq_some_iff.mpr (minimalPeriod_minimalPeriodEqPerm σ ℓ x)
  exact hL ((mem_orbitClassSet_iff.mp ho).symm.trans hsome)

/-- Deleting all `ℓ`-cycles preserves `cycleEncard` at every cycle length `L ≠ some ℓ`. -/
theorem cycleEncard_omitCycleLength_ne (σ : Perm α) (ℓ : ℕ+) {L : Option ℕ+}
    (hL : L ≠ some ℓ) :
    (σ.omitCycleLength ℓ).cycleEncard L = σ.cycleEncard L := by
  symm
  rw [← cycleEncard_permCongr (equivSumMinimalPeriodSplit σ ℓ),
    permCongr_equivSumMinimalPeriodSplit, cycleEncard_sumCongr,
    cycleEncard_minimalPeriodEqPerm_ne σ ℓ hL, zero_add]

/-- Deleting all `ℓ`-cycles preserves `IsFiniteType`. -/
theorem isFiniteType_omitCycleLength {σ : Perm α} (hft : σ.IsFiniteType) (ℓ : ℕ+) :
    (σ.omitCycleLength ℓ).IsFiniteType := by
  rw [isFiniteType_iff, cycleEncard_omitCycleLength_ne σ ℓ (by simp)]
  exact hft

/-- `σ.omitCycleLength ℓ` is of finite type if and only if `σ` is of finite type. -/
theorem isFiniteType_omitCycleLength_iff (σ : Perm α) (ℓ : ℕ+) :
    (σ.omitCycleLength ℓ).IsFiniteType ↔ σ.IsFiniteType := by
  rw [isFiniteType_iff, isFiniteType_iff, cycleEncard_omitCycleLength_ne σ ℓ (by simp)]

/-- Deleting all `ℓ`-cycles preserves `HasFiniteMultiplicity`. -/
theorem hasFiniteMultiplicity_omitCycleLength {σ : Perm α} (hm : σ.HasFiniteMultiplicity)
    (ℓ : ℕ+) :
    (σ.omitCycleLength ℓ).HasFiniteMultiplicity := by
  intro m
  by_cases hmℓ : m = ℓ
  · subst hmℓ
    rw [cycleEncard_omitCycleLength_self]
    exact ENat.natCast_lt_top 0
  · rw [cycleEncard_omitCycleLength_ne σ ℓ (fun h ↦ hmℓ (Option.some.inj h))]
    exact hm m

private lemma fixedPointEncard_eq_minimalPeriodEqPerm_add (σ : Perm α) (ℓ k : ℕ+) :
    σ.fixedPointEncard k =
      (minimalPeriodEqPerm σ ℓ).fixedPointEncard k +
        (σ.omitCycleLength ℓ).fixedPointEncard k := by
  rw [← fixedPointEncard_permCongr (equivSumMinimalPeriodSplit σ ℓ),
    permCongr_equivSumMinimalPeriodSplit, fixedPointEncard_sumCongr]

/-- Deleting all `ℓ`-cycles preserves `fixedPointEncard k` whenever `ℓ` does not divide `k`. -/
theorem fixedPointEncard_omitCycleLength_of_not_dvd (σ : Perm α) {ℓ k : ℕ+}
    (hdvd : ¬ ((ℓ : ℕ) ∣ (k : ℕ))) :
    (σ.omitCycleLength ℓ).fixedPointEncard k = σ.fixedPointEncard k := by
  have hzero : (minimalPeriodEqPerm σ ℓ).fixedPointEncard k = 0 := by
    rw [fixedPointEncard_def, _root_.Set.encard_eq_zero, _root_.Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hper := minimalPeriod_dvd_of_mem_fixedPointSet hx
    rw [minimalPeriod_minimalPeriodEqPerm] at hper
    exact hdvd hper
  symm
  rw [fixedPointEncard_eq_minimalPeriodEqPerm_add σ ℓ k, hzero, zero_add]

/-- When `ℓ` divides `k`, `σ.fixedPointEncard k` splits as
`(σ.omitCycleLength ℓ).fixedPointEncard k + ℓ * σ.cycleEncard (some ℓ)`. -/
theorem fixedPointEncard_eq_omitCycleLength_add_of_dvd (σ : Perm α) {ℓ k : ℕ+}
    (hdvd : (ℓ : ℕ) ∣ (k : ℕ)) :
    σ.fixedPointEncard k =
      (σ.omitCycleLength ℓ).fixedPointEncard k + (ℓ : ℕ∞) * σ.cycleEncard (some ℓ) := by
  have huniv : (minimalPeriodEqPerm σ ℓ).fixedPointSet k = _root_.Set.univ := by
    refine _root_.Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    exact mem_fixedPointSet_of_orbitLength_dvd
      (orbitLength_mkOrbitQuotient_eq_some_iff.mpr (minimalPeriod_minimalPeriodEqPerm σ ℓ x))
      hdvd
  have hcard : (minimalPeriodEqPerm σ ℓ).fixedPointEncard k =
      (ℓ : ℕ∞) * σ.cycleEncard (some ℓ) := by
    rw [fixedPointEncard_def, huniv, _root_.Set.encard_univ, ENat.card_coe_set_eq,
      encard_minimalPeriodEqSet]
  rw [fixedPointEncard_eq_minimalPeriodEqPerm_add σ ℓ k, hcard, add_comm]

/-- If `σ` has no fixed points for positive powers strictly smaller than `ℓ`, then deleting all
`ℓ`-cycles removes all fixed points for every positive power `k ≤ ℓ`. -/
theorem fixedPointEncard_omitCycleLength_of_le_of_forall_lt_eq_zero (σ : Perm α) {ℓ k : ℕ+}
    (hlt : ∀ m : ℕ+, m < ℓ → σ.fixedPointEncard m = 0) (hle : k ≤ ℓ) :
    (σ.omitCycleLength ℓ).fixedPointEncard k = 0 := by
  rw [fixedPointEncard_eq_zero_iff]
  intro d hdvd
  by_cases hdℓ : d = ℓ
  · subst hdℓ
    exact cycleEncard_omitCycleLength_self σ d
  · have hdle : d ≤ ℓ := (Nat.le_of_dvd k.pos hdvd).trans hle
    have hdlt : d < ℓ := lt_of_le_of_ne hdle hdℓ
    rw [cycleEncard_omitCycleLength_ne σ ℓ (fun h ↦ hdℓ (Option.some.inj h))]
    exact (fixedPointEncard_eq_zero_iff σ d).mp (hlt d hdlt) d dvd_rfl

/-- Under finite multiplicity, when `ℓ` divides `k`, the natural fixed-point count satisfies
`(σ.omitCycleLength ℓ).fixedPointNatCount k + ℓ * σ.cycleNatCount ℓ = σ.fixedPointNatCount k`. -/
theorem fixedPointNatCount_omitCycleLength_add_mul {σ : Perm α}
    (hmult : σ.HasFiniteMultiplicity) {ℓ k : ℕ+} (hdvd : (ℓ : ℕ) ∣ (k : ℕ)) :
    (σ.omitCycleLength ℓ).fixedPointNatCount k + (ℓ : ℕ) * σ.cycleNatCount ℓ =
      σ.fixedPointNatCount k := by
  have hmult' : (σ.omitCycleLength ℓ).HasFiniteMultiplicity :=
    hasFiniteMultiplicity_omitCycleLength hmult ℓ
  apply Nat.cast_injective (R := ℕ∞)
  rw [Nat.cast_add, Nat.cast_mul, coe_fixedPointNatCount hmult' k, coe_cycleNatCount hmult ℓ,
    coe_fixedPointNatCount hmult k, ← fixedPointEncard_eq_omitCycleLength_add_of_dvd σ hdvd]

/-- Under finite multiplicity, `(σ.omitCycleLength ℓ).fixedPointNatCount k` equals
`σ.fixedPointNatCount k - ℓ * σ.cycleNatCount ℓ` if `ℓ ∣ k`, and `σ.fixedPointNatCount k`
otherwise. -/
theorem fixedPointNatCount_omitCycleLength {σ : Perm α} (hmult : σ.HasFiniteMultiplicity)
    (ℓ k : ℕ+) :
    (σ.omitCycleLength ℓ).fixedPointNatCount k =
      if (ℓ : ℕ) ∣ (k : ℕ) then σ.fixedPointNatCount k - (ℓ : ℕ) * σ.cycleNatCount ℓ
      else σ.fixedPointNatCount k := by
  by_cases hdvd : (ℓ : ℕ) ∣ (k : ℕ)
  · rw [ite_eq_left hdvd]
    exact Nat.eq_sub_of_add_eq (fixedPointNatCount_omitCycleLength_add_mul hmult hdvd)
  · rw [ite_eq_right hdvd, fixedPointNatCount_def, fixedPointNatCount_def,
      fixedPointEncard_omitCycleLength_of_not_dvd σ hdvd]

end CycleLengthDeletion

section FixedPointPeriodicity

variable {α : Type*}

/-- If `σ ^ (m : ℕ) = 1` for some `m : ℕ+`, then `σ.zpowFixedPointEncard` is `m`-periodic on
`ℤ`. -/
theorem zpowFixedPointEncard_add_of_pow_eq_one {σ : Perm α} {m : ℕ+} (hm : σ ^ (m : ℕ) = 1)
    (k : ℤ) :
    σ.zpowFixedPointEncard (k + (m : ℤ)) = σ.zpowFixedPointEncard k := by
  have hmz : σ ^ (m : ℤ) = 1 := by
    rw [zpow_natCast, hm]
  rw [zpowFixedPointEncard_def, zpowFixedPointEncard_def, zpowFixedPointSet_def,
    zpowFixedPointSet_def, zpow_add, hmz, mul_one]

/-- If `σ ^ (m : ℕ) = 1` for some `m : ℕ+`, then `σ.fixedPointEncard` is `m`-periodic on `ℕ+`. -/
theorem fixedPointEncard_add_of_pow_eq_one {σ : Perm α} {m : ℕ+} (hm : σ ^ (m : ℕ) = 1)
    (k : ℕ+) :
    σ.fixedPointEncard (k + m) = σ.fixedPointEncard k := by
  rw [← zpowFixedPointEncard_pnat, ← zpowFixedPointEncard_pnat, PNat.add_coe, Nat.cast_add]
  exact zpowFixedPointEncard_add_of_pow_eq_one hm (k : ℕ)

/-- Every cycle-bounded permutation `σ : Perm α` (even with infinite cycles or infinite
multiplicities) has periodic fixed-point counting function `k ↦ σ.fixedPointEncard k`. -/
theorem fixedPointEncard_periodic_of_isCycleBounded {σ : Perm α} (hb : σ.IsCycleBounded) :
    ∃ m : ℕ+, ∀ k : ℕ+, σ.fixedPointEncard (k + m) = σ.fixedPointEncard k := by
  have hb_fin : σ.finitePart.IsCycleBounded := by
    obtain ⟨lStar, hlStar⟩ := hb
    refine ⟨lStar, fun ℓ hℓ ↦ ?_⟩
    rw [cycleEncard_finitePart_some]
    exact hlStar ℓ hℓ
  have hfinOrder : IsOfFinOrder σ.finitePart :=
    (isOfFinOrder_iff_isFiniteType_and_isCycleBounded σ.finitePart).mpr
      ⟨isFiniteType_finitePart σ, hb_fin⟩
  obtain ⟨m, hmpos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp hfinOrder
  refine ⟨⟨m, hmpos⟩, fun k ↦ ?_⟩
  rw [fixedPointEncard_eq_finitePart σ (k + ⟨m, hmpos⟩), fixedPointEncard_eq_finitePart σ k]
  exact fixedPointEncard_add_of_pow_eq_one hm k

/-- Under finite multiplicity, periodicity of `k ↦ σ.fixedPointEncard k` forces `σ` to be
cycle-bounded. -/
theorem isCycleBounded_of_periodic_fixedPointEncard {σ : Perm α}
    (hmult : σ.HasFiniteMultiplicity)
    (hper : ∃ m : ℕ+, ∀ k : ℕ+, σ.fixedPointEncard (k + m) = σ.fixedPointEncard k) :
    σ.IsCycleBounded := by
  obtain ⟨m, hm⟩ := hper
  have hnat_per : ∀ k : ℕ+, σ.fixedPointNatCount (k + m) = σ.fixedPointNatCount k := fun k ↦ by
    rw [fixedPointNatCount_def, fixedPointNatCount_def, hm k]
  have hred : ∀ (n : ℕ) (k : ℕ+), (k : ℕ) ≤ n →
      ∃ r : ℕ+, r ≤ m ∧ σ.fixedPointNatCount k = σ.fixedPointNatCount r := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hkpos : 0 < (k : ℕ) := k.pos
      omega
    | succ n ih =>
      intro k hk
      by_cases hkm : k ≤ m
      · exact ⟨k, hkm, rfl⟩
      · have hm_lt : (m : ℕ) < (k : ℕ) := (PNat.coe_lt_coe m k).mpr (lt_of_not_ge hkm)
        have hk'_pos : 0 < (k : ℕ) - (m : ℕ) := Nat.sub_pos_of_lt hm_lt
        let k' : ℕ+ := ⟨(k : ℕ) - (m : ℕ), hk'_pos⟩
        have hk'_val : (k' : ℕ) = (k : ℕ) - (m : ℕ) := rfl
        have hm1 : 1 ≤ (m : ℕ) := m.pos
        have hk'_le : (k' : ℕ) ≤ n := by omega
        obtain ⟨r, hr_le, hr_eq⟩ := ih k' hk'_le
        have hadd : k' + m = k := PNat.coe_inj.mp (by
          rw [PNat.add_coe, hk'_val]
          omega)
        refine ⟨r, hr_le, ?_⟩
        rw [← hadd, hnat_per k', hr_eq]
  let f : ℕ → ℕ := fun d ↦ if hd : 0 < d then σ.fixedPointNatCount ⟨d, hd⟩ else 0
  let M : ℕ := (Finset.Icc 1 (m : ℕ)).sup f
  have hbound : ∀ k : ℕ+, σ.fixedPointNatCount k ≤ M := by
    intro k
    obtain ⟨r, hr_le, hr_eq⟩ := hred (k : ℕ) k le_rfl
    rw [hr_eq]
    have hmem : (r : ℕ) ∈ Finset.Icc 1 (m : ℕ) :=
      Finset.mem_Icc.mpr ⟨r.pos, (PNat.coe_le_coe r m).mpr hr_le⟩
    have hle : f (r : ℕ) ≤ M := Finset.le_sup (f := f) hmem
    have hfr : f (r : ℕ) = σ.fixedPointNatCount r := dite_eq_left r.pos
    exact hfr ▸ hle
  refine ⟨⟨M + 1, Nat.succ_pos M⟩, fun ℓ hℓ ↦ ?_⟩
  by_contra hne
  have hposC : 0 < σ.cycleNatCount ℓ := by
    by_contra h0
    have hzero : σ.cycleNatCount ℓ = 0 := Nat.eq_zero_of_not_pos h0
    apply hne
    rw [← coe_cycleNatCount hmult ℓ, hzero, Nat.cast_zero]
  have hsingle : (ℓ : ℕ) * σ.cycleNatCount ℓ ≤ σ.fixedPointNatCount ℓ := by
    rw [fixedPointNatCount_eq_sum_divisors hmult ℓ]
    have hmem : (ℓ : ℕ) ∈ (ℓ : ℕ).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, ℓ.ne_zero⟩
    let g : ℕ → ℕ := fun d ↦ if hd : 0 < d then d * σ.cycleNatCount (⟨d, hd⟩ : ℕ+) else 0
    have hle : g (ℓ : ℕ) ≤ ∑ d ∈ (ℓ : ℕ).divisors, g d :=
      Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) hmem
    have hgℓ : g (ℓ : ℕ) = (ℓ : ℕ) * σ.cycleNatCount ℓ := dite_eq_left ℓ.pos
    exact hgℓ ▸ hle
  have hℓ_le_M : (ℓ : ℕ) ≤ M := calc
    (ℓ : ℕ) = (ℓ : ℕ) * 1 := (mul_one _).symm
    _ ≤ (ℓ : ℕ) * σ.cycleNatCount ℓ := Nat.mul_le_mul_left _ hposC
    _ ≤ σ.fixedPointNatCount ℓ := hsingle
    _ ≤ M := hbound ℓ
  have hM_lt : M + 1 < (ℓ : ℕ) := (PNat.coe_lt_coe ⟨M + 1, Nat.succ_pos M⟩ ℓ).mpr hℓ
  omega

/-- Under finite multiplicity, periodicity of `k ↦ σ.fixedPointEncard k` on `ℕ+` is equivalent to
cycle-boundedness of `σ`. -/
theorem periodic_fixedPointEncard_iff_isCycleBounded {σ : Perm α}
    (hmult : σ.HasFiniteMultiplicity) :
    (∃ m : ℕ+, ∀ k : ℕ+, σ.fixedPointEncard (k + m) = σ.fixedPointEncard k) ↔
      σ.IsCycleBounded :=
  ⟨isCycleBounded_of_periodic_fixedPointEncard hmult, fixedPointEncard_periodic_of_isCycleBounded⟩

/-- Sharpness witness for `isCycleBounded_of_periodic_fixedPointEncard`: without finite
multiplicity, a permutation on `ℕ+` can have unbounded cycle lengths while
`k ↦ σ.fixedPointEncard k` is `1`-periodic (identically `⊤`). -/
theorem exists_not_isCycleBounded_periodic_fixedPointEncard :
    ∃ σ : Perm ℕ+,
      ¬ σ.IsCycleBounded ∧ ∀ k : ℕ+, σ.fixedPointEncard (k + 1) = σ.fixedPointEncard k := by
  let C : Option ℕ+ → ℕ∞ := fun L ↦ match L with
    | none => 0
    | some ℓ => if ℓ = 1 then ⊤ else 1
  obtain ⟨σ, hσ⟩ := exists_pnat_perm_cycleEncard_eq C (Or.inr (Or.inl ⟨1, ite_eq_left rfl⟩))
  refine ⟨σ, ?_, fun k ↦ ?_⟩
  · rintro ⟨lStar, hlStar⟩
    have hlt : lStar < lStar + 1 :=
      (PNat.coe_lt_coe lStar (lStar + 1)).mp (by rw [PNat.add_coe, PNat.one_coe]; omega)
    have hne : lStar + 1 ≠ 1 := by
      intro heq
      have hval := congrArg PNat.val heq
      rw [PNat.add_coe, PNat.one_coe] at hval
      have hpos : 1 ≤ (lStar : ℕ) := lStar.pos
      omega
    have h0 := hlStar (lStar + 1) hlt
    rw [hσ (some (lStar + 1))] at h0
    dsimp only [C] at h0
    rw [ite_eq_right hne] at h0
    exact one_ne_zero h0
  · have htop : ∀ j : ℕ+, σ.fixedPointEncard j = ⊤ := fun j ↦
      (fixedPointEncard_eq_top_iff σ j).mpr ⟨1, one_dvd _, by
        rw [hσ (some 1)]
        dsimp only [C]
        exact ite_eq_left rfl⟩
    rw [htop (k + 1), htop k]

end FixedPointPeriodicity

end Equiv.Perm
