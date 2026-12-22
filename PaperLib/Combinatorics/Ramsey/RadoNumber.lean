module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Classical and Zero-Sum Rado Numbers on Finite Positive-Integer Intervals

This module develops classical `r`-color Rado numbers `R(S, r) ∈ ℕ∞`, zero-sum `(ℤ/rℤ)`-Rado
numbers `R(S, ℤ/rℤ) ∈ ℕ∞`, the Erdős–Ginzburg–Ziv generalization property `R(S, 2) = R(S, ℤ/kℤ)`,
and canonical single-equation and strict-inequality solution sets over `ℕ+`.

## Main declarations

- `Combinatorics.toPNatVec`, `Combinatorics.IsMonoTuple`, `Combinatorics.IsRainbowTuple`,
  `Combinatorics.IsZeroSumTuple`, `Combinatorics.isZeroSumTuple_iff_sum_zmod_eq_zero`,
  `Combinatorics.IsZeroSumTuple.of_isMonoTuple`,
  `Combinatorics.isZeroSumTuple_three_iff_isMonoTuple_or_isRainbowTuple`,
  `Combinatorics.exists_equiv_fin_three_preserving_isZeroSumTuple`.
- `Combinatorics.HasMonoSolAt`, `Combinatorics.HasZeroSumSolAt`, `Combinatorics.radoNumber`,
  `Combinatorics.zeroSumRadoNumber`, `Combinatorics.AdmitsEGZ`,
  `Combinatorics.radoNumber_le_iff`, `Combinatorics.zeroSumRadoNumber_le_iff`,
  `Combinatorics.radoNumber_eq_coe_iff`, `Combinatorics.zeroSumRadoNumber_eq_coe_iff`,
  `Combinatorics.radoNumber_reindex`, `Combinatorics.zeroSumRadoNumber_reindex`,
  `Combinatorics.admitsEGZ_reindex_iff`, `Combinatorics.radoNumber_two_le_zeroSumRadoNumber`,
  `Combinatorics.zeroSumRadoNumber_le_radoNumber`, `Combinatorics.admitsEGZ_iff_exists_nat`.
- `Combinatorics.linearEqSolSet`, `Combinatorics.linearStrictIneqSolSet`.

## References

* Mario Huicochea, Amanda Montejano, *Erd\H{o}s-Ginzburg-Ziv type generalizations for linear
  equations and linear inequalities in three variables*, arXiv:2109.07539 (2021) (source
  licensed under CC0 1.0).
-/

public section

namespace Combinatorics

/-! ### 1. Interval Embeddings, Linear Carriers, and Colored Tuples -/

section Tuples

/-- Canonical inclusion of an interval-valued tuple `x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n}` into
`ι → ℕ+`. -/
def toPNatVec {ι : Type*} {n : ℕ} (x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n}) : ι → ℕ+ :=
  fun i ↦ ⟨(x i).val, (x i).property.1⟩

/-- Definitional unfolding of `Combinatorics.toPNatVec`. -/
lemma toPNatVec_def {ι : Type*} {n : ℕ} (x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n}) :
    toPNatVec x = fun i ↦ ⟨(x i).val, (x i).property.1⟩ := by rfl

@[simp, grind =]
lemma coe_toPNatVec_apply {ι : Type*} {n : ℕ} (x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n}) (i : ι) :
    ((toPNatVec x i : ℕ+) : ℕ) = (x i).val := by rfl

/-- Positive-integer solution set of the single linear equation `∑ i, c i * x i = d`. -/
def linearEqSolSet {ι : Type*} [Fintype ι] (c : ι → ℤ) (d : ℤ) : Set (ι → ℕ+) :=
  {x | ∑ i : ι, c i * ((x i : ℕ) : ℤ) = d}

/-- Definitional equality for `Combinatorics.linearEqSolSet`. -/
lemma linearEqSolSet_def {ι : Type*} [Fintype ι] (c : ι → ℤ) (d : ℤ) :
    linearEqSolSet c d = {x | ∑ i : ι, c i * ((x i : ℕ) : ℤ) = d} := by rfl

@[simp, grind =]
lemma mem_linearEqSolSet_iff {ι : Type*} [Fintype ι] {c : ι → ℤ} {d : ℤ} {x : ι → ℕ+} :
    x ∈ linearEqSolSet c d ↔ ∑ i : ι, c i * ((x i : ℕ) : ℤ) = d := by rfl

/-- Positive-integer solution set of the strict linear inequality `∑ i, c i * x i + d < 0`. -/
def linearStrictIneqSolSet {ι : Type*} [Fintype ι] (c : ι → ℤ) (d : ℤ) : Set (ι → ℕ+) :=
  {x | (∑ i : ι, c i * ((x i : ℕ) : ℤ)) + d < 0}

/-- Definitional equality for `Combinatorics.linearStrictIneqSolSet`. -/
lemma linearStrictIneqSolSet_def {ι : Type*} [Fintype ι] (c : ι → ℤ) (d : ℤ) :
    linearStrictIneqSolSet c d = {x | (∑ i : ι, c i * ((x i : ℕ) : ℤ)) + d < 0} := by rfl

@[simp, grind =]
lemma mem_linearStrictIneqSolSet_iff {ι : Type*} [Fintype ι] {c : ι → ℤ} {d : ℤ} {x : ι → ℕ+} :
    x ∈ linearStrictIneqSolSet c d ↔ (∑ i : ι, c i * ((x i : ℕ) : ℤ)) + d < 0 := by rfl

/-- A tuple `x : ι → α` is monochromatic under a coloring `χ : α → κ` if there exists a single
color `c : κ` attained at every coordinate `i : ι`. -/
def IsMonoTuple {ι α κ : Type*} (χ : α → κ) (x : ι → α) : Prop :=
  ∃ c : κ, ∀ i : ι, χ (x i) = c

/-- Definitional equality for `Combinatorics.IsMonoTuple`. -/
lemma isMonoTuple_def {ι α κ : Type*} (χ : α → κ) (x : ι → α) :
    IsMonoTuple χ x = (∃ c : κ, ∀ i : ι, χ (x i) = c) := by rfl

@[simp, grind =]
lemma isMonoTuple_iff {ι α κ : Type*} {χ : α → κ} {x : ι → α} :
    IsMonoTuple χ x ↔ ∃ c : κ, ∀ i : ι, χ (x i) = c := by rfl

/-- Every constant tuple `fun _ ↦ a` is monochromatic under any coloring `χ`. -/
theorem IsMonoTuple.const {ι α κ : Type*} (χ : α → κ) (a : α) :
    IsMonoTuple χ (fun _ : ι ↦ a) := by
  exact ⟨χ a, fun _ ↦ rfl⟩

/-- Reindexing coordinates of a monochromatic tuple along `f : ι' → ι` preserves
monochromaticity. -/
theorem IsMonoTuple.comp_right {ι ι' α κ : Type*} {χ : α → κ} {x : ι → α}
    (hx : IsMonoTuple χ x) (f : ι' → ι) : IsMonoTuple χ (x ∘ f) := by
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, fun i ↦ hc (f i)⟩

/-- Post-composing a coloring `χ : α → κ` with `g : κ → κ'` preserves monochromaticity. -/
theorem IsMonoTuple.comp_left {ι α κ κ' : Type*} {χ : α → κ} {x : ι → α}
    (hx : IsMonoTuple χ x) (g : κ → κ') : IsMonoTuple (g ∘ χ) x := by
  obtain ⟨c, hc⟩ := hx
  exact ⟨g c, fun i ↦ congrArg g (hc i)⟩

/-- A tuple `x : ι → α` is rainbow under `χ : α → κ` if all coordinates receive pairwise distinct
colors. -/
def IsRainbowTuple {ι α κ : Type*} (χ : α → κ) (x : ι → α) : Prop :=
  Function.Injective (χ ∘ x)

/-- Definitional equality for `Combinatorics.IsRainbowTuple`. -/
lemma isRainbowTuple_def {ι α κ : Type*} (χ : α → κ) (x : ι → α) :
    IsRainbowTuple χ x = Function.Injective (χ ∘ x) := by rfl

@[simp, grind =]
lemma isRainbowTuple_iff {ι α κ : Type*} {χ : α → κ} {x : ι → α} :
    IsRainbowTuple χ x ↔ Function.Injective (χ ∘ x) := by rfl

/-- A tuple `x : ι → α` is zero-sum modulo `r` under an `r`-coloring `χ : α → Fin r` if the sum of
the integer color values `(χ (x i)).1` is divisible by `r`. -/
def IsZeroSumTuple {ι α : Type*} [Fintype ι] (r : ℕ) (χ : α → Fin r) (x : ι → α) : Prop :=
  (∑ i : ι, (χ (x i)).val) % r = 0

/-- Definitional equality for `Combinatorics.IsZeroSumTuple`. -/
lemma isZeroSumTuple_def {ι α : Type*} [Fintype ι] (r : ℕ) (χ : α → Fin r) (x : ι → α) :
    IsZeroSumTuple r χ x = ((∑ i : ι, (χ (x i)).val) % r = 0) := by rfl

@[simp, grind =]
lemma isZeroSumTuple_iff {ι α : Type*} [Fintype ι] {r : ℕ} {χ : α → Fin r} {x : ι → α} :
    IsZeroSumTuple r χ x ↔ (∑ i : ι, (χ (x i)).val) % r = 0 := by rfl

/-- Equivalence between `IsZeroSumTuple r χ x` and vanishing of the sum in `ZMod r`. -/
theorem isZeroSumTuple_iff_sum_zmod_eq_zero {ι α : Type*} [Fintype ι] {r : ℕ}
    {χ : α → Fin r} {x : ι → α} :
    IsZeroSumTuple r χ x ↔ (∑ i : ι, ((χ (x i)).val : ZMod r)) = 0 := by
  rw [isZeroSumTuple_iff, ← Nat.cast_sum, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

/-- In a `k`-coloring where `r = Fintype.card ι`, every monochromatic tuple is zero-sum modulo `r`.
-/
theorem IsZeroSumTuple.of_isMonoTuple {ι α : Type*} [Fintype ι] {r : ℕ} {χ : α → Fin r}
    {x : ι → α} (hr : Fintype.card ι = r) (hmono : IsMonoTuple χ x) :
    IsZeroSumTuple r χ x := by
  obtain ⟨c, hc⟩ := hmono
  rw [isZeroSumTuple_iff]
  have hsum : ∑ i : ι, (χ (x i)).val = r * c.val := by
    calc
      ∑ i : ι, (χ (x i)).val = ∑ _ : ι, c.val :=
        Finset.sum_congr rfl fun i _ ↦ congrArg Fin.val (hc i)
      _ = Fintype.card ι * c.val := by simp
      _ = r * c.val := by rw [hr]
  rw [hsum, Nat.mul_mod_right]

/-- Any `2`-colored tuple embedded into `Fin k` (`2 ≤ k = Fintype.card ι`) whose color sum vanishes
modulo `k` is monochromatic. -/
theorem isMonoTuple_of_isZeroSumTuple_two {ι α : Type*} [Fintype ι] {χ : α → Fin 2} {x : ι → α}
    (hk : 2 ≤ Fintype.card ι)
    (hz : IsZeroSumTuple (Fintype.card ι)
      (fun a ↦ ⟨(χ a).val, lt_of_lt_of_le (χ a).isLt hk⟩) x) :
    IsMonoTuple χ x := by
  rw [isZeroSumTuple_iff] at hz
  rw [isMonoTuple_iff]
  have hle : ∑ i : ι, (χ (x i)).val ≤ Fintype.card ι := by
    calc
      ∑ i : ι, (χ (x i)).val ≤ ∑ _ : ι, 1 :=
        Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (χ (x i)).isLt
      _ = Fintype.card ι := by simp
  rcases Nat.eq_zero_or_pos (∑ i : ι, (χ (x i)).val) with h0 | hpos
  · rw [Finset.sum_eq_zero_iff] at h0
    refine ⟨0, fun i ↦ Fin.ext ?_⟩
    exact h0 i (Finset.mem_univ i)
  · have hge : Fintype.card ι ≤ ∑ i : ι, (χ (x i)).val :=
      Nat.le_of_dvd hpos (Nat.dvd_of_mod_eq_zero hz)
    have heq : ∑ i : ι, (χ (x i)).val = ∑ _ : ι, 1 := by
      simp [le_antisymm hle hge]
    have hall : ∀ i ∈ (Finset.univ : Finset ι), (χ (x i)).val = 1 :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ Nat.le_of_lt_succ (χ (x i)).isLt).mp heq
    exact ⟨1, fun i ↦ Fin.ext (hall i (Finset.mem_univ i))⟩

/-- For triples under a `3`-coloring `χ : α → Fin 3`, being zero-sum modulo `3` is equivalent to
being either monochromatic or rainbow. -/
theorem isZeroSumTuple_three_iff_isMonoTuple_or_isRainbowTuple {α : Type*}
    {χ : α → Fin 3} {x : Fin 3 → α} :
    IsZeroSumTuple 3 χ x ↔ IsMonoTuple χ x ∨ IsRainbowTuple χ x := by
  rw [isZeroSumTuple_iff, Fin.sum_univ_three, isMonoTuple_iff, isRainbowTuple_iff]
  have h0 : (χ (x 0)).val < 3 := (χ (x 0)).isLt
  have h1 : (χ (x 1)).val < 3 := (χ (x 1)).isLt
  have h2 : (χ (x 2)).val < 3 := (χ (x 2)).isLt
  constructor
  · intro hmod
    by_cases h01 : χ (x 0) = χ (x 1)
    · left
      refine ⟨χ (x 0), fun i ↦ ?_⟩
      fin_cases i
      · rfl
      · exact h01.symm
      · change χ (x 2) = χ (x 0)
        apply Fin.ext
        have hv01 : (χ (x 0)).val = (χ (x 1)).val := congrArg Fin.val h01
        omega
    · by_cases h02 : χ (x 0) = χ (x 2)
      · exfalso
        have hv01 : (χ (x 0)).val ≠ (χ (x 1)).val := fun h ↦ h01 (Fin.ext h)
        have hv02 : (χ (x 0)).val = (χ (x 2)).val := congrArg Fin.val h02
        omega
      · by_cases h12 : χ (x 1) = χ (x 2)
        · exfalso
          have hv01 : (χ (x 0)).val ≠ (χ (x 1)).val := fun h ↦ h01 (Fin.ext h)
          have hv12 : (χ (x 1)).val = (χ (x 2)).val := congrArg Fin.val h12
          omega
        · right
          intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exact absurd hij h01
          · exact absurd hij h02
          · exact absurd hij.symm h01
          · rfl
          · exact absurd hij h12
          · exact absurd hij.symm h02
          · exact absurd hij.symm h12
          · rfl
  · rintro (⟨c, hc⟩ | hinj)
    · have hc0 : (χ (x 0)).val = c.val := congrArg Fin.val (hc 0)
      have hc1 : (χ (x 1)).val = c.val := congrArg Fin.val (hc 1)
      have hc2 : (χ (x 2)).val = c.val := congrArg Fin.val (hc 2)
      omega
    · have h01 : χ (x 0) ≠ χ (x 1) := fun h ↦ absurd (hinj h) (by decide)
      have h02 : χ (x 0) ≠ χ (x 2) := fun h ↦ absurd (hinj h) (by decide)
      have h12 : χ (x 1) ≠ χ (x 2) := fun h ↦ absurd (hinj h) (by decide)
      generalize hu : χ (x 0) = u at h01 h02 ⊢
      generalize hv : χ (x 1) = v at h01 h12 ⊢
      generalize hw : χ (x 2) = w at h02 h12 ⊢
      fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

/-- Sharp `2`-transitive affine normalization on `Fin 3`: for any `p, q` with `χ p ≠ χ q`, there is
a color permutation `σ : Fin 3 ≃ Fin 3` mapping `χ p ↦ 0` and `χ q ↦ 1` that preserves and reflects
zero-sum triples modulo `3`. -/
theorem exists_equiv_fin_three_preserving_isZeroSumTuple {α : Type*}
    (χ : α → Fin 3) {p q : α} (hpq : χ p ≠ χ q) :
    ∃ σ : Fin 3 ≃ Fin 3, σ (χ p) = 0 ∧ σ (χ q) = 1 ∧
      ∀ x : Fin 3 → α, IsZeroSumTuple 3 (σ ∘ χ) x ↔ IsZeroSumTuple 3 χ x := by
  let r : Fin 3 := ⟨(6 - (χ p).val - (χ q).val) % 3, by omega⟩
  have hpr : r ≠ χ p := by
    intro h
    have hv := congrArg Fin.val h
    have hp := (χ p).isLt
    have hq := (χ q).isLt
    have hpq' : (χ p).val ≠ (χ q).val := fun e ↦ hpq (Fin.ext e)
    dsimp [r] at hv
    omega
  have hqr : r ≠ χ q := by
    intro h
    have hv := congrArg Fin.val h
    have hp := (χ p).isLt
    have hq := (χ q).isLt
    have hpq' : (χ p).val ≠ (χ q).val := fun e ↦ hpq (Fin.ext e)
    dsimp [r] at hv
    omega
  let f : Fin 3 → Fin 3 := fun c ↦ if c = χ p then 0 else if c = χ q then 1 else 2
  let g : Fin 3 → Fin 3 := ![χ p, χ q, r]
  have hfg : ∀ i : Fin 3, f (g i) = i := by
    intro i
    fin_cases i
    · simp [f, g]
    · simp [f, g, hpq.symm]
    · simp [f, g, hpr, hqr]
  have hgf : ∀ c : Fin 3, g (f c) = c := by
    intro c
    by_cases hcp : c = χ p
    · subst hcp; simp [f, g]
    · by_cases hcq : c = χ q
      · subst hcq; simp [f, g, hcp]
      · have hcr : c = r := by
          apply Fin.ext
          have hc := c.isLt
          have hp := (χ p).isLt
          have hq := (χ q).isLt
          have hcp' : c.val ≠ (χ p).val := fun e ↦ hcp (Fin.ext e)
          have hcq' : c.val ≠ (χ q).val := fun e ↦ hcq (Fin.ext e)
          dsimp [r]
          omega
        subst hcr
        simp [f, g, hpr, hqr]
  let σ : Fin 3 ≃ Fin 3 := ⟨f, g, hgf, hfg⟩
  refine ⟨σ, by simp [σ, f], by simp [σ, f, hpq.symm], fun x ↦ ?_⟩
  rw [isZeroSumTuple_three_iff_isMonoTuple_or_isRainbowTuple,
    isZeroSumTuple_three_iff_isMonoTuple_or_isRainbowTuple]
  have hmono : IsMonoTuple (σ ∘ χ) x ↔ IsMonoTuple χ x :=
    ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_left σ.symm, fun h ↦ h.comp_left σ⟩
  have hrain : IsRainbowTuple (σ ∘ χ) x ↔ IsRainbowTuple χ x := by
    simp only [isRainbowTuple_iff, Function.comp_assoc, σ.injective.of_comp_iff]
  rw [hmono, hrain]

end Tuples

/-! ### 2. Classical and Zero-Sum Rado Numbers and the Bialostocki–Bialostocki–Schaal Chain -/

section RadoNumbers

/-- Finitary monochromatic Rado property at threshold `n`: `1 ≤ n` and every `r`-coloring of
`{1, ..., n}` admits a monochromatic solution of `S` in `{1, ..., n}^ι`. -/
def HasMonoSolAt {ι : Type*} (S : Set (ι → ℕ+)) (r n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ χ : {m : ℕ // 1 ≤ m ∧ m ≤ n} → Fin r,
    ∃ x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n}, toPNatVec x ∈ S ∧ IsMonoTuple χ x

/-- Definitional equality for `Combinatorics.HasMonoSolAt`. -/
lemma hasMonoSolAt_def {ι : Type*} (S : Set (ι → ℕ+)) (r n : ℕ) :
    HasMonoSolAt S r n = (1 ≤ n ∧ ∀ χ : {m : ℕ // 1 ≤ m ∧ m ≤ n} → Fin r,
      ∃ x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n}, toPNatVec x ∈ S ∧ IsMonoTuple χ x) := by rfl

@[simp, grind =]
lemma hasMonoSolAt_iff {ι : Type*} {S : Set (ι → ℕ+)} {r n : ℕ} :
    HasMonoSolAt S r n ↔ 1 ≤ n ∧ ∀ χ : {m : ℕ // 1 ≤ m ∧ m ≤ n} → Fin r,
      ∃ x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n}, toPNatVec x ∈ S ∧ IsMonoTuple χ x := by rfl

/-- Finitary zero-sum Rado property at threshold `n`: `1 ≤ n` and every `(ℤ/rℤ)`-coloring of
`{1, ..., n}` admits a solution of `S` in `{1, ..., n}^ι` whose colors sum to `0` modulo `r`. -/
def HasZeroSumSolAt {ι : Type*} [Fintype ι] (S : Set (ι → ℕ+)) (r n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ χ : {m : ℕ // 1 ≤ m ∧ m ≤ n} → Fin r,
    ∃ x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n}, toPNatVec x ∈ S ∧ IsZeroSumTuple r χ x

/-- Definitional equality for `Combinatorics.HasZeroSumSolAt`. -/
lemma hasZeroSumSolAt_def {ι : Type*} [Fintype ι] (S : Set (ι → ℕ+)) (r n : ℕ) :
    HasZeroSumSolAt S r n = (1 ≤ n ∧ ∀ χ : {m : ℕ // 1 ≤ m ∧ m ≤ n} → Fin r,
      ∃ x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n}, toPNatVec x ∈ S ∧ IsZeroSumTuple r χ x) := by rfl

@[simp, grind =]
lemma hasZeroSumSolAt_iff {ι : Type*} [Fintype ι] {S : Set (ι → ℕ+)} {r n : ℕ} :
    HasZeroSumSolAt S r n ↔ 1 ≤ n ∧ ∀ χ : {m : ℕ // 1 ≤ m ∧ m ≤ n} → Fin r,
      ∃ x : ι → {m : ℕ // 1 ≤ m ∧ m ≤ n}, toPNatVec x ∈ S ∧ IsZeroSumTuple r χ x := by rfl

/-- Classical `r`-color Rado number `R(S, r) ∈ ℕ∞`, equal to the smallest `n ≥ 1` such that every
`r`-coloring of `{1, ..., n}` contains a monochromatic solution in `S`, or `⊤` if none exists. -/
noncomputable def radoNumber {ι : Type*} (S : Set (ι → ℕ+)) (r : ℕ) : ℕ∞ :=
  sInf {z : ℕ∞ | ∃ n : ℕ, HasMonoSolAt S r n ∧ z = (n : ℕ∞)}

/-- Definitional equality for `Combinatorics.radoNumber`. -/
lemma radoNumber_def {ι : Type*} (S : Set (ι → ℕ+)) (r : ℕ) :
    radoNumber S r = sInf {z : ℕ∞ | ∃ n : ℕ, HasMonoSolAt S r n ∧ z = (n : ℕ∞)} := by rfl

/-- Zero-sum `(ℤ/rℤ)`-Rado number `R(S, ℤ/rℤ) ∈ ℕ∞`, equal to the smallest `n ≥ 1` such that every
`(ℤ/rℤ)`-coloring of `{1, ..., n}` contains a zero-sum solution in `S`, or `⊤` if none exists. -/
noncomputable def zeroSumRadoNumber {ι : Type*} [Fintype ι] (S : Set (ι → ℕ+)) (r : ℕ) : ℕ∞ :=
  sInf {z : ℕ∞ | ∃ n : ℕ, HasZeroSumSolAt S r n ∧ z = (n : ℕ∞)}

/-- Definitional equality for `Combinatorics.zeroSumRadoNumber`. -/
lemma zeroSumRadoNumber_def {ι : Type*} [Fintype ι] (S : Set (ι → ℕ+)) (r : ℕ) :
    zeroSumRadoNumber S r = sInf {z : ℕ∞ | ∃ n : ℕ, HasZeroSumSolAt S r n ∧ z = (n : ℕ∞)} := by
  rfl

/-- A `k`-variable system `S : Set (ι → ℕ+)` (`k = Fintype.card ι`) admits an Erdős–Ginzburg–Ziv
(EGZ) generalization if both `R(S, 2)` and `R(S, ℤ/kℤ)` exist (are finite) and coincide. -/
def AdmitsEGZ {ι : Type*} [Fintype ι] (S : Set (ι → ℕ+)) : Prop :=
  radoNumber S 2 ≠ ⊤ ∧ zeroSumRadoNumber S (Fintype.card ι) ≠ ⊤ ∧
    radoNumber S 2 = zeroSumRadoNumber S (Fintype.card ι)

/-- Definitional equality for `Combinatorics.AdmitsEGZ`. -/
lemma admitsEGZ_def {ι : Type*} [Fintype ι] (S : Set (ι → ℕ+)) :
    AdmitsEGZ S = (radoNumber S 2 ≠ ⊤ ∧ zeroSumRadoNumber S (Fintype.card ι) ≠ ⊤ ∧
      radoNumber S 2 = zeroSumRadoNumber S (Fintype.card ι)) := by rfl

@[simp, grind =]
lemma admitsEGZ_iff {ι : Type*} [Fintype ι] {S : Set (ι → ℕ+)} :
    AdmitsEGZ S ↔ radoNumber S 2 ≠ ⊤ ∧ zeroSumRadoNumber S (Fintype.card ι) ≠ ⊤ ∧
      radoNumber S 2 = zeroSumRadoNumber S (Fintype.card ι) := by rfl

/-- Upward monotonicity of `HasMonoSolAt` in the interval endpoint `n`. -/
theorem HasMonoSolAt.mono_nat {ι : Type*} {S : Set (ι → ℕ+)} {r m n : ℕ}
    (hmn : m ≤ n) (hm : HasMonoSolAt S r m) : HasMonoSolAt S r n := by
  rw [hasMonoSolAt_iff] at hm ⊢
  refine ⟨hm.1.trans hmn, fun χ ↦ ?_⟩
  obtain ⟨x, hxS, hxc⟩ := hm.2 fun y ↦ χ ⟨y.val, y.property.1, y.property.2.trans hmn⟩
  rw [isMonoTuple_iff] at hxc
  obtain ⟨c, hxc⟩ := hxc
  refine ⟨fun i ↦ ⟨(x i).val, (x i).property.1, (x i).property.2.trans hmn⟩, ?_,
    isMonoTuple_iff.mpr ⟨c, hxc⟩⟩
  have heq : toPNatVec (fun i ↦ (⟨(x i).val, (x i).property.1, (x i).property.2.trans hmn⟩ :
      {k : ℕ // 1 ≤ k ∧ k ≤ n})) = toPNatVec x := by
    ext i
    exact PNat.eq (by simp [toPNatVec_def])
  rwa [heq]

/-- Upward monotonicity of `HasZeroSumSolAt` in the interval endpoint `n`. -/
theorem HasZeroSumSolAt.mono_nat {ι : Type*} [Fintype ι] {S : Set (ι → ℕ+)} {r m n : ℕ}
    (hmn : m ≤ n) (hm : HasZeroSumSolAt S r m) : HasZeroSumSolAt S r n := by
  rw [hasZeroSumSolAt_iff] at hm ⊢
  refine ⟨hm.1.trans hmn, fun χ ↦ ?_⟩
  obtain ⟨x, hxS, hxz⟩ := hm.2 fun y ↦ χ ⟨y.val, y.property.1, y.property.2.trans hmn⟩
  rw [isZeroSumTuple_iff] at hxz
  refine ⟨fun i ↦ ⟨(x i).val, (x i).property.1, (x i).property.2.trans hmn⟩, ?_,
    isZeroSumTuple_iff.mpr hxz⟩
  have heq : toPNatVec (fun i ↦ (⟨(x i).val, (x i).property.1, (x i).property.2.trans hmn⟩ :
      {k : ℕ // 1 ≤ k ∧ k ≤ n})) = toPNatVec x := by
    ext i
    exact PNat.eq (by simp [toPNatVec_def])
  rwa [heq]

/-- Every classical Rado number in `ℕ∞` is at least `1`. -/
theorem one_le_radoNumber {ι : Type*} (S : Set (ι → ℕ+)) (r : ℕ) :
    (1 : ℕ∞) ≤ radoNumber S r := by
  rw [radoNumber_def, le_sInf_iff]
  rintro _ ⟨n, hn, rfl⟩
  exact Nat.one_le_cast.mpr (hasMonoSolAt_iff.mp hn).1

/-- Every zero-sum Rado number in `ℕ∞` is at least `1`. -/
theorem one_le_zeroSumRadoNumber {ι : Type*} [Fintype ι] (S : Set (ι → ℕ+)) (r : ℕ) :
    (1 : ℕ∞) ≤ zeroSumRadoNumber S r := by
  rw [zeroSumRadoNumber_def, le_sInf_iff]
  rintro _ ⟨n, hn, rfl⟩
  exact Nat.one_le_cast.mpr (hasZeroSumSolAt_iff.mp hn).1

/-- Upper-bound characterization `radoNumber S r ≤ n ↔ HasMonoSolAt S r n`. -/
theorem radoNumber_le_iff {ι : Type*} {S : Set (ι → ℕ+)} {r n : ℕ} :
    radoNumber S r ≤ (n : ℕ∞) ↔ HasMonoSolAt S r n := by
  constructor
  · intro hle
    by_contra hnot
    have hgt : ((n + 1 : ℕ) : ℕ∞) ≤ radoNumber S r := by
      rw [radoNumber_def, le_sInf_iff]
      rintro _ ⟨m, hm, rfl⟩
      exact Nat.cast_le.mpr (Nat.lt_of_not_ge fun hmn ↦ hnot (hm.mono_nat hmn))
    have : (n + 1 : ℕ) ≤ n := Nat.cast_le.mp (hgt.trans hle)
    omega
  · intro hn
    rw [radoNumber_def]
    exact sInf_le ⟨n, hn, rfl⟩

/-- Strict lower-bound characterization `n < radoNumber S r ↔ ¬ HasMonoSolAt S r n`. -/
theorem lt_radoNumber_iff {ι : Type*} {S : Set (ι → ℕ+)} {r n : ℕ} :
    (n : ℕ∞) < radoNumber S r ↔ ¬ HasMonoSolAt S r n := by
  rw [← not_le, radoNumber_le_iff]

/-- Finiteness characterization `radoNumber S r ≠ ⊤ ↔ ∃ n, HasMonoSolAt S r n`. -/
theorem radoNumber_ne_top_iff {ι : Type*} {S : Set (ι → ℕ+)} {r : ℕ} :
    radoNumber S r ≠ ⊤ ↔ ∃ n : ℕ, HasMonoSolAt S r n := by
  rw [radoNumber_def, ne_eq, sInf_eq_top]
  simp

/-- Exact integer-value characterization of `radoNumber S r = n`. -/
theorem radoNumber_eq_coe_iff {ι : Type*} {S : Set (ι → ℕ+)} {r n : ℕ} :
    radoNumber S r = (n : ℕ∞) ↔ HasMonoSolAt S r n ∧ ∀ m < n, ¬ HasMonoSolAt S r m := by
  constructor
  · intro heq
    refine ⟨radoNumber_le_iff.mp (le_of_eq heq), fun m hm ↦ lt_radoNumber_iff.mp ?_⟩
    rw [heq]
    exact Nat.cast_lt.mpr hm
  · rintro ⟨hn, hmin⟩
    apply le_antisymm (radoNumber_le_iff.mpr hn)
    rw [radoNumber_def, le_sInf_iff]
    rintro _ ⟨m, hm, rfl⟩
    exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦ hmin m hlt hm)

/-- Two-point characterization `radoNumber S r = n` for `2 ≤ n` via `n` and `n - 1`. -/
theorem radoNumber_eq_coe_iff_of_two_le {ι : Type*} {S : Set (ι → ℕ+)} {r n : ℕ} (hn : 2 ≤ n) :
    radoNumber S r = (n : ℕ∞) ↔ HasMonoSolAt S r n ∧ ¬ HasMonoSolAt S r (n - 1) := by
  rw [radoNumber_eq_coe_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h (n - 1) (by omega), fun h m hm hmono ↦ ?_⟩
  exact h (hmono.mono_nat (by omega))

/-- Characterization `radoNumber S r = 1 ↔ HasMonoSolAt S r 1`. -/
theorem radoNumber_eq_one_iff {ι : Type*} {S : Set (ι → ℕ+)} {r : ℕ} :
    radoNumber S r = 1 ↔ HasMonoSolAt S r 1 := by
  simpa using (radoNumber_eq_coe_iff (S := S) (r := r) (n := 1)).trans
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun m hm hmono ↦ by
      have := (hasMonoSolAt_iff.mp hmono).1; omega⟩⟩

/-- Upper-bound characterization `zeroSumRadoNumber S r ≤ n ↔ HasZeroSumSolAt S r n`. -/
theorem zeroSumRadoNumber_le_iff {ι : Type*} [Fintype ι] {S : Set (ι → ℕ+)} {r n : ℕ} :
    zeroSumRadoNumber S r ≤ (n : ℕ∞) ↔ HasZeroSumSolAt S r n := by
  constructor
  · intro hle
    by_contra hnot
    have hgt : ((n + 1 : ℕ) : ℕ∞) ≤ zeroSumRadoNumber S r := by
      rw [zeroSumRadoNumber_def, le_sInf_iff]
      rintro _ ⟨m, hm, rfl⟩
      exact Nat.cast_le.mpr (Nat.lt_of_not_ge fun hmn ↦ hnot (hm.mono_nat hmn))
    have : (n + 1 : ℕ) ≤ n := Nat.cast_le.mp (hgt.trans hle)
    omega
  · intro hn
    rw [zeroSumRadoNumber_def]
    exact sInf_le ⟨n, hn, rfl⟩

/-- Strict lower-bound characterization `n < zeroSumRadoNumber S r ↔ ¬ HasZeroSumSolAt S r n`. -/
theorem lt_zeroSumRadoNumber_iff {ι : Type*} [Fintype ι] {S : Set (ι → ℕ+)} {r n : ℕ} :
    (n : ℕ∞) < zeroSumRadoNumber S r ↔ ¬ HasZeroSumSolAt S r n := by
  rw [← not_le, zeroSumRadoNumber_le_iff]

/-- Finiteness characterization `zeroSumRadoNumber S r ≠ ⊤ ↔ ∃ n, HasZeroSumSolAt S r n`. -/
theorem zeroSumRadoNumber_ne_top_iff {ι : Type*} [Fintype ι] {S : Set (ι → ℕ+)} {r : ℕ} :
    zeroSumRadoNumber S r ≠ ⊤ ↔ ∃ n : ℕ, HasZeroSumSolAt S r n := by
  rw [zeroSumRadoNumber_def, ne_eq, sInf_eq_top]
  simp

/-- Exact integer-value characterization of `zeroSumRadoNumber S r = n`. -/
theorem zeroSumRadoNumber_eq_coe_iff {ι : Type*} [Fintype ι] {S : Set (ι → ℕ+)} {r n : ℕ} :
    zeroSumRadoNumber S r = (n : ℕ∞) ↔
      HasZeroSumSolAt S r n ∧ ∀ m < n, ¬ HasZeroSumSolAt S r m := by
  constructor
  · intro heq
    refine ⟨zeroSumRadoNumber_le_iff.mp (le_of_eq heq), fun m hm ↦ lt_zeroSumRadoNumber_iff.mp ?_⟩
    rw [heq]
    exact Nat.cast_lt.mpr hm
  · rintro ⟨hn, hmin⟩
    apply le_antisymm (zeroSumRadoNumber_le_iff.mpr hn)
    rw [zeroSumRadoNumber_def, le_sInf_iff]
    rintro _ ⟨m, hm, rfl⟩
    exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦ hmin m hlt hm)

/-- Two-point characterization `zeroSumRadoNumber S r = n` for `2 ≤ n` via `n` and `n - 1`. -/
theorem zeroSumRadoNumber_eq_coe_iff_of_two_le {ι : Type*} [Fintype ι] {S : Set (ι → ℕ+)}
    {r n : ℕ} (hn : 2 ≤ n) :
    zeroSumRadoNumber S r = (n : ℕ∞) ↔ HasZeroSumSolAt S r n ∧ ¬ HasZeroSumSolAt S r (n - 1) := by
  rw [zeroSumRadoNumber_eq_coe_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h (n - 1) (by omega), fun h m hm hz ↦ ?_⟩
  exact h (hz.mono_nat (by omega))

/-- Characterization `zeroSumRadoNumber S r = 1 ↔ HasZeroSumSolAt S r 1`. -/
theorem zeroSumRadoNumber_eq_one_iff {ι : Type*} [Fintype ι] {S : Set (ι → ℕ+)} {r : ℕ} :
    zeroSumRadoNumber S r = 1 ↔ HasZeroSumSolAt S r 1 := by
  simpa using (zeroSumRadoNumber_eq_coe_iff (S := S) (r := r) (n := 1)).trans
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun m hm hz ↦ by
      have := (hasZeroSumSolAt_iff.mp hz).1; omega⟩⟩

/-- Coordinate reindexing along `e : ι' ≃ ι` preserves `radoNumber`. -/
theorem radoNumber_reindex {ι ι' : Type*} (e : ι' ≃ ι) (S : Set (ι → ℕ+)) (r : ℕ) :
    radoNumber {y : ι' → ℕ+ | (y ∘ e.symm) ∈ S} r = radoNumber S r := by
  have hequiv : ∀ n : ℕ,
      HasMonoSolAt {y : ι' → ℕ+ | (y ∘ e.symm) ∈ S} r n ↔ HasMonoSolAt S r n := by
    intro n
    simp only [hasMonoSolAt_iff]
    refine and_congr_right fun _ ↦ ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
    · obtain ⟨y, hyS, hyM⟩ := h χ
      refine ⟨y ∘ e.symm, ?_, hyM.comp_right e.symm⟩
      have : toPNatVec (y ∘ e.symm) = toPNatVec y ∘ e.symm := by
        ext i; exact PNat.eq rfl
      rwa [this]
    · obtain ⟨x, hxS, hxM⟩ := h χ
      refine ⟨x ∘ e, ?_, hxM.comp_right e⟩
      change (toPNatVec (x ∘ e) ∘ e.symm) ∈ S
      have : toPNatVec (x ∘ e) ∘ e.symm = toPNatVec x := by
        ext i
        apply PNat.eq
        change (x (e (e.symm i))).val = (x i).val
        rw [e.apply_symm_apply]
      rwa [this]
  simp only [radoNumber_def, hequiv]

/-- Coordinate reindexing along `e : ι' ≃ ι` preserves `zeroSumRadoNumber`. -/
theorem zeroSumRadoNumber_reindex {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (S : Set (ι → ℕ+)) (r : ℕ) :
    zeroSumRadoNumber {y : ι' → ℕ+ | (y ∘ e.symm) ∈ S} r = zeroSumRadoNumber S r := by
  have hequiv : ∀ n : ℕ,
      HasZeroSumSolAt {y : ι' → ℕ+ | (y ∘ e.symm) ∈ S} r n ↔ HasZeroSumSolAt S r n := by
    intro n
    simp only [hasZeroSumSolAt_iff]
    refine and_congr_right fun _ ↦ ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
    · obtain ⟨y, hyS, hyZ⟩ := h χ
      refine ⟨y ∘ e.symm, ?_, ?_⟩
      · have : toPNatVec (y ∘ e.symm) = toPNatVec y ∘ e.symm := by
          ext i; exact PNat.eq rfl
        rwa [this]
      · rw [isZeroSumTuple_iff] at hyZ ⊢
        have hsum : (∑ i : ι, (χ ((y ∘ e.symm) i)).val) = ∑ i : ι', (χ (y i)).val :=
          e.symm.sum_comp (fun i : ι' ↦ (χ (y i)).val)
        rwa [hsum]
    · obtain ⟨x, hxS, hxZ⟩ := h χ
      refine ⟨x ∘ e, ?_, ?_⟩
      · change (toPNatVec (x ∘ e) ∘ e.symm) ∈ S
        have : toPNatVec (x ∘ e) ∘ e.symm = toPNatVec x := by
          ext i
          apply PNat.eq
          change (x (e (e.symm i))).val = (x i).val
          rw [e.apply_symm_apply]
        rwa [this]
      · rw [isZeroSumTuple_iff] at hxZ ⊢
        have hsum : (∑ i : ι', (χ ((x ∘ e) i)).val) = ∑ i : ι, (χ (x i)).val :=
          e.sum_comp (fun i : ι ↦ (χ (x i)).val)
        rwa [hsum]
  simp only [zeroSumRadoNumber_def, hequiv]

/-- Coordinate reindexing along `e : ι' ≃ ι` preserves `AdmitsEGZ`. -/
theorem admitsEGZ_reindex_iff {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (S : Set (ι → ℕ+)) :
    AdmitsEGZ {y : ι' → ℕ+ | (y ∘ e.symm) ∈ S} ↔ AdmitsEGZ S := by
  simp only [admitsEGZ_iff, radoNumber_reindex e S 2, Fintype.card_congr e,
    zeroSumRadoNumber_reindex e S (Fintype.card ι)]

/-- Enlarging the solution set `S ⊆ T` decreases or preserves `radoNumber`. -/
theorem radoNumber_anti_left {ι : Type*} {S T : Set (ι → ℕ+)} (hST : S ⊆ T) (r : ℕ) :
    radoNumber T r ≤ radoNumber S r := by
  conv_rhs => rw [radoNumber_def]
  rw [le_sInf_iff]
  rintro _ ⟨n, hn, rfl⟩
  rw [hasMonoSolAt_iff] at hn
  exact radoNumber_le_iff.mpr ⟨hn.1, fun χ ↦ let ⟨x, hxS, hxM⟩ := hn.2 χ; ⟨x, hST hxS, hxM⟩⟩

/-- Increasing the color count `1 ≤ r₁ ≤ r₂` increases or preserves `radoNumber`. -/
theorem radoNumber_mono_right {ι : Type*} (S : Set (ι → ℕ+)) {r₁ r₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr : r₁ ≤ r₂) :
    radoNumber S r₁ ≤ radoNumber S r₂ := by
  conv_rhs => rw [radoNumber_def]
  rw [le_sInf_iff]
  rintro _ ⟨n, hn, rfl⟩
  rw [hasMonoSolAt_iff] at hn
  refine radoNumber_le_iff.mpr (hasMonoSolAt_iff.mpr ⟨hn.1, fun χ ↦ ?_⟩)
  obtain ⟨x, hxS, hxc⟩ := hn.2 fun m ↦ ⟨(χ m).val, lt_of_lt_of_le (χ m).isLt hr⟩
  rw [isMonoTuple_iff] at hxc
  obtain ⟨c, hxc⟩ := hxc
  let c₀ : Fin r₁ := if hc : c.val < r₁ then ⟨c.val, hc⟩ else ⟨0, hr₁⟩
  refine ⟨x, hxS, isMonoTuple_iff.mpr ⟨c₀, fun i ↦ ?_⟩⟩
  have hci : (χ (x i)).val = c.val := congrArg Fin.val (hxc i)
  have hlt : c.val < r₁ := hci ▸ (χ (x i)).isLt
  apply Fin.ext
  simp [c₀, hlt, hci]

/-- First Bialostocki–Bialostocki–Schaal inequality: for any system `S` in `k ≥ 1` variables
(`k = Fintype.card ι`), `R(S, 2) ≤ R(S, ℤ/kℤ)`. -/
theorem radoNumber_two_le_zeroSumRadoNumber {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Set (ι → ℕ+)) :
    radoNumber S 2 ≤ zeroSumRadoNumber S (Fintype.card ι) := by
  conv_rhs => rw [zeroSumRadoNumber_def]
  rw [le_sInf_iff]
  rintro _ ⟨n, hn, rfl⟩
  rw [hasZeroSumSolAt_iff] at hn
  refine radoNumber_le_iff.mpr (hasMonoSolAt_iff.mpr ⟨hn.1, fun χ ↦ ?_⟩)
  by_cases hk : 2 ≤ Fintype.card ι
  · obtain ⟨x, hxS, hxZ⟩ :=
      hn.2 fun m ↦ ⟨(χ m).val, lt_of_lt_of_le (χ m).isLt hk⟩
    exact ⟨x, hxS, isMonoTuple_of_isZeroSumTuple_two hk hxZ⟩
  · have hk1 : Fintype.card ι = 1 := by
      have hpos : 0 < Fintype.card ι := Fintype.card_pos
      omega
    have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨x, hxS, -⟩ := hn.2 fun _ ↦ ⟨0, by omega⟩
    exact ⟨x, hxS, isMonoTuple_iff.mpr ⟨χ (x i₀), fun i ↦ congrArg (χ ∘ x) (hsub.elim i i₀)⟩⟩

/-- Second Bialostocki–Bialostocki–Schaal inequality: for any system `S` in `k` variables
(`k = Fintype.card ι`), `R(S, ℤ/kℤ) ≤ R(S, k)`. -/
theorem zeroSumRadoNumber_le_radoNumber {ι : Type*} [Fintype ι] (S : Set (ι → ℕ+)) :
    zeroSumRadoNumber S (Fintype.card ι) ≤ radoNumber S (Fintype.card ι) := by
  conv_rhs => rw [radoNumber_def]
  rw [le_sInf_iff]
  rintro _ ⟨n, hn, rfl⟩
  rw [hasMonoSolAt_iff] at hn
  refine zeroSumRadoNumber_le_iff.mpr (hasZeroSumSolAt_iff.mpr ⟨hn.1, fun χ ↦ ?_⟩)
  obtain ⟨x, hxS, hxM⟩ := hn.2 χ
  exact ⟨x, hxS, IsZeroSumTuple.of_isMonoTuple rfl hxM⟩

/-- Characterization of `AdmitsEGZ S` via a common finite natural value `n : ℕ`. -/
theorem admitsEGZ_iff_exists_nat {ι : Type*} [Fintype ι] {S : Set (ι → ℕ+)} :
    AdmitsEGZ S ↔
      ∃ n : ℕ, radoNumber S 2 = (n : ℕ∞) ∧ zeroSumRadoNumber S (Fintype.card ι) = (n : ℕ∞) := by
  rw [admitsEGZ_iff]
  constructor
  · rintro ⟨h2, _, heq⟩
    rcases ENat.ne_top_iff_exists.mp h2 with ⟨n, hn⟩
    exact ⟨n, hn.symm, heq.symm.trans hn.symm⟩
  · rintro ⟨n, hn2, hnz⟩
    exact ⟨hn2 ▸ ENat.natCast_ne_top n, hnz ▸ ENat.natCast_ne_top n, hn2.trans hnz.symm⟩

/-- Sufficient condition for `AdmitsEGZ S` from matching finite integer values. -/
theorem admitsEGZ_of_eq_coe {ι : Type*} [Fintype ι] {S : Set (ι → ℕ+)} {n : ℕ}
    (h2 : radoNumber S 2 = (n : ℕ∞))
    (hz : zeroSumRadoNumber S (Fintype.card ι) = (n : ℕ∞)) :
    AdmitsEGZ S :=
  admitsEGZ_iff_exists_nat.mpr ⟨n, h2, hz⟩

/-- Any strict inequality `radoNumber S 2 < zeroSumRadoNumber S k` refutes `AdmitsEGZ S`. -/
theorem not_admitsEGZ_of_lt {ι : Type*} [Fintype ι] {S : Set (ι → ℕ+)}
    (hlt : radoNumber S 2 < zeroSumRadoNumber S (Fintype.card ι)) :
    ¬ AdmitsEGZ S :=
  fun h ↦ ne_of_lt hlt (admitsEGZ_iff.mp h).2.2

end RadoNumbers

end Combinatorics
