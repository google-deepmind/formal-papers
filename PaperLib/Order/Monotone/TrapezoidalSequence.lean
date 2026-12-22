module

public import PaperLib.Order.Monotone.UnimodalSequence

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Trapezoidal Finite Sequences

This module develops order-theoretic properties of trapezoidal finite sequences
`a : Fin m → R` valued in a preordered type `R` with a distinguished zero element:

- Definition of `IsTrapezoidalFin`, definitional lemma `isTrapezoidalFin_def`, and unfolding
  characterization `isTrapezoidalFin_iff`.
- Entrywise strict positivity (`IsTrapezoidalFin.pos`) and unimodality
  (`IsTrapezoidalFin.isUnimodalFin`), proving that every trapezoidal finite sequence is unimodal
  with peak at `⌊(m - 1) / 2⌋`.
- Index-reversal symmetry (`isTrapezoidalFin_comp_rev_iff`) and the symmetric odd-length
  criterion (`IsTrapezoidalFin.of_symmetric_strictMono_half`).
- Positive (`isTrapezoidalFin_example_fin4`) and negative (`not_isTrapezoidalFin_valley_fin3`)
  benchmark witnesses on `ℕ`.

## Main declarations

- `IsTrapezoidalFin`, `isTrapezoidalFin_def`, `isTrapezoidalFin_iff`: trapezoidal finite sequences
  `Fin m → R`.
- `IsTrapezoidalFin.pos`, `IsTrapezoidalFin.isUnimodalFin`: positivity and unimodality of
  trapezoidal finite sequences.
- `isTrapezoidalFin_comp_rev_iff`, `IsTrapezoidalFin.of_symmetric_strictMono_half`: reversal
  invariance and symmetric odd-length construction.
- `isTrapezoidalFin_example_fin4`, `not_isTrapezoidalFin_valley_fin3`: nontrivial positive and
  negative witnesses.

## References

* Mark E. AlSukaiti, Nafaa Chbili, *Alexander and Jones Polynomials of weaving 3-braid links and
  Whitney rank polynomials of Lucas lattice*, arXiv:2303.11398 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

section Trapezoidal

variable {R : Type*} [Zero R] [Preorder R] {m : ℕ}

/-- A finite sequence $a : \mathrm{Fin}\, m \to R$ is **trapezoidal** if every entry is strictly
positive and there exists a plateau half-width $r$ ($2r < m$) such that $a$ strictly increases up
to $\lfloor (m - 1)/2 \rfloor - r$, is constant on
$[\lfloor (m - 1)/2 \rfloor - r, \lfloor m/2 \rfloor + r]$, and strictly decreases from
$\lfloor m/2 \rfloor + r$ onwards. -/
def IsTrapezoidalFin (a : Fin m → R) : Prop :=
  (∀ i : Fin m, 0 < a i) ∧
    ∃ r : ℕ, 2 * r < m ∧
      (∀ i j : Fin m, i < j → (j : ℕ) ≤ (m - 1) / 2 - r → a i < a j) ∧
      (∀ i j : Fin m, (m - 1) / 2 - r ≤ (i : ℕ) → i ≤ j → (j : ℕ) ≤ m / 2 + r → a i = a j) ∧
      (∀ i j : Fin m, m / 2 + r ≤ (i : ℕ) → i < j → a j < a i)

/-- Definitional equation for `IsTrapezoidalFin`. -/
lemma isTrapezoidalFin_def (a : Fin m → R) :
    IsTrapezoidalFin a =
      ((∀ i : Fin m, 0 < a i) ∧
        ∃ r : ℕ, 2 * r < m ∧
          (∀ i j : Fin m, i < j → (j : ℕ) ≤ (m - 1) / 2 - r → a i < a j) ∧
          (∀ i j : Fin m, (m - 1) / 2 - r ≤ (i : ℕ) → i ≤ j → (j : ℕ) ≤ m / 2 + r → a i = a j) ∧
          (∀ i j : Fin m, m / 2 + r ≤ (i : ℕ) → i < j → a j < a i)) :=
  rfl

/-- Characterization of `IsTrapezoidalFin`. -/
@[simp, grind =]
lemma isTrapezoidalFin_iff {a : Fin m → R} :
    IsTrapezoidalFin a ↔
      (∀ i : Fin m, 0 < a i) ∧
        ∃ r : ℕ, 2 * r < m ∧
          (∀ i j : Fin m, i < j → (j : ℕ) ≤ (m - 1) / 2 - r → a i < a j) ∧
          (∀ i j : Fin m, (m - 1) / 2 - r ≤ (i : ℕ) → i ≤ j → (j : ℕ) ≤ m / 2 + r → a i = a j) ∧
          (∀ i j : Fin m, m / 2 + r ≤ (i : ℕ) → i < j → a j < a i) :=
  Iff.rfl

/-- Every entry of a trapezoidal finite sequence is strictly positive. -/
theorem IsTrapezoidalFin.pos {a : Fin m → R} (h : IsTrapezoidalFin a) (i : Fin m) : 0 < a i :=
  h.1 i

/-- Every trapezoidal finite sequence is unimodal (`IsUnimodalFin`), attaining its peak at
$\lfloor (m - 1)/2 \rfloor$. -/
theorem IsTrapezoidalFin.isUnimodalFin {a : Fin m → R} (h : IsTrapezoidalFin a) :
    IsUnimodalFin a := by
  cases m with
  | zero =>
    obtain ⟨_, r, hr, _⟩ := h
    omega
  | succ m =>
    obtain ⟨_, r, hr, hinc, hplat, hdec⟩ := h
    let k : Fin (m + 1) := ⟨m / 2, by omega⟩
    have hkl : m / 2 - r ≤ (k : ℕ) := by dsimp [k]; omega
    have hkr : (k : ℕ) ≤ (m + 1) / 2 + r := by dsimp [k]; omega
    refine ⟨k, fun i j hij hjk ↦ ?_, fun i j hki hij ↦ ?_⟩
    · rcases eq_or_lt_of_le hij with rfl | hij'
      · exact le_rfl
      · by_cases hj_left : (j : ℕ) ≤ m / 2 - r
        · exact (hinc i j hij' (by simpa using hj_left)).le
        · have hj_plat : m / 2 - r ≤ (j : ℕ) := by omega
          have hjk_eq : a j = a k := hplat j k (by simpa using hj_plat) hjk hkr
          by_cases hi_left : (i : ℕ) ≤ m / 2 - r
          · let p : Fin (m + 1) := ⟨m / 2 - r, by omega⟩
            have hip_eq_or_lt : i = p ∨ i < p := by
              rcases eq_or_lt_of_le hi_left with hi_eq | hi_lt
              · exact Or.inl (Fin.ext hi_eq)
              · exact Or.inr (Fin.lt_def.mpr hi_lt)
            have hpk_le : p ≤ k := by dsimp [p, k]; omega
            have hpk : a p = a k := hplat p k (by simp [p]) hpk_le hkr
            rcases hip_eq_or_lt with h_eq | hip
            · rw [h_eq, hjk_eq, hpk]
            · exact (hinc i p hip (by simp [p])).le.trans (by rw [hpk, hjk_eq])
          · have hi_plat : m / 2 - r ≤ (i : ℕ) := by omega
            have hik_eq : a i = a k := hplat i k (by simpa using hi_plat) (hij.trans hjk) hkr
            rw [hik_eq, hjk_eq]
    · rcases eq_or_lt_of_le hij with rfl | hij'
      · exact le_rfl
      · by_cases hi_right : (m + 1) / 2 + r ≤ (i : ℕ)
        · exact (hdec i j hi_right hij').le
        · have hik_plat : (i : ℕ) ≤ (m + 1) / 2 + r := by omega
          have hik_eq : a k = a i := hplat k i (by simpa using hkl) hki hik_plat
          by_cases hj_right : (m + 1) / 2 + r ≤ (j : ℕ)
          · let q : Fin (m + 1) := ⟨(m + 1) / 2 + r, by omega⟩
            have hqj_eq_or_lt : q = j ∨ q < j := by
              rcases eq_or_lt_of_le hj_right with hj_eq | hj_lt
              · exact Or.inl (Fin.ext hj_eq)
              · exact Or.inr (Fin.lt_def.mpr hj_lt)
            have hkq_le : k ≤ q := by dsimp [k, q]; omega
            have hkq : a k = a q := hplat k q (by simpa using hkl) hkq_le (by simp [q])
            rcases hqj_eq_or_lt with h_eq | hqj
            · rw [← h_eq, ← hik_eq, hkq]
            · exact (hdec q j (by simp [q]) hqj).le.trans (by rw [← hkq, hik_eq])
          · have hj_plat : (j : ℕ) ≤ (m + 1) / 2 + r := by omega
            have hjk_eq : a k = a j := hplat k j (by simpa using hkl) (hki.trans hij) hj_plat
            rw [← hik_eq, hjk_eq]

/-- Reversing a finite sequence via `Fin.rev` preserves and reflects `IsTrapezoidalFin`. -/
theorem isTrapezoidalFin_comp_rev_iff {a : Fin m → R} :
    IsTrapezoidalFin (a ∘ Fin.rev) ↔ IsTrapezoidalFin a := by
  have aux : ∀ b : Fin m → R, IsTrapezoidalFin b → IsTrapezoidalFin (b ∘ Fin.rev) := by
    intro b ⟨hpos, r, hr, hinc, hplat, hdec⟩
    refine ⟨fun i ↦ hpos i.rev, r, hr, ?_, ?_, ?_⟩
    · intro i j hij hj
      have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
      have hi_bound : m / 2 + r ≤ (j.rev : ℕ) := by simp [Fin.rev]; omega
      exact hdec j.rev i.rev hi_bound hrev
    · intro i j hi hij hj
      have hi' : (m - 1) / 2 - r ≤ (j.rev : ℕ) := by simp [Fin.rev]; omega
      have hj' : (i.rev : ℕ) ≤ m / 2 + r := by simp [Fin.rev]; omega
      exact (hplat j.rev i.rev hi' (Fin.rev_le_rev.mpr hij) hj').symm
    · intro i j hi hij
      have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
      have hj_bound : (i.rev : ℕ) ≤ (m - 1) / 2 - r := by simp [Fin.rev]; omega
      exact hinc j.rev i.rev hrev hj_bound
  exact ⟨fun h ↦ (funext fun i ↦ by simp : (a ∘ Fin.rev) ∘ Fin.rev = a) ▸ aux (a ∘ Fin.rev) h,
    aux a⟩

/-- A symmetric odd-length sequence $a : \mathrm{Fin}\, (2n + 1) \to R$ with positive initial term
and strictly increasing left half $a_0 < a_1 < \dots < a_n$ is trapezoidal with plateau half-width
$r = 0$. -/
theorem IsTrapezoidalFin.of_symmetric_strictMono_half {n : ℕ} {a : Fin (2 * n + 1) → R}
    (hsym : ∀ (k : ℕ) (hk : k ≤ 2 * n), a ⟨2 * n - k, by omega⟩ = a ⟨k, by omega⟩)
    (h0 : 0 < a ⟨0, by omega⟩)
    (hstep : ∀ (k : ℕ) (hk : k < n), a ⟨k, by omega⟩ < a ⟨k + 1, by omega⟩) :
    IsTrapezoidalFin a := by
  have hmono : ∀ (i j : ℕ) (hij : i < j) (hj : j ≤ n), a ⟨i, by omega⟩ < a ⟨j, by omega⟩ := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hij'
      · exact hstep i (by omega)
      · exact (ih hij' (by omega)).trans (hstep j (by omega))
  refine ⟨fun i ↦ ?_, 0, by omega, ?_, ?_, ?_⟩
  · by_cases hi : (i : ℕ) ≤ n
    · rcases eq_or_lt_of_le (Nat.zero_le (i : ℕ)) with hi0 | hipos
      · have : i = ⟨0, by omega⟩ := Fin.ext hi0.symm
        rwa [this]
      · exact h0.trans (hmono 0 i hipos hi)
    · have hi' : 2 * n - (i : ℕ) ≤ n := by omega
      have hrew : a i = a ⟨2 * n - (i : ℕ), by omega⟩ := by
        have := hsym (i : ℕ) (by omega)
        convert this.symm using 2
      rw [hrew]
      rcases eq_or_lt_of_le (Nat.zero_le (2 * n - (i : ℕ))) with h0' | hpos'
      · have : (⟨2 * n - (i : ℕ), by omega⟩ : Fin (2 * n + 1)) = ⟨0, by omega⟩ :=
          Fin.ext h0'.symm
        rwa [this]
      · exact h0.trans (hmono 0 (2 * n - (i : ℕ)) hpos' hi')
  · intro i j hij hj
    exact hmono i j hij (by omega)
  · intro i j hi hij hj
    simp only [Nat.sub_zero, Nat.add_zero] at hi hj
    have hmid1 : (2 * n + 1 - 1) / 2 = n := by omega
    have hmid2 : (2 * n + 1) / 2 = n := by omega
    rw [hmid1] at hi
    rw [hmid2] at hj
    have hij_eq : i = j := by ext; omega
    rw [hij_eq]
  · intro i j hi hij
    simp only [Nat.add_zero] at hi
    have hi_sym : a i = a ⟨2 * n - (i : ℕ), by omega⟩ := by
      have := hsym (i : ℕ) (by omega)
      convert this.symm using 2
    have hj_sym : a j = a ⟨2 * n - (j : ℕ), by omega⟩ := by
      have := hsym (j : ℕ) (by omega)
      convert this.symm using 2
    rw [hi_sym, hj_sym]
    exact hmono (2 * n - (j : ℕ)) (2 * n - (i : ℕ)) (by omega) (by omega)

/-- Positive witness: `(1, 2, 2, 1)` is trapezoidal with plateau half-width `r = 0`. -/
theorem isTrapezoidalFin_example_fin4 : IsTrapezoidalFin (![1, 2, 2, 1] : Fin 4 → ℕ) := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, 0, by decide, ?_, ?_, ?_⟩
  · intro i j; revert i j; decide
  · intro i j; revert i j; decide
  · intro i j; revert i j; decide

/-- Negative witness: the valley `(2, 1, 2)` is not trapezoidal. -/
theorem not_isTrapezoidalFin_valley_fin3 : ¬ IsTrapezoidalFin (![2, 1, 2] : Fin 3 → ℕ) := by
  rintro ⟨_, r, hr, hinc, hplat, hdec⟩
  rcases r with _ | r
  · have h01 : (![2, 1, 2] : Fin 3 → ℕ) 0 < (![2, 1, 2] : Fin 3 → ℕ) 1 :=
      hinc 0 1 (by decide) (by decide)
    norm_num at h01
  · have h01 : (![2, 1, 2] : Fin 3 → ℕ) 0 = (![2, 1, 2] : Fin 3 → ℕ) 1 :=
      hplat 0 1 (by simp) (by decide) (by omega)
    norm_num at h01

end Trapezoidal
