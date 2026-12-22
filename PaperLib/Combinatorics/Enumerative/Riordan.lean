module

public import PaperLib.Combinatorics.Enumerative.Lukasiewicz

/-!
# Riordan Numbers, Riordan Paths, and the Motzkin--Riordan Identity

Combinatorial and recursive theory of the **Riordan numbers** `Nat.riordan` (OEIS A005043) and
**Riordan paths** `RiordanPath ℓ`, defined as Motzkin paths of length $\ell$ with no horizontal
steps at height~$0$.

## Main declarations

- `Nat.riordan`, `Nat.riordan_def`, `Nat.riordan_add_two`, `Nat.eq_riordan_of_rec`,
  `Nat.riordan_pos_of_two_le`, `Nat.motzkin_eq_riordan_add_riordan_succ`: Riordan numbers
  $R_0 = 1$, $R_1 = 0$, $R_{n + 2} = \sum_{k = 0}^{n} M_k R_{n - k}$, concrete evaluations for
  $2 \le n \le 7$, recurrence uniqueness, positivity for $n \ge 2$, and the Motzkin--Riordan sum
  identity $M_n = R_n + R_{n + 1}$.
- `Combinatorics.RiordanPath`, `Combinatorics.RiordanPath.ext`,
  `Combinatorics.RiordanPath.horizCountAt_zero`, `Combinatorics.RiordanPath.instUniqueZero`,
  `Combinatorics.RiordanPath.instIsEmptyOne`, `Combinatorics.RiordanPath.steps_zero_ne_zero`,
  `Combinatorics.RiordanPath.steps_zero_eq_one`, `Combinatorics.RiordanPath.nest`,
  `Combinatorics.RiordanPath.nest_val`, `Combinatorics.RiordanPath.decompEquiv`,
  `Combinatorics.card_riordanPath`: Riordan path carrier, boundary behavior, nesting, first-return
  bijection $\mathcal{R}_{n + 2} \simeq \bigsqcup_{k=0}^{n} \mathcal{M}_k \times
  \mathcal{R}_{n - k}$, and enumeration $|\mathcal{R}_\ell| = R_\ell$.
- `Combinatorics.motzkin_horizOne_not_mem_riordan`, `Combinatorics.RiordanPath.nestHorizOne`:
  separation and non-vacuity witnesses showing `(0) ∈ MotzkinPath 1 \ RiordanPath 1` and
  `(1, 0, -1) ∈ RiordanPath 3`.

## References

* Sen-Peng Eu, Tung-Shan Fu, Hsiang-Chun Hsu, *Meanders and Dyck-Path Billiards*,
  arXiv:2509.18981 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Riordan numbers, recurrence uniqueness, positivity, and Motzkin--Riordan identity -/

namespace Nat

/-- The `n`-th **Riordan number** $R_n$ (OEIS A005043), defined recursively by $R_0 = 1$,
$R_1 = 0$, and $R_{n + 2} = \sum_{k = 0}^{n} M_k R_{n - k}$. -/
def riordan : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 => ∑ k : Fin (n + 1), motzkin k * riordan (n - k)

/-- The zeroth Riordan number is `1`. -/
@[simp]
theorem riordan_zero : riordan 0 = 1 := by rw [riordan]

/-- The first Riordan number is `0`. -/
@[simp]
theorem riordan_one : riordan 1 = 0 := by rw [riordan]

/-- Two-step Motzkin--Riordan convolution recurrence for `Nat.riordan`:
$R_{n + 2} = \sum_{k = 0}^{n} M_k R_{n - k}$. -/
theorem riordan_add_two (n : ℕ) :
    riordan (n + 2) = ∑ k ∈ Finset.range (n + 1), motzkin k * riordan (n - k) := by
  rw [riordan, Fin.sum_univ_eq_sum_range (fun k ↦ motzkin k * riordan (n - k))]

/-- Pattern-matching characterization of `Nat.riordan`. -/
theorem riordan_def (n : ℕ) :
    riordan n =
      match n with
      | 0 => 1
      | 1 => 0
      | m + 2 => ∑ k ∈ Finset.range (m + 1), motzkin k * riordan (m - k) := by
  rcases n with _ | _ | m
  · exact riordan_zero
  · exact riordan_one
  · exact riordan_add_two m

/-- Small evaluation $R_2 = 1$. -/
theorem riordan_two : riordan 2 = 1 := by
  simp [riordan_add_two]

/-- Small evaluation $R_3 = 1$. -/
theorem riordan_three : riordan 3 = 1 := by
  simp [riordan_add_two, Finset.sum_range_succ]

/-- Small evaluation $R_4 = 3$. -/
theorem riordan_four : riordan 4 = 3 := by
  simp [riordan_add_two, Finset.sum_range_succ, motzkin_two]

/-- Small evaluation $R_5 = 6$. -/
theorem riordan_five : riordan 5 = 6 := by
  simp [riordan_add_two, Finset.sum_range_succ, motzkin_two, motzkin_three]

/-- Small evaluation $R_6 = 15$. -/
theorem riordan_six : riordan 6 = 15 := by
  simp [riordan_add_two, Finset.sum_range_succ, motzkin_two, motzkin_three, motzkin_four]

/-- Small evaluation $R_7 = 36$. -/
theorem riordan_seven : riordan 7 = 36 := by
  simp [riordan_add_two, Finset.sum_range_succ, motzkin_two, motzkin_three, motzkin_four,
    motzkin_five]

/-- Recurrence uniqueness for `Nat.riordan`: any sequence `f : ℕ → ℕ` satisfying `f 0 = 1`,
`f 1 = 0`, and `f (n + 2) = ∑ k ∈ Finset.range (n + 1), motzkin k * f (n - k)` agrees with
`Nat.riordan`. -/
theorem eq_riordan_of_rec {f : ℕ → ℕ} (h0 : f 0 = 1) (h1 : f 1 = 0)
    (hrec : ∀ n, f (n + 2) = ∑ k ∈ Finset.range (n + 1), motzkin k * f (n - k)) (n : ℕ) :
    f n = riordan n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | n
    · exact h0.trans riordan_zero.symm
    · exact h1.trans riordan_one.symm
    · rw [hrec, riordan_add_two]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [ih (n - k) (by omega)]

/-- Every Riordan number $R_n$ with $n \ge 2$ is strictly positive. -/
theorem riordan_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < riordan n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [riordan_add_two]
  have hle : motzkin m * riordan (m - m) ≤
      ∑ k ∈ Finset.range (m + 1), motzkin k * riordan (m - k) :=
    Finset.single_le_sum (f := fun k ↦ motzkin k * riordan (m - k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  rw [Nat.sub_self, riordan_zero, mul_one] at hle
  exact lt_of_lt_of_le (motzkin_pos m) hle

/-- **Motzkin--Riordan sum identity:** $M_n = R_n + R_{n + 1}$ for every $n \in \mathbb{N}$. -/
theorem motzkin_eq_riordan_add_riordan_succ (n : ℕ) :
    motzkin n = riordan n + riordan (n + 1) := by
  suffices h : ∀ m : ℕ, riordan m + riordan (m + 1) = motzkin m from (h n).symm
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simp [motzkin_zero, riordan_zero, riordan_one]
    · simp [motzkin_one, riordan_one, riordan_two]
    · calc
        riordan (m + 2) + riordan (m + 3)
            = (∑ k ∈ Finset.range (m + 1), motzkin k * riordan (m - k)) +
                ((∑ k ∈ Finset.range (m + 1), motzkin k * riordan (m + 1 - k)) +
                  motzkin (m + 1) * riordan 0) := by
          rw [riordan_add_two m, riordan_add_two (m + 1), Finset.sum_range_succ (n := m + 1),
            Nat.sub_self]
        _ = (∑ k ∈ Finset.range (m + 1), motzkin k * riordan (m - k) +
              ∑ k ∈ Finset.range (m + 1), motzkin k * riordan (m + 1 - k)) +
              motzkin (m + 1) := by
          rw [riordan_zero, mul_one, add_assoc]
        _ = motzkin (m + 1) +
              ∑ k ∈ Finset.range (m + 1),
                motzkin k * (riordan (m - k) + riordan (m - k + 1)) := by
          rw [add_comm _ (motzkin (m + 1)), ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          rw [show m + 1 - k = m - k + 1 by omega, mul_add]
        _ = motzkin (m + 1) + ∑ k ∈ Finset.range (m + 1), motzkin k * motzkin (m - k) := by
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          rw [ih (m - k) (by omega)]
        _ = motzkin (m + 2) := (motzkin_add_two m).symm

end Nat

/-! ### Riordan paths, first-return bijection, and enumeration -/

namespace Combinatorics

/-- A **Riordan path** of length `ℓ` is a Motzkin path of length `ℓ` having no horizontal step
`(1, 0)` starting at height `0`. -/
abbrev RiordanPath (ℓ : ℕ) : Type :=
  { p : MotzkinPath ℓ // p.val.horizCountAt 0 = 0 }

namespace RiordanPath

/-- Extensionality for `RiordanPath` via the underlying `MotzkinPath`. -/
@[ext]
theorem ext {ℓ : ℕ} {p q : RiordanPath ℓ} (h : p.val = q.val) : p = q :=
  Subtype.ext h

/-- A Riordan path has zero horizontal steps starting at height `0`. -/
@[simp, grind =]
theorem horizCountAt_zero {ℓ : ℕ} (r : RiordanPath ℓ) : r.val.val.horizCountAt 0 = 0 :=
  r.property

/-- There is a unique Riordan path of length `0`, namely the empty path. -/
instance instUniqueZero : Unique (RiordanPath 0) :=
  ⟨⟨⟨⟨LukasiewiczPath.empty, fun i ↦ Fin.elim0 i⟩, LukasiewiczPath.horizCountAt_empty 0⟩⟩,
    fun r ↦ RiordanPath.ext (MotzkinPath.ext (Subsingleton.elim r.val.val _))⟩

/-- There are no Riordan paths of length `1`, since the unique length-`1` Motzkin path `(0)` has a
horizontal step at height `0`. -/
instance instIsEmptyOne : IsEmpty (RiordanPath 1) :=
  ⟨fun r ↦ by
    have h1 : r.val.val = LukasiewiczPath.horizOne := Subsingleton.elim r.val.val _
    have h2 := r.horizCountAt_zero
    rw [h1, LukasiewiczPath.horizCountAt_horizOne] at h2
    simp at h2⟩

/-- Every Riordan path of length `n + 2` has nonzero initial step. -/
theorem steps_zero_ne_zero {n : ℕ} (r : RiordanPath (n + 2)) : r.val.val.steps 0 ≠ 0 := by
  intro h0
  have hcard := r.horizCountAt_zero
  rw [LukasiewiczPath.horizCountAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
  exact hcard (Finset.mem_univ (0 : Fin (n + 2))) ⟨by simp, h0⟩

/-- Every Riordan path of length `n + 2` begins with an up step `+1`. -/
theorem steps_zero_eq_one {n : ℕ} (r : RiordanPath (n + 2)) : r.val.val.steps 0 = 1 := by
  have hpref := r.val.val.prefix_nonneg 1 (by omega)
  rw [Fin.sum_univ_succ] at hpref
  have htail : (∑ i : Fin (n + 1),
      if (i.succ : ℕ) < 1 then r.val.val.steps i.succ else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by
      rw [Fin.val_succ] at h; omega
  rw [Fin.val_zero, ite_eq_left_iff.mpr (fun h ↦ absurd Nat.zero_lt_one h), htail,
    add_zero] at hpref
  have hle : r.val.val.steps 0 ≤ 1 := r.val.property 0
  have hne : r.val.val.steps 0 ≠ 0 := r.steps_zero_ne_zero
  omega

private theorem horizCountAt_nest_zero_eq {k : ℕ} (q : LukasiewiczPath k) :
    q.nest.horizCountAt 0 = 0 := by
  rw [LukasiewiczPath.horizCountAt_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ ⟨hht, hst⟩
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · rw [show i = 0 from Fin.ext hi0, LukasiewiczPath.steps_nest_zero] at hst
    omega
  · by_cases hik : (i : ℕ) ≤ k
    · have hp := q.prefixHeight_nest_succ (m := i.val - 1) (by omega)
      rw [show (i : ℕ) - 1 + 1 = i.val by omega] at hp
      omega
    · rw [show i = Fin.last (k + 1) from Fin.ext (by have := i.isLt; simp; omega),
        LukasiewiczPath.steps_nest_last] at hst
      omega

private theorem steps_nest_le_one {k : ℕ} (q : MotzkinPath k) (i : Fin (k + 2)) :
    q.val.nest.steps i ≤ 1 := by
  rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
  · rw [show i = 0 from Fin.ext hi0, LukasiewiczPath.steps_nest_zero]
  · by_cases hik : (i : ℕ) ≤ k
    · rw [show i = (⟨i.val - 1, by omega⟩ : Fin k).castSucc.succ from
          Fin.ext (by simp; omega), LukasiewiczPath.steps_nest_succ_castSucc]
      exact q.property _
    · rw [show i = Fin.last (k + 1) from Fin.ext (by have := i.isLt; simp; omega),
        LukasiewiczPath.steps_nest_last]
      omega

/-- Nest a Motzkin path `q` of length `k` inside an initial `+1` step and a final `-1` step,
producing a Riordan path of length `k + 2`. -/
def nest {k : ℕ} (q : MotzkinPath k) : RiordanPath (k + 2) :=
  ⟨⟨q.val.nest, by exact steps_nest_le_one q⟩, by exact horizCountAt_nest_zero_eq q.val⟩

/-- The underlying Łukasiewicz path of `RiordanPath.nest q` is `q.1.nest`. -/
@[simp]
theorem nest_val {k : ℕ} (q : MotzkinPath k) : (nest q).val.val = q.val.nest := rfl

private theorem cast_steps_append_left {ℓ₁ ℓ₂ ℓ : ℕ} (heq : ℓ₁ + ℓ₂ = ℓ)
    (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂) (i : Fin ℓ) (hi : (i : ℕ) < ℓ₁) :
    ((p.append q).cast heq).steps i = p.steps ⟨i.val, hi⟩ := by
  rw [LukasiewiczPath.cast_steps,
    show i.cast heq.symm = Fin.castAdd ℓ₂ ⟨i.val, hi⟩ from rfl,
    LukasiewiczPath.steps_append_castAdd]

private theorem cast_steps_append_right {ℓ₁ ℓ₂ ℓ : ℕ} (heq : ℓ₁ + ℓ₂ = ℓ)
    (p : LukasiewiczPath ℓ₁) (q : LukasiewiczPath ℓ₂) (i : Fin ℓ) (hi : ℓ₁ ≤ (i : ℕ)) :
    ((p.append q).cast heq).steps i = q.steps ⟨i.val - ℓ₁, by omega⟩ := by
  rw [LukasiewiczPath.cast_steps,
    show i.cast heq.symm = Fin.natAdd ℓ₁ ⟨i.val - ℓ₁, by omega⟩ from
      Fin.ext (by simp; omega), LukasiewiczPath.steps_append_natAdd]

/-- First-return decomposition equivalence for Riordan paths of length `n + 2`: every Riordan path
of length `n + 2` starts with `+1` and returns to height `0` for the first time at index `k + 2`
(`0 ≤ k ≤ n`), decomposing uniquely into a nested Motzkin path of length `k` and a trailing Riordan
path of length `n - k`. -/
noncomputable def decompEquiv (n : ℕ) :
    RiordanPath (n + 2) ≃ Σ k : Fin (n + 1), MotzkinPath k × RiordanPath (n - k) where
  toFun r :=
    let p := r.val.val
    let k := MotzkinPath.firstReturn p
    have hk_ret := MotzkinPath.firstReturn_spec p
    let pt := p.take (k.val + 2) (by omega) hk_ret
    have hstep0 : p.steps 0 = 1 := r.steps_zero_eq_one
    have htake_pos : ∀ m, 1 ≤ m → m ≤ k.val + 1 → 1 ≤ pt.prefixHeight m := fun m h1 h2 ↦ by
      rw [LukasiewiczPath.prefixHeight_take _ _ _ _ (by omega)]
      exact MotzkinPath.firstReturn_pos p hstep0 h1 h2
    have htake0 : pt.steps 0 = 1 := by simpa [pt, LukasiewiczPath.steps_take] using hstep0
    have htake_last : pt.steps (Fin.last (k.val + 1)) = -1 := by
      have hsucc := pt.intCast_prefixHeight_succ (k := k.val + 1) (by omega)
      have h1 : pt.prefixHeight (k.val + 2) = 0 := LukasiewiczPath.prefixHeight_self _
      have h2 := htake_pos (k.val + 1) (by omega) le_rfl
      have hge := pt.step_ge (Fin.last (k.val + 1))
      rw [h1, Nat.cast_zero,
        show (⟨k.val + 1, by omega⟩ : Fin (k.val + 2)) = Fin.last (k.val + 1) from rfl] at hsucc
      omega
    have hq2_horiz : ((p.drop (k.val + 2) (by omega) hk_ret).cast (by omega)).horizCountAt 0 =
        0 := by
      rw [LukasiewiczPath.horizCountAt_cast, LukasiewiczPath.horizCountAt_def,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ ⟨hht, hst⟩
      rw [LukasiewiczPath.prefixHeight_drop] at hht
      rw [LukasiewiczPath.steps_drop] at hst
      have hcard := r.horizCountAt_zero
      rw [LukasiewiczPath.horizCountAt_def, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hcard
      exact hcard (Finset.mem_univ ⟨k.val + 2 + i.val, by omega⟩) ⟨hht, hst⟩
    ⟨k, ⟨pt.denest htake0 htake_last htake_pos, fun _ ↦ r.val.property _⟩,
      ⟨⟨(p.drop (k.val +
          2) (by omega) hk_ret).cast (by omega), fun _ ↦ r.val.property _⟩, hq2_horiz⟩⟩
  invFun := fun ⟨k, q₁, q₂⟩ ↦
    ⟨⟨((q₁.val.nest).append q₂.val.val).cast (by omega), fun i ↦ by
      by_cases hlt : (i : ℕ) < k.val + 2
      · rw [cast_steps_append_left _ _ _ i hlt]
        exact steps_nest_le_one q₁ _
      · rw [cast_steps_append_right _ _ _ i (not_lt.mp hlt)]
        exact q₂.val.property _⟩,
     by simp [horizCountAt_nest_zero_eq]⟩
  left_inv r := RiordanPath.ext (MotzkinPath.ext (by
    ext i
    by_cases hlt : (i : ℕ) < (MotzkinPath.firstReturn r.val.val).val + 2
    · rw [cast_steps_append_left _ _ _ i hlt, LukasiewiczPath.nest_denest,
        LukasiewiczPath.steps_take]
      rfl
    · rw [cast_steps_append_right _ _ _ i (not_lt.mp hlt), LukasiewiczPath.cast_steps,
        LukasiewiczPath.steps_drop]
      congr 1
      ext
      simp only [Fin.val_cast]
      omega))
  right_inv := fun ⟨k, q₁, q₂⟩ ↦ by
    dsimp only
    have heq : (k.val + 2) + (n - k.val) = n + 2 := by omega
    let p := ((q₁.val.nest).append q₂.val.val).cast heq
    have hk_min : MotzkinPath.firstReturn p = k := by
      refine le_antisymm (MotzkinPath.firstReturn_le p ?_) ?_
      · simp only [p, LukasiewiczPath.prefixHeight_cast]
        rw [LukasiewiczPath.prefixHeight_append_of_le _ _ le_rfl]
        exact q₁.val.nest.prefixHeight_self
      · by_contra hlt
        let r := MotzkinPath.firstReturn p
        have hlt' : r.val < k.val := not_le.mp hlt
        have hmem : p.prefixHeight (r.val + 2) = 0 := MotzkinPath.firstReturn_spec p
        simp only [p, LukasiewiczPath.prefixHeight_cast] at hmem
        rw [LukasiewiczPath.prefixHeight_append_of_le _ _ (by omega),
          show r.val + 2 = (r.val + 1) + 1 by omega,
          LukasiewiczPath.prefixHeight_nest_succ q₁.val (by omega)] at hmem
        omega
    suffices ∀ (k' : Fin (n + 1)) (hk' : k' = k) (hret : p.prefixHeight (k'.val + 2) = 0)
        (h0' : (p.take (k'.val + 2) (by omega) hret).steps 0 = 1)
        (hlast : (p.take (k'.val + 2) (by omega) hret).steps (Fin.last (k'.val + 1)) = -1)
        (hpos : ∀ m, 1 ≤ m → m ≤ k'.val + 1 →
          1 ≤ (p.take (k'.val + 2) (by omega) hret).prefixHeight m)
        (hq₁ : ∀ i,
          ((p.take (k'.val + 2) (by omega) hret).denest h0' hlast hpos).steps i ≤ 1)
        (hq₂ : ∀ i, ((p.drop (k'.val + 2) (by omega) hret).cast (by omega)).steps i ≤ 1)
        (hr₂ : ((p.drop (k'.val + 2) (by omega) hret).cast (by omega)).horizCountAt 0 = 0),
        (⟨k', (⟨(p.take (k'.val + 2) (by omega) hret).denest h0' hlast hpos, hq₁⟩,
          ⟨⟨(p.drop (k'.val + 2) (by omega) hret).cast (by omega), hq₂⟩, hr₂⟩)⟩ :
          Σ j : Fin (n + 1), MotzkinPath j × RiordanPath (n - j)) = ⟨k, (q₁, q₂)⟩ from
      this (MotzkinPath.firstReturn p) hk_min _ _ _ _ _ _ _
    rintro k' rfl _ _ _ _ _ _ _
    congr 1
    refine Prod.ext ?_ ?_
    · ext i
      rw [LukasiewiczPath.steps_denest, LukasiewiczPath.steps_take,
        cast_steps_append_left heq _ _ _ (by simp)]
      exact q₁.val.steps_nest_succ_castSucc i
    · ext i
      rw [LukasiewiczPath.cast_steps, LukasiewiczPath.steps_drop,
        cast_steps_append_right heq _ _ _ (by dsimp; omega)]
      congr 1
      ext
      dsimp
      omega

end RiordanPath

/-- The number of Riordan paths of length `ℓ` equals `Nat.riordan ℓ`. -/
theorem card_riordanPath (ℓ : ℕ) : Fintype.card (RiordanPath ℓ) = Nat.riordan ℓ := by
  refine Nat.eq_riordan_of_rec (f := fun m ↦ Fintype.card (RiordanPath m))
    ?_ ?_ (fun n ↦ ?_) ℓ
  · exact Fintype.card_unique
  · exact Fintype.card_eq_zero
  · rw [Fintype.card_congr (RiordanPath.decompEquiv n), Fintype.card_sigma]
    simp only [Fintype.card_prod, card_motzkinPath]
    exact Fin.sum_univ_eq_sum_range
      (fun k ↦ Nat.motzkin k * Fintype.card (RiordanPath (n - k))) (n + 1)

/-! ### Separation and non-vacuity witnesses -/

/-- The unique length-`1` Motzkin path `LukasiewiczPath.horizOne` `(0)` has a horizontal step at
height `0`, separating `MotzkinPath 1` (`card = 1`) from `RiordanPath 1` (`card = 0`). -/
theorem motzkin_horizOne_not_mem_riordan :
    (∀ i : Fin 1, LukasiewiczPath.horizOne.steps i ≤ 1) ∧
      LukasiewiczPath.horizOne.horizCountAt 0 ≠ 0 :=
  ⟨fun _ ↦ by simp, by simp⟩

/-- Non-vacuity witness in `RiordanPath 3`: nesting the single horizontal step `(0)` produces
the Riordan path `(1, 0, -1)` of length `3`. -/
def RiordanPath.nestHorizOne : RiordanPath 3 :=
  RiordanPath.nest ⟨LukasiewiczPath.horizOne, fun _ ↦ by simp⟩

end Combinatorics
