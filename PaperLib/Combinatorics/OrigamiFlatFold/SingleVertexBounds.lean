module

public import PaperLib.Combinatorics.OrigamiFlatFold.CrimpRestack

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Flat-Foldable Single-Vertex Origami: Equal-Angle Runs, Maekawa, and Universal Bounds

Local-minimum equal-angle run definitions and API, non-constancy of creases on local-minimum runs
and constant angle sequences, the geometric Maekawa--Justin theorem, characterization and exact
count for constant-angle sequences, pointing-up/down symmetry and evenness, and the universal
single-vertex counting bounds `2 ^ n ≤ C(α) ≤ 2 * (2 * n).choose (n - 1)`.

## Main declarations

- `IsLocalMinEqualAngleRun`, `isLocalMinEqualAngleRun_def`, `isLocalMinEqualAngleRun_iff`,
  `IsLocalMinEqualAngleRun.add_two_le`, `IsLocalMinEqualAngleRun.eq_at`,
  `IsLocalMinEqualAngleRun.lt_pred`, `IsLocalMinEqualAngleRun.lt_after`,
  `exists_isLocalMinEqualAngleRun_fin_four`, `exists_not_isLocalMinEqualAngleRun_fin_four`,
  `isLocalMinEqualAngleRun_shiftToOne`, `isLocalMinEqualAngleRun_zero_iff_isStrictLocalMin`,
  `IsLocalMinEqualAngleRun.add_three_le_of_satisfiesKawasaki`,
  `not_all_eq_of_isLocalMinEqualAngleRun`, `exists_ne_cyclicSucc_in_run`,
  `exists_globalMin_run_of_not_const`.
- `exists_ne_cyclicSucc_of_const`, `satisfiesMaekawa_of_isFoldableFlatVertex`,
  `isFoldableFlatVertex_const_iff_satisfiesMaekawa`, `flatVertexFoldCount_const`.
- `even_flatVertexFoldCount`, `flatVertexFoldCount_eq_two_mul_pointingUp`,
  `flatVertexFoldCount_le_two_mul_choose`, `two_pow_le_flatVertexFoldCount`.
-/

@[expose] public section

namespace OrigamiFlatFold

/-! ### Section 1: Local-minimum equal-angle runs and no-all-equal creases -/

section LocalMinRunDefs

private lemma cyclicPred_succ_fin {m : ℕ} (hm : 0 < m) (r : ℕ) (hr : r + 1 < m) :
    cyclicPred hm ⟨r + 1, hr⟩ = ⟨r, by omega⟩ :=
  Fin.ext <| by simp only [cyclicPred_val]; rw [show r + 1 + m - 1 = r + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma cyclicPred_of_pos {m : ℕ} (hm : 0 < m) (r : ℕ) (hr0 : 1 ≤ r) (hr : r < m) :
    cyclicPred hm ⟨r, hr⟩ = ⟨r - 1, by omega⟩ := by
  convert cyclicPred_succ_fin hm (r - 1) (by omega) using 2; exact Fin.ext (by dsimp; omega)

private lemma cyclicSucc_fin {m : ℕ} (hm : 0 < m) (r : ℕ) (hr : r + 1 < m) :
    cyclicSucc hm ⟨r, by omega⟩ = ⟨r + 1, hr⟩ :=
  Fin.ext <| by simp [cyclicSucc_val, Nat.mod_eq_of_lt hr]

private lemma lt_of_not_lt_fin {m : ℕ} {σ : Equiv.Perm (Fin m)} {x y : Fin m}
    (h : ¬ σ y < σ x) (hne : x.val ≠ y.val) : σ x < σ y :=
  lt_of_le_of_ne (not_lt.mp h) fun heq ↦ hne (congrArg Fin.val (σ.injective heq))

private lemma not_const_of_ne_cyclicSucc {m : ℕ} {α : Type*} {f : Fin m → α} (hm : 0 < m) :
    (∃ i : Fin m, f i ≠ f (cyclicSucc hm i)) ↔ ∃ i : Fin m, f i ≠ f ⟨0, hm⟩ := by
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨⟨r, hr⟩, hne⟩ ↦ ?_⟩
  · by_cases h0 : f i = f ⟨0, hm⟩
    · exact ⟨cyclicSucc hm i, fun hc ↦ hi (h0.trans hc.symm)⟩
    · exact ⟨i, h0⟩
  · induction r with
    | zero => exact absurd rfl hne
    | succ r ih =>
      by_cases h0 : f ⟨r, by omega⟩ = f ⟨0, hm⟩
      · exact ⟨⟨r, by omega⟩, fun hs ↦
          hne ((cyclicSucc_fin hm r hr ▸ hs.symm).trans h0)⟩
      · exact ih (by omega) h0

variable {R : Type*} [LT R]

/-- A contiguous cyclic run of `k + 1` equal sector angles `α i = α (i + 1) = ... = α (i + k)`
(with `k + 2 ≤ 2 * n`) strictly smaller than both flanking angles `α (i - 1)` and
`α (i + k + 1)`. Under Hull's indexing, `k = 0` corresponds to a strict local minimum (`1` sector,
`2` creases). -/
def IsLocalMinEqualAngleRun {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R)
    (i : Fin (2 * n)) (k : ℕ) : Prop :=
  k + 2 ≤ 2 * n ∧
    (∀ j : ℕ, j ≤ k → α ⟨(i.val + j) % (2 * n), Nat.mod_lt _ (by omega)⟩ = α i) ∧
    α i < α (cyclicPred (by omega) i) ∧
    α i < α ⟨(i.val + k + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩

lemma isLocalMinEqualAngleRun_def {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R) (i : Fin (2 * n))
    (k : ℕ) : IsLocalMinEqualAngleRun hn α i k ↔ k + 2 ≤ 2 * n ∧
      (∀ j : ℕ, j ≤ k → α ⟨(i.val + j) % (2 * n), Nat.mod_lt _ (by omega)⟩ = α i) ∧
      α i < α (cyclicPred (by omega) i) ∧
      α i < α ⟨(i.val + k + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ := Iff.rfl

@[grind =] lemma isLocalMinEqualAngleRun_iff {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R)
    (i : Fin (2 * n)) (k : ℕ) : IsLocalMinEqualAngleRun hn α i k ↔ k + 2 ≤ 2 * n ∧
      (∀ j : ℕ, j ≤ k → α ⟨(i.val + j) % (2 * n), Nat.mod_lt _ (by omega)⟩ = α i) ∧
      α i < α (cyclicPred (by omega) i) ∧
      α i < α ⟨(i.val + k + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ := Iff.rfl

lemma IsLocalMinEqualAngleRun.add_two_le {n : ℕ} {hn : 0 < n} {α : Fin (2 * n) → R}
    {i : Fin (2 * n)} {k : ℕ} (hrun : IsLocalMinEqualAngleRun hn α i k) :
    k + 2 ≤ 2 * n := hrun.1

lemma IsLocalMinEqualAngleRun.eq_at {n : ℕ} {hn : 0 < n} {α : Fin (2 * n) → R}
    {i : Fin (2 * n)} {k : ℕ} (hrun : IsLocalMinEqualAngleRun hn α i k) {j : ℕ}
    (hj : j ≤ k) :
    α ⟨(i.val + j) % (2 * n), Nat.mod_lt _ (by omega)⟩ = α i := hrun.2.1 j hj

lemma IsLocalMinEqualAngleRun.lt_pred {n : ℕ} {hn : 0 < n} {α : Fin (2 * n) → R}
    {i : Fin (2 * n)} {k : ℕ} (hrun : IsLocalMinEqualAngleRun hn α i k) :
    α i < α (cyclicPred (by omega) i) := hrun.2.2.1

lemma IsLocalMinEqualAngleRun.lt_after {n : ℕ} {hn : 0 < n} {α : Fin (2 * n) → R}
    {i : Fin (2 * n)} {k : ℕ} (hrun : IsLocalMinEqualAngleRun hn α i k) :
    α i < α ⟨(i.val + k + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ := hrun.2.2.2

/-- Positive witness for `IsLocalMinEqualAngleRun` on `Fin 4` (`k = 1`, angles `![3, 1, 1, 3]`). -/
theorem exists_isLocalMinEqualAngleRun_fin_four :
    ∃ (α : Fin (2 * 2) → ℤ) (i : Fin (2 * 2)) (k : ℕ),
      IsPositiveAngleSeq α ∧ SatisfiesKawasaki α ∧
        IsLocalMinEqualAngleRun (by omega : 0 < 2) α i k := by
  refine ⟨![3, 1, 1, 3], ⟨1, by omega⟩, 1, fun j ↦ by fin_cases j <;> decide,
    by rw [satisfiesKawasaki_iff, alternatingAngleSum_def, Fin.sum_univ_four]; decide,
    by omega, fun j hj ↦ ?_, by decide, by decide⟩
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide

/-- Negative witness for `IsLocalMinEqualAngleRun` on `Fin 4` (constant angles have no run). -/
theorem exists_not_isLocalMinEqualAngleRun_fin_four :
    ∃ α : Fin (2 * 2) → ℤ, IsPositiveAngleSeq α ∧ SatisfiesKawasaki α ∧
      ∀ (i : Fin (2 * 2)) (k : ℕ), ¬ IsLocalMinEqualAngleRun (by omega : 0 < 2) α i k :=
  ⟨fun _ ↦ 1, fun _ ↦ Int.zero_lt_one, alternatingAngleSum_const_zero 2 1,
    fun _ _ h ↦ lt_irrefl (1 : ℤ) h.2.2.1⟩

/-- Shifting sector `i` to sector `1` transports a local-minimum equal-angle run at `i` to `1`. -/
lemma isLocalMinEqualAngleRun_shiftToOne {n : ℕ} (hn : 0 < n) {α : Fin (2 * n) → R}
    {i : Fin (2 * n)} {k : ℕ} (hrun : IsLocalMinEqualAngleRun hn α i k) :
    IsLocalMinEqualAngleRun hn (shiftAngles hn ((i.val + 2 * n - 1) % (2 * n)) α)
      ⟨1, by omega⟩ k := by
  let s := (i.val + 2 * n - 1) % (2 * n)
  have hsh : ∀ m : ℕ, ((1 + m) % (2 * n) + s) % (2 * n) = (i.val + m) % (2 * n) := fun m ↦ by
    dsimp only [s]; rw [Nat.mod_add_mod, Nat.add_mod_mod,
      show 1 + m + (i.val + 2 * n - 1) = (i.val + m) + 2 * n by omega, Nat.add_mod_right]
  have h1 : (⟨(1 + s) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = i :=
    Fin.ext <| by simpa [Nat.mod_eq_of_lt i.isLt] using hsh 0
  refine ⟨hrun.1, fun j hj ↦ ?_, ?_, ?_⟩
  · simp only [shiftAngles_apply]
    rw [show (⟨((1 + j) % (2 * n) + s) % (2 * n), _⟩ : Fin (2 * n)) =
        ⟨(i.val + j) % (2 * n), Nat.mod_lt _ (by omega)⟩ from Fin.ext (hsh j), h1]
    exact hrun.2.1 j hj
  · rw [cyclicPred_succ_fin (by omega) 0 (by omega)]; simp only [shiftAngles_apply]
    rw [h1, show (⟨(0 + s) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) =
      cyclicPred (by omega) i from Fin.ext (by simp [s, cyclicPred_val])]; exact hrun.2.2.1
  · simp only [shiftAngles_apply]; rw [show (⟨((1 + k + 1) % (2 * n) + s) % (2 * n), _⟩ :
      Fin (2 * n)) = ⟨(i.val + k + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ from Fin.ext (by
        dsimp; rw [show 1 + k + 1 = 1 + (k + 1) by omega, hsh (k + 1), add_assoc]), h1]
    exact hrun.2.2.2

end LocalMinRunDefs

section LocalMinRunPreorder
variable {R : Type*} [Preorder R]

/-- A local-minimum equal-angle run with `k = 0` is equivalent to a strict local minimum. -/
theorem isLocalMinEqualAngleRun_zero_iff_isStrictLocalMin {n : ℕ} (hn : 0 < n)
    (α : Fin (2 * n) → R) (i : Fin (2 * n)) :
    IsLocalMinEqualAngleRun hn α i 0 ↔ IsStrictLocalMin hn α i := by
  rw [isLocalMinEqualAngleRun_iff, isStrictLocalMin_def,
    show (⟨(i.val + 0 + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) =
      cyclicSucc (by omega) i from Fin.ext (by simp [cyclicSucc_val])]
  refine ⟨fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by omega, fun j hj ↦ ?_, h1, h2⟩⟩
  obtain rfl : j = 0 := by omega
  simp [Nat.mod_eq_of_lt i.isLt]

end LocalMinRunPreorder

section LocalMinRunKawasaki
variable {R : Type*} [AddCommGroup R] [Preorder R]

/-- Under Kawasaki--Justin, a local-minimum equal-angle run cannot cover `2 * n - 1` sectors, so
`k + 3 ≤ 2 * n` (and in particular `2 ≤ n`). -/
theorem IsLocalMinEqualAngleRun.add_three_le_of_satisfiesKawasaki {n : ℕ} {hn : 0 < n}
    {α : Fin (2 * n) → R} {i : Fin (2 * n)} {k : ℕ}
    (hrun : IsLocalMinEqualAngleRun hn α i k) (hK : SatisfiesKawasaki α) : k + 3 ≤ 2 * n := by
  by_contra hlt
  refine not_satisfiesKawasaki_of_unique_gt (α := α) (i₀ := cyclicPred (by omega) i)
    (c := α i) (fun j hj ↦ ?_) hrun.2.2.1 hK
  let r := (j.val + 2 * n - i.val) % (2 * n)
  have hir : (i.val + r) % (2 * n) = j.val := by
    dsimp only [r]; rw [Nat.add_mod_mod, show i.val + (j.val + 2 * n - i.val) = j.val + 2 * n by
      have := i.isLt; omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hr_ne : r ≠ 2 * n - 1 := fun hreq ↦ hj <| Fin.ext <| by
    rw [← hir, hreq, cyclicPred_val]; congr 1; omega
  have := hrun.1; have : r < 2 * n := Nat.mod_lt _ (by omega)
  simpa [show (⟨(i.val + r) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) = j from
    Fin.ext hir] using hrun.2.1 r (by omega)

private lemma run_foldedCreasePos_atOne {n k : ℕ} (hn : 0 < n) (hk3 : k + 3 ≤ 2 * n)
    {β : Fin (2 * n) → R} (hrun : IsLocalMinEqualAngleRun hn β ⟨1, by omega⟩ k)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ k + 2) :
    foldedCreasePos β ⟨r, by omega⟩ =
      if Odd r then β ⟨0, by omega⟩ else β ⟨0, by omega⟩ - β ⟨1, by omega⟩ := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · have ha := foldedCreasePos_add_one β (i := ⟨0, by omega⟩) (show 0 + 1 < 2 * n by omega)
      simp [foldedCreasePos_zero (by omega) β] at ha; simpa [show Odd 1 by decide] using ha
    · have hβr : β ⟨r, by omega⟩ = β ⟨1, by omega⟩ := by
        simpa [show 1 + (r - 1) = r by omega, Nat.mod_eq_of_lt (show r < 2 * n by omega)]
          using hrun.2.1 (r - 1) (by omega)
      rw [foldedCreasePos_add_one β (i := ⟨r, by omega⟩) (show r + 1 < 2 * n by omega),
        ih (by omega) (by omega), hβr]
      rcases Nat.even_or_odd r with he | ho
      · simp [Nat.not_odd_iff_even.mpr he, he.add_one, he.neg_one_pow]
      · simp [ho, Nat.not_odd_iff_even.mpr ho.add_one, ho.neg_one_pow, sub_eq_add_neg]

end LocalMinRunKawasaki

section NoAllEqualRun
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

omit [IsOrderedAddMonoid R] in
private lemma no_piercing_step {m : ℕ} {hm : 0 < m} {β : Fin (2 * m) → R}
    {g : MVAssignment (Fin (2 * m))} {σ : Equiv.Perm (Fin (2 * m))}
    (hσ : IsFlatVertexLayering hm β g σ) (i j : Fin (2 * m)) {x y : R} (hxy : x < y)
    (h1 : foldedCreasePos β j = x ∧ foldedCreasePos β (cyclicSucc (by omega) j) = y ∨
      foldedCreasePos β j = y ∧ foldedCreasePos β (cyclicSucc (by omega) j) = x)
    (hpi : x < foldedCreasePos β i ∧ foldedCreasePos β i < y) :
    ¬ (min (σ (cyclicPred (by omega) i)) (σ i) < σ j ∧
      σ j < max (σ (cyclicPred (by omega) i)) (σ i)) :=
  hσ.no_piercing (by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rwa [min_eq_left (le_of_lt hxy), max_eq_right (le_of_lt hxy)]
    · rwa [min_eq_right (le_of_lt hxy), max_eq_left (le_of_lt hxy)])

omit [IsOrderedAddMonoid R] in
private lemma no_crossing_ord {m : ℕ} {hm : 0 < m} {β : Fin (2 * m) → R}
    {g : MVAssignment (Fin (2 * m))} {σ : Equiv.Perm (Fin (2 * m))}
    (hσ : IsFlatVertexLayering hm β g σ) {i j : Fin (2 * m)} (he : Even ((i : ℕ) + (j : ℕ)))
    (hp : foldedCreasePos β i = foldedCreasePos β j) {a₁ b₁ a₂ b₂ : Fin (2 * m)}
    (hi : a₁ = σ (cyclicPred (by omega) i) ∧ b₁ = σ i ∨
      a₁ = σ i ∧ b₁ = σ (cyclicPred (by omega) i))
    (hj : a₂ = σ (cyclicPred (by omega) j) ∧ b₂ = σ j ∨
      a₂ = σ j ∧ b₂ = σ (cyclicPred (by omega) j))
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) :
    ¬ ((a₁ < a₂ ∧ a₂ < b₁ ∧ b₁ < b₂) ∨
      (a₂ < a₁ ∧ a₁ < b₂ ∧ b₂ < b₁)) := by
  have hnc := hσ.no_crossing he hp; rw [intervalsCross_iff] at hnc
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rwa [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1),
      min_eq_left (le_of_lt h2), max_eq_right (le_of_lt h2)] at hnc
  · rwa [min_eq_left (le_of_lt h1), max_eq_right (le_of_lt h1),
      min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2)] at hnc
  · rwa [min_eq_right (le_of_lt h1), max_eq_left (le_of_lt h1),
      min_eq_left (le_of_lt h2), max_eq_right (le_of_lt h2)] at hnc
  · rwa [min_eq_right (le_of_lt h1), max_eq_left (le_of_lt h1),
      min_eq_right (le_of_lt h2), max_eq_left (le_of_lt h2)] at hnc

private lemma not_all_mountain_of_isLocalMinEqualAngleRun_atOne {n : ℕ} (hn : 0 < n)
    {β : Fin (2 * n) → R} {g : MVAssignment (Fin (2 * n))} {k : ℕ}
    (hpos : IsPositiveAngleSeq β) (hK : SatisfiesKawasaki β)
    (hfold : IsFoldableFlatVertex hn β g)
    (hrun : IsLocalMinEqualAngleRun hn β ⟨1, by omega⟩ k) (hk3 : k + 3 ≤ 2 * n)
    (hmtn : ∀ r : ℕ, 1 ≤ r → (hr : r ≤ k + 2) → g ⟨r, by omega⟩ = .mountain) :
    False := by
  rcases hfold with ⟨σ, hσ⟩
  let h2n : 0 < 2 * n := by omega
  set c := β ⟨1, by omega⟩
  have hpred1 := cyclicPred_succ_fin h2n 0 (by omega)
  have hc_lt0 : c < β ⟨0, by omega⟩ := by simpa [c, hpred1] using hrun.2.2.1
  have hc_ltk : c < β ⟨k + 2, by omega⟩ := by
    simpa [show 1 + k + 1 = k + 2 by omega, Nat.mod_eq_of_lt (show k + 2 < 2 * n by omega)]
      using hrun.2.2.2
  have hp_run := run_foldedCreasePos_atOne hn hk3 hrun
  have hp1 : foldedCreasePos β ⟨1, by omega⟩ = β ⟨0, by omega⟩ := by
    simpa [show Odd 1 by decide] using hp_run 1 le_rfl (by omega)
  have hsign_odd : ∀ r : ℕ, 1 ≤ r → (hr : r ≤ k + 2) → Odd r →
      σ ⟨r, by omega⟩ < σ ⟨r - 1, by omega⟩ := fun r hr1 hr2 ho ↦
    ((hσ.sign_neg_iff ⟨r, by omega⟩).trans (by rw [cyclicPred_of_pos h2n r hr1 (by omega)])).mp
      (by change (-1 : ℤ) ^ r * _ = -1; rw [hmtn r hr1 hr2, ho.neg_one_pow]; norm_num)
  have hsign_even : ∀ r : ℕ, 1 ≤ r → (hr : r ≤ k + 2) → Even r →
      σ ⟨r - 1, by omega⟩ < σ ⟨r, by omega⟩ := fun r hr1 hr2 he ↦
    ((hσ.sign_iff ⟨r, by omega⟩).trans (by rw [cyclicPred_of_pos h2n r hr1 (by omega)])).mp
      (by change (-1 : ℤ) ^ r * _ = 1; rw [hmtn r hr1 hr2, he.neg_one_pow]; norm_num)
  have hpos0_lt : (0 : R) < β ⟨0, by omega⟩ - c := sub_pos.mpr hc_lt0
  have hpos_sub_lt : β ⟨0, by omega⟩ - c < β ⟨0, by omega⟩ :=
    sub_lt_self _ (hpos ⟨1, by omega⟩)
  have hlt0 : ∀ r : ℕ, 1 ≤ r → (hr : r ≤ k + 2) →
      σ ⟨r, by omega⟩ < σ ⟨0, by omega⟩ := by
    intro r hr1 hr2; induction r with
    | zero => omega
    | succ r ih =>
      rcases eq_or_ne r 0 with rfl | _
      · exact hsign_odd 1 le_rfl (by omega) (by decide)
      · rcases Nat.even_or_odd (r + 1) with he | ho
        · have hprev : σ ⟨r, by omega⟩ < σ ⟨r + 1, by omega⟩ :=
            by simpa using hsign_even (r + 1) (by omega) hr2 he
          have hpe : foldedCreasePos β ⟨r + 1, by omega⟩ = β ⟨0, by omega⟩ - c := by
            rw [hp_run (r + 1) (by omega) hr2,
              ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr he)]
          have hnp := no_piercing_step hσ ⟨r + 1, by omega⟩ ⟨0, by omega⟩
            (lt_trans hpos0_lt hpos_sub_lt) (Or.inl
              ⟨foldedCreasePos_zero h2n β, by rw [cyclicSucc_fin h2n 0 (by omega), hp1]⟩)
            ⟨by rw [hpe]; exact hpos0_lt, by rw [hpe]; exact hpos_sub_lt⟩
          rw [cyclicPred_succ_fin h2n r (by omega), min_eq_left (le_of_lt hprev),
            max_eq_right (le_of_lt hprev)] at hnp
          exact lt_of_not_lt_fin (fun hgt ↦ hnp ⟨ih (by omega) (by omega), hgt⟩)
            (by dsimp; omega)
        · exact lt_trans (by simpa using hsign_odd (r + 1) (by omega) hr2 ho)
            (ih (by omega) (by omega))
  have hgt1 : ∀ r : ℕ, 2 ≤ r → (hr : r ≤ k + 2) →
      σ ⟨1, by omega⟩ < σ ⟨r, by omega⟩ := by
    intro r hr2 hrk; induction r with
    | zero => omega
    | succ r ih =>
      rcases eq_or_ne r 1 with rfl | _
      · exact hsign_even 2 (by omega) (by omega) (by decide)
      · rcases Nat.even_or_odd (r + 1) with he | ho
        · exact lt_trans (ih (by omega) (by omega))
            (by simpa using hsign_even (r + 1) (by omega) hrk he)
        · have hnc := no_crossing_ord hσ (i := ⟨1, by omega⟩) (j := ⟨r + 1, by omega⟩)
            (by rcases ho with ⟨m, hm⟩; exact ⟨m + 1, by dsimp; omega⟩)
            (by rw [hp1, hp_run (r + 1) (by omega) hrk, ite_eq_left_iff.mpr fun h ↦ absurd ho h])
            (Or.inr ⟨rfl, by rw [hpred1]⟩)
            (Or.inr ⟨rfl, by rw [cyclicPred_succ_fin h2n r (by omega)]⟩)
            (hlt0 1 le_rfl (by omega)) (by simpa using hsign_odd (r + 1) (by omega) hrk ho)
          exact lt_of_not_lt_fin (fun hgt ↦
            hnc (Or.inr ⟨hgt, ih (by omega) (by omega), hlt0 r (by omega) (by omega)⟩))
            (by dsimp; omega)
  have hstep_k := foldedCreasePos_cyclicSucc_sub hn hK ⟨k + 2, by omega⟩
  have hgt1_k := hgt1 (k + 2) (by omega) le_rfl
  rcases Nat.even_or_odd k with hek | hok
  · have hek2 : Even (k + 2) := by rcases hek with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
    have hpk : foldedCreasePos β ⟨k + 2, by omega⟩ = β ⟨0, by omega⟩ - c := by
      rw [hp_run (k + 2) (by omega) le_rfl,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hek2)]
    have hlt_right :
        β ⟨0, by omega⟩ < β ⟨0, by omega⟩ - c + β ⟨k + 2, by omega⟩ := by
      have := add_lt_add_right hc_ltk (β ⟨0, by omega⟩ - c); rwa [sub_add_cancel] at this
    have hnp := no_piercing_step hσ ⟨1, by omega⟩ ⟨k + 2, by omega⟩
      (lt_trans hpos_sub_lt hlt_right) (Or.inl ⟨hpk, by
        rw [← hpk, ← sub_eq_iff_eq_add', hstep_k]; simp [hek2.neg_one_pow]⟩)
      ⟨by rw [hp1]; exact hpos_sub_lt, by rw [hp1]; exact hlt_right⟩
    rw [hpred1, min_eq_right (le_of_lt (hlt0 1 le_rfl (by omega))),
      max_eq_left (le_of_lt (hlt0 1 le_rfl (by omega)))] at hnp
    exact hnp ⟨hgt1_k, hlt0 (k + 2) (by omega) le_rfl⟩
  · have hok2 : Odd (k + 2) := by rcases hok with ⟨m, rfl⟩; exact ⟨m + 1, by omega⟩
    have hpk : foldedCreasePos β ⟨k + 2, by omega⟩ = β ⟨0, by omega⟩ := by
      rw [hp_run (k + 2) (by omega) le_rfl, ite_eq_left_iff.mpr fun h ↦ absurd hok2 h]
    have hpk_succ : foldedCreasePos β (cyclicSucc h2n ⟨k + 2, by omega⟩) =
        β ⟨0, by omega⟩ - β ⟨k + 2, by omega⟩ := by
      rw [← hpk, sub_eq_add_neg, ← sub_eq_iff_eq_add', hstep_k]; simp [hok2.neg_one_pow]
    have hlt_left : β ⟨0, by omega⟩ - β ⟨k + 2, by omega⟩ < β ⟨0, by omega⟩ - c :=
      sub_lt_sub_left hc_ltk _
    have hdown :
        ∀ d : ℕ, d ≤ k → σ ⟨k + 2, by omega⟩ < σ ⟨k + 1 - d, by omega⟩ := by
      intro d hd; induction d with
      | zero => simpa using hsign_odd (k + 2) (by omega) le_rfl hok2
      | succ d ih =>
        have ih' : σ ⟨k + 2, by omega⟩ < σ ⟨(k - d) + 1, by omega⟩ :=
          (Fin.ext (by dsimp; omega) :
            (⟨k + 1 - d, by omega⟩ : Fin (2 * n)) = ⟨(k - d) + 1, _⟩) ▸
            ih (by omega)
        rw [show (⟨k + 1 - (d + 1), by omega⟩ : Fin (2 * n)) = ⟨k - d, by omega⟩ from
          Fin.ext (by dsimp; omega)]
        rcases Nat.even_or_odd ((k - d) + 1) with he | ho
        · have hprev : σ ⟨k - d, by omega⟩ < σ ⟨(k - d) + 1, by omega⟩ :=
            by simpa using hsign_even ((k - d) + 1) (by omega) (by omega) he
          have hpe : foldedCreasePos β ⟨(k - d) + 1, by omega⟩ = β ⟨0, by omega⟩ - c := by
            rw [hp_run ((k - d) + 1) (by omega) (by omega),
              ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr he)]
          have hnp := no_piercing_step hσ ⟨(k - d) + 1, by omega⟩ ⟨k + 2, by omega⟩
            (lt_trans hlt_left hpos_sub_lt) (Or.inr ⟨hpk, hpk_succ⟩)
            ⟨by rw [hpe]; exact hlt_left, by rw [hpe]; exact hpos_sub_lt⟩
          rw [cyclicPred_succ_fin h2n (k - d) (by omega), min_eq_left (le_of_lt hprev),
            max_eq_right (le_of_lt hprev)] at hnp
          exact lt_of_not_lt_fin (fun hlt ↦ hnp ⟨hlt, ih'⟩) (by dsimp; omega)
        · exact lt_trans ih' (by simpa using hsign_odd ((k - d) + 1) (by omega) (by omega) ho)
    exact lt_asymm hgt1_k
      ((Fin.ext (by dsimp; omega) :
        (⟨k + 1 - k, by omega⟩ : Fin (2 * n)) = ⟨1, by omega⟩) ▸
        hdown k le_rfl)

/-- In a flat-foldable single-vertex MV assignment on a positive Kawasaki sequence, the `k + 2`
creases bounding a local-minimum equal-angle run of `k + 1` equal angles cannot all carry the same
sign `s`. -/
theorem not_all_eq_of_isLocalMinEqualAngleRun {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))} {i : Fin (2 * n)} {k : ℕ}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hfold : IsFoldableFlatVertex hn α f) (hrun : IsLocalMinEqualAngleRun hn α i k)
    (s : CreaseSign) :
    ¬ (∀ j : ℕ, j ≤ k + 1 → f ⟨(i.val + j) % (2 * n), Nat.mod_lt _ (by omega)⟩ = s) := by
  intro hall
  let sh := (i.val + 2 * n - 1) % (2 * n)
  have hk3 := hrun.add_three_le_of_satisfiesKawasaki hK
  have hfold' := (isFoldableFlatVertex_shift_iff hn sh hK f).mpr hfold
  have hall' :
      ∀ r : ℕ, 1 ≤ r → (hr : r ≤ k + 2) → shiftMV hn sh f ⟨r, by omega⟩ = s := by
    intro r hr1 hr2; simp only [shiftMV_apply]
    rw [show (⟨(r + sh) % (2 * n), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n)) =
        ⟨(i.val + (r - 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ from Fin.ext (by
      dsimp only [sh]; rw [Nat.add_mod_mod,
        show r + (i.val + 2 * n - 1) = (i.val + (r - 1)) + 2 * n by omega, Nat.add_mod_right])]
    exact hall (r - 1) (by omega)
  cases s with
  | mountain =>
    exact not_all_mountain_of_isLocalMinEqualAngleRun_atOne hn
      (isPositiveAngleSeq_shiftAngles hn sh hpos) (satisfiesKawasaki_shiftAngles hn sh hK)
      hfold' (isLocalMinEqualAngleRun_shiftToOne hn hrun) hk3 hall'
  | valley =>
    exact not_all_mountain_of_isLocalMinEqualAngleRun_atOne hn
      (isPositiveAngleSeq_shiftAngles hn sh hpos) (satisfiesKawasaki_shiftAngles hn sh hK)
      ((isFoldableFlatVertex_flip_iff hn _ _).mpr hfold')
      (isLocalMinEqualAngleRun_shiftToOne hn hrun) hk3
      fun r hr1 hr2 ↦ by rw [MVAssignment.flip_apply, hall' r hr1 hr2]; rfl

/-- Within a local-minimum equal-angle run of `k + 1` equal angles on a flat-foldable positive
Kawasaki vertex, there is a sector in the run whose two bounding creases have opposite signs. -/
theorem exists_ne_cyclicSucc_in_run {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))} {i : Fin (2 * n)} {k : ℕ}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hfold : IsFoldableFlatVertex hn α f) (hrun : IsLocalMinEqualAngleRun hn α i k) :
    ∃ j : ℕ, j ≤ k ∧ f ⟨(i.val + j) % (2 * n), Nat.mod_lt _ (by omega)⟩ ≠
      f (cyclicSucc (by omega) ⟨(i.val + j) % (2 * n), Nat.mod_lt _ (by omega)⟩) := by
  by_contra h; push Not at h
  refine not_all_eq_of_isLocalMinEqualAngleRun hn hpos hK hfold hrun (f i) fun j hj ↦ ?_
  induction j with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ j ih =>
    have hidx : cyclicSucc (by omega : 0 < 2 * n)
        ⟨(i.val + j) % (2 * n), Nat.mod_lt _ (by omega)⟩ =
        ⟨(i.val + (j + 1)) % (2 * n), Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (by simp [cyclicSucc_val, Nat.mod_add_mod, add_assoc])
    rw [← hidx, ← h j (by omega), ih (by omega)]

end NoAllEqualRun

/-! ### Section 2: Constant-angle non-constancy (`2 ≤ n`) -/

section ConstantNonConst

private lemma foldedCreasePos_const {R : Type*} [AddCommGroup R] {n : ℕ} (c : R)
    (i : Fin (2 * n)) :
    foldedCreasePos (fun _ : Fin (2 * n) ↦ c) i = if Even (i : ℕ) then 0 else c := by
  rcases i with ⟨m, hm⟩; induction m with
  | zero => simp
  | succ m ih =>
    rw [foldedCreasePos_add_one (fun _ : Fin (2 * n) ↦ c) (i := ⟨m, by omega⟩) hm,
      ih (by omega)]
    rcases Nat.even_or_odd m with he | ho
    · simp [he, Nat.not_even_iff_odd.mpr he.add_one, he.neg_one_pow]
    · simp [Nat.not_even_iff_odd.mpr ho, ho.add_one, ho.neg_one_pow]

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

private lemma shift_even_const_layering {n : ℕ} (hn : 0 < n) {c : R}
    {σ₀ : Equiv.Perm (Fin (2 * n))}
    (hσ₀ : IsFlatVertexLayering hn (fun _ ↦ c) (fun _ ↦ .mountain) σ₀) (r : ℕ) :
    ∃ τ : Equiv.Perm (Fin (2 * n)),
      (∀ x : Fin (2 * n), τ x = σ₀ ⟨(x.val + 2 * r) % (2 * n), Nat.mod_lt _ (by omega)⟩) ∧
      IsFlatVertexLayering hn (fun _ ↦ c) (fun _ ↦ .mountain) τ := by
  have hK : SatisfiesKawasaki (fun _ : Fin (2 * n) ↦ c) := alternatingAngleSum_const_zero n c
  induction r with
  | zero => exact ⟨σ₀, fun x ↦ by simp [Nat.mod_eq_of_lt x.isLt], hσ₀⟩
  | succ r ih =>
    rcases ih with ⟨τ, hτ_eq, hτ⟩
    have h2 := (isFlatVertexLayering_shift_one_iff hn (satisfiesKawasaki_shiftAngles hn 1 hK) _
      _).mpr ((isFlatVertexLayering_shift_one_iff hn hK _ τ).mpr hτ)
    change IsFlatVertexLayering hn (fun _ ↦ c) (fun _ ↦ .mountain) _ at h2
    refine ⟨((cyclicSuccEquiv (by omega)).trans (cyclicSuccEquiv (by omega))).trans τ,
      fun x ↦ ?_, by convert h2 using 1; ext; simp⟩
    simp only [Equiv.trans_apply, cyclicSuccEquiv_apply, hτ_eq]
    congr 1; ext; simp only [cyclicSucc_val, Nat.mod_add_mod]; congr 1; omega

private lemma not_all_mountain_of_const {n : ℕ} (hn2 : 2 ≤ n) {c : R} :
    ¬ IsFoldableFlatVertex (by omega) (fun _ : Fin (2 * n) ↦ c) (fun _ ↦ .mountain) := by
  rintro ⟨σ₀, hσ₀⟩
  let h2n : 0 < 2 * n := by omega
  let umax : Fin (2 * n) := σ₀.symm ⟨2 * n - 1, by omega⟩
  have hmax_ge : ∀ x : Fin (2 * n), σ₀ x ≤ σ₀ umax := fun x ↦ by
    simp only [umax, Equiv.apply_symm_apply]
    exact Fin.mk_le_mk.mpr (by have := (σ₀ x).isLt; omega)
  have humax_even : Even (umax : ℕ) := by
    by_contra hodd; exact not_lt_of_ge (hmax_ge (cyclicPred h2n umax))
      ((hσ₀.sign_neg_iff umax).mp (by simp [(Nat.not_even_iff_odd.mp hodd).neg_one_pow]))
  rcases humax_even with ⟨r₀, hr₀⟩
  obtain ⟨σ, hσ_eq, hσ⟩ := shift_even_const_layering (by omega) hσ₀ r₀
  have hlt_max : ∀ x : Fin (2 * n), x.val ≠ 0 → σ x < σ ⟨0, h2n⟩ := fun x hx0 ↦
    lt_of_le_of_ne (by
      have h0 : (⟨(0 + 2 * r₀) % (2 * n), Nat.mod_lt _ h2n⟩ : Fin (2 * n)) = umax :=
        Fin.ext (by dsimp; rw [show 0 + 2 * r₀ = umax.val by omega, Nat.mod_eq_of_lt umax.isLt])
      rw [hσ_eq x, hσ_eq ⟨0, h2n⟩, h0]; exact hmax_ge _)
      fun h ↦ hx0 (congrArg Fin.val (σ.injective h))
  have hsign_even : ∀ x : Fin (2 * n), Even (x : ℕ) → σ (cyclicPred h2n x) < σ x :=
    fun x he ↦ (hσ.sign_iff x).mp (by simp [he.neg_one_pow])
  have hsign_odd : ∀ x : Fin (2 * n), Odd (x : ℕ) → σ x < σ (cyclicPred h2n x) :=
    fun x ho ↦ (hσ.sign_neg_iff x).mp (by simp [ho.neg_one_pow])
  let umin : Fin (2 * n) := σ.symm ⟨0, h2n⟩
  have hmin_le : ∀ x : Fin (2 * n), σ umin ≤ σ x := fun x ↦ by
    simp only [umin, Equiv.apply_symm_apply]; exact Fin.mk_le_mk.mpr (Nat.zero_le _)
  have humin_odd : Odd (umin : ℕ) := by
    by_contra heven; exact not_lt_of_ge (hmin_le (cyclicPred h2n umin))
      (hsign_even umin (Nat.not_odd_iff_even.mp heven))
  rcases humin_odd with ⟨m, hm⟩
  have hm_lt : 2 * m + 1 < 2 * n := hm ▸ umin.isLt
  have hm0 : m = 0 := by
    by_contra hm_ne
    have hstep_m : ∀ r : ℕ, 1 ≤ r → (hr : r ≤ m) →
        σ ⟨1, by omega⟩ < σ ⟨2 * r + 1, by omega⟩ := by
      intro r hr1 hr2; induction r with
      | zero => omega
      | succ r ih =>
        have hpr_ev := cyclicPred_of_pos h2n (2 * (r + 1)) (by omega) (by omega)
        have hev : σ ⟨2 * r + 1, by omega⟩ < σ ⟨2 * (r + 1), by omega⟩ := by
          simpa [show 2 * (r + 1) - 1 = 2 * r + 1 by omega] using
            (hpr_ev ▸ hsign_even ⟨2 * (r + 1), by omega⟩ ⟨r + 1, by dsimp; omega⟩)
        have h1_lt_even : σ ⟨1, by omega⟩ < σ ⟨2 * (r + 1), by omega⟩ :=
          if hr0 : r = 0 then hr0 ▸ hev else lt_trans (ih (by omega) (by omega)) hev
        have hnc := no_crossing_ord hσ (i := ⟨1, by omega⟩)
          (j := ⟨2 * (r + 1) + 1, by omega⟩) ⟨r + 2, by dsimp; omega⟩
          (by rw [foldedCreasePos_const, foldedCreasePos_const]; simp)
          (Or.inr ⟨rfl, by rw [cyclicPred_succ_fin h2n 0 (by omega)]⟩)
          (Or.inr ⟨rfl, by rw [cyclicPred_succ_fin h2n (2 * (r + 1)) (by omega)]⟩)
          (hlt_max ⟨1, by omega⟩ (by dsimp; omega))
          (cyclicPred_succ_fin h2n (2 * (r + 1)) (by omega) ▸
            hsign_odd ⟨2 * (r + 1) + 1, by omega⟩ ⟨r + 1, rfl⟩)
        exact lt_of_not_lt_fin (fun hgt ↦ hnc (Or.inr ⟨hgt, h1_lt_even,
          hlt_max ⟨2 * (r + 1), by omega⟩ (by dsimp; omega)⟩)) (by dsimp; omega)
    have heq_m : (⟨2 * m + 1, by omega⟩ : Fin (2 * n)) = umin := Fin.ext hm.symm
    exact not_lt_of_ge (hmin_le ⟨1, by omega⟩) (heq_m ▸ hstep_m m (by omega) le_rfl)
  have h1_min : ∀ x : Fin (2 * n), x.val ≠ 1 → σ ⟨1, by omega⟩ < σ x := fun x hx1 ↦
    lt_of_le_of_ne ((Fin.ext (by dsimp; omega) : umin = ⟨1, by omega⟩) ▸ hmin_le x)
      fun h ↦ hx1 (congrArg Fin.val (σ.injective h)).symm
  have hlt2 : ∀ r : ℕ, 1 ≤ r → (hr : r ≤ n - 1) →
      σ ⟨2 * r + 1, by omega⟩ < σ ⟨2, by omega⟩ := by
    intro r hr1 hr2; induction r with
    | zero => omega
    | succ r ih =>
      have hodd := (cyclicPred_succ_fin h2n (2 * (r + 1)) (by omega) ▸
        hsign_odd ⟨2 * (r + 1) + 1, by omega⟩ ⟨r + 1, rfl⟩ :
          σ ⟨2 * (r + 1) + 1, by omega⟩ < σ ⟨2 * (r + 1), by omega⟩)
      rcases eq_or_ne r 0 with rfl | hr0
      · exact hodd
      · have hpr_ev : cyclicPred h2n ⟨2 * (r + 1), by omega⟩ = ⟨2 * r + 1, by omega⟩ := by
          convert cyclicPred_of_pos h2n (2 * (r + 1)) (by omega) (by omega) using 1
          exact Fin.ext (by dsimp; omega)
        have hnc := no_crossing_ord hσ (i := ⟨2, by omega⟩) (j := ⟨2 * (r + 1), by omega⟩)
          ⟨r + 2, by dsimp; omega⟩ (by rw [foldedCreasePos_const, foldedCreasePos_const]; simp)
          (Or.inl ⟨by rw [cyclicPred_succ_fin h2n 1 (by omega)], rfl⟩)
          (Or.inl ⟨by rw [hpr_ev], rfl⟩) (h1_min ⟨2, by omega⟩ (by dsimp; omega))
          (hpr_ev ▸ hsign_even ⟨2 * (r + 1), by omega⟩ ⟨r + 1, by dsimp; omega⟩)
        exact lt_trans hodd <| lt_of_not_lt_fin (fun hgt ↦
          hnc (Or.inl ⟨h1_min ⟨2 * r + 1, by omega⟩ (by dsimp; omega),
            ih (by omega) (by omega), hgt⟩)) (by dsimp; omega)
  have hpred0 : cyclicPred h2n ⟨0, h2n⟩ = ⟨2 * n - 1, by omega⟩ := Fin.ext (by simp)
  have hlt2_last : σ ⟨2 * n - 1, by omega⟩ < σ ⟨2, by omega⟩ :=
    (Fin.ext (by dsimp; omega) :
      (⟨2 * (n - 1) + 1, by omega⟩ : Fin (2 * n)) = ⟨2 * n - 1, by omega⟩) ▸
      hlt2 (n - 1) (by omega) le_rfl
  have hlast_lt0 : σ ⟨2 * n - 1, by omega⟩ < σ ⟨0, h2n⟩ :=
    hlt_max ⟨2 * n - 1, by omega⟩ (by dsimp; omega)
  have h1_lt_last : σ ⟨1, by omega⟩ < σ ⟨2 * n - 1, by omega⟩ :=
    h1_min ⟨2 * n - 1, by omega⟩ (by dsimp; omega)
  exact no_crossing_ord hσ (i := ⟨2, by omega⟩) (j := ⟨0, h2n⟩)
    (show Even ((2 : ℕ) + 0) by decide)
    (by rw [foldedCreasePos_const, foldedCreasePos_const]; simp)
    (Or.inl ⟨by rw [cyclicPred_succ_fin h2n 1 (by omega)], rfl⟩)
    (Or.inl ⟨congrArg σ hpred0.symm, rfl⟩)
    (h1_min ⟨2, by omega⟩ (by dsimp; omega)) hlast_lt0
    (Or.inl ⟨h1_lt_last, hlt2_last, hlt_max ⟨2, by omega⟩ (by dsimp; omega)⟩)

/-- For `2 ≤ n` and any constant sector angle sequence `fun _ ↦ c`, no flat-foldable MV
assignment can be constant: there exists a sector `i` whose two bounding creases have opposite
signs. -/
theorem exists_ne_cyclicSucc_of_const {n : ℕ} (hn2 : 2 ≤ n) {c : R}
    {f : MVAssignment (Fin (2 * n))}
    (hfold : IsFoldableFlatVertex (by omega) (fun _ ↦ c) f) :
    ∃ i : Fin (2 * n), f i ≠ f (cyclicSucc (by omega) i) := by
  rw [not_const_of_ne_cyclicSucc]; by_contra hconst; push Not at hconst
  cases hf0 : f ⟨0, by omega⟩ with
  | mountain =>
    exact not_all_mountain_of_const hn2 ((funext fun i ↦ (hconst i).trans hf0) ▸ hfold)
  | valley =>
    have hf : f.flip = fun _ ↦ .mountain := funext fun i ↦ by simp [hconst i, hf0]
    exact not_all_mountain_of_const hn2 (hf ▸ (isFoldableFlatVertex_flip_iff _ _ _).mpr hfold)

end ConstantNonConst

/-! ### Section 3: Geometric Maekawa--Justin and constant-angle characterization -/

section MaekawaAndConst

private lemma cyclicAdd_cancel_fin {m : ℕ} (hm : 0 < m) (a b : Fin m) :
    (⟨(a.val + (b.val + m - a.val) % m) % m, Nat.mod_lt _ hm⟩ : Fin m) = b :=
  Fin.ext <| by dsimp; rw [Nat.add_mod_mod,
    show a.val + (b.val + m - a.val) = b.val + m by have := a.isLt; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]

/-- Every non-constant angle sequence on `Fin (2 * n)` (`0 < n`) admits a local-minimum
equal-angle run achieving the global minimum angle. -/
theorem exists_globalMin_run_of_not_const {R : Type*} [LinearOrder R] {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} (hnc : ∃ a b : Fin (2 * n), α a ≠ α b) :
    ∃ (i : Fin (2 * n)) (k : ℕ),
      IsLocalMinEqualAngleRun hn α i k ∧ ∀ j : Fin (2 * n), α i ≤ α j := by
  let h2n : 0 < 2 * n := by omega
  obtain ⟨m₀, _, hm₀⟩ :=
    Finset.exists_min_image Finset.univ α ⟨⟨0, h2n⟩, Finset.mem_univ _⟩
  have hm₀_le : ∀ j, α m₀ ≤ α j := fun j ↦ hm₀ j (Finset.mem_univ j)
  obtain ⟨b, hb⟩ : ∃ b : Fin (2 * n), α m₀ < α b := by
    rcases hnc with ⟨a, b, hab⟩
    exact if ha : α a = α m₀ then
        ⟨b, lt_of_le_of_ne (hm₀_le b) fun h ↦ hab (ha.trans h)⟩
      else ⟨a, lt_of_le_of_ne (hm₀_le a) (Ne.symm ha)⟩
  have hex_r : ∃ r : ℕ, α ⟨(b.val + r) % (2 * n), Nat.mod_lt _ h2n⟩ = α m₀ :=
    ⟨(m₀.val + 2 * n - b.val) % (2 * n), by rw [cyclicAdd_cancel_fin h2n b m₀]⟩
  classical
  let r := Nat.find hex_r
  have hr_eq : α ⟨(b.val + r) % (2 * n), Nat.mod_lt _ h2n⟩ = α m₀ := Nat.find_spec hex_r
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ ne_of_gt hb <|
    (Fin.ext (by dsimp; rw [hr0, add_zero, Nat.mod_eq_of_lt b.isLt]) :
      (⟨(b.val + r) % (2 * n), Nat.mod_lt _ h2n⟩ : Fin (2 * n)) = b) ▸ hr_eq
  let i : Fin (2 * n) := ⟨(b.val + r) % (2 * n), Nat.mod_lt _ h2n⟩
  have hi_pred : α i < α (cyclicPred h2n i) := by
    have hpred :
        cyclicPred h2n i = ⟨(b.val + (r - 1)) % (2 * n), Nat.mod_lt _ h2n⟩ := Fin.ext <| by
      simp only [cyclicPred_val, i]
      rw [show (b.val + r) % (2 * n) + 2 * n - 1 = (b.val + r) % (2 * n) + (2 * n - 1) by omega,
        Nat.mod_add_mod, show b.val + r + (2 * n - 1) = (b.val + (r - 1)) + 2 * n by omega,
        Nat.add_mod_right]
    rw [hr_eq, hpred]
    exact lt_of_le_of_ne (hm₀_le _) (Ne.symm (Nat.find_min hex_r (show r - 1 < r by omega)))
  have hex_t : ∃ t : ℕ, α ⟨(i.val + t) % (2 * n), Nat.mod_lt _ h2n⟩ ≠ α m₀ :=
    ⟨(b.val + 2 * n - i.val) % (2 * n), by rw [cyclicAdd_cancel_fin h2n i b]; exact ne_of_gt hb⟩
  let t := Nat.find hex_t
  have ht_ne : α ⟨(i.val + t) % (2 * n), Nat.mod_lt _ h2n⟩ ≠ α m₀ := Nat.find_spec hex_t
  have ht_pos : 0 < t := Nat.pos_of_ne_zero fun ht0 ↦ ht_ne <|
    (Fin.ext (by dsimp; rw [ht0, add_zero, Nat.mod_eq_of_lt i.isLt]) :
      (⟨(i.val + t) % (2 * n), Nat.mod_lt _ h2n⟩ : Fin (2 * n)) = i).symm ▸ hr_eq
  have ht_lt : t < 2 * n := by
    have hpred_idx : (⟨(i.val + (2 * n - 1)) % (2 * n), Nat.mod_lt _ h2n⟩ : Fin (2 * n)) =
        cyclicPred h2n i := Fin.ext <| by simp only [cyclicPred_val]; congr 1; omega
    have := Nat.find_min' hex_t (by rw [hpred_idx]; exact ne_of_gt (hr_eq ▸ hi_pred)); omega
  refine ⟨i, t - 1, ⟨by omega, fun j hj ↦ ?_, hi_pred, ?_⟩,
    fun j ↦ hr_eq.symm ▸ hm₀_le j⟩
  · rw [hr_eq]; by_contra hne; exact Nat.find_min hex_t (show j < t by omega) hne
  · rw [hr_eq, show (⟨(i.val + (t - 1) + 1) % (2 * n), Nat.mod_lt _ h2n⟩ : Fin (2 * n)) =
        ⟨(i.val + t) % (2 * n), Nat.mod_lt _ h2n⟩ from Fin.ext (by dsimp; congr 1; omega)]
    exact lt_of_le_of_ne (hm₀_le _) ht_ne.symm

variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

private lemma exists_weakLocalMin_and_ne_cyclicSucc {n : ℕ} (hn2 : 2 ≤ n)
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hfold : IsFoldableFlatVertex (by omega) α f) :
    ∃ i : Fin (2 * n),
      IsWeakLocalMin (by omega) α i ∧ f i ≠ f (cyclicSucc (by omega) i) := by
  by_cases hconst : ∀ j : Fin (2 * n), α j = α ⟨0, by omega⟩
  · obtain ⟨i, hi⟩ := exists_ne_cyclicSucc_of_const hn2
      ((funext hconst : α = fun _ ↦ α ⟨0, by omega⟩) ▸ hfold)
    exact ⟨i, ⟨le_of_eq ((hconst i).trans (hconst _).symm),
      le_of_eq ((hconst i).trans (hconst _).symm)⟩, hi⟩
  · push Not at hconst; obtain ⟨j₀, hj₀⟩ := hconst
    obtain ⟨i, k, hrun, hmin⟩ :=
      exists_globalMin_run_of_not_const (by omega) ⟨j₀, ⟨0, by omega⟩, hj₀⟩
    obtain ⟨j, hj, hne⟩ := exists_ne_cyclicSucc_in_run (by omega) hpos hK hfold hrun
    let idx : Fin (2 * n) := ⟨(i.val + j) % (2 * n), Nat.mod_lt _ (by omega)⟩
    have hα_idx : α idx = α i := hrun.2.1 j hj
    exact ⟨idx, ⟨hα_idx.symm ▸ hmin _, hα_idx.symm ▸ hmin _⟩, hne⟩

/-- **Geometric Maekawa--Justin theorem**: every geometrically flat-foldable MV assignment on a
positive Kawasaki angle sequence automatically satisfies `M - V = ±2`. -/
theorem satisfiesMaekawa_of_isFoldableFlatVertex {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} {f : MVAssignment (Fin (2 * n))}
    (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α)
    (hfold : IsFoldableFlatVertex hn α f) : f.SatisfiesMaekawa := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact (isFoldableFlatVertex_one_iff_satisfiesMaekawa hpos f).mp hfold
    · have hn2 : 2 ≤ n + 1 := by omega
      obtain ⟨i, hmin, hne⟩ := exists_weakLocalMin_and_ne_cyclicSucc hn2 hpos hK hfold
      exact (satisfiesMaekawa_crimpMV_iff hn2 hne).mp <|
        ih (by omega) (isPositiveAngleSeq_crimpAngles hn2 hpos hmin)
          (satisfiesKawasaki_crimpAngles hn2 i hK)
          ((isFoldableFlatVertex_iff_crimp hn2 hpos hK hmin hne).mp hfold)

private lemma exists_ne_cyclicSucc_of_satisfiesMaekawa {n : ℕ} (hn2 : 2 ≤ n)
    {f : MVAssignment (Fin (2 * n))} (hM : f.SatisfiesMaekawa) :
    ∃ i : Fin (2 * n), f i ≠ f (cyclicSucc (by omega) i) := by
  rw [not_const_of_ne_cyclicSucc]; by_contra hconst; push Not at hconst
  have hdiff : f.mvDiff = (2 * n : ℤ) * (f ⟨0, by omega⟩).toInt := by
    rw [MVAssignment.mvDiff_eq_sum_toInt,
      show (∑ i : Fin (2 * n), (f i).toInt) =
          ∑ _ : Fin (2 * n), (f ⟨0, by omega⟩).toInt from
        Finset.sum_congr rfl fun i _ ↦ by rw [hconst i],
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  rw [MVAssignment.satisfiesMaekawa_iff, hdiff] at hM
  cases hf0 : f ⟨0, by omega⟩ <;> rw [hf0] at hM <;> simp at hM <;> omega

/-- For constant positive sector angles `c > 0`, an MV assignment is geometrically flat-foldable
if and only if it satisfies the Maekawa--Justin condition `M - V = ±2`. -/
theorem isFoldableFlatVertex_const_iff_satisfiesMaekawa {n : ℕ} (hn : 0 < n) {c : R} (hc : 0 < c)
    (f : MVAssignment (Fin (2 * n))) :
    IsFoldableFlatVertex hn (fun _ ↦ c) f ↔ f.SatisfiesMaekawa := by
  refine ⟨satisfiesMaekawa_of_isFoldableFlatVertex hn (fun _ ↦ hc)
    (alternatingAngleSum_const_zero n c), fun hM ↦ ?_⟩
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact (isFoldableFlatVertex_one_iff_satisfiesMaekawa (fun _ ↦ hc) f).mpr hM
    · have hn2 : 2 ≤ n + 1 := by omega
      obtain ⟨i, hne⟩ := exists_ne_cyclicSucc_of_satisfiesMaekawa hn2 hM
      have hcrimp_const : crimpAngles hn2 i (fun _ : Fin (2 * (n + 1)) ↦ c) = fun _ ↦ c := by
        ext u; simp [crimpAngles_def, crimpAnglesAtOne_def]
      exact isFoldableFlatVertex_of_crimp hn2 (fun _ ↦ hc)
        (alternatingAngleSum_const_zero (n + 1) c) ⟨le_rfl, le_rfl⟩ hne
        (hcrimp_const.symm ▸ ih (by omega) (crimpMV hn2 i f)
          ((satisfiesMaekawa_crimpMV_iff hn2 hne).mpr hM))

/-- A constant positive angle sequence of length `2 * n` has exactly `2 * (2 * n).choose (n - 1)`
geometrically flat-foldable MV assignments. -/
theorem flatVertexFoldCount_const {n : ℕ} (hn : 0 < n) {c : R} (hc : 0 < c) :
    flatVertexFoldCount hn (fun _ ↦ c) = 2 * (2 * n).choose (n - 1) := by
  rw [flatVertexFoldCount_eq_card_filter,
    show Finset.univ.filter (IsFoldableFlatVertex hn (fun _ ↦ c)) =
      Finset.univ.filter (fun f : MVAssignment (Fin (2 * n)) ↦ f.SatisfiesMaekawa) by
      ext f; simp [isFoldableFlatVertex_const_iff_satisfiesMaekawa hn hc]]
  exact MVAssignment.card_satisfiesMaekawa_eq_two_mul_choose (Fintype.card_fin (2 * n)) hn

end MaekawaAndConst

/-! ### Section 4: Pointing-up / pointing-down symmetry and evenness -/

section Evenness
variable {R : Type*} [AddCommGroup R] [LinearOrder R]

private lemma card_filter_eq_two_mul_of_flip {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R)
    (P Q : MVAssignment (Fin (2 * n)) → Prop) [DecidablePred P]
    (hpart : ∀ f, IsFoldableFlatVertex hn α f → (P f ↔ ¬ Q f))
    (hflip : ∀ f, P f ↔ Q f.flip) :
    (Finset.univ.filter (IsFoldableFlatVertex hn α)).card =
      2 * (Finset.univ.filter (fun f ↦ IsFoldableFlatVertex hn α f ∧ P f)).card := by
  classical
  let S₀ := Finset.univ.filter (fun f ↦ IsFoldableFlatVertex hn α f ∧ P f)
  let S₁ := Finset.univ.filter (fun f ↦ IsFoldableFlatVertex hn α f ∧ Q f)
  have hunion : Finset.univ.filter (IsFoldableFlatVertex hn α) = S₀ ∪ S₁ := by
    ext f; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hf ↦ if hp : P f then Or.inl ⟨hf, hp⟩
      else Or.inr ⟨hf, not_not.mp ((hpart f hf).not.mp hp)⟩,
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun f h0 h1 ↦
    ((hpart f (Finset.mem_filter.mp h0).2.1).mp (Finset.mem_filter.mp h0).2.2)
      (Finset.mem_filter.mp h1).2.2
  have hcard : S₁.card = S₀.card := Finset.card_bij (fun f _ ↦ f.flip)
    (fun f hf ↦ by
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact ⟨(isFoldableFlatVertex_flip_iff hn α f).mpr hf.1,
        (hflip f.flip).mpr (by simpa using hf.2)⟩)
    (fun _ _ _ _ h ↦ MVAssignment.flip.injective h)
    (fun f hf ↦ ⟨f.flip, by
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      exact ⟨(isFoldableFlatVertex_flip_iff hn α f).mpr hf.1, (hflip f).mp hf.2⟩,
      MVAssignment.flip_flip f⟩)
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard]
  change S₀.card + S₀.card = 2 * S₀.card; omega

/-- The number of flat-foldable MV assignments for any angle sequence `α` is even (since sign flip
is a fixed-point-free involution on foldable assignments). -/
theorem even_flatVertexFoldCount {n : ℕ} (hn : 0 < n) (α : Fin (2 * n) → R) :
    Even (flatVertexFoldCount hn α) := by
  rw [flatVertexFoldCount_eq_card_filter,
    card_filter_eq_two_mul_of_flip hn α (fun f ↦ f ⟨0, by omega⟩ = .mountain)
      (fun f ↦ f ⟨0, by omega⟩ = .valley)
      (fun f _ ↦ by cases f ⟨0, by omega⟩ <;> decide)
      (fun f ↦ by cases h : f ⟨0, by omega⟩ <;> simp [h])]
  exact even_two_mul _

end Evenness

section PointingUp
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- On any positive Kawasaki angle sequence, the total number of flat-foldable MV assignments is
twice the number of pointing-up (`M - V = 2`) flat-foldable MV assignments. -/
theorem flatVertexFoldCount_eq_two_mul_pointingUp {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α) :
    flatVertexFoldCount hn α =
      2 * (Finset.univ.filter (fun f : MVAssignment (Fin (2 * n)) ↦
        IsFoldableFlatVertex hn α f ∧ f.IsPointingUp)).card := by
  rw [flatVertexFoldCount_eq_card_filter]
  exact card_filter_eq_two_mul_of_flip hn α MVAssignment.IsPointingUp MVAssignment.IsPointingDown
    (fun f hf ↦ ⟨fun hu hd ↦ MVAssignment.not_isPointingUp_and_isPointingDown f ⟨hu, hd⟩,
      fun hnd ↦ (satisfiesMaekawa_of_isFoldableFlatVertex hn hpos hK hf).resolve_right hnd⟩)
    (fun f ↦ (MVAssignment.isPointingDown_flip_iff f).symm)

end PointingUp

/-! ### Section 5: Universal single-vertex fold-count bounds -/

section UniversalBounds
variable {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Universal upper bound: every positive Kawasaki angle sequence of length `2 * n` has at most
`2 * (2 * n).choose (n - 1)` geometrically flat-foldable MV assignments. -/
theorem flatVertexFoldCount_le_two_mul_choose {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α) :
    flatVertexFoldCount hn α ≤ 2 * (2 * n).choose (n - 1) := by
  rw [flatVertexFoldCount_eq_card_filter,
    ← MVAssignment.card_satisfiesMaekawa_eq_two_mul_choose (E := Fin (2 * n))
      (Fintype.card_fin (2 * n)) hn]
  exact Finset.card_le_card fun f hf ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ f, satisfiesMaekawa_of_isFoldableFlatVertex hn hpos hK
      (Finset.mem_filter.mp hf).2⟩

private def uncrimpMVAtOne {n : ℕ} (hn2 : 2 ≤ n) (b : Bool)
    (g : MVAssignment (Fin (2 * (n - 1)))) : MVAssignment (Fin (2 * n)) :=
  fun i ↦ if i.val = 0 then g ⟨0, by omega⟩
    else if i.val = 1 then (if b then .mountain else .valley)
    else if i.val = 2 then (if b then .valley else .mountain)
    else g ⟨i.val - 2, by have := i.isLt; omega⟩

private lemma crimpMVAtOne_uncrimpMVAtOne {n : ℕ} (hn2 : 2 ≤ n) (b : Bool)
    (g : MVAssignment (Fin (2 * (n - 1)))) :
    crimpMVAtOne hn2 (uncrimpMVAtOne hn2 b g) = g := by
  ext u; by_cases hu0 : u.val = 0
  · rw [show u = ⟨0, by omega⟩ from Fin.ext hu0]; simp [crimpMVAtOne_apply, uncrimpMVAtOne]
  · simp [crimpMVAtOne_apply, crimpKeepIdx_val, uncrimpMVAtOne, hu0]

/-- Universal lower bound: every positive Kawasaki angle sequence of length `2 * n` has at least
`2 ^ n` geometrically flat-foldable MV assignments. -/
theorem two_pow_le_flatVertexFoldCount {n : ℕ} (hn : 0 < n)
    {α : Fin (2 * n) → R} (hpos : IsPositiveAngleSeq α) (hK : SatisfiesKawasaki α) :
    2 ^ n ≤ flatVertexFoldCount hn α := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [flatVertexFoldCount_one hpos]; norm_num
    · have hn2 : 2 ≤ n + 1 := by omega
      obtain ⟨i, _, hi_min⟩ :=
        Finset.exists_min_image Finset.univ α ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hmin : IsWeakLocalMin (by omega) α i :=
        ⟨hi_min _ (Finset.mem_univ _), hi_min _ (Finset.mem_univ _)⟩
      let s := (i.val + 2 * (n + 1) - 1) % (2 * (n + 1))
      set β := shiftAngles (by omega) s α
      have hmin1 := isWeakLocalMin_one_shiftAngles hn2 hmin
      have hposβ := isPositiveAngleSeq_shiftAngles (by omega) s hpos
      have ih' := ih (by omega) (isPositiveAngleSeq_crimpAnglesAtOne hn2 hposβ hmin1)
        (satisfiesKawasaki_crimpAnglesAtOne hn2 (satisfiesKawasaki_shiftAngles (by omega) s hK))
      rw [← flatVertexFoldCount_shift (by omega) s hK, show 2 ^ (n + 1) = 2 * 2 ^ n by ring]
      refine le_trans (Nat.mul_le_mul_left 2 ih') ?_
      rw [flatVertexFoldCount_eq_card_filter, flatVertexFoldCount_eq_card_filter]
      let S' := Finset.univ.filter (IsFoldableFlatVertex (by omega) (crimpAnglesAtOne hn2 β))
      rw [← show ((Finset.univ : Finset Bool) ×ˢ S').card = 2 * S'.card by simp]
      refine Finset.card_le_card_of_injOn (fun p ↦ uncrimpMVAtOne hn2 p.1 p.2)
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_)
      · rcases Finset.mem_product.mp hp with ⟨_, hg⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          isFoldableFlatVertex_of_crimpAtOne hn2 hposβ hmin1
            (by cases hb : p.1 <;> simp [uncrimpMVAtOne, hb])
            (by rw [crimpMVAtOne_uncrimpMVAtOne]; exact (Finset.mem_filter.mp hg).2)⟩
      · have hb : p₁.1 = p₂.1 := by
          have h1 := congrFun heq ⟨1, by omega⟩
          cases hb1 : p₁.1 <;> cases hb2 : p₂.1 <;> simp [uncrimpMVAtOne, hb1, hb2] at h1 ⊢
        exact Prod.ext hb <| by
          simpa [crimpMVAtOne_uncrimpMVAtOne] using congrArg (crimpMVAtOne hn2) heq

end UniversalBounds

end OrigamiFlatFold
