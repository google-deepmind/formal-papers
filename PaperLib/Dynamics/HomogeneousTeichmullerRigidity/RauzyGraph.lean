module

public import PaperLib.Dynamics.Teichmuller.RauzyVeech.Aperiodicity
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.Iteration
public import PaperLib.Dynamics.Teichmuller.RauzyVeech.RokhlinCone

/-!
# Combinatorial Rauzy Graph and Strictly Positive Loops

Under standard Lean axioms, combinatorial Rauzy–Veech graph theory supporting the recurrence and
monodromy proofs for
`Dynamics.forniAvilaViana_rauzyVeech_simpleLyapunovSpectrum`.

## Main declarations

- `Dynamics.fvStepPerm`, `Dynamics.fvStepWinner`, `Dynamics.fvStepLoser`, `Dynamics.fvStepMat`,
  `Dynamics.fvPathPerm`, `Dynamics.fvPathMat`, `Dynamics.fvColSum`: combinatorial Rauzy–Veech
  transitions, cocycle matrices, and column sums indexed by `List Bool`.
- `Dynamics.rvPathPerm_replicate_false`, `Dynamics.rvPathPerm_replicate_true`,
  `Dynamics.rvPathMat_replicate_false`: simple Rauzy cycles and their transvection matrices.
- `Dynamics.exists_rvReturnPath`: strong connectivity of the Rauzy graph.
- `Dynamics.exists_rvPath_rightEnd`: every label reaches a right-end position.
- `Dynamics.exists_pos_rvLoop`: existence of a strictly positive-matrix Rauzy loop `γ₀` at every
  irreducible permutation pair `π`.
-/

@[expose] public section

open Function
open scoped BigOperators Matrix

namespace Dynamics

section CombinatorialRauzyGraph

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- One combinatorial Rauzy–Veech step: `false` is Type 0 (top wins), `true` is Type 1
(bottom wins). -/
def fvStepPerm (t : Bool) (π : PermPair 𝒜) : PermPair 𝒜 :=
  if t then (rvZeroPerm π.swap).swap else rvZeroPerm π

lemma fvStepPerm_def (t : Bool) (π : PermPair 𝒜) :
    fvStepPerm t π = if t then (rvZeroPerm π.swap).swap else rvZeroPerm π := rfl

@[simp, grind =] lemma fvStepPerm_false (π : PermPair 𝒜) :
    fvStepPerm false π = rvZeroPerm π := rfl

@[simp, grind =] lemma fvStepPerm_true (π : PermPair 𝒜) :
    fvStepPerm true π = (rvZeroPerm π.swap).swap := rfl

@[simp, grind =] lemma fvStepPerm_swap (t : Bool) (π : PermPair 𝒜) :
    fvStepPerm (!t) π.swap = (fvStepPerm t π).swap := by
  cases t <;> simp [fvStepPerm]

/-- Winning label of combinatorial Rauzy step `t` at `π`. -/
def fvStepWinner (t : Bool) (π : PermPair 𝒜) : 𝒜 :=
  if t then botRightLabel π else topRightLabel π

lemma rvStepWinner_def (t : Bool) (π : PermPair 𝒜) :
    fvStepWinner t π = if t then botRightLabel π else topRightLabel π := rfl

@[simp, grind =] lemma fvStepWinner_false (π : PermPair 𝒜) :
    fvStepWinner false π = topRightLabel π := rfl

@[simp, grind =] lemma fvStepWinner_true (π : PermPair 𝒜) :
    fvStepWinner true π = botRightLabel π := rfl

/-- Losing label of combinatorial Rauzy step `t` at `π`. -/
def fvStepLoser (t : Bool) (π : PermPair 𝒜) : 𝒜 :=
  if t then topRightLabel π else botRightLabel π

lemma rvStepLoser_def (t : Bool) (π : PermPair 𝒜) :
    fvStepLoser t π = if t then topRightLabel π else botRightLabel π := rfl

@[simp, grind =] lemma fvStepLoser_false (π : PermPair 𝒜) :
    fvStepLoser false π = botRightLabel π := rfl

@[simp, grind =] lemma fvStepLoser_true (π : PermPair 𝒜) :
    fvStepLoser true π = topRightLabel π := rfl

/-- Elementary `SL(ℤ^𝒜)` matrix `I + E_{win, lose}` of combinatorial step `t` at `π`. -/
noncomputable def fvStepMat (t : Bool) (π : PermPair 𝒜) : Matrix 𝒜 𝒜 ℤ :=
  elemAddMat (fvStepWinner t π) (fvStepLoser t π)

lemma fvStepMat_def (t : Bool) (π : PermPair 𝒜) :
    fvStepMat t π = elemAddMat (fvStepWinner t π) (fvStepLoser t π) := rfl

@[simp, grind =] lemma rvStepMat_swap (t : Bool) (π : PermPair 𝒜) :
    fvStepMat (!t) π.swap = fvStepMat t π := by
  cases t <;> simp [fvStepMat, fvStepWinner, fvStepLoser]

lemma isIrred_fvStepPerm {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (t : Bool) : IsIrreduciblePermPair (fvStepPerm t π) := by
  cases t
  · exact isIrreduciblePermPair_rvZeroPerm hπ hm
  · exact (isIrreduciblePermPair_rvZeroPerm hπ.swap hm).swap

lemma rvStepMat_entry_nonneg (t : Bool) (π : PermPair 𝒜) (α β : 𝒜) :
    0 ≤ fvStepMat t π α β := by
  rw [fvStepMat_def, elemAddMat_apply]; split_ifs <;> norm_num

lemma rvStepMat_diag_eq_one {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (t : Bool) (α : 𝒜) : fvStepMat t π α α = 1 := by
  have hne := hπ.topRightLabel_ne_botRightLabel hm
  rw [fvStepMat_def, elemAddMat_apply]
  cases t
  · simp [fvStepWinner, fvStepLoser,
      show ¬ (α = topRightLabel π ∧ α = botRightLabel π) from fun h ↦ hne (h.1 ▸ h.2)]
  · simp [fvStepWinner, fvStepLoser,
      show ¬ (α = botRightLabel π ∧ α = topRightLabel π) from fun h ↦ hne (h.2 ▸ h.1)]

lemma det_fvStepMat [DecidableEq 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (t : Bool) : (fvStepMat t π).det = 1 := by
  have hne := hπ.topRightLabel_ne_botRightLabel hm
  rw [fvStepMat_def, elemAddMat_eq_transvection]
  cases t
  · exact Matrix.det_transvection_of_ne _ _ hne 1
  · exact Matrix.det_transvection_of_ne _ _ hne.symm 1

lemma transpose_rvStepMat_mul_ietIntersectionMatrix {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (t : Bool) :
    (fvStepMat t π)ᵀ * ietIntersectionMatrix π * fvStepMat t π =
      ietIntersectionMatrix (fvStepPerm t π) := by
  classical
  have hne := hπ.topRightLabel_ne_botRightLabel hm
  let ℓ : 𝒜 → ℝ := fun α ↦
    if α = fvStepWinner t π then 2 else 1
  have hlt : ℓ (fvStepLoser t π) < ℓ (fvStepWinner t π) := by
    have hwl : fvStepWinner t π ≠ fvStepLoser t π := by
      cases t
      · exact hne
      · exact hne.symm
    simp [ℓ, hwl.symm]
  have hℓ_ne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π) := by
    cases t
    · exact hlt.ne'
    · exact hlt.ne
  have hmat : rauzyVeechMatrix π ℓ = fvStepMat t π := by
    cases t
    · exact rauzyVeechMatrix_of_typeZero hlt
    · exact rauzyVeechMatrix_of_typeOne hlt
  have hperm : (rauzyVeechStep π ℓ).1 = fvStepPerm t π := by
    cases t
    · rw [rauzyVeechStep_of_typeZero hlt]; rfl
    · rw [rauzyVeechStep_of_typeOne hlt]; rfl
  simpa only [hmat, hperm] using transpose_rauzyVeechMatrix_mul_ietIntersectionMatrix hπ hm hℓ_ne

/-- Permutation pair reached by following a combinatorial path `γ : List Bool` from `π`. -/
def fvPathPerm : List Bool → PermPair 𝒜 → PermPair 𝒜
  | [], π => π
  | t :: γ, π => fvPathPerm γ (fvStepPerm t π)

lemma rvPathPerm_def (γ : List Bool) (π : PermPair 𝒜) :
    fvPathPerm γ π = γ.foldl (fun p t ↦ fvStepPerm t p) π := by
  induction γ generalizing π with
  | nil => rfl
  | cons t γ ih => exact ih (fvStepPerm t π)

@[simp, grind =] lemma fvPathPerm_nil (π : PermPair 𝒜) : fvPathPerm [] π = π := rfl

@[simp, grind =] lemma fvPathPerm_cons (t : Bool) (γ : List Bool) (π : PermPair 𝒜) :
    fvPathPerm (t :: γ) π = fvPathPerm γ (fvStepPerm t π) := rfl

lemma fvPathPerm_append (γ₁ γ₂ : List Bool) (π : PermPair 𝒜) :
    fvPathPerm (γ₁ ++ γ₂) π = fvPathPerm γ₂ (fvPathPerm γ₁ π) := by
  induction γ₁ generalizing π with
  | nil => rfl
  | cons t γ ih => exact ih (fvStepPerm t π)

lemma rvPathPerm_swap (γ : List Bool) (π : PermPair 𝒜) :
    fvPathPerm (γ.map (!·)) π.swap = (fvPathPerm γ π).swap := by
  induction γ generalizing π with
  | nil => rfl
  | cons t γ ih => simp [fvStepPerm_swap, ih]

lemma isIrred_fvPathPerm {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) : IsIrreduciblePermPair (fvPathPerm γ π) := by
  induction γ generalizing π with
  | nil => exact hπ
  | cons t γ ih => exact ih (isIrred_fvStepPerm hπ hm t)

/-- Product `SL(ℤ^𝒜)` cocycle matrix along a combinatorial Rauzy path `γ` starting at `π`. -/
noncomputable def fvPathMat : List Bool → PermPair 𝒜 → Matrix 𝒜 𝒜 ℤ
  | [], _ => let := Classical.typeDecidableEq 𝒜; 1
  | t :: γ, π => fvStepMat t π * fvPathMat γ (fvStepPerm t π)

@[simp, grind =] lemma fvPathMat_nil (π : PermPair 𝒜) :
    fvPathMat [] π = (let := Classical.typeDecidableEq 𝒜; 1) := rfl

@[simp, grind =] lemma fvPathMat_cons (t : Bool) (γ : List Bool) (π : PermPair 𝒜) :
    fvPathMat (t :: γ) π = fvStepMat t π * fvPathMat γ (fvStepPerm t π) := rfl

lemma fvPathMat_append (γ₁ γ₂ : List Bool) (π : PermPair 𝒜) :
    fvPathMat (γ₁ ++ γ₂) π = fvPathMat γ₁ π * fvPathMat γ₂ (fvPathPerm γ₁ π) := by
  classical
  induction γ₁ generalizing π with
  | nil =>
    change fvPathMat γ₂ π = (let := Classical.typeDecidableEq 𝒜; 1) * fvPathMat γ₂ π
    have h1 : (let := Classical.typeDecidableEq 𝒜; (1 : Matrix 𝒜 𝒜 ℤ)) = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [h1, Matrix.one_mul]
  | cons t γ ih =>
    simp only [List.cons_append, fvPathMat_cons, fvPathPerm_cons, ih, Matrix.mul_assoc]

lemma rvPathMat_swap (γ : List Bool) (π : PermPair 𝒜) :
    fvPathMat (γ.map (!·)) π.swap = fvPathMat γ π := by
  induction γ generalizing π with
  | nil => rfl
  | cons t γ ih => simp [rvStepMat_swap, fvStepPerm_swap, ih]

lemma rvPathMat_entry_nonneg (γ : List Bool) (π : PermPair 𝒜) (α β : 𝒜) :
    0 ≤ fvPathMat γ π α β := by
  classical
  induction γ generalizing π α β with
  | nil =>
    change 0 ≤ (let := Classical.typeDecidableEq 𝒜; (1 : Matrix 𝒜 𝒜 ℤ)) α β
    simp only [Matrix.one_apply]; split_ifs <;> omega
  | cons t γ ih =>
    rw [fvPathMat_cons, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (rvStepMat_entry_nonneg t π α k) (ih _ k β)

lemma one_le_fvPathMat_diag {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) (α : 𝒜) : 1 ≤ fvPathMat γ π α α := by
  classical
  induction γ generalizing π with
  | nil =>
    change 1 ≤ (let := Classical.typeDecidableEq 𝒜; (1 : Matrix 𝒜 𝒜 ℤ)) α α
    simp
  | cons t γ ih =>
    rw [fvPathMat_cons, Matrix.mul_apply]
    have hterm : 1 ≤ fvStepMat t π α α * fvPathMat γ (fvStepPerm t π) α α := by
      rw [rvStepMat_diag_eq_one hπ hm t α, one_mul]
      exact ih (isIrred_fvStepPerm hπ hm t)
    calc (1 : ℤ) ≤ fvStepMat t π α α * fvPathMat γ (fvStepPerm t π) α α := hterm
      _ ≤ ∑ k : 𝒜, fvStepMat t π α k * fvPathMat γ (fvStepPerm t π) k α :=
        Finset.single_le_sum (f := fun k ↦ fvStepMat t π α k * fvPathMat γ (fvStepPerm t π) k α)
          (fun k _ ↦ mul_nonneg (rvStepMat_entry_nonneg t π α k)
            (rvPathMat_entry_nonneg γ (fvStepPerm t π) k α)) (Finset.mem_univ α)

lemma det_fvPathMat [DecidableEq 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) : (fvPathMat γ π).det = 1 := by
  induction γ generalizing π with
  | nil =>
    have h1 : fvPathMat ([] : List Bool) π = 1 := by ext i j; simp [fvPathMat, Matrix.one_apply]
    rw [h1, Matrix.det_one]
  | cons t γ ih =>
    rw [fvPathMat_cons, Matrix.det_mul, det_fvStepMat hπ hm t,
      ih (isIrred_fvStepPerm hπ hm t), one_mul]

theorem transpose_rvPathMat_mul_ietIntersectionMatrix {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    (fvPathMat γ π)ᵀ * ietIntersectionMatrix π * fvPathMat γ π =
      ietIntersectionMatrix (fvPathPerm γ π) := by
  classical
  induction γ generalizing π with
  | nil =>
    have h1 : fvPathMat ([] : List Bool) π = 1 := by ext i j; simp [fvPathMat, Matrix.one_apply]
    rw [h1, fvPathPerm_nil, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  | cons t γ ih =>
    rw [fvPathMat_cons, fvPathPerm_cons, Matrix.transpose_mul]
    have hreassoc : ((fvPathMat γ (fvStepPerm t π))ᵀ * (fvStepMat t π)ᵀ) *
        ietIntersectionMatrix π * (fvStepMat t π * fvPathMat γ (fvStepPerm t π)) =
        (fvPathMat γ (fvStepPerm t π))ᵀ *
          ((fvStepMat t π)ᵀ * ietIntersectionMatrix π * fvStepMat t π) *
          fvPathMat γ (fvStepPerm t π) := by
      simp only [Matrix.mul_assoc]
    rw [hreassoc, transpose_rvStepMat_mul_ietIntersectionMatrix hπ hm t]
    exact ih (isIrred_fvStepPerm hπ hm t)

/-- Column sum `q_β(γ) = ∑_α B(γ)_{α β}` along path `γ` from `π`. -/
noncomputable def fvColSum (π : PermPair 𝒜) (γ : List Bool) (β : 𝒜) : ℕ :=
  (∑ α : 𝒜, fvPathMat γ π α β).toNat

lemma rvColSum_cast (π : PermPair 𝒜) (γ : List Bool) (β : 𝒜) :
    (fvColSum π γ β : ℤ) = ∑ α : 𝒜, fvPathMat γ π α β :=
  Int.toNat_of_nonneg (Finset.sum_nonneg fun α _ ↦ rvPathMat_entry_nonneg γ π α β)

lemma rvColSum_pos {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) (β : 𝒜) : 0 < fvColSum π γ β := by
  have h1 : (1 : ℤ) ≤ ∑ α : 𝒜, fvPathMat γ π α β :=
    (one_le_fvPathMat_diag hπ hm γ β).trans
      (Finset.single_le_sum (fun α _ ↦ rvPathMat_entry_nonneg γ π α β) (Finset.mem_univ β))
  have hcast := rvColSum_cast π γ β
  omega

lemma rvColSum_append_step [DecidableEq 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) (t : Bool) (β : 𝒜) :
    fvColSum π (γ ++ [t]) β =
      if β = fvStepLoser t (fvPathPerm γ π) then
        fvColSum π γ β + fvColSum π γ (fvStepWinner t (fvPathPerm γ π))
      else fvColSum π γ β := by
  have hirr := isIrred_fvPathPerm hπ hm γ
  have hne : fvStepWinner t (fvPathPerm γ π) ≠ fvStepLoser t (fvPathPerm γ π) := by
    cases t
    · exact hirr.topRightLabel_ne_botRightLabel hm
    · exact (hirr.topRightLabel_ne_botRightLabel hm).symm
  zify
  rw [rvColSum_cast, fvPathMat_append]
  have hstep : fvPathMat [t] (fvPathPerm γ π) = fvStepMat t (fvPathPerm γ π) := by
    have h1 : fvPathMat ([] : List Bool) (fvStepPerm t (fvPathPerm γ π)) = 1 := by
      ext i j; simp [fvPathMat, Matrix.one_apply]
    rw [fvPathMat_cons, h1, Matrix.mul_one]
  rw [hstep]
  have hmul : ∀ α, (fvPathMat γ π * fvStepMat t (fvPathPerm γ π)) α β =
      if β = fvStepLoser t (fvPathPerm γ π) then
        fvPathMat γ π α β + fvPathMat γ π α (fvStepWinner t (fvPathPerm γ π))
      else fvPathMat γ π α β := by
    intro α
    rw [Matrix.mul_apply]
    split_ifs with hβ
    · subst hβ
      have hpair : ∑ k : 𝒜, fvPathMat γ π α k *
          fvStepMat t (fvPathPerm γ π) k (fvStepLoser t (fvPathPerm γ π)) =
          fvPathMat γ π α (fvStepLoser t (fvPathPerm γ π)) +
          fvPathMat γ π α (fvStepWinner t (fvPathPerm γ π)) := by
        rw [← Finset.sum_subset (Finset.subset_univ
            ({fvStepLoser t (fvPathPerm γ π), fvStepWinner t (fvPathPerm γ π)} : Finset 𝒜))]
        · rw [Finset.sum_pair hne.symm]
          simp [fvStepMat_def, elemAddMat_apply, hne, hne.symm]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [fvStepMat_def, elemAddMat_apply, hk.1, hk.2]
      exact hpair
    · rw [Finset.sum_eq_single β]
      · simp [fvStepMat_def, elemAddMat_apply, hβ]
      · intro k _ hkβ
        simp [fvStepMat_def, elemAddMat_apply, hkβ, hβ]
      · intro h; exact (h (Finset.mem_univ β)).elim
  simp only [hmul]
  split_ifs with hβ
  · rw [Finset.sum_add_distrib, ← rvColSum_cast, ← rvColSum_cast]
  · rw [← rvColSum_cast]

end CombinatorialRauzyGraph

section StrongConnectivityAndPositiveLoop

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Exact formula for iterating `rvCycle k` on `Fin m`: fixes `≤ k`, shifts `(k, m)` cyclically
with period `m - 1 - k`. -/
lemma rvCycle_iterate_apply {m : ℕ} (k : Fin m) (n : ℕ) (i : Fin m) :
    (((rvCycle k)^[n] i) : ℕ) =
      if (i : ℕ) ≤ k then (i : ℕ)
      else if (k : ℕ) + 1 < m then
        (k : ℕ) + 1 + ((i : ℕ) - ((k : ℕ) + 1) + n) % (m - 1 - k)
      else (i : ℕ) := by
  induction n with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    split_ifs with h1 h2
    · rfl
    · have hi := i.isLt
      have hlt : (i : ℕ) - ((k : ℕ) + 1) < m - 1 - k := by omega
      rw [add_zero, Nat.mod_eq_of_lt hlt]; omega
    · rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases h1 : (i : ℕ) ≤ k
    · have hih : (((rvCycle k)^[n] i) : ℕ) = i := by simpa [h1] using ih
      rw [coe_rvCycle_of_le (by omega), hih]; simp [h1]
    · by_cases h2 : (k : ℕ) + 1 < m
      · have hih : (((rvCycle k)^[n] i) : ℕ) =
            (k : ℕ) + 1 + ((i : ℕ) - ((k : ℕ) + 1) + n) % (m - 1 - k) := by
          simpa [h1, h2] using ih
        have hp : 0 < m - 1 - k := by omega
        set r := ((i : ℕ) - ((k : ℕ) + 1) + n) % (m - 1 - k)
        have hr_lt : r < m - 1 - k := Nat.mod_lt _ hp
        simp only [h1, h2, ↓reduceIte]
        by_cases hlast : r + 1 < m - 1 - k
        · rw [coe_rvCycle_of_gt_of_lt (by omega) (by omega), hih]
          have hmod : ((i : ℕ) - ((k : ℕ) + 1) + (n + 1)) % (m - 1 - k) = r + 1 := by
            rw [← add_assoc, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m - 1 - k),
              Nat.mod_eq_of_lt hlast]
          rw [hmod]; omega
        · have hr_eq : r = m - 1 - k - 1 := by omega
          rw [coe_rvCycle_last h2 (by omega)]
          have hmod : ((i : ℕ) - ((k : ℕ) + 1) + (n + 1)) % (m - 1 - k) = 0 := by
            by_cases h1eq : m - 1 - k = 1
            · rw [h1eq, Nat.mod_one]
            · rw [← add_assoc, Nat.add_mod,
                Nat.mod_eq_of_lt (by omega : 1 < m - 1 - k),
                show r + 1 = m - 1 - k by omega, Nat.mod_self]
          rw [hmod, add_zero]
      · have hih : (((rvCycle k)^[n] i) : ℕ) = i := by simpa [h1, h2] using ih
        have hi := i.isLt
        omega

private lemma rvCycle_iterate_period {m : ℕ} (k : Fin m) :
    (rvCycle k)^[m - 1 - k] = id := by
  ext i
  have h := rvCycle_iterate_apply k (m - 1 - k) i
  simp only [id_eq]
  split_ifs at h with h1 h2
  · exact h
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by have := i.isLt; omega)] at h
    omega
  · exact h

/-- Iterating `rvZeroPerm` `n` times preserves `top` and applies `(rvCycle (π.bot α_t))^[n]` to
`bot`. -/
lemma rvPathPerm_replicate_false_apply (π : PermPair 𝒜) (n : ℕ) :
    (fvPathPerm (List.replicate n false) π).top = π.top ∧
    ∀ α : 𝒜, (fvPathPerm (List.replicate n false) π).bot α =
      (rvCycle (π.bot (topRightLabel π)))^[n] (π.bot α) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrep : List.replicate (n + 1) false = List.replicate n false ++ [false] := by
      simp [List.replicate_succ']
    rw [hrep, fvPathPerm_append, fvPathPerm_cons, fvPathPerm_nil, fvStepPerm_false]
    have htop_eq : (fvPathPerm (List.replicate n false) π).top = π.top := ih.1
    have htopR : topRightLabel (fvPathPerm (List.replicate n false) π) = topRightLabel π := by
      simp [topRightLabel_def, htop_eq]
    have hbot_a : (fvPathPerm (List.replicate n false) π).bot (topRightLabel π) =
        π.bot (topRightLabel π) := by
      rw [ih.2]
      ext
      rw [rvCycle_iterate_apply]
      simp
    refine ⟨htop_eq, fun α ↦ ?_⟩
    rw [rvZeroPerm_bot_apply, htopR, hbot_a, ih.2 α, Function.iterate_succ_apply']

/-- Simple Type-0 cycle: repeating `false` exactly `r = |𝒜| - 1 - π.bot(α_t)` times returns to
`π`. -/
theorem rvPathPerm_replicate_false (π : PermPair 𝒜) :
    fvPathPerm (List.replicate (Fintype.card 𝒜 - 1 - (π.bot (topRightLabel π) : ℕ)) false) π =
      π := by
  obtain ⟨htop, hbot⟩ :=
    rvPathPerm_replicate_false_apply π (Fintype.card 𝒜 - 1 - (π.bot (topRightLabel π) : ℕ))
  ext α
  · exact congrArg Fin.val (congrFun (congrArg DFunLike.coe htop) α)
  · rw [hbot, rvCycle_iterate_period, id_eq]

/-- Simple Type-1 cycle: repeating `true` exactly `s = |𝒜| - 1 - π.top(α_b)` times returns to
`π`. -/
theorem rvPathPerm_replicate_true (π : PermPair 𝒜) :
    fvPathPerm (List.replicate (Fintype.card 𝒜 - 1 - (π.top (botRightLabel π) : ℕ)) true) π =
      π := by
  have h := rvPathPerm_replicate_false π.swap
  simp only [PermPair.swap_bot, topRightLabel_swap] at h
  have hmap :
      (List.replicate (Fintype.card 𝒜 - 1 - (π.top (botRightLabel π) : ℕ)) false).map (!·) =
      List.replicate (Fintype.card 𝒜 - 1 - (π.top (botRightLabel π) : ℕ)) true := by
    simp
  have hsw := rvPathPerm_swap
    (List.replicate (Fintype.card 𝒜 - 1 - (π.top (botRightLabel π) : ℕ)) false) π.swap
  rw [PermPair.swap_swap, hmap] at hsw
  rw [hsw, h, PermPair.swap_swap]

/-- Exact matrix of the simple Type-0 cycle: `I + ∑_{π.bot x > π.bot α_t} E_{α_t, x}`. -/
theorem rvPathMat_replicate_false [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) :
    let a := topRightLabel π
    let r := Fintype.card 𝒜 - 1 - (π.bot a : ℕ)
    fvPathMat (List.replicate r false) π =
      (1 : Matrix 𝒜 𝒜 ℤ) + Matrix.of fun i j ↦
        if i = a ∧ (π.bot a : ℕ) < (π.bot j : ℕ) then 1 else 0 := by
  intro a r
  have hr_pos : 1 ≤ r := by
    have hne := hπ.topRightLabel_ne_botRightLabel hm
    have hlt := bot_lt_card_sub_one_iff.mpr hne
    dsimp only [r, a]; omega
  have hstep_gen : ∀ n ≤ r,
      fvPathMat (List.replicate n false) π =
        (1 : Matrix 𝒜 𝒜 ℤ) + Matrix.of fun i j ↦
          if i = a ∧ Fintype.card 𝒜 - n ≤ (π.bot j : ℕ) then 1 else 0 := by
    intro n hn
    induction n with
    | zero =>
      ext i j
      have h1 : fvPathMat ([] : List Bool) π = 1 := by ext p q; simp [fvPathMat, Matrix.one_apply]
      rw [List.replicate_zero, h1]
      have hj := (π.bot j).isLt
      simp [show ¬ Fintype.card 𝒜 ≤ (π.bot j : ℕ) by omega]
    | succ n ih =>
      have hrep : List.replicate (n + 1) false = List.replicate n false ++ [false] := by
        simp [List.replicate_succ']
      rw [hrep, fvPathMat_append, ih (by omega)]
      have hstep : fvPathMat [false] (fvPathPerm (List.replicate n false) π) =
          fvStepMat false (fvPathPerm (List.replicate n false) π) := by
        have h1 : fvPathMat ([] : List Bool)
            (fvStepPerm false (fvPathPerm (List.replicate n false) π)) =
            (1 : Matrix 𝒜 𝒜 ℤ) := by ext p q; simp [fvPathMat, Matrix.one_apply]
        rw [fvPathMat_cons, h1, Matrix.mul_one]
      rw [hstep]
      obtain ⟨htop, hbot⟩ := rvPathPerm_replicate_false_apply π n
      have hwin : fvStepWinner false (fvPathPerm (List.replicate n false) π) = a := by
        simp [fvStepWinner, topRightLabel_def, htop, a]
      set b := fvStepLoser false (fvPathPerm (List.replicate n false) π)
      have hb_idx : (π.bot b : ℕ) = Fintype.card 𝒜 - 1 - n := by
        have hb_last : ((fvPathPerm (List.replicate n false) π).bot b : ℕ) = Fintype.card 𝒜 - 1 :=
          coe_bot_botRightLabel _
        rw [hbot b, rvCycle_iterate_apply] at hb_last
        have hb_gt : (π.bot (topRightLabel π) : ℕ) < (π.bot b : ℕ) := by
          by_contra hle
          push Not at hle
          simp only [hle, ↓reduceIte] at hb_last
          have ha_lt := bot_lt_card_sub_one_iff.mpr (hπ.topRightLabel_ne_botRightLabel hm)
          omega
        have hr_def : r = Fintype.card 𝒜 - 1 - (π.bot (topRightLabel π) : ℕ) := rfl
        have hklt : (π.bot (topRightLabel π) : ℕ) + 1 < Fintype.card 𝒜 := by omega
        simp only [not_le.mpr hb_gt, hklt, ↓reduceIte] at hb_last
        rw [← hr_def] at hb_last
        have hmod_eq : ((π.bot b : ℕ) - ((π.bot (topRightLabel π) : ℕ) + 1) + n) % r = r - 1 := by
          omega
        have hx_lt : (π.bot b : ℕ) - ((π.bot (topRightLabel π) : ℕ) + 1) < r := by
          have := (π.bot b).isLt; omega
        by_cases hsum : (π.bot b : ℕ) - ((π.bot (topRightLabel π) : ℕ) + 1) + n < r
        · rw [Nat.mod_eq_of_lt hsum] at hmod_eq; omega
        · have hsub_lt : (π.bot b : ℕ) - ((π.bot (topRightLabel π) : ℕ) + 1) + n - r < r := by
            omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt] at hmod_eq
          omega
      have hba : b ≠ a := fun h ↦ by
        have := hb_idx; rw [h] at this; dsimp only [a, r] at this hn hr_pos; omega
      ext i j
      rw [Matrix.mul_apply]
      have hmul_col : ∀ k,
          (((1 : Matrix 𝒜 𝒜 ℤ) + Matrix.of (fun p q : 𝒜 ↦
            if p = a ∧ Fintype.card 𝒜 - n ≤ (π.bot q : ℕ) then (1 : ℤ) else 0)) i k) =
          (if i = k then (1 : ℤ) else 0) +
          (if i = a ∧ Fintype.card 𝒜 - n ≤ (π.bot k : ℕ) then 1 else 0) := fun k ↦ by
        simp [Matrix.one_apply]
      have hlose : fvStepLoser false (fvPathPerm (List.replicate n false) π) = b := rfl
      simp_rw [hmul_col, fvStepMat_def, hwin, hlose, elemAddMat_apply]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
            (fun h ↦ (h (Finset.mem_univ j)).elim),
          Finset.sum_eq_single a (fun k _ hka ↦ by simp [hka])
            (fun h ↦ (h (Finset.mem_univ a)).elim)]
      have ha_not : ¬ Fintype.card 𝒜 - n ≤ (π.bot a : ℕ) := by
        dsimp only [a, r] at hn hr_pos ⊢; omega
      simp only [↓reduceIte, mul_one, true_and, ha_not, and_false, add_zero]
      by_cases hjb : j = b
      · subst hjb
        have h1 : ¬ Fintype.card 𝒜 - n ≤ (π.bot b : ℕ) := by
          dsimp only [a, r] at hn hr_pos; omega
        have h2 : Fintype.card 𝒜 - (n + 1) ≤ (π.bot b : ℕ) := by
          dsimp only [a, r] at hn hr_pos; omega
        by_cases hia : i = a <;> simp [h1, h2, hia]
      · have heq_ineq : (Fintype.card 𝒜 - n ≤ (π.bot j : ℕ)) ↔
            (Fintype.card 𝒜 - (n + 1) ≤ (π.bot j : ℕ)) := by
          have hjne : (π.bot j : ℕ) ≠ Fintype.card 𝒜 - 1 - n := fun h ↦
            hjb (π.bot.injective (Fin.ext (by omega)))
          omega
        simp [hjb, heq_ineq]
  have hfull := hstep_gen r le_rfl
  rw [hfull]
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply]
  have heq : ((π.bot a : ℕ) < (π.bot j : ℕ)) ↔ (Fintype.card 𝒜 - r ≤ (π.bot j : ℕ)) := by
    have := (π.bot a).isLt; dsimp only [r]; omega
  simp only [heq]

/-- **Strong connectivity of the Rauzy graph**: every path `γ` from `π` can be completed to a loop
returning to `π`. -/
theorem exists_rvReturnPath {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    ∃ γ' : List Bool, fvPathPerm (γ ++ γ') π = π := by
  induction γ generalizing π with
  | nil => exact ⟨[], rfl⟩
  | cons t γ ih =>
    have hπ1 := isIrred_fvStepPerm hπ hm t
    obtain ⟨γ₁, hγ₁⟩ := ih hπ1
    have hex_step : ∃ η : List Bool, fvPathPerm (t :: η) π = π := by
      cases t
      · let r := Fintype.card 𝒜 - 1 - (π.bot (topRightLabel π) : ℕ)
        have hr : 1 ≤ r := by
          have := bot_lt_card_sub_one_iff.mpr (hπ.topRightLabel_ne_botRightLabel hm)
          dsimp only [r]; omega
        refine ⟨List.replicate (r - 1) false, ?_⟩
        have hrep : false :: List.replicate (r - 1) false = List.replicate r false := by
          rw [← List.replicate_succ, Nat.sub_add_cancel hr]
        rw [hrep]
        exact rvPathPerm_replicate_false π
      · let s := Fintype.card 𝒜 - 1 - (π.top (botRightLabel π) : ℕ)
        have hs : 1 ≤ s := by
          have := top_lt_card_sub_one_iff.mpr (hπ.topRightLabel_ne_botRightLabel hm).symm
          dsimp only [s]; omega
        refine ⟨List.replicate (s - 1) true, ?_⟩
        have hrep : true :: List.replicate (s - 1) true = List.replicate s true := by
          rw [← List.replicate_succ, Nat.sub_add_cancel hs]
        rw [hrep]
        exact rvPathPerm_replicate_true π
    obtain ⟨η, hη⟩ := hex_step
    refine ⟨γ₁ ++ η, ?_⟩
    rw [List.cons_append, ← List.append_assoc, fvPathPerm_cons, fvPathPerm_append, hγ₁]
    exact hη

/-- Every label `α : 𝒜` reaches `topRightLabel` or `botRightLabel` along some Rauzy path from
any irreducible `π`. -/
theorem exists_rvPath_rightEnd {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (α : 𝒜) :
    ∃ γ : List Bool, α = topRightLabel (fvPathPerm γ π) ∨ α = botRightLabel (fvPathPerm γ π) := by
  classical
  let Reach : Set 𝒜 := {x | ∃ γ : List Bool,
    x = topRightLabel (fvPathPerm γ π) ∨ x = botRightLabel (fvPathPerm γ π)}
  let T : Finset 𝒜 := Finset.univ.filter fun x ↦ x ∉ Reach
  by_contra hnot
  have hαT : α ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
  have hTne : T.Nonempty := ⟨α, hαT⟩
  have hT_lt_top : ∀ (γ : List Bool) (x : 𝒜), x ∈ T →
      ((fvPathPerm γ π).top x : ℕ) < Fintype.card 𝒜 - 1 := by
    intro γ x hx
    rw [top_lt_card_sub_one_iff]
    intro heq
    exact (Finset.mem_filter.mp hx).2 ⟨γ, Or.inl heq⟩
  have hT_lt_bot : ∀ (γ : List Bool) (x : 𝒜), x ∈ T →
      ((fvPathPerm γ π).bot x : ℕ) < Fintype.card 𝒜 - 1 := by
    intro γ x hx
    rw [bot_lt_card_sub_one_iff]
    intro heq
    exact (Finset.mem_filter.mp hx).2 ⟨γ, Or.inr heq⟩
  -- Every label in `T` must be strictly left of `topRightLabel` on bottom and `botRightLabel` on
  -- top at every reachable permutation (otherwise repeating `R₀` or `R₁` pushes it to the right
  -- end!).
  have hT_left_bot : ∀ (γ : List Bool) (x : 𝒜), x ∈ T →
      ((fvPathPerm γ π).bot x : ℕ) <
        ((fvPathPerm γ π).bot (topRightLabel (fvPathPerm γ π)) : ℕ) := by
    intro γ x hx
    set π' := fvPathPerm γ π
    by_contra hge
    push Not at hge
    have hne : x ≠ topRightLabel π' := fun h ↦ (Finset.mem_filter.mp hx).2 ⟨γ, Or.inl h⟩
    have hgt : (π'.bot (topRightLabel π') : ℕ) < (π'.bot x : ℕ) :=
      lt_of_le_of_ne hge (fun heq ↦ hne (π'.bot.injective (Fin.ext heq)).symm)
    let k := Fintype.card 𝒜 - 1 - (π'.bot x : ℕ)
    have hx_last : ((fvPathPerm (γ ++ List.replicate k false) π).bot x : ℕ) =
        Fintype.card 𝒜 - 1 := by
      rw [fvPathPerm_append, (rvPathPerm_replicate_false_apply π' k).2, rvCycle_iterate_apply]
      have h1 : ¬ (π'.bot x : ℕ) ≤ (π'.bot (topRightLabel π') : ℕ) := not_le.mpr hgt
      have h2 : (π'.bot (topRightLabel π') : ℕ) + 1 < Fintype.card 𝒜 := by
        have := (π'.bot x).isLt; omega
      simp only [h1, h2, ↓reduceIte]
      have hlt : (π'.bot x : ℕ) - ((π'.bot (topRightLabel π') : ℕ) + 1) + k <
          Fintype.card 𝒜 - 1 - (π'.bot (topRightLabel π') : ℕ) := by
        have := (π'.bot x).isLt; omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    exact (hT_lt_bot (γ ++ List.replicate k false) x hx).ne hx_last
  have hT_left_top : ∀ (γ : List Bool) (x : 𝒜), x ∈ T →
      ((fvPathPerm γ π).top x : ℕ) <
        ((fvPathPerm γ π).top (botRightLabel (fvPathPerm γ π)) : ℕ) := by
    intro γ x hx
    set π' := fvPathPerm γ π
    by_contra hge
    push Not at hge
    have hne : x ≠ botRightLabel π' := fun h ↦ (Finset.mem_filter.mp hx).2 ⟨γ, Or.inr h⟩
    have hgt : (π'.top (botRightLabel π') : ℕ) < (π'.top x : ℕ) :=
      lt_of_le_of_ne hge (fun heq ↦ hne (π'.top.injective (Fin.ext heq)).symm)
    let k := Fintype.card 𝒜 - 1 - (π'.top x : ℕ)
    have hrep_map : (List.replicate k false).map (!·) = List.replicate k true := by simp
    have hx_last : ((fvPathPerm (γ ++ List.replicate k true) π).top x : ℕ) =
        Fintype.card 𝒜 - 1 := by
      rw [fvPathPerm_append, ← hrep_map]
      have hsw := rvPathPerm_swap (List.replicate k false) π'.swap
      rw [PermPair.swap_swap] at hsw
      have htop_eq : (fvPathPerm ((List.replicate k false).map (!·)) π').top x =
          (fvPathPerm (List.replicate k false) π'.swap).bot x := by
        rw [hsw]; rfl
      rw [htop_eq, (rvPathPerm_replicate_false_apply π'.swap k).2, rvCycle_iterate_apply]
      simp only [PermPair.swap_bot, topRightLabel_swap]
      have h1 : ¬ (π'.top x : ℕ) ≤ (π'.top (botRightLabel π') : ℕ) := not_le.mpr hgt
      have h2 : (π'.top (botRightLabel π') : ℕ) + 1 < Fintype.card 𝒜 := by
        have := (π'.top x).isLt; omega
      simp only [h1, h2, ↓reduceIte]
      have hlt : (π'.top x : ℕ) - ((π'.top (botRightLabel π') : ℕ) + 1) + k <
          Fintype.card 𝒜 - 1 - (π'.top (botRightLabel π') : ℕ) := by
        have := (π'.top x).isLt; omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    exact (hT_lt_top (γ ++ List.replicate k true) x hx).ne hx_last
  let M : ℕ := (T.image fun x ↦ (π.top x : ℕ)).max' (hTne.image _)
  let N : ℕ := (T.image fun x ↦ (π.bot x : ℕ)).max' (hTne.image _)
  have hM_lt : M < Fintype.card 𝒜 - 1 := by
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (Finset.max'_mem (T.image fun x ↦ (π.top x : ℕ)) _)
    dsimp only [M]; rw [← hxe]; exact hT_lt_top [] x hx
  have hN_lt : N < Fintype.card 𝒜 - 1 := by
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (Finset.max'_mem (T.image fun x ↦ (π.bot x : ℕ)) _)
    dsimp only [N]; rw [← hxe]; exact hT_lt_bot [] x hx
  have hfrozen : ∀ γ : List Bool,
      (∀ z : 𝒜, (π.top z : ℕ) ≤ M → (fvPathPerm γ π).top z = π.top z) ∧
      (∀ z : 𝒜, (π.bot z : ℕ) ≤ N → (fvPathPerm γ π).bot z = π.bot z) := by
    intro γ
    induction γ using List.reverseRecOn with
    | nil => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    | append_singleton γ t ih =>
      obtain ⟨xM, hxM, hMx⟩ :=
        Finset.mem_image.mp (Finset.max'_mem (T.image fun x ↦ (π.top x : ℕ)) _)
      obtain ⟨xN, hxN, hNx⟩ :=
        Finset.mem_image.mp (Finset.max'_mem (T.image fun x ↦ (π.bot x : ℕ)) _)
      have hMx' : ((fvPathPerm γ π).top xM : ℕ) = M := by
        rw [ih.1 xM (by omega), hMx]
      have hNx' : ((fvPathPerm γ π).bot xN : ℕ) = N := by
        rw [ih.2 xN (by omega), hNx]
      rw [fvPathPerm_append, fvPathPerm_cons, fvPathPerm_nil]
      cases t
      · refine ⟨fun z hz ↦ by simp [fvStepPerm, ih.1 z hz], fun z hz ↦ ?_⟩
        rw [fvStepPerm_false, rvZeroPerm_bot_apply, ih.2 z hz]
        have hlt : N < ((fvPathPerm γ π).bot (topRightLabel (fvPathPerm γ π)) : ℕ) := by
          rw [← hNx']; exact hT_left_bot γ xN hxN
        ext; exact coe_rvCycle_of_le (by omega)
      · refine ⟨fun z hz ↦ ?_, fun z hz ↦ by simp [fvStepPerm, ih.2 z hz]⟩
        rw [fvStepPerm_true]
        change rvCycle ((fvPathPerm γ π).top (botRightLabel (fvPathPerm γ π)))
            ((fvPathPerm γ π).top z) = π.top z
        rw [ih.1 z hz]
        have hlt : M < ((fvPathPerm γ π).top (botRightLabel (fvPathPerm γ π)) : ℕ) := by
          rw [← hMx']; exact hT_left_top γ xM hxM
        ext; exact coe_rvCycle_of_le (by omega)
  have hPt_sub : ∀ z : 𝒜, (π.top z : ℕ) ≤ M → z ∈ T := by
    intro z hz
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨γ, htop | hbot⟩
    · have hf := (hfrozen γ).1 z hz
      have h1 : (π.top z : ℕ) = Fintype.card 𝒜 - 1 := by
        rw [← hf, htop]; exact coe_top_topRightLabel _
      omega
    · obtain ⟨xM, hxM, hMx⟩ :=
        Finset.mem_image.mp (Finset.max'_mem (T.image fun x ↦ (π.top x : ℕ)) _)
      have hlt := hT_left_top γ xM hxM
      rw [← hbot, (hfrozen γ).1 z hz, (hfrozen γ).1 xM (by omega), hMx] at hlt
      omega
  have hPb_sub : ∀ z : 𝒜, (π.bot z : ℕ) ≤ N → z ∈ T := by
    intro z hz
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨γ, htop | hbot⟩
    · obtain ⟨xN, hxN, hNx⟩ :=
        Finset.mem_image.mp (Finset.max'_mem (T.image fun x ↦ (π.bot x : ℕ)) _)
      have hlt := hT_left_bot γ xN hxN
      rw [← htop, (hfrozen γ).2 z hz, (hfrozen γ).2 xN (by omega), hNx] at hlt
      omega
    · have hf := (hfrozen γ).2 z hz
      have h1 : (π.bot z : ℕ) = Fintype.card 𝒜 - 1 := by
        rw [← hf, hbot]; exact coe_bot_botRightLabel _
      omega
  have hPt_eq : {z : 𝒜 | (π.top z : ℕ) < M + 1} = (T : Set 𝒜) := by
    ext z; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Nat.lt_succ_iff]
    exact ⟨hPt_sub z, fun hz ↦ Finset.le_max' (T.image fun x ↦ (π.top x : ℕ)) _
      (Finset.mem_image_of_mem _ hz)⟩
  have hPb_eq : {z : 𝒜 | (π.bot z : ℕ) < N + 1} = (T : Set 𝒜) := by
    ext z; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Nat.lt_succ_iff]
    exact ⟨hPb_sub z, fun hz ↦ Finset.le_max' (T.image fun x ↦ (π.bot x : ℕ)) _
      (Finset.mem_image_of_mem _ hz)⟩
  have hMN : M = N := by
    have hcard_t : Fintype.card {z : 𝒜 // (π.top z : ℕ) < M + 1} = M + 1 := by
      have e : {z : 𝒜 // (π.top z : ℕ) < M + 1} ≃ Fin (M + 1) :=
        { toFun := fun z ↦ ⟨(π.top z.val : ℕ), z.property⟩
          invFun := fun i ↦ ⟨π.top.symm ⟨i.val, by omega⟩, by simp; omega⟩
          left_inv := fun z ↦ by ext; simp
          right_inv := fun i ↦ by ext; simp }
      rw [Fintype.card_congr e, Fintype.card_fin]
    have hcard_b : Fintype.card {z : 𝒜 // (π.bot z : ℕ) < N + 1} = N + 1 := by
      have e : {z : 𝒜 // (π.bot z : ℕ) < N + 1} ≃ Fin (N + 1) :=
        { toFun := fun z ↦ ⟨(π.bot z.val : ℕ), z.property⟩
          invFun := fun i ↦ ⟨π.bot.symm ⟨i.val, by omega⟩, by simp; omega⟩
          left_inv := fun z ↦ by ext; simp
          right_inv := fun i ↦ by ext; simp }
      rw [Fintype.card_congr e, Fintype.card_fin]
    have hset : ({z : 𝒜 | (π.top z : ℕ) < M + 1}) = ({z : 𝒜 | (π.bot z : ℕ) < N + 1}) :=
      hPt_eq.trans hPb_eq.symm
    have hcard_eq : Fintype.card {z : 𝒜 // (π.top z : ℕ) < M + 1} =
        Fintype.card {z : 𝒜 // (π.bot z : ℕ) < N + 1} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun z ↦ by
        change z ∈ ({z : 𝒜 | (π.top z : ℕ) < M + 1}) ↔ z ∈ ({z : 𝒜 | (π.bot z : ℕ) < N + 1})
        rw [hset])
    omega
  refine isIrreduciblePermPair_iff.mp hπ (M + 1) (by omega) (by omega) ?_
  rw [hPt_eq, hMN, hPb_eq]

/-- **Existence of a strictly positive-matrix Rauzy loop**: for every irreducible `π` with
`2 ≤ |𝒜|`, there exists a nonempty loop `γ₀` at `π` whose cocycle matrix `fvPathMat γ₀ π` has
every entry `≥ 1`. -/
theorem exists_pos_rvLoop {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) :
    ∃ γ₀ : List Bool, γ₀ ≠ [] ∧ fvPathPerm γ₀ π = π ∧
      ∀ α β : 𝒜, 1 ≤ fvPathMat γ₀ π α β := by
  classical
  let Adj : 𝒜 → 𝒜 → Prop := fun α β ↦ ∃ γ : List Bool,
    (topRightLabel (fvPathPerm γ π) = α ∧ botRightLabel (fvPathPerm γ π) = β) ∨
    (topRightLabel (fvPathPerm γ π) = β ∧ botRightLabel (fvPathPerm γ π) = α)
  have hAdj_symm : ∀ α β, Adj α β → Adj β α := fun α β ⟨γ, h⟩ ↦ ⟨γ, h.symm⟩
  have hAdj_loop : ∀ α β, Adj α β →
      ∃ η : List Bool, η ≠ [] ∧ fvPathPerm η π = π ∧ 1 ≤ fvPathMat η π α β := by
    intro α β ⟨γ, hγ⟩
    obtain ⟨t, hwin, hlose⟩ : ∃ t : Bool,
        fvStepWinner t (fvPathPerm γ π) = α ∧ fvStepLoser t (fvPathPerm γ π) = β := by
      rcases hγ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨false, h1, h2⟩
      · exact ⟨true, h2, h1⟩
    obtain ⟨γ', hγ'⟩ := exists_rvReturnPath hπ hm (γ ++ [t])
    refine ⟨(γ ++ [t]) ++ γ', by simp, hγ', ?_⟩
    rw [fvPathMat_append, fvPathMat_append]
    have hstep : fvPathMat [t] (fvPathPerm γ π) = fvStepMat t (fvPathPerm γ π) := by
      have h1 : fvPathMat ([] : List Bool) (fvStepPerm t (fvPathPerm γ π)) =
          (1 : Matrix 𝒜 𝒜 ℤ) := by ext i j; simp [fvPathMat, Matrix.one_apply]
      rw [fvPathMat_cons, h1, Matrix.mul_one]
    rw [hstep]
    have hstep_ab : (1 : ℤ) ≤ fvStepMat t (fvPathPerm γ π) α β := by
      rw [fvStepMat_def, hwin, hlose, elemAddMat_apply]
      simp only [and_self, ↓reduceIte]; split_ifs <;> norm_num
    have hdiag1 := one_le_fvPathMat_diag hπ hm γ α
    have hdiag2 := one_le_fvPathMat_diag
      (isIrred_fvPathPerm hπ hm (γ ++ [t])) hm γ' β
    have hprod1 : (1 : ℤ) ≤ (fvPathMat γ π * fvStepMat t (fvPathPerm γ π)) α β := by
      rw [Matrix.mul_apply]
      calc (1 : ℤ) ≤ fvPathMat γ π α α * fvStepMat t (fvPathPerm γ π) α β :=
            by nlinarith
        _ ≤ ∑ k, fvPathMat γ π α k * fvStepMat t (fvPathPerm γ π) k β :=
          Finset.single_le_sum (fun k _ ↦ mul_nonneg (rvPathMat_entry_nonneg γ π α k)
            (rvStepMat_entry_nonneg t (fvPathPerm γ π) k β)) (Finset.mem_univ α)
    rw [Matrix.mul_apply]
    calc (1 : ℤ) ≤ (fvPathMat γ π * fvStepMat t (fvPathPerm γ π)) α β *
            fvPathMat γ' (fvPathPerm (γ ++ [t]) π) β β := by nlinarith
      _ ≤ ∑ k, (fvPathMat γ π * fvStepMat t (fvPathPerm γ π)) α k *
            fvPathMat γ' (fvPathPerm (γ ++ [t]) π) k β :=
        Finset.single_le_sum (fun k _ ↦ mul_nonneg
          (by rw [← hstep, ← fvPathMat_append]; exact rvPathMat_entry_nonneg _ _ _ _)
          (rvPathMat_entry_nonneg _ _ _ _)) (Finset.mem_univ β)
  let Comp : Set 𝒜 := {β | Relation.ReflTransGen Adj (topRightLabel π) β}
  have hComp_all : ∀ γ : List Bool,
      topRightLabel (fvPathPerm γ π) ∈ Comp ∧ botRightLabel (fvPathPerm γ π) ∈ Comp := by
    intro γ
    induction γ using List.reverseRecOn with
    | nil =>
      refine ⟨Relation.ReflTransGen.refl,
        Relation.ReflTransGen.single ⟨[], Or.inl ⟨rfl, rfl⟩⟩⟩
    | append_singleton γ t ih =>
      rw [fvPathPerm_append, fvPathPerm_cons, fvPathPerm_nil]
      set π' := fvPathPerm γ π
      have hedge : Adj (topRightLabel (fvStepPerm t π')) (botRightLabel (fvStepPerm t π')) :=
        ⟨γ ++ [t], Or.inl ⟨by simp [fvPathPerm_append, π'], by simp [fvPathPerm_append, π']⟩⟩
      cases t
      · have htop : topRightLabel (fvStepPerm false π') = topRightLabel π' := by
          simp [fvStepPerm, topRightLabel_def]
        exact ⟨htop ▸ ih.1, Relation.ReflTransGen.tail (htop ▸ ih.1) hedge⟩
      · have hbot : botRightLabel (fvStepPerm true π') = botRightLabel π' := by
          simp [fvStepPerm, botRightLabel_def]
        exact ⟨Relation.ReflTransGen.tail (hbot ▸ ih.2) (hAdj_symm _ _ hedge), hbot ▸ ih.2⟩
  have hComp_univ : ∀ β : 𝒜, Relation.ReflTransGen Adj (topRightLabel π) β := by
    intro β
    obtain ⟨γ, htop | hbot⟩ := exists_rvPath_rightEnd hπ hm β
    · rw [htop]; exact (hComp_all γ).1
    · rw [hbot]; exact (hComp_all γ).2
  let pairs : List (𝒜 × 𝒜) :=
    (Finset.univ : Finset (𝒜 × 𝒜)).toList.filter fun p ↦ decide (Adj p.1 p.2)
  have hpairs_loop : ∃ η : List Bool, fvPathPerm η π = π ∧
      (∀ α β, Adj α β → 1 ≤ fvPathMat η π α β) := by
    have hfold : ∀ L : List (𝒜 × 𝒜), (∀ p ∈ L, Adj p.1 p.2) →
        ∃ η : List Bool, fvPathPerm η π = π ∧
          (∀ p ∈ L, 1 ≤ fvPathMat η π p.1 p.2) := by
      intro L hL
      induction L with
      | nil => exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
      | cons p L ih =>
        obtain ⟨η₁, _, hη₁_ret, hη₁_pos⟩ := hAdj_loop p.1 p.2 (hL p (by simp))
        obtain ⟨η₂, hη₂_ret, hη₂_pos⟩ := ih (fun q hq ↦ hL q (by simp [hq]))
        refine ⟨η₁ ++ η₂, by rw [fvPathPerm_append, hη₁_ret, hη₂_ret], ?_⟩
        intro q hq
        rw [fvPathMat_append, hη₁_ret, Matrix.mul_apply]
        rcases List.mem_cons.mp hq with rfl | hqL
        · calc (1 : ℤ) ≤ fvPathMat η₁ π q.1 q.2 * fvPathMat η₂ π q.2 q.2 := by
                have := one_le_fvPathMat_diag hπ hm η₂ q.2; nlinarith
            _ ≤ ∑ k, fvPathMat η₁ π q.1 k * fvPathMat η₂ π k q.2 :=
              Finset.single_le_sum (fun k _ ↦ mul_nonneg (rvPathMat_entry_nonneg _ _ _ _)
                (rvPathMat_entry_nonneg _ _ _ _)) (Finset.mem_univ q.2)
        · calc (1 : ℤ) ≤ fvPathMat η₁ π q.1 q.1 * fvPathMat η₂ π q.1 q.2 := by
                have := one_le_fvPathMat_diag hπ hm η₁ q.1
                have := hη₂_pos q hqL; nlinarith
            _ ≤ ∑ k, fvPathMat η₁ π q.1 k * fvPathMat η₂ π k q.2 :=
              Finset.single_le_sum (fun k _ ↦ mul_nonneg (rvPathMat_entry_nonneg _ _ _ _)
                (rvPathMat_entry_nonneg _ _ _ _)) (Finset.mem_univ q.1)
    obtain ⟨η, hret, hpos⟩ := hfold pairs (fun p hp ↦ by
      simp only [pairs, List.mem_filter, decide_eq_true_eq] at hp; exact hp.2)
    refine ⟨η, hret, fun α β hAdj ↦ hpos (α, β) ?_⟩
    simp [pairs, hAdj]
  obtain ⟨η, hη_ret, hη_pos⟩ := hpairs_loop
  have hη_ne : η ≠ [] := by
    intro hnil
    have hAdj0 : Adj (topRightLabel π) (botRightLabel π) := ⟨[], Or.inl ⟨rfl, rfl⟩⟩
    have h1 := hη_pos _ _ hAdj0
    rw [hnil] at h1
    have hne := hπ.topRightLabel_ne_botRightLabel hm
    change 1 ≤ (let := Classical.typeDecidableEq 𝒜; (1 : Matrix 𝒜 𝒜 ℤ))
      (topRightLabel π) (botRightLabel π) at h1
    simp [hne] at h1
  let repLoop : ℕ → List Bool := fun k ↦ (List.replicate k η).flatten
  have hrep_ret : ∀ k, fvPathPerm (repLoop k) π = π := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [repLoop, List.replicate_succ, List.flatten_cons, fvPathPerm_append, hη_ret, ih]
  have hrep_mat : ∀ k, fvPathMat (repLoop k) π = (fvPathMat η π) ^ k := by
    intro k
    induction k with
    | zero =>
      ext i j; simp [repLoop, Matrix.one_apply]
    | succ k ih =>
      simp only [repLoop, List.replicate_succ, List.flatten_cons, fvPathMat_append, hη_ret, ih,
        pow_succ']
  have hwalk : ∀ α β, Relation.ReflTransGen Adj α β →
      ∃ k : ℕ, ∀ n ≥ k, 1 ≤ ((fvPathMat η π) ^ n) α β := by
    intro α β hrt
    induction hrt with
    | refl =>
      refine ⟨0, fun n _ ↦ ?_⟩
      rw [← hrep_mat n]
      exact one_le_fvPathMat_diag hπ hm (repLoop n) α
    | @tail b c _ hbc ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, fun n hn ↦ ?_⟩
      have hn1 : n = (n - 1) + 1 := by omega
      rw [hn1, pow_succ, Matrix.mul_apply]
      calc (1 : ℤ) ≤ ((fvPathMat η π) ^ (n - 1)) α b * fvPathMat η π b c := by
            have h1 := hk (n - 1) (by omega)
            have h2 := hη_pos b c hbc
            nlinarith
        _ ≤ ∑ x, ((fvPathMat η π) ^ (n - 1)) α x * fvPathMat η π x c :=
          Finset.single_le_sum (fun x _ ↦ mul_nonneg
            (by rw [← hrep_mat]; exact rvPathMat_entry_nonneg _ _ _ _)
            (rvPathMat_entry_nonneg _ _ _ _)) (Finset.mem_univ b)
  have hRT_symm : ∀ {a b : 𝒜}, Relation.ReflTransGen Adj a b → Relation.ReflTransGen Adj b a := by
    intro a b hrt
    induction hrt with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y _ hxy ih => exact Relation.ReflTransGen.head (hAdj_symm x y hxy) ih
  have hex_k : ∀ p : 𝒜 × 𝒜, ∃ k : ℕ, ∀ n ≥ k, 1 ≤ ((fvPathMat η π) ^ n) p.1 p.2 := fun p ↦
    hwalk p.1 p.2 (Relation.ReflTransGen.trans (hRT_symm (hComp_univ p.1)) (hComp_univ p.2))
  choose kOf hkOf using hex_k
  let K : ℕ := max 1 ((Finset.univ : Finset (𝒜 × 𝒜)).sup kOf)
  refine ⟨repLoop K, ?_, hrep_ret K, fun α β ↦ ?_⟩
  · have hK : 1 ≤ K := le_max_left _ _
    cases hKeq : K with
    | zero => omega
    | succ m =>
      simp only [repLoop, List.replicate_succ, List.flatten_cons, ne_eq, List.append_eq_nil_iff,
        not_and]
      intro h; exact (hη_ne h).elim
  · rw [hrep_mat K]
    exact hkOf (α, β) K (le_trans (Finset.le_sup (Finset.mem_univ (α, β))) (le_max_right _ _))

end StrongConnectivityAndPositiveLoop

end Dynamics
