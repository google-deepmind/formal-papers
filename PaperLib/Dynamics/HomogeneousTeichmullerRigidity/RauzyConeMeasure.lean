module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyGraph
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Rauzy–Veech Exponential Cone Measure and Deterministic Contraction

This file establishes the cone bijection, exact cylinder volume formula, and deterministic
total-length contraction for Rauzy–Veech induction on `{x : 𝒜 → ℝ | IsPosLengthVec x}`:

1. **Cone Bijection & Exponential Measure**: `rvCylinder`, `rvCylWeight`, `rvOrbitWord`,
   `rvIter_of_mulVec_rvPathMat`, `rvConeMeasure_rvCylinder`, and `rvConeMeasure_cylinder_split`.
2. **Deterministic Total-Length Contraction**: `tendsto_ietTotalLength_rauzyVeechLenIter_zero`,
   proving `ietTotalLength (rauzyVeechLenIter n π ℓ) → 0` for every irreducible permutation
   pair `π` (`2 ≤ Fintype.card 𝒜`) and every infinitely Rauzy–Veech inducible `ℓ`.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Matrix

namespace Dynamics

section ConeBijectionAndMeasure

lemma posLengthSet_eq_iInter {𝒜 : Type*} :
    {x : 𝒜 → ℝ | IsPosLengthVec x} = ⋂ a : 𝒜, {x : 𝒜 → ℝ | 0 < x a} := by
  ext x; rw [Set.mem_iInter]; rfl

lemma isOpen_posLengthSet {𝒜 : Type*} [Finite 𝒜] :
    IsOpen {x : 𝒜 → ℝ | IsPosLengthVec x} := by
  rw [posLengthSet_eq_iInter]
  exact isOpen_iInter_of_finite fun a ↦ isOpen_lt continuous_const (continuous_apply a)

lemma measurableSet_posLengthSet {𝒜 : Type*} [Finite 𝒜] :
    MeasurableSet {x : 𝒜 → ℝ | IsPosLengthVec x} :=
  isOpen_posLengthSet.measurableSet

lemma posLengthSet_eq_pi {𝒜 : Type*} :
    {x : 𝒜 → ℝ | IsPosLengthVec x} = Set.univ.pi (fun _ : 𝒜 ↦ Set.Ioi (0 : ℝ)) := by
  ext x
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_const]
  rfl

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Cylinder cone `Δ(γ) = B(γ) *ᵥ {x > 0}` of a combinatorial Rauzy path `γ` at `π`. -/
noncomputable def rvCylinder (π : PermPair 𝒜) (γ : List Bool) : Set (𝒜 → ℝ) :=
  (fun x : 𝒜 → ℝ ↦ (fvPathMat γ π).map (Int.cast : ℤ → ℝ) *ᵥ x) ''
    {x : 𝒜 → ℝ | IsPosLengthVec x}

lemma rvCylinder_def (π : PermPair 𝒜) (γ : List Bool) :
    rvCylinder π γ =
      (fun x : 𝒜 → ℝ ↦ (fvPathMat γ π).map (Int.cast : ℤ → ℝ) *ᵥ x) ''
        {x : 𝒜 → ℝ | IsPosLengthVec x} := rfl

/-- Real-valued cylinder weight `∏ β, (fvColSum π γ β : ℝ)⁻¹`. -/
noncomputable def rvCylWeight (π : PermPair 𝒜) (γ : List Bool) : ℝ :=
  ∏ β : 𝒜, ((fvColSum π γ β : ℝ)⁻¹)

lemma rvCylWeight_def (π : PermPair 𝒜) (γ : List Bool) :
    rvCylWeight π γ = ∏ β : 𝒜, ((fvColSum π γ β : ℝ)⁻¹) := rfl

lemma rvCylWeight_pos {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) : 0 < rvCylWeight π γ :=
  Finset.prod_pos fun β _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (rvColSum_pos hπ hm γ β))

@[simp] lemma rvCylWeight_nil (π : PermPair 𝒜) : rvCylWeight π [] = 1 := by
  classical
  rw [rvCylWeight_def]
  refine Finset.prod_eq_one fun β _ ↦ ?_
  have hq : fvColSum π [] β = 1 := by
    zify
    rw [rvColSum_cast]
    change ∑ α : 𝒜,
      (let := Classical.typeDecidableEq 𝒜; (1 : Matrix 𝒜 𝒜 ℤ)) α β = 1
    rw [Finset.sum_eq_single β (fun α _ hαβ ↦ by simp [hαβ])
      (fun h ↦ (h (Finset.mem_univ β)).elim)]
    simp
  simp [hq]

/-- Orbit word of length `n` recording Type-0 (`false`) vs Type-1 (`true`) steps. -/
noncomputable def rvOrbitWord (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    let := Classical.propDecidable
    let πn := rauzyVeechPermIter n π ℓ
    let ℓn := rauzyVeechLenIter n π ℓ
    rvOrbitWord π ℓ n ++ [!(ℓn (botRightLabel πn) < ℓn (topRightLabel πn))]

@[simp] lemma rvOrbitWord_length (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) :
    (rvOrbitWord π ℓ n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rvOrbitWord, ih]

lemma rvOrbitWord_take (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) {k n : ℕ} (hkn : k ≤ n) :
    (rvOrbitWord π ℓ n).take k = rvOrbitWord π ℓ k := by
  induction n with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst hk; rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · simp [rvOrbitWord_length]
    · have hk : k ≤ n := Nat.le_of_lt_succ hlt
      dsimp only [rvOrbitWord]
      rw [List.take_append_of_le_length (by rw [rvOrbitWord_length]; exact hk), ih hk]

lemma rvOrbitWord_perm_mat {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ}
    (hinf : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) :
    fvPathPerm (rvOrbitWord π ℓ n) π = rauzyVeechPermIter n π ℓ ∧
    fvPathMat (rvOrbitWord π ℓ n) π = rauzyVeechCocycleMatrix 0 n π ℓ := by
  classical
  induction n with
  | zero =>
    constructor
    · rfl
    · change fvPathMat [] π = rauzyVeechCocycleMatrix 0 0 π ℓ
      rw [fvPathMat_nil, rauzyVeechCocycleMatrix_self]
  | succ n ih =>
    let πn := rauzyVeechPermIter n π ℓ
    let ℓn := rauzyVeechLenIter n π ℓ
    let t : Bool := !(ℓn (botRightLabel πn) < ℓn (topRightLabel πn))
    have hstep_p : fvStepPerm t πn = rauzyVeechPermIter (n + 1) π ℓ := by
      rw [rauzyVeechPermIter_succ]
      by_cases hlt : ℓn (botRightLabel πn) < ℓn (topRightLabel πn)
      · have ht : t = false := by simp [t, hlt]
        rw [ht, fvStepPerm_false, rauzyVeechStep_of_typeZero hlt]
      · have hgt : ℓn (topRightLabel πn) < ℓn (botRightLabel πn) :=
          lt_of_le_of_ne (not_lt.mp hlt) (hinf.2 n)
        have ht : t = true := by simp [t, hlt]
        rw [ht, fvStepPerm_true, rauzyVeechStep_of_typeOne hgt]
    have hstep_m : fvStepMat t πn = rauzyVeechStepMatrix n π ℓ := by
      rw [rauzyVeechStepMatrix_def]
      by_cases hlt : ℓn (botRightLabel πn) < ℓn (topRightLabel πn)
      · have ht : t = false := by simp [t, hlt]
        rw [ht, fvStepMat_def, fvStepWinner_false, fvStepLoser_false,
          rauzyVeechMatrix_of_typeZero hlt]
      · have hgt : ℓn (topRightLabel πn) < ℓn (botRightLabel πn) :=
          lt_of_le_of_ne (not_lt.mp hlt) (hinf.2 n)
        have ht : t = true := by simp [t, hlt]
        rw [ht, fvStepMat_def, fvStepWinner_true, fvStepLoser_true,
          rauzyVeechMatrix_of_typeOne hgt]
    have h1 : fvPathMat [t] πn = fvStepMat t πn := by
      rw [fvPathMat_cons, fvPathMat_nil, Matrix.mul_one]
    constructor
    · change fvPathPerm (rvOrbitWord π ℓ n ++ [t]) π = rauzyVeechPermIter (n + 1) π ℓ
      rw [fvPathPerm_append, ih.1, fvPathPerm_cons, fvPathPerm_nil, hstep_p]
    · change fvPathMat (rvOrbitWord π ℓ n ++ [t]) π = rauzyVeechCocycleMatrix 0 (n + 1) π ℓ
      rw [fvPathMat_append, ih.1, ih.2, h1, hstep_m,
        rauzyVeechCocycleMatrix_succ_of_le (Nat.zero_le n)]

lemma mem_rvCylinder_rvOrbitWord {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hinf : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) :
    ℓ ∈ rvCylinder π (rvOrbitWord π ℓ n) := by
  refine ⟨rauzyVeechLenIter n π ℓ, hinf.isPosLengthVec hπ hm n, ?_⟩
  rw [(rvOrbitWord_perm_mat hinf n).2]
  simpa using hinf.cocycle_mulVec_lenIter_of_le hπ hm (Nat.zero_le n)

/-- Every point `y = B(γ) *ᵥ x` in `rvCylinder π γ` (`x > 0`) follows the combinatorial path
`γ` and lands at `(fvPathPerm γ π, x)` after `γ.length` steps. -/
theorem rvIter_of_mulVec_rvPathMat {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) {x : 𝒜 → ℝ} (hx : IsPosLengthVec x) :
    let y := (fvPathMat γ π).map (Int.cast : ℤ → ℝ) *ᵥ x
    IsPosLengthVec y ∧
    rauzyVeechPermIter γ.length π y = fvPathPerm γ π ∧
    rauzyVeechLenIter γ.length π y = x ∧
    rauzyVeechCocycleMatrix 0 γ.length π y = fvPathMat γ π ∧
    rvOrbitWord π y γ.length = γ := by
  classical
  induction γ generalizing π with
  | nil =>
    have h1 : (fvPathMat ([] : List Bool) π).map (Int.cast : ℤ → ℝ) = 1 := by
      rw [fvPathMat_nil]; ext i j; simp [Matrix.one_apply]
    simp only [h1, Matrix.one_mulVec, List.length_nil, rauzyVeechPermIter_zero,
      rauzyVeechLenIter_zero, fvPathPerm_nil, rvOrbitWord, true_and, and_true]
    refine ⟨hx, ?_⟩
    rw [fvPathMat_nil, rauzyVeechCocycleMatrix_self]
  | cons t γ ih =>
    have hπ1 := isIrred_fvStepPerm hπ hm t
    obtain ⟨hx1_pos, hperm1, hlen1, hmat1, hword1⟩ := ih hπ1
    set x1 : 𝒜 → ℝ := (fvPathMat γ (fvStepPerm t π)).map (Int.cast : ℤ → ℝ) *ᵥ x
    have hy_eq : (fvPathMat (t :: γ) π).map (Int.cast : ℤ → ℝ) *ᵥ x =
        (fvStepMat t π).map (Int.cast : ℤ → ℝ) *ᵥ x1 := by
      rw [fvPathMat_cons]
      have hmap : (fvStepMat t π * fvPathMat γ (fvStepPerm t π)).map (Int.cast : ℤ → ℝ) =
          (fvStepMat t π).map (Int.cast : ℤ → ℝ) *
          (fvPathMat γ (fvStepPerm t π)).map (Int.cast : ℤ → ℝ) := by
        ext i j; simp [Matrix.mul_apply]
      rw [hmap, Matrix.mulVec_mulVec]
    set y := (fvPathMat (t :: γ) π).map (Int.cast : ℤ → ℝ) *ᵥ x
    have hne := hπ.topRightLabel_ne_botRightLabel hm
    have hwl : fvStepWinner t π ≠ fvStepLoser t π := by
      cases t
      · exact hne
      · exact hne.symm
    have hy_coord : ∀ α, y α = if α = fvStepWinner t π then
        x1 (fvStepWinner t π) + x1 (fvStepLoser t π) else x1 α := by
      intro α
      rw [hy_eq, Matrix.mulVec, dotProduct]
      have hsum : ∑ k : 𝒜, ((fvStepMat t π).map (Int.cast : ℤ → ℝ) α k) * x1 k =
          x1 α + if α = fvStepWinner t π then x1 (fvStepLoser t π) else 0 := by
        have h1 : ∀ k : 𝒜, ((fvStepMat t π).map (Int.cast : ℤ → ℝ) α k) * x1 k =
            (if α = k then x1 k else 0) +
            if α = fvStepWinner t π ∧ k = fvStepLoser t π then x1 k else 0 := by
          intro k
          simp only [Matrix.map_apply, fvStepMat_def, elemAddMat_apply, Int.cast_add, Int.cast_ite,
            Int.cast_one, Int.cast_zero, add_mul, ite_mul, one_mul, zero_mul]
        simp_rw [h1, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single α (fun k _ hk ↦ by simp [hk.symm])
            (fun h ↦ (h (Finset.mem_univ α)).elim)]
          simp
        · rw [Finset.sum_eq_single (fvStepLoser t π) (fun k _ hk ↦ by simp [hk])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp
      rw [hsum]
      split_ifs with h
      · rw [h, add_comm]
      · exact add_zero _
    have hy_pos : IsPosLengthVec y := fun α ↦ by
      rw [hy_coord α]; split_ifs
      · exact add_pos (hx1_pos _) (hx1_pos _)
      · exact hx1_pos α
    have hlt : y (fvStepLoser t π) < y (fvStepWinner t π) := by
      rw [hy_coord (fvStepLoser t π), hy_coord (fvStepWinner t π)]
      simp [hwl.symm, hx1_pos (fvStepWinner t π)]
    have hstep_eq : rauzyVeechStep π y = (fvStepPerm t π, x1) := by
      have hlen_upd : rvZeroLen (if t then π.swap else π) y = x1 := by
        ext α
        by_cases hα : α = fvStepWinner t π
        · subst hα
          cases t
          · simp only [Bool.false_eq_true, ↓reduceIte, fvStepWinner_false,
              rvZeroLen_topRightLabel]
            rw [hy_coord (topRightLabel π), hy_coord (botRightLabel π)]
            simp [hne.symm]
          · simp only [↓reduceIte, fvStepWinner_true]
            have h0 := rvZeroLen_topRightLabel π.swap y
            simp only [topRightLabel_swap, botRightLabel_swap] at h0
            rw [h0, hy_coord (botRightLabel π), hy_coord (topRightLabel π)]
            simp [hne]
        · cases t
          · simp only [fvStepWinner_false] at hα
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [rvZeroLen_of_ne π y hα, hy_coord α]
            simp [fvStepWinner_false, hα]
          · simp only [fvStepWinner_true] at hα
            simp only [↓reduceIte]
            rw [rvZeroLen_of_ne π.swap y (by simpa using hα), hy_coord α]
            simp [fvStepWinner_true, hα]
      cases t
      · rw [rauzyVeechStep_of_typeZero hlt, fvStepPerm_false]
        exact Prod.ext rfl (by simpa using hlen_upd)
      · rw [rauzyVeechStep_of_typeOne hlt, fvStepPerm_true]
        exact Prod.ext rfl (by simpa using hlen_upd)
    have hmat0 : rauzyVeechStepMatrix 0 π y = fvStepMat t π := by
      rw [rauzyVeechStepMatrix_zero]
      cases t
      · exact rauzyVeechMatrix_of_typeZero hlt
      · exact rauzyVeechMatrix_of_typeOne hlt
    have hiter1 : rauzyVeechIter (1 + γ.length) π y =
        rauzyVeechIter γ.length (fvStepPerm t π) x1 := by
      rw [rauzyVeechIter_add 1 γ.length π y]
      have h1 : rauzyVeechIter 1 π y = (fvStepPerm t π, x1) := hstep_eq
      rw [rauzyVeechPermIter_def, rauzyVeechLenIter_def, h1]
    have hlen_cons : (t :: γ).length = 1 + γ.length := by simp [Nat.add_comm]
    refine ⟨hy_pos, ?_, ?_, ?_, ?_⟩
    · rw [hlen_cons, rauzyVeechPermIter_def, hiter1]; exact hperm1
    · rw [hlen_cons, rauzyVeechLenIter_def, hiter1]; exact hlen1
    · rw [hlen_cons]
      have hsplit := rauzyVeechCocycleMatrix_mul (Nat.zero_le 1) (Nat.le_add_right 1 γ.length) π y
      rw [← hsplit]
      have hleft : rauzyVeechCocycleMatrix 0 1 π y = fvStepMat t π := by
        rw [rauzyVeechCocycleMatrix_succ_of_le (le_refl 0), rauzyVeechCocycleMatrix_self, hmat0]
        have h1 : (let := Classical.typeDecidableEq 𝒜; (1 : Matrix 𝒜 𝒜 ℤ)) = 1 := by
          ext i j; simp [Matrix.one_apply]
        rw [h1, Matrix.one_mul]
      have hright : rauzyVeechCocycleMatrix 1 (1 + γ.length) π y =
          fvPathMat γ (fvStepPerm t π) := by
        rw [rauzyVeechCocycleMatrix_add_shift 1 γ.length π y]
        have h1 : rauzyVeechIter 1 π y = (fvStepPerm t π, x1) := hstep_eq
        rw [rauzyVeechPermIter_def, rauzyVeechLenIter_def, h1]
        exact hmat1
      rw [hleft, hright, fvPathMat_cons]
    · have hword_shift : ∀ k, rvOrbitWord π y (1 + k) =
          t :: rvOrbitWord (fvStepPerm t π) x1 k := by
        intro k
        induction k with
        | zero =>
          simp only [rvOrbitWord, rauzyVeechPermIter_zero, rauzyVeechLenIter_zero,
            List.nil_append]
          cases t
          · simp only [fvStepLoser_false, fvStepWinner_false] at hlt
            simp [hlt]
          · simp only [fvStepLoser_true, fvStepWinner_true] at hlt
            simp [not_lt.mpr hlt.le]
        | succ k ihk =>
          rw [show 1 + (k + 1) = (1 + k) + 1 by omega]
          dsimp only [rvOrbitWord]
          rw [ihk, List.cons_append]
          have hit := rauzyVeechIter_add 1 k π y
          have h1 : rauzyVeechIter 1 π y = (fvStepPerm t π, x1) := hstep_eq
          rw [rauzyVeechPermIter_def, rauzyVeechLenIter_def, h1] at hit
          have hperm_hit : rauzyVeechPermIter (1 + k) π y =
              rauzyVeechPermIter k (fvStepPerm t π) x1 := by
            rw [rauzyVeechPermIter_def, hit]; rfl
          have hlen_hit : rauzyVeechLenIter (1 + k) π y =
              rauzyVeechLenIter k (fvStepPerm t π) x1 := by
            rw [rauzyVeechLenIter_def, hit]; rfl
          rw [hperm_hit, hlen_hit]
      rw [hlen_cons, hword_shift γ.length, hword1]

lemma rvCylinder_disjoint {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₁ γ₂ : List Bool}
    (hlen : γ₁.length = γ₂.length) (hne : γ₁ ≠ γ₂) :
    Disjoint (rvCylinder π γ₁) (rvCylinder π γ₂) := by
  rw [Set.disjoint_left]
  rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hy⟩
  dsimp only at hy
  have hw1 := (rvIter_of_mulVec_rvPathMat hπ hm γ₁ hx₁).2.2.2.2
  have hw2 := (rvIter_of_mulVec_rvPathMat hπ hm γ₂ hx₂).2.2.2.2
  rw [hy, ← hlen, hw1] at hw2
  exact hne hw2

lemma rvCylinder_disjoint_of_not_prefix {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {γ₁ γ₂ : List Bool}
    (h12 : ¬ γ₁ <+: γ₂) (h21 : ¬ γ₂ <+: γ₁) :
    Disjoint (rvCylinder π γ₁) (rvCylinder π γ₂) := by
  rw [Set.disjoint_left]
  rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hy⟩
  dsimp only at hy
  have hw1 := (rvIter_of_mulVec_rvPathMat hπ hm γ₁ hx₁).2.2.2.2
  have hw2 := (rvIter_of_mulVec_rvPathMat hπ hm γ₂ hx₂).2.2.2.2
  rw [hy] at hw2
  rcases le_total γ₁.length γ₂.length with hle | hle
  · apply h12
    have htake : γ₂.take γ₁.length = γ₁ := by
      rw [← hw2, rvOrbitWord_take π _ hle, hw1]
    have h1 := List.take_append_drop γ₁.length γ₂
    rw [htake] at h1
    exact ⟨γ₂.drop γ₁.length, h1⟩
  · apply h21
    have htake : γ₁.take γ₂.length = γ₂ := by
      rw [← hw1, rvOrbitWord_take π _ hle, hw2]
    have h1 := List.take_append_drop γ₂.length γ₁
    rw [htake] at h1
    exact ⟨γ₁.drop γ₂.length, h1⟩

lemma rvCylinder_append_subset {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ₁ γ₂ : List Bool) :
    rvCylinder π (γ₁ ++ γ₂) ⊆ rvCylinder π γ₁ := by
  classical
  rintro y ⟨x, hx, rfl⟩
  dsimp only
  rw [fvPathMat_append]
  have hmap :
      (fvPathMat γ₁ π * fvPathMat γ₂ (fvPathPerm γ₁ π)).map (Int.cast : ℤ → ℝ) =
      (fvPathMat γ₁ π).map (Int.cast : ℤ → ℝ) *
      (fvPathMat γ₂ (fvPathPerm γ₁ π)).map (Int.cast : ℤ → ℝ) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hmap, ← Matrix.mulVec_mulVec]
  have hπ1 := isIrred_fvPathPerm hπ hm γ₁
  exact ⟨_, (rvIter_of_mulVec_rvPathMat hπ1 hm γ₂ hx).1, rfl⟩

lemma rvCylinder_measurableSet {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    MeasurableSet (rvCylinder π γ) := by
  classical
  let B := (fvPathMat γ π).map (Int.cast : ℤ → ℝ)
  have hdet : LinearMap.det B.mulVecLin ≠ 0 := by
    rw [Matrix.det_mulVecLin]
    have h1 : B.det = ((fvPathMat γ π).det : ℝ) := by
      simpa [B] using (RingHom.map_det (Int.castRingHom ℝ) (fvPathMat γ π)).symm
    rw [h1, det_fvPathMat hπ hm γ, Int.cast_one]
    exact one_ne_zero
  let e : (𝒜 → ℝ) ≃L[ℝ] (𝒜 → ℝ) :=
    (B.mulVecLin.equivOfDetNeZero hdet).toContinuousLinearEquiv
  have himg : rvCylinder π γ = e '' {x : 𝒜 → ℝ | IsPosLengthVec x} := rfl
  rw [himg]
  exact (e.toHomeomorph.isOpenMap _ isOpen_posLengthSet).measurableSet

end ConeBijectionAndMeasure

/-- Exponential-weighted Lebesgue probability measure `exp(-∑ x_α) dx` supported on the positive
cone `{x : 𝒜 → ℝ | IsPosLengthVec x}`. -/
noncomputable def rvConeMeasure (𝒜 : Type*) [Fintype 𝒜] : Measure (𝒜 → ℝ) :=
  volume.withDensity (Set.indicator {x : 𝒜 → ℝ | IsPosLengthVec x}
    fun x ↦ ENNReal.ofReal (Real.exp (-ietTotalLength x)))

section RauzyConeMeasureProps

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

omit [Nonempty 𝒜] in
lemma rvConeMeasure_def :
    rvConeMeasure 𝒜 = volume.withDensity (Set.indicator {x : 𝒜 → ℝ | IsPosLengthVec x}
      fun x ↦ ENNReal.ofReal (Real.exp (-ietTotalLength x))) := rfl

omit [Nonempty 𝒜] in
private lemma continuous_ietTotalLength : Continuous (ietTotalLength (𝒜 := 𝒜)) := by
  classical
  have h : ∀ s : Finset 𝒜, Continuous (fun x : 𝒜 → ℝ ↦ ∑ a ∈ s, x a) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (continuous_apply a).add ih
  have heq : (ietTotalLength (𝒜 := 𝒜)) = (fun x : 𝒜 → ℝ ↦ ∑ a : 𝒜, x a) :=
    funext ietTotalLength_apply
  rw [heq]
  exact h Finset.univ

omit [Nonempty 𝒜] in
private lemma measurable_rvConeDensity :
    Measurable (Set.indicator {x : 𝒜 → ℝ | IsPosLengthVec x}
      fun x ↦ ENNReal.ofReal (Real.exp (-ietTotalLength x))) := by
  have hcont : Continuous
      (fun x : 𝒜 → ℝ ↦ ENNReal.ofReal (Real.exp (-ietTotalLength x))) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_ietTotalLength.neg)
  exact hcont.measurable.indicator measurableSet_posLengthSet

omit [Nonempty 𝒜] in
lemma rvConeMeasure_eq_zero_iff {S : Set (𝒜 → ℝ)} (hS : MeasurableSet S) :
    rvConeMeasure 𝒜 S = 0 ↔ (volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}) S = 0 := by
  rw [rvConeMeasure_def, withDensity_apply _ hS,
    lintegral_eq_zero_iff measurable_rvConeDensity, Filter.EventuallyEq, ae_restrict_iff' hS,
    Measure.restrict_apply hS]
  constructor
  · intro h
    have hsub : S ∩ {x | IsPosLengthVec x} ⊆
        {x | ¬ (x ∈ S → Set.indicator {x : 𝒜 → ℝ | IsPosLengthVec x}
          (fun x ↦ ENNReal.ofReal (Real.exp (-ietTotalLength x))) x = 0)} := by
      intro x ⟨hxS, hxpos⟩
      simp only [Set.mem_ofPred_eq, not_forall]
      refine ⟨hxS, ?_⟩
      rw [Set.indicator_of_mem hxpos]
      exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    exact measure_mono_null hsub h
  · intro h
    have h0 : volume (S ∩ {x | IsPosLengthVec x}) = 0 := h
    rw [ae_iff]
    refine measure_mono_null ?_ h0
    intro x hx
    simp only [Set.mem_ofPred_eq, not_forall] at hx
    rcases hx with ⟨hxS, hne⟩
    refine ⟨hxS, ?_⟩
    by_contra hnot
    exact hne (Set.indicator_of_notMem hnot _)

lemma ae_isInfinitelyRauzyInducible_rvConeMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) :
    ∀ᵐ ℓ ∂(rvConeMeasure 𝒜), IsInfinitelyRauzyInducible π ℓ := by
  obtain ⟨H, _, hnull, hsub⟩ :=
    exists_countable_hyperplanes_not_isInfinitelyRauzyInducible hπ hm
  have hUm : MeasurableSet (⋃ i : ℕ, (H i : Set (𝒜 → ℝ))) :=
    MeasurableSet.iUnion fun i ↦ (H i).isClosed_of_finiteDimensional.measurableSet
  have hU0 : rvConeMeasure 𝒜 (⋃ i : ℕ, (H i : Set (𝒜 → ℝ))) = 0 := by
    rw [rvConeMeasure_eq_zero_iff hUm, Measure.restrict_apply hUm]
    exact measure_mono_null Set.inter_subset_left hnull
  have hC0 : rvConeMeasure 𝒜 {x : 𝒜 → ℝ | IsPosLengthVec x}ᶜ = 0 := by
    rw [rvConeMeasure_eq_zero_iff measurableSet_posLengthSet.compl,
      Measure.restrict_apply measurableSet_posLengthSet.compl,
      Set.compl_inter_self, measure_empty]
  have hnull_tot : rvConeMeasure 𝒜
      ((⋃ i : ℕ, (H i : Set (𝒜 → ℝ))) ∪
        {x : 𝒜 → ℝ | IsPosLengthVec x}ᶜ) = 0 :=
    measure_union_null hU0 hC0
  rw [ae_iff]
  refine measure_mono_null ?_ hnull_tot
  intro ℓ hnot
  by_cases hpos : IsPosLengthVec ℓ
  · exact Or.inl (hsub ⟨hpos, hnot⟩)
  · exact Or.inr hpos

/-- Exact cylinder volume formula for `rvConeMeasure`:
`rvConeMeasure 𝒜 (rvCylinder π γ) = ENNReal.ofReal (rvCylWeight π γ)`. -/
theorem rvConeMeasure_rvCylinder {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    rvConeMeasure 𝒜 (rvCylinder π γ) = ENNReal.ofReal (rvCylWeight π γ) := by
  classical
  let B : Matrix 𝒜 𝒜 ℝ := (fvPathMat γ π).map (Int.cast : ℤ → ℝ)
  let T : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ) := B.mulVecLin
  have hdet : LinearMap.det T = 1 := by
    rw [Matrix.det_mulVecLin]
    have h1 : B.det = ((fvPathMat γ π).det : ℝ) := by
      simpa [B] using (RingHom.map_det (Int.castRingHom ℝ) (fvPathMat γ π)).symm
    rw [h1, det_fvPathMat hπ hm γ, Int.cast_one]
  have hdet_ne : LinearMap.det T ≠ 0 := by rw [hdet]; exact one_ne_zero
  let e : (𝒜 → ℝ) ≃ₗ[ℝ] (𝒜 → ℝ) := T.equivOfDetNeZero hdet_ne
  have he_toLin : (e : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)) = T := rfl
  have hcyl_m := rvCylinder_measurableSet hπ hm γ
  have hT_mp : MeasurePreserving T volume volume := by
    refine ⟨T.continuous_of_finiteDimensional.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply T.continuous_of_finiteDimensional.measurable hs]
    have hpre : T ⁻¹' s = (e.symm : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)) '' s := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, LinearEquiv.coe_toLinearMap]
      constructor
      · intro hx
        refine ⟨T x, hx, ?_⟩
        change e.symm (e x) = x
        exact e.symm_apply_apply x
      · rintro ⟨y, hy, rfl⟩
        change e (e.symm y) ∈ s
        rwa [e.apply_symm_apply]
    have hdet_symm : LinearMap.det (e.symm : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)) = 1 := by
      have hmul : LinearMap.det (e : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)) *
          LinearMap.det (e.symm : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)) = 1 := by
        rw [← LinearMap.det_comp]
        have hcomp :
            (e : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)).comp
              (e.symm : (𝒜 → ℝ) →ₗ[ℝ] (𝒜 → ℝ)) = LinearMap.id := by
          ext x; simp
        rw [hcomp, LinearMap.det_id]
      rw [he_toLin, hdet, one_mul] at hmul
      exact hmul
    rw [hpre, Measure.addHaar_image_linearMap, hdet_symm, abs_one, ENNReal.ofReal_one, one_mul]
  have hcyl_img : rvCylinder π γ = T '' {x : 𝒜 → ℝ | IsPosLengthVec x} := rfl
  have hT_emb : MeasurableEmbedding T :=
    e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [rvConeMeasure_def, withDensity_apply _ hcyl_m, hcyl_img,
    ← hT_mp.setLIntegral_comp_preimage_emb hT_emb]
  have hpre_eq : T ⁻¹' (T '' {x : 𝒜 → ℝ | IsPosLengthVec x}) =
      {x : 𝒜 → ℝ | IsPosLengthVec x} :=
    Set.preimage_image_eq _ e.injective
  rw [hpre_eq]
  have hsum_eq : ∀ x : 𝒜 → ℝ,
      ietTotalLength (T x) = ∑ β : 𝒜, (fvColSum π γ β : ℝ) * x β := by
    intro x
    simp only [ietTotalLength_apply, T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, B,
      Matrix.map_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_mul]
    congr 1
    have hc := rvColSum_cast π γ β
    have hcR :
        (fvColSum π γ β : ℝ) = ∑ α : 𝒜, ((fvPathMat γ π α β : ℤ) : ℝ) := by
      exact_mod_cast hc
    exact hcR.symm
  let f : 𝒜 → ℝ → ℝ := fun β t ↦ Real.exp (-((fvColSum π γ β : ℝ) * t))
  have hcongr : Set.EqOn
      (fun x ↦ Set.indicator {y : 𝒜 → ℝ | IsPosLengthVec y}
        (fun y ↦ ENNReal.ofReal (Real.exp (-ietTotalLength y))) (T x))
      (fun x ↦ ENNReal.ofReal (∏ β : 𝒜, f β (x β)))
      {x : 𝒜 → ℝ | IsPosLengthVec x} := by
    intro x hx
    dsimp only [f]
    have hTx : T x ∈ {y : 𝒜 → ℝ | IsPosLengthVec y} :=
      (rvIter_of_mulVec_rvPathMat hπ hm γ hx).1
    rw [Set.indicator_of_mem hTx, hsum_eq x, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [setLIntegral_congr_fun measurableSet_posLengthSet hcongr, posLengthSet_eq_pi]
  have hvol_pi : (volume : Measure (𝒜 → ℝ)) =
      Measure.pi (fun _ : 𝒜 ↦ (volume : Measure ℝ)) := rfl
  rw [hvol_pi, Measure.restrict_pi_pi]
  let μ : 𝒜 → Measure ℝ := fun _ ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  have hf_int : ∀ β : 𝒜, Integrable (f β) (μ β) := fun β ↦ by
    have hc : -((fvColSum π γ β : ℝ)) < 0 := by
      have hpos : (0 : ℝ) < (fvColSum π γ β : ℝ) :=
        Nat.cast_pos.mpr (rvColSum_pos hπ hm γ β)
      linarith
    have heq : f β = fun t : ℝ ↦ Real.exp (-((fvColSum π γ β : ℝ)) * t) :=
      funext fun t ↦ by simp [f, neg_mul]
    rw [heq]
    exact integrableOn_exp_mul_Ioi hc (0 : ℝ)
  have hf_val : ∀ β : 𝒜,
      ∫ t, f β t ∂(μ β) = (fvColSum π γ β : ℝ)⁻¹ := fun β ↦ by
    have hc : -((fvColSum π γ β : ℝ)) < 0 := by
      have hpos : (0 : ℝ) < (fvColSum π γ β : ℝ) :=
        Nat.cast_pos.mpr (rvColSum_pos hπ hm γ β)
      linarith
    have h1 := integral_exp_mul_Ioi hc (0 : ℝ)
    have heq : f β = fun t : ℝ ↦ Real.exp (-((fvColSum π γ β : ℝ)) * t) :=
      funext fun t ↦ by simp [f, neg_mul]
    rw [heq]
    change ∫ t in Set.Ioi (0 : ℝ), Real.exp (-((fvColSum π γ β : ℝ)) * t) = _
    rw [h1]
    simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hf_int)
    (Eventually.of_forall fun x ↦ Finset.prod_nonneg fun β _ ↦ (Real.exp_pos _).le)]
  rw [integral_fintype_prod_eq_prod]
  simp_rw [hf_val, rvCylWeight_def]

lemma rvConeMeasure_univ {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) : rvConeMeasure 𝒜 Set.univ = 1 := by
  classical
  have hcyl : rvCylinder π [] = {x : 𝒜 → ℝ | IsPosLengthVec x} := by
    ext y
    rw [rvCylinder_def]
    have h1 : (fvPathMat ([] : List Bool) π).map (Int.cast : ℤ → ℝ) = 1 := by
      rw [fvPathMat_nil]; ext i j; simp [Matrix.one_apply]
    rw [h1]
    simp
  have hcompl : rvConeMeasure 𝒜 {x : 𝒜 → ℝ | IsPosLengthVec x}ᶜ = 0 := by
    rw [rvConeMeasure_eq_zero_iff measurableSet_posLengthSet.compl,
      Measure.restrict_apply measurableSet_posLengthSet.compl,
      Set.compl_inter_self, measure_empty]
  have huniv : rvConeMeasure 𝒜 Set.univ = rvConeMeasure 𝒜 (rvCylinder π []) := by
    have hadd := measure_add_measure_compl measurableSet_posLengthSet (μ := rvConeMeasure 𝒜)
    rw [hcompl, add_zero, ← hcyl] at hadd
    exact hadd.symm
  rw [huniv, rvConeMeasure_rvCylinder hπ hm [], rvCylWeight_nil, ENNReal.ofReal_one]

/-- Exact one-step weight transition: extending `γ` by `t` multiplies `rvCylWeight` by
`q(loser) / (q(winner) + q(loser))`. -/
lemma rvCylWeight_append_step {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) (t : Bool) :
    let π' := fvPathPerm γ π
    let w := fvStepWinner t π'
    let l := fvStepLoser t π'
    rvCylWeight π (γ ++ [t]) =
      rvCylWeight π γ *
        ((fvColSum π γ l : ℝ) / ((fvColSum π γ w : ℝ) + (fvColSum π γ l : ℝ))) := by
  classical
  dsimp only
  set π' := fvPathPerm γ π
  set w := fvStepWinner t π'
  set l := fvStepLoser t π'
  let q : 𝒜 → ℝ := fun β ↦ (fvColSum π γ β : ℝ)
  have hq_pos : ∀ β, 0 < q β := fun β ↦ Nat.cast_pos.mpr (rvColSum_pos hπ hm γ β)
  rw [rvCylWeight_def, rvCylWeight_def, mul_comm]
  have hfac : ∀ β : 𝒜, (fvColSum π (γ ++ [t]) β : ℝ)⁻¹ =
      (if β = l then q l / (q w + q l) else 1) * (q β)⁻¹ := by
    intro β
    have hstep := rvColSum_append_step hπ hm γ t β
    rw [hstep]
    split_ifs with hβ
    · subst hβ
      have hadd : ((fvColSum π γ l + fvColSum π γ w : ℕ) : ℝ) = q w + q l := by
        simp [q, add_comm]
      have hql : 0 < q l := hq_pos l
      have hsum : 0 < q w + q l := add_pos (hq_pos w) hql
      dsimp only [l, w, π'] at hadd hql hsum ⊢
      rw [hadd]
      field_simp [hql.ne', hsum.ne']
    · simp [q]
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte, q]

lemma rvCylWeight_split {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    rvCylWeight π (γ ++ [false]) + rvCylWeight π (γ ++ [true]) = rvCylWeight π γ := by
  rw [rvCylWeight_append_step hπ hm γ false, rvCylWeight_append_step hπ hm γ true]
  simp only [fvStepWinner_false, fvStepLoser_false, fvStepWinner_true, fvStepLoser_true]
  set π' := fvPathPerm γ π
  set qa := (fvColSum π γ (topRightLabel π') : ℝ)
  set qb := (fvColSum π γ (botRightLabel π') : ℝ)
  have hpos : 0 < qa + qb := add_pos
    (Nat.cast_pos.mpr (rvColSum_pos hπ hm γ _)) (Nat.cast_pos.mpr (rvColSum_pos hπ hm γ _))
  rw [← mul_add, add_comm qb qa, ← add_div, add_comm qb qa, div_self hpos.ne', mul_one]

lemma rvConeMeasure_cylinder_split {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    rvConeMeasure 𝒜 (rvCylinder π (γ ++ [false])) +
      rvConeMeasure 𝒜 (rvCylinder π (γ ++ [true])) =
    rvConeMeasure 𝒜 (rvCylinder π γ) := by
  rw [rvConeMeasure_rvCylinder hπ hm _, rvConeMeasure_rvCylinder hπ hm _,
    rvConeMeasure_rvCylinder hπ hm _,
    ← ENNReal.ofReal_add (rvCylWeight_pos hπ hm _).le (rvCylWeight_pos hπ hm _).le,
    rvCylWeight_split hπ hm γ]

end RauzyConeMeasureProps

section DeterministicContraction

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Each coordinate length `ℓ^{(n)}_α` is antitone (non-increasing) along an infinitely
Rauzy–Veech inducible orbit. -/
lemma rauzyVeechLenIter_antitone {π : PermPair 𝒜} {hπ : IsIrreduciblePermPair π}
    {hm : 2 ≤ Fintype.card 𝒜} {ℓ : 𝒜 → ℝ}
    (hinf : IsInfinitelyRauzyInducible π ℓ) (α : 𝒜) :
    Antitone (fun n ↦ rauzyVeechLenIter n π ℓ α) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [rauzyVeechLenIter_succ]
  set πn := rauzyVeechPermIter n π ℓ
  set ℓn := rauzyVeechLenIter n π ℓ
  rcases lt_or_gt_of_ne (hinf.2 n) with hlt | hgt
  · rw [rauzyVeechStep_of_typeOne hlt]
    dsimp only
    by_cases hα : α = botRightLabel πn
    · subst hα
      have h := rvZeroLen_topRightLabel πn.swap ℓn
      simp only [topRightLabel_swap, botRightLabel_swap] at h
      rw [h]; linarith [hinf.isPosLengthVec hπ hm n (topRightLabel πn)]
    · rw [rvZeroLen_of_ne πn.swap ℓn (by simpa using hα)]
  · rw [rauzyVeechStep_of_typeZero hgt]
    dsimp only
    by_cases hα : α = topRightLabel πn
    · subst hα
      rw [rvZeroLen_topRightLabel]
      linarith [hinf.isPosLengthVec hπ hm n (botRightLabel πn)]
    · rw [rvZeroLen_of_ne πn ℓn hα]

/-- Core Type-0 cycling exclusion: under the lower bound `c` on `S`, the small-complement bound
`∑_{Sᶜ} < c / 2`, and `min(topR, botR) < c` for `n ≥ N0`, `topRightLabel` can never lie in `S`
for `n ≥ N0`. -/
private lemma not_topRightLabel_mem_of_bounds [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {ℓ : 𝒜 → ℝ} (hinf : IsInfinitelyRauzyInducible π ℓ)
    (S : Finset 𝒜) {c : ℝ} (hc_pos : 0 < c) (N0 : ℕ)
    (hc_le : ∀ α ∈ S, ∀ n, c ≤ rauzyVeechLenIter n π ℓ α)
    (hmin_lt : ∀ n ≥ N0,
      min (rauzyVeechLenIter n π ℓ (topRightLabel (rauzyVeechPermIter n π ℓ)))
          (rauzyVeechLenIter n π ℓ (botRightLabel (rauzyVeechPermIter n π ℓ))) < c)
    (hSc_lt : ∀ n ≥ N0, ∑ β ∈ Sᶜ, rauzyVeechLenIter n π ℓ β < c / 2) :
    ∀ n ≥ N0, topRightLabel (rauzyVeechPermIter n π ℓ) ∉ S := by
  intro n hn haS
  set πn := rauzyVeechPermIter n π ℓ
  set ℓn := rauzyVeechLenIter n π ℓ
  set a := topRightLabel πn
  have hπn : IsIrreduciblePermPair πn := hinf.isIrreduciblePermPair hπ hm n
  set r := Fintype.card 𝒜 - 1 - (πn.bot a : ℕ)
  have hr_def : r = Fintype.card 𝒜 - 1 - (πn.bot a : ℕ) := rfl
  have hr_pos : 1 ≤ r := by
    have hlt := bot_lt_card_sub_one_iff.mpr (hπn.topRightLabel_ne_botRightLabel hm)
    dsimp only [a, r] at hlt ⊢; omega
  have hrun : ∀ N ≥ N0, rauzyVeechPermIter N π ℓ = πn → ∀ k ≤ r,
      rauzyVeechPermIter (N + k) π ℓ = fvPathPerm (List.replicate k false) πn ∧
      (∀ x : 𝒜, x ≠ a →
        rauzyVeechLenIter (N + k) π ℓ x = rauzyVeechLenIter N π ℓ x) ∧
      rauzyVeechLenIter (N + k) π ℓ a = rauzyVeechLenIter N π ℓ a -
        ∑ x ∈ Finset.univ.filter (fun x ↦ Fintype.card 𝒜 - k ≤ (πn.bot x : ℕ)),
          rauzyVeechLenIter N π ℓ x := by
    intro N hN hPN k hk
    induction k with
    | zero =>
      have hemp :
          Finset.univ.filter (fun x : 𝒜 ↦ Fintype.card 𝒜 ≤ (πn.bot x : ℕ)) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false, not_le]; exact (πn.bot x).isLt
      simp [hPN, hemp]
    | succ k ih =>
      obtain ⟨hpk, hothk, hak⟩ := ih (by omega)
      set πk := rauzyVeechPermIter (N + k) π ℓ
      set ℓk := rauzyVeechLenIter (N + k) π ℓ
      have htopR_k : topRightLabel πk = a := by
        rw [hpk, topRightLabel_def, (rvPathPerm_replicate_false_apply πn k).1]; rfl
      set b := botRightLabel πk
      have hb_idx : (πn.bot b : ℕ) = Fintype.card 𝒜 - 1 - k := by
        have hlast : (πk.bot b : ℕ) = Fintype.card 𝒜 - 1 := coe_bot_botRightLabel πk
        rw [hpk, (rvPathPerm_replicate_false_apply πn k).2, rvCycle_iterate_apply] at hlast
        have ha_eq : topRightLabel πn = a := rfl
        rw [ha_eq] at hlast
        have hb_gt : (πn.bot a : ℕ) < (πn.bot b : ℕ) := by
          by_contra hle; push Not at hle
          simp only [hle, ↓reduceIte] at hlast
          have hlt := bot_lt_card_sub_one_iff.mpr (hπn.topRightLabel_ne_botRightLabel hm)
          rw [ha_eq] at hlt; omega
        have hklt : (πn.bot a : ℕ) + 1 < Fintype.card 𝒜 := by omega
        simp only [not_le.mpr hb_gt, hklt, ↓reduceIte] at hlast
        rw [← hr_def] at hlast
        have hmod_eq : ((πn.bot b : ℕ) - ((πn.bot a : ℕ) + 1) + k) % r = r - 1 := by omega
        have hx_lt : (πn.bot b : ℕ) - ((πn.bot a : ℕ) + 1) < r := by
          have := (πn.bot b).isLt; omega
        by_cases hsum : (πn.bot b : ℕ) - ((πn.bot a : ℕ) + 1) + k < r
        · rw [Nat.mod_eq_of_lt hsum] at hmod_eq; omega
        · have hsub_lt : (πn.bot b : ℕ) - ((πn.bot a : ℕ) + 1) + k - r < r := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub_lt] at hmod_eq
          omega
      have hba : b ≠ a := fun h ↦ by rw [h] at hb_idx; omega
      have hbSc : b ∈ Sᶜ := by
        rw [Finset.mem_compl]
        intro hbS
        have hmin := hmin_lt (N + k) (by omega)
        rw [htopR_k] at hmin
        have : c ≤ min (ℓk a) (ℓk b) := le_min (hc_le a haS (N + k)) (hc_le b hbS (N + k))
        linarith
      have hlt_ab : ℓk b < ℓk a := by
        have h1 : c ≤ ℓk a := hc_le a haS (N + k)
        have h2 : ℓk b ≤ ∑ β ∈ Sᶜ, ℓk β :=
          Finset.single_le_sum (fun β _ ↦ (hinf.isPosLengthVec hπ hm (N + k) β).le) hbSc
        have h3 := hSc_lt (N + k) (by omega)
        linarith
      have hstep_k : rauzyVeechStep πk ℓk = (rvZeroPerm πk, rvZeroLen πk ℓk) :=
        rauzyVeechStep_of_typeZero (by rwa [htopR_k])
      have hrep : List.replicate (k + 1) false = List.replicate k false ++ [false] := by
        simp [List.replicate_succ']
      refine ⟨?_, ?_, ?_⟩
      · rw [← add_assoc, rauzyVeechPermIter_succ, hstep_k, hpk, hrep, fvPathPerm_append]; rfl
      · intro x hxa
        rw [← add_assoc, rauzyVeechLenIter_succ, hstep_k]
        dsimp only
        rw [rvZeroLen_of_ne πk ℓk (by rwa [htopR_k])]
        exact hothk x hxa
      · rw [← add_assoc, rauzyVeechLenIter_succ, hstep_k]
        dsimp only
        rw [show a = topRightLabel πk from htopR_k.symm, rvZeroLen_topRightLabel, htopR_k,
          hak, hothk b hba]
        have hfilt :
            Finset.univ.filter
              (fun x : 𝒜 ↦ Fintype.card 𝒜 - (k + 1) ≤ (πn.bot x : ℕ)) =
            insert b
              (Finset.univ.filter
                (fun x : 𝒜 ↦ Fintype.card 𝒜 - k ≤ (πn.bot x : ℕ))) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hx
            by_cases hxb : x = b
            · exact Or.inl hxb
            · right
              have hxne : (πn.bot x : ℕ) ≠ Fintype.card 𝒜 - 1 - k := fun h ↦
                hxb (πn.bot.injective (Fin.ext (by omega)))
              omega
          · rintro (rfl | hx) <;> omega
        have hb_not : b ∉
            Finset.univ.filter (fun x : 𝒜 ↦ Fintype.card 𝒜 - k ≤ (πn.bot x : ℕ)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
        rw [hfilt, Finset.sum_insert hb_not]; ring
  let D : ℝ := ∑ x ∈ Finset.univ.filter
    (fun x : 𝒜 ↦ Fintype.card 𝒜 - r ≤ (πn.bot x : ℕ)), ℓn x
  have hD_pos : 0 < D := by
    have hb_in : botRightLabel πn ∈
        Finset.univ.filter (fun x : 𝒜 ↦ Fintype.card 𝒜 - r ≤ (πn.bot x : ℕ)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, coe_bot_botRightLabel]; omega
    exact lt_of_lt_of_le (hinf.isPosLengthVec hπ hm n _)
      (Finset.single_le_sum (fun x _ ↦ (hinf.isPosLengthVec hπ hm n x).le) hb_in)
  have hloop : ∀ m : ℕ,
      rauzyVeechPermIter (n + m * r) π ℓ = πn ∧
      (∀ x : 𝒜, x ≠ a → rauzyVeechLenIter (n + m * r) π ℓ x = ℓn x) ∧
      rauzyVeechLenIter (n + m * r) π ℓ a = ℓn a - (m : ℝ) * D := by
    intro m
    induction m with
    | zero => simp [πn, ℓn]
    | succ m ih =>
      obtain ⟨hp_m, hoth_m, ha_m⟩ := ih
      obtain ⟨hp_r, hoth_r, ha_r⟩ := hrun (n + m * r) (by omega) hp_m r le_rfl
      have hidx : n + (m + 1) * r = n + m * r + r := by ring
      rw [hidx]
      refine ⟨by rw [hp_r]; exact rvPathPerm_replicate_false πn,
        fun x hxa ↦ (hoth_r x hxa).trans (hoth_m x hxa), ?_⟩
      rw [ha_r, ha_m]
      have hsum_eq : ∑ x ∈ Finset.univ.filter
          (fun x : 𝒜 ↦ Fintype.card 𝒜 - r ≤ (πn.bot x : ℕ)),
            rauzyVeechLenIter (n + m * r) π ℓ x = D := by
        refine Finset.sum_congr rfl fun x hx ↦ hoth_m x ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        intro hxa; rw [hxa] at hx; omega
      rw [hsum_eq]; push_cast; ring
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (ℓn a / D)
  have hpos_m : 0 < rauzyVeechLenIter (n + m * r) π ℓ a := hinf.isPosLengthVec hπ hm _ a
  rw [(hloop m).2.2] at hpos_m
  have hmul : ℓn a < (m : ℝ) * D := (div_lt_iff₀ hD_pos).mp hm_gt
  linarith

/-- Bounded monotone sequences in `ℕ` eventually stabilize. -/
private lemma exists_const_of_monotone_bdd (f : ℕ → ℕ) (hmono : Monotone f)
    {B : ℕ} (hbdd : ∀ n, f n ≤ B) : ∃ N, ∀ n ≥ N, f n = f N := by
  classical
  let T : Finset ℕ := (Finset.range (B + 1)).filter (fun k ↦ ∃ n, f n = k)
  have hTne : T.Nonempty := ⟨f 0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd 0)), 0, rfl⟩⟩
  obtain ⟨N, hN⟩ := (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
  refine ⟨N, fun n hn ↦ le_antisymm ?_ (hmono hn)⟩
  rw [hN]
  exact Finset.le_max' T (f n) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd n)), n, rfl⟩)

/-- **Deterministic Total-Length Contraction**: for every irreducible permutation pair `π`
with `2 ≤ |𝒜|` and every infinitely Rauzy–Veech inducible length vector `ℓ`, the induced
total length `ietTotalLength (rauzyVeechLenIter n π ℓ)` tends to `0`. -/
theorem tendsto_ietTotalLength_rauzyVeechLenIter_zero {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hinf : IsInfinitelyRauzyInducible π ℓ) :
    Tendsto (fun n ↦ ietTotalLength (rauzyVeechLenIter n π ℓ)) atTop (𝓝 0) := by
  classical
  have hlim_coord : ∀ α : 𝒜, ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun n ↦ rauzyVeechLenIter n π ℓ α) atTop (𝓝 L) := fun α ↦ by
    have hbdd : BddBelow (Set.range fun n ↦ rauzyVeechLenIter n π ℓ α) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact (hinf.isPosLengthVec hπ hm n α).le⟩
    refine ⟨⨅ n, rauzyVeechLenIter n π ℓ α,
      le_ciInf fun n ↦ (hinf.isPosLengthVec hπ hm n α).le,
      tendsto_atTop_ciInf (rauzyVeechLenIter_antitone (hπ := hπ) (hm := hm) hinf α) hbdd⟩
  choose L hL_nonneg hL_lim using hlim_coord
  have hL_le : ∀ α n, L α ≤ rauzyVeechLenIter n π ℓ α := fun α n ↦
    le_of_tendsto (hL_lim α) (eventually_atTop.mpr ⟨n, fun m hmn ↦
      rauzyVeechLenIter_antitone (hπ := hπ) (hm := hm) hinf α hmn⟩)
  have htot_lim : Tendsto (fun n ↦ ietTotalLength (rauzyVeechLenIter n π ℓ)) atTop
      (𝓝 (∑ α, L α)) := by
    have hsum_t : ∀ s : Finset 𝒜,
        Tendsto (fun n ↦ ∑ α ∈ s, rauzyVeechLenIter n π ℓ α)
          atTop (𝓝 (∑ α ∈ s, L α)) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hL_lim a).add ih
    simpa only [ietTotalLength_apply] using hsum_t Finset.univ
  suffices hsum0 : ∑ α : 𝒜, L α = 0 by rwa [hsum0] at htot_lim
  by_contra hsum_ne
  let S : Finset 𝒜 := Finset.univ.filter fun α ↦ 0 < L α
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hsum_ne
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hnot : α ∉ S := by rw [hemp]; simp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    linarith [hL_nonneg α]
  let c : ℝ := (S.image L).min' (hSne.image L)
  have hc_pos : 0 < c := by
    obtain ⟨α, hαS, hαeq⟩ := Finset.mem_image.mp (Finset.min'_mem (S.image L) _)
    dsimp only [c]; rw [← hαeq]; exact (Finset.mem_filter.mp hαS).2
  have hc_le : ∀ α ∈ S, ∀ n, c ≤ rauzyVeechLenIter n π ℓ α := fun α hα n ↦
    le_trans (Finset.min'_le _ _ (Finset.mem_image_of_mem L hα)) (hL_le α n)
  have hSc_lim :
      Tendsto (fun n ↦ ∑ β ∈ Sᶜ, rauzyVeechLenIter n π ℓ β) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ β ∈ Sᶜ, L β := by
      symm
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hβ
      linarith [hL_nonneg β]
    rw [h0]
    have hsum_t : ∀ s : Finset 𝒜,
        Tendsto (fun n ↦ ∑ α ∈ s, rauzyVeechLenIter n π ℓ α)
          atTop (𝓝 (∑ α ∈ s, L α)) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hL_lim a).add ih
    exact hsum_t Sᶜ
  have hdiff_lim : Tendsto (fun n ↦
      min (rauzyVeechLenIter n π ℓ (topRightLabel (rauzyVeechPermIter n π ℓ)))
          (rauzyVeechLenIter n π ℓ (botRightLabel (rauzyVeechPermIter n π ℓ))))
      atTop (𝓝 0) := by
    have h1 := htot_lim.sub (htot_lim.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at h1
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    have hstep := ietTotalLength_rauzyVeechStep (hinf.2 n)
    rw [rauzyVeechLenIter_succ]
    linarith
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hdiff_lim c hc_pos)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hSc_lim (c / 2) (by linarith))
  let N0 := max N1 N2
  have hmin_lt : ∀ n ≥ N0,
      min (rauzyVeechLenIter n π ℓ (topRightLabel (rauzyVeechPermIter n π ℓ)))
          (rauzyVeechLenIter n π ℓ (botRightLabel (rauzyVeechPermIter n π ℓ))) < c := by
    intro n hn
    have h := hN1 n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, sub_zero,
      abs_of_pos (lt_min (hinf.isPosLengthVec hπ hm n _) (hinf.isPosLengthVec hπ hm n _))] at h
    exact h
  have hSc_lt : ∀ n ≥ N0, ∑ β ∈ Sᶜ, rauzyVeechLenIter n π ℓ β < c / 2 := by
    intro n hn
    have h := hN2 n (le_trans (le_max_right _ _) hn)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.sum_nonneg fun β _ ↦ (hinf.isPosLengthVec hπ hm n β).le)] at h
    exact h
  -- Claim 1: Neither `topRightLabel` nor `botRightLabel` lies in `S` for `n ≥ N0`.
  have hnot_topS : ∀ n ≥ N0, topRightLabel (rauzyVeechPermIter n π ℓ) ∉ S :=
    not_topRightLabel_mem_of_bounds hπ hm hinf S hc_pos N0 hc_le hmin_lt hSc_lt
  have hnot_botS : ∀ n ≥ N0, botRightLabel (rauzyVeechPermIter n π ℓ) ∉ S := by
    have hiter_sw : ∀ k, rauzyVeechIter k π.swap ℓ =
        ((rauzyVeechPermIter k π ℓ).swap, rauzyVeechLenIter k π ℓ) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [rauzyVeechIter_succ, ih, rauzyVeechStep_swap (hinf.2 k), rauzyVeechPermIter_succ,
          rauzyVeechLenIter_succ]
    have hperm_sw : ∀ k, rauzyVeechPermIter k π.swap ℓ = (rauzyVeechPermIter k π ℓ).swap :=
      fun k ↦ by rw [rauzyVeechPermIter_def, hiter_sw k]
    have hlen_sw : ∀ k, rauzyVeechLenIter k π.swap ℓ = rauzyVeechLenIter k π ℓ :=
      fun k ↦ by rw [rauzyVeechLenIter_def, hiter_sw k]
    have hinf_sw : IsInfinitelyRauzyInducible π.swap ℓ := by
      rw [isInfinitelyRauzyInducible_iff]
      refine ⟨hinf.1, fun k ↦ ?_⟩
      rw [hperm_sw k, hlen_sw k, topRightLabel_swap, botRightLabel_swap]
      exact (hinf.2 k).symm
    have hsw := not_topRightLabel_mem_of_bounds hπ.swap hm hinf_sw S hc_pos N0
      (fun α hα k ↦ by rw [hlen_sw k]; exact hc_le α hα k)
      (fun k hk ↦ by
        rw [hperm_sw k, hlen_sw k, topRightLabel_swap, botRightLabel_swap, min_comm]
        exact hmin_lt k hk)
      (fun k hk ↦ by simp_rw [hlen_sw k]; exact hSc_lt k hk)
    intro n hn
    have h := hsw n hn
    rwa [hperm_sw n, topRightLabel_swap] at h
  -- Claim 2: Positions of all `α ∈ S` are monotone for `n ≥ N0`, hence eventually constant.
  have hmono_S : ∀ α ∈ S,
      Monotone (fun k ↦ ((rauzyVeechPermIter (N0 + k) π ℓ).top α : ℕ)) ∧
      Monotone (fun k ↦ ((rauzyVeechPermIter (N0 + k) π ℓ).bot α : ℕ)) := by
    intro α hαS
    constructor <;> refine monotone_nat_of_le_succ fun k ↦ ?_
    · rw [← add_assoc, rauzyVeechPermIter_succ]
      set πm := rauzyVeechPermIter (N0 + k) π ℓ
      rcases lt_or_gt_of_ne (hinf.2 (N0 + k)) with hlt | hgt
      · rw [rauzyVeechStep_of_typeOne hlt, PermPair.swap_top, rvZeroPerm_bot_apply]
        have hne : α ≠ topRightLabel πm := fun h ↦ hnot_topS (N0 + k) (by omega) (h ▸ hαS)
        have hlt_card : (πm.top α : ℕ) < Fintype.card 𝒜 - 1 :=
          top_lt_card_sub_one_iff.mpr hne
        simp only [PermPair.swap_bot, topRightLabel_swap]
        dsimp only [πm] at hlt_card ⊢
        by_cases hle :
            ((rauzyVeechPermIter (N0 + k) π ℓ).top α : ℕ) ≤
              ((rauzyVeechPermIter (N0 + k) π ℓ).top
                (botRightLabel (rauzyVeechPermIter (N0 + k) π ℓ)) : ℕ)
        · rw [coe_rvCycle_of_le hle]
        · rw [coe_rvCycle_of_gt_of_lt (by omega) (by omega)]; omega
      · rw [rauzyVeechStep_of_typeZero hgt]; exact le_rfl
    · rw [← add_assoc, rauzyVeechPermIter_succ]
      set πm := rauzyVeechPermIter (N0 + k) π ℓ
      rcases lt_or_gt_of_ne (hinf.2 (N0 + k)) with hlt | hgt
      · rw [rauzyVeechStep_of_typeOne hlt]; exact le_rfl
      · rw [rauzyVeechStep_of_typeZero hgt, rvZeroPerm_bot_apply]
        have hne : α ≠ botRightLabel πm := fun h ↦ hnot_botS (N0 + k) (by omega) (h ▸ hαS)
        have hlt_card : (πm.bot α : ℕ) < Fintype.card 𝒜 - 1 :=
          bot_lt_card_sub_one_iff.mpr hne
        dsimp only [πm] at hlt_card ⊢
        by_cases hle :
            ((rauzyVeechPermIter (N0 + k) π ℓ).bot α : ℕ) ≤
              ((rauzyVeechPermIter (N0 + k) π ℓ).bot
                (topRightLabel (rauzyVeechPermIter (N0 + k) π ℓ)) : ℕ)
        · rw [coe_rvCycle_of_le hle]
        · rw [coe_rvCycle_of_gt_of_lt (by omega) (by omega)]; omega
  have hstab_ex : ∀ α : 𝒜, ∃ K : ℕ, α ∈ S → ∀ k ≥ K,
      (rauzyVeechPermIter (N0 + k) π ℓ).top α = (rauzyVeechPermIter (N0 + K) π ℓ).top α ∧
      (rauzyVeechPermIter (N0 + k) π ℓ).bot α =
        (rauzyVeechPermIter (N0 + K) π ℓ).bot α := by
    intro α
    by_cases hαS : α ∈ S
    · obtain ⟨Kt, hKt⟩ := exists_const_of_monotone_bdd _ (hmono_S α hαS).1
        (fun k ↦ ((rauzyVeechPermIter (N0 + k) π ℓ).top α).isLt.le)
      obtain ⟨Kb, hKb⟩ := exists_const_of_monotone_bdd _ (hmono_S α hαS).2
        (fun k ↦ ((rauzyVeechPermIter (N0 + k) π ℓ).bot α).isLt.le)
      refine ⟨max Kt Kb, fun _ k hk ↦ ⟨Fin.ext ?_, Fin.ext ?_⟩⟩
      · rw [hKt k (le_trans (le_max_left _ _) hk), hKt (max Kt Kb) (le_max_left _ _)]
      · rw [hKb k (le_trans (le_max_right _ _) hk), hKb (max Kt Kb) (le_max_right _ _)]
    · exact ⟨0, fun h ↦ (hαS h).elim⟩
  choose Kof hKof using hstab_ex
  let Kmax := S.sup Kof
  let N3 := N0 + Kmax
  have hstab : ∀ α ∈ S, ∀ n ≥ N3,
      (rauzyVeechPermIter n π ℓ).top α = (rauzyVeechPermIter N3 π ℓ).top α ∧
      (rauzyVeechPermIter n π ℓ).bot α = (rauzyVeechPermIter N3 π ℓ).bot α := by
    intro α hαS n hn
    have hK_le : Kof α ≤ Kmax := Finset.le_sup hαS
    have hn_eq : n = N0 + (n - N0) := by omega
    rw [hn_eq]
    have h1 := hKof α hαS (n - N0) (by omega)
    have h2 := hKof α hαS Kmax hK_le
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  -- Claim 3: Prefix sets `Pt` and `Pb` freeze forever.
  set πs := rauzyVeechPermIter N3 π ℓ
  have hπs := hinf.isIrreduciblePermPair hπ hm N3
  let fTop : 𝒜 → ℕ := fun α ↦ (πs.top α : ℕ)
  let fBot : 𝒜 → ℕ := fun α ↦ (πs.bot α : ℕ)
  let M : ℕ := (S.image fTop).max' (hSne.image fTop)
  let N : ℕ := (S.image fBot).max' (hSne.image fBot)
  obtain ⟨αM, hαM_S, hαM_eq⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (S.image fTop) (hSne.image fTop))
  obtain ⟨αN, hαN_S, hαN_eq⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (S.image fBot) (hSne.image fBot))
  have hM_lt : M < Fintype.card 𝒜 - 1 := by
    dsimp only [M]; rw [← hαM_eq]
    exact top_lt_card_sub_one_iff.mpr fun h ↦ hnot_topS N3 (by omega) (h ▸ hαM_S)
  have hN_lt : N < Fintype.card 𝒜 - 1 := by
    dsimp only [N]; rw [← hαN_eq]
    exact bot_lt_card_sub_one_iff.mpr fun h ↦ hnot_botS N3 (by omega) (h ▸ hαN_S)
  let Pt : Finset 𝒜 := Finset.univ.filter fun z ↦ (πs.top z : ℕ) ≤ M
  let Pb : Finset 𝒜 := Finset.univ.filter fun z ↦ (πs.bot z : ℕ) ≤ N
  have hS_sub_Pt : S ⊆ Pt := fun α hα ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,
      Finset.le_max' (S.image fTop) (fTop α) (Finset.mem_image_of_mem fTop hα)⟩
  have hS_sub_Pb : S ⊆ Pb := fun α hα ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,
      Finset.le_max' (S.image fBot) (fBot α) (Finset.mem_image_of_mem fBot hα)⟩
  have hfreeze : ∀ k : ℕ,
      (∀ z ∈ Pt, (rauzyVeechPermIter (N3 + k) π ℓ).top z = πs.top z) ∧
      (∀ z ∈ Pb, (rauzyVeechPermIter (N3 + k) π ℓ).bot z = πs.bot z) ∧
      (rauzyVeechLenIter (N3 + k) π ℓ (botRightLabel (rauzyVeechPermIter (N3 + k) π ℓ)) <
          rauzyVeechLenIter (N3 + k) π ℓ (topRightLabel (rauzyVeechPermIter (N3 + k) π ℓ)) →
        N ≤ ((rauzyVeechPermIter (N3 + k) π ℓ).bot
          (topRightLabel (rauzyVeechPermIter (N3 + k) π ℓ)) : ℕ)) ∧
      (rauzyVeechLenIter (N3 + k) π ℓ (topRightLabel (rauzyVeechPermIter (N3 + k) π ℓ)) <
          rauzyVeechLenIter (N3 + k) π ℓ (botRightLabel (rauzyVeechPermIter (N3 + k) π ℓ)) →
        M ≤ ((rauzyVeechPermIter (N3 + k) π ℓ).top
          (botRightLabel (rauzyVeechPermIter (N3 + k) π ℓ)) : ℕ)) := by
    have hwin_bds : ∀ k,
        (rauzyVeechLenIter (N3 + k) π ℓ (botRightLabel (rauzyVeechPermIter (N3 + k) π ℓ)) <
            rauzyVeechLenIter (N3 + k) π ℓ
              (topRightLabel (rauzyVeechPermIter (N3 + k) π ℓ)) →
          N ≤ ((rauzyVeechPermIter (N3 + k) π ℓ).bot
            (topRightLabel (rauzyVeechPermIter (N3 + k) π ℓ)) : ℕ)) ∧
        (rauzyVeechLenIter (N3 + k) π ℓ (topRightLabel (rauzyVeechPermIter (N3 + k) π ℓ)) <
            rauzyVeechLenIter (N3 + k) π ℓ
              (botRightLabel (rauzyVeechPermIter (N3 + k) π ℓ)) →
          M ≤ ((rauzyVeechPermIter (N3 + k) π ℓ).top
            (botRightLabel (rauzyVeechPermIter (N3 + k) π ℓ)) : ℕ)) := by
      intro k
      set πk := rauzyVeechPermIter (N3 + k) π ℓ
      constructor
      · intro h0
        by_contra hlt; push Not at hlt
        have hαN_k : (πk.bot αN : ℕ) = N := by
          rw [(hstab αN hαN_S (N3 + k) (by omega)).2]; exact hαN_eq
        have hαN_next : ((rauzyVeechPermIter (N3 + k + 1) π ℓ).bot αN : ℕ) = N := by
          rw [(hstab αN hαN_S (N3 + k + 1) (by omega)).2]; exact hαN_eq
        rw [rauzyVeechPermIter_succ, rauzyVeechStep_of_typeZero h0, rvZeroPerm_bot_apply,
          coe_rvCycle_of_gt_of_lt (by omega) (by omega)] at hαN_next
        omega
      · intro h1
        by_contra hlt; push Not at hlt
        have hαM_k : (πk.top αM : ℕ) = M := by
          rw [(hstab αM hαM_S (N3 + k) (by omega)).1]; exact hαM_eq
        have hαM_next : ((rauzyVeechPermIter (N3 + k + 1) π ℓ).top αM : ℕ) = M := by
          rw [(hstab αM hαM_S (N3 + k + 1) (by omega)).1]; exact hαM_eq
        rw [rauzyVeechPermIter_succ, rauzyVeechStep_of_typeOne h1, PermPair.swap_top,
          rvZeroPerm_bot_apply, PermPair.swap_bot, topRightLabel_swap,
          coe_rvCycle_of_gt_of_lt (by omega) (by omega)] at hαM_next
        omega
    intro k
    refine ⟨?_, ?_, (hwin_bds k).1, (hwin_bds k).2⟩
    · induction k with
      | zero => intro z _; rfl
      | succ k ih =>
        intro z hz
        rw [← add_assoc, rauzyVeechPermIter_succ]
        rcases lt_or_gt_of_ne (hinf.2 (N3 + k)) with h1 | h0
        · rw [rauzyVeechStep_of_typeOne h1, PermPair.swap_top, rvZeroPerm_bot_apply,
            PermPair.swap_bot, topRightLabel_swap]
          have hMle := (hwin_bds k).2 h1
          have hz_le : ((rauzyVeechPermIter (N3 + k) π ℓ).top z : ℕ) ≤ M := by
            rw [ih z hz]; exact (Finset.mem_filter.mp hz).2
          exact Fin.ext (by rw [coe_rvCycle_of_le (le_trans hz_le hMle), ih z hz])
        · rw [rauzyVeechStep_of_typeZero h0]; exact ih z hz
    · induction k with
      | zero => intro z _; rfl
      | succ k ih =>
        intro z hz
        rw [← add_assoc, rauzyVeechPermIter_succ]
        rcases lt_or_gt_of_ne (hinf.2 (N3 + k)) with h1 | h0
        · rw [rauzyVeechStep_of_typeOne h1]; exact ih z hz
        · rw [rauzyVeechStep_of_typeZero h0, rvZeroPerm_bot_apply]
          have hNle := (hwin_bds k).1 h0
          have hz_le : ((rauzyVeechPermIter (N3 + k) π ℓ).bot z : ℕ) ≤ N := by
            rw [ih z hz]; exact (Finset.mem_filter.mp hz).2
          exact Fin.ext (by rw [coe_rvCycle_of_le (le_trans hz_le hNle), ih z hz])
  -- Irreducibility forces `Pt ≠ Pb`.
  have hPt_ne_Pb : Pt ≠ Pb := by
    intro heq
    have hcard_Pt : Pt.card = M + 1 := by
      have hbij : Pt.card = (Finset.range (M + 1)).card :=
        Finset.card_bij (fun z _ ↦ (πs.top z : ℕ))
          (fun z hz ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hz).2))
          (fun z₁ _ z₂ _ h ↦ πs.top.injective (Fin.ext h))
          (fun i hi ↦ ⟨πs.top.symm ⟨i, by have := Finset.mem_range.mp hi; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp only [Equiv.apply_symm_apply]; have := Finset.mem_range.mp hi; omega⟩,
            by simp⟩)
      rw [hbij, Finset.card_range]
    have hcard_Pb : Pb.card = N + 1 := by
      have hbij : Pb.card = (Finset.range (N + 1)).card :=
        Finset.card_bij (fun z _ ↦ (πs.bot z : ℕ))
          (fun z hz ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hz).2))
          (fun z₁ _ z₂ _ h ↦ πs.bot.injective (Fin.ext h))
          (fun i hi ↦ ⟨πs.bot.symm ⟨i, by have := Finset.mem_range.mp hi; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simp only [Equiv.apply_symm_apply]; have := Finset.mem_range.mp hi; omega⟩,
            by simp⟩)
      rw [hbij, Finset.card_range]
    have hcard_eq : Pt.card = Pb.card := congrArg Finset.card heq
    have hMN : N = M := by omega
    have hset :
        {α : 𝒜 | (πs.top α : ℕ) < M + 1} = {α : 𝒜 | (πs.bot α : ℕ) < M + 1} := by
      ext α
      have hiff : α ∈ Pt ↔ α ∈ Pb := by rw [heq]
      simp only [Pt, Pb, Finset.mem_filter, Finset.mem_univ, true_and, hMN] at hiff
      simp only [Set.mem_ofPred_eq, Nat.lt_succ_iff]
      exact hiff
    exact (isIrreduciblePermPair_iff.mp hπs) (M + 1) (by omega) (by omega) hset
  -- Either `Pt \ Pb` or `Pb \ Pt` is nonempty; any witness never wins after `N3`, contradiction!
  have hdiff : (∃ z ∈ Pt, z ∉ Pb) ∨ (∃ z ∈ Pb, z ∉ Pt) := by
    by_contra hnone; push Not at hnone
    exact hPt_ne_Pb (Finset.ext fun z ↦ ⟨fun h ↦ hnone.1 z h, fun h ↦ hnone.2 z h⟩)
  rcases hdiff with ⟨z, hzPt, hzPb⟩ | ⟨z, hzPb, hzPt⟩
  · have hzNotS : z ∉ S := fun hzS ↦ hzPb (hS_sub_Pb hzS)
    have hz_lt : (πs.top z : ℕ) < M := by
      have hle : (πs.top z : ℕ) ≤ M := (Finset.mem_filter.mp hzPt).2
      have hne : z ≠ αM := fun h ↦ hzNotS (h ▸ hαM_S)
      have hne_val : (πs.top z : ℕ) ≠ M := fun h ↦
        hne (πs.top.injective (Fin.ext (by
          have hM : (πs.top αM : ℕ) = M := hαM_eq
          omega)))
      omega
    have hconst :
        ∀ k : ℕ, rauzyVeechLenIter (N3 + k) π ℓ z = rauzyVeechLenIter N3 π ℓ z := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← add_assoc, rauzyVeechLenIter_succ]
        have hfz := hfreeze k
        have hz_top : ((rauzyVeechPermIter (N3 + k) π ℓ).top z : ℕ) = (πs.top z : ℕ) := by
          rw [hfz.1 z hzPt]
        rcases lt_or_gt_of_ne (hinf.2 (N3 + k)) with h1 | h0
        · rw [rauzyVeechStep_of_typeOne h1]
          dsimp only
          have hne_w : z ≠ botRightLabel (rauzyVeechPermIter (N3 + k) π ℓ) := fun h ↦ by
            have := hfz.2.2.2 h1; rw [← h] at this; omega
          rw [rvZeroLen_of_ne _ _ (by simpa using hne_w), ih]
        · rw [rauzyVeechStep_of_typeZero h0]
          dsimp only
          have hne_w : z ≠ topRightLabel (rauzyVeechPermIter (N3 + k) π ℓ) := fun h ↦ by
            have htop := coe_top_topRightLabel (rauzyVeechPermIter (N3 + k) π ℓ)
            rw [← h] at htop; omega
          rw [rvZeroLen_of_ne _ _ hne_w, ih]
    have hLz : L z = rauzyVeechLenIter N3 π ℓ z := by
      have hshift : Tendsto (fun k ↦ rauzyVeechLenIter (N3 + k) π ℓ z) atTop (𝓝 (L z)) :=
        (hL_lim z).comp ((tendsto_add_atTop_nat N3).congr fun k ↦ Nat.add_comm k N3)
      have hshift' : Tendsto (fun _ : ℕ ↦ rauzyVeechLenIter N3 π ℓ z) atTop (𝓝 (L z)) :=
        hshift.congr hconst
      exact tendsto_nhds_unique hshift' tendsto_const_nhds
    have hzS : z ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hLz]; exact hinf.isPosLengthVec hπ hm N3 z⟩
    exact hzNotS hzS
  · have hzNotS : z ∉ S := fun hzS ↦ hzPt (hS_sub_Pt hzS)
    have hz_lt : (πs.bot z : ℕ) < N := by
      have hle : (πs.bot z : ℕ) ≤ N := (Finset.mem_filter.mp hzPb).2
      have hne : z ≠ αN := fun h ↦ hzNotS (h ▸ hαN_S)
      have hne_val : (πs.bot z : ℕ) ≠ N := fun h ↦
        hne (πs.bot.injective (Fin.ext (by
          have hN : (πs.bot αN : ℕ) = N := hαN_eq
          omega)))
      omega
    have hconst :
        ∀ k : ℕ, rauzyVeechLenIter (N3 + k) π ℓ z = rauzyVeechLenIter N3 π ℓ z := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [← add_assoc, rauzyVeechLenIter_succ]
        have hfz := hfreeze k
        have hz_bot : ((rauzyVeechPermIter (N3 + k) π ℓ).bot z : ℕ) = (πs.bot z : ℕ) := by
          rw [hfz.2.1 z hzPb]
        rcases lt_or_gt_of_ne (hinf.2 (N3 + k)) with h1 | h0
        · rw [rauzyVeechStep_of_typeOne h1]
          dsimp only
          have hne_w : z ≠ botRightLabel (rauzyVeechPermIter (N3 + k) π ℓ) := fun h ↦ by
            have hbot := coe_bot_botRightLabel (rauzyVeechPermIter (N3 + k) π ℓ)
            rw [← h] at hbot; omega
          rw [rvZeroLen_of_ne _ _ (by simpa using hne_w), ih]
        · rw [rauzyVeechStep_of_typeZero h0]
          dsimp only
          have hne_w : z ≠ topRightLabel (rauzyVeechPermIter (N3 + k) π ℓ) := fun h ↦ by
            have := hfz.2.2.1 h0; rw [← h] at this; omega
          rw [rvZeroLen_of_ne _ _ hne_w, ih]
    have hLz : L z = rauzyVeechLenIter N3 π ℓ z := by
      have hshift : Tendsto (fun k ↦ rauzyVeechLenIter (N3 + k) π ℓ z) atTop (𝓝 (L z)) :=
        (hL_lim z).comp ((tendsto_add_atTop_nat N3).congr fun k ↦ Nat.add_comm k N3)
      have hshift' : Tendsto (fun _ : ℕ ↦ rauzyVeechLenIter N3 π ℓ z) atTop (𝓝 (L z)) :=
        hshift.congr hconst
      exact tendsto_nhds_unique hshift' tendsto_const_nhds
    have hzS : z ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [hLz]; exact hinf.isPosLengthVec hπ hm N3 z⟩
    exact hzNotS hzS

end DeterministicContraction

section ConeMeasureExtras

variable {𝒜 : Type*} [Fintype 𝒜]

/-- Mutual absolute continuity between `volume.restrict {x | IsPosLengthVec x}` and
`rvConeMeasure 𝒜`. -/
lemma volume_restrict_posLengthSet_ac_rvConeMeasure :
    (volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}) ≪ rvConeMeasure 𝒜 := by
  intro s hs
  have hm : MeasurableSet (toMeasurable (rvConeMeasure 𝒜) s) :=
    measurableSet_toMeasurable _ _
  have h0 : rvConeMeasure 𝒜 (toMeasurable (rvConeMeasure 𝒜) s) = 0 := by
    rw [measure_toMeasurable]; exact hs
  rw [rvConeMeasure_eq_zero_iff hm] at h0
  exact measure_mono_null (subset_toMeasurable _ _) h0

lemma rvConeMeasure_ac_volume_restrict_posLengthSet :
    rvConeMeasure 𝒜 ≪ (volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}) := by
  intro s hs
  let μ := volume.restrict {x : 𝒜 → ℝ | IsPosLengthVec x}
  have hm : MeasurableSet (toMeasurable μ s) := measurableSet_toMeasurable _ _
  have h0 : μ (toMeasurable μ s) = 0 := by rw [measure_toMeasurable]; exact hs
  rw [← rvConeMeasure_eq_zero_iff hm] at h0
  exact measure_mono_null (subset_toMeasurable _ _) h0

/-- Finite set of all boolean words of length `n`. -/
def boolWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (boolWords n).biUnion fun w ↦ {w ++ [false], w ++ [true]}

@[simp] lemma mem_boolWords {n : ℕ} {w : List Bool} : w ∈ boolWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [boolWords]
  | succ n ih =>
    simp only [boolWords, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, ih]
    constructor
    · rintro ⟨u, hu, rfl | rfl⟩ <;> simp [hu]
    · intro hlen
      induction w using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton u b _ =>
        have hu : u.length = n := by simp at hlen; omega
        exact ⟨u, hu, by cases b <;> simp⟩

lemma sum_boolWords_succ (f : List Bool → ℝ) (n : ℕ) :
    ∑ w ∈ boolWords (n + 1), f w =
      ∑ w ∈ boolWords n, (f (w ++ [false]) + f (w ++ [true])) := by
  rw [boolWords, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_pair]
    intro h
    have := List.append_cancel_left h
    simp at this
  · intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxu hxv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxu hxv
    rcases hxu with rfl | rfl <;> rcases hxv with h | h <;>
      exact huv (List.append_inj_left' h rfl)

lemma sum_boolWords_rvCylWeight [Nonempty 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) (n : ℕ) :
    ∑ w ∈ boolWords n, rvCylWeight π (γ ++ w) = rvCylWeight π γ := by
  induction n with
  | zero => simp [boolWords]
  | succ n ih =>
    rw [sum_boolWords_succ]
    simp_rw [← List.append_assoc, rvCylWeight_split hπ hm]
    exact ih

/-- Every column sum `fvColSum π (γ ++ w) β` is monotone along extensions `w`. -/
lemma rvColSum_le_append [Nonempty 𝒜] {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ w : List Bool) (β : 𝒜) :
    fvColSum π γ β ≤ fvColSum π (γ ++ w) β := by
  classical
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w t ih =>
    rw [← List.append_assoc, rvColSum_append_step hπ hm (γ ++ w) t β]
    split_ifs <;> omega

end ConeMeasureExtras

end Dynamics
