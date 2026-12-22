module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyVolume

/-!
# Exponential Return-Time Tails and Log-Integrability of the Induced Rauzy–Veech Cocycle

Given an irreducible permutation pair `π` (`2 ≤ |𝒜|`) and an unbordered word `γ₀`, this file
proves exponential decay of the column-sum tail `fvMaxCS π (rvInducedWord π γ₀ x)` under the
normalized reference measure `rvRefMeasure π γ₀` on `Δ₀ = rvSimplexCyl π γ₀`, using a finite
prefix-free stopping frontier driven by `exists_uniform_hit_family`.

As immediate corollaries, we obtain `rvRefMeasure π γ₀`-integrability of:
- `x ↦ Real.log (fvMaxCS π (rvInducedWord π γ₀ x))`,
- the induced Teichmüller roof function `rvInducedRoof π γ₀`,
- entrywise and operator-norm logarithmic bounds on `rvPathMatReal (rvInducedWord π γ₀ x) π`
  and its inverse `rvPathMatRealInv (rvInducedWord π γ₀ x) π`.
-/

@[expose] public section

open Filter MeasureTheory Topology
open scoped Matrix

namespace Dynamics

section ColumnSumBounds

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Maximum column sum `max_β fvColSum π γ β` of the Rauzy–Veech path matrix
`fvPathMat γ π`. -/
noncomputable def fvMaxCS (π : PermPair 𝒜) (γ : List Bool) : ℕ :=
  Finset.univ.sup (fvColSum π γ)

lemma fvMaxCS_def (π : PermPair 𝒜) (γ : List Bool) :
    fvMaxCS π γ = Finset.univ.sup (fvColSum π γ) := rfl

lemma fvColSum_le_fvMaxCS (π : PermPair 𝒜) (γ : List Bool) (β : 𝒜) :
    fvColSum π γ β ≤ fvMaxCS π γ :=
  Finset.le_sup (f := fvColSum π γ) (Finset.mem_univ β)

@[simp] lemma rvMaxColSum_nil (π : PermPair 𝒜) :
    fvMaxCS π [] = 1 := by
  classical
  have hcol : ∀ β : 𝒜, fvColSum π [] β = 1 := fun β ↦ by
    have hc := rvColSum_cast π [] β
    rw [fvPathMat_nil] at hc
    suffices (fvColSum π [] β : ℤ) = 1 by exact_mod_cast this
    simpa [Matrix.one_apply, eq_comm] using hc
  apply le_antisymm
  · exact Finset.sup_le fun β _ ↦ (hcol β).le
  · obtain ⟨β₀⟩ := ‹Nonempty 𝒜›
    exact (hcol β₀).symm.le.trans (fvColSum_le_fvMaxCS π [] β₀)

lemma rvMaxColSum_pos {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    0 < fvMaxCS π γ := by
  obtain ⟨β₀⟩ := ‹Nonempty 𝒜›
  exact lt_of_lt_of_le (rvColSum_pos hπ hm γ β₀) (fvColSum_le_fvMaxCS π γ β₀)

lemma rvMaxColSum_le_append {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ w : List Bool) :
    fvMaxCS π γ ≤ fvMaxCS π (γ ++ w) :=
  Finset.sup_le fun β _ ↦
    (rvColSum_le_append hπ hm γ w β).trans (fvColSum_le_fvMaxCS π (γ ++ w) β)

lemma rvMaxColSum_le_of_prefix {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {u v : List Bool} (hpre : u <+: v) :
    fvMaxCS π u ≤ fvMaxCS π v := by
  obtain ⟨w, rfl⟩ := hpre
  exact rvMaxColSum_le_append hπ hm u w

lemma rvMaxColSum_append_step_le {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) (t : Bool) :
    fvMaxCS π (γ ++ [t]) ≤ 2 * fvMaxCS π γ := by
  classical
  refine Finset.sup_le fun β _ ↦ ?_
  rw [rvColSum_append_step hπ hm γ t β]
  split_ifs
  · have h1 := fvColSum_le_fvMaxCS π γ β
    have h2 := fvColSum_le_fvMaxCS π γ (fvStepWinner t (fvPathPerm γ π))
    omega
  · have h1 := fvColSum_le_fvMaxCS π γ β
    omega

lemma length_add_card_le_sum_rvColSum {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    γ.length + Fintype.card 𝒜 ≤ ∑ β : 𝒜, fvColSum π γ β := by
  classical
  induction γ using List.reverseRecOn with
  | nil =>
    have hcol : ∀ β : 𝒜, fvColSum π [] β = 1 := fun β ↦ by
      have hc := rvColSum_cast π [] β
      rw [fvPathMat_nil] at hc
      suffices (fvColSum π [] β : ℤ) = 1 by exact_mod_cast this
      simpa [Matrix.one_apply, eq_comm] using hc
    simp [hcol]
  | append_singleton γ t ih =>
    set l := fvStepLoser t (fvPathPerm γ π)
    set w := fvStepWinner t (fvPathPerm γ π)
    have hsum : ∑ β : 𝒜, fvColSum π (γ ++ [t]) β =
        (∑ β : 𝒜, fvColSum π γ β) + fvColSum π γ w := by
      have hterm : ∀ β : 𝒜, fvColSum π (γ ++ [t]) β =
          fvColSum π γ β + if β = l then fvColSum π γ w else 0 := fun β ↦ by
        rw [rvColSum_append_step hπ hm γ t β]
        dsimp only [l, w]
        split_ifs <;> omega
      simp [hterm, Finset.sum_add_distrib]
    have hw_pos : 1 ≤ fvColSum π γ w := rvColSum_pos hπ hm γ w
    rw [hsum, List.length_append, List.length_singleton]
    omega

lemma length_le_card_mul_rvMaxColSum {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    γ.length ≤ Fintype.card 𝒜 * fvMaxCS π γ := by
  have h1 := length_add_card_le_sum_rvColSum hπ hm γ
  have h2 : ∑ β : 𝒜, fvColSum π γ β ≤ Fintype.card 𝒜 * fvMaxCS π γ := by
    calc ∑ β : 𝒜, fvColSum π γ β
        ≤ ∑ _β : 𝒜, fvMaxCS π γ :=
          Finset.sum_le_sum fun β _ ↦ fvColSum_le_fvMaxCS π γ β
      _ = Fintype.card 𝒜 * fvMaxCS π γ := by simp
  omega

lemma rvPathMatReal_le_rvMaxColSum (π : PermPair 𝒜) (γ : List Bool) (i j : 𝒜) :
    rvPathMatReal γ π i j ≤ (fvMaxCS π γ : ℝ) := by
  have hcol : ∑ α : 𝒜, rvPathMatReal γ π α j = (fvColSum π γ j : ℝ) := by
    have hc := rvColSum_cast π γ j
    have hcR : (fvColSum π γ j : ℝ) = ∑ α : 𝒜, ((fvPathMat γ π α j : ℤ) : ℝ) := by
      exact_mod_cast hc
    rw [hcR]
    rfl
  calc rvPathMatReal γ π i j
      ≤ ∑ α : 𝒜, rvPathMatReal γ π α j :=
        Finset.single_le_sum
          (fun α _ ↦ rvPathMatReal_entry_nonneg γ π α j) (Finset.mem_univ i)
    _ = (fvColSum π γ j : ℝ) := hcol
    _ ≤ (fvMaxCS π γ : ℝ) := Nat.cast_le.mpr (fvColSum_le_fvMaxCS π γ j)

lemma ietTotalLength_mulVec_rvPathMatReal (π : PermPair 𝒜) (γ : List Bool) (y : 𝒜 → ℝ) :
    ietTotalLength (rvPathMatReal γ π *ᵥ y) = ∑ j : 𝒜, (fvColSum π γ j : ℝ) * y j := by
  rw [ietTotalLength_apply]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  have hc := rvColSum_cast π γ j
  have hcR : (fvColSum π γ j : ℝ) = ∑ α : 𝒜, ((fvPathMat γ π α j : ℤ) : ℝ) := by
    exact_mod_cast hc
  rw [hcR]
  rfl

lemma one_le_ietTotalLength_mulVec_rvPathMatReal {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool)
    {y : 𝒜 → ℝ} (hy : y ∈ rvSimplex 𝒜) :
    1 ≤ ietTotalLength (rvPathMatReal γ π *ᵥ y) := by
  rw [ietTotalLength_mulVec_rvPathMatReal]
  calc (1 : ℝ) = ietTotalLength y := hy.2.symm
    _ = ∑ j : 𝒜, 1 * y j := by simp [ietTotalLength_apply]
    _ ≤ ∑ j : 𝒜, (fvColSum π γ j : ℝ) * y j :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
        (Nat.one_le_cast.mpr (rvColSum_pos hπ hm γ j)) (hy.1 j).le

lemma ietTotalLength_mulVec_rvPathMatReal_le (π : PermPair 𝒜) (γ : List Bool)
    {y : 𝒜 → ℝ} (hy : y ∈ rvSimplex 𝒜) :
    ietTotalLength (rvPathMatReal γ π *ᵥ y) ≤ (fvMaxCS π γ : ℝ) := by
  rw [ietTotalLength_mulVec_rvPathMatReal]
  calc ∑ j : 𝒜, (fvColSum π γ j : ℝ) * y j
      ≤ ∑ j : 𝒜, (fvMaxCS π γ : ℝ) * y j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (fvColSum_le_fvMaxCS π γ j)) (hy.1 j).le
    _ = (fvMaxCS π γ : ℝ) * ietTotalLength y := by
        rw [← Finset.mul_sum, ietTotalLength_apply]
    _ = (fvMaxCS π γ : ℝ) := by rw [hy.2, mul_one]

lemma abs_rvPathMatRealInv_le {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) (i j : 𝒜) :
    |rvPathMatRealInv γ π i j| ≤
      ((Fintype.card 𝒜).factorial : ℝ) * (fvMaxCS π γ : ℝ) ^ Fintype.card 𝒜 := by
  classical
  rw [rvPathMatRealInv_eq]
  have hdet : (rvPathMatReal γ π).det = 1 := det_rvPathMatReal hπ hm γ
  have hinv : (rvPathMatReal γ π)⁻¹ = (rvPathMatReal γ π).adjugate := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  rw [hinv, Matrix.adjugate_apply, Matrix.det_apply]
  set M : Matrix 𝒜 𝒜 ℝ := (rvPathMatReal γ π).updateRow j (Pi.single i 1)
  have hQ_ge : (1 : ℝ) ≤ (fvMaxCS π γ : ℝ) :=
    Nat.one_le_cast.mpr (rvMaxColSum_pos hπ hm γ)
  have hM_le : ∀ a b : 𝒜, |M a b| ≤ (fvMaxCS π γ : ℝ) := by
    intro a b
    dsimp only [M]
    rw [Matrix.updateRow_apply]
    split_ifs with ha
    · by_cases hb : b = i
      · subst hb; simp [Pi.single_eq_same, hQ_ge]
      · simp [Pi.single_eq_of_ne hb, le_trans zero_le_one hQ_ge]
    · rw [abs_of_nonneg (rvPathMatReal_entry_nonneg γ π a b)]
      exact rvPathMatReal_le_rvMaxColSum π γ a b
  calc |∑ σ : Equiv.Perm 𝒜, Equiv.Perm.sign σ • ∏ k : 𝒜, M (σ k) k|
      ≤ ∑ σ : Equiv.Perm 𝒜, |Equiv.Perm.sign σ • ∏ k : 𝒜, M (σ k) k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm 𝒜, ∏ k : 𝒜, |M (σ k) k| := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul, ← Finset.abs_prod]
        have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hs, one_mul]
    _ ≤ ∑ _σ : Equiv.Perm 𝒜, ∏ _k : 𝒜, (fvMaxCS π γ : ℝ) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        gcongr with k _
        exact hM_le (σ k) k
    _ = ((Fintype.card 𝒜).factorial : ℝ) * (fvMaxCS π γ : ℝ) ^ Fintype.card 𝒜 := by
        simp [Fintype.card_perm]

end ColumnSumBounds

section ExponentialTail

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Any finite prefix-free family `S` of extensions of a word `w` has total cylinder weight
at most `rvCylWeight π w`. -/
lemma sum_rvCylWeight_le_of_prefixFree {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (w : List Bool) (S : Finset (List Bool))
    (hpf : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ → ¬ u₁ <+: u₂)
    (hpre : ∀ u ∈ S, w <+: u) :
    ∑ u ∈ S, rvCylWeight π u ≤ rvCylWeight π w := by
  classical
  let L : ℕ := max w.length (S.sup List.length)
  have hwL : w.length ≤ L := le_max_left _ _
  have huL : ∀ u ∈ S, u.length ≤ L := fun u hu ↦
    le_trans (Finset.le_sup hu) (le_max_right _ _)
  have hu_eq : ∀ u ∈ S, w ++ u.drop w.length = u := fun u hu ↦ by
    obtain ⟨v, hv⟩ := hpre u hu
    have hdrop : u.drop w.length = v := by rw [← hv, List.drop_left]
    rw [hdrop, hv]
  let E : Finset (List Bool) :=
    S.biUnion fun u ↦ (boolWords (L - u.length)).image fun r ↦ u.drop w.length ++ r
  have hE_sub : E ⊆ boolWords (L - w.length) := by
    intro z hz
    simp only [E, Finset.mem_biUnion, Finset.mem_image, mem_boolWords] at hz
    obtain ⟨u, hu, r, hr, rfl⟩ := hz
    have hw_le_u : w.length ≤ u.length := (hpre u hu).length_le
    have hu_le_L : u.length ≤ L := huL u hu
    rw [mem_boolWords, List.length_append, List.length_drop, hr]
    omega
  have hdisj : Set.PairwiseDisjoint (S : Set (List Bool))
      (fun u ↦ (boolWords (L - u.length)).image fun r ↦ u.drop w.length ++ r) := by
    intro u₁ hu₁ u₂ hu₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_image] at hz₁ hz₂
    obtain ⟨r₁, _, rfl⟩ := hz₁
    obtain ⟨r₂, _, heq⟩ := hz₂
    have heq' : u₁ ++ r₁ = u₂ ++ r₂ := by
      have h := congrArg (w ++ ·) heq.symm
      simpa only [← List.append_assoc, hu_eq u₁ hu₁, hu_eq u₂ hu₂] using h
    rcases le_total u₁.length u₂.length with hle | hle
    · apply hpf u₁ hu₁ u₂ hu₂ hne
      have htake := congrArg (List.take u₁.length) heq'
      rw [List.take_left, List.take_append_of_le_length hle] at htake
      have h1 := List.take_append_drop u₁.length u₂
      rw [← htake] at h1
      exact ⟨u₂.drop u₁.length, h1⟩
    · apply hpf u₂ hu₂ u₁ hu₁ hne.symm
      have htake := congrArg (List.take u₂.length) heq'
      rw [List.take_append_of_le_length hle, List.take_left] at htake
      have h1 := List.take_append_drop u₂.length u₁
      rw [htake] at h1
      exact ⟨u₁.drop u₂.length, h1⟩
  have hsum_eq : ∑ u ∈ S, rvCylWeight π u = ∑ v ∈ E, rvCylWeight π (w ++ v) := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ List.append_cancel_left h)]
    have hrew : ∀ r, rvCylWeight π (w ++ (u.drop w.length ++ r)) = rvCylWeight π (u ++ r) :=
      fun r ↦ by rw [← List.append_assoc, hu_eq u hu]
    simp_rw [hrew]
    exact (sum_boolWords_rvCylWeight hπ hm u (L - u.length)).symm
  rw [hsum_eq]
  calc ∑ v ∈ E, rvCylWeight π (w ++ v)
      ≤ ∑ v ∈ boolWords (L - w.length), rvCylWeight π (w ++ v) :=
        Finset.sum_le_sum_of_subset_of_nonneg hE_sub fun _ _ _ ↦ (rvCylWeight_pos hπ hm _).le
    _ = rvCylWeight π w := sum_boolWords_rvCylWeight hπ hm w (L - w.length)

/-- Predicate stating that word `w` has already completed a return to `(π, γ₀)` at some
positive time `k ≥ 1`. -/
def HasReturned (π : PermPair 𝒜) (γ₀ w : List Bool) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ k + γ₀.length ≤ w.length ∧
    fvPathPerm (w.take k) π = π ∧ (w.drop k).take γ₀.length = γ₀

lemma hasReturned_append {π : PermPair 𝒜} {γ₀ w : List Bool}
    (h : HasReturned π γ₀ w) (v : List Bool) :
    HasReturned π γ₀ (w ++ v) := by
  obtain ⟨k, hk1, hklen, hperm, hdrop⟩ := h
  refine ⟨k, hk1, by simp; omega, ?_, ?_⟩
  · rwa [List.take_append_of_le_length (by omega)]
  · rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]
    exact hdrop

lemma not_hasReturned_of_prefix_firstReturn {π : PermPair 𝒜} {γ₀ η w : List Bool}
    (hγ₀_ne : γ₀ ≠ []) (hη : IsFirstReturnWord π γ₀ η) (hpre : w <+: η) :
    ¬ HasReturned π γ₀ w := by
  rintro ⟨k, hk1, hklen, hperm, hdrop⟩
  obtain ⟨v, rfl⟩ := hpre
  have hγ₀_pos : 1 ≤ γ₀.length := List.length_pos_of_ne_nil hγ₀_ne
  have hklt : k < (w ++ v).length := by simp; omega
  apply hη.2.2 k hk1 hklt
  refine ⟨?_, ?_⟩
  · rwa [List.take_append_of_le_length (by omega)]
  · rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]
    exact hdrop

/-- **Exponential Return-Time Column-Sum Tail**: for any irreducible `π` (`2 ≤ |𝒜|`) and any
unbordered word `γ₀`, there exist `p₀ ∈ (0, 1]` and an integer factor `C ≥ 2` such that for
every `m : ℕ`, the normalized reference measure of
`{x | C^m * fvMaxCS π γ₀ < fvMaxCS π (η x)}` decays geometrically as `(1 - p₀)^m`. -/
theorem exists_exponential_tail_rvMaxColSum {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {γ₀ : List Bool} (hunb : IsUnbordered γ₀) :
    ∃ (p₀ : ℝ) (C : ℕ), 0 < p₀ ∧ p₀ ≤ 1 ∧ 2 ≤ C ∧
      ∀ m : ℕ,
        rvRefMeasure π γ₀
          {x | C ^ m * fvMaxCS π γ₀ < fvMaxCS π (rvInducedWord π γ₀ x)} ≤
          ENNReal.ofReal ((1 - p₀) ^ m) := by
  classical
  have hγ₀_ne : γ₀ ≠ [] := hunb.1
  obtain ⟨p₀, R₀, hp₀_pos, hp₀_le, hR₀_ge, hHit⟩ :=
    exists_uniform_hit_family hπ hm γ₀
  let Rnat : ℕ := Nat.ceil R₀
  have hRnat_ge : 1 ≤ Rnat := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hR₀_le : R₀ ≤ (Rnat : ℝ) := Nat.le_ceil R₀
  let C : ℕ := 2 * Rnat
  have hC_ge : 2 ≤ C := by omega
  let Q₀ : ℕ := fvMaxCS π γ₀
  let Tseq : ℕ → ℕ := fun m ↦ C ^ m * Q₀
  have hTseq_zero : Tseq 0 = Q₀ := by simp [Tseq]
  have hTseq_succ : ∀ m, Tseq (m + 1) = C * Tseq m := fun m ↦ by
    dsimp only [Tseq]; rw [pow_succ']; ring
  have hTseq_mono : ∀ m, Tseq m ≤ Tseq (m + 1) := fun m ↦ by
    rw [hTseq_succ]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hQ₀_le_T : ∀ m, Q₀ ≤ Tseq m := fun m ↦ by
    induction m with
    | zero => simp [Tseq]
    | succ m ih => exact ih.trans (hTseq_mono m)
  -- Minimal unreturned extension of `γ₀` exceeding threshold `N`.
  let StopAt : ℕ → List Bool → Prop := fun N w ↦
    γ₀ <+: w ∧ ¬ HasReturned π γ₀ w ∧ N < fvMaxCS π w ∧
      ∀ k : ℕ, γ₀.length ≤ k → k < w.length → fvMaxCS π (w.take k) ≤ N
  have hStopAt_bound : ∀ N w, Q₀ ≤ N → StopAt N w →
      fvMaxCS π w ≤ 2 * N ∧ w.length ≤ Fintype.card 𝒜 * (2 * N) := by
    intro N w hQN ⟨hpre, _, hgt, hmin⟩
    have hlt_len : γ₀.length < w.length := by
      have hle := hpre.length_le
      rcases hle.eq_or_lt with heq | hlt
      · have hw_eq : w = γ₀ := by
          obtain ⟨v, rfl⟩ := hpre
          have hv : v = [] :=
            List.eq_nil_of_length_eq_zero (by rw [List.length_append] at heq; omega)
          simp [hv]
        rw [hw_eq] at hgt
        exact (not_lt_of_ge hQN hgt).elim
      · exact hlt
    have hw_ne : w ≠ [] := by intro h; rw [h] at hlt_len; simp at hlt_len
    have hsnoc : w = w.take (w.length - 1) ++ [w[w.length - 1]'(by omega)] := by
      have h1 := List.take_append_drop (w.length - 1) w
      have hdrop : w.drop (w.length - 1) = [w[w.length - 1]'(by omega)] := by
        refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
        have hi0 : i = 0 := by simp at hi₂; omega
        subst hi0
        simp
      rw [hdrop] at h1
      exact h1.symm
    have hprev_le : fvMaxCS π (w.take (w.length - 1)) ≤ N :=
      hmin (w.length - 1) (by omega) (by omega)
    have hmax_le : fvMaxCS π w ≤ 2 * N := by
      conv_lhs => rw [hsnoc]
      exact (rvMaxColSum_append_step_le hπ hm _ _).trans (by omega)
    exact ⟨hmax_le,
      (length_le_card_mul_rvMaxColSum hπ hm w).trans (Nat.mul_le_mul_left _ hmax_le)⟩
  let Frontier : ℕ → Finset (List Bool) := fun m ↦
    if m = 0 then {γ₀}
    else
      ((Finset.range (Fintype.card 𝒜 * (2 * Tseq m) + 1)).biUnion boolWords).filter
        (StopAt (Tseq m))
  have hmem_Frontier : ∀ m w, m ≠ 0 → (w ∈ Frontier m ↔ StopAt (Tseq m) w) := by
    intro m w hm0
    simp only [Frontier, hm0, ↓reduceIte, Finset.mem_filter, Finset.mem_biUnion,
      Finset.mem_range, mem_boolWords, and_iff_right_iff_imp]
    intro hst
    refine ⟨w.length, ?_, rfl⟩
    have hb := (hStopAt_bound (Tseq m) w (hQ₀_le_T m) hst).2
    omega
  have hFrontier_max : ∀ m w, w ∈ Frontier m → fvMaxCS π w ≤ 2 * Tseq m := by
    intro m w hw
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Frontier, ↓reduceIte, Finset.mem_singleton] at hw
      subst hw; simp only [Tseq, Q₀, pow_zero, one_mul]; omega
    · exact (hStopAt_bound (Tseq m) w (hQ₀_le_T m) ((hmem_Frontier m w hm0).mp hw)).1
  have hFrontier_pf : ∀ m, ∀ w₁ ∈ Frontier m, ∀ w₂ ∈ Frontier m,
      w₁ ≠ w₂ → ¬ w₁ <+: w₂ := by
    intro m w₁ hw₁ w₂ hw₂ hne hpre
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Frontier, ↓reduceIte, Finset.mem_singleton] at hw₁ hw₂
      exact hne (hw₁.trans hw₂.symm)
    · have hs₁ := (hmem_Frontier m w₁ hm0).mp hw₁
      have hs₂ := (hmem_Frontier m w₂ hm0).mp hw₂
      have hlt : w₁.length < w₂.length := by
        rcases hpre.length_le.eq_or_lt with heq | hlt
        · obtain ⟨v, rfl⟩ := hpre
          have hv : v = [] :=
            List.eq_nil_of_length_eq_zero (by rw [List.length_append] at heq; omega)
          exact (hne (by simp [hv])).elim
        · exact hlt
      have htake : w₂.take w₁.length = w₁ := by
        obtain ⟨v, rfl⟩ := hpre; exact List.take_left
      have hle := hs₂.2.2.2 w₁.length hs₁.1.length_le hlt
      rw [htake] at hle
      exact not_lt_of_ge hle hs₁.2.2.1
  -- Existence of minimal stopping prefix for any unreturned extension exceeding `Tseq m`.
  have hex_stop_prefix : ∀ m ≥ 1, ∀ z : List Bool, γ₀ <+: z →
      ¬ HasReturned π γ₀ z → Tseq m < fvMaxCS π z →
      ∃ w ∈ Frontier m, w <+: z := by
    intro m hm1 z hpre hz_not hgt
    have hex : ∃ k : ℕ, γ₀.length ≤ k ∧ k ≤ z.length ∧
        Tseq m < fvMaxCS π (z.take k) :=
      ⟨z.length, hpre.length_le, le_rfl, by simpa using hgt⟩
    set k₀ := Nat.find hex
    have hk₀ : γ₀.length ≤ k₀ ∧ k₀ ≤ z.length ∧
        Tseq m < fvMaxCS π (z.take k₀) :=
      Nat.find_spec hex
    have hk₀_min : ∀ j < k₀, ¬ (γ₀.length ≤ j ∧ j ≤ z.length ∧
        Tseq m < fvMaxCS π (z.take j)) := fun j hj ↦ Nat.find_min hex hj
    refine ⟨z.take k₀, (hmem_Frontier m (z.take k₀) (by omega)).mpr ?_,
      List.take_prefix k₀ z⟩
    refine ⟨?_, ?_, hk₀.2.2, ?_⟩
    · obtain ⟨v, rfl⟩ := hpre
      refine ⟨v.take (k₀ - γ₀.length), ?_⟩
      rw [List.take_append, List.take_of_length_le hk₀.1]
    · intro hret
      apply hz_not
      have h1 := hasReturned_append hret (z.drop k₀)
      rwa [List.take_append_drop] at h1
    · intro j hj_ge hj_lt
      have hj_lt' : j < k₀ := by
        have hlen : (z.take k₀).length = k₀ := List.length_take_of_le hk₀.2.1
        omega
      by_contra hnot
      push Not at hnot
      rw [List.take_take, min_eq_left hj_lt'.le] at hnot
      exact hk₀_min j hj_lt' ⟨hj_ge, by omega, hnot⟩
  -- Inductive weight bound for `Frontier m`.
  have hFrontier_weight : ∀ m : ℕ,
      ∑ w ∈ Frontier m, rvCylWeight π w ≤ (1 - p₀) ^ m * rvCylWeight π γ₀ := by
    intro m
    induction m with
    | zero =>
      simp [Frontier]
    | succ m ih =>
      -- Partition `Frontier (m + 1)` by unique ancestor `w ∈ Frontier m`.
      have hanc : ∀ z ∈ Frontier (m + 1), ∃ w ∈ Frontier m, w <+: z := by
        intro z hz
        have hsz := (hmem_Frontier (m + 1) z (Nat.succ_ne_zero m)).mp hz
        by_cases hm0 : m = 0
        · subst hm0
          exact ⟨γ₀, by simp [Frontier], hsz.1⟩
        · exact hex_stop_prefix m (by omega) z hsz.1 hsz.2.1
            (lt_of_le_of_lt (hTseq_mono m) hsz.2.2.1)
      let Desc : List Bool → Finset (List Bool) := fun w ↦
        (Frontier (m + 1)).filter fun z ↦ w <+: z
      have hsub : Frontier (m + 1) ⊆ (Frontier m).biUnion Desc := by
        intro z hz
        obtain ⟨w, hw, hpre⟩ := hanc z hz
        exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨hz, hpre⟩⟩
      have hDesc_disj : Set.PairwiseDisjoint (Frontier m : Set (List Bool)) Desc := by
        intro w₁ hw₁ w₂ hw₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        have hp₁ : w₁ <+: z := (Finset.mem_filter.mp hz₁).2
        have hp₂ : w₂ <+: z := (Finset.mem_filter.mp hz₂).2
        rcases le_total w₁.length w₂.length with hle | hle
        · apply hFrontier_pf m w₁ hw₁ w₂ hw₂ hne
          obtain ⟨r₁, hr₁⟩ := hp₁
          obtain ⟨r₂, hr₂⟩ := hp₂
          have heq : w₁ ++ r₁ = w₂ ++ r₂ := hr₁.trans hr₂.symm
          have htake := congrArg (List.take w₁.length) heq
          rw [List.take_left, List.take_append_of_le_length hle] at htake
          have h1 := List.take_append_drop w₁.length w₂
          rw [← htake] at h1
          exact ⟨w₂.drop w₁.length, h1⟩
        · apply hFrontier_pf m w₂ hw₂ w₁ hw₁ hne.symm
          obtain ⟨r₁, hr₁⟩ := hp₁
          obtain ⟨r₂, hr₂⟩ := hp₂
          have heq : w₁ ++ r₁ = w₂ ++ r₂ := hr₁.trans hr₂.symm
          have htake := congrArg (List.take w₂.length) heq
          rw [List.take_append_of_le_length hle, List.take_left] at htake
          have h1 := List.take_append_drop w₂.length w₁
          rw [htake] at h1
          exact ⟨w₁.drop w₂.length, h1⟩
      have hDesc_le : ∀ w ∈ Frontier m,
          ∑ z ∈ Desc w, rvCylWeight π z ≤ (1 - p₀) * rvCylWeight π w := by
        intro w hw
        obtain ⟨H, hH_pf, hH_wt, hH_ret, hH_col⟩ := hHit w
        let HitExt : Finset (List Bool) := H.image fun u ↦ w ++ u
        have hHit_ret : ∀ v ∈ HitExt, HasReturned π γ₀ v := by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨σ, hσ1, rfl, hσperm⟩ := hH_ret u hu
          refine ⟨w.length + σ.length, by omega, by simp; omega, ?_, ?_⟩
          · rw [← List.append_assoc,
              List.take_left' (List.length_append (as := w) (bs := σ))]
            exact hσperm
          · rw [← List.append_assoc,
              List.drop_left' (List.length_append (as := w) (bs := σ)),
              List.take_length]
        have hHit_max : ∀ v ∈ HitExt, fvMaxCS π v ≤ Tseq (m + 1) := by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          refine Finset.sup_le fun δ _ ↦ ?_
          obtain ⟨α, hα⟩ := hH_col u hu δ
          have hR : (fvColSum π (w ++ u) δ : ℝ) ≤ (Tseq (m + 1) : ℝ) := by
            have h1 : (fvColSum π w α : ℝ) ≤ (2 * Tseq m : ℝ) := by
              exact_mod_cast (fvColSum_le_fvMaxCS π w α).trans (hFrontier_max m w hw)
            calc (fvColSum π (w ++ u) δ : ℝ)
                ≤ R₀ * (fvColSum π w α : ℝ) := hα
              _ ≤ (Rnat : ℝ) * (2 * Tseq m : ℝ) :=
                  mul_le_mul hR₀_le h1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              _ = (Tseq (m + 1) : ℝ) := by
                  rw [hTseq_succ]; dsimp only [C]; push_cast; ring
          exact_mod_cast hR
        have hdisj_DH : Disjoint (Desc w) HitExt := by
          rw [Finset.disjoint_left]
          intro z hzD hzH
          have hsz := (hmem_Frontier (m + 1) z (Nat.succ_ne_zero m)).mp (Finset.mem_filter.mp hzD).1
          exact hsz.2.1 (hHit_ret z hzH)
        have hU_pf : ∀ v₁ ∈ Desc w ∪ HitExt, ∀ v₂ ∈ Desc w ∪ HitExt,
            v₁ ≠ v₂ → ¬ v₁ <+: v₂ := by
          intro v₁ hv₁ v₂ hv₂ hne hpre
          rcases Finset.mem_union.mp hv₁ with h1 | h1 <;>
          rcases Finset.mem_union.mp hv₂ with h2 | h2
          · exact hFrontier_pf (m + 1) v₁ (Finset.mem_filter.mp h1).1
              v₂ (Finset.mem_filter.mp h2).1 hne hpre
          · have hs1 := (hmem_Frontier (m + 1) v₁ (Nat.succ_ne_zero m)).mp
              (Finset.mem_filter.mp h1).1
            have hle := (rvMaxColSum_le_of_prefix hπ hm hpre).trans (hHit_max v₂ h2)
            exact not_lt_of_ge hle hs1.2.2.1
          · have hs2 := (hmem_Frontier (m + 1) v₂ (Nat.succ_ne_zero m)).mp
              (Finset.mem_filter.mp h2).1
            obtain ⟨r, rfl⟩ := hpre
            exact hs2.2.1 (hasReturned_append (hHit_ret v₁ h1) r)
          · obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp h2
            have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (congrArg (w ++ ·) h)
            obtain ⟨r, hr⟩ := hpre
            have hr' : u₁ ++ r = u₂ := by simpa [List.append_assoc] using hr
            exact hH_pf u₁ hu₁ u₂ hu₂ hu_ne ⟨r, hr'⟩
        have hU_pre : ∀ v ∈ Desc w ∪ HitExt, w <+: v := by
          intro v hv
          rcases Finset.mem_union.mp hv with h | h
          · exact (Finset.mem_filter.mp h).2
          · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
            exact ⟨u, rfl⟩
        have hsum_U := sum_rvCylWeight_le_of_prefixFree hπ hm w (Desc w ∪ HitExt) hU_pf hU_pre
        rw [Finset.sum_union hdisj_DH] at hsum_U
        have hHit_sum : ∑ v ∈ HitExt, rvCylWeight π v = ∑ u ∈ H, rvCylWeight π (w ++ u) :=
          Finset.sum_image fun u₁ _ u₂ _ h ↦ List.append_cancel_left h
        rw [hHit_sum] at hsum_U
        linarith
      calc ∑ z ∈ Frontier (m + 1), rvCylWeight π z
          ≤ ∑ z ∈ (Frontier m).biUnion Desc, rvCylWeight π z :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (rvCylWeight_pos hπ hm _).le
        _ = ∑ w ∈ Frontier m, ∑ z ∈ Desc w, rvCylWeight π z :=
            Finset.sum_biUnion hDesc_disj
        _ ≤ ∑ w ∈ Frontier m, (1 - p₀) * rvCylWeight π w :=
            Finset.sum_le_sum fun w hw ↦ hDesc_le w hw
        _ = (1 - p₀) * ∑ w ∈ Frontier m, rvCylWeight π w := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 - p₀) * ((1 - p₀) ^ m * rvCylWeight π γ₀) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - p₀) ^ (m + 1) * rvCylWeight π γ₀ := by rw [pow_succ']; ring
  refine ⟨p₀, C, hp₀_pos, hp₀_le, hC_ge, fun m ↦ ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    have hprob : IsProbabilityMeasure (rvRefMeasure π γ₀) :=
      isProbabilityMeasure_rvRefMeasure hπ hm γ₀
    calc rvRefMeasure π γ₀ _
        ≤ rvRefMeasure π γ₀ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := hprob.measure_univ
      _ = ENNReal.ofReal ((1 - p₀) ^ 0) := by simp
  · -- For `m ≥ 1`, cover the tail set (modulo the null set outside first-return branches)
    -- by `⋃ w ∈ Frontier m, rvSimplexCyl π w`.
    let Tail : Set (𝒜 → ℝ) :=
      {x | Tseq m < fvMaxCS π (rvInducedWord π γ₀ x)}
    let Good : Set (𝒜 → ℝ) :=
      ⋃ η ∈ {η : List Bool | IsFirstReturnWord π γ₀ η}, rvSimplexCyl π (η ++ γ₀)
    have hgood_ae : rvSimplexMeasure 𝒜 (rvSimplexCyl π γ₀ \ Good) = 0 :=
      ae_exists_firstReturnWord_rvSimplexCyl hπ hm hunb
    have hsub_good : Tail ∩ Good ⊆ ⋃ w ∈ Frontier m, rvSimplexCyl π w := by
      intro x ⟨hxT, hxG⟩
      obtain ⟨η, hη, hxη⟩ := Set.mem_iUnion₂.mp hxG
      have hW : rvInducedWord π γ₀ x = η := rvInducedWord_of_mem hπ hm hγ₀_ne hη hxη
      have hgt : Tseq m < fvMaxCS π η := by simpa only [Tail, Set.mem_ofPred_eq, hW] using hxT
      have hnot : ¬ HasReturned π γ₀ η :=
        not_hasReturned_of_prefix_firstReturn hγ₀_ne hη (List.prefix_refl η)
      obtain ⟨w, hw, hpre⟩ := hex_stop_prefix m (by omega) η hη.1 hnot hgt
      refine Set.mem_iUnion₂.mpr ⟨w, hw, hxη.1, ?_⟩
      obtain ⟨v, rfl⟩ := hpre
      rw [List.append_assoc] at hxη
      exact rvCylinder_append_subset hπ hm w (v ++ γ₀) hxη.2
    have hTail_meas : MeasurableSet Tail :=
      measurableSet_preimage_rvInducedWord hπ hm hγ₀_ne {η | Tseq m < fvMaxCS π η}
    have hTail_le : rvSimplexMeasure 𝒜 (Tail ∩ rvSimplexCyl π γ₀) ≤
        ENNReal.ofReal ((1 - p₀) ^ m * rvCylWeight π γ₀) := by
      have hcov :
          Tail ∩ rvSimplexCyl π γ₀ ⊆ (Tail ∩ Good) ∪ (rvSimplexCyl π γ₀ \ Good) := by
        intro x ⟨hxT, hxΔ⟩
        by_cases hxG : x ∈ Good
        · exact Or.inl ⟨hxT, hxG⟩
        · exact Or.inr ⟨hxΔ, hxG⟩
      calc rvSimplexMeasure 𝒜 (Tail ∩ rvSimplexCyl π γ₀)
          ≤ rvSimplexMeasure 𝒜 ((Tail ∩ Good) ∪ (rvSimplexCyl π γ₀ \ Good)) :=
            measure_mono hcov
        _ ≤ rvSimplexMeasure 𝒜 (Tail ∩ Good) +
              rvSimplexMeasure 𝒜 (rvSimplexCyl π γ₀ \ Good) := measure_union_le _ _
        _ = rvSimplexMeasure 𝒜 (Tail ∩ Good) := by rw [hgood_ae, add_zero]
        _ ≤ rvSimplexMeasure 𝒜 (⋃ w ∈ Frontier m, rvSimplexCyl π w) :=
            measure_mono hsub_good
        _ ≤ ∑ w ∈ Frontier m, rvSimplexMeasure 𝒜 (rvSimplexCyl π w) :=
            measure_biUnion_finset_le _ _
        _ = ENNReal.ofReal (∑ w ∈ Frontier m, rvCylWeight π w) := by
            simp_rw [rvSimplexMeasure_rvSimplexCyl hπ hm]
            rw [ENNReal.ofReal_sum_of_nonneg fun w _ ↦ (rvCylWeight_pos hπ hm w).le]
        _ ≤ ENNReal.ofReal ((1 - p₀) ^ m * rvCylWeight π γ₀) :=
            ENNReal.ofReal_le_ofReal (hFrontier_weight m)
    rw [rvRefMeasure_def, FunLike.coe_smul, Pi.smul_apply,
      Measure.restrict_apply hTail_meas, smul_eq_mul, rvSimplexMeasure_rvSimplexCyl hπ hm γ₀]
    have hwt_pos : 0 < rvCylWeight π γ₀ := rvCylWeight_pos hπ hm γ₀
    calc (ENNReal.ofReal (rvCylWeight π γ₀))⁻¹ *
          rvSimplexMeasure 𝒜 (Tail ∩ rvSimplexCyl π γ₀)
        ≤ (ENNReal.ofReal (rvCylWeight π γ₀))⁻¹ *
            ENNReal.ofReal ((1 - p₀) ^ m * rvCylWeight π γ₀) := by gcongr
      _ = ENNReal.ofReal ((1 - p₀) ^ m) := by
          rw [ENNReal.ofReal_mul (pow_nonneg (by linarith) m), mul_comm (ENNReal.ofReal _),
            ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hwt_pos).ne'
              ENNReal.ofReal_ne_top, one_mul]

end ExponentialTail

section LogIntegrability

variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

/-- Elementary `ENNReal` summability of `(m + 1) * q^m` for `q < 1`. -/
private lemma tsum_nat_succ_mul_pow_lt_top {q : ENNReal} (hq : q < 1) :
    (∑' m : ℕ, ((m + 1 : ℕ) : ENNReal) * q ^ m) < ⊤ := by
  set S : ENNReal := ∑' k : ℕ, q ^ k
  have hS_lt : S < ⊤ := by
    dsimp only [S]
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq)
  have hle_S2 : (∑' m : ℕ, ((m + 1 : ℕ) : ENNReal) * q ^ m) ≤ S * S := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N ↦ ?_
    let P : Finset (ℕ × ℕ) :=
      (Finset.range N).biUnion fun m ↦ (Finset.range (m + 1)).image fun k ↦ (k, m - k)
    have hP_sub : P ⊆ Finset.range N ×ˢ Finset.range N := by
      intro p hp
      simp only [P, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hp
      obtain ⟨m, hm, k, hk, rfl⟩ := hp
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩
    have hP_disj : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
        (fun m ↦ (Finset.range (m + 1)).image fun k ↦ (k, m - k)) := by
      intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image, Finset.mem_range] at hp₁ hp₂
      obtain ⟨k₁, hk₁, rfl⟩ := hp₁
      obtain ⟨k₂, hk₂, heq⟩ := hp₂
      have hk : k₁ = k₂ := (Prod.mk.inj heq).1.symm
      have hm : m₁ - k₁ = m₂ - k₂ := (Prod.mk.inj heq).2.symm
      omega
    have hsum_P : ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ENNReal) * q ^ m =
        ∑ p ∈ P, q ^ (p.1 + p.2) := by
      rw [Finset.sum_biUnion hP_disj]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ (Prod.mk.inj h).1)]
      have hterm : ∀ k ∈ Finset.range (m + 1), q ^ (k + (m - k)) = q ^ m := fun k hk ↦ by
        rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc ∑ m ∈ Finset.range N, ((m + 1 : ℕ) : ENNReal) * q ^ m
        = ∑ p ∈ P, q ^ (p.1 + p.2) := hsum_P
      _ ≤ ∑ p ∈ Finset.range N ×ˢ Finset.range N, q ^ (p.1 + p.2) :=
          Finset.sum_le_sum_of_subset hP_sub
      _ = (∑ k ∈ Finset.range N, q ^ k) * (∑ j ∈ Finset.range N, q ^ j) := by
          simp_rw [pow_add, Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ S * S := mul_le_mul' (sum_le_tsum _) (sum_le_tsum _)
  exact lt_of_le_of_lt hle_S2 (ENNReal.mul_lt_top hS_lt hS_lt)

/-- **Log-Integrability of the Induced Column-Sum Bound** under `rvRefMeasure π γ₀`. -/
theorem integrable_log_rvMaxColSum_rvInducedWord {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {γ₀ : List Bool} (hunb : IsUnbordered γ₀) :
    Integrable (fun x ↦ Real.log (fvMaxCS π (rvInducedWord π γ₀ x) : ℝ))
      (rvRefMeasure π γ₀) := by
  have hγ₀_ne : γ₀ ≠ [] := hunb.1
  let μ := rvRefMeasure π γ₀
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  let Q : (𝒜 → ℝ) → ℕ := fun x ↦ fvMaxCS π (rvInducedWord π γ₀ x)
  let f : (𝒜 → ℝ) → ℝ := fun x ↦ Real.log (Q x : ℝ)
  have hf_meas : Measurable f :=
    measurable_comp_rvInducedWord hπ hm hγ₀_ne fun η ↦ Real.log (fvMaxCS π η : ℝ)
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦
    Real.log_nonneg (Nat.one_le_cast.mpr (rvMaxColSum_pos hπ hm _))
  obtain ⟨p₀, C, hp₀_pos, hp₀_le, hC_ge, htail⟩ :=
    exists_exponential_tail_rvMaxColSum hπ hm hunb
  let Q₀ : ℕ := fvMaxCS π γ₀
  let B : ℕ → Set (𝒜 → ℝ) := fun n ↦
    if n = 0 then {x | Q x ≤ Q₀}
    else {x | C ^ (n - 1) * Q₀ < Q x ∧ Q x ≤ C ^ n * Q₀}
  have hcov : Set.univ ⊆ ⋃ n : ℕ, B n := by
    intro x _
    by_cases hx0 : Q x ≤ Q₀
    · exact Set.mem_iUnion.mpr ⟨0, by simp [B, hx0]⟩
    · have hex : ∃ n : ℕ, Q x ≤ C ^ n * Q₀ := by
        refine ⟨Q x, ?_⟩
        have hQ₀_pos : 1 ≤ Q₀ := rvMaxColSum_pos hπ hm γ₀
        have hpow : Q x ≤ 2 ^ Q x := Nat.lt_two_pow_self.le
        have hCpow : 2 ^ Q x ≤ C ^ Q x := Nat.pow_le_pow_left hC_ge _
        calc Q x ≤ C ^ Q x := hpow.trans hCpow
          _ = C ^ Q x * 1 := (mul_one _).symm
          _ ≤ C ^ Q x * Q₀ := Nat.mul_le_mul_left _ hQ₀_pos
      let n₀ := Nat.find hex
      have hn₀_spec : Q x ≤ C ^ n₀ * Q₀ := Nat.find_spec hex
      have hn₀_pos : n₀ ≠ 0 := by
        intro h0; rw [h0, pow_zero, one_mul] at hn₀_spec; exact hx0 hn₀_spec
      have hn₀_prev : C ^ (n₀ - 1) * Q₀ < Q x := by
        have hlt := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hn₀_pos) one_pos)
        exact not_le.mp hlt
      exact Set.mem_iUnion.mpr ⟨n₀, by simp [B, hn₀_pos, hn₀_prev, hn₀_spec]⟩
  let a : ℝ := Real.log (Q₀ : ℝ)
  let b : ℝ := Real.log (C : ℝ)
  have ha_nn : 0 ≤ a := Real.log_nonneg (Nat.one_le_cast.mpr (rvMaxColSum_pos hπ hm γ₀))
  have hb_nn : 0 ≤ b := Real.log_nonneg (by exact_mod_cast le_trans one_le_two hC_ge)
  have hQ₀_pos : (0 : ℝ) < (Q₀ : ℝ) := Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm γ₀)
  have hC_pos : (0 : ℝ) < (C : ℝ) := by positivity
  have hpiece : ∀ n : ℕ, ∫⁻ x in B n, ENNReal.ofReal (f x) ∂μ ≤
      (ENNReal.ofReal a + (n : ENNReal) * ENNReal.ofReal b) * μ (B n) := by
    intro n
    have hle_on : ∀ x ∈ B n, ENNReal.ofReal (f x) ≤
        ENNReal.ofReal a + (n : ENNReal) * ENNReal.ofReal b := by
      intro x hx
      have hQx_le : (Q x : ℝ) ≤ (C : ℝ) ^ n * (Q₀ : ℝ) := by
        by_cases hn0 : n = 0
        · subst hn0; simp only [B, ↓reduceIte, Set.mem_ofPred_eq] at hx
          simpa using (Nat.cast_le (α := ℝ)).mpr hx
        · simp only [B, hn0, ↓reduceIte, Set.mem_ofPred_eq] at hx
          exact_mod_cast hx.2
      have hQx_pos : (0 : ℝ) < (Q x : ℝ) := Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm _)
      have hlog : f x ≤ a + (n : ℝ) * b := by
        calc f x = Real.log (Q x : ℝ) := rfl
          _ ≤ Real.log ((C : ℝ) ^ n * (Q₀ : ℝ)) := Real.log_le_log hQx_pos hQx_le
          _ = Real.log ((C : ℝ) ^ n) + Real.log (Q₀ : ℝ) :=
              Real.log_mul (pow_pos hC_pos n).ne' hQ₀_pos.ne'
          _ = a + (n : ℝ) * b := by rw [Real.log_pow]; ring
      calc ENNReal.ofReal (f x)
          ≤ ENNReal.ofReal (a + (n : ℝ) * b) := ENNReal.ofReal_le_ofReal hlog
        _ = ENNReal.ofReal a + (n : ENNReal) * ENNReal.ofReal b := by
            rw [ENNReal.ofReal_add ha_nn (mul_nonneg (Nat.cast_nonneg n) hb_nn),
              ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    calc ∫⁻ x in B n, ENNReal.ofReal (f x) ∂μ
        ≤ ∫⁻ _x in B n, (ENNReal.ofReal a + (n : ENNReal) * ENNReal.ofReal b) ∂μ :=
          setLIntegral_mono measurable_const hle_on
      _ = (ENNReal.ofReal a + (n : ENNReal) * ENNReal.ofReal b) * μ (B n) := by
          rw [setLIntegral_const]
  set q : ENNReal := ENNReal.ofReal (1 - p₀)
  have hq_lt : q < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith)
  have hμB : ∀ m : ℕ, μ (B (m + 1)) ≤ q ^ m := fun m ↦ by
    rw [← ENNReal.ofReal_pow (by linarith : (0 : ℝ) ≤ 1 - p₀)]
    refine le_trans (measure_mono ?_) (htail m)
    intro x hx
    simp only [B, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Set.mem_ofPred_eq] at hx
    exact hx.1
  have h0 : ∫⁻ x in B 0, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal a := by
    have hμ0 : μ (B 0) ≤ 1 := by
      calc μ (B 0) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := hprob.measure_univ
    calc ∫⁻ x in B 0, ENNReal.ofReal (f x) ∂μ
        ≤ (ENNReal.ofReal a + ((0 : ℕ) : ENNReal) * ENNReal.ofReal b) * μ (B 0) := hpiece 0
      _ = ENNReal.ofReal a * μ (B 0) := by simp
      _ ≤ ENNReal.ofReal a * 1 := mul_le_mul' le_rfl hμ0
      _ = ENNReal.ofReal a := mul_one _
  have hsucc : ∀ m : ℕ, ∫⁻ x in B (m + 1), ENNReal.ofReal (f x) ∂μ ≤
      (ENNReal.ofReal a + ENNReal.ofReal b) * (((m + 1 : ℕ) : ENNReal) * q ^ m) := by
    intro m
    have h1 : (ENNReal.ofReal a + ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal b) * μ (B (m + 1)) ≤
        (ENNReal.ofReal a + ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal b) * q ^ m :=
      mul_le_mul' le_rfl (hμB m)
    have hcoeff : ENNReal.ofReal a + ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal b ≤
        (ENNReal.ofReal a + ENNReal.ofReal b) * ((m + 1 : ℕ) : ENNReal) := by
      rw [add_mul]
      refine add_le_add ?_ (by rw [mul_comm])
      have h1le : (1 : ENNReal) ≤ ((m + 1 : ℕ) : ENNReal) := by
        exact_mod_cast Nat.succ_pos m
      calc ENNReal.ofReal a = ENNReal.ofReal a * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal a * ((m + 1 : ℕ) : ENNReal) := mul_le_mul' le_rfl h1le
    exact (hpiece (m + 1)).trans (h1.trans
      ((mul_le_mul' hcoeff le_rfl).trans (mul_assoc _ _ _).le))
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  change HasFiniteIntegral f μ
  rw [HasFiniteIntegral]
  have hnorm : ∀ x, ‖f x‖ₑ = ENNReal.ofReal (f x) := fun x ↦ Real.eNorm_eq_ofReal (hf_nonneg x)
  simp_rw [hnorm]
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤
      ∑' n : ℕ, ∫⁻ x in B n, ENNReal.ofReal (f x) ∂μ := by
    rw [← setLIntegral_univ]
    exact (lintegral_mono_set hcov).trans (lintegral_iUnion_le B _)
  have h2 : (∑' n : ℕ, ∫⁻ x in B n, ENNReal.ofReal (f x) ∂μ) ≤
      ENNReal.ofReal a +
        (ENNReal.ofReal a + ENNReal.ofReal b) *
          ∑' m : ℕ, ((m + 1 : ℕ) : ENNReal) * q ^ m := by
    rw [tsum_eq_zero_add' CompleteLattice.summable, ← ENNReal.tsum_mul_left]
    exact add_le_add h0 (tsum_le_tsum hsucc)
  exact lt_of_le_of_lt (h1.trans h2) (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
      (tsum_nat_succ_mul_pow_lt_top hq_lt)⟩)

/-- Almost every point with respect to `rvRefMeasure π γ₀` lies in some first-return branch
`rvSimplexCyl π (η ++ γ₀)`. -/
lemma ae_exists_firstReturnWord_rvRefMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {γ₀ : List Bool} (hunb : IsUnbordered γ₀) :
    ∀ᵐ x ∂(rvRefMeasure π γ₀),
      ∃ η : List Bool, IsFirstReturnWord π γ₀ η ∧ x ∈ rvSimplexCyl π (η ++ γ₀) := by
  rw [ae_iff, rvRefMeasure_def, smul_apply,
    Measure.restrict_apply' (measurableSet_rvSimplexCyl hπ hm γ₀)]
  have hset :
      {x | ¬ ∃ η, IsFirstReturnWord π γ₀ η ∧ x ∈ rvSimplexCyl π (η ++ γ₀)} ∩
        rvSimplexCyl π γ₀ =
      rvSimplexCyl π γ₀ \
        ⋃ η ∈ {η : List Bool | IsFirstReturnWord π γ₀ η}, rvSimplexCyl π (η ++ γ₀) := by
    ext x; simp [and_comm]
  rw [hset, ae_exists_firstReturnWord_rvSimplexCyl hπ hm hunb, smul_zero]

/-- **Integrability of the Induced Teichmüller Roof Time** `rvInducedRoof π γ₀` under
`rvRefMeasure π γ₀`. -/
theorem integrable_rvInducedRoof_rvRefMeasure {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {γ₀ : List Bool} (hunb : IsUnbordered γ₀) :
    Integrable (rvInducedRoof π γ₀) (rvRefMeasure π γ₀) := by
  have hγ₀_ne : γ₀ ≠ [] := hunb.1
  have hlog_int := integrable_log_rvMaxColSum_rvInducedWord hπ hm hunb
  have hmeas : Measurable (rvInducedRoof π γ₀) := measurable_rvInducedRoof hπ hm hγ₀_ne
  refine hlog_int.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_exists_firstReturnWord_rvRefMeasure hπ hm hunb] with x ⟨η, hη, hxη⟩
  have hx_img : x ∈ rvProjAction (rvPathMatReal η π) '' rvSimplexCyl π γ₀ := by
    rwa [← rvSimplexCyl_append_eq_projAction hπ hm hη.2.1]
  obtain ⟨y, hy, rfl⟩ := hx_img
  have hW := (rvInducedMap_projAction hπ hm hγ₀_ne hη hy).2
  have hroof := rvInducedRoof_projAction hπ hm hγ₀_ne hη hy
  have h1 : 1 ≤ ietTotalLength (rvPathMatReal η π *ᵥ y) :=
    one_le_ietTotalLength_mulVec_rvPathMatReal hπ hm η hy.1
  have h2 : ietTotalLength (rvPathMatReal η π *ᵥ y) ≤ (fvMaxCS π η : ℝ) :=
    ietTotalLength_mulVec_rvPathMatReal_le π η hy.1
  rw [Real.norm_eq_abs, hroof, hW, abs_of_nonneg (Real.log_nonneg h1)]
  exact Real.log_le_log (by linarith) h2

/-- Operator norm bound for `Matrix.toLin' A` (equipped with the sup norm on `𝒜 → ℝ`)
in terms of an entrywise bound `M ≥ 0`. -/
lemma opNorm_toLin_le_of_entry_le [DecidableEq 𝒜] (A : Matrix 𝒜 𝒜 ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ i j : 𝒜, |A i j| ≤ M) :
    ‖(Matrix.toLin' A).toContinuousLinearMap‖ ≤ (Fintype.card 𝒜 : ℝ) * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply', Matrix.mulVecLin_apply]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  calc ‖(A *ᵥ v) i‖
      = |∑ j : 𝒜, A i j * v j| := Real.norm_eq_abs _
    _ ≤ ∑ j : 𝒜, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : 𝒜, |A i j| * ‖v j‖ := by simp_rw [abs_mul, Real.norm_eq_abs]
    _ ≤ ∑ _j : 𝒜, M * ‖v‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul (hA i j) (norm_le_pi_norm v j) (norm_nonneg _) hM
    _ = (Fintype.card 𝒜 : ℝ) * M * ‖v‖ := by simp [mul_assoc]

/-- **Log-Integrability of the Induced Cocycle Operator Norm** under `rvRefMeasure π γ₀`. -/
theorem integrable_log_opNorm_rvInducedMat [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {γ₀ : List Bool} (hunb : IsUnbordered γ₀) :
    Integrable
      (fun x ↦ Real.log (max 1
        ‖(Matrix.toLin' (rvPathMatReal (rvInducedWord π γ₀ x) π)).toContinuousLinearMap‖))
      (rvRefMeasure π γ₀) := by
  have hγ₀_ne : γ₀ ≠ [] := hunb.1
  have hprob : IsProbabilityMeasure (rvRefMeasure π γ₀) :=
    isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  have hlog := integrable_log_rvMaxColSum_rvInducedWord hπ hm hunb
  have hdom : Integrable (fun x ↦ Real.log (Fintype.card 𝒜 : ℝ) +
      Real.log (fvMaxCS π (rvInducedWord π γ₀ x) : ℝ)) (rvRefMeasure π γ₀) :=
    (integrable_const _).add hlog
  have hmeas : Measurable (fun x ↦ Real.log (max 1
      ‖(Matrix.toLin' (rvPathMatReal (rvInducedWord π γ₀ x) π)).toContinuousLinearMap‖)) :=
    measurable_comp_rvInducedWord hπ hm hγ₀_ne fun η ↦
      Real.log (max 1 ‖(Matrix.toLin' (rvPathMatReal η π)).toContinuousLinearMap‖)
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  set η := rvInducedWord π γ₀ x
  have hQ_pos : (0 : ℝ) < (fvMaxCS π η : ℝ) :=
    Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm η)
  have hd_ge : (1 : ℝ) ≤ (Fintype.card 𝒜 : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hQ_ge : (1 : ℝ) ≤ (fvMaxCS π η : ℝ) :=
    Nat.one_le_cast.mpr (rvMaxColSum_pos hπ hm η)
  have hnorm_le : ‖(Matrix.toLin' (rvPathMatReal η π)).toContinuousLinearMap‖ ≤
      (Fintype.card 𝒜 : ℝ) * (fvMaxCS π η : ℝ) :=
    opNorm_toLin_le_of_entry_le _ hQ_pos.le fun i j ↦ by
      rw [abs_of_nonneg (rvPathMatReal_entry_nonneg η π i j)]
      exact rvPathMatReal_le_rvMaxColSum π η i j
  have hmax_le : max 1 ‖(Matrix.toLin' (rvPathMatReal η π)).toContinuousLinearMap‖ ≤
      (Fintype.card 𝒜 : ℝ) * (fvMaxCS π η : ℝ) :=
    max_le (one_le_mul_of_one_le_of_one_le hd_ge hQ_ge) hnorm_le
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (le_max_left 1 _))]
  calc Real.log (max 1 ‖(Matrix.toLin' (rvPathMatReal η π)).toContinuousLinearMap‖)
      ≤ Real.log ((Fintype.card 𝒜 : ℝ) * (fvMaxCS π η : ℝ)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left 1 _)) hmax_le
    _ = Real.log (Fintype.card 𝒜 : ℝ) + Real.log (fvMaxCS π η : ℝ) :=
        Real.log_mul (by linarith) hQ_pos.ne'

/-- **Log-Integrability of the Inverse Induced Cocycle Operator Norm** under
`rvRefMeasure π γ₀`. -/
theorem integrable_log_opNorm_rvInducedMatInv [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜)
    {γ₀ : List Bool} (hunb : IsUnbordered γ₀) :
    Integrable
      (fun x ↦ Real.log (max 1
        ‖(Matrix.toLin'
          (rvPathMatRealInv (rvInducedWord π γ₀ x) π)).toContinuousLinearMap‖))
      (rvRefMeasure π γ₀) := by
  have hγ₀_ne : γ₀ ≠ [] := hunb.1
  have hprob : IsProbabilityMeasure (rvRefMeasure π γ₀) :=
    isProbabilityMeasure_rvRefMeasure hπ hm γ₀
  have hlog := integrable_log_rvMaxColSum_rvInducedWord hπ hm hunb
  let K : ℝ := (Fintype.card 𝒜 : ℝ) * ((Fintype.card 𝒜).factorial : ℝ)
  have hK_ge : 1 ≤ K :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr Fintype.card_pos)
      (Nat.one_le_cast.mpr (Nat.factorial_pos _))
  have hdom : Integrable (fun x ↦ Real.log K +
      (Fintype.card 𝒜 : ℝ) * Real.log (fvMaxCS π (rvInducedWord π γ₀ x) : ℝ))
      (rvRefMeasure π γ₀) :=
    (integrable_const _).add (hlog.const_mul _)
  have hmeas : Measurable (fun x ↦ Real.log (max 1
      ‖(Matrix.toLin'
        (rvPathMatRealInv (rvInducedWord π γ₀ x) π)).toContinuousLinearMap‖)) :=
    measurable_comp_rvInducedWord hπ hm hγ₀_ne fun η ↦
      Real.log (max 1 ‖(Matrix.toLin' (rvPathMatRealInv η π)).toContinuousLinearMap‖)
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  set η := rvInducedWord π γ₀ x
  have hQ_pos : (0 : ℝ) < (fvMaxCS π η : ℝ) :=
    Nat.cast_pos.mpr (rvMaxColSum_pos hπ hm η)
  have hQ_ge : (1 : ℝ) ≤ (fvMaxCS π η : ℝ) :=
    Nat.one_le_cast.mpr (rvMaxColSum_pos hπ hm η)
  have hnorm_le : ‖(Matrix.toLin' (rvPathMatRealInv η π)).toContinuousLinearMap‖ ≤
      K * (fvMaxCS π η : ℝ) ^ Fintype.card 𝒜 := by
    have h1 := opNorm_toLin_le_of_entry_le (rvPathMatRealInv η π)
      (by positivity : (0 : ℝ) ≤
        ((Fintype.card 𝒜).factorial : ℝ) * (fvMaxCS π η : ℝ) ^ Fintype.card 𝒜)
      (abs_rvPathMatRealInv_le hπ hm η)
    simpa only [K, mul_assoc] using h1
  have hmax_le : max 1 ‖(Matrix.toLin' (rvPathMatRealInv η π)).toContinuousLinearMap‖ ≤
      K * (fvMaxCS π η : ℝ) ^ Fintype.card 𝒜 :=
    max_le (one_le_mul_of_one_le_of_one_le hK_ge (one_le_pow₀ hQ_ge)) hnorm_le
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (le_max_left 1 _))]
  calc Real.log (max 1 ‖(Matrix.toLin' (rvPathMatRealInv η π)).toContinuousLinearMap‖)
      ≤ Real.log (K * (fvMaxCS π η : ℝ) ^ Fintype.card 𝒜) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left 1 _)) hmax_le
    _ = Real.log K + (Fintype.card 𝒜 : ℝ) * Real.log (fvMaxCS π η : ℝ) := by
        rw [Real.log_mul (by linarith) (pow_pos hQ_pos _).ne', Real.log_pow]

end LogIntegrability

end Dynamics
