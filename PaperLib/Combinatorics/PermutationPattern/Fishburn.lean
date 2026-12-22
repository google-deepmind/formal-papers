module

public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns

/-!
# Fishburn Permutations, Zero-Insertion, and Permutation Direct Sums

Foundational theory of Fishburn permutations—permutations avoiding the bivincular Fishburn
pattern (positions `i`, `k = i + 1`, `j > k` with `ω j < ω i < ω k` and
`(ω i).val = (ω j).val + 1`)—on both `Equiv.Perm (Fin n)` and `PatternPerm`. Includes computable
`DecidablePred` instances, containment and avoidance bridges with classical `231`-avoidance,
zero-prepending (`prependZero`), minimum-element insertion and deletion (`insertMin`,
`deleteMin`, `prependZeroEquiv`), and block direct sums (`directSum`) with their Fishburn and
classical pattern-avoidance preservation laws.

## Main declarations

- `Equiv.Perm.ContainsFishburn`, `Equiv.Perm.IsFishburn`, `PatternPerm.ContainsFishburn`,
  `PatternPerm.IsFishburn`, `Equiv.Perm.instDecidablePredContainsFishburn`,
  `Equiv.Perm.instDecidablePredIsFishburn`, `PatternPerm.instDecidablePredContainsFishburn`,
  `PatternPerm.instDecidablePredIsFishburn`: Fishburn pattern containment and decidability.
- `Equiv.Perm.isFishburn_iff`, `Equiv.Perm.containsFishburn_iff_exists_add_one_lt`,
  `Equiv.Perm.isFishburn_of_le_two`, `Equiv.Perm.isFishburn_zero`, `Equiv.Perm.isFishburn_one`,
  `Equiv.Perm.isFishburn_two`, `Equiv.Perm.ContainsFishburn.containsPattern_perm231`,
  `Equiv.Perm.isFishburn_of_avoidsPattern_perm231`, `PatternPerm.isFishburn_of_avoids_perm231`:
  basic characterizations and classical `231`-avoidance bridge.
- `Equiv.Perm.prependZero`, `Equiv.Perm.prependZero_zero`, `Equiv.Perm.prependZero_succ`,
  `Equiv.Perm.prependZero_symm_zero`, `Equiv.Perm.prependZero_symm_succ`,
  `Equiv.Perm.prependZero_injective`, `Equiv.Perm.isFishburn_prependZero_iff`,
  `Equiv.Perm.containsPattern_prependZero_iff_of_perm_zero_ne_zero`,
  `Equiv.Perm.avoidsPattern_prependZero_iff_of_perm_zero_ne_zero`,
  `Equiv.Perm.containsPattern_prependZero_directSum_one_iff`,
  `Equiv.Perm.avoidsPattern_prependZero_directSum_one_iff`: zero-prepending (`1 ⊕ τ`) API.
- `Equiv.Perm.insertMin`, `Equiv.Perm.deleteMin`, `Equiv.Perm.deleteMin_insertMin`,
  `Equiv.Perm.insertMin_deleteMin`, `Equiv.Perm.insertMin_zero_eq_prependZero`,
  `Equiv.Perm.prependZeroEquiv`: minimum-element insertion/deletion and subtype equivalence.
- `Equiv.Perm.directSum`, `Equiv.Perm.directSum_castAdd`, `Equiv.Perm.directSum_natAdd`,
  `Equiv.Perm.val_directSum`, `Equiv.Perm.directSum_lt_left_iff`, `Equiv.Perm.directSum_inj`,
  `Equiv.Perm.isFishburn_directSum_iff`, `Equiv.Perm.avoidsPattern_directSum_perm231_iff`,
  `Equiv.Perm.avoidsPattern_directSum_perm321_iff`: block direct sum API.
- `Equiv.Perm.card_isFishburn_fin4`, `Equiv.Perm.isFishburn_one_fin4`,
  `Equiv.Perm.not_isFishburn_perm231_fin3`, `PatternPerm.not_isFishburn_perm231`: concrete
  `by decide` witnesses.

## References

* Yujie Du, Philip B. Zhang, *Enumerations of some pattern-avoiding Fishburn permutations*,
  arXiv:2302.13767 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Equiv.Perm

section FishburnBasic

/-- A permutation `ω : Perm (Fin n)` contains the Fishburn bivincular pattern when there exist
indices `i, k, j : Fin n` with `k = i + 1`, `k < j`, `ω j < ω i < ω k`, and
`(ω i).val = (ω j).val + 1`. -/
@[expose] def ContainsFishburn {n : ℕ} (ω : Perm (Fin n)) : Prop :=
  ∃ i k j : Fin n,
    k.val = i.val + 1 ∧ k < j ∧ ω j < ω i ∧ ω i < ω k ∧ (ω i).val = (ω j).val + 1

/-- A permutation `ω : Perm (Fin n)` is a *Fishburn permutation* when it avoids the Fishburn
bivincular pattern. -/
@[expose] def IsFishburn {n : ℕ} (ω : Perm (Fin n)) : Prop := ¬ ω.ContainsFishburn

/-- Definitional unfolding of `Equiv.Perm.ContainsFishburn`. -/
theorem containsFishburn_def {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsFishburn ↔
      ∃ i k j : Fin n,
        k.val = i.val + 1 ∧ k < j ∧ ω j < ω i ∧ ω i < ω k ∧ (ω i).val = (ω j).val + 1 := Iff.rfl

/-- Definitional unfolding of `Equiv.Perm.IsFishburn`. -/
theorem isFishburn_def {n : ℕ} (ω : Perm (Fin n)) : ω.IsFishburn ↔ ¬ ω.ContainsFishburn := Iff.rfl

@[simp, grind =] theorem isFishburn_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.IsFishburn ↔ ¬ ω.ContainsFishburn := Iff.rfl

/-- Explicit universal characterization of `Equiv.Perm.IsFishburn`. -/
theorem isFishburn_iff_forall {n : ℕ} (ω : Perm (Fin n)) :
    ω.IsFishburn ↔
      ∀ i k j : Fin n, k.val = i.val + 1 → k < j → ω j < ω i → ω i < ω k →
        (ω i).val ≠ (ω j).val + 1 := by
  rw [isFishburn_def, containsFishburn_def]
  exact ⟨fun h i k j hik hkj hji hikv heq ↦ h ⟨i, k, j, hik, hkj, hji, hikv, heq⟩,
    fun h ⟨i, k, j, hik, hkj, hji, hikv, heq⟩ ↦ h i k j hik hkj hji hikv heq⟩

/-- Characterization of `Equiv.Perm.ContainsFishburn` eliminating the adjacent index `k`. -/
theorem containsFishburn_iff_exists_add_one_lt {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsFishburn ↔
      ∃ (i : Fin n) (h : i.val + 1 < n) (j : Fin n),
        (⟨i.val + 1, h⟩ : Fin n) < j ∧ ω j < ω i ∧ ω i < ω ⟨i.val + 1, h⟩ ∧
          (ω i).val = (ω j).val + 1 := by
  rw [containsFishburn_def]
  constructor
  · rintro ⟨i, k, j, hk, hkj, hji, hik, hval⟩
    have hlt : i.val + 1 < n := hk ▸ k.isLt
    have hkeq : k = ⟨i.val + 1, hlt⟩ := Fin.ext hk
    subst hkeq; exact ⟨i, hlt, j, hkj, hji, hik, hval⟩
  · rintro ⟨i, h, j, hkj, hji, hik, hval⟩
    exact ⟨i, ⟨i.val + 1, h⟩, j, rfl, hkj, hji, hik, hval⟩

/-- Equivalence characterizing `ContainsFishburn` via `ω.symm` on the predecessor value. -/
theorem containsFishburn_iff_symm {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsFishburn ↔
      ∃ (i : Fin n) (hk : i.val + 1 < n),
        0 < (ω i).val ∧
          (⟨i.val + 1, hk⟩ : Fin n) < ω.symm ⟨(ω i).val - 1, by have := (ω i).isLt; omega⟩ ∧
            ω i < ω ⟨i.val + 1, hk⟩ := by
  rw [containsFishburn_iff_exists_add_one_lt]
  constructor
  · rintro ⟨i, hk, j, hkj, _, hik, hval⟩
    have hpos : 0 < (ω i).val := by omega
    have hj : j = ω.symm ⟨(ω i).val - 1, by have := (ω i).isLt; omega⟩ :=
      (Equiv.eq_symm_apply ω).mpr (Fin.ext (by dsimp; omega))
    exact ⟨i, hk, hpos, hj ▸ hkj, hik⟩
  · rintro ⟨i, hk, hpos, hkj, hik⟩
    let j : Fin n := ω.symm ⟨(ω i).val - 1, by have := (ω i).isLt; omega⟩
    have hjval : (ω j).val = (ω i).val - 1 := congrArg Fin.val (ω.apply_symm_apply _)
    exact ⟨i, hk, j, hkj, Fin.lt_def.mpr (by omega), hik, by omega⟩

/-- Computable `DecidablePred` instance for `Equiv.Perm.ContainsFishburn`. -/
instance instDecidablePredContainsFishburn {n : ℕ} : DecidablePred (@ContainsFishburn n) :=
  fun ω ↦ decidable_of_iff _ (containsFishburn_iff_symm ω).symm

/-- Computable `DecidablePred` instance for `Equiv.Perm.IsFishburn`. -/
instance instDecidablePredIsFishburn {n : ℕ} : DecidablePred (@IsFishburn n) :=
  fun ω ↦ inferInstanceAs (Decidable (¬ ω.ContainsFishburn))

/-- Every permutation of length at most `2` is Fishburn. -/
theorem isFishburn_of_le_two {n : ℕ} (hn : n ≤ 2) (ω : Perm (Fin n)) : ω.IsFishburn := by
  rw [isFishburn_iff, containsFishburn_def]
  rintro ⟨i, k, j, hk, hkj, _⟩
  have h1 : k.val < j.val := hkj
  have h2 : j.val < n := j.isLt
  omega

/-- The unique permutation on `Fin 0` is Fishburn. -/
theorem isFishburn_zero (ω : Perm (Fin 0)) : ω.IsFishburn := isFishburn_of_le_two (by decide) ω

/-- The unique permutation on `Fin 1` is Fishburn. -/
theorem isFishburn_one (ω : Perm (Fin 1)) : ω.IsFishburn := isFishburn_of_le_two (by decide) ω

/-- Every permutation on `Fin 2` is Fishburn. -/
theorem isFishburn_two (ω : Perm (Fin 2)) : ω.IsFishburn := isFishburn_of_le_two (by decide) ω

/-- Any Fishburn occurrence yields a classical `231` pattern occurrence. -/
theorem ContainsFishburn.containsPattern_perm231 {n : ℕ} {ω : Perm (Fin n)}
    (h : ω.ContainsFishburn) : ω.ContainsPattern PatternPerm.perm231 := by
  rw [containsFishburn_def] at h
  rcases h with ⟨i, k, j, hik, hkj, hji, hikv, _⟩
  exact (containsPattern_perm231_iff ω).mpr
    ⟨i, k, j, Fin.lt_def.mpr (by omega), hkj, hji, hikv⟩

/-- Every `231`-avoiding permutation is Fishburn. -/
theorem isFishburn_of_avoidsPattern_perm231 {n : ℕ} {ω : Perm (Fin n)}
    (h : ω.AvoidsPattern PatternPerm.perm231) : ω.IsFishburn :=
  (isFishburn_iff _).mpr fun hc ↦ (avoidsPattern_iff _ _).mp h hc.containsPattern_perm231

end FishburnBasic

section PrependZeroAndMinInsertion

/-- Prepend fixed point `0` in front of `τ : Perm (Fin n)`, yielding `1 ⊕ τ : Perm (Fin (n + 1))`
mapping `0 ↦ 0` and `i.succ ↦ (τ i).succ`. -/
@[expose] def prependZero {n : ℕ} (τ : Perm (Fin n)) : Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 fun i ↦ (τ i).succ
  invFun := Fin.cases 0 fun v ↦ (τ.symm v).succ
  left_inv x := by cases x using Fin.cases with | zero => rfl | succ i => simp
  right_inv y := by cases y using Fin.cases with | zero => rfl | succ v => simp

/-- Definitional unfolding of `Equiv.Perm.prependZero`. -/
theorem prependZero_def {n : ℕ} (τ : Perm (Fin n)) (x : Fin (n + 1)) :
    prependZero τ x = Fin.cases 0 (fun i ↦ (τ i).succ) x := rfl

@[simp, grind =] theorem prependZero_zero {n : ℕ} (τ : Perm (Fin n)) : prependZero τ 0 = 0 := rfl

@[simp, grind =] theorem prependZero_succ {n : ℕ} (τ : Perm (Fin n)) (i : Fin n) :
    prependZero τ i.succ = (τ i).succ := rfl

@[simp, grind =] theorem prependZero_symm_zero {n : ℕ} (τ : Perm (Fin n)) :
    (prependZero τ).symm 0 = 0 := rfl

@[simp, grind =] theorem prependZero_symm_succ {n : ℕ} (τ : Perm (Fin n)) (v : Fin n) :
    (prependZero τ).symm v.succ = (τ.symm v).succ := rfl

/-- Prepending `0` is injective on `Perm (Fin n)`. -/
theorem prependZero_injective {n : ℕ} : Function.Injective (@prependZero n) := fun _ _ h ↦ by
  ext i
  exact congrArg Fin.val (Fin.succ_injective _ (DFunLike.congr_fun h i.succ))

@[simp, grind =] theorem prependZero_inj {n : ℕ} {τ₁ τ₂ : Perm (Fin n)} :
    prependZero τ₁ = prependZero τ₂ ↔ τ₁ = τ₂ := prependZero_injective.eq_iff

@[simp, grind =] theorem prependZero_one {n : ℕ} : prependZero (1 : Perm (Fin n)) = 1 := by
  ext x; cases x using Fin.cases <;> rfl

/-- Prepending `0` preserves and reflects Fishburn pattern containment. -/
@[simp, grind =] theorem containsFishburn_prependZero_iff {n : ℕ} (τ : Perm (Fin n)) :
    (prependZero τ).ContainsFishburn ↔ τ.ContainsFishburn := by
  rw [containsFishburn_def, containsFishburn_def]
  constructor
  · rintro ⟨i, k, j, hik, hkj, hji, hikv, hval⟩
    cases i using Fin.cases with
    | zero =>
      rw [prependZero_zero] at hval
      exact absurd hval (by simp)
    | succ i' =>
      have hk0 : k ≠ 0 := Fin.ne_of_gt (Fin.lt_def.mpr (hik ▸ Nat.succ_pos _))
      have hj0 : j ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le k) hkj)
      obtain ⟨k', rfl⟩ := Fin.eq_succ_of_ne_zero hk0
      obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      simp only [Fin.succ_lt_succ_iff, prependZero_succ, Fin.val_succ] at hkj hji hikv hval hik
      exact ⟨i', k', j', by omega, hkj, hji, hikv, by omega⟩
  · rintro ⟨i, k, j, hik, hkj, hji, hikv, hval⟩
    exact ⟨i.succ, k.succ, j.succ, by simp [hik], Fin.succ_lt_succ_iff.mpr hkj,
      Fin.succ_lt_succ_iff.mpr hji, Fin.succ_lt_succ_iff.mpr hikv, by simp [hval]⟩

/-- Prepending `0` preserves and reflects the Fishburn property. -/
@[grind =] theorem isFishburn_prependZero_iff {n : ℕ} (τ : Perm (Fin n)) :
    (prependZero τ).IsFishburn ↔ τ.IsFishburn :=
  (isFishburn_iff _).trans
    ((containsFishburn_prependZero_iff τ).not.trans (isFishburn_iff _).symm)

/-- For any pattern `σ` whose first value is nonzero, prepending `0` preserves and reflects
containment of `σ`. -/
theorem containsPattern_prependZero_iff_of_perm_zero_ne_zero {n : ℕ} (τ : Perm (Fin n))
    {σ : PatternPerm} (h0 : (σ.perm ⟨0, σ.size_pos⟩).val ≠ 0) :
    (prependZero τ).ContainsPattern σ ↔ τ.ContainsPattern σ := by
  rw [containsPattern_iff_exists_orderEmbedding, containsPattern_iff_exists_orderEmbedding]
  constructor
  · rintro ⟨e, hiso⟩
    have he0 : e ⟨0, σ.size_pos⟩ ≠ 0 := fun hzero ↦ by
      let z := σ.perm.symm ⟨0, σ.size_pos⟩
      have hlt_σ : σ.perm z < σ.perm ⟨0, σ.size_pos⟩ := by
        rw [σ.perm.apply_symm_apply]
        exact Fin.lt_def.mpr (Nat.pos_of_ne_zero h0)
      have hlt_p := ((isOrderIsomorphic_def _ _).mp hiso z ⟨0, σ.size_pos⟩).mpr hlt_σ
      rw [hzero, prependZero_zero] at hlt_p
      exact not_lt_of_ge (Fin.zero_le _) hlt_p
    have he_ne : ∀ t : Fin σ.size, e t ≠ 0 := fun t ht ↦ by
      have hle : e ⟨0, σ.size_pos⟩ ≤ e t := e.monotone (Fin.le_def.mpr (Nat.zero_le t.val))
      exact he0 (le_antisymm (ht ▸ hle) (Fin.zero_le _))
    let f : Fin σ.size → Fin n := fun t ↦ (e t).pred (he_ne t)
    have hf_succ : ∀ t : Fin σ.size, (f t).succ = e t := fun t ↦ Fin.succ_pred (e t) (he_ne t)
    have hsm : StrictMono f := fun a b hab ↦ by
      rw [← Fin.succ_lt_succ_iff, hf_succ a, hf_succ b]
      exact e.strictMono hab
    refine ⟨OrderEmbedding.ofStrictMono f hsm, (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
    dsimp only [OrderEmbedding.coe_ofStrictMono]
    rw [← Fin.succ_lt_succ_iff, ← prependZero_succ, ← prependZero_succ, hf_succ a, hf_succ b]
    exact (isOrderIsomorphic_def _ _).mp hiso a b
  · rintro ⟨e, hiso⟩
    refine ⟨e.trans (Fin.succOrderEmb n), (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
    change prependZero τ (e a).succ < prependZero τ (e b).succ ↔ σ.perm a < σ.perm b
    rw [prependZero_succ, prependZero_succ, Fin.succ_lt_succ_iff]
    exact (isOrderIsomorphic_def _ _).mp hiso a b

/-- For any pattern `σ` whose first value is nonzero, prepending `0` preserves and reflects
avoidance of `σ`. -/
theorem avoidsPattern_prependZero_iff_of_perm_zero_ne_zero {n : ℕ} (τ : Perm (Fin n))
    {σ : PatternPerm} (h0 : (σ.perm ⟨0, σ.size_pos⟩).val ≠ 0) :
    (prependZero τ).AvoidsPattern σ ↔ τ.AvoidsPattern σ :=
  (avoidsPattern_iff _ _).trans
    ((containsPattern_prependZero_iff_of_perm_zero_ne_zero τ h0).not.trans
      (avoidsPattern_iff _ _).symm)

/-- Prepending `0` to `ρ` contains `1 ⊕ τ` iff `ρ` contains `τ`. -/
theorem containsPattern_prependZero_directSum_one_iff {n : ℕ} (ρ : Perm (Fin n))
    (τ : PatternPerm) :
    (prependZero ρ).ContainsPattern (PatternPerm.perm1.directSum τ) ↔ ρ.ContainsPattern τ := by
  rw [containsPattern_iff_exists_orderEmbedding, containsPattern_iff_exists_orderEmbedding]
  have h1sz : PatternPerm.perm1.size = 1 := PatternPerm.size_perm1
  constructor
  · rintro ⟨e, hiso⟩
    have he_ne : ∀ i : Fin τ.size, e (Fin.natAdd PatternPerm.perm1.size i) ≠ 0 := fun i hi ↦ by
      have h0lt : (⟨0, (PatternPerm.perm1.directSum τ).size_pos⟩ :
            Fin (PatternPerm.perm1.directSum τ).size) <
          Fin.natAdd PatternPerm.perm1.size i := Fin.lt_def.mpr (by dsimp [Fin.natAdd]; omega)
      exact not_lt_of_ge (Fin.zero_le _) (hi ▸ e.strictMono h0lt)
    let f : Fin τ.size → Fin n := fun i ↦ (e (Fin.natAdd PatternPerm.perm1.size i)).pred (he_ne i)
    have hf_succ : ∀ i : Fin τ.size, (f i).succ = e (Fin.natAdd PatternPerm.perm1.size i) :=
      fun i ↦ Fin.succ_pred _ (he_ne i)
    have hsm : StrictMono f := fun a b hab ↦ by
      rw [← Fin.succ_lt_succ_iff, hf_succ a, hf_succ b]
      exact e.strictMono ((Fin.natAdd_lt_natAdd_iff PatternPerm.perm1.size).mpr hab)
    refine ⟨OrderEmbedding.ofStrictMono f hsm, (isOrderIsomorphic_def _ _).mpr fun a b ↦ ?_⟩
    dsimp only [OrderEmbedding.coe_ofStrictMono]
    rw [← Fin.succ_lt_succ_iff, ← prependZero_succ, ← prependZero_succ, hf_succ a, hf_succ b]
    refine ((isOrderIsomorphic_def _ _).mp hiso
      (Fin.natAdd PatternPerm.perm1.size a) (Fin.natAdd PatternPerm.perm1.size b)).trans ?_
    rw [PatternPerm.perm_directSum_natAdd, PatternPerm.perm_directSum_natAdd]
    exact Fin.natAdd_lt_natAdd_iff PatternPerm.perm1.size
  · rintro ⟨e, hiso⟩
    have hds_sz : (PatternPerm.perm1.directSum τ).size = 1 + τ.size := by
      rw [PatternPerm.size_directSum, h1sz]
    let g : Fin (PatternPerm.perm1.directSum τ).size → Fin (n + 1) := fun x ↦
      if hx : x.val = 0 then 0 else (e ⟨x.val - 1, by have := x.isLt; omega⟩).succ
    have hg_sm : StrictMono g := fun x y hxy ↦ by
      have hxy' : x.val < y.val := hxy
      dsimp only [g]
      split_ifs with hx hy hy
      · omega
      · exact Fin.succ_pos _
      · omega
      · exact Fin.succ_lt_succ_iff.mpr (e.strictMono (Fin.lt_def.mpr (by dsimp; omega)))
    refine ⟨OrderEmbedding.ofStrictMono g hg_sm, (isOrderIsomorphic_def _ _).mpr fun x y ↦ ?_⟩
    dsimp only [OrderEmbedding.coe_ofStrictMono]
    have hdir : ∀ z : Fin (PatternPerm.perm1.directSum τ).size,
        ((PatternPerm.perm1.directSum τ).perm z).val =
          if hz : z.val = 0 then 0
          else 1 + (τ.perm ⟨z.val - 1, by have := z.isLt; omega⟩).val := fun z ↦ by
      rw [PatternPerm.val_perm_directSum]
      by_cases hz : z.val = 0
      · have hz1 : z.val < PatternPerm.perm1.size := by rw [PatternPerm.size_perm1]; omega
        rw [dite_eq_left hz1, dite_eq_left hz]
        have hlt := (PatternPerm.perm1.perm ⟨z.val, hz1⟩).isLt
        omega
      · have hz1 : ¬ z.val < PatternPerm.perm1.size := by rw [PatternPerm.size_perm1]; omega
        rw [dite_eq_right hz1, dite_eq_right hz]
        congr 2
    dsimp only [g]
    split_ifs with hx hy hy
    · simp only [Fin.lt_def, prependZero_zero, lt_self_iff_false, hdir x, hdir y,
        dite_eq_left hx, dite_eq_left hy]
    · have hpg : prependZero ρ 0 <
          prependZero ρ (e ⟨y.val - 1, by have := y.isLt; omega⟩).succ := by
        rw [prependZero_zero, prependZero_succ]; exact Fin.succ_pos _
      have hds : (PatternPerm.perm1.directSum τ).perm x <
          (PatternPerm.perm1.directSum τ).perm y := by
        rw [Fin.lt_def, hdir x, hdir y, dite_eq_left hx, dite_eq_right hy]; omega
      exact iff_of_true hpg hds
    · have hpg : ¬ (prependZero ρ (e ⟨x.val - 1, by have := x.isLt; omega⟩).succ <
          prependZero ρ 0) := by
        rw [prependZero_zero, prependZero_succ]; exact not_lt_of_ge (Fin.zero_le _)
      have hds : ¬ ((PatternPerm.perm1.directSum τ).perm x <
          (PatternPerm.perm1.directSum τ).perm y) := by
        rw [Fin.lt_def, hdir x, hdir y, dite_eq_right hx, dite_eq_left hy]; omega
      exact iff_of_false hpg hds
    · have hpg_iff : prependZero ρ (e ⟨x.val - 1, by have := x.isLt; omega⟩).succ <
          prependZero ρ (e ⟨y.val - 1, by have := y.isLt; omega⟩).succ ↔
          τ.perm ⟨x.val - 1, by have := x.isLt; omega⟩ <
            τ.perm ⟨y.val - 1, by have := y.isLt; omega⟩ := by
        rw [prependZero_succ, prependZero_succ, Fin.succ_lt_succ_iff]
        exact (isOrderIsomorphic_def _ _).mp hiso _ _
      refine hpg_iff.trans ?_
      rw [Fin.lt_def, Fin.lt_def, hdir x, hdir y, dite_eq_right hx, dite_eq_right hy]
      exact ⟨fun h ↦ Nat.add_lt_add_left h 1, fun h ↦ Nat.lt_of_add_lt_add_left h⟩

/-- Prepending `0` to `ρ` avoids `1 ⊕ τ` iff `ρ` avoids `τ`. -/
theorem avoidsPattern_prependZero_directSum_one_iff {n : ℕ} (ρ : Perm (Fin n))
    (τ : PatternPerm) :
    (prependZero ρ).AvoidsPattern (PatternPerm.perm1.directSum τ) ↔ ρ.AvoidsPattern τ :=
  (avoidsPattern_iff _ _).trans
    ((containsPattern_prependZero_directSum_one_iff ρ τ).not.trans (avoidsPattern_iff _ _).symm)

/-- Insert the minimum value `0` at position `j : Fin (n + 1)` into `τ : Perm (Fin n)`, shifting
values up by `1`. -/
@[expose] def insertMin {n : ℕ} (τ : Perm (Fin n)) (j : Fin (n + 1)) : Perm (Fin (n + 1)) where
  toFun := j.succAboveCases 0 fun i ↦ (τ i).succ
  invFun := Fin.cases j fun v ↦ j.succAbove (τ.symm v)
  left_inv x := Fin.succAboveCases j (by simp) (fun i ↦ by simp) x
  right_inv y := by cases y using Fin.cases <;> simp

/-- Definitional unfolding of `Equiv.Perm.insertMin`. -/
theorem insertMin_def {n : ℕ} (τ : Perm (Fin n)) (j x : Fin (n + 1)) :
    insertMin τ j x = j.succAboveCases 0 (fun i ↦ (τ i).succ) x := rfl

@[simp, grind =] theorem insertMin_apply_self {n : ℕ} (τ : Perm (Fin n)) (j : Fin (n + 1)) :
    insertMin τ j j = 0 := by simp [insertMin]

@[simp, grind =] theorem insertMin_apply_succAbove {n : ℕ} (τ : Perm (Fin n)) (j : Fin (n + 1))
    (i : Fin n) : insertMin τ j (j.succAbove i) = (τ i).succ := by simp [insertMin]

@[simp, grind =] theorem insertMin_symm_zero {n : ℕ} (τ : Perm (Fin n)) (j : Fin (n + 1)) :
    (insertMin τ j).symm 0 = j := by simp [insertMin]

@[simp, grind =] theorem insertMin_symm_succ {n : ℕ} (τ : Perm (Fin n)) (j : Fin (n + 1))
    (v : Fin n) : (insertMin τ j).symm v.succ = j.succAbove (τ.symm v) := by simp [insertMin]

/-- Inserting `0` at position `0` coincides with `prependZero`. -/
theorem insertMin_zero_eq_prependZero {n : ℕ} (τ : Perm (Fin n)) :
    insertMin τ 0 = prependZero τ := by
  ext x
  cases x using Fin.cases with
  | zero => simp
  | succ i =>
    have hs : (0 : Fin (n + 1)).succAbove i = i.succ := congrFun Fin.succAbove_zero i
    have heq : insertMin τ 0 i.succ = prependZero τ i.succ := by
      conv_lhs => rw [← hs]
      rw [insertMin_apply_succAbove, prependZero_succ]
    exact congrArg Fin.val heq

/-- Delete the minimum value `0` at position `ω.symm 0` from `ω : Perm (Fin (n + 1))`, shifting
remaining values down by `1`. -/
@[expose] def deleteMin {n : ℕ} (ω : Perm (Fin (n + 1))) : Perm (Fin n) :=
  let j := ω.symm 0
  have hne_zero : ∀ i : Fin n, ω (j.succAbove i) ≠ 0 := fun i h ↦
    j.succAbove_ne i (ω.injective (h.trans (ω.apply_symm_apply _).symm))
  have hne_j : ∀ v : Fin n, ω.symm v.succ ≠ j := fun v h ↦
    Fin.succ_ne_zero v (ω.symm.injective h)
  { toFun := fun i ↦ (ω (j.succAbove i)).pred (hne_zero i)
    invFun := fun v ↦ (finSuccAboveEquiv j).symm ⟨ω.symm v.succ, hne_j v⟩
    left_inv := fun i ↦ by
      apply (finSuccAboveEquiv j).injective; ext
      simp only [Equiv.apply_symm_apply, finSuccAboveEquiv_apply, Fin.succ_pred,
        Equiv.symm_apply_apply]
    right_inv := fun v ↦ by
      apply Fin.succ_injective
      have hs : j.succAbove ((finSuccAboveEquiv j).symm ⟨ω.symm v.succ, hne_j v⟩) =
          ω.symm v.succ :=
        congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨ω.symm v.succ, hne_j v⟩)
      simp only [Fin.succ_pred, hs, Equiv.apply_symm_apply] }

@[simp, grind =] theorem succ_deleteMin {n : ℕ} (ω : Perm (Fin (n + 1))) (i : Fin n) :
    (deleteMin ω i).succ = ω ((ω.symm 0).succAbove i) := by simp [deleteMin]

/-- Deleting `0` after inserting `0` at position `j` recovers `τ`. -/
@[simp, grind =] theorem deleteMin_insertMin {n : ℕ} (τ : Perm (Fin n)) (j : Fin (n + 1)) :
    deleteMin (insertMin τ j) = τ := by
  ext i
  have h := succ_deleteMin (insertMin τ j) i
  rw [insertMin_symm_zero, insertMin_apply_succAbove] at h
  exact congrArg Fin.val (Fin.succ_injective _ h)

/-- Reinserting `0` at `ω.symm 0` after deleting `0` recovers `ω`. -/
@[simp, grind =] theorem insertMin_deleteMin {n : ℕ} (ω : Perm (Fin (n + 1))) :
    insertMin (deleteMin ω) (ω.symm 0) = ω := by
  ext x
  refine Fin.succAboveCases (ω.symm 0) ?_ (fun i ↦ ?_) x
  · rw [insertMin_apply_self, Equiv.apply_symm_apply]
  · rw [insertMin_apply_succAbove, succ_deleteMin]

/-- Deleting `0` after prepending `0` recovers `τ`. -/
@[simp, grind =] theorem deleteMin_prependZero {n : ℕ} (τ : Perm (Fin n)) :
    deleteMin (prependZero τ) = τ := by
  rw [← insertMin_zero_eq_prependZero, deleteMin_insertMin]

/-- Canonical bijection between permutations of `Fin (n + 1)` fixing `0` and `Perm (Fin n)`. -/
@[expose] def prependZeroEquiv (n : ℕ) : {ω : Perm (Fin (n + 1)) // ω 0 = 0} ≃ Perm (Fin n) where
  toFun ω := deleteMin ω.val
  invFun τ := ⟨prependZero τ, prependZero_zero τ⟩
  left_inv ω := Subtype.ext <| by
    have h0 : ω.val.symm 0 = 0 := (Equiv.symm_apply_eq ω.val).mpr ω.property.symm
    have h := insertMin_deleteMin ω.val
    rwa [h0, insertMin_zero_eq_prependZero] at h
  right_inv τ := deleteMin_prependZero τ

@[simp, grind =] theorem prependZeroEquiv_apply (n : ℕ)
    (ω : {ω : Perm (Fin (n + 1)) // ω 0 = 0}) : prependZeroEquiv n ω = deleteMin ω.val := rfl

@[simp, grind =] theorem coe_prependZeroEquiv_symm (n : ℕ) (τ : Perm (Fin n)) :
    ((prependZeroEquiv n).symm τ : Perm (Fin (n + 1))) = prependZero τ := rfl

end PrependZeroAndMinInsertion

section DirectSum

/-- The direct sum `σ ⊕ τ : Perm (Fin (m + n))` of permutations `σ : Perm (Fin m)` and
`τ : Perm (Fin n)`, acting as `σ` on the lower block `Fin.castAdd n` and as `τ` shifted by `m`
on the upper block `Fin.natAdd m`. -/
@[expose] def directSum {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n)) : Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

/-- Definitional unfolding of `Equiv.Perm.directSum`. -/
theorem directSum_def {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n)) :
    directSum σ τ = finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv) := rfl

@[simp, grind =] theorem directSum_castAdd {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n))
    (i : Fin m) : directSum σ τ (Fin.castAdd n i) = Fin.castAdd n (σ i) := by
  change finSumFinEquiv (Equiv.sumCongr σ τ (finSumFinEquiv.symm (Fin.castAdd n i))) =
    Fin.castAdd n (σ i)
  rw [finSumFinEquiv_symm_apply_castAdd]; rfl

@[simp, grind =] theorem directSum_natAdd {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n))
    (j : Fin n) : directSum σ τ (Fin.natAdd m j) = Fin.natAdd m (τ j) := by
  change finSumFinEquiv (Equiv.sumCongr σ τ (finSumFinEquiv.symm (Fin.natAdd m j))) =
    Fin.natAdd m (τ j)
  rw [finSumFinEquiv_symm_apply_natAdd]; rfl

@[simp, grind =] theorem directSum_symm_castAdd {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n))
    (i : Fin m) : (directSum σ τ).symm (Fin.castAdd n i) = Fin.castAdd n (σ.symm i) :=
  (Equiv.symm_apply_eq _).mpr (by rw [directSum_castAdd, Equiv.apply_symm_apply])

@[simp, grind =] theorem directSum_symm_natAdd {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n))
    (j : Fin n) : (directSum σ τ).symm (Fin.natAdd m j) = Fin.natAdd m (τ.symm j) :=
  (Equiv.symm_apply_eq _).mpr (by rw [directSum_natAdd, Equiv.apply_symm_apply])

/-- Pointwise evaluation of `directSum σ τ` via `Fin.addCases`. -/
theorem directSum_addCases {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n)) (x : Fin (m + n)) :
    directSum σ τ x =
      Fin.addCases (fun i ↦ Fin.castAdd n (σ i)) (fun j ↦ Fin.natAdd m (τ j)) x := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
  · rw [directSum_castAdd, Fin.addCases_left]
  · rw [directSum_natAdd, Fin.addCases_right]

/-- Natural-number value formula for `directSum σ τ` at any index `x : Fin (m + n)`. -/
theorem val_directSum {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n)) (x : Fin (m + n)) :
    ((directSum σ τ) x).val =
      if h : x.val < m then (σ ⟨x.val, h⟩).val
      else m + (τ ⟨x.val - m, by have := x.isLt; omega⟩).val := by
  split_ifs with h
  · have hx : x = Fin.castAdd n ⟨x.val, h⟩ := Fin.ext rfl
    rw [(congrArg (directSum σ τ) hx).trans (directSum_castAdd σ τ ⟨x.val, h⟩)]; rfl
  · have hx : x = Fin.natAdd m ⟨x.val - m, by have := x.isLt; omega⟩ := Fin.ext (by simp; omega)
    rw [(congrArg (directSum σ τ) hx).trans
      (directSum_natAdd σ τ ⟨x.val - m, by have := x.isLt; omega⟩)]; rfl

/-- Every value in the left block of `directSum σ τ` is strictly less than every value in the
right block. -/
theorem directSum_castAdd_lt_natAdd {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n))
    (i : Fin m) (j : Fin n) :
    directSum σ τ (Fin.castAdd n i) < directSum σ τ (Fin.natAdd m j) := by
  rw [directSum_castAdd, directSum_natAdd, Fin.lt_def]
  have hi := (σ i).isLt
  simp only [Fin.val_castAdd, Fin.val_natAdd]; omega

/-- Relative order on the left block of `directSum σ τ` matches that of `σ`. -/
theorem directSum_castAdd_lt_castAdd_iff {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n))
    (i₁ i₂ : Fin m) :
    directSum σ τ (Fin.castAdd n i₁) < directSum σ τ (Fin.castAdd n i₂) ↔ σ i₁ < σ i₂ := by
  rw [directSum_castAdd, directSum_castAdd]
  exact (Fin.strictMono_castAdd n).lt_iff_lt

/-- Relative order on the right block of `directSum σ τ` matches that of `τ`. -/
theorem directSum_natAdd_lt_natAdd_iff {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n))
    (j₁ j₂ : Fin n) :
    directSum σ τ (Fin.natAdd m j₁) < directSum σ τ (Fin.natAdd m j₂) ↔ τ j₁ < τ j₂ := by
  rw [directSum_natAdd, directSum_natAdd]
  exact Fin.natAdd_lt_natAdd_iff m

/-- `directSum (1 : Perm (Fin m)) τ` is strictly monotone on the left block `Fin.castAdd n`. -/
theorem directSum_strictMono_left {m n : ℕ} (τ : Perm (Fin n)) :
    StrictMono (fun i : Fin m ↦ directSum (1 : Perm (Fin m)) τ (Fin.castAdd n i)) :=
  fun _ _ h ↦ by simpa only [directSum_castAdd, Perm.one_apply] using Fin.strictMono_castAdd n h

/-- An entry of `directSum σ τ` lies below `m` iff its index lies below `m`. -/
theorem directSum_lt_left_iff {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n)) (x : Fin (m + n)) :
    ((directSum σ τ) x).val < m ↔ x.val < m := by
  rw [val_directSum]
  split_ifs with h
  · exact iff_of_true (σ ⟨x.val, h⟩).isLt h
  · exact iff_of_false (by omega) h

/-- `directSum` is jointly injective in its two permutation arguments. -/
theorem directSum_inj {m n : ℕ} {σ₁ σ₂ : Perm (Fin m)} {τ₁ τ₂ : Perm (Fin n)} :
    directSum σ₁ τ₁ = directSum σ₂ τ₂ ↔ σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      simpa only [directSum_castAdd, Fin.val_castAdd] using
        congrArg Fin.val (DFunLike.congr_fun h (Fin.castAdd n i))
    · ext j
      have hj := DFunLike.congr_fun h (Fin.natAdd m j)
      simp only [directSum_natAdd, Fin.ext_iff, Fin.val_natAdd] at hj; omega
  · rintro ⟨rfl, rfl⟩; rfl

/-- Taking the direct sum of two identity permutations yields the identity permutation. -/
@[simp, grind =] theorem directSum_one {m n : ℕ} :
    directSum (1 : Perm (Fin m)) (1 : Perm (Fin n)) = 1 := by
  ext x; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x <;> simp

/-- Casting indices from `Fin (1 + n)` to `Fin (n + 1)` sends `prependZero τ` to
`directSum (1 : Perm (Fin 1)) τ`. -/
theorem prependZero_cast_eq_directSum {n : ℕ} (τ : Perm (Fin n)) (x : Fin (1 + n)) :
    prependZero τ (x.cast (Nat.add_comm 1 n)) =
      (directSum (1 : Perm (Fin 1)) τ x).cast (Nat.add_comm 1 n) := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
  · fin_cases i; rfl
  · have hcast : (Fin.natAdd 1 j).cast (Nat.add_comm 1 n) = j.succ := Fin.ext (by simp)
    rw [hcast, prependZero_succ, directSum_natAdd]
    exact Fin.ext (by simp)

private lemma same_block_of_directSum_lt {m n : ℕ} {σ : Perm (Fin m)} {τ : Perm (Fin n)}
    {x y : Fin (m + n)} (hxy : x < y) (hval : directSum σ τ y < directSum σ τ x) :
    (x.val < m ∧ y.val < m) ∨ (m ≤ x.val ∧ m ≤ y.val) := by
  by_cases hx : x.val < m <;> by_cases hy : y.val < m
  · exact Or.inl ⟨hx, hy⟩
  · exfalso
    have hvx : (directSum σ τ x).val < m := (directSum_lt_left_iff σ τ x).mpr hx
    have hvy : ¬ (directSum σ τ y).val < m := (directSum_lt_left_iff σ τ y).not.mpr hy
    have hlt : (directSum σ τ y).val < (directSum σ τ x).val := hval
    omega
  · have hlt : x.val < y.val := hxy; omega
  · exact Or.inr ⟨by omega, by omega⟩

private lemma exists_add_of_directSum_left {m n : ℕ}
    {a b c : Fin (m + n)} (hab : a < b) (hbc : b < c) (ha : a.val < m) (hc : c.val < m) :
    ∃ a' b' c' : Fin m,
      a = Fin.castAdd n a' ∧ b = Fin.castAdd n b' ∧ c = Fin.castAdd n c' ∧
        a' < b' ∧ b' < c' := by
  have h1 : a.val < b.val := hab
  have h2 : b.val < c.val := hbc
  exact ⟨⟨a.val, ha⟩, ⟨b.val, by omega⟩, ⟨c.val, hc⟩, Fin.ext rfl, Fin.ext rfl, Fin.ext rfl,
    hab, hbc⟩

private lemma exists_add_of_directSum_right {m n : ℕ}
    {a b c : Fin (m + n)} (hab : a < b) (hbc : b < c) (ha : m ≤ a.val) (hc : m ≤ c.val) :
    ∃ a' b' c' : Fin n,
      a = Fin.natAdd m a' ∧ b = Fin.natAdd m b' ∧ c = Fin.natAdd m c' ∧
        a' < b' ∧ b' < c' := by
  have h1 : a.val < b.val := hab
  have h2 : b.val < c.val := hbc
  have halt : a.val < m + n := a.isLt
  have hblt : b.val < m + n := b.isLt
  have hclt : c.val < m + n := c.isLt
  exact ⟨⟨a.val - m, by omega⟩, ⟨b.val - m, by omega⟩, ⟨c.val - m, by omega⟩,
    Fin.ext (by simp; omega), Fin.ext (by simp; omega), Fin.ext (by simp; omega),
    Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr (by dsimp; omega)⟩

/-- Direct sum preserves and reflects the Fishburn property. -/
@[grind =] theorem isFishburn_directSum_iff {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n)) :
    (directSum σ τ).IsFishburn ↔ σ.IsFishburn ∧ τ.IsFishburn := by
  rw [isFishburn_iff_forall, isFishburn_iff_forall, isFishburn_iff_forall]
  constructor
  · intro h
    refine ⟨fun i k j hik hkj hji hikv hval ↦ ?_, fun i k j hik hkj hji hikv hval ↦ ?_⟩
    · refine h (Fin.castAdd n i) (Fin.castAdd n k) (Fin.castAdd n j) (by simp [hik])
        ((Fin.strictMono_castAdd n).lt_iff_lt.mpr hkj)
        ((directSum_castAdd_lt_castAdd_iff σ τ j i).mpr hji)
        ((directSum_castAdd_lt_castAdd_iff σ τ i k).mpr hikv) ?_
      simp only [directSum_castAdd, Fin.val_castAdd, hval]
    · refine h (Fin.natAdd m i) (Fin.natAdd m k) (Fin.natAdd m j)
        (by simp [Fin.val_natAdd, hik, Nat.add_assoc])
        ((Fin.natAdd_lt_natAdd_iff m).mpr hkj)
        ((directSum_natAdd_lt_natAdd_iff σ τ j i).mpr hji)
        ((directSum_natAdd_lt_natAdd_iff σ τ i k).mpr hikv) ?_
      simp only [directSum_natAdd, Fin.val_natAdd, hval, Nat.add_assoc]
  · rintro ⟨hσ, hτ⟩ i k j hik hkj hji hikv hval
    have hik_lt : i < k := Fin.lt_def.mpr (by omega)
    rcases same_block_of_directSum_lt (hik_lt.trans hkj) hji with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · obtain ⟨i', k', j', rfl, rfl, rfl, _, hkj'⟩ :=
        exists_add_of_directSum_left hik_lt hkj hi hj
      simp only [Fin.val_castAdd, directSum_castAdd] at hik hji hikv hval
      exact hσ i' k' j' hik hkj' hji hikv hval
    · obtain ⟨i', k', j', rfl, rfl, rfl, _, hkj'⟩ :=
        exists_add_of_directSum_right hik_lt hkj hi hj
      simp only [Fin.val_natAdd, directSum_natAdd, Fin.natAdd_lt_natAdd_iff] at hik hji hikv hval
      exact hτ i' k' j' (by omega) hkj' hji hikv (by omega)

/-- Direct sum preserves and reflects `231`-avoidance. -/
theorem avoidsPattern_directSum_perm231_iff {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n)) :
    (directSum σ τ).AvoidsPattern PatternPerm.perm231 ↔
      σ.AvoidsPattern PatternPerm.perm231 ∧ τ.AvoidsPattern PatternPerm.perm231 := by
  rw [avoidsPattern_perm231_iff, avoidsPattern_perm231_iff, avoidsPattern_perm231_iff]
  constructor
  · intro h
    refine ⟨fun i k j hik hkj ⟨hji, hikv⟩ ↦ ?_, fun i k j hik hkj ⟨hji, hikv⟩ ↦ ?_⟩
    · exact h (Fin.castAdd n i) (Fin.castAdd n k) (Fin.castAdd n j)
        ((Fin.strictMono_castAdd n).lt_iff_lt.mpr hik)
        ((Fin.strictMono_castAdd n).lt_iff_lt.mpr hkj)
        ⟨(directSum_castAdd_lt_castAdd_iff σ τ j i).mpr hji,
          (directSum_castAdd_lt_castAdd_iff σ τ i k).mpr hikv⟩
    · exact h (Fin.natAdd m i) (Fin.natAdd m k) (Fin.natAdd m j)
        ((Fin.natAdd_lt_natAdd_iff m).mpr hik) ((Fin.natAdd_lt_natAdd_iff m).mpr hkj)
        ⟨(directSum_natAdd_lt_natAdd_iff σ τ j i).mpr hji,
          (directSum_natAdd_lt_natAdd_iff σ τ i k).mpr hikv⟩
  · rintro ⟨hσ, hτ⟩ i k j hik hkj ⟨hji, hikv⟩
    rcases same_block_of_directSum_lt (hik.trans hkj) hji with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · obtain ⟨i', k', j', rfl, rfl, rfl, hik', hkj'⟩ :=
        exists_add_of_directSum_left hik hkj hi hj
      rw [directSum_castAdd_lt_castAdd_iff] at hji hikv
      exact hσ i' k' j' hik' hkj' ⟨hji, hikv⟩
    · obtain ⟨i', k', j', rfl, rfl, rfl, hik', hkj'⟩ :=
        exists_add_of_directSum_right hik hkj hi hj
      rw [directSum_natAdd_lt_natAdd_iff] at hji hikv
      exact hτ i' k' j' hik' hkj' ⟨hji, hikv⟩

/-- Direct sum preserves and reflects `321`-avoidance. -/
theorem avoidsPattern_directSum_perm321_iff {m n : ℕ} (σ : Perm (Fin m)) (τ : Perm (Fin n)) :
    (directSum σ τ).AvoidsPattern PatternPerm.perm321 ↔
      σ.AvoidsPattern PatternPerm.perm321 ∧ τ.AvoidsPattern PatternPerm.perm321 := by
  rw [avoidsPattern_perm321_iff, avoidsPattern_perm321_iff, avoidsPattern_perm321_iff]
  constructor
  · intro h
    refine ⟨fun i k j hik hkj ⟨hjk, hki⟩ ↦ ?_, fun i k j hik hkj ⟨hjk, hki⟩ ↦ ?_⟩
    · exact h (Fin.castAdd n i) (Fin.castAdd n k) (Fin.castAdd n j)
        ((Fin.strictMono_castAdd n).lt_iff_lt.mpr hik)
        ((Fin.strictMono_castAdd n).lt_iff_lt.mpr hkj)
        ⟨(directSum_castAdd_lt_castAdd_iff σ τ j k).mpr hjk,
          (directSum_castAdd_lt_castAdd_iff σ τ k i).mpr hki⟩
    · exact h (Fin.natAdd m i) (Fin.natAdd m k) (Fin.natAdd m j)
        ((Fin.natAdd_lt_natAdd_iff m).mpr hik) ((Fin.natAdd_lt_natAdd_iff m).mpr hkj)
        ⟨(directSum_natAdd_lt_natAdd_iff σ τ j k).mpr hjk,
          (directSum_natAdd_lt_natAdd_iff σ τ k i).mpr hki⟩
  · rintro ⟨hσ, hτ⟩ i k j hik hkj ⟨hjk, hki⟩
    rcases same_block_of_directSum_lt (hik.trans hkj) (hjk.trans hki) with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · obtain ⟨i', k', j', rfl, rfl, rfl, hik', hkj'⟩ :=
        exists_add_of_directSum_left hik hkj hi hj
      rw [directSum_castAdd_lt_castAdd_iff] at hjk hki
      exact hσ i' k' j' hik' hkj' ⟨hjk, hki⟩
    · obtain ⟨i', k', j', rfl, rfl, rfl, hik', hkj'⟩ :=
        exists_add_of_directSum_right hik hkj hi hj
      rw [directSum_natAdd_lt_natAdd_iff] at hjk hki
      exact hτ i' k' j' hik' hkj' ⟨hjk, hki⟩

end DirectSum

section Witnesses

/-- There are exactly `15` Fishburn permutations in `S_4` (the fourth Fishburn number is `15`). -/
theorem card_isFishburn_fin4 :
    (Finset.univ.filter fun ω : Perm (Fin 4) ↦ ω.IsFishburn).card = 15 := by decide

/-- The identity permutation on `Fin 4` is Fishburn. -/
theorem isFishburn_one_fin4 : (1 : Perm (Fin 4)).IsFishburn := by decide

/-- The `231` permutation on `Fin 3` is not Fishburn. -/
theorem not_isFishburn_perm231_fin3 :
    ¬ (PatternPerm.perm231.perm : Perm (Fin 3)).IsFishburn := by decide

end Witnesses

end Equiv.Perm

namespace PatternPerm

section FishburnPatternPerm

/-- A `PatternPerm` `π` contains the Fishburn bivincular pattern when its underlying permutation
`π.perm` does. -/
@[expose] def ContainsFishburn (π : PatternPerm) : Prop := π.perm.ContainsFishburn

/-- A `PatternPerm` `π` is Fishburn when it avoids the Fishburn bivincular pattern. -/
@[expose] def IsFishburn (π : PatternPerm) : Prop := ¬ π.ContainsFishburn

/-- Definitional unfolding of `PatternPerm.ContainsFishburn`. -/
theorem containsFishburn_def (π : PatternPerm) :
    π.ContainsFishburn ↔ π.perm.ContainsFishburn := Iff.rfl

/-- Definitional unfolding of `PatternPerm.IsFishburn`. -/
theorem isFishburn_def (π : PatternPerm) : π.IsFishburn ↔ ¬ π.ContainsFishburn := Iff.rfl

@[simp, grind =] theorem isFishburn_iff (π : PatternPerm) :
    π.IsFishburn ↔ ¬ π.ContainsFishburn := Iff.rfl

/-- `PatternPerm.IsFishburn` agrees with `Equiv.Perm.IsFishburn` on `π.perm`. -/
theorem isFishburn_iff_perm (π : PatternPerm) : π.IsFishburn ↔ π.perm.IsFishburn := Iff.rfl

@[simp, grind =] theorem containsFishburn_ofPerm {n : ℕ} (hn : 0 < n) (ω : Equiv.Perm (Fin n)) :
    (ofPerm hn ω).ContainsFishburn ↔ ω.ContainsFishburn := Iff.rfl

@[grind =] theorem isFishburn_ofPerm {n : ℕ} (hn : 0 < n) (ω : Equiv.Perm (Fin n)) :
    (ofPerm hn ω).IsFishburn ↔ ω.IsFishburn := Iff.rfl

/-- Computable `DecidablePred` instance for `PatternPerm.ContainsFishburn`. -/
instance instDecidablePredContainsFishburn : DecidablePred ContainsFishburn :=
  fun π ↦ inferInstanceAs (Decidable π.perm.ContainsFishburn)

/-- Computable `DecidablePred` instance for `PatternPerm.IsFishburn`. -/
instance instDecidablePredIsFishburn : DecidablePred IsFishburn :=
  fun π ↦ inferInstanceAs (Decidable (¬ π.ContainsFishburn))

/-- Every `PatternPerm` of size at most `2` is Fishburn. -/
theorem isFishburn_of_size_le_two {π : PatternPerm} (h : π.size ≤ 2) : π.IsFishburn :=
  Equiv.Perm.isFishburn_of_le_two h π.perm

/-- Every `231`-avoiding `PatternPerm` is Fishburn. -/
theorem isFishburn_of_avoids_perm231 {π : PatternPerm} (h : π.Avoids perm231) : π.IsFishburn :=
  Equiv.Perm.isFishburn_of_avoidsPattern_perm231
    ((Equiv.Perm.avoidsPattern_iff_avoids_ofPerm π.size_pos π.perm perm231).mpr
      (by simpa only [ofPerm_perm] using h))

/-- The pattern `231` is not Fishburn. -/
theorem not_isFishburn_perm231 : ¬ perm231.IsFishburn := by decide

end FishburnPatternPerm

end PatternPerm
