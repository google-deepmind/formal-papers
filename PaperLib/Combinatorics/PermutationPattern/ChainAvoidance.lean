module

public import PaperLib.Combinatorics.PermutationPattern.ArratiaSupermult
public import PaperLib.Combinatorics.PermutationPattern.BursteinConjecture
public import PaperLib.Combinatorics.PermutationPattern.Simple
public import PaperLib.Combinatorics.PermutationPattern.SchroderOrbit
public import PaperLib.Combinatorics.PermutationPattern.Fishburn

/-!
# Chain Pattern Avoidance, Block Sums, and Reverse-Complement Symmetry

Canonical remaining length-4 patterns (`perm3214`, `perm2134`), reverse-complement identities
among length-4 patterns, index characterizations on `PatternPerm` and `Equiv.Perm (Fin n)`,
block-sum operations (`Equiv.Perm.directSum`, `Equiv.Perm.skewSum`, factored onto
`ArratiaSupermult`'s `directSumPerm` and `skewSumPerm`) and length-cast conjugation
(`Equiv.Perm.permCongrCast`) on `Equiv.Perm (Fin n)`, pattern avoidance under `directSum`, the
block decomposition of `312`-avoiding permutations at `ω p = 0`, strong pattern avoidance
(`Equiv.Perm.StronglyAvoids`), chain pattern avoidance (`Equiv.Perm.ChainAvoids`), fixed-zero
stratified counts (`chainAvoidingCount`, `chainAvoidingCountAt`), reverse-complement symmetry of
chain-avoiding counts, and concrete non-vacuity and separation witnesses.

## Main declarations

- **Length-4 patterns and reverse-complement identities**: `PatternPerm.perm3214`,
  `PatternPerm.perm2134`, `PatternPerm.size_perm3214`, `PatternPerm.size_perm2134`,
  `PatternPerm.val_perm_perm3214`, `PatternPerm.val_perm_perm2134`,
  `PatternPerm.revComplement_perm*`, `PatternPerm.perm3214_le_iff`,
  `PatternPerm.avoids_perm3214_iff`, `PatternPerm.perm2314_le_iff`,
  `PatternPerm.avoids_perm2314_iff`, `PatternPerm.perm2134_le_iff`,
  `PatternPerm.avoids_perm2134_iff`, and `Equiv.Perm.containsPattern_perm*_iff` /
  `Equiv.Perm.avoidsPattern_perm*_iff`.
- **Block sums and `312`-avoiding decomposition**: `Equiv.Perm.directSum`,
  `Equiv.Perm.directSum_eq_directSumPerm`, `Equiv.Perm.skewSum`,
  `Equiv.Perm.skewSum_eq_skewSumPerm`, `Equiv.Perm.permCongrCast`,
  `Equiv.Perm.avoidsPattern_perm312_directSum_iff`,
  `Equiv.Perm.avoidsPattern_perm231_directSum_iff`,
  `Equiv.Perm.avoidsPattern_perm321_directSum_iff`,
  `Equiv.Perm.avoidsPattern_perm3214_directSum_iff`,
  `Equiv.Perm.avoidsPattern_perm2314_directSum_iff`,
  `Equiv.Perm.avoidsPerm312_castAdd_lt_of_last_eq_zero`, `Equiv.Perm.avoidsPerm312AtZeroEquiv`,
  `Equiv.Perm.avoidsPerm312AtEquiv`.
- **Strong avoidance, chain avoidance, and reverse-complement symmetry**:
  `Equiv.Perm.StronglyAvoids`, `Equiv.Perm.stronglyAvoids_perm312_directSum_iff`,
  `Equiv.Perm.ChainAvoids`, `Equiv.Perm.chainAvoidingSet`, `Equiv.Perm.chainAvoidingCount`,
  `Equiv.Perm.chainAvoidingSetAt`, `Equiv.Perm.chainAvoidingCountAt`,
  `Equiv.Perm.sum_chainAvoidingCountAt_eq_chainAvoidingCount`, `Equiv.Perm.revComplement_pow`,
  `Equiv.Perm.chainAvoids_map_revComplement_iff`,
  `Equiv.Perm.chainAvoidingEquivRevComplement`, `Equiv.Perm.chainAvoidingCount_map_revComplement`.
-/

public section

private lemma not_exists_quad {α : Type*} [LT α] {P : α → α → α → α → Prop} :
    (¬ ∃ i j k l : α, i < j ∧ j < k ∧ k < l ∧ P i j k l) ↔
      ∀ i j k l : α, i < j → j < k → k < l → ¬ P i j k l :=
  ⟨fun h i j k l hij hjk hkl hp ↦ h ⟨i, j, k, l, hij, hjk, hkl, hp⟩,
   fun h ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ h i j k l hij hjk hkl hp⟩

private lemma exists_quad_rev_iff {n : ℕ} {P : Fin n → Fin n → Fin n → Fin n → Prop} :
    (∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ P i.rev j.rev k.rev l.rev) ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ P l k j i := by
  refine ⟨fun ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ ⟨l.rev, k.rev, j.rev, i.rev,
      Fin.rev_lt_rev.mpr hkl, Fin.rev_lt_rev.mpr hjk, Fin.rev_lt_rev.mpr hij, hp⟩,
    fun ⟨i, j, k, l, hij, hjk, hkl, hp⟩ ↦ ⟨l.rev, k.rev, j.rev, i.rev, Fin.rev_lt_rev.mpr hkl,
      Fin.rev_lt_rev.mpr hjk, Fin.rev_lt_rev.mpr hij, by simpa only [Fin.rev_rev] using hp⟩⟩

/-! ### Remaining length-4 patterns and reverse-complement identities -/

namespace PatternPerm

section ChainPatterns

@[simp, grind =] theorem revComplement_perm1432 : perm1432.revComplement = perm3214 := by decide

@[simp, grind =] theorem revComplement_perm3214 : perm3214.revComplement = perm1432 := by decide

@[simp, grind =] theorem revComplement_perm1423 : perm1423.revComplement = perm2314 := by decide

@[simp, grind =] theorem revComplement_perm2314 : perm2314.revComplement = perm1423 := by decide

@[simp, grind =] theorem revComplement_perm2143 : perm2143.revComplement = perm2143 := by decide

private lemma revComplement_perm_lt_iff (π : PatternPerm) (a b : Fin π.size) :
    π.revComplement.perm a < π.revComplement.perm b ↔ π.perm b.rev < π.perm a.rev := by
  have h : π.revComplement.perm a < π.revComplement.perm b ↔
      (π.perm a.rev).rev < (π.perm b.rev).rev := by
    rw [Fin.lt_def, Fin.lt_def, perm_revComplement_apply, perm_revComplement_apply]
  exact h.trans Fin.rev_lt_rev

private lemma le_revComplement_quad_iff {σ ρ π : PatternPerm} (hrc : ρ.revComplement = σ)
    {P Q : Fin π.size → Fin π.size → Fin π.size → Fin π.size → Prop}
    (hρ : ρ ≤ π.revComplement ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧ P i j k l)
    (hPQ : ∀ i j k l : Fin π.size, P i j k l ↔ Q i.rev j.rev k.rev l.rev) :
    σ ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧ Q l k j i := by
  rw [← hrc, ← le_revComplement_iff, hρ]
  exact (exists_congr fun i ↦ exists_congr fun j ↦ exists_congr fun k ↦
    exists_congr fun l ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ hPQ i j k l).trans exists_quad_rev_iff

/-- `3214` is contained in `π` iff there exist `i < j < k < l` with
`π(k) < π(j) < π(i) < π(l)`. -/
theorem perm3214_le_iff (π : PatternPerm) :
    perm3214 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm k < π.perm j ∧ π.perm j < π.perm i ∧ π.perm i < π.perm l :=
  le_revComplement_quad_iff revComplement_perm1432 (perm1432_le_iff π.revComplement)
    fun _ _ _ _ ↦ by simp only [revComplement_perm_lt_iff]; tauto

theorem avoids_perm3214_iff (π : PatternPerm) :
    π.Avoids perm3214 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm k < π.perm j ∧ π.perm j < π.perm i ∧ π.perm i < π.perm l) :=
  (avoids_iff.trans (perm3214_le_iff π).not).trans not_exists_quad

/-- `2314` is contained in `π` iff there exist `i < j < k < l` with
`π(k) < π(i) < π(j) < π(l)`. -/
theorem perm2314_le_iff (π : PatternPerm) :
    perm2314 ≤ π ↔ ∃ i j k l : Fin π.size, i < j ∧ j < k ∧ k < l ∧
      π.perm k < π.perm i ∧ π.perm i < π.perm j ∧ π.perm j < π.perm l :=
  le_revComplement_quad_iff revComplement_perm1423 (perm1423_le_iff π.revComplement)
    fun _ _ _ _ ↦ by simp only [revComplement_perm_lt_iff]; tauto

theorem avoids_perm2314_iff (π : PatternPerm) :
    π.Avoids perm2314 ↔ ∀ i j k l : Fin π.size, i < j → j < k → k < l →
      ¬ (π.perm k < π.perm i ∧ π.perm i < π.perm j ∧ π.perm j < π.perm l) :=
  (avoids_iff.trans (perm2314_le_iff π).not).trans not_exists_quad

end ChainPatterns

end PatternPerm

namespace Equiv.Perm

open PatternPerm

section ChainPatternIndexCharacterizations

private lemma containsPattern_lift_exists {n : ℕ} {ω : Perm (Fin n)} {π : PatternPerm}
    {P : Fin n → Prop} (hpos : ∀ hn : 0 < n, π ≤ ofPerm hn ω ↔ ∃ i, P i) :
    ω.ContainsPattern π ↔ ∃ i, P i := by
  by_cases hn : 0 < n
  · rw [containsPattern_iff_le_ofPerm hn, hpos hn]
  · exact ⟨fun ⟨h, _⟩ ↦ absurd h hn, fun ⟨i, _⟩ ↦ absurd ((Nat.zero_le _).trans_lt i.isLt) hn⟩

theorem containsPattern_perm3214_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm3214 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω k < ω j ∧ ω j < ω i ∧ ω i < ω l :=
  containsPattern_lift_exists fun hn ↦ perm3214_le_iff (ofPerm hn ω)

theorem avoidsPattern_perm3214_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm3214 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω k < ω j ∧ ω j < ω i ∧ ω i < ω l) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm3214_iff ω).not.trans not_exists_quad)

theorem containsPattern_perm2314_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.ContainsPattern perm2314 ↔
      ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ ω k < ω i ∧ ω i < ω j ∧ ω j < ω l :=
  containsPattern_lift_exists fun hn ↦ perm2314_le_iff (ofPerm hn ω)

theorem avoidsPattern_perm2314_iff {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm2314 ↔
      ∀ i j k l : Fin n, i < j → j < k → k < l → ¬ (ω k < ω i ∧ ω i < ω j ∧ ω j < ω l) :=
  (avoidsPattern_iff _ _).trans ((containsPattern_perm2314_iff ω).not.trans not_exists_quad)

end ChainPatternIndexCharacterizations

/-! ### Direct sum, skew sum, and `312`-avoiding block decomposition -/

section BlockSums

/-- `Fishburn.Equiv.Perm.directSum` agrees with `ArratiaSupermult`'s
`Equiv.Perm.directSumPerm`. -/
theorem directSum_eq_directSumPerm {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m)) :
    σ.directSum τ = σ.directSumPerm τ := by
  rw [directSum_def, directSumPerm_def]

@[grind =] theorem directSum_apply_castAdd {l m : ℕ} (σ : Perm (Fin l))
    (τ : Perm (Fin m)) (i : Fin l) :
    (σ.directSum τ) (Fin.castAdd m i) = Fin.castAdd m (σ i) :=
  directSum_castAdd σ τ i

@[grind =] theorem directSum_apply_natAdd {l m : ℕ} (σ : Perm (Fin l))
    (τ : Perm (Fin m)) (j : Fin m) :
    (σ.directSum τ) (Fin.natAdd l j) = Fin.natAdd l (τ j) :=
  directSum_natAdd σ τ j

theorem directSum_apply_lt {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m))
    {x : Fin (l + m)} (hx : x.val < l) :
    (σ.directSum τ) x = Fin.castAdd m (σ ⟨x.val, hx⟩) := by
  conv_lhs => rw [show x = Fin.castAdd m ⟨x.val, hx⟩ from Fin.ext rfl]
  exact directSum_apply_castAdd σ τ ⟨x.val, hx⟩

theorem directSum_apply_ge {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m))
    {x : Fin (l + m)} (hx : l ≤ x.val) :
    (σ.directSum τ) x = Fin.natAdd l (τ ⟨x.val - l, by omega⟩) := by
  conv_lhs => rw [show x = Fin.natAdd l ⟨x.val - l, by omega⟩ from Fin.ext (by simp; omega)]
  exact directSum_apply_natAdd σ τ ⟨x.val - l, by omega⟩

@[grind =] theorem directSum_one' (l m : ℕ) :
    (1 : Perm (Fin l)).directSum (1 : Perm (Fin m)) = 1 := by
  rw [directSum_eq_directSumPerm, directSumPerm_one]

@[simp, grind =] theorem directSum_mul {l m : ℕ} (σ₁ σ₂ : Perm (Fin l))
    (τ₁ τ₂ : Perm (Fin m)) :
    (σ₁.directSum τ₁) * (σ₂.directSum τ₂) = (σ₁ * σ₂).directSum (τ₁ * τ₂) := by
  simp only [directSum_eq_directSumPerm, directSumPerm_mul]

@[simp, grind =] theorem directSum_pow {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m))
    (k : ℕ) : (σ.directSum τ) ^ k = (σ ^ k).directSum (τ ^ k) := by
  simp only [directSum_eq_directSumPerm, directSumPerm_pow]

theorem directSum_sq {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m)) :
    (σ.directSum τ) ^ 2 = (σ ^ 2).directSum (τ ^ 2) :=
  directSum_pow σ τ 2

@[simp, grind =] theorem directSum_inv {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m)) :
    (σ.directSum τ)⁻¹ = σ⁻¹.directSum τ⁻¹ := by
  simp only [directSum_eq_directSumPerm, directSumPerm_inv]

/-- Direct sum is injective in both summands. -/
theorem directSum_injective {l m : ℕ} :
    Function.Injective2 (directSum (m := l) (n := m)) := by
  intro σ₁ σ₂ τ₁ τ₂ h
  simp only [directSum_eq_directSumPerm] at h
  exact directSumPerm_inj.mp h

/-- Skew sum `σ ⊖ τ : Perm (Fin (l + m))` placing `σ` shifted up by `m` on the first `l`
positions and `τ` on the remaining `m` positions, factored via `ArratiaSupermult`'s
`Equiv.Perm.skewSumPerm`. -/
def skewSum {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m)) : Perm (Fin (l + m)) :=
  σ.skewSumPerm τ

/-- `Equiv.Perm.skewSum` agrees definitionally with `Equiv.Perm.skewSumPerm`. -/
theorem skewSum_eq_skewSumPerm {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m)) :
    σ.skewSum τ = σ.skewSumPerm τ := by rfl

@[simp, grind =] theorem skewSum_apply_castAdd {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m))
    (i : Fin l) : (σ.skewSum τ) (Fin.castAdd m i) = ⟨m + (σ i).val, by omega⟩ :=
  Fin.ext <| by rw [skewSum_eq_skewSumPerm, skewSumPerm_castAdd]; simp [Nat.add_comm]

@[simp, grind =] theorem skewSum_apply_natAdd {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m))
    (j : Fin m) :
    (σ.skewSum τ) (Fin.natAdd l j) = (Fin.castAdd l (τ j)).cast (Nat.add_comm m l) :=
  Fin.ext <| by rw [skewSum_eq_skewSumPerm, skewSumPerm_natAdd]; simp

theorem skewSum_apply_lt {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m))
    {x : Fin (l + m)} (hx : x.val < l) :
    (σ.skewSum τ) x = ⟨m + (σ ⟨x.val, hx⟩).val, by omega⟩ := by
  conv_lhs => rw [show x = Fin.castAdd m ⟨x.val, hx⟩ from Fin.ext rfl]
  exact skewSum_apply_castAdd σ τ ⟨x.val, hx⟩

theorem skewSum_apply_ge {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m))
    {x : Fin (l + m)} (hx : l ≤ x.val) :
    (σ.skewSum τ) x = (Fin.castAdd l (τ ⟨x.val - l, by omega⟩)).cast (Nat.add_comm m l) := by
  conv_lhs => rw [show x = Fin.natAdd l ⟨x.val - l, by omega⟩ from Fin.ext (by simp; omega)]
  exact skewSum_apply_natAdd σ τ ⟨x.val - l, by omega⟩

/-- Skew sum is injective in both summands. -/
theorem skewSum_injective {l m : ℕ} :
    Function.Injective2 (skewSum (l := l) (m := m)) := by
  intro σ₁ σ₂ τ₁ τ₂ h
  simp only [skewSum_eq_skewSumPerm] at h
  exact skewSumPerm_inj.mp h

@[simp, grind =] theorem skewSum_fin_revPerm (l m : ℕ) :
    (Fin.revPerm : Perm (Fin l)).skewSum (Fin.revPerm : Perm (Fin m)) = Fin.revPerm := by
  rw [skewSum_eq_skewSumPerm, skewSumPerm_fin_revPerm]

/-- Squaring the direct sum of `Fin.revPerm` on two blocks yields the identity permutation. -/
theorem directSum_fin_revPerm_sq (l m : ℕ) :
    ((Fin.revPerm : Perm (Fin l)).directSum (Fin.revPerm : Perm (Fin m))) ^ 2 = 1 := by
  have hrev : ∀ k : ℕ, (Fin.revPerm : Perm (Fin k)) ^ 2 = 1 := fun k ↦ by
    ext i; simp [sq, Fin.revPerm_apply]
  rw [directSum_pow, hrev l, hrev m, directSum_one']

/-- Transport of permutations along a length equality `m = n` as a group isomorphism. -/
def permCongrCast {m n : ℕ} (h : m = n) : Perm (Fin m) ≃* Perm (Fin n) :=
  Equiv.permCongrHom (Fin.castOrderIso h).toEquiv

@[simp, grind =] theorem permCongrCast_apply {m n : ℕ} (h : m = n) (ω : Perm (Fin m))
    (j : Fin n) : permCongrCast h ω j = (ω (j.cast h.symm)).cast h := by rfl

@[simp, grind =] theorem permCongrCast_rfl {n : ℕ} (ω : Perm (Fin n)) :
    permCongrCast rfl ω = ω := by ext i; rfl

@[simp, grind =] theorem permCongrCast_symm {m n : ℕ} (h : m = n) :
    (permCongrCast h).symm = permCongrCast h.symm := by rfl

@[simp, grind =] theorem containsPattern_permCongrCast_iff {m n : ℕ} (h : m = n)
    (ω : Perm (Fin m)) (π : PatternPerm) :
    (permCongrCast h ω).ContainsPattern π ↔ ω.ContainsPattern π := by subst h; simp

@[grind =] theorem avoidsPattern_permCongrCast_iff {m n : ℕ} (h : m = n)
    (ω : Perm (Fin m)) (π : PatternPerm) :
    (permCongrCast h ω).AvoidsPattern π ↔ ω.AvoidsPattern π := by subst h; simp

end BlockSums

section DirectSumAvoidance

private lemma avoidsPattern_of_directSum_left {l m : ℕ} {σ : Perm (Fin l)} {τ : Perm (Fin m)}
    {π : PatternPerm} (h : (σ.directSum τ).AvoidsPattern π) : σ.AvoidsPattern π := by
  intro hc; apply h; rw [containsPattern_iff_exists_orderEmbedding] at hc ⊢
  rcases hc with ⟨e, hiso⟩; refine ⟨e.trans (Fin.castAddOrderEmb m), fun i j ↦ ?_⟩
  change (σ.directSum τ) (Fin.castAdd m (e i)) < (σ.directSum τ) (Fin.castAdd m (e j)) ↔
    π.perm i < π.perm j
  rw [directSum_apply_castAdd, directSum_apply_castAdd, (Fin.strictMono_castAdd m).lt_iff_lt]
  exact hiso i j

private lemma avoidsPattern_of_directSum_right {l m : ℕ} {σ : Perm (Fin l)} {τ : Perm (Fin m)}
    {π : PatternPerm} (h : (σ.directSum τ).AvoidsPattern π) : τ.AvoidsPattern π := by
  intro hc; apply h; rw [containsPattern_iff_exists_orderEmbedding] at hc ⊢
  rcases hc with ⟨e, hiso⟩; refine ⟨e.trans (Fin.natAddOrderEmb l), fun i j ↦ ?_⟩
  change (σ.directSum τ) (Fin.natAdd l (e i)) < (σ.directSum τ) (Fin.natAdd l (e j)) ↔
    π.perm i < π.perm j
  rw [directSum_apply_natAdd, directSum_apply_natAdd, Fin.natAdd_lt_natAdd_iff]
  exact hiso i j

private lemma directSum_same_block_of_inv {l m : ℕ} {σ : Perm (Fin l)} {τ : Perm (Fin m)}
    {a b : Fin (l + m)} (hab : a < b) (hinv : (σ.directSum τ) b < (σ.directSum τ) a) :
    b.val < l ∨ l ≤ a.val := by
  by_contra hsplit
  have ha : a.val < l := by have : a.val < b.val := hab; omega
  have hb : l ≤ b.val := by omega
  rw [directSum_apply_lt σ τ ha, directSum_apply_ge σ τ hb] at hinv
  have h1 := (σ ⟨a.val, ha⟩).isLt
  have hlt : (Fin.natAdd l (τ ⟨b.val - l, by omega⟩)).val <
      (Fin.castAdd m (σ ⟨a.val, ha⟩)).val := hinv
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hlt; omega

private lemma containsPattern_of_directSum_emb_lt {l m : ℕ} {σ : Perm (Fin l)} {τ : Perm (Fin m)}
    {π : PatternPerm} (e : Fin π.size ↪o Fin (l + m))
    (hiso : IsOrderIsomorphic (fun t ↦ (σ.directSum τ) (e t)) π.perm)
    (hlt : ∀ t : Fin π.size, (e t).val < l) : σ.ContainsPattern π := by
  rw [containsPattern_iff_exists_orderEmbedding]
  refine ⟨OrderEmbedding.ofStrictMono (fun t ↦ ⟨(e t).val, hlt t⟩)
    (fun _ _ h ↦ e.strictMono h), fun i j ↦ ?_⟩
  have he := hiso i j
  change (σ.directSum τ) (e i) < (σ.directSum τ) (e j) ↔ π.perm i < π.perm j at he
  rw [directSum_apply_lt σ τ (hlt i), directSum_apply_lt σ τ (hlt j),
    (Fin.strictMono_castAdd m).lt_iff_lt] at he; exact he

private lemma containsPattern_of_directSum_emb_ge {l m : ℕ} {σ : Perm (Fin l)} {τ : Perm (Fin m)}
    {π : PatternPerm} (e : Fin π.size ↪o Fin (l + m))
    (hiso : IsOrderIsomorphic (fun t ↦ (σ.directSum τ) (e t)) π.perm)
    (hge : ∀ t : Fin π.size, l ≤ (e t).val) : τ.ContainsPattern π := by
  rw [containsPattern_iff_exists_orderEmbedding]
  refine ⟨OrderEmbedding.ofStrictMono
    (fun t ↦ ⟨(e t).val - l, by have := (e t).isLt; have := hge t; omega⟩)
    (fun a b hab ↦ Fin.lt_def.mpr (by
      have heab : (e a).val < (e b).val := e.strictMono hab
      have ha := hge a; dsimp; omega)), fun i j ↦ ?_⟩
  have he := hiso i j
  change (σ.directSum τ) (e i) < (σ.directSum τ) (e j) ↔ π.perm i < π.perm j at he
  rw [directSum_apply_ge σ τ (hge i), directSum_apply_ge σ τ (hge j),
    Fin.natAdd_lt_natAdd_iff] at he; exact he

private lemma avoidsPattern_directSum_iff_of_last_lt_zero {π : PatternPerm}
    (hlt : π.perm ⟨π.size - 1, Nat.sub_lt π.size_pos one_pos⟩ < π.perm ⟨0, π.size_pos⟩)
    {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m)) :
    (σ.directSum τ).AvoidsPattern π ↔ σ.AvoidsPattern π ∧ τ.AvoidsPattern π := by
  refine ⟨fun h ↦ ⟨avoidsPattern_of_directSum_left h, avoidsPattern_of_directSum_right h⟩,
    fun ⟨hσ, hτ⟩ hc ↦ ?_⟩
  rw [containsPattern_iff_exists_orderEmbedding] at hc; rcases hc with ⟨e, hiso⟩
  let i₀ : Fin π.size := ⟨0, π.size_pos⟩
  let k₀ : Fin π.size := ⟨π.size - 1, Nat.sub_lt π.size_pos one_pos⟩
  have hik : i₀ < k₀ := by
    by_cases h1 : π.size = 1
    · have hi0 : (⟨0, π.size_pos⟩ : Fin π.size) = ⟨π.size - 1, Nat.sub_lt π.size_pos one_pos⟩ :=
        Fin.ext (by simp [h1])
      exact absurd (hi0 ▸ hlt) (lt_irrefl _)
    · exact Fin.lt_def.mpr (by dsimp [i₀, k₀]; have := π.size_pos; omega)
  have hinv : (σ.directSum τ) (e k₀) < (σ.directSum τ) (e i₀) := (hiso k₀ i₀).mpr hlt
  rcases directSum_same_block_of_inv (e.strictMono hik) hinv with hk | hi
  · exact hσ (containsPattern_of_directSum_emb_lt e hiso fun t ↦
      lt_of_le_of_lt (e.monotone (show t ≤ k₀ from Nat.le_pred_of_lt t.isLt)) hk)
  · exact hτ (containsPattern_of_directSum_emb_ge e hiso fun t ↦
      le_trans hi (e.monotone (Fin.le_def.mpr (Nat.zero_le t.val))))

private lemma perm_appendTop_castSucc_lt_castSucc (ρ : PatternPerm) (u v : Fin ρ.size) :
    ρ.appendTop.perm ((Fin.castSucc u).cast (size_appendTop ρ).symm) <
      ρ.appendTop.perm ((Fin.castSucc v).cast (size_appendTop ρ).symm) ↔ ρ.perm u < ρ.perm v := by
  have hu : ((Fin.castSucc u).cast (size_appendTop ρ).symm : Fin ρ.appendTop.size) =
      Fin.castSucc u := Fin.ext rfl
  have hv : ((Fin.castSucc v).cast (size_appendTop ρ).symm : Fin ρ.appendTop.size) =
      Fin.castSucc v := Fin.ext rfl
  rw [hu, hv, perm_appendTop_castSucc, perm_appendTop_castSucc]; exact Fin.castSucc_lt_castSucc_iff

private lemma perm_appendTop_castSucc_lt_last (ρ : PatternPerm) (u : Fin ρ.size) :
    ρ.appendTop.perm ((Fin.castSucc u).cast (size_appendTop ρ).symm) <
      ρ.appendTop.perm ((Fin.last ρ.size).cast (size_appendTop ρ).symm) := by
  have hu : ((Fin.castSucc u).cast (size_appendTop ρ).symm : Fin ρ.appendTop.size) =
      Fin.castSucc u := Fin.ext rfl
  have hl : ((Fin.last ρ.size).cast (size_appendTop ρ).symm : Fin ρ.appendTop.size) =
      Fin.last ρ.size := Fin.ext rfl
  rw [hu, hl, perm_appendTop_castSucc, perm_appendTop_last]; exact Fin.castSucc_lt_last _

private lemma avoidsPattern_appendTop_directSum_iff {ρ : PatternPerm}
    (hlt : ρ.perm ⟨ρ.size - 1, Nat.sub_lt ρ.size_pos one_pos⟩ < ρ.perm ⟨0, ρ.size_pos⟩)
    {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m)) :
    (σ.directSum τ).AvoidsPattern ρ.appendTop ↔
      σ.AvoidsPattern ρ.appendTop ∧ τ.AvoidsPattern ρ.appendTop ∧ (0 < m → σ.AvoidsPattern ρ) := by
  constructor
  · refine fun h ↦ ⟨avoidsPattern_of_directSum_left h, avoidsPattern_of_directSum_right h,
      fun hm hc ↦ h ?_⟩
    rw [containsPattern_iff_exists_orderEmbedding] at hc ⊢; rcases hc with ⟨e, hiso⟩
    let c := (Fin.castOrderIso (size_appendTop ρ)).toOrderEmbedding
    let f : Fin (ρ.size + 1) → Fin (l + m) :=
      Fin.lastCases (Fin.natAdd l ⟨0, hm⟩) (fun t ↦ Fin.castAdd m (e t))
    have hsm : StrictMono f := fun x y hxy ↦
      Fin.lastCases (fun hbad ↦ absurd hbad (not_lt_of_ge (Fin.le_last y)))
        (fun x' ↦ Fin.lastCases (fun _ ↦ by
          have := (e x').isLt; exact Fin.lt_def.mpr (by simp [f]))
          (fun y' hlt' ↦ by
            simp only [f, Fin.lastCases_castSucc, (Fin.strictMono_castAdd m).lt_iff_lt]
            exact e.strictMono (Fin.castSucc_lt_castSucc_iff.mp hlt')) y) x hxy
    refine ⟨c.trans (OrderEmbedding.ofStrictMono f hsm), fun x y ↦ ?_⟩
    change (σ.directSum τ) (f (c x)) < (σ.directSum τ) (f (c y)) ↔
      ρ.appendTop.perm ((c x).cast (size_appendTop ρ).symm) <
        ρ.appendTop.perm ((c y).cast (size_appendTop ρ).symm)
    generalize c x = x₁; generalize c y = y₁
    refine Fin.lastCases (Fin.lastCases (by simp only [lt_self_iff_false]) (fun y' ↦ ?_) y₁)
      (fun x' ↦ Fin.lastCases ?_ (fun y' ↦ ?_) y₁) x₁
    · simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc, directSum_apply_natAdd,
        directSum_apply_castAdd]
      have h1 := (σ (e y')).isLt
      exact iff_of_false (not_lt_of_gt (Fin.lt_def.mpr (by simp; omega)))
        (not_lt_of_gt (perm_appendTop_castSucc_lt_last ρ y'))
    · simp only [f, Fin.lastCases_castSucc, Fin.lastCases_last, directSum_apply_castAdd,
        directSum_apply_natAdd]
      have h1 := (σ (e x')).isLt
      exact iff_of_true (Fin.lt_def.mpr (by simp; omega)) (perm_appendTop_castSucc_lt_last ρ x')
    · simp only [f, Fin.lastCases_castSucc, directSum_apply_castAdd,
        (Fin.strictMono_castAdd m).lt_iff_lt, perm_appendTop_castSucc_lt_castSucc]
      exact hiso x' y'
  · rintro ⟨hσ, hτ, hσρ⟩ hc
    rw [containsPattern_iff_exists_orderEmbedding] at hc; rcases hc with ⟨e, hiso⟩
    let e₁ : Fin (ρ.size + 1) ↪o Fin (l + m) :=
      (Fin.castOrderIso (size_appendTop ρ).symm).toOrderEmbedding.trans e
    have hiso₁ : IsOrderIsomorphic (fun t ↦ (σ.directSum τ) (e₁ t))
        (fun t ↦ ρ.appendTop.perm (t.cast (size_appendTop ρ).symm)) := fun a b ↦ hiso _ _
    let i₀ : Fin (ρ.size + 1) := Fin.castSucc ⟨0, ρ.size_pos⟩
    let k₁ : Fin (ρ.size + 1) := Fin.castSucc ⟨ρ.size - 1, Nat.sub_lt ρ.size_pos one_pos⟩
    have hik : i₀ < k₁ := by
      rw [Fin.castSucc_lt_castSucc_iff]
      by_cases h1 : ρ.size = 1
      · have heq : (⟨0, ρ.size_pos⟩ : Fin ρ.size) =
            ⟨ρ.size - 1, Nat.sub_lt ρ.size_pos one_pos⟩ := Fin.ext (by simp [h1])
        exact absurd (heq ▸ hlt) (lt_irrefl _)
      · exact Fin.lt_def.mpr (by dsimp; have := ρ.size_pos; omega)
    have hlt_perm : ρ.appendTop.perm (k₁.cast (size_appendTop ρ).symm) <
        ρ.appendTop.perm (i₀.cast (size_appendTop ρ).symm) :=
      (perm_appendTop_castSucc_lt_castSucc ρ _ _).mpr hlt
    have hinv : (σ.directSum τ) (e₁ k₁) < (σ.directSum τ) (e₁ i₀) := (hiso₁ k₁ i₀).mpr hlt_perm
    rcases directSum_same_block_of_inv (e₁.strictMono hik) hinv with hk₁ | hi₀
    · have hcast_lt : ∀ t : Fin ρ.size, (e₁ (Fin.castSucc t)).val < l := fun t ↦
        lt_of_le_of_lt (e₁.monotone (Fin.castSucc_le_castSucc_iff.mpr (Nat.le_pred_of_lt t.isLt)))
          hk₁
      by_cases hk₀ : (e₁ (Fin.last ρ.size)).val < l
      · exact hσ (containsPattern_of_directSum_emb_lt e hiso fun t ↦
          lt_of_le_of_lt (e₁.monotone (Fin.le_last (t.cast (size_appendTop ρ)))) hk₀)
      · have hm : 0 < m := by have := (e₁ (Fin.last ρ.size)).isLt; omega
        refine hσρ hm (containsPattern_of_directSum_emb_lt (τ := τ)
          (Fin.castSuccOrderEmb.trans e₁) (fun a b ↦ ?_) hcast_lt)
        exact (hiso₁ (Fin.castSucc a) (Fin.castSucc b)).trans
          (perm_appendTop_castSucc_lt_castSucc ρ a b)
    · exact hτ (containsPattern_of_directSum_emb_ge e hiso fun t ↦
        le_trans hi₀ (e₁.monotone (Fin.le_def.mpr (Nat.zero_le _))))

/-- `σ.directSum τ` avoids `312` iff both `σ` and `τ` avoid `312`. -/
theorem avoidsPattern_perm312_directSum_iff {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m)) :
    (σ.directSum τ).AvoidsPattern perm312 ↔ σ.AvoidsPattern perm312 ∧ τ.AvoidsPattern perm312 :=
  avoidsPattern_directSum_iff_of_last_lt_zero (by decide) σ τ

/-- `σ.directSum τ` avoids `231` iff both `σ` and `τ` avoid `231`. -/
theorem avoidsPattern_perm231_directSum_iff {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m)) :
    (σ.directSum τ).AvoidsPattern perm231 ↔ σ.AvoidsPattern perm231 ∧ τ.AvoidsPattern perm231 :=
  avoidsPattern_directSum_iff_of_last_lt_zero (by decide) σ τ

/-- `σ.directSum τ` avoids `321` iff both `σ` and `τ` avoid `321`. -/
theorem avoidsPattern_perm321_directSum_iff {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m)) :
    (σ.directSum τ).AvoidsPattern perm321 ↔ σ.AvoidsPattern perm321 ∧ τ.AvoidsPattern perm321 :=
  avoidsPattern_directSum_iff_of_last_lt_zero (by decide) σ τ

/-- `σ.directSum τ` avoids `3214` iff `σ` and `τ` avoid `3214` and, when `0 < m`, `σ` avoids
`321`. -/
theorem avoidsPattern_perm3214_directSum_iff {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m)) :
    (σ.directSum τ).AvoidsPattern perm3214 ↔
      σ.AvoidsPattern perm3214 ∧ τ.AvoidsPattern perm3214 ∧ (0 < m → σ.AvoidsPattern perm321) := by
  simpa only [show perm321.appendTop = perm3214 by decide] using
    avoidsPattern_appendTop_directSum_iff (ρ := perm321) (by decide) σ τ

/-- `σ.directSum τ` avoids `2314` iff `σ` and `τ` avoid `2314` and, when `0 < m`, `σ` avoids
`231`. -/
theorem avoidsPattern_perm2314_directSum_iff {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m)) :
    (σ.directSum τ).AvoidsPattern perm2314 ↔
      σ.AvoidsPattern perm2314 ∧ τ.AvoidsPattern perm2314 ∧ (0 < m → σ.AvoidsPattern perm231) := by
  simpa only [show perm231.appendTop = perm2314 by decide] using
    avoidsPattern_appendTop_directSum_iff (ρ := perm231) (by decide) σ τ

end DirectSumAvoidance

section BlockDecomposition312

/-- If `ω : Perm (Fin ((a + 1) + b))` avoids `312` and maps `Fin.castAdd b (Fin.last a)` to `0`,
then every index in the lower block `{0, ..., a}` takes a value `< a + 1` and every index in the
upper block `{a + 1, ..., a + b}` takes a value `≥ a + 1`. -/
theorem avoidsPerm312_castAdd_lt_of_last_eq_zero {a b : ℕ} {ω : Perm (Fin ((a + 1) + b))}
    (hω : ω.AvoidsPattern perm312) (h0 : ω (Fin.castAdd b (Fin.last a)) = 0) :
    (∀ i : Fin (a + 1), (ω (Fin.castAdd b i)).val < a + 1) ∧
      (∀ j : Fin b, a + 1 ≤ (ω (Fin.natAdd (a + 1) j)).val) := by
  let p₀ : Fin ((a + 1) + b) := Fin.castAdd b (Fin.last a)
  have hno_cross : ∀ (i : Fin (a + 1)) (j : Fin b),
      a + 1 ≤ (ω (Fin.castAdd b i)).val → (ω (Fin.natAdd (a + 1) j)).val < a + 1 → False := by
    intro i j hi hj
    have hine : i ≠ Fin.last a := fun h ↦ by
      subst h; rw [show Fin.castAdd b (Fin.last a) = p₀ from rfl, h0] at hi; simp at hi
    have hip : Fin.castAdd b i < p₀ :=
      (Fin.strictMono_castAdd b).lt_iff_lt.mpr (lt_of_le_of_ne (Fin.le_last i) hine)
    have hpj : p₀ < Fin.natAdd (a + 1) j := Fin.lt_def.mpr (by simp [p₀]; omega)
    have hp_lt_j : ω p₀ < ω (Fin.natAdd (a + 1) j) := by
      rw [h0]; exact Fin.pos_iff_ne_zero.mpr fun h ↦ hpj.ne (ω.injective (h0.trans h.symm))
    exact (avoidsPattern_perm312_iff ω).mp hω _ _ _ hip hpj ⟨hp_lt_j, Fin.lt_def.mpr (by omega)⟩
  have hleft : ∀ i : Fin (a + 1), (ω (Fin.castAdd b i)).val < a + 1 := by
    intro i; by_contra! hi
    have hj : ∀ j : Fin b, a + 1 ≤ (ω (Fin.natAdd (a + 1) j)).val := fun j ↦ by
      by_contra! hj'; exact hno_cross i j hi hj'
    let f : Option (Fin b) → Fin b := fun x ↦ match x with
      | none => ⟨(ω (Fin.castAdd b i)).val - (a + 1), by have := (ω (Fin.castAdd b i)).isLt; omega⟩
      | some j => ⟨(ω (Fin.natAdd (a + 1) j)).val - (a + 1),
          by have := (ω (Fin.natAdd (a + 1) j)).isLt; omega⟩
    have hf_inj : Function.Injective f := by
      rintro (j₁ | j₁) (j₂ | j₂) hfeq
      · rfl
      · have hv := congrArg Fin.val hfeq; dsimp [f] at hv; have := hj j₂
        have heq := congrArg Fin.val (ω.injective (Fin.ext (by omega :
          (ω (Fin.castAdd b i)).val = (ω (Fin.natAdd (a + 1) j₂)).val)))
        simp only [Fin.val_castAdd, Fin.val_natAdd] at heq; omega
      · have hv := congrArg Fin.val hfeq; dsimp [f] at hv; have := hj j₁
        have heq := congrArg Fin.val (ω.injective (Fin.ext (by omega :
          (ω (Fin.natAdd (a + 1) j₁)).val = (ω (Fin.castAdd b i)).val)))
        simp only [Fin.val_natAdd, Fin.val_castAdd] at heq; omega
      · have hv := congrArg Fin.val hfeq; dsimp [f] at hv; have := hj j₁; have := hj j₂
        exact congrArg some <| Fin.ext <| by
          have := congrArg Fin.val (ω.injective (Fin.ext (by omega :
            (ω (Fin.natAdd (a + 1) j₁)).val = (ω (Fin.natAdd (a + 1) j₂)).val)))
          simp only [Fin.val_natAdd, Nat.add_left_cancel_iff] at this; exact this
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_option, Fintype.card_fin] at hcard; omega
  refine ⟨hleft, fun j ↦ ?_⟩; by_contra! hj
  let g : Fin (a + 1) → Fin (a + 1) := fun i ↦ ⟨(ω (Fin.castAdd b i)).val, hleft i⟩
  have hg_inj : Function.Injective g := fun i₁ i₂ heq ↦ Fin.ext <| by
    have hv := congrArg Fin.val heq
    simpa only [Fin.val_castAdd] using congrArg Fin.val (ω.injective (Fin.ext hv))
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hg_inj ⟨(ω (Fin.natAdd (a + 1) j)).val, hj⟩
  have hv := congrArg Fin.val hi
  have heq := congrArg Fin.val (ω.injective (Fin.ext hv))
  simp only [Fin.val_castAdd, Fin.val_natAdd] at heq; omega

private lemma symm_castAdd_lt_of_forall_lt {a b : ℕ} {ω : Perm (Fin ((a + 1) + b))}
    (hleft : ∀ i : Fin (a + 1), (ω (Fin.castAdd b i)).val < a + 1) :
    (∀ y : Fin (a + 1), (ω.symm (Fin.castAdd b y)).val < a + 1) ∧
      (∀ y : Fin b, a + 1 ≤ (ω.symm (Fin.natAdd (a + 1) y)).val) := by
  let g : Fin (a + 1) → Fin (a + 1) := fun i ↦ ⟨(ω (Fin.castAdd b i)).val, hleft i⟩
  have hg_inj : Function.Injective g := fun i₁ i₂ heq ↦ Fin.ext <| by
    have hv := congrArg Fin.val heq
    simpa only [Fin.val_castAdd] using congrArg Fin.val (ω.injective (Fin.ext hv))
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Finite.surjective_of_injective hg_inj y
    have hv := congrArg Fin.val hi
    have hω : ω (Fin.castAdd b i) = Fin.castAdd b y := Fin.ext hv
    rw [(Equiv.symm_apply_eq ω).mpr hω.symm]; exact i.isLt
  · by_contra! hlt
    let z : Fin (a + 1) := ⟨(ω.symm (Fin.natAdd (a + 1) y)).val, hlt⟩
    have hz : Fin.castAdd b z = ω.symm (Fin.natAdd (a + 1) y) := Fin.ext rfl
    have hω := congrArg Fin.val (congrArg ω hz)
    rw [Equiv.apply_symm_apply] at hω; have := hleft z
    simp only [Fin.val_natAdd] at hω; omega

private lemma directSum_blocks_eq {a b : ℕ} {ω : Perm (Fin ((a + 1) + b))}
    {σ : Perm (Fin (a + 1))} {τ : Perm (Fin b)}
    (hσ : ∀ i : Fin (a + 1), (σ i).val = (ω (Fin.castAdd b i)).val)
    (hτ : ∀ j : Fin b, (τ j).val = (ω (Fin.natAdd (a + 1) j)).val - (a + 1))
    (hright : ∀ j : Fin b, a + 1 ≤ (ω (Fin.natAdd (a + 1) j)).val) : σ.directSum τ = ω := by
  ext x; by_cases hx : x.val < a + 1
  · rw [directSum_apply_lt _ _ hx]; exact hσ ⟨x.val, hx⟩
  · rw [directSum_apply_ge _ _ (not_lt.mp hx)]
    have hxlt := x.isLt; have hr := hright ⟨x.val - (a + 1), by omega⟩
    have hnat : Fin.natAdd (a + 1) ⟨x.val - (a + 1), by omega⟩ = x := Fin.ext (by simp; omega)
    have hτ' := hτ ⟨x.val - (a + 1), by omega⟩
    simp only [Fin.val_natAdd, hτ']; rw [hnat] at hr ⊢; omega

/-- Block decomposition of `312`-avoiding permutations of `Fin ((a + 1) + b)` mapping
`Fin.castAdd b (Fin.last a)` to `0` into `(σ, τ)` with `ω = σ ⊕ τ`. -/
def avoidsPerm312AtZeroEquiv (a b : ℕ) :
    {ω : Perm (Fin ((a + 1) + b)) //
      ω.AvoidsPattern perm312 ∧ ω (Fin.castAdd b (Fin.last a)) = 0} ≃
      {σ : Perm (Fin (a + 1)) // σ.AvoidsPattern perm312 ∧ σ (Fin.last a) = 0} ×
        {τ : Perm (Fin b) // τ.AvoidsPattern perm312} where
  toFun ω :=
    let hblocks := avoidsPerm312_castAdd_lt_of_last_eq_zero ω.property.1 ω.property.2
    have hsymm : (∀ y : Fin (a + 1), (ω.val.symm (Fin.castAdd b y)).val < a + 1) ∧
        (∀ y : Fin b, a + 1 ≤ (ω.val.symm (Fin.natAdd (a + 1) y)).val) := by
      exact symm_castAdd_lt_of_forall_lt hblocks.1
    let σ : Perm (Fin (a + 1)) :=
      { toFun := fun i ↦ ⟨(ω.val (Fin.castAdd b i)).val, hblocks.1 i⟩
        invFun := fun y ↦ ⟨(ω.val.symm (Fin.castAdd b y)).val, hsymm.1 y⟩
        left_inv := fun i ↦ Fin.ext <| by
          have h : Fin.castAdd b ⟨(ω.val (Fin.castAdd b i)).val, hblocks.1 i⟩ =
              ω.val (Fin.castAdd b i) := Fin.ext rfl
          dsimp only; rw [h, Equiv.symm_apply_apply]; rfl
        right_inv := fun y ↦ Fin.ext <| by
          have h : Fin.castAdd b ⟨(ω.val.symm (Fin.castAdd b y)).val, hsymm.1 y⟩ =
              ω.val.symm (Fin.castAdd b y) := Fin.ext rfl
          dsimp only; rw [h, Equiv.apply_symm_apply]; rfl }
    let τ : Perm (Fin b) :=
      { toFun := fun j ↦ ⟨(ω.val (Fin.natAdd (a + 1) j)).val - (a + 1),
          by have := (ω.val (Fin.natAdd (a + 1) j)).isLt; have := j.isLt; omega⟩
        invFun := fun y ↦ ⟨(ω.val.symm (Fin.natAdd (a + 1) y)).val - (a + 1),
          by have := (ω.val.symm (Fin.natAdd (a + 1) y)).isLt; have := y.isLt; omega⟩
        left_inv := fun j ↦ Fin.ext <| by
          have hj := hblocks.2 j
          have h : Fin.natAdd (a + 1) ⟨(ω.val (Fin.natAdd (a + 1) j)).val - (a + 1),
              by have := (ω.val (Fin.natAdd (a + 1) j)).isLt; have := j.isLt; omega⟩ =
              ω.val (Fin.natAdd (a + 1) j) := Fin.ext (by simp; omega)
          dsimp only; rw [h, Equiv.symm_apply_apply]; simp
        right_inv := fun y ↦ Fin.ext <| by
          have hy := hsymm.2 y
          have h : Fin.natAdd (a + 1) ⟨(ω.val.symm (Fin.natAdd (a + 1) y)).val - (a + 1),
              by have := (ω.val.symm (Fin.natAdd (a + 1) y)).isLt; have := y.isLt; omega⟩ =
              ω.val.symm (Fin.natAdd (a + 1) y) := Fin.ext (by simp; omega)
          dsimp only; rw [h, Equiv.apply_symm_apply]; simp }
    have hds : σ.directSum τ = ω.val := by
      exact directSum_blocks_eq (fun _ ↦ rfl) (fun _ ↦ rfl) hblocks.2
    have hboth := (avoidsPattern_perm312_directSum_iff σ τ).mp (hds.symm ▸ ω.property.1)
    have hσ0 : σ (Fin.last a) = 0 := Fin.ext (by
      change (ω.val (Fin.castAdd b (Fin.last a))).val =
          (0 : Fin (a + 1)).val; rw [ω.property.2]; rfl)
    (⟨σ, hboth.1, hσ0⟩, ⟨τ, hboth.2⟩)
  invFun p := ⟨p.1.val.directSum p.2.val,
    (avoidsPattern_perm312_directSum_iff p.1.val p.2.val).mpr ⟨p.1.property.1, p.2.property⟩,
    by rw [directSum_apply_castAdd, p.1.property.2]; rfl⟩
  left_inv ω := by
    exact Subtype.ext <| directSum_blocks_eq (fun _ ↦ rfl) (fun _ ↦ rfl)
      (avoidsPerm312_castAdd_lt_of_last_eq_zero ω.property.1 ω.property.2).2
  right_inv p := Prod.ext (Subtype.ext (by ext i; simp)) (Subtype.ext (by ext j; simp))

@[simp] theorem avoidsPerm312AtZeroEquiv_symm_apply (a b : ℕ)
    (p : {σ : Perm (Fin (a + 1)) // σ.AvoidsPattern perm312 ∧ σ (Fin.last a) = 0} ×
      {τ : Perm (Fin b) // τ.AvoidsPattern perm312}) :
    ((avoidsPerm312AtZeroEquiv a b).symm p).val = p.1.val.directSum p.2.val := by rfl

@[simp] theorem avoidsPerm312AtZeroEquiv_apply_fst_val (a b : ℕ)
    (ω : {ω : Perm (Fin ((a + 1) + b)) //
      ω.AvoidsPattern perm312 ∧ ω (Fin.castAdd b (Fin.last a)) = 0}) (i : Fin (a + 1)) :
    ((avoidsPerm312AtZeroEquiv a b ω).1.val i).val = (ω.val (Fin.castAdd b i)).val := by rfl

@[simp] theorem avoidsPerm312AtZeroEquiv_apply_snd_val (a b : ℕ)
    (ω : {ω : Perm (Fin ((a + 1) + b)) //
      ω.AvoidsPattern perm312 ∧ ω (Fin.castAdd b (Fin.last a)) = 0}) (j : Fin b) :
    ((avoidsPerm312AtZeroEquiv a b ω).2.val j).val =
        (ω.val (Fin.natAdd (a + 1) j)).val - (a + 1) := by
  rfl

/-- Block decomposition of `312`-avoiding permutations of `Fin n` mapping `p : Fin n` to `0`. -/
def avoidsPerm312AtEquiv (n : ℕ) (p : Fin n) :
    {ω : Perm (Fin n) // ω.AvoidsPattern perm312 ∧ ω p = ⟨0, p.pos⟩} ≃
      {σ : Perm (Fin (p.val + 1)) // σ.AvoidsPattern perm312 ∧ σ (Fin.last p.val) = 0} ×
        {τ : Perm (Fin (n - 1 - p.val)) // τ.AvoidsPattern perm312} :=
  have hn : (p.val + 1) + (n - 1 - p.val) = n := by have := p.isLt; omega
  let eCast : {ω : Perm (Fin n) // ω.AvoidsPattern perm312 ∧ ω p = ⟨0, p.pos⟩} ≃
      {ω : Perm (Fin ((p.val + 1) + (n - 1 - p.val))) //
        ω.AvoidsPattern perm312 ∧ ω (Fin.castAdd (n - 1 - p.val) (Fin.last p.val)) = 0} :=
    { toFun := fun ω ↦ ⟨permCongrCast hn.symm ω.val,
        (avoidsPattern_permCongrCast_iff hn.symm ω.val perm312).mpr ω.property.1, Fin.ext <| by
          simp only [permCongrCast_apply, Fin.val_cast]
          rw [show (Fin.castAdd (n - 1 - p.val) (Fin.last p.val)).cast hn = p from Fin.ext rfl,
            ω.property.2]; rfl⟩
      invFun := fun ω ↦ ⟨permCongrCast hn ω.val,
        (avoidsPattern_permCongrCast_iff hn ω.val perm312).mpr ω.property.1, Fin.ext <| by
          simp only [permCongrCast_apply, Fin.val_cast]
          rw [show p.cast hn.symm = Fin.castAdd (n - 1 - p.val) (Fin.last p.val) from Fin.ext rfl,
            ω.property.2]; rfl⟩
      left_inv := fun ω ↦ Subtype.ext <| by ext i; simp
      right_inv := fun ω ↦ Subtype.ext <| by ext i; simp }
  eCast.trans (avoidsPerm312AtZeroEquiv p.val (n - 1 - p.val))

@[simp] theorem avoidsPerm312AtEquiv_symm_apply (n : ℕ) (p : Fin n)
    (x : {σ : Perm (Fin (p.val + 1)) // σ.AvoidsPattern perm312 ∧ σ (Fin.last p.val) = 0} ×
      {τ : Perm (Fin (n - 1 - p.val)) // τ.AvoidsPattern perm312}) :
    ((avoidsPerm312AtEquiv n p).symm x).val =
      permCongrCast (by have := p.isLt; omega : (p.val + 1) + (n - 1 - p.val) = n)
        (x.1.val.directSum x.2.val) := by rfl

end BlockDecomposition312

/-! ### Strong pattern avoidance, chain avoidance, and reverse-complement symmetry -/

section ChainAvoidance

/-- A permutation `ω : Perm (Fin n)` strongly avoids `π` when both `ω` and `ω ^ 2` avoid `π`. -/
def StronglyAvoids {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) : Prop :=
  ω.AvoidsPattern π ∧ (ω ^ 2).AvoidsPattern π

theorem stronglyAvoids_def {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    ω.StronglyAvoids π ↔ ω.AvoidsPattern π ∧ (ω ^ 2).AvoidsPattern π := Iff.rfl

@[simp, grind =] theorem stronglyAvoids_iff {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    ω.StronglyAvoids π ↔ ω.AvoidsPattern π ∧ (ω ^ 2).AvoidsPattern π := Iff.rfl

/-- Computable decidability of `Equiv.Perm.StronglyAvoids`. -/
instance instDecidableStronglyAvoids {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    Decidable (ω.StronglyAvoids π) :=
  inferInstanceAs (Decidable (ω.AvoidsPattern π ∧ (ω ^ 2).AvoidsPattern π))

/-- Direct sum preserves strong avoidance of `312`. -/
theorem stronglyAvoids_perm312_directSum_iff {l m : ℕ} (σ : Perm (Fin l)) (τ : Perm (Fin m)) :
    (σ.directSum τ).StronglyAvoids perm312 ↔
      σ.StronglyAvoids perm312 ∧ τ.StronglyAvoids perm312 := by
  simp only [stronglyAvoids_iff, directSum_pow, avoidsPattern_perm312_directSum_iff]; tauto

@[grind =] theorem stronglyAvoids_permCongrCast_iff {m n : ℕ} (h : m = n)
    (ω : Perm (Fin m)) (π : PatternPerm) :
    (permCongrCast h ω).StronglyAvoids π ↔ ω.StronglyAvoids π := by subst h; simp

/-- A permutation `ω : Perm (Fin n)` chain-avoids a list `S = [S₀, S₁, ...]` of pattern finsets
when `ω ^ (i + 1)` avoids every `π ∈ S[i]` for each `i < S.length`. -/
def ChainAvoids {n : ℕ} (ω : Perm (Fin n)) (S : List (Finset PatternPerm)) : Prop :=
  ∀ i : Fin S.length, ∀ π ∈ S[i], (ω ^ (i.val + 1)).AvoidsPattern π

theorem chainAvoids_def {n : ℕ} (ω : Perm (Fin n)) (S : List (Finset PatternPerm)) :
    ω.ChainAvoids S ↔ ∀ i : Fin S.length, ∀ π ∈ S[i], (ω ^ (i.val + 1)).AvoidsPattern π :=
  Iff.rfl

/-- Computable decidability of `Equiv.Perm.ChainAvoids`. -/
instance instDecidableChainAvoids {n : ℕ} (ω : Perm (Fin n)) (S : List (Finset PatternPerm)) :
    Decidable (ω.ChainAvoids S) :=
  inferInstanceAs (Decidable (∀ i : Fin S.length, ∀ π ∈ S[i], (ω ^ (i.val + 1)).AvoidsPattern π))

@[simp] theorem chainAvoids_nil {n : ℕ} (ω : Perm (Fin n)) : ω.ChainAvoids [] :=
  fun i ↦ Fin.elim0 i

/-- Characterization of `ChainAvoids` on a cons list `A :: S`. -/
theorem chainAvoids_cons {n : ℕ} (ω : Perm (Fin n)) (A : Finset PatternPerm)
    (S : List (Finset PatternPerm)) :
    ω.ChainAvoids (A :: S) ↔
      (∀ π ∈ A, ω.AvoidsPattern π) ∧
        ∀ i : Fin S.length, ∀ π ∈ S[i], (ω ^ (i.val + 2)).AvoidsPattern π := by
  rw [chainAvoids_def]
  refine ⟨fun h ↦ ⟨by simpa using h 0, fun i ↦ h i.succ⟩, fun ⟨h0, hS⟩ i ↦ ?_⟩
  refine Fin.cases ?_ (fun j ↦ hS j) i
  simpa using h0

/-- Characterization of `ChainAvoids` on a two-element list `[A, B]`. -/
theorem chainAvoids_pair_iff {n : ℕ} (ω : Perm (Fin n)) (A B : Finset PatternPerm) :
    ω.ChainAvoids [A, B] ↔
      (∀ π ∈ A, ω.AvoidsPattern π) ∧ (∀ π ∈ B, (ω ^ 2).AvoidsPattern π) := by
  rw [chainAvoids_cons]; simp

/-- Strong avoidance of `π` is chain avoidance of `[{π}, {π}]`. -/
theorem stronglyAvoids_iff_chainAvoids {n : ℕ} (ω : Perm (Fin n)) (π : PatternPerm) :
    ω.StronglyAvoids π ↔ ω.ChainAvoids [{π}, {π}] := by simp [chainAvoids_pair_iff]

@[simp, grind =] theorem chainAvoids_permCongrCast_iff {m n : ℕ} (h : m = n)
    (ω : Perm (Fin m)) (S : List (Finset PatternPerm)) :
    (permCongrCast h ω).ChainAvoids S ↔ ω.ChainAvoids S := by subst h; simp

/-- The finset of all permutations in `Perm (Fin n)` chain-avoiding `S`. -/
def chainAvoidingSet (n : ℕ) (S : List (Finset PatternPerm)) : Finset (Perm (Fin n)) :=
  Finset.univ.filter (fun ω ↦ ω.ChainAvoids S)

@[simp, grind =] theorem mem_chainAvoidingSet {n : ℕ} {S : List (Finset PatternPerm)}
    {ω : Perm (Fin n)} : ω ∈ chainAvoidingSet n S ↔ ω.ChainAvoids S := by simp [chainAvoidingSet]

/-- The number of permutations in `Perm (Fin n)` chain-avoiding `S`. -/
def chainAvoidingCount (n : ℕ) (S : List (Finset PatternPerm)) : ℕ :=
  (chainAvoidingSet n S).card

theorem chainAvoidingCount_def (n : ℕ) (S : List (Finset PatternPerm)) :
    chainAvoidingCount n S = (chainAvoidingSet n S).card := by rfl

/-- The finset of permutations in `Perm (Fin n)` chain-avoiding `S` and sending `i` to `0`. -/
def chainAvoidingSetAt (n : ℕ) (i : Fin n) (S : List (Finset PatternPerm)) :
    Finset (Perm (Fin n)) :=
  (chainAvoidingSet n S).filter (fun ω ↦ ω i = ⟨0, i.pos⟩)

@[simp, grind =] theorem mem_chainAvoidingSetAt {n : ℕ} {i : Fin n}
    {S : List (Finset PatternPerm)} {ω : Perm (Fin n)} :
    ω ∈ chainAvoidingSetAt n i S ↔ ω.ChainAvoids S ∧ ω i = ⟨0, i.pos⟩ := by
  simp [chainAvoidingSetAt]

/-- The number of permutations in `Perm (Fin n)` chain-avoiding `S` and sending `i` to `0`. -/
def chainAvoidingCountAt (n : ℕ) (i : Fin n) (S : List (Finset PatternPerm)) : ℕ :=
  (chainAvoidingSetAt n i S).card

theorem chainAvoidingCountAt_def (n : ℕ) (i : Fin n) (S : List (Finset PatternPerm)) :
    chainAvoidingCountAt n i S = (chainAvoidingSetAt n i S).card := by rfl

/-- For positive `n`, `chainAvoidingCount n S` stratifies by the preimage `i` of `0`. -/
theorem sum_chainAvoidingCountAt_eq_chainAvoidingCount {n : ℕ} (hn : 0 < n)
    (S : List (Finset PatternPerm)) :
    ∑ i : Fin n, chainAvoidingCountAt n i S = chainAvoidingCount n S := by
  rw [chainAvoidingCount_def]
  have hfib := Finset.card_eq_sum_card_fiberwise (s := chainAvoidingSet n S)
    (t := (Finset.univ : Finset (Fin n))) (f := fun ω : Perm (Fin n) ↦ ω.symm ⟨0, hn⟩)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [hfib]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg Finset.card ?_
  ext ω; simp only [chainAvoidingSetAt, Finset.mem_filter, Equiv.symm_apply_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩⟩

/-- Conjugation by `Fin.revPerm` commutes with taking powers. -/
theorem revComplement_pow {n : ℕ} (ω : Perm (Fin n)) (k : ℕ) :
    (Fin.revPerm * ω * Fin.revPerm) ^ k = Fin.revPerm * ω ^ k * Fin.revPerm := by
  have hrev2 : (Fin.revPerm : Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i; simp [Equiv.Perm.mul_apply, Fin.revPerm_apply]
  induction k with
  | zero => simp [hrev2]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]; simp only [mul_assoc]
    rw [← mul_assoc Fin.revPerm Fin.revPerm, hrev2, one_mul]

/-- Reverse-complement (`ω ↦ Fin.revPerm * ω * Fin.revPerm`) transports chain avoidance by mapping
`Finset.image PatternPerm.revComplement` over `S`. -/
theorem chainAvoids_map_revComplement_iff {n : ℕ} (ω : Perm (Fin n))
    (S : List (Finset PatternPerm)) :
    ω.ChainAvoids (S.map (Finset.image PatternPerm.revComplement)) ↔
      (Fin.revPerm * ω * Fin.revPerm).ChainAvoids S := by
  rw [chainAvoids_def, chainAvoids_def]
  constructor
  · intro h i π hπ
    rw [revComplement_pow, avoidsPattern_revComplement_iff]
    refine h (i.cast (List.length_map _).symm) π.revComplement ?_
    change π.revComplement ∈ (S.map (Finset.image PatternPerm.revComplement))[i.val]'_
    rw [List.getElem_map]
    exact Finset.mem_image_of_mem PatternPerm.revComplement hπ
  · intro h i π hπ
    have hπ' : π ∈ (S[i.val]'(by simpa using i.isLt)).image PatternPerm.revComplement := by
      rwa [← List.getElem_map (f := Finset.image PatternPerm.revComplement)]
    rcases Finset.mem_image.mp hπ' with ⟨ρ, hρ, rfl⟩
    have hi := h ⟨i.val, by simpa using i.isLt⟩ ρ hρ
    rwa [revComplement_pow, avoidsPattern_revComplement_iff] at hi

/-- Reverse-complement induces a bijection between `S`-chain-avoiding permutations and
`(S.map (Finset.image PatternPerm.revComplement))`-chain-avoiding permutations. -/
def chainAvoidingEquivRevComplement (n : ℕ) (S : List (Finset PatternPerm)) :
    {ω : Perm (Fin n) // ω ∈ chainAvoidingSet n S} ≃
      {ω : Perm (Fin n) // ω ∈ chainAvoidingSet n (S.map (Finset.image PatternPerm.revComplement))}
    where
  toFun ω := ⟨Fin.revPerm * ω.val * Fin.revPerm, mem_chainAvoidingSet.mpr <| by
    have h := (chainAvoids_map_revComplement_iff (Fin.revPerm * ω.val * Fin.revPerm) S).mpr
    have hinv : Fin.revPerm * (Fin.revPerm * ω.val * Fin.revPerm) * Fin.revPerm = ω.val := by
      ext i; simp [Equiv.Perm.mul_apply, Fin.revPerm_apply]
    rw [hinv] at h; exact h (mem_chainAvoidingSet.mp ω.property)⟩
  invFun ω := ⟨Fin.revPerm * ω.val * Fin.revPerm, mem_chainAvoidingSet.mpr <|
    (chainAvoids_map_revComplement_iff ω.val S).mp (mem_chainAvoidingSet.mp ω.property)⟩
  left_inv ω := Subtype.ext (by ext i; simp [Equiv.Perm.mul_apply, Fin.revPerm_apply])
  right_inv ω := Subtype.ext (by ext i; simp [Equiv.Perm.mul_apply, Fin.revPerm_apply])

@[simp] theorem chainAvoidingEquivRevComplement_apply (n : ℕ) (S : List (Finset PatternPerm))
    (ω : {ω : Perm (Fin n) // ω ∈ chainAvoidingSet n S}) :
    (chainAvoidingEquivRevComplement n S ω).val = Fin.revPerm * ω.val * Fin.revPerm := by rfl

@[simp] theorem chainAvoidingEquivRevComplement_symm_apply (n : ℕ) (S : List (Finset PatternPerm))
    (ω : {ω : Perm (Fin n) //
      ω ∈ chainAvoidingSet n (S.map (Finset.image PatternPerm.revComplement))}) :
    ((chainAvoidingEquivRevComplement n S).symm ω).val = Fin.revPerm * ω.val * Fin.revPerm := by rfl

/-- Reverse-complement preserves chain-avoidance counts for every length `n` and list `S`. -/
theorem chainAvoidingCount_map_revComplement (n : ℕ) (S : List (Finset PatternPerm)) :
    chainAvoidingCount n (S.map (Finset.image PatternPerm.revComplement)) =
      chainAvoidingCount n S := by
  rw [chainAvoidingCount_def, chainAvoidingCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (chainAvoidingEquivRevComplement n S)).symm
end ChainAvoidance
end Equiv.Perm
/-! ### Non-vacuity and separation witnesses -/
section ChainAvoidanceWitnesses

namespace PatternPerm

example :
    perm3214 ≠ perm2134 ∧
      (perm3214.perm : Equiv.Perm (Fin 4)).ContainsPattern perm3214 ∧
      (perm3214.perm : Equiv.Perm (Fin 4)).AvoidsPattern perm2134 ∧
      (perm2134.perm : Equiv.Perm (Fin 4)).ContainsPattern perm2134 ∧
      (perm2134.perm : Equiv.Perm (Fin 4)).AvoidsPattern perm3214 ∧
      ofPerm (by decide : 0 < 4)
        ((perm321.perm : Equiv.Perm (Fin 3)).directSum (1 : Equiv.Perm (Fin 1))) = perm3214 ∧
      ¬ ((perm321.perm : Equiv.Perm (Fin 3)).directSum (1 : Equiv.Perm (Fin 1))).AvoidsPattern
        perm3214 := by
  decide

end PatternPerm

namespace Equiv.Perm

open PatternPerm

example :
    (Equiv.swap (0 : Fin 2) 1).directSum (1 : Perm (Fin 2)) ≠
        (Equiv.swap (0 : Fin 2) 1).skewSum (1 : Perm (Fin 2)) ∧
      ((Equiv.swap (0 : Fin 2) 1).directSum (1 : Perm (Fin 2))).AvoidsPattern PatternPerm.perm312 ∧
      ((Equiv.swap (0 : Fin 2) 1).skewSum (1 : Perm (Fin 2))).ContainsPattern
        PatternPerm.perm312 := by
  refine ⟨fun h ↦ ?_, by decide, ?_⟩
  · have h0 := congrArg (fun ω : Perm (Fin 4) ↦ (ω 0).val) h
    have hL : (((Equiv.swap (0 : Fin 2) 1).directSum (1 : Perm (Fin 2))) 0).val = 1 := by decide
    have hR : (((Equiv.swap (0 : Fin 2) 1).skewSum (1 : Perm (Fin 2))) 0).val = 3 := by
      rw [show (0 : Fin 4) = Fin.castAdd 2 0 from by decide, skewSum_apply_castAdd]; decide
    omega
  · rw [containsPattern_perm312_iff]
    refine ⟨0, 2, 3, by decide, by decide, ?_⟩
    have h0 : ((Equiv.swap (0 : Fin 2) 1).skewSum (1 : Perm (Fin 2))) 0 = 3 := by
      rw [show (0 : Fin 4) = Fin.castAdd 2 0 from by decide, skewSum_apply_castAdd]; decide
    have h2 : ((Equiv.swap (0 : Fin 2) 1).skewSum (1 : Perm (Fin 2))) 2 = 0 := by
      rw [show (2 : Fin 4) = Fin.natAdd 2 (0 : Fin 2) from by decide, skewSum_apply_natAdd]; decide
    have h3 : ((Equiv.swap (0 : Fin 2) 1).skewSum (1 : Perm (Fin 2))) 3 = 1 := by
      rw [show (3 : Fin 4) = Fin.natAdd 2 (1 : Fin 2) from by decide, skewSum_apply_natAdd]; decide
    rw [h0, h2, h3]; exact ⟨by decide, by decide⟩

example :
    (PatternPerm.perm231.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm312 ∧
      ¬ (PatternPerm.perm231.perm : Perm (Fin 3)).StronglyAvoids PatternPerm.perm312 ∧
      (PatternPerm.perm312.perm : Perm (Fin 3)).AvoidsPattern PatternPerm.perm231 ∧
      ¬ (PatternPerm.perm312.perm : Perm (Fin 3)).StronglyAvoids PatternPerm.perm231 ∧
      (PatternPerm.perm231.perm : Perm (Fin 3)).ChainAvoids
        [{PatternPerm.perm312}, {PatternPerm.perm231}] ∧
      ¬ (PatternPerm.perm231.perm : Perm (Fin 3)).ChainAvoids
        [{PatternPerm.perm312}, {PatternPerm.perm312}] ∧
      chainAvoidingCount 3 [{PatternPerm.perm312}, {PatternPerm.perm312}] = 4 ∧
      chainAvoidingCountAt 3 0 [{PatternPerm.perm312}, {PatternPerm.perm312}] = 2 ∧
      chainAvoidingCountAt 3 1 [{PatternPerm.perm312}, {PatternPerm.perm312}] = 1 ∧
      chainAvoidingCountAt 3 2 [{PatternPerm.perm312}, {PatternPerm.perm312}] = 1 ∧
      chainAvoidingCount 4 [{PatternPerm.perm1432}, {PatternPerm.perm2143}] =
        chainAvoidingCount 4 [{PatternPerm.perm3214}, {PatternPerm.perm2143}] := by
  decide

end Equiv.Perm

end ChainAvoidanceWitnesses
