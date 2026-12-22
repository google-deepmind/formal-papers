module

public import PaperLib.Combinatorics.PermutationPattern.Basic
public import PaperLib.Combinatorics.PermutationPattern.Baxter

/-!
# Skew Sum, Sum-Irreducibility, and West's Schröder Enumeration of Separable Permutations

Algebraic and enumerative theory of the skew sum (`PatternPerm.skewSum`, $\sigma \ominus \tau$),
sum-reducibility and skew-reducibility (`IsSumReducible`, `IsSumIrreducible`, `IsSkewReducible`,
`IsSkewIrreducible`), canonical unique component-split bijections (`sumFirstSplitEquiv`,
`sumLastSplitEquiv`, `skewFirstSplitEquiv`), the Bose–Buss–Lubiw structure theorem equating
`{2413, 3142}`-avoiding permutations with permutations generated from `1` under `⊕` and `⊖`, the
4-case separable partition, and West's enumeration of separable permutations by `Nat.largeSchroder`.

## Main declarations

- **Skew sum and dihedral dualities**: `PatternPerm.skewSum`, `PatternPerm.size_skewSum`,
  `PatternPerm.perm_skewSum_castAdd`, `PatternPerm.perm_skewSum_natAdd`,
  `PatternPerm.val_perm_skewSum`, `PatternPerm.skewSum_eq_complement_directSum`,
  `PatternPerm.complement_directSum`, `PatternPerm.complement_skewSum`,
  `PatternPerm.reverse_directSum`, `PatternPerm.reverse_skewSum`,
  `PatternPerm.revComplement_skewSum`, `PatternPerm.inv_skewSum`, `PatternPerm.skewSum_mono`,
  `PatternPerm.skewSum_assoc`, `PatternPerm.isSeparablePerm_directSum_iff`,
  `PatternPerm.isSeparablePerm_skewSum_iff`.
- **Sum-irreducibility, skew-irreducibility, and unique splits**:
  `PatternPerm.IsSumReducible`, `PatternPerm.IsSumIrreducible`, `PatternPerm.IsSkewReducible`,
  `PatternPerm.IsSkewIrreducible`, `Equiv.Perm.IsSumReducible`, `Equiv.Perm.IsSumIrreducible`,
  `PatternPerm.isSumReducible_iff_exists_directSum`,
  `PatternPerm.isSkewReducible_iff_exists_skewSum`,
  `PatternPerm.not_isSumReducible_and_isSkewReducible`, dihedral `@[simp]` laws,
  `PatternPerm.existsUnique_directSum_left_irreducible`, `PatternPerm.sumFirstSplitEquiv`,
  `PatternPerm.sumFirstSplitEquiv_directSum`, `PatternPerm.directSum_sumFirstSplitEquiv`,
  `PatternPerm.sumLastSplitEquiv`, `PatternPerm.sumLastSplitEquiv_directSum`,
  `PatternPerm.directSum_sumLastSplitEquiv`, `PatternPerm.skewFirstSplitEquiv`,
  `PatternPerm.skewFirstSplitEquiv_skewSum`, `PatternPerm.skewSum_skewFirstSplitEquiv`.
- **Bose–Buss–Lubiw structure theorem and 4-case partition**:
  `PatternPerm.InductivelySeparable`,
  `PatternPerm.isSumReducible_or_isSkewReducible_of_isSeparablePerm`,
  `PatternPerm.inductivelySeparable_iff_isSeparablePerm`,
  `PatternPerm.isSkewIrreducible_iff_eq_perm1_or_isSumReducible_of_isSeparablePerm`,
  `PatternPerm.isSumIrreducible_iff_eq_perm1_or_isSkewReducible_of_isSeparablePerm`,
  `PatternPerm.isSumIrreducible_iff_reverse_isSumReducible_of_isSeparablePerm`,
  `PatternPerm.isSumIrreducible_iff_complement_isSumReducible_of_isSeparablePerm`,
  `PatternPerm.isSumIrreducible_perm2413`, `PatternPerm.isSumIrreducible_reverse_perm2413`,
  `PatternPerm.isSumIrreducible_complement_perm2413`.
- **Finite sets and West's Schröder enumeration**:
  `PatternPerm.separablePermsOfSize`, `PatternPerm.irrSeparablePermsOfSize`,
  `PatternPerm.redSeparablePermsOfSize`,
  `PatternPerm.card_irrSeparablePermsOfSize_eq_card_redSeparablePermsOfSize`,
  `PatternPerm.card_separablePermsOfSize`, `Equiv.Perm.card_isSeparablePerm`.

## References

* Joanna N. Chen, Sergey Kitaev, Philip B. Zhang, *Distributions of statistics on separable
  permutations*, arXiv:2404.18517 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PatternPerm

/-! ### Skew sum, dihedral dualities, and separability closure -/

section SkewSum

/-- The skew sum `σ ⊖ τ` of two permutations, placing `σ` shifted up by `τ.size` on `< σ.size` and
`τ` on `≥ σ.size`. -/
@[expose] def skewSum (σ τ : PatternPerm) : PatternPerm :=
  ofPerm (Nat.add_pos_left σ.size_pos τ.size)
    (finSumFinEquiv.symm.trans ((Equiv.sumCongr σ.perm τ.perm).trans
      ((Equiv.sumComm (Fin σ.size) (Fin τ.size)).trans
        (finSumFinEquiv.trans (finCongr (Nat.add_comm τ.size σ.size))))))

theorem skewSum_def (σ τ : PatternPerm) :
    σ.skewSum τ = ofPerm (Nat.add_pos_left σ.size_pos τ.size)
      (finSumFinEquiv.symm.trans ((Equiv.sumCongr σ.perm τ.perm).trans
        ((Equiv.sumComm (Fin σ.size) (Fin τ.size)).trans
          (finSumFinEquiv.trans (finCongr (Nat.add_comm τ.size σ.size)))))) := rfl

@[simp, grind =] theorem size_skewSum (σ τ : PatternPerm) :
    (σ.skewSum τ).size = σ.size + τ.size := rfl

/-- Evaluation of `σ ⊖ τ` on the left block `Fin.castAdd τ.size i`. -/
@[grind =] theorem perm_skewSum_castAdd (σ τ : PatternPerm) (i : Fin σ.size) :
    (σ.skewSum τ).perm (Fin.castAdd τ.size i) = Fin.addNat (σ.perm i) τ.size := by
  ext; change (finCongr (Nat.add_comm τ.size σ.size) (finSumFinEquiv (Equiv.sumComm _ _
    (Equiv.sumCongr σ.perm τ.perm (finSumFinEquiv.symm (Fin.castAdd τ.size i)))))).val =
    (σ.perm i).val + τ.size
  rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]; simp [Nat.add_comm]

/-- Evaluation of `σ ⊖ τ` on the right block `Fin.natAdd σ.size j`. -/
@[grind =] theorem perm_skewSum_natAdd (σ τ : PatternPerm) (j : Fin τ.size) :
    (σ.skewSum τ).perm (Fin.natAdd σ.size j) =
      Fin.castLE (Nat.le_add_left τ.size σ.size) (τ.perm j) := by
  ext; change (finCongr (Nat.add_comm τ.size σ.size) (finSumFinEquiv (Equiv.sumComm _ _
    (Equiv.sumCongr σ.perm τ.perm (finSumFinEquiv.symm (Fin.natAdd σ.size j)))))).val =
    (τ.perm j).val
  rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]; simp

/-- Value formula for `(σ.skewSum τ).perm x` in `ℕ`. -/
@[grind =] theorem val_perm_skewSum (σ τ : PatternPerm) (x : Fin (σ.skewSum τ).size) :
    ((σ.skewSum τ).perm x).val =
      if h : x.val < σ.size then (σ.perm ⟨x.val, h⟩).val + τ.size
      else (τ.perm ⟨x.val - σ.size,
        by have := x.isLt; simp only [size_skewSum] at this; omega⟩).val := by
  have hxlt : x.val < σ.size + τ.size := x.isLt
  split_ifs with h
  · rw [(congrArg (σ.skewSum τ).perm (Fin.ext rfl : x = Fin.castAdd τ.size ⟨x.val, h⟩)).trans
      (perm_skewSum_castAdd σ τ ⟨x.val, h⟩), Fin.val_addNat]
  · have hx : x = Fin.natAdd σ.size ⟨x.val - σ.size, by omega⟩ := Fin.ext (by simp; omega)
    rw [(congrArg (σ.skewSum τ).perm hx).trans
      (perm_skewSum_natAdd σ τ ⟨x.val - σ.size, by omega⟩), Fin.val_castLE]

/-- Skew sum is conjugate to direct sum under value complement: `σ ⊖ τ = (σᶜ ⊕ τᶜ)ᶜ`. -/
theorem skewSum_eq_complement_directSum (σ τ : PatternPerm) :
    σ.skewSum τ = (σ.complement.directSum τ.complement).complement := by
  have hsz : (σ.skewSum τ).size = (σ.complement.directSum τ.complement).complement.size := rfl
  refine eq_of_size_eq hsz fun x ↦ ?_
  have hx : x.val < σ.size + τ.size := x.isLt
  let y : Fin (σ.complement.directSum τ.complement).size := x.cast hsz
  have hrc : (((σ.complement.directSum τ.complement).complement).perm (x.cast hsz)).val =
      σ.size + τ.size - (((σ.complement.directSum τ.complement).perm y).val + 1) :=
    (congrArg Fin.val (perm_complement_apply (σ.complement.directSum τ.complement) y)).trans
      (Fin.val_rev _)
  have hdl : ((σ.complement.directSum τ.complement).perm y).val < σ.size + τ.size :=
    ((σ.complement.directSum τ.complement).perm y).isLt
  have hyval : y.val = x.val := rfl
  rw [val_perm_skewSum, hrc, val_perm_directSum σ.complement τ.complement y]
  by_cases h : x.val < σ.size
  · have hy : y.val < σ.complement.size := h
    rw [dite_eq_left h, dite_eq_left hy]
    have h1 : (σ.complement.perm ⟨y.val, hy⟩).val = σ.size - ((σ.perm ⟨x.val, h⟩).val + 1) :=
      (congrArg Fin.val (perm_complement_apply σ ⟨x.val, h⟩)).trans (Fin.val_rev _)
    have := (σ.perm ⟨x.val, h⟩).isLt; omega
  · have hy : ¬ y.val < σ.complement.size := h
    rw [dite_eq_right h, dite_eq_right hy]
    have hcs : σ.complement.size = σ.size := rfl; have hct : τ.complement.size = τ.size := rfl
    have h1 : (τ.complement.perm ⟨y.val - σ.complement.size, by
        have := y.isLt; simp only [size_directSum, size_complement] at this; omega⟩).val =
      τ.size - ((τ.perm ⟨x.val - σ.size, by omega⟩).val + 1) :=
      (congrArg Fin.val (perm_complement_apply τ ⟨x.val - σ.size, by omega⟩)).trans (Fin.val_rev _)
    have := (τ.perm ⟨x.val - σ.size, by omega⟩).isLt; omega

/-- Complement exchanges skew sum and direct sum: `(σ ⊖ τ)ᶜ = σᶜ ⊕ τᶜ`. -/
@[simp, grind =] theorem complement_skewSum (σ τ : PatternPerm) :
    (σ.skewSum τ).complement = σ.complement.directSum τ.complement := by
  rw [skewSum_eq_complement_directSum, complement_complement]

/-- Complement exchanges direct sum and skew sum: `(σ ⊕ τ)ᶜ = σᶜ ⊖ τᶜ`. -/
@[simp, grind =] theorem complement_directSum (σ τ : PatternPerm) :
    (σ.directSum τ).complement = σ.complement.skewSum τ.complement := by
  rw [skewSum_eq_complement_directSum, complement_complement, complement_complement]

/-- Reversal reverses summands and exchanges direct sum with skew sum: `(σ ⊕ τ)ʳ = τʳ ⊖ σʳ`. -/
@[simp, grind =] theorem reverse_directSum (σ τ : PatternPerm) :
    (σ.directSum τ).reverse = τ.reverse.skewSum σ.reverse := by
  have hsz : (σ.directSum τ).reverse.size = (τ.reverse.skewSum σ.reverse).size := by
    simp [Nat.add_comm]
  refine eq_of_size_eq hsz fun x ↦ ?_
  have hx : x.val < σ.size + τ.size := x.isLt
  let x' : Fin (σ.directSum τ).size := ⟨x.val, hx⟩
  let y : Fin (τ.reverse.skewSum σ.reverse).size := x.cast hsz
  have hL : ((σ.directSum τ).reverse.perm x).val = ((σ.directSum τ).perm x'.rev).val :=
    congrArg Fin.val (perm_reverse_apply (σ.directSum τ) x')
  have hxrev : x'.rev.val = σ.size + τ.size - (x.val + 1) := Fin.val_rev x'
  have hyval : y.val = x.val := rfl
  have htr : τ.reverse.size = τ.size := rfl; have hsr : σ.reverse.size = σ.size := rfl
  rw [hL, val_perm_directSum σ τ x'.rev, val_perm_skewSum τ.reverse σ.reverse y]
  by_cases h2 : x.val < τ.size
  · have h1 : ¬ x'.rev.val < σ.size := by omega
    have h2' : y.val < τ.reverse.size := h2
    rw [dite_eq_right h1, dite_eq_left h2']
    have hrev : (⟨x'.rev.val - σ.size, by
        have := x'.rev.isLt; simp only [size_directSum] at this; omega⟩ : Fin τ.size) =
        (⟨x.val, h2⟩ : Fin τ.size).rev :=
      Fin.ext (by change x'.rev.val - σ.size = τ.size - (x.val + 1); omega)
    have hr : (τ.reverse.perm ⟨y.val, h2'⟩).val = (τ.perm (⟨x.val, h2⟩ : Fin τ.size).rev).val :=
      congrArg Fin.val (perm_reverse_apply τ ⟨x.val, h2⟩)
    rw [hr, ← hrev, hsr, Nat.add_comm]
  · have h1 : x'.rev.val < σ.size := by omega
    have h2' : ¬ y.val < τ.reverse.size := h2
    rw [dite_eq_left h1, dite_eq_right h2']
    have hrev : (⟨x'.rev.val, h1⟩ : Fin σ.size) = (⟨x.val - τ.size, by omega⟩ : Fin σ.size).rev :=
      Fin.ext (by change x'.rev.val = σ.size - (x.val - τ.size + 1); omega)
    have hidx : (⟨y.val - τ.reverse.size, by
        have := y.isLt; simp only [size_skewSum, size_reverse] at this
        omega⟩ : Fin σ.reverse.size) = ⟨x.val - τ.size, by omega⟩ := Fin.ext rfl
    have hr : (σ.reverse.perm ⟨x.val - τ.size, by omega⟩).val =
        (σ.perm (⟨x.val - τ.size, by omega⟩ : Fin σ.size).rev).val :=
      congrArg Fin.val (perm_reverse_apply σ ⟨x.val - τ.size, by omega⟩)
    rw [hidx, hr, ← hrev]

/-- Reversal reverses summands and exchanges skew sum with direct sum: `(σ ⊖ τ)ʳ = τʳ ⊕ σʳ`. -/
@[simp, grind =] theorem reverse_skewSum (σ τ : PatternPerm) :
    (σ.skewSum τ).reverse = τ.reverse.directSum σ.reverse := by
  simpa only [reverse_reverse] using (congrArg reverse (reverse_directSum τ.reverse σ.reverse)).symm

private lemma revComplement_directSum_aux (σ τ : PatternPerm) :
    (σ.directSum τ).revComplement = τ.revComplement.directSum σ.revComplement := by
  rw [revComplement_def, reverse_directSum, complement_skewSum, ← revComplement_def,
    ← revComplement_def]

/-- Reverse-complement reverses the order of summands in a skew sum: `(σ ⊖ τ)ʳᶜ = τʳᶜ ⊖ σʳᶜ`. -/
@[simp, grind =] theorem revComplement_skewSum (σ τ : PatternPerm) :
    (σ.skewSum τ).revComplement = τ.revComplement.skewSum σ.revComplement := by
  rw [revComplement_def, reverse_skewSum, complement_directSum, ← revComplement_def,
    ← revComplement_def]

attribute [simp, grind =] inv_directSum

/-- Inversion reverses the order of summands in a skew sum: `(σ ⊖ τ)⁻¹ = τ⁻¹ ⊖ σ⁻¹`. -/
@[simp, grind =] theorem inv_skewSum (σ τ : PatternPerm) :
    (σ.skewSum τ).inv = τ.inv.skewSum σ.inv := by
  rw [skewSum_eq_complement_directSum, inv_complement, inv_directSum, inv_complement,
    inv_complement, reverse_directSum, reverse_reverse, reverse_reverse]

/-- The left summand is contained in the skew sum. -/
theorem le_skewSum_left (σ τ : PatternPerm) : σ ≤ σ.skewSum τ := by
  rw [skewSum_eq_complement_directSum, le_complement_iff]; exact le_directSum_left _ _

/-- The right summand is contained in the skew sum. -/
theorem le_skewSum_right (σ τ : PatternPerm) : τ ≤ σ.skewSum τ := by
  rw [skewSum_eq_complement_directSum, le_complement_iff]; exact le_directSum_right _ _

/-- Skew sum is monotone in both arguments. -/
theorem skewSum_mono {σ₁ σ₂ τ₁ τ₂ : PatternPerm} (hσ : σ₁ ≤ σ₂) (hτ : τ₁ ≤ τ₂) :
    σ₁.skewSum τ₁ ≤ σ₂.skewSum τ₂ := by
  rw [skewSum_eq_complement_directSum, skewSum_eq_complement_directSum, le_complement_iff,
    complement_complement]
  exact directSum_mono (complementOrderIso.le_iff_le.mpr hσ) (complementOrderIso.le_iff_le.mpr hτ)

/-- Skew sum of permutations is associative. -/
theorem skewSum_assoc (σ τ ρ : PatternPerm) :
    (σ.skewSum τ).skewSum ρ = σ.skewSum (τ.skewSum ρ) := by
  simp only [skewSum_eq_complement_directSum, complement_complement, directSum_assoc]

private lemma directSum_perm_lt_of_cut {σ τ : PatternPerm}
    {x y : Fin (σ.directSum τ).size} (hx : x.val < σ.size) (hy : σ.size ≤ y.val) :
    (σ.directSum τ).perm x < (σ.directSum τ).perm y := by
  rw [Fin.lt_def, val_perm_directSum, val_perm_directSum, dite_eq_left hx,
    dite_eq_right (not_lt.mpr hy)]
  have := (σ.perm ⟨x.val, hx⟩).isLt; omega

private lemma directSum_lt_left_iff {σ τ : PatternPerm} {x y : Fin (σ.directSum τ).size}
    (hx : x.val < σ.size) (hy : y.val < σ.size) :
    (σ.directSum τ).perm x < (σ.directSum τ).perm y ↔ σ.perm ⟨x.val, hx⟩ < σ.perm ⟨y.val, hy⟩ := by
  rw [Fin.lt_def, Fin.lt_def, val_perm_directSum, val_perm_directSum, dite_eq_left hx,
    dite_eq_left hy]

private lemma directSum_lt_right_iff {σ τ : PatternPerm} {x y : Fin (σ.directSum τ).size}
    (hx : σ.size ≤ x.val) (hy : σ.size ≤ y.val) :
    (σ.directSum τ).perm x < (σ.directSum τ).perm y ↔
      τ.perm ⟨x.val - σ.size, by have := x.isLt; simp only [size_directSum] at this; omega⟩ <
        τ.perm ⟨y.val - σ.size, by have := y.isLt; simp only [size_directSum] at this; omega⟩ := by
  rw [Fin.lt_def, Fin.lt_def, val_perm_directSum, val_perm_directSum,
    dite_eq_right (not_lt.mpr hx), dite_eq_right (not_lt.mpr hy), Nat.add_lt_add_iff_left]

@[simp, grind =] theorem perm2413_le_directSum_iff (σ τ : PatternPerm) :
    perm2413 ≤ σ.directSum τ ↔ perm2413 ≤ σ ∨ perm2413 ≤ τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h ↦ h.trans (le_directSum_left σ τ))
    (fun h ↦ h.trans (le_directSum_right σ τ))⟩
  rcases (perm2413_le_iff (σ.directSum τ)).mp h with ⟨i, j, k, l, hij, hjk, hkl, hki, hil, hlj⟩
  by_cases hi : i.val < σ.size
  · have hk : k.val < σ.size := by
      by_contra hge; exact lt_asymm hki (directSum_perm_lt_of_cut hi (not_lt.mp hge))
    have hj : j.val < σ.size := lt_trans hjk hk
    have hl : l.val < σ.size := by
      by_contra hge; exact lt_asymm hlj (directSum_perm_lt_of_cut hj (not_lt.mp hge))
    exact Or.inl ((perm2413_le_iff σ).mpr ⟨⟨i.val, hi⟩, ⟨j.val, hj⟩, ⟨k.val, hk⟩, ⟨l.val, hl⟩,
      hij, hjk, hkl, (directSum_lt_left_iff hk hi).mp hki, (directSum_lt_left_iff hi hl).mp hil,
      (directSum_lt_left_iff hl hj).mp hlj⟩)
  · have hi' : σ.size ≤ i.val := not_lt.mp hi
    have hj' : σ.size ≤ j.val := le_trans hi' (le_of_lt hij)
    have hk' : σ.size ≤ k.val := le_trans hj' (le_of_lt hjk)
    have hl' : σ.size ≤ l.val := le_trans hk' (le_of_lt hkl)
    have hlt_l : l.val < σ.size + τ.size := l.isLt
    have hij_v : i.val < j.val := hij; have hjk_v : j.val < k.val := hjk
    have hkl_v : k.val < l.val := hkl
    exact Or.inr ((perm2413_le_iff τ).mpr
      ⟨⟨i.val - σ.size, by omega⟩, ⟨j.val - σ.size, by omega⟩,
       ⟨k.val - σ.size, by omega⟩, ⟨l.val - σ.size, by omega⟩,
       Fin.lt_def.mpr (by dsimp only; omega), Fin.lt_def.mpr (by dsimp only; omega),
       Fin.lt_def.mpr (by dsimp only; omega),
       (directSum_lt_right_iff hk' hi').mp hki, (directSum_lt_right_iff hi' hl').mp hil,
       (directSum_lt_right_iff hl' hj').mp hlj⟩)

@[simp, grind =] theorem perm3142_le_directSum_iff (σ τ : PatternPerm) :
    perm3142 ≤ σ.directSum τ ↔ perm3142 ≤ σ ∨ perm3142 ≤ τ := by
  rw [← inv_perm2413, ← le_inv_iff, inv_directSum, perm2413_le_directSum_iff, le_inv_iff,
    le_inv_iff]

@[simp, grind =] theorem perm2413_le_skewSum_iff (σ τ : PatternPerm) :
    perm2413 ≤ σ.skewSum τ ↔ perm2413 ≤ σ ∨ perm2413 ≤ τ := by
  rw [skewSum_eq_complement_directSum, le_complement_iff, complement_perm2413,
    perm3142_le_directSum_iff, ← complement_perm2413, le_complement_iff, le_complement_iff,
    complement_complement]

@[simp, grind =] theorem perm3142_le_skewSum_iff (σ τ : PatternPerm) :
    perm3142 ≤ σ.skewSum τ ↔ perm3142 ≤ σ ∨ perm3142 ≤ τ := by
  rw [skewSum_eq_complement_directSum, le_complement_iff, complement_perm3142,
    perm2413_le_directSum_iff, ← complement_perm3142, le_complement_iff, le_complement_iff,
    complement_complement]

/-- A direct sum `σ ⊕ τ` is separable iff both `σ` and `τ` are separable. -/
@[grind =] theorem isSeparablePerm_directSum_iff (σ τ : PatternPerm) :
    (σ.directSum τ).IsSeparablePerm ↔ σ.IsSeparablePerm ∧ τ.IsSeparablePerm := by
  simp only [isSeparablePerm_iff, avoids_iff, perm2413_le_directSum_iff, perm3142_le_directSum_iff]
  tauto

/-- A skew sum `σ ⊖ τ` is separable iff both `σ` and `τ` are separable. -/
@[grind =] theorem isSeparablePerm_skewSum_iff (σ τ : PatternPerm) :
    (σ.skewSum τ).IsSeparablePerm ↔ σ.IsSeparablePerm ∧ τ.IsSeparablePerm := by
  simp only [isSeparablePerm_iff, avoids_iff, perm2413_le_skewSum_iff, perm3142_le_skewSum_iff]
  tauto

end SkewSum

/-! ### Sum-irreducibility, skew-irreducibility, and unique component splits -/

section IrreducibilityAndSplits

/-- A permutation `π` is *sum-reducible* when there exists `0 < k < π.size` with every value left
of `k` strictly smaller than every value at or right of `k`. -/
@[expose] def IsSumReducible (π : PatternPerm) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < π.size ∧ ∀ i j : Fin π.size, i.val < k → k ≤ j.val → π.perm i < π.perm j

theorem isSumReducible_def (π : PatternPerm) :
    π.IsSumReducible ↔ ∃ k : ℕ, 0 < k ∧ k < π.size ∧
      ∀ i j : Fin π.size, i.val < k → k ≤ j.val → π.perm i < π.perm j := Iff.rfl

@[grind =] theorem isSumReducible_iff (π : PatternPerm) :
    π.IsSumReducible ↔ ∃ k : ℕ, 0 < k ∧ k < π.size ∧
      ∀ i j : Fin π.size, i.val < k → k ≤ j.val → π.perm i < π.perm j := Iff.rfl

/-- Computable decidability of `PatternPerm.IsSumReducible`. -/
instance instDecidableIsSumReducible (π : PatternPerm) : Decidable π.IsSumReducible :=
  decidable_of_iff
    (∃ k : Fin π.size, 0 < k.val ∧
      ∀ i j : Fin π.size, i.val < k.val → k.val ≤ j.val → π.perm i < π.perm j)
    ⟨fun ⟨k, hk, h⟩ ↦ ⟨k.val, hk, k.isLt, h⟩, fun ⟨k, hk0, hksz, h⟩ ↦ ⟨⟨k, hksz⟩, hk0, h⟩⟩

/-- A permutation `π` is *sum-irreducible* when it is not sum-reducible. -/
@[expose] def IsSumIrreducible (π : PatternPerm) : Prop := ¬ π.IsSumReducible

theorem isSumIrreducible_def (π : PatternPerm) : π.IsSumIrreducible ↔ ¬ π.IsSumReducible := Iff.rfl

@[grind =] theorem isSumIrreducible_iff (π : PatternPerm) :
    π.IsSumIrreducible ↔ ¬ π.IsSumReducible := Iff.rfl

/-- Computable decidability of `PatternPerm.IsSumIrreducible`. -/
instance instDecidableIsSumIrreducible (π : PatternPerm) : Decidable π.IsSumIrreducible :=
  inferInstanceAs (Decidable (¬ π.IsSumReducible))

/-- A permutation `π` is *skew-reducible* when there exists `0 < k < π.size` with every value left
of `k` strictly larger than every value at or right of `k`. -/
@[expose] def IsSkewReducible (π : PatternPerm) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k < π.size ∧ ∀ i j : Fin π.size, i.val < k → k ≤ j.val → π.perm j < π.perm i

theorem isSkewReducible_def (π : PatternPerm) :
    π.IsSkewReducible ↔ ∃ k : ℕ, 0 < k ∧ k < π.size ∧
      ∀ i j : Fin π.size, i.val < k → k ≤ j.val → π.perm j < π.perm i := Iff.rfl

@[grind =] theorem isSkewReducible_iff (π : PatternPerm) :
    π.IsSkewReducible ↔ ∃ k : ℕ, 0 < k ∧ k < π.size ∧
      ∀ i j : Fin π.size, i.val < k → k ≤ j.val → π.perm j < π.perm i := Iff.rfl

/-- Computable decidability of `PatternPerm.IsSkewReducible`. -/
instance instDecidableIsSkewReducible (π : PatternPerm) : Decidable π.IsSkewReducible :=
  decidable_of_iff
    (∃ k : Fin π.size, 0 < k.val ∧
      ∀ i j : Fin π.size, i.val < k.val → k.val ≤ j.val → π.perm j < π.perm i)
    ⟨fun ⟨k, hk, h⟩ ↦ ⟨k.val, hk, k.isLt, h⟩, fun ⟨k, hk0, hksz, h⟩ ↦ ⟨⟨k, hksz⟩, hk0, h⟩⟩

/-- A permutation `π` is *skew-irreducible* when it is not skew-reducible. -/
@[expose] def IsSkewIrreducible (π : PatternPerm) : Prop := ¬ π.IsSkewReducible

theorem isSkewIrreducible_def (π : PatternPerm) :
    π.IsSkewIrreducible ↔ ¬ π.IsSkewReducible := Iff.rfl

@[grind =] theorem isSkewIrreducible_iff (π : PatternPerm) :
    π.IsSkewIrreducible ↔ ¬ π.IsSkewReducible := Iff.rfl

/-- Computable decidability of `PatternPerm.IsSkewIrreducible`. -/
instance instDecidableIsSkewIrreducible (π : PatternPerm) : Decidable π.IsSkewIrreducible :=
  inferInstanceAs (Decidable (¬ π.IsSkewReducible))

@[simp] theorem not_isSumReducible_perm1 : ¬ perm1.IsSumReducible := by decide

@[simp] theorem isSumIrreducible_perm1 : perm1.IsSumIrreducible := by decide

@[simp] theorem not_isSkewReducible_perm1 : ¬ perm1.IsSkewReducible := by decide

@[simp] theorem isSkewIrreducible_perm1 : perm1.IsSkewIrreducible := by decide

/-- Skew-reducibility of `π` is equivalent to sum-reducibility of `π.complement`. -/
theorem isSkewReducible_iff_complement_isSumReducible (π : PatternPerm) :
    π.IsSkewReducible ↔ π.complement.IsSumReducible := by
  constructor
  · rintro ⟨k, hk0, hksz, hcut⟩
    refine ⟨k, hk0, hksz, fun i j hi hj ↦ ?_⟩
    let i' : Fin π.size := ⟨i.val, i.isLt⟩; let j' : Fin π.size := ⟨j.val, j.isLt⟩
    have hi_eq := congrArg Fin.val (perm_complement_apply π i')
    have hj_eq := congrArg Fin.val (perm_complement_apply π j')
    exact Fin.lt_def.mpr (by rw [show (π.complement.perm i).val = (π.perm i').rev.val from hi_eq,
      show (π.complement.perm j).val = (π.perm j').rev.val from hj_eq]
                             exact Fin.rev_lt_rev.mpr (hcut i' j' hi hj))
  · rintro ⟨k, hk0, hksz, hcut⟩
    refine ⟨k, hk0, hksz, fun i j hi hj ↦ ?_⟩
    let i' : Fin π.complement.size := ⟨i.val, i.isLt⟩
    let j' : Fin π.complement.size := ⟨j.val, j.isLt⟩
    have hlt := Fin.lt_def.mp (hcut i' j' hi hj)
    rw [show (π.complement.perm i').val = (π.perm i).rev.val from
        congrArg Fin.val (perm_complement_apply π i),
      show (π.complement.perm j').val = (π.perm j).rev.val from
        congrArg Fin.val (perm_complement_apply π j)] at hlt
    exact Fin.rev_lt_rev.mp (Fin.lt_def.mpr hlt)

private def sumCutLeft (π : PatternPerm) {k : ℕ} (hk0 : 0 < k) (hksz : k < π.size) : PatternPerm :=
  ofTuple hk0 (fun i : Fin k ↦ π.perm ⟨i.val, lt_trans i.isLt hksz⟩) fun _ _ hij ↦
    Fin.ext (by simpa only [Fin.ext_iff] using π.perm.injective hij)

private def sumCutRight (π : PatternPerm) {k : ℕ} (hksz : k < π.size) : PatternPerm :=
  ofTuple (by omega : 0 < π.size - k)
    (fun j : Fin (π.size - k) ↦ π.perm ⟨k + j.val, by omega⟩) fun _ _ hab ↦
    Fin.ext (by have := congrArg Fin.val (π.perm.injective hab); dsimp at this; omega)

private lemma directSum_sumCutLeft_sumCutRight (π : PatternPerm) {k : ℕ} (hk0 : 0 < k)
    (hksz : k < π.size)
    (hcut : ∀ i j : Fin π.size, i.val < k → k ≤ j.val → π.perm i < π.perm j) :
    (π.sumCutLeft hk0 hksz).directSum (π.sumCutRight hksz) = π := by
  have hsz : ((π.sumCutLeft hk0 hksz).directSum (π.sumCutRight hksz)).size = π.size := by
    change k + (π.size - k) = π.size; omega
  refine (ofTuple_eq_of_isOrderIsomorphic π.size_pos π.perm.injective hsz fun x y ↦ ?_).trans
    (ofTuple_perm π)
  let x' : Fin ((π.sumCutLeft hk0 hksz).directSum (π.sumCutRight hksz)).size := x.cast hsz.symm
  let y' : Fin ((π.sumCutLeft hk0 hksz).directSum (π.sumCutRight hksz)).size := y.cast hsz.symm
  by_cases hx : x.val < k <;> by_cases hy : y.val < k
  · exact (directSum_lt_left_iff (x := x') (y := y') hx hy).trans
      (isOrderIsomorphic_ofTuple hk0 _ _ ⟨x.val, hx⟩ ⟨y.val, hy⟩)
  · exact iff_of_true (directSum_perm_lt_of_cut (x := x') (y := y') hx (not_lt.mp hy))
      (hcut x y hx (not_lt.mp hy))
  · exact iff_of_false
      (not_lt_of_gt (directSum_perm_lt_of_cut (x := y') (y := x') hy (not_lt.mp hx)))
      (not_lt_of_gt (hcut y x hy (not_lt.mp hx)))
  · have hxr := directSum_lt_right_iff (x := x') (y := y') (not_lt.mp hx) (not_lt.mp hy)
    let ix : Fin (π.size - k) :=
      ⟨x'.val - (π.sumCutLeft hk0 hksz).size, by change x.val - k < π.size - k; omega⟩
    let iy : Fin (π.size - k) :=
      ⟨y'.val - (π.sumCutLeft hk0 hksz).size, by change y.val - k < π.size - k; omega⟩
    have hiso : (π.sumCutRight hksz).perm ix < (π.sumCutRight hksz).perm iy ↔
        π.perm ⟨k + ix.val, by omega⟩ < π.perm ⟨k + iy.val, by omega⟩ :=
      isOrderIsomorphic_ofTuple (by omega : 0 < π.size - k)
        (fun j : Fin (π.size - k) ↦ π.perm ⟨k + j.val, by omega⟩) _ ix iy
    have hkx : (⟨k + ix.val, by omega⟩ : Fin π.size) = x :=
      Fin.ext (by change k + (x.val - k) = x.val; omega)
    have hky : (⟨k + iy.val, by omega⟩ : Fin π.size) = y :=
      Fin.ext (by change k + (y.val - k) = y.val; omega)
    rw [hkx, hky] at hiso; exact hxr.trans hiso

@[simp] theorem isSumReducible_directSum (σ τ : PatternPerm) : (σ.directSum τ).IsSumReducible :=
  ⟨σ.size, σ.size_pos, by simp [τ.size_pos], fun _ _ hi hj ↦ directSum_perm_lt_of_cut hi hj⟩

/-- A permutation is sum-reducible iff it decomposes as a direct sum `σ ⊕ τ`. -/
theorem isSumReducible_iff_exists_directSum (π : PatternPerm) :
    π.IsSumReducible ↔ ∃ σ τ : PatternPerm, π = σ.directSum τ :=
  ⟨fun ⟨_, hk0, hksz, hcut⟩ ↦ ⟨π.sumCutLeft hk0 hksz, π.sumCutRight hksz,
      (directSum_sumCutLeft_sumCutRight π hk0 hksz hcut).symm⟩,
   fun ⟨σ, τ, h⟩ ↦ h ▸ isSumReducible_directSum σ τ⟩

@[simp] theorem isSkewReducible_skewSum (σ τ : PatternPerm) : (σ.skewSum τ).IsSkewReducible := by
  rw [isSkewReducible_iff_complement_isSumReducible, complement_skewSum]
  exact isSumReducible_directSum _ _

/-- A permutation is skew-reducible iff it decomposes as a skew sum `σ ⊖ τ`. -/
theorem isSkewReducible_iff_exists_skewSum (π : PatternPerm) :
    π.IsSkewReducible ↔ ∃ σ τ : PatternPerm, π = σ.skewSum τ := by
  rw [isSkewReducible_iff_complement_isSumReducible, isSumReducible_iff_exists_directSum]
  refine ⟨fun ⟨σ, τ, h⟩ ↦ ⟨σ.complement, τ.complement, ?_⟩,
    fun ⟨σ, τ, h⟩ ↦ ⟨σ.complement, τ.complement, h ▸ complement_skewSum σ τ⟩⟩
  have hc := congrArg complement h; rwa [complement_complement, complement_directSum] at hc

/-- Sum-reducibility and skew-reducibility are mutually exclusive on all `PatternPerm`. -/
theorem not_isSumReducible_and_isSkewReducible (π : PatternPerm) :
    ¬ (π.IsSumReducible ∧ π.IsSkewReducible) := by
  rintro ⟨⟨a, ha0, hasz, ha⟩, ⟨b, hb0, hbsz, hb⟩⟩
  let first : Fin π.size := ⟨0, π.size_pos⟩; let last : Fin π.size := ⟨π.size - 1, by omega⟩
  exact lt_asymm (ha first last ha0 (by dsimp [last]; omega))
    (hb first last hb0 (by dsimp [last]; omega))

/-- Sum-reducibility is invariant under permutation inversion. -/
@[simp, grind =] theorem isSumReducible_inv_iff (π : PatternPerm) :
    π.inv.IsSumReducible ↔ π.IsSumReducible := by
  rw [isSumReducible_iff_exists_directSum, isSumReducible_iff_exists_directSum]
  refine ⟨fun ⟨σ, τ, h⟩ ↦ ⟨σ.inv, τ.inv, ?_⟩,
    fun ⟨σ, τ, h⟩ ↦ ⟨σ.inv, τ.inv, h ▸ inv_directSum σ τ⟩⟩
  have hi := congrArg inv h; rwa [inv_inv, inv_directSum] at hi

/-- Sum-irreducibility is invariant under permutation inversion. -/
@[simp, grind =] theorem isSumIrreducible_inv_iff (π : PatternPerm) :
    π.inv.IsSumIrreducible ↔ π.IsSumIrreducible := (isSumReducible_inv_iff π).not

/-- Reversal exchanges sum-reducibility and skew-reducibility. -/
@[simp, grind =] theorem isSumReducible_reverse_iff (π : PatternPerm) :
    π.reverse.IsSumReducible ↔ π.IsSkewReducible := by
  rw [isSumReducible_iff_exists_directSum, isSkewReducible_iff_exists_skewSum]
  refine ⟨fun ⟨σ, τ, h⟩ ↦ ⟨τ.reverse, σ.reverse, ?_⟩,
    fun ⟨σ, τ, h⟩ ↦ ⟨τ.reverse, σ.reverse, h ▸ reverse_skewSum σ τ⟩⟩
  have hr := congrArg reverse h; rwa [reverse_reverse, reverse_directSum] at hr

/-- Complement exchanges sum-reducibility and skew-reducibility. -/
@[simp, grind =] theorem isSumReducible_complement_iff (π : PatternPerm) :
    π.complement.IsSumReducible ↔ π.IsSkewReducible :=
  (isSkewReducible_iff_complement_isSumReducible π).symm

/-- Sum-reducibility is invariant under reverse-complement. -/
@[simp, grind =] theorem isSumReducible_revComplement_iff (π : PatternPerm) :
    π.revComplement.IsSumReducible ↔ π.IsSumReducible := by
  rw [revComplement_def, isSumReducible_complement_iff]
  simpa only [reverse_reverse] using (isSumReducible_reverse_iff π.reverse).symm

/-- Sum-irreducibility is invariant under reverse-complement. -/
@[simp, grind =] theorem isSumIrreducible_revComplement_iff (π : PatternPerm) :
    π.revComplement.IsSumIrreducible ↔ π.IsSumIrreducible :=
  (isSumReducible_revComplement_iff π).not

@[simp, grind =] theorem isSkewReducible_complement_iff (π : PatternPerm) :
    π.complement.IsSkewReducible ↔ π.IsSumReducible := by
  rw [isSkewReducible_iff_complement_isSumReducible, complement_complement]

@[simp, grind =] theorem isSkewIrreducible_complement_iff (π : PatternPerm) :
    π.complement.IsSkewIrreducible ↔ π.IsSumIrreducible :=
  (isSkewReducible_complement_iff π).not

private lemma eq_of_directSum_eq_of_size_eq {σ₁ τ₁ σ₂ τ₂ : PatternPerm}
    (h : σ₁.directSum τ₁ = σ₂.directSum τ₂) (hsz : σ₁.size = σ₂.size) :
    σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  obtain ⟨htot, hval⟩ := ext_iff.mp h
  have hszτ : τ₁.size = τ₂.size := by simp only [size_directSum] at htot; omega
  refine ⟨eq_of_size_eq hsz fun i ↦ ?_, eq_of_size_eq hszτ fun j ↦ ?_⟩
  · have hv := hval (Fin.castAdd τ₁.size i)
    have hc : (Fin.castAdd τ₁.size i).cast htot = Fin.castAdd τ₂.size (i.cast hsz) := Fin.ext rfl
    rw [hc, perm_directSum_castAdd, perm_directSum_castAdd] at hv; exact hv
  · have hv := hval (Fin.natAdd σ₁.size j)
    have hc : (Fin.natAdd σ₁.size j).cast htot = Fin.natAdd σ₂.size (j.cast hszτ) :=
      Fin.ext (by change σ₁.size + j.val = σ₂.size + j.val; rw [hsz])
    rw [hc, perm_directSum_natAdd, perm_directSum_natAdd] at hv
    simp only [Fin.val_natAdd, hsz] at hv; omega

private lemma isSumReducible_of_directSum_cut_lt {σ τ : PatternPerm} {c : ℕ} (hc0 : 0 < c)
    (hcsz : c < σ.size)
    (hcut : ∀ x y : Fin (σ.directSum τ).size,
      x.val < c → c ≤ y.val → (σ.directSum τ).perm x < (σ.directSum τ).perm y) :
    σ.IsSumReducible :=
  ⟨c, hc0, hcsz, fun i j hi hj ↦ by
    have h := Fin.lt_def.mp (hcut (Fin.castAdd τ.size i) (Fin.castAdd τ.size j) hi hj)
    rw [perm_directSum_castAdd, perm_directSum_castAdd] at h; exact Fin.lt_def.mpr h⟩

private lemma eq_of_directSum_eq_of_isSumIrreducible_left {σ₁ τ₁ σ₂ τ₂ : PatternPerm}
    (h : σ₁.directSum τ₁ = σ₂.directSum τ₂) (h₁ : σ₁.IsSumIrreducible)
    (h₂ : σ₂.IsSumIrreducible) : σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  rcases lt_trichotomy σ₁.size σ₂.size with hlt | heq | hgt
  · exfalso; obtain ⟨htot, hval⟩ := ext_iff.mp h.symm
    refine h₂ (isSumReducible_of_directSum_cut_lt (τ := τ₂) σ₁.size_pos hlt fun x y hx hy ↦ ?_)
    have hlt' :=
      Fin.lt_def.mp (directSum_perm_lt_of_cut (x := x.cast htot) (y := y.cast htot) hx hy)
    exact Fin.lt_def.mpr (by rw [hval x, hval y]; exact hlt')
  · exact eq_of_directSum_eq_of_size_eq h heq
  · exfalso; obtain ⟨htot, hval⟩ := ext_iff.mp h
    refine h₁ (isSumReducible_of_directSum_cut_lt (τ := τ₁) σ₂.size_pos hgt fun x y hx hy ↦ ?_)
    have hlt' :=
      Fin.lt_def.mp (directSum_perm_lt_of_cut (x := x.cast htot) (y := y.cast htot) hx hy)
    exact Fin.lt_def.mpr (by rw [hval x, hval y]; exact hlt')

private def sumCutsFinset (π : PatternPerm) : Finset (Fin π.size) :=
  Finset.univ.filter fun k ↦
    0 < k.val ∧ ∀ i j : Fin π.size, i.val < k.val → k.val ≤ j.val → π.perm i < π.perm j

private lemma sumCutsFinset_nonempty (π : PatternPerm) (hπ : π.IsSumReducible) :
    (sumCutsFinset π).Nonempty := by
  obtain ⟨k, hk0, hksz, hcut⟩ := hπ
  exact ⟨⟨k, hksz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0, hcut⟩⟩

private def firstSumSplit (π : PatternPerm) (hπ : π.IsSumReducible) : PatternPerm × PatternPerm :=
  let k₀ := (sumCutsFinset π).min' (sumCutsFinset_nonempty π hπ)
  (π.sumCutLeft
      (Finset.mem_filter.mp (Finset.min'_mem (sumCutsFinset π) (sumCutsFinset_nonempty π hπ))).2.1
      k₀.isLt,
   π.sumCutRight k₀.isLt)

private lemma directSum_firstSumSplit (π : PatternPerm) (hπ : π.IsSumReducible) :
    (π.firstSumSplit hπ).1.directSum (π.firstSumSplit hπ).2 = π :=
  directSum_sumCutLeft_sumCutRight π
    (Finset.mem_filter.mp (Finset.min'_mem (sumCutsFinset π) (sumCutsFinset_nonempty π hπ))).2.1
    ((sumCutsFinset π).min' (sumCutsFinset_nonempty π hπ)).isLt
    (Finset.mem_filter.mp (Finset.min'_mem (sumCutsFinset π) (sumCutsFinset_nonempty π hπ))).2.2

private lemma isSumIrreducible_fst_firstSumSplit (π : PatternPerm) (hπ : π.IsSumReducible) :
    (π.firstSumSplit hπ).1.IsSumIrreducible := by
  intro ⟨c, hc0, hcsz, hccut⟩
  let k₀ := (sumCutsFinset π).min' (sumCutsFinset_nonempty π hπ)
  have hc_lt : c < k₀.val := hcsz
  obtain ⟨htot, hval⟩ := ext_iff.mp (directSum_firstSumSplit π hπ).symm
  have hcmem : (⟨c, lt_trans hc_lt k₀.isLt⟩ : Fin π.size) ∈ sumCutsFinset π := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0, fun i j hi hj ↦ ?_⟩
    have hxσ : (i.cast htot).val < (π.firstSumSplit hπ).1.size := lt_trans hi hcsz
    have hlt' : ((π.firstSumSplit hπ).1.directSum (π.firstSumSplit hπ).2).perm (i.cast htot) <
        ((π.firstSumSplit hπ).1.directSum (π.firstSumSplit hπ).2).perm (j.cast htot) := by
      by_cases hyσ : (j.cast htot).val < (π.firstSumSplit hπ).1.size
      · exact (directSum_lt_left_iff hxσ hyσ).mpr (hccut ⟨_, hxσ⟩ ⟨_, hyσ⟩ hi hj)
      · exact directSum_perm_lt_of_cut hxσ (not_lt.mp hyσ)
    exact Fin.lt_def.mpr (by rw [hval i, hval j]; exact Fin.lt_def.mp hlt')
  exact not_lt_of_ge (Fin.le_iff_val_le_val.mp (Finset.min'_le _ _ hcmem)) hc_lt

/-- Every sum-reducible permutation decomposes uniquely as `σ ⊕ τ` with `σ` sum-irreducible. -/
theorem existsUnique_directSum_left_irreducible {π : PatternPerm} (hπ : π.IsSumReducible) :
    ∃! p : PatternPerm × PatternPerm, p.1.IsSumIrreducible ∧ π = p.1.directSum p.2 := by
  refine ⟨π.firstSumSplit hπ,
    ⟨isSumIrreducible_fst_firstSumSplit π hπ, (directSum_firstSumSplit π hπ).symm⟩,
    fun p ⟨hirr', heq'⟩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := eq_of_directSum_eq_of_isSumIrreducible_left
    (heq'.symm.trans (directSum_firstSumSplit π hπ).symm) hirr'
    (isSumIrreducible_fst_firstSumSplit π hπ)
  exact Prod.ext h1 h2

/-- Canonical computable bijection splitting a sum-reducible permutation `π` into its unique
first sum-irreducible component `σ` and remainder `τ` (`π = σ ⊕ τ`). -/
def sumFirstSplitEquiv :
    {π : PatternPerm // π.IsSumReducible} ≃
      {p : PatternPerm × PatternPerm // p.1.IsSumIrreducible} where
  toFun π := ⟨π.val.firstSumSplit π.property, isSumIrreducible_fst_firstSumSplit π.val π.property⟩
  invFun p := ⟨p.val.1.directSum p.val.2, isSumReducible_directSum p.val.1 p.val.2⟩
  left_inv π := Subtype.ext (directSum_firstSumSplit π.val π.property)
  right_inv p := Subtype.ext <| by
    obtain ⟨h1, h2⟩ := eq_of_directSum_eq_of_isSumIrreducible_left
      (directSum_firstSumSplit (p.val.1.directSum p.val.2)
          (isSumReducible_directSum p.val.1 p.val.2))
      (isSumIrreducible_fst_firstSumSplit (p.val.1.directSum p.val.2)
        (isSumReducible_directSum p.val.1 p.val.2)) p.property
    exact Prod.ext h1 h2

@[simp, grind =] theorem sumFirstSplitEquiv_symm_apply (σ τ : PatternPerm)
    (hσ : σ.IsSumIrreducible) :
    sumFirstSplitEquiv.symm ⟨(σ, τ), hσ⟩ = ⟨σ.directSum τ, isSumReducible_directSum σ τ⟩ := by rfl

/-- Evaluating `sumFirstSplitEquiv` on `σ ⊕ τ` with `σ` sum-irreducible recovers `(σ, τ)`. -/
@[simp, grind =] theorem sumFirstSplitEquiv_directSum {σ τ : PatternPerm}
    (hσ : σ.IsSumIrreducible) :
    sumFirstSplitEquiv ⟨σ.directSum τ, isSumReducible_directSum σ τ⟩ = ⟨(σ, τ), hσ⟩ :=
  sumFirstSplitEquiv.eq_symm_apply.mp rfl

/-- Recombining the components of `sumFirstSplitEquiv x` under `directSum` recovers `x.1`. -/
@[simp, grind =] theorem directSum_sumFirstSplitEquiv
    (x : {π : PatternPerm // π.IsSumReducible}) :
    (sumFirstSplitEquiv x).val.1.directSum (sumFirstSplitEquiv x).val.2 = x.val :=
  congrArg Subtype.val (sumFirstSplitEquiv.symm_apply_apply x)

/-- Canonical computable bijection splitting a sum-reducible permutation `π` into a prefix `σ` and
its unique last sum-irreducible component `τ` (`π = σ ⊕ τ`), obtained via `revComplement`. -/
def sumLastSplitEquiv :
    {π : PatternPerm // π.IsSumReducible} ≃
      {p : PatternPerm × PatternPerm // p.2.IsSumIrreducible} :=
  Equiv.trans
    { toFun := fun π ↦ ⟨π.val.revComplement,
        (isSumReducible_revComplement_iff π.val).mpr π.property⟩
      invFun := fun π ↦ ⟨π.val.revComplement,
          (isSumReducible_revComplement_iff π.val).mpr π.property⟩
      left_inv := fun π ↦ Subtype.ext (revComplement_revComplement π.val)
      right_inv := fun π ↦ Subtype.ext (revComplement_revComplement π.val) } <|
    sumFirstSplitEquiv.trans
      { toFun := fun p ↦ ⟨(p.val.2.revComplement, p.val.1.revComplement),
          (isSumIrreducible_revComplement_iff p.val.1).mpr p.property⟩
        invFun := fun p ↦ ⟨(p.val.2.revComplement, p.val.1.revComplement),
          (isSumIrreducible_revComplement_iff p.val.2).mpr p.property⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext (revComplement_revComplement p.val.1)
          (revComplement_revComplement p.val.2))
        right_inv := fun p ↦ Subtype.ext (Prod.ext (revComplement_revComplement p.val.1)
          (revComplement_revComplement p.val.2)) }

@[simp, grind =] theorem sumLastSplitEquiv_symm_apply (σ τ : PatternPerm)
    (hτ : τ.IsSumIrreducible) :
    sumLastSplitEquiv.symm ⟨(σ, τ), hτ⟩ = ⟨σ.directSum τ, isSumReducible_directSum σ τ⟩ :=
  Subtype.ext <| by
    change (τ.revComplement.directSum σ.revComplement).revComplement = σ.directSum τ
    rw [← revComplement_directSum_aux, revComplement_revComplement]

/-- Evaluating `sumLastSplitEquiv` on `σ ⊕ τ` with `τ` sum-irreducible recovers `(σ, τ)`. -/
@[simp, grind =] theorem sumLastSplitEquiv_directSum {σ τ : PatternPerm}
    (hτ : τ.IsSumIrreducible) :
    sumLastSplitEquiv ⟨σ.directSum τ, isSumReducible_directSum σ τ⟩ = ⟨(σ, τ), hτ⟩ :=
  sumLastSplitEquiv.eq_symm_apply.mp (sumLastSplitEquiv_symm_apply σ τ hτ).symm

/-- Recombining the components of `sumLastSplitEquiv x` under `directSum` recovers `x.1`. -/
@[simp, grind =] theorem directSum_sumLastSplitEquiv
    (x : {π : PatternPerm // π.IsSumReducible}) :
    (sumLastSplitEquiv x).val.1.directSum (sumLastSplitEquiv x).val.2 = x.val :=
  congrArg Subtype.val
    ((sumLastSplitEquiv_symm_apply _ _ (sumLastSplitEquiv x).property).symm.trans
      (sumLastSplitEquiv.symm_apply_apply x))

/-- Canonical computable bijection splitting a skew-reducible permutation `π` into its unique
first skew-irreducible component `σ` and remainder `τ` (`π = σ ⊖ τ`), obtained via `complement`. -/
def skewFirstSplitEquiv :
    {π : PatternPerm // π.IsSkewReducible} ≃
      {p : PatternPerm × PatternPerm // p.1.IsSkewIrreducible} :=
  Equiv.trans
    { toFun := fun π ↦ ⟨π.val.complement, (isSumReducible_complement_iff π.val).mpr π.property⟩
      invFun := fun π ↦ ⟨π.val.complement, (isSkewReducible_complement_iff π.val).mpr π.property⟩
      left_inv := fun π ↦ Subtype.ext (complement_complement π.val)
      right_inv := fun π ↦ Subtype.ext (complement_complement π.val) } <|
    sumFirstSplitEquiv.trans
      { toFun := fun p ↦ ⟨(p.val.1.complement, p.val.2.complement),
          (isSkewIrreducible_complement_iff p.val.1).mpr p.property⟩
        invFun := fun p ↦ ⟨(p.val.1.complement, p.val.2.complement),
          (isSkewIrreducible_complement_iff p.val.1.complement).mp
            (by simpa only [complement_complement] using p.property)⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext (complement_complement p.val.1)
          (complement_complement p.val.2))
        right_inv := fun p ↦ Subtype.ext (Prod.ext (complement_complement p.val.1)
          (complement_complement p.val.2)) }

@[simp, grind =] theorem skewFirstSplitEquiv_symm_apply (σ τ : PatternPerm)
    (hσ : σ.IsSkewIrreducible) :
    skewFirstSplitEquiv.symm ⟨(σ, τ), hσ⟩ = ⟨σ.skewSum τ, isSkewReducible_skewSum σ τ⟩ :=
  Subtype.ext <| by
    change (σ.complement.directSum τ.complement).complement = σ.skewSum τ
    exact (skewSum_eq_complement_directSum σ τ).symm

/-- Evaluating `skewFirstSplitEquiv` on `σ ⊖ τ` with `σ` skew-irreducible recovers `(σ, τ)`. -/
@[simp, grind =] theorem skewFirstSplitEquiv_skewSum {σ τ : PatternPerm}
    (hσ : σ.IsSkewIrreducible) :
    skewFirstSplitEquiv ⟨σ.skewSum τ, isSkewReducible_skewSum σ τ⟩ = ⟨(σ, τ), hσ⟩ :=
  skewFirstSplitEquiv.eq_symm_apply.mp (skewFirstSplitEquiv_symm_apply σ τ hσ).symm

/-- Recombining the components of `skewFirstSplitEquiv x` under `skewSum` recovers `x.1`. -/
@[simp, grind =] theorem skewSum_skewFirstSplitEquiv
    (x : {π : PatternPerm // π.IsSkewReducible}) :
    (skewFirstSplitEquiv x).val.1.skewSum (skewFirstSplitEquiv x).val.2 = x.val :=
  congrArg Subtype.val
    ((skewFirstSplitEquiv_symm_apply _ _ (skewFirstSplitEquiv x).property).symm.trans
      (skewFirstSplitEquiv.symm_apply_apply x))

end IrreducibilityAndSplits

end PatternPerm

namespace Equiv.Perm

section Irreducibility

/-- A permutation `σ : Perm (Fin n)` is *sum-reducible* when `0 < n` and `(PatternPerm.ofPerm hn σ)`
is sum-reducible (guarded to be `False` at `n = 0`). -/
@[expose] def IsSumReducible {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∃ hn : 0 < n, (PatternPerm.ofPerm hn σ).IsSumReducible

/-- A permutation `σ : Perm (Fin n)` is *sum-irreducible* when `0 < n` and
`(PatternPerm.ofPerm hn σ)` is sum-irreducible (guarded to be `False` at `n = 0`). -/
@[expose] def IsSumIrreducible {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∃ hn : 0 < n, (PatternPerm.ofPerm hn σ).IsSumIrreducible

theorem isSumReducible_def {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsSumReducible ↔ ∃ hn : 0 < n, (PatternPerm.ofPerm hn σ).IsSumReducible := Iff.rfl

theorem isSumIrreducible_def {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsSumIrreducible ↔ ∃ hn : 0 < n, (PatternPerm.ofPerm hn σ).IsSumIrreducible := Iff.rfl

@[grind =] theorem isSumReducible_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsSumReducible ↔ ∃ hn : 0 < n, (PatternPerm.ofPerm hn σ).IsSumReducible := Iff.rfl

@[grind =] theorem isSumIrreducible_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ.IsSumIrreducible ↔ ∃ hn : 0 < n, (PatternPerm.ofPerm hn σ).IsSumIrreducible := Iff.rfl

/-- Computable decidability of `Equiv.Perm.IsSumReducible`. -/
instance instDecidableIsSumReducible {n : ℕ} (σ : Perm (Fin n)) : Decidable σ.IsSumReducible :=
  if hn : 0 < n then
    decidable_of_iff (PatternPerm.ofPerm hn σ).IsSumReducible ⟨fun h ↦ ⟨hn, h⟩, fun ⟨_, h⟩ ↦ h⟩
  else isFalse fun ⟨h, _⟩ ↦ hn h

/-- Computable decidability of `Equiv.Perm.IsSumIrreducible`. -/
instance instDecidableIsSumIrreducible {n : ℕ} (σ : Perm (Fin n)) : Decidable σ.IsSumIrreducible :=
  if hn : 0 < n then
    decidable_of_iff (PatternPerm.ofPerm hn σ).IsSumIrreducible ⟨fun h ↦ ⟨hn, h⟩, fun ⟨_, h⟩ ↦ h⟩
  else isFalse fun ⟨h, _⟩ ↦ hn h

@[simp] theorem not_isSumReducible_zero (σ : Perm (Fin 0)) : ¬ σ.IsSumReducible :=
  fun ⟨h, _⟩ ↦ Nat.lt_irrefl 0 h

@[simp] theorem not_isSumIrreducible_zero (σ : Perm (Fin 0)) : ¬ σ.IsSumIrreducible :=
  fun ⟨h, _⟩ ↦ Nat.lt_irrefl 0 h

/-- For `0 < n`, `σ.IsSumReducible` agrees with `(PatternPerm.ofPerm hn σ).IsSumReducible`. -/
theorem isSumReducible_iff_ofPerm {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n)) :
    σ.IsSumReducible ↔ (PatternPerm.ofPerm hn σ).IsSumReducible :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hn, h⟩⟩

/-- For `0 < n`, `σ.IsSumIrreducible` agrees with `(PatternPerm.ofPerm hn σ).IsSumIrreducible`. -/
theorem isSumIrreducible_iff_ofPerm {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n)) :
    σ.IsSumIrreducible ↔ (PatternPerm.ofPerm hn σ).IsSumIrreducible :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hn, h⟩⟩

end Irreducibility

end Equiv.Perm

namespace PatternPerm

/-! ### Bose–Buss–Lubiw structure theorem and 4-case separable partition -/

section SeparableStructure

/-- Inductive generation of separable permutations from `perm1` under `directSum` (`⊕`) and
`skewSum` (`⊖`). -/
inductive InductivelySeparable : PatternPerm → Prop where
  /-- The singleton permutation `1` is inductively separable. -/
  | perm1 : InductivelySeparable perm1
  /-- Direct sums of inductively separable permutations are inductively separable. -/
  | directSum {σ τ : PatternPerm} :
      InductivelySeparable σ → InductivelySeparable τ → InductivelySeparable (σ.directSum τ)
  /-- Skew sums of inductively separable permutations are inductively separable. -/
  | skewSum {σ τ : PatternPerm} :
      InductivelySeparable σ → InductivelySeparable τ → InductivelySeparable (σ.skewSum τ)

private lemma eq_perm12_or_eq_perm21_of_size_eq_two {π : PatternPerm} (h : π.size = 2) :
    π = perm12 ∨ π = perm21 := by
  have h2 : permsOfSize 2 = {perm12, perm21} := by
    symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [card_permsOfSize]; decide)
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact mem_permsOfSize.mpr rfl
  have hmem : π ∈ permsOfSize 2 := mem_permsOfSize.mpr h
  rw [h2] at hmem; simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma sumCutLeft_le (π : PatternPerm) {k : ℕ} (hk0 : 0 < k) (hksz : k < π.size) :
    π.sumCutLeft hk0 hksz ≤ π :=
  ⟨{ toOrderEmbedding := OrderEmbedding.ofStrictMono
       (fun i : Fin k ↦ ⟨i.val, lt_trans i.isLt hksz⟩) (fun _ _ h ↦ h)
     orderIso_values := (isOrderIsomorphic_ofTuple _ _ _).symm }⟩

private lemma step_of_prefix_cut {π : PatternPerm} (hsep : π.IsSeparablePerm) (hsz : 3 ≤ π.size)
    {a : ℕ} (ha0 : 0 < a) (ham : a < π.size - 1)
    (hcut : ∀ i k : Fin π.size, i.val < a → a ≤ k.val → k.val < π.size - 1 →
      π.perm i < π.perm k) :
    π.IsSumReducible ∨ π.IsSkewReducible := by
  let m : ℕ := π.size - 1; let last : Fin π.size := ⟨m, by omega⟩
  let v : Fin π.size := π.perm last
  have hne_v : ∀ x : Fin π.size, x.val < m → π.perm x ≠ v := fun x hxm heq ↦
    (ne_of_lt hxm) (congrArg Fin.val (π.perm.injective heq))
  by_cases hall : ∀ i : Fin π.size, i.val < a → v < π.perm i
  · refine Or.inr ⟨m, by omega, by omega, fun x y hxm hym ↦ ?_⟩
    rw [show y = last from Fin.ext (by have := y.isLt; dsimp only [last, m]; omega)]
    by_cases hxa : x.val < a
    · exact hall x hxa
    · exact lt_trans (hall ⟨0, π.size_pos⟩ ha0) (hcut ⟨0, π.size_pos⟩ x ha0 (not_lt.mp hxa) hxm)
  · push Not at hall; obtain ⟨i₁, hi₁a, hle_v⟩ := hall
    have hi₁v : π.perm i₁ < v := lt_of_le_of_ne hle_v (hne_v i₁ (lt_trans hi₁a ham))
    have hdown : ∀ j i : Fin π.size, j < i → i.val < a → π.perm i < v → π.perm j < v := by
      intro j i hji hia hiv; by_contra hnot
      have hvj : v < π.perm j :=
        lt_of_le_of_ne (not_lt.mp hnot) (hne_v j (lt_trans (lt_trans hji hia) ham)).symm
      exact (avoids_perm3142_iff π).mp hsep.2 j i ⟨a, by omega⟩ last hji (Fin.lt_def.mpr hia)
        (Fin.lt_def.mpr ham) ⟨hiv, hvj, hcut j ⟨a, by omega⟩ (lt_trans hji hia) le_rfl ham⟩
    let S : Finset (Fin π.size) := Finset.univ.filter fun i ↦ i.val < a ∧ π.perm i < v
    have hne : S.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁a, hi₁v⟩⟩
    let imax : Fin π.size := S.max' hne
    have himax : imax.val < a ∧ π.perm imax < v :=
      (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    refine Or.inl ⟨imax.val + 1, by omega, by omega, fun x y hxb hyb ↦ ?_⟩
    have hxv : π.perm x < v := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hxb) with hlt | heq
      · exact hdown x imax (Fin.lt_def.mpr hlt) himax.1 himax.2
      · exact (Fin.ext heq : x = imax) ▸ himax.2
    by_cases hya : y.val < a
    · refine lt_trans hxv (by_contra fun hnot ↦ ?_)
      have hyv : π.perm y < v := lt_of_le_of_ne (not_lt.mp hnot) (hne_v y (lt_trans hya ham))
      have hle := Fin.le_iff_val_le_val.mp
        (Finset.le_max' S y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hya, hyv⟩))
      omega
    · by_cases hym : y.val < m
      · exact hcut x y (by omega) (not_lt.mp hya) hym
      · exact (Fin.ext (by have := y.isLt; dsimp only [last, m]; omega) : y = last) ▸ hxv

/-- Every separable permutation of size at least `2` is either sum-reducible or skew-reducible. -/
theorem isSumReducible_or_isSkewReducible_of_isSeparablePerm {π : PatternPerm}
    (hsep : π.IsSeparablePerm) (hsz : 2 ≤ π.size) :
    π.IsSumReducible ∨ π.IsSkewReducible := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, π.size = d + 2 := ⟨π.size - 2, by omega⟩
  induction d generalizing π with
  | zero =>
    rcases eq_perm12_or_eq_perm21_of_size_eq_two hd with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  | succ d ih =>
    have hsz3 : 3 ≤ π.size := by omega
    let τ := π.sumCutLeft (by omega : 0 < π.size - 1) (by omega : π.size - 1 < π.size)
    have hle : τ ≤ π := sumCutLeft_le π (by omega) (by omega)
    have hτsep : τ.IsSeparablePerm := ⟨hsep.1.anti_left hle, hsep.2.anti_left hle⟩
    have hiso : IsOrderIsomorphic τ.perm
        (fun r : Fin (π.size - 1) ↦ π.perm ⟨r.val, by omega⟩) := isOrderIsomorphic_ofTuple _ _ _
    rcases ih hτsep (by change 2 ≤ π.size - 1; omega) (by change π.size - 1 = d + 2; omega) with
      ⟨a, ha0, ham, hacut⟩ | ⟨a, ha0, ham, hacut⟩
    · have ham' : a < π.size - 1 := ham
      exact step_of_prefix_cut hsep hsz3 ha0 ham' fun i k hia hak hkm ↦
        (hiso ⟨i.val, lt_trans hia ham'⟩ ⟨k.val, hkm⟩).mp
          (hacut ⟨i.val, lt_trans hia ham'⟩ ⟨k.val, hkm⟩ hia hak)
    · have ham' : a < π.size - 1 := ham
      rcases step_of_prefix_cut ((isSeparablePerm_complement_iff π).mpr hsep)
        (by rw [size_complement]; exact hsz3) ha0 (by rw [size_complement]; exact ham')
        (fun i k hia hak hkm ↦ by
          have hi_m : i.val < π.size - 1 := lt_trans hia ham'
          have hk_m : k.val < π.size - 1 := hkm
          have hki : π.perm ⟨k.val, by omega⟩ < π.perm ⟨i.val, by omega⟩ :=
            (hiso ⟨k.val, hk_m⟩ ⟨i.val, hi_m⟩).mp (hacut ⟨i.val, hi_m⟩ ⟨k.val, hk_m⟩ hia hak)
          exact Fin.lt_def.mpr (by
            rw [show (π.complement.perm i).val = (π.perm ⟨i.val, by omega⟩).rev.val from
                congrArg Fin.val (perm_complement_apply π ⟨i.val, by omega⟩),
              show (π.complement.perm k).val = (π.perm ⟨k.val, by omega⟩).rev.val from
                congrArg Fin.val (perm_complement_apply π ⟨k.val, by omega⟩)]
            exact Fin.rev_lt_rev.mpr hki)) with hc_sum | hc_skew
      · exact Or.inr ((isSumReducible_complement_iff π).mp hc_sum)
      · exact Or.inl ((isSkewReducible_complement_iff π).mp hc_skew)

/-- Bose–Buss–Lubiw structure theorem: a permutation is built inductively from `1` under `⊕` and
`⊖` iff it avoids `2413` and `3142` (`IsSeparablePerm`). -/
theorem inductivelySeparable_iff_isSeparablePerm (π : PatternPerm) :
    π.InductivelySeparable ↔ π.IsSeparablePerm := by
  refine ⟨fun h ↦ by
    induction h with
    | perm1 => decide
    | directSum _ _ ih1 ih2 => exact (isSeparablePerm_directSum_iff _ _).mpr ⟨ih1, ih2⟩
    | skewSum _ _ ih1 ih2 => exact (isSeparablePerm_skewSum_iff _ _).mpr ⟨ih1, ih2⟩, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, π.size = n := ⟨π.size, rfl⟩
  induction n using Nat.strong_induction_on generalizing π with
  | ind n ih =>
    intro hsep; subst hn
    by_cases h1 : π.size = 1
    · exact (eq_perm1_of_size_eq_one h1) ▸ InductivelySeparable.perm1
    · rcases isSumReducible_or_isSkewReducible_of_isSeparablePerm hsep
        (by have := π.size_pos; omega) with hsum | hskew
      · obtain ⟨σ, τ, rfl⟩ := (isSumReducible_iff_exists_directSum π).mp hsum
        obtain ⟨hσ, hτ⟩ := (isSeparablePerm_directSum_iff σ τ).mp hsep
        exact InductivelySeparable.directSum
          (ih σ.size (by simp [τ.size_pos]) σ rfl hσ) (ih τ.size (by simp [σ.size_pos]) τ rfl hτ)
      · obtain ⟨σ, τ, rfl⟩ := (isSkewReducible_iff_exists_skewSum π).mp hskew
        obtain ⟨hσ, hτ⟩ := (isSeparablePerm_skewSum_iff σ τ).mp hsep
        exact InductivelySeparable.skewSum
          (ih σ.size (by simp [τ.size_pos]) σ rfl hσ) (ih τ.size (by simp [σ.size_pos]) τ rfl hτ)

/-- A separable permutation is skew-irreducible iff it equals `perm1` or is sum-reducible. -/
theorem isSkewIrreducible_iff_eq_perm1_or_isSumReducible_of_isSeparablePerm {π : PatternPerm}
    (hsep : π.IsSeparablePerm) :
    π.IsSkewIrreducible ↔ π = perm1 ∨ π.IsSumReducible := by
  refine ⟨fun hskew ↦ ?_, ?_⟩
  · by_cases h1 : π.size = 1
    · exact Or.inl (eq_perm1_of_size_eq_one h1)
    · exact Or.inr ((isSumReducible_or_isSkewReducible_of_isSeparablePerm hsep
        (by have := π.size_pos; omega)).resolve_right hskew)
  · rintro (rfl | hsum)
    · exact isSkewIrreducible_perm1
    · exact fun hskew ↦ not_isSumReducible_and_isSkewReducible π ⟨hsum, hskew⟩

/-- A separable permutation is sum-irreducible iff it equals `perm1` or is skew-reducible. -/
theorem isSumIrreducible_iff_eq_perm1_or_isSkewReducible_of_isSeparablePerm {π : PatternPerm}
    (hsep : π.IsSeparablePerm) :
    π.IsSumIrreducible ↔ π = perm1 ∨ π.IsSkewReducible := by
  rw [← isSkewIrreducible_complement_iff,
    isSkewIrreducible_iff_eq_perm1_or_isSumReducible_of_isSeparablePerm
      ((isSeparablePerm_complement_iff π).mpr hsep), isSumReducible_complement_iff]
  exact or_congr ⟨fun h ↦ by simpa using congrArg complement h, fun h ↦ by subst h; simp⟩ Iff.rfl

/-- For a separable permutation of size at least `2`, sum-irreducibility is equivalent to
skew-reducibility. -/
theorem isSumIrreducible_iff_isSkewReducible_of_isSeparablePerm {π : PatternPerm}
    (hsep : π.IsSeparablePerm) (hsz : 2 ≤ π.size) :
    π.IsSumIrreducible ↔ π.IsSkewReducible := by
  rw [isSumIrreducible_iff_eq_perm1_or_isSkewReducible_of_isSeparablePerm hsep]
  exact ⟨fun h ↦ h.resolve_left (fun heq ↦ by rw [heq, size_perm1] at hsz; omega), Or.inr⟩

/-- For a separable permutation of size at least `2`, `π` is sum-irreducible iff `π.reverse` is
sum-reducible. -/
theorem isSumIrreducible_iff_reverse_isSumReducible_of_isSeparablePerm {π : PatternPerm}
    (hsep : π.IsSeparablePerm) (hsz : 2 ≤ π.size) :
    π.IsSumIrreducible ↔ π.reverse.IsSumReducible := by
  rw [isSumReducible_reverse_iff]
  exact isSumIrreducible_iff_isSkewReducible_of_isSeparablePerm hsep hsz

/-- For a separable permutation of size at least `2`, `π` is sum-irreducible iff `π.complement` is
sum-reducible. -/
theorem isSumIrreducible_iff_complement_isSumReducible_of_isSeparablePerm {π : PatternPerm}
    (hsep : π.IsSeparablePerm) (hsz : 2 ≤ π.size) :
    π.IsSumIrreducible ↔ π.complement.IsSumReducible := by
  rw [isSumReducible_complement_iff]
  exact isSumIrreducible_iff_isSkewReducible_of_isSeparablePerm hsep hsz

/-- Non-separable sharpness witness: `perm2413` is sum-irreducible. -/
theorem isSumIrreducible_perm2413 : perm2413.IsSumIrreducible := by decide

/-- Non-separable sharpness witness: `perm2413.reverse` (`= perm3142`) is also sum-irreducible. -/
theorem isSumIrreducible_reverse_perm2413 : perm2413.reverse.IsSumIrreducible := by decide

/-- Non-separable sharpness witness: `perm2413.complement` (`= perm3142`) is also
sum-irreducible. -/
theorem isSumIrreducible_complement_perm2413 : perm2413.complement.IsSumIrreducible := by decide

end SeparableStructure

/-! ### Finite sets and West's large Schröder enumeration -/

section WestSchroderEnumeration

/-- The finset of separable permutations of size `n` (empty when `n = 0`). -/
@[expose] def separablePermsOfSize (n : ℕ) : Finset PatternPerm :=
  (permsOfSize n).filter IsSeparablePerm

theorem separablePermsOfSize_def (n : ℕ) :
    separablePermsOfSize n = (permsOfSize n).filter IsSeparablePerm := rfl

/-- The finset of sum-irreducible separable permutations of size `n`. -/
@[expose] def irrSeparablePermsOfSize (n : ℕ) : Finset PatternPerm :=
  (separablePermsOfSize n).filter IsSumIrreducible

theorem irrSeparablePermsOfSize_def (n : ℕ) :
    irrSeparablePermsOfSize n = (separablePermsOfSize n).filter IsSumIrreducible := rfl

/-- The finset of sum-reducible separable permutations of size `n`. -/
@[expose] def redSeparablePermsOfSize (n : ℕ) : Finset PatternPerm :=
  (separablePermsOfSize n).filter IsSumReducible

theorem redSeparablePermsOfSize_def (n : ℕ) :
    redSeparablePermsOfSize n = (separablePermsOfSize n).filter IsSumReducible := rfl

@[simp, grind =] theorem mem_separablePermsOfSize {n : ℕ} {π : PatternPerm} :
    π ∈ separablePermsOfSize n ↔ π.size = n ∧ π.IsSeparablePerm := by
  rw [separablePermsOfSize_def, Finset.mem_filter, mem_permsOfSize]

@[simp, grind =] theorem mem_irrSeparablePermsOfSize {n : ℕ} {π : PatternPerm} :
    π ∈ irrSeparablePermsOfSize n ↔ π.size = n ∧ π.IsSeparablePerm ∧ π.IsSumIrreducible := by
  rw [irrSeparablePermsOfSize_def, Finset.mem_filter, mem_separablePermsOfSize, and_assoc]

@[simp, grind =] theorem mem_redSeparablePermsOfSize {n : ℕ} {π : PatternPerm} :
    π ∈ redSeparablePermsOfSize n ↔ π.size = n ∧ π.IsSeparablePerm ∧ π.IsSumReducible := by
  rw [redSeparablePermsOfSize_def, Finset.mem_filter, mem_separablePermsOfSize, and_assoc]

/-- Sum-irreducible and sum-reducible separable permutations of size `n` are disjoint. -/
theorem disjoint_irr_red (n : ℕ) :
    Disjoint (irrSeparablePermsOfSize n) (redSeparablePermsOfSize n) :=
  Finset.disjoint_filter.mpr fun _ _ hirr hred ↦ hirr hred

/-- Sum-irreducible and sum-reducible separable permutations partition `separablePermsOfSize n`. -/
theorem irr_union_red_eq_separablePermsOfSize (n : ℕ) :
    irrSeparablePermsOfSize n ∪ redSeparablePermsOfSize n = separablePermsOfSize n := by
  ext π
  simp only [Finset.mem_union, mem_irrSeparablePermsOfSize, mem_redSeparablePermsOfSize,
    mem_separablePermsOfSize, isSumIrreducible_def]
  tauto

/-- Additive cardinality split of `separablePermsOfSize n`. -/
theorem card_irr_add_card_red_eq_card_separablePermsOfSize (n : ℕ) :
    (irrSeparablePermsOfSize n).card + (redSeparablePermsOfSize n).card =
      (separablePermsOfSize n).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_irr_red n), irr_union_red_eq_separablePermsOfSize]

/-- For `n ≥ 2`, reversal restricts to a bijection between `irrSeparablePermsOfSize n` and
`redSeparablePermsOfSize n`, so both halves have equal cardinality. -/
theorem card_irrSeparablePermsOfSize_eq_card_redSeparablePermsOfSize {n : ℕ} (hn : 2 ≤ n) :
    (irrSeparablePermsOfSize n).card = (redSeparablePermsOfSize n).card := by
  refine Finset.card_bij (fun π _ ↦ π.reverse) (fun π hπ ↦ ?_) (fun a _ b _ hab ↦ ?_)
    (fun ρ hρ ↦ ?_)
  · obtain ⟨hsz, hsep, hirr⟩ := mem_irrSeparablePermsOfSize.mp hπ
    exact mem_redSeparablePermsOfSize.mpr ⟨by rw [size_reverse, hsz],
      (isSeparablePerm_reverse_iff π).mpr hsep,
      (isSumIrreducible_iff_reverse_isSumReducible_of_isSeparablePerm hsep (hsz ▸ hn)).mp hirr⟩
  · have hr := congrArg reverse hab; rwa [reverse_reverse, reverse_reverse] at hr
  · obtain ⟨hsz, hsep, hred⟩ := mem_redSeparablePermsOfSize.mp hρ
    refine ⟨ρ.reverse, mem_irrSeparablePermsOfSize.mpr ⟨by rw [size_reverse, hsz],
      (isSeparablePerm_reverse_iff ρ).mpr hsep, ?_⟩, reverse_reverse ρ⟩
    rwa [isSumIrreducible_iff_reverse_isSumReducible_of_isSeparablePerm
      ((isSeparablePerm_reverse_iff ρ).mpr hsep) (by rw [size_reverse, hsz]; exact hn),
      reverse_reverse]

private lemma two_mul_card_irrSeparablePermsOfSize {n : ℕ} (hn : 2 ≤ n) :
    2 * (irrSeparablePermsOfSize n).card = (separablePermsOfSize n).card := by
  have := card_irr_add_card_red_eq_card_separablePermsOfSize n
  have := card_irrSeparablePermsOfSize_eq_card_redSeparablePermsOfSize hn; omega

private lemma two_mul_card_redSeparablePermsOfSize {n : ℕ} (hn : 2 ≤ n) :
    2 * (redSeparablePermsOfSize n).card = (separablePermsOfSize n).card := by
  have := card_irr_add_card_red_eq_card_separablePermsOfSize n
  have := card_irrSeparablePermsOfSize_eq_card_redSeparablePermsOfSize hn; omega

@[simp] theorem separablePermsOfSize_zero : separablePermsOfSize 0 = ∅ := by
  simp [separablePermsOfSize_def]

@[simp] theorem separablePermsOfSize_one : separablePermsOfSize 1 = {perm1} := by
  ext π; simp only [mem_separablePermsOfSize, Finset.mem_singleton]
  exact ⟨fun ⟨hsz, _⟩ ↦ eq_perm1_of_size_eq_one hsz, fun h ↦ by subst h; exact ⟨rfl, by decide⟩⟩

@[simp] theorem irrSeparablePermsOfSize_one : irrSeparablePermsOfSize 1 = {perm1} := by
  ext π; simp only [irrSeparablePermsOfSize_def, Finset.mem_filter, separablePermsOfSize_one,
    Finset.mem_singleton]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ isSumIrreducible_perm1⟩⟩

@[simp] theorem redSeparablePermsOfSize_one : redSeparablePermsOfSize 1 = ∅ := by
  ext π; simp only [redSeparablePermsOfSize_def, Finset.mem_filter, separablePermsOfSize_one,
    Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
  rintro rfl; exact not_isSumReducible_perm1

private lemma card_redSeparablePermsOfSize_succ_succ (n : ℕ) :
    (redSeparablePermsOfSize (n + 2)).card =
      ∑ k ∈ Finset.Ico 1 (n + 2),
        (irrSeparablePermsOfSize k).card * (separablePermsOfSize (n + 2 - k)).card := by
  let T := (Finset.Ico 1 (n + 2)).sigma fun k ↦
    irrSeparablePermsOfSize k ×ˢ separablePermsOfSize (n + 2 - k)
  have hT : T.card = ∑ k ∈ Finset.Ico 1 (n + 2),
      (irrSeparablePermsOfSize k).card * (separablePermsOfSize (n + 2 - k)).card := by
    simp [T, Finset.card_sigma, Finset.card_product]
  rw [← hT]; symm
  refine Finset.card_bij (fun p _ ↦ p.2.1.directSum p.2.2) (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun π hπ ↦ ?_)
  · simp only [T, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product,
      mem_irrSeparablePermsOfSize, mem_separablePermsOfSize] at hp
    rcases hp with ⟨⟨hk1, hk2⟩, ⟨hσsz, hσsep, _⟩, ⟨hτsz, hτsep⟩⟩
    exact mem_redSeparablePermsOfSize.mpr ⟨by rw [size_directSum, hσsz, hτsz]; omega,
      (isSeparablePerm_directSum_iff _ _).mpr ⟨hσsep, hτsep⟩, isSumReducible_directSum _ _⟩
  · simp only [T, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_product,
      mem_irrSeparablePermsOfSize, mem_separablePermsOfSize] at hp₁ hp₂
    rcases p₁ with ⟨k₁, σ₁, τ₁⟩; rcases p₂ with ⟨k₂, σ₂, τ₂⟩
    obtain ⟨h1, h2⟩ := eq_of_directSum_eq_of_isSumIrreducible_left heq hp₁.2.1.2.2 hp₂.2.1.2.2
    subst h1; subst h2
    have hk : k₁ = k₂ := hp₁.2.1.1.symm.trans hp₂.2.1.1; subst hk; rfl
  · obtain ⟨hsz, hsep, hred⟩ := mem_redSeparablePermsOfSize.mp hπ
    let q := sumFirstSplitEquiv ⟨π, hred⟩
    have heq : q.val.1.directSum q.val.2 = π := directSum_sumFirstSplitEquiv ⟨π, hred⟩
    have htot : q.val.1.size + q.val.2.size = n + 2 := by rw [← size_directSum, heq, hsz]
    obtain ⟨hσsep, hτsep⟩ := (isSeparablePerm_directSum_iff q.val.1 q.val.2).mp (heq.symm ▸ hsep)
    exact ⟨⟨q.val.1.size, q.val.1, q.val.2⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_Ico.mpr ⟨q.val.1.size_pos, by dsimp only; have := q.val.2.size_pos; omega⟩,
       Finset.mem_product.mpr ⟨mem_irrSeparablePermsOfSize.mpr ⟨rfl, hσsep, q.property⟩,
         mem_separablePermsOfSize.mpr ⟨by dsimp only; omega, hτsep⟩⟩⟩, heq⟩

/-- West's enumeration theorem: the number of separable permutations of size `n + 1` equals the
`n`-th large Schröder number `Nat.largeSchroder n`. -/
theorem card_separablePermsOfSize (n : ℕ) :
    (separablePermsOfSize (n + 1)).card = Nat.largeSchroder n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [← two_mul_card_redSeparablePermsOfSize (by omega : 2 ≤ m + 2),
        card_redSeparablePermsOfSize_succ_succ m, Finset.mul_sum,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 2)]
      have hbot : 2 * ((irrSeparablePermsOfSize 1).card *
          (separablePermsOfSize (m + 2 - 1)).card) =
          Nat.largeSchroder m + Nat.largeSchroder 0 * Nat.largeSchroder (m - 0) := by
        rw [show m + 2 - 1 = m + 1 by omega, irrSeparablePermsOfSize_one, Finset.card_singleton,
          one_mul, ih m (Nat.lt_succ_self m), Nat.largeSchroder_zero, Nat.sub_zero]; omega
      have hrest : (∑ k ∈ Finset.Ico 2 (m + 2),
          2 * ((irrSeparablePermsOfSize k).card * (separablePermsOfSize (m + 2 - k)).card)) =
          ∑ j ∈ Finset.Ico 1 (m + 1), Nat.largeSchroder j * Nat.largeSchroder (m - j) := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
          (fun j hj ↦ ?_) (fun k hk ↦ ?_)
        · rw [Finset.mem_Ico] at hk ⊢; omega
        · rw [Finset.mem_Ico] at hk₁ hk₂; omega
        · rw [Finset.mem_Ico] at hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · rw [Finset.mem_Ico] at hk
          rw [← mul_assoc, two_mul_card_irrSeparablePermsOfSize hk.1]
          have h1 : k = (k - 1) + 1 := by omega
          have h2 : m + 2 - k = (m - (k - 1)) + 1 := by omega
          rw [h2, ih (m - (k - 1)) (by omega), h1, ih (k - 1) (by omega), Nat.add_sub_cancel]
      rw [hbot, hrest, add_assoc]
      have hsum0 : Nat.largeSchroder 0 * Nat.largeSchroder (m - 0) +
          ∑ j ∈ Finset.Ico 1 (m + 1), Nat.largeSchroder j * Nat.largeSchroder (m - j) =
          ∑ j ∈ Finset.Iic m, Nat.largeSchroder j * Nat.largeSchroder (m - j) := by
        have hsplit := Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos m)
          (fun j ↦ Nat.largeSchroder j * Nat.largeSchroder (m - j))
        have hIco : Finset.Ico 0 (m + 1) = Finset.Iic m := by ext z; simp
        rw [hIco] at hsplit; exact hsplit.symm
      rw [hsum0, ← Nat.largeSchroder_succ]

end WestSchroderEnumeration

end PatternPerm

namespace Equiv.Perm

/-- Equivalence-level West enumeration: the number of separable permutations in `Perm (Fin (n + 1))`
equals `Nat.largeSchroder n`. -/
theorem card_isSeparablePerm (n : ℕ) :
    (Finset.univ.filter (fun σ : Perm (Fin (n + 1)) ↦ σ.IsSeparablePerm)).card =
      Nat.largeSchroder n := by
  rw [← PatternPerm.card_separablePermsOfSize n]; symm
  refine Finset.card_bij (fun π hπ ↦ PatternPerm.sizeEquiv (n + 1) (Nat.succ_pos n)
      ⟨π, (PatternPerm.mem_separablePermsOfSize.mp hπ).1⟩)
    (fun π hπ ↦ ?_) (fun _ _ _ _ heq ↦ ?_) (fun σ hσ ↦ ?_)
  · obtain ⟨hsz, hsep⟩ := PatternPerm.mem_separablePermsOfSize.mp hπ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases π with
    | mk m hm p =>
      dsimp only at hsz; subst hsz
      exact (PatternPerm.isSeparablePerm_iff_perm ⟨n + 1, hm, p⟩).mp hsep
  · exact congrArg Subtype.val ((PatternPerm.sizeEquiv (n + 1) (Nat.succ_pos n)).injective heq)
  · have hsep : σ.IsSeparablePerm := (Finset.mem_filter.mp hσ).2
    exact ⟨PatternPerm.ofPerm (Nat.succ_pos n) σ, PatternPerm.mem_separablePermsOfSize.mpr
      ⟨rfl, (PatternPerm.isSeparablePerm_iff_perm _).mpr hsep⟩, rfl⟩

end Equiv.Perm

/-! ### Concrete skew-sum, irreducibility, and Schröder enumeration witnesses -/

section SkewSumWitnesses

/-- Concrete witnesses verifying `1 ⊕ 1 = 12`, `1 ⊖ 1 = 21`, `12 ⊖ 21 = 3421`,
irreducibility/reducibility splits on length-`3` and length-`4` patterns, non-separable sharpness
on `2413`, and exact counts `|separablePermsOfSize k| = 1, 2, 6, 22` for `k = 1, 2, 3, 4` with
`11` sum-irreducible and `11` sum-reducible separable permutations of length `4`. -/
theorem PatternPerm.skewSum_and_schroder_witnesses :
    PatternPerm.perm1.directSum PatternPerm.perm1 = PatternPerm.perm12 ∧
      PatternPerm.perm1.skewSum PatternPerm.perm1 = PatternPerm.perm21 ∧
      PatternPerm.perm12.skewSum PatternPerm.perm21 = PatternPerm.perm3421 ∧
      PatternPerm.perm231.IsSkewReducible ∧
      PatternPerm.perm231.IsSumIrreducible ∧
      PatternPerm.perm132.IsSumReducible ∧
      PatternPerm.perm132.IsSkewIrreducible ∧
      PatternPerm.perm2413.IsSumIrreducible ∧
      PatternPerm.perm2413.IsSkewIrreducible ∧
      (PatternPerm.separablePermsOfSize 1).card = 1 ∧
      (PatternPerm.separablePermsOfSize 2).card = 2 ∧
      (PatternPerm.separablePermsOfSize 3).card = 6 ∧
      (PatternPerm.separablePermsOfSize 4).card = 22 ∧
      (PatternPerm.irrSeparablePermsOfSize 4).card = 11 ∧
      (PatternPerm.redSeparablePermsOfSize 4).card = 11 := by
  decide

end SkewSumWitnesses
