module

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.Combinatorics.Young.HookMultiplicity
public import PaperLib.Combinatorics.Young.NearBalanced

/-!
# Self-Conjugate Partitions, Sylvester's Bijection, and Hook Generating Series

This module develops the Frobenius-diagonal parameterization and shifted Maya symmetry of
self-conjugate Young diagrams (`μ.transpose = μ`) and self-conjugate integer partitions
(`p.conjugate = p`), Sylvester's bijection with partitions into distinct odd parts, and the
Amdeberhan--Andrews--Ono--Singh rational generating function for hook-length multiplicities in
self-conjugate partitions:

1. **Frobenius-diagonal reconstruction and shifted Maya symmetry**: `YoungDiagram.frobArmsFinset`
   and `YoungDiagram.ofFrobeniusDiag` identify self-conjugate Young diagrams (`μ.transpose = μ`)
   with finite subsets $S \subseteq \mathbb{N}$ of weight $\sum_{a \in S} (2a + 1)$
   (`YoungDiagram.selfConjugateEquivFinset`). On the shifted Maya set $\mathcal{B}_{-1}(\mu)$,
   transposition acts by $u \mapsto -1 - u$ complemented
   (`YoungDiagram.transpose_eq_self_iff_shiftedBetaSet`), giving
   $a \in \mathcal{B}_{-1}(\mu) \iff a \in S$ and $-1 - a \in \mathcal{B}_{-1}(\mu) \iff a \notin S$
   when $\mu^t = \mu$.
2. **Sylvester's bijection**: `Nat.Partition.selfConjugates n` and
   `Nat.Partition.selfConjugatesEquivOddDistincts` establish the explicit bijection between
   self-conjugate partitions of `n` and `Nat.Partition.oddDistincts n`, yielding
   `Nat.Partition.card_selfConjugates_eq_card_oddDistincts`.
3. **Abacus hook-count formula and rational generating series**:
   `YoungDiagram.hookCount_eq_of_transpose_eq` expresses `μ.hookCount t` in terms of
   `μ.frobArmsFinset` for `1 ≤ t`. Defining `Nat.Partition.selfConjugateSeries` and
   `Nat.Partition.selfConjugateHookSeries`, a finite-cutoff telescoping and pairing argument proves
   the denominator-free Amdeberhan--Andrews--Ono--Singh identities over any commutative ring `R`
   (`one_sub_X_pow_two_mul_selfConjugateHookSeries_even`,
   `one_sub_X_pow_mul_selfConjugateHookSeries_odd`) and their inverse forms over any field `R`
   (`selfConjugateHookSeries_eq_even`, `selfConjugateHookSeries_eq_odd`), followed by concrete
   small-coefficient and sharpness witnesses (`Nat.Partition.selfConjugate_witnesses`).

## Main declarations

- `YoungDiagram.frobArmsFinset`, `YoungDiagram.ofFrobeniusDiag`,
  `YoungDiagram.selfConjugateEquivFinset`, `YoungDiagram.transpose_eq_self_iff_shiftedBetaSet`:
  Frobenius-diagonal correspondence and shifted Maya symmetry.
- `Nat.Partition.selfConjugates`, `Nat.Partition.selfConjugatesEquivOddDistincts`,
  `Nat.Partition.card_selfConjugates_eq_card_oddDistincts`: Sylvester's bijection.
- `YoungDiagram.hookCount_eq_of_transpose_eq`: abacus hook-count formula on self-conjugate
  diagrams.
- `Nat.Partition.selfConjugateSeries`, `Nat.Partition.selfConjugateHookCount`,
  `Nat.Partition.selfConjugateHookSeries`,
  `Nat.Partition.one_sub_X_pow_two_mul_selfConjugateHookSeries_even`,
  `Nat.Partition.one_sub_X_pow_mul_selfConjugateHookSeries_odd`,
  `Nat.Partition.selfConjugateHookSeries_eq_even`, `Nat.Partition.selfConjugateHookSeries_eq_odd`:
  generating series and rational product formulas.
- `Nat.Partition.selfConjugate_witnesses`: concrete evaluations and sharpness witnesses.

## References

* Catherine H. Cossaboom, *Hook length biases for self-conjugate partitions and partitions with
  distinct odd parts*, arXiv:2406.18480 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Finset PowerSeries

namespace YoungDiagram

/-! ### Self-Conjugate Young Diagrams, Frobenius Diagonal Reconstruction, and Maya Symmetry -/

private theorem intBetaNumber_sub_one_eq_shiftedBetaSet (μ : YoungDiagram) (u : ℤ) :
    u ∈ μ.shiftedBetaSet (-1) ↔ ∃ i : ℕ, μ.intBetaNumber i - 1 = u := by
  rw [mem_shiftedBetaSet_iff]; simp_rw [sub_eq_add_neg]

private theorem exists_colGap_of_not_mem_range_intBetaNumber (μ : YoungDiagram) (z : ℤ)
    (hz : z ∉ Set.range μ.intBetaNumber) :
    ∃ j : ℕ, z = (j : ℤ) + 1 - (μ.colLen j : ℤ) := by
  have hex : ∃ k : ℕ, μ.intBetaNumber k ≤ z := ⟨μ.colLen 0 + z.natAbs, by
    rw [μ.intBetaNumber_eq_neg_of_colLen_le (by omega)]; omega⟩
  classical
  let k₀ := Nat.find hex
  have hk₀_lt : (μ.rowLen k₀ : ℤ) - (k₀ : ℤ) < z := by
    rw [← intBetaNumber_apply]
    exact lt_of_le_of_ne (Nat.find_spec hex) fun h ↦ hz ⟨k₀, h⟩
  have hk₀_prev : k₀ = 0 ∨ z < μ.intBetaNumber (k₀ - 1) := by
    rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
    · exact Or.inl h0
    · exact Or.inr (lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos)))
  let j₀ : ℕ := (z + (k₀ : ℤ) - 1).toNat
  have hj₀_cast : (j₀ : ℤ) = z + (k₀ : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
  have hcol_eq : μ.colLen j₀ = k₀ := by
    apply le_antisymm
    · by_contra hgt
      have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hgt)); omega
    · rcases hk₀_prev with h0 | hprev
      · rw [h0]; exact Nat.zero_le _
      · have hpos : 0 < k₀ := Nat.pos_of_ne_zero fun h0 ↦ by
          have hk1 : k₀ - 1 = 0 := by omega
          rw [h0] at hk₀_lt
          rw [hk1, intBetaNumber_apply] at hprev
          simp only [Nat.cast_zero, sub_zero] at hk₀_lt hprev
          omega
        have hsub : ((k₀ - 1 : ℕ) : ℤ) = (k₀ : ℤ) - 1 := by omega
        rw [intBetaNumber_apply, hsub] at hprev
        have hcol_gt : k₀ - 1 < μ.colLen j₀ :=
          mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
        omega
  exact ⟨j₀, by rw [hcol_eq]; omega⟩

/-- Transposing a Young diagram replaces `μ.shiftedBetaSet (-1)` by
`{u | -1 - u ∉ μ.shiftedBetaSet (-1)}`. -/
theorem mem_shiftedBetaSet_transpose_neg_one_iff (μ : YoungDiagram) (u : ℤ) :
    u ∈ μ.transpose.shiftedBetaSet (-1) ↔ -1 - u ∉ μ.shiftedBetaSet (-1) := by
  rw [intBetaNumber_sub_one_eq_shiftedBetaSet, intBetaNumber_sub_one_eq_shiftedBetaSet]
  constructor
  · rintro ⟨j, hj⟩ ⟨i, hi⟩
    rw [intBetaNumber_apply, rowLen_transpose] at hj; rw [intBetaNumber_apply] at hi
    exact μ.rowLen_add_colLen_ne_add_add_one i j (by omega)
  · intro hnot
    obtain ⟨j, hj⟩ := exists_colGap_of_not_mem_range_intBetaNumber μ (-u) fun ⟨i, hi⟩ ↦
      hnot ⟨i, by omega⟩
    exact ⟨j, by rw [intBetaNumber_apply, rowLen_transpose]; omega⟩

/-- A Young diagram `μ` is self-conjugate (`μ.transpose = μ`) if and only if its `(-1)`-shifted
Maya set `μ.shiftedBetaSet (-1)` satisfies
`u ∈ μ.shiftedBetaSet (-1) ↔ -1 - u ∉ μ.shiftedBetaSet (-1)` for all `u : ℤ`. -/
theorem transpose_eq_self_iff_shiftedBetaSet (μ : YoungDiagram) :
    μ.transpose = μ ↔
      ∀ u : ℤ, u ∈ μ.shiftedBetaSet (-1) ↔ -1 - u ∉ μ.shiftedBetaSet (-1) := by
  constructor
  · intro h u; conv_lhs => rw [← h]
    exact mem_shiftedBetaSet_transpose_neg_one_iff μ u
  · intro h
    have hset : μ.transpose.shiftedBetaSet (-1) = μ.shiftedBetaSet (-1) := by
      ext u; rw [mem_shiftedBetaSet_transpose_neg_one_iff, h u]
    exact (shiftedBetaSet_inj.mp hset).2

/-- The finite set of Frobenius arm lengths `{μ.frobArm i | i < μ.durfeeLen}` of a Young diagram
`μ`. -/
@[expose] def frobArmsFinset (μ : YoungDiagram) : Finset ℕ := Finset.univ.image μ.frobArm

theorem frobArmsFinset_def (μ : YoungDiagram) :
    μ.frobArmsFinset = Finset.univ.image μ.frobArm := rfl

@[simp, grind =]
theorem mem_frobArmsFinset_iff {μ : YoungDiagram} {a : ℕ} :
    a ∈ μ.frobArmsFinset ↔ ∃ i : Fin μ.durfeeLen, μ.frobArm i = a := by simp [frobArmsFinset_def]

@[simp, grind =]
theorem frobArmsFinset_bot : (⊥ : YoungDiagram).frobArmsFinset = ∅ := by
  ext a; simp only [mem_frobArmsFinset_iff, Finset.notMem_empty, iff_false, not_exists]
  exact fun i ↦ Fin.elim0 (durfeeLen_bot ▸ i)

@[simp, grind =]
theorem card_frobArmsFinset (μ : YoungDiagram) : μ.frobArmsFinset.card = μ.durfeeLen := by
  rw [frobArmsFinset_def, Finset.card_image_of_injective _ μ.strictAnti_frobArm.injective,
    Finset.card_fin]

/-- For a self-conjugate Young diagram (`μ.transpose = μ`), the Frobenius leg sequence coincides
with the Frobenius arm sequence. -/
theorem frobLeg_eq_frobArm_of_transpose_eq {μ : YoungDiagram} (hμ : μ.transpose = μ) :
    μ.frobLeg = μ.frobArm := by
  funext i; rw [frobLeg_apply, frobArm_apply]
  have hrow : μ.colLen i.val = μ.rowLen i.val := by
    simpa [rowLen_transpose] using congrArg (fun ν : YoungDiagram ↦ ν.rowLen i.val) hμ
  rw [hrow]

/-- The cell count of a self-conjugate Young diagram (`μ.transpose = μ`) equals
`∑ a ∈ μ.frobArmsFinset, (2 * a + 1)`. -/
theorem card_eq_sum_frobArmsFinset_of_transpose_eq {μ : YoungDiagram} (hμ : μ.transpose = μ) :
    μ.card = ∑ a ∈ μ.frobArmsFinset, (2 * a + 1) := by
  have hcard : μ.card = μ.durfeeLen + ∑ i : Fin μ.durfeeLen, (μ.frobArm i + μ.frobArm i) := by
    rw [card_eq_durfeeLen_add_sum_frobArm_add_frobLeg, frobLeg_eq_frobArm_of_transpose_eq hμ]
  have hlen : μ.durfeeLen = ∑ _i : Fin μ.durfeeLen, 1 := by simp
  rw [hcard, frobArmsFinset_def,
    Finset.sum_image (fun x _ y _ h ↦ μ.strictAnti_frobArm.injective h)]
  conv_lhs => lhs; rw [hlen]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by omega

/-- Reconstructs a self-conjugate Young diagram from any finite subset `S : Finset ℕ` of Frobenius
diagonal arm lengths, with `a = b = betaDescElem S`. -/
@[expose] def ofFrobeniusDiag (S : Finset ℕ) : YoungDiagram :=
  ofFrobenius (betaDescElem S) (betaDescElem S) (strictAnti_betaDescElem S)
    (strictAnti_betaDescElem S)

theorem ofFrobeniusDiag_def (S : Finset ℕ) :
    ofFrobeniusDiag S =
      ofFrobenius (betaDescElem S) (betaDescElem S) (strictAnti_betaDescElem S)
        (strictAnti_betaDescElem S) := rfl

/-- Every diagram reconstructed via `YoungDiagram.ofFrobeniusDiag` is self-conjugate. -/
@[simp]
theorem transpose_ofFrobeniusDiag (S : Finset ℕ) :
    (ofFrobeniusDiag S).transpose = ofFrobeniusDiag S := by
  ext ⟨i, j⟩
  rw [mem_cells, mem_cells, mem_transpose, Prod.swap_prod_mk, ofFrobeniusDiag_def,
    mem_ofFrobenius_iff, mem_ofFrobenius_iff]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_left hij.le, ite_eq_right (not_le.mpr hij)]
  · simp
  · rw [ite_eq_right (not_le.mpr hji), ite_eq_left hji.le]

@[simp, grind =]
theorem durfeeLen_ofFrobeniusDiag (S : Finset ℕ) : (ofFrobeniusDiag S).durfeeLen = S.card := by
  rw [ofFrobeniusDiag_def, durfeeLen_ofFrobenius]

@[simp, grind =]
theorem frobArmsFinset_ofFrobeniusDiag (S : Finset ℕ) :
    (ofFrobeniusDiag S).frobArmsFinset = S := by
  ext a; rw [mem_frobArmsFinset_iff]; constructor
  · rintro ⟨i, rfl⟩
    dsimp only [ofFrobeniusDiag] at i ⊢
    rw [frobArm_ofFrobenius]
    exact betaDescElem_mem S _
  · intro ha
    have ha' : a ∈ (S : Set ℕ) := ha
    rw [← Finset.range_orderEmbOfFin S rfl] at ha'
    obtain ⟨k, hk⟩ := ha'
    refine ⟨(Fin.rev k).cast (durfeeLen_ofFrobeniusDiag S).symm, ?_⟩
    dsimp only [ofFrobeniusDiag]
    rw [frobArm_ofFrobenius, betaDescElem_apply]
    refine (congrArg (S.orderEmbOfFin rfl) ?_).trans hk
    ext; dsimp only [Fin.rev, Fin.cast]; omega

@[simp, grind =]
theorem card_ofFrobeniusDiag (S : Finset ℕ) :
    (ofFrobeniusDiag S).card = ∑ a ∈ S, (2 * a + 1) := by
  rw [card_eq_sum_frobArmsFinset_of_transpose_eq (transpose_ofFrobeniusDiag S),
    frobArmsFinset_ofFrobeniusDiag]

private theorem betaDescElem_frobArmsFinset_eq {μ : YoungDiagram} {i : ℕ}
    (hi₁ : i < μ.frobArmsFinset.card) (hi₂ : i < μ.durfeeLen) :
    betaDescElem μ.frobArmsFinset ⟨i, hi₁⟩ = μ.frobArm ⟨i, hi₂⟩ := by
  let S := μ.frobArmsFinset
  let g : Fin S.card → ℕ := fun k ↦ μ.frobArm ((Fin.rev k).cast μ.card_frobArmsFinset)
  have huniq : g = ⇑(S.orderEmbOfFin rfl) :=
    Finset.orderEmbOfFin_unique rfl (fun k ↦ mem_frobArmsFinset_iff.mpr ⟨_, rfl⟩)
      fun k₁ k₂ hk ↦ μ.strictAnti_frobArm (Fin.mk_lt_mk.mpr (Fin.rev_lt_rev.mpr hk))
  have hev := congrFun huniq (Fin.rev ⟨i, hi₁⟩)
  dsimp only [g] at hev; rw [Fin.rev_rev] at hev; rw [betaDescElem_apply, ← hev]; rfl

/-- Any self-conjugate Young diagram (`μ.transpose = μ`) is recovered from `μ.frobArmsFinset` by
`YoungDiagram.ofFrobeniusDiag`. -/
theorem ofFrobeniusDiag_frobArmsFinset_of_transpose_eq {μ : YoungDiagram}
    (hμ : μ.transpose = μ) :
    ofFrobeniusDiag μ.frobArmsFinset = μ := by
  ext ⟨i, j⟩; rw [mem_cells, mem_cells]
  conv_rhs => rw [← ofFrobenius_frobArm_frobLeg μ]
  simp only [ofFrobeniusDiag_def, mem_ofFrobenius_iff]
  split_ifs with hij
  · constructor
    · rintro ⟨hi, hj⟩; have hi' : i < μ.durfeeLen := μ.card_frobArmsFinset ▸ hi
      exact ⟨hi', by rwa [← betaDescElem_frobArmsFinset_eq hi hi']⟩
    · rintro ⟨hi', hj⟩; have hi : i < μ.frobArmsFinset.card := μ.card_frobArmsFinset.symm ▸ hi'
      exact ⟨hi, by rwa [betaDescElem_frobArmsFinset_eq hi hi']⟩
  · have hleg := congrFun (frobLeg_eq_frobArm_of_transpose_eq hμ)
    constructor
    · rintro ⟨hj, hi⟩; have hj' : j < μ.durfeeLen := μ.card_frobArmsFinset ▸ hj
      exact ⟨hj', by rw [hleg ⟨j, hj'⟩, ← betaDescElem_frobArmsFinset_eq hj hj']; exact hi⟩
    · rintro ⟨hj', hi⟩; have hj : j < μ.frobArmsFinset.card := μ.card_frobArmsFinset.symm ▸ hj'
      exact ⟨hj, by rw [betaDescElem_frobArmsFinset_eq hj hj', ← hleg ⟨j, hj'⟩]; exact hi⟩

/-- Canonical bijection between self-conjugate Young diagrams (`μ.transpose = μ`) and finite
subsets of `ℕ`. -/
@[expose] def selfConjugateEquivFinset : {μ : YoungDiagram // μ.transpose = μ} ≃ Finset ℕ where
  toFun μ := μ.val.frobArmsFinset
  invFun S := ⟨ofFrobeniusDiag S, transpose_ofFrobeniusDiag S⟩
  left_inv μ := Subtype.ext (ofFrobeniusDiag_frobArmsFinset_of_transpose_eq μ.property)
  right_inv S := frobArmsFinset_ofFrobeniusDiag S

@[simp]
theorem selfConjugateEquivFinset_apply (μ : {μ : YoungDiagram // μ.transpose = μ}) :
    selfConjugateEquivFinset μ = μ.val.frobArmsFinset := rfl

@[simp]
theorem selfConjugateEquivFinset_symm_apply_coe (S : Finset ℕ) :
    (selfConjugateEquivFinset.symm S : YoungDiagram) = ofFrobeniusDiag S := rfl

/-- Shifted Maya correspondence for nonnegative indices: `(a : ℤ) ∈ μ.shiftedBetaSet (-1)` if and
only if `a ∈ μ.frobArmsFinset`. -/
theorem natCast_mem_shiftedBetaSet_neg_one_iff (μ : YoungDiagram) (a : ℕ) :
    (a : ℤ) ∈ μ.shiftedBetaSet (-1) ↔ a ∈ μ.frobArmsFinset := by
  rw [intBetaNumber_sub_one_eq_shiftedBetaSet, mem_frobArmsFinset_iff]; constructor
  · rintro ⟨i, hi⟩; rw [intBetaNumber_apply] at hi
    refine ⟨⟨i, lt_durfeeLen_iff_lt_rowLen.mpr (by omega)⟩, ?_⟩
    rw [frobArm_apply]; dsimp; omega
  · rintro ⟨i, rfl⟩; refine ⟨i.val, ?_⟩
    rw [intBetaNumber_apply]; have hadd := μ.frobArm_add_succ i; omega

/-- Shifted Maya correspondence for negative indices on self-conjugate diagrams (`μ.transpose = μ`):
`-1 - (a : ℤ) ∈ μ.shiftedBetaSet (-1)` if and only if `a ∉ μ.frobArmsFinset`. -/
theorem neg_one_sub_natCast_mem_shiftedBetaSet_iff {μ : YoungDiagram} (hμ : μ.transpose = μ)
    (a : ℕ) :
    -1 - (a : ℤ) ∈ μ.shiftedBetaSet (-1) ↔ a ∉ μ.frobArmsFinset := by
  have hsym := (transpose_eq_self_iff_shiftedBetaSet μ).mp hμ (-1 - (a : ℤ))
  have hneg : -1 - (-1 - (a : ℤ)) = (a : ℤ) := by ring
  rw [hneg, natCast_mem_shiftedBetaSet_neg_one_iff] at hsym; exact hsym

end YoungDiagram

/-! ### Self-Conjugate Partitions and Sylvester's Bijection -/

namespace Nat.Partition

/-- The finite set of self-conjugate partitions of `n` (`p.conjugate = p`). -/
@[expose] def selfConjugates (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p : n.Partition ↦ p.conjugate = p

theorem selfConjugates_def (n : ℕ) :
    selfConjugates n = Finset.univ.filter fun p : n.Partition ↦ p.conjugate = p := rfl

@[simp, grind =]
theorem mem_selfConjugates {n : ℕ} {p : n.Partition} :
    p ∈ selfConjugates n ↔ p.conjugate = p := by simp [selfConjugates_def]

private theorem two_mul_add_one_inj : Function.Injective (fun a : ℕ ↦ 2 * a + 1) := by
  intro a b h; dsimp only at h; omega

private theorem div_two_injOn_odd {q : Multiset ℕ} (hq : ∀ m ∈ q, ¬ Even m) :
    ∀ a ∈ q, ∀ b ∈ q, a / 2 = b / 2 → a = b := by
  intro a ha b hb h
  obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp (hq a ha)
  obtain ⟨l, rfl⟩ := Nat.not_even_iff_odd.mp (hq b hb); omega

private theorem sum_frobArmsFinset_eq_of_mem_selfConjugates {n : ℕ} {p : n.Partition}
    (hp : p ∈ selfConjugates n) :
    ∑ a ∈ (YoungDiagram.ofPartition p).frobArmsFinset, (2 * a + 1) = n := by
  have hsc := conjugate_eq_self_iff.mp (mem_selfConjugates.mp hp)
  rw [← YoungDiagram.card_eq_sum_frobArmsFinset_of_transpose_eq hsc, YoungDiagram.card_ofPartition]

private theorem card_ofFrobeniusDiag_image_div_two {n : ℕ} {q : n.Partition}
    (hq : q ∈ oddDistincts n) :
    (YoungDiagram.ofFrobeniusDiag (q.parts.toFinset.image (· / 2))).card = n := by
  have hmem := Finset.mem_inter.mp hq
  have hodds : ∀ m ∈ q.parts, ¬ Even m := by simpa [odds, restricted] using hmem.1
  have hnodup : q.parts.Nodup := by simpa [distincts] using hmem.2
  rw [YoungDiagram.card_ofFrobeniusDiag, Finset.sum_image (fun a ha b hb h ↦
    div_two_injOn_odd hodds a (Multiset.mem_toFinset.mp ha) b (Multiset.mem_toFinset.mp hb) h)]
  have hmap : q.parts.toFinset.val.map (fun m ↦ 2 * (m / 2) + 1) = q.parts := by
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    conv_rhs => rw [← Multiset.map_id q.parts]
    refine Multiset.map_congr rfl fun m hm ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp (hodds m hm); dsimp; omega
  calc
    ∑ m ∈ q.parts.toFinset, (2 * (m / 2) + 1) =
        (q.parts.toFinset.val.map (fun m ↦ 2 * (m / 2) + 1)).sum := rfl
    _ = q.parts.sum := by rw [hmap]
    _ = n := q.parts_sum

/-- **Sylvester's bijection** between self-conjugate partitions of `n` and partitions of `n` into
distinct odd parts, sending a self-conjugate partition `p` to
`{2a + 1 | a ∈ frobArmsFinset (YD p)}`. -/
def selfConjugatesEquivOddDistincts (n : ℕ) :
    {p : n.Partition // p ∈ selfConjugates n} ≃ {q : n.Partition // q ∈ oddDistincts n} where
  toFun p :=
    let S := (YoungDiagram.ofPartition p.val).frobArmsFinset
    ⟨{ parts := S.val.map (2 * · + 1)
       parts_pos := by intro m hm; obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hm; omega
       parts_sum := sum_frobArmsFinset_eq_of_mem_selfConjugates p.property },
     Finset.mem_inter.mpr ⟨by
      simp only [odds, restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro m hm; obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hm; simp, by
      simp only [distincts, Finset.mem_filter, Finset.mem_univ, true_and]
      exact S.nodup.map two_mul_add_one_inj⟩⟩
  invFun q :=
    let S := q.val.parts.toFinset.image (· / 2)
    ⟨(YoungDiagram.ofFrobeniusDiag S).toPartition
        (card_ofFrobeniusDiag_image_div_two q.property), by
      rw [mem_selfConjugates, conjugate_eq_self_iff, YoungDiagram.ofPartition_toPartition]
      exact YoungDiagram.transpose_ofFrobeniusDiag S⟩
  left_inv p := by
    obtain ⟨p, hp⟩ := p; apply Subtype.ext; apply YoungDiagram.ofPartition_injective
    dsimp only; rw [YoungDiagram.ofPartition_toPartition]
    have hsc := conjugate_eq_self_iff.mp (mem_selfConjugates.mp hp)
    have himg :
        ((YoungDiagram.ofPartition p).frobArmsFinset.val.map (2 * · + 1)).toFinset.image (· / 2) =
          (YoungDiagram.ofPartition p).frobArmsFinset := by
      ext a; simp only [Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_map, Finset.mem_val]
      constructor
      · rintro ⟨m, ⟨b, hb, rfl⟩, rfl⟩; rw [show (2 * b + 1) / 2 = b by omega]; exact hb
      · intro ha; exact ⟨2 * a + 1, ⟨a, ha, rfl⟩, by omega⟩
    rw [himg, YoungDiagram.ofFrobeniusDiag_frobArmsFinset_of_transpose_eq hsc]
  right_inv q := by
    obtain ⟨q, hq⟩ := q; apply Subtype.ext; apply Nat.Partition.ext
    dsimp only
    rw [YoungDiagram.ofPartition_toPartition, YoungDiagram.frobArmsFinset_ofFrobeniusDiag]
    have hmem := Finset.mem_inter.mp hq
    have hodds : ∀ m ∈ q.parts, ¬ Even m := by simpa [odds, restricted] using hmem.1
    have hnodup : q.parts.Nodup := by simpa [distincts] using hmem.2
    have hmap_nodup : (q.parts.map (· / 2)).Nodup :=
      Multiset.Nodup.map_on (div_two_injOn_odd hodds) hnodup
    have hval : (q.parts.toFinset.image (· / 2)).val = q.parts.map (· / 2) := by
      apply Multiset.ext.mpr; intro a
      by_cases ha : a ∈ q.parts.map (· / 2)
      · have ha' : a ∈ q.parts.toFinset.image (· / 2) := by simpa [Finset.mem_image] using ha
        rw [Multiset.nodup_iff_count_eq_one.mp (q.parts.toFinset.image (· / 2)).nodup _ ha',
          Multiset.nodup_iff_count_eq_one.mp hmap_nodup _ ha]
      · have ha' : a ∉ q.parts.toFinset.image (· / 2) := by simpa [Finset.mem_image] using ha
        rw [Multiset.count_eq_zero_of_notMem ha', Multiset.count_eq_zero_of_notMem ha]
    rw [hval, Multiset.map_map]; conv_rhs => rw [← Multiset.map_id q.parts]
    refine Multiset.map_congr rfl fun m hm ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp (hodds m hm); dsimp; omega

@[simp]
theorem selfConjugatesEquivOddDistincts_apply_parts (n : ℕ)
    (p : {p : n.Partition // p ∈ selfConjugates n}) :
    (selfConjugatesEquivOddDistincts n p).val.parts =
      (YoungDiagram.ofPartition p.val).frobArmsFinset.val.map (2 * · + 1) := by
  dsimp [selfConjugatesEquivOddDistincts]

/-- Characterization of part membership under `Nat.Partition.selfConjugatesEquivOddDistincts`. -/
theorem mem_parts_selfConjugatesEquivOddDistincts_iff {n : ℕ}
    (p : {p : n.Partition // p ∈ selfConjugates n}) {m : ℕ} :
    m ∈ (selfConjugatesEquivOddDistincts n p).val.parts ↔
      Odd m ∧ m / 2 ∈ (YoungDiagram.ofPartition p.val).frobArmsFinset := by
  rw [selfConjugatesEquivOddDistincts_apply_parts, Multiset.mem_map]; constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, by rw [show (2 * a + 1) / 2 = a by omega]; exact ha⟩
  · rintro ⟨⟨k, rfl⟩, hk⟩
    exact ⟨k, by rw [show (2 * k + 1) / 2 = k by omega] at hk; exact hk, rfl⟩

@[simp]
theorem selfConjugatesEquivOddDistincts_symm_apply_ofPartition (n : ℕ)
    (q : {q : n.Partition // q ∈ oddDistincts n}) :
    YoungDiagram.ofPartition ((selfConjugatesEquivOddDistincts n).symm q).val =
      YoungDiagram.ofFrobeniusDiag (q.val.parts.toFinset.image (· / 2)) := by
  dsimp [selfConjugatesEquivOddDistincts]; rw [YoungDiagram.ofPartition_toPartition]

/-- Frobenius arm characterization of the inverse Sylvester map. -/
theorem frobArmsFinset_selfConjugatesEquivOddDistincts_symm (n : ℕ)
    (q : {q : n.Partition // q ∈ oddDistincts n}) :
    (YoungDiagram.ofPartition ((selfConjugatesEquivOddDistincts n).symm q).val).frobArmsFinset =
      q.val.parts.toFinset.image (· / 2) := by
  rw [selfConjugatesEquivOddDistincts_symm_apply_ofPartition,
    YoungDiagram.frobArmsFinset_ofFrobeniusDiag]

/-- **Sylvester's theorem**: the number of self-conjugate partitions of `n` equals the number of
partitions of `n` into distinct odd parts. -/
theorem card_selfConjugates_eq_card_oddDistincts (n : ℕ) :
    (selfConjugates n).card = (oddDistincts n).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (selfConjugatesEquivOddDistincts n)

end Nat.Partition

/-! ### Abacus Hook-Count Formula for Self-Conjugate Young Diagrams -/

namespace YoungDiagram

private theorem le_shiftedBetaSet_neg_one_of_colLen {μ : YoungDiagram} {v : ℤ}
    (hv : v ≤ -1 - (μ.colLen 0 : ℤ)) : v ∈ μ.shiftedBetaSet (-1) := by
  rw [intBetaNumber_sub_one_eq_shiftedBetaSet]; refine ⟨(-1 - v).toNat, ?_⟩
  rw [μ.intBetaNumber_eq_neg_of_colLen_le (by omega)]; omega

private theorem mem_betaSet_iff_shiftedBetaSet_neg_one (μ : YoungDiagram) (u : ℤ) :
    (∃ h ∈ μ.betaSet, (h : ℤ) - (μ.colLen 0 : ℤ) = u) ↔
      -(μ.colLen 0 : ℤ) ≤ u ∧ u ∈ μ.shiftedBetaSet (-1) := by
  rw [intBetaNumber_sub_one_eq_shiftedBetaSet]; constructor
  · rintro ⟨h, hh, rfl⟩; obtain ⟨i, hi, rfl⟩ := mem_betaSet_iff.mp hh
    have hpos := μ.firstColHook_pos i; have hrow := μ.firstColHook_eq_rowLen_add hi
    exact ⟨by omega, ⟨i, by rw [intBetaNumber_apply]; omega⟩⟩
  · rintro ⟨hle, ⟨i, hi⟩⟩; rw [intBetaNumber_apply] at hi
    have hi_lt : i < μ.colLen 0 := by
      by_contra hge
      have h0 : μ.rowLen i = 0 := rowLen_eq_zero_iff.mpr (Nat.not_lt.mp hge); omega
    exact ⟨μ.firstColHook i, firstColHook_mem_betaSet hi_lt,
      by rw [μ.firstColHook_eq_rowLen_add hi_lt]; omega⟩

private theorem hookCount_eq_card_Icc_shiftedBetaSet (μ : YoungDiagram) {t : ℕ} (ht : 1 ≤ t)
    [DecidablePred fun u ↦ u ∈ μ.shiftedBetaSet (-1) ∧ u - (t : ℤ) ∉ μ.shiftedBetaSet (-1)] :
    μ.hookCount t =
      ((Finset.Icc (-((μ.rowLen 0 : ℤ) + (μ.colLen 0 : ℤ) + (t : ℤ)))
          ((μ.rowLen 0 : ℤ) + (μ.colLen 0 : ℤ) + (t : ℤ))).filter
        fun u ↦ u ∈ μ.shiftedBetaSet (-1) ∧ u - (t : ℤ) ∉ μ.shiftedBetaSet (-1)).card := by
  rw [hookCount_eq_card_betaSet_filter]
  refine Finset.card_bij (fun h _ ↦ (h : ℤ) - (μ.colLen 0 : ℤ)) ?_ (fun _ _ _ _ h ↦ by omega) ?_
  · intro h hh; rcases Finset.mem_filter.mp hh with ⟨hhβ, hth, hnot⟩
    have hpos := pos_of_mem_betaSet hhβ
    have hpair := (mem_betaSet_iff_shiftedBetaSet_neg_one μ ((h : ℤ) - (μ.colLen 0 : ℤ))).mp
      ⟨h, hhβ, rfl⟩
    obtain ⟨i, hi, rfl⟩ := mem_betaSet_iff.mp hhβ
    have hrow_eq := μ.firstColHook_eq_rowLen_add hi
    have hrow_le : μ.rowLen i ≤ μ.rowLen 0 := μ.rowLen_anti 0 i (Nat.zero_le i)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpair.2, fun hmem ↦ ?_⟩
    have hsub_ge : -(μ.colLen 0 : ℤ) ≤
        ((μ.firstColHook i : ℤ) - (μ.colLen 0 : ℤ)) - (t : ℤ) := by omega
    obtain ⟨h', hh'β, hh'eq⟩ := (mem_betaSet_iff_shiftedBetaSet_neg_one μ
      (((μ.firstColHook i : ℤ) - (μ.colLen 0 : ℤ)) - (t : ℤ))).mpr ⟨hsub_ge, hmem⟩
    have heq : μ.firstColHook i - t = h' := by omega
    exact hnot (heq ▸ hh'β)
  · intro u hu; rcases Finset.mem_filter.mp hu with ⟨_, hu_mem, hut_not⟩
    have hsub_ge : -(μ.colLen 0 : ℤ) ≤ u - (t : ℤ) := by
      by_contra hlt; exact hut_not (le_shiftedBetaSet_neg_one_of_colLen (by omega))
    obtain ⟨h, hhβ, rfl⟩ := (mem_betaSet_iff_shiftedBetaSet_neg_one μ u).mpr ⟨by omega, hu_mem⟩
    have hnot : h - t ∉ μ.betaSet := fun hmem ↦ hut_not
      ((mem_betaSet_iff_shiftedBetaSet_neg_one μ ((h : ℤ) - (μ.colLen 0 : ℤ) - (t : ℤ))).mp
        ⟨h - t, hmem, by omega⟩).2
    exact ⟨h, Finset.mem_filter.mpr ⟨hhβ, by omega, hnot⟩, rfl⟩

/-- **Abacus hook-count formula for self-conjugate Young diagrams**: for `μ.transpose = μ` and
`1 ≤ t`, `μ.hookCount t` equals
`2 * #{a ∈ μ.frobArmsFinset | t ≤ a ∧ a - t ∉ μ.frobArmsFinset} +`
`#{a ∈ μ.frobArmsFinset | a < t ∧ t - 1 - a ∈ μ.frobArmsFinset}`. -/
theorem hookCount_eq_of_transpose_eq {μ : YoungDiagram} (hμ : μ.transpose = μ) {t : ℕ}
    (ht : 1 ≤ t) :
    μ.hookCount t =
      2 * (μ.frobArmsFinset.filter fun a ↦ t ≤ a ∧ a - t ∉ μ.frobArmsFinset).card +
        (μ.frobArmsFinset.filter fun a ↦ a < t ∧ t - 1 - a ∈ μ.frobArmsFinset).card := by
  classical
  rw [hookCount_eq_card_Icc_shiftedBetaSet μ ht]
  set B : ℤ := (μ.rowLen 0 : ℤ) + (μ.colLen 0 : ℤ) + (t : ℤ)
  set U := (Finset.Icc (-B) B).filter
    fun u ↦ u ∈ μ.shiftedBetaSet (-1) ∧ u - (t : ℤ) ∉ μ.shiftedBetaSet (-1)
  let U₁ := U.filter fun u ↦ (t : ℤ) ≤ u
  let U₂ := U.filter fun u ↦ 0 ≤ u ∧ u < (t : ℤ)
  let U₃ := U.filter fun u ↦ u < 0
  have hsplit1 : U = U₁ ∪ (U₂ ∪ U₃) := by
    ext u
    simp only [U₁, U₂, U₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hU
      by_cases h1 : (t : ℤ) ≤ u
      · exact Or.inl ⟨hU, h1⟩
      · by_cases h2 : 0 ≤ u
        · exact Or.inr (Or.inl ⟨hU, h2, lt_of_not_ge h1⟩)
        · exact Or.inr (Or.inr ⟨hU, lt_of_not_ge h2⟩)
    · rintro (⟨hU, _⟩ | ⟨hU, _⟩ | ⟨hU, _⟩) <;> exact hU
  have hdisj1 : Disjoint U₁ (U₂ ∪ U₃) := Finset.disjoint_left.mpr fun u h1 h23 ↦ by
    simp only [U₁, U₂, U₃, Finset.mem_union, Finset.mem_filter] at h1 h23; omega
  have hdisj2 : Disjoint U₂ U₃ := Finset.disjoint_left.mpr fun u h2 h3 ↦ by
    simp only [U₂, U₃, Finset.mem_filter] at h2 h3; omega
  have hB_bound : ∀ a ∈ μ.frobArmsFinset, (a : ℤ) ≤ B := fun a ha ↦ by
    obtain ⟨i, rfl⟩ := mem_frobArmsFinset_iff.mp ha
    have hrow := μ.frobArm_add_succ i; have hle := μ.rowLen_anti 0 i.val (Nat.zero_le _)
    dsimp only [B]; omega
  have hU₁ :
      U₁.card = (μ.frobArmsFinset.filter fun a ↦ t ≤ a ∧ a - t ∉ μ.frobArmsFinset).card := by
    refine Finset.card_bij (fun u _ ↦ u.toNat) (fun u hu ↦ ?_)
      (fun u₁ hu₁ u₂ hu₂ _ ↦ by simp only [U₁, Finset.mem_filter] at hu₁ hu₂; omega) fun a ha ↦ ?_
    · simp only [U₁, U, Finset.mem_filter] at hu
      rcases hu with ⟨⟨_, hu_mem, hut_not⟩, htu⟩
      have hcast : ((u.toNat : ℕ) : ℤ) = u := Int.toNat_of_nonneg (by omega)
      refine Finset.mem_filter.mpr ⟨(natCast_mem_shiftedBetaSet_neg_one_iff μ _).mp
        (hcast ▸ hu_mem), by omega, fun hmem ↦ hut_not ?_⟩
      have h2 : ((u.toNat - t : ℕ) : ℤ) = u - (t : ℤ) := by omega
      exact h2 ▸ (natCast_mem_shiftedBetaSet_neg_one_iff μ (u.toNat - t)).mpr hmem
    · rcases Finset.mem_filter.mp ha with ⟨haS, hta, hnot⟩
      have haB := hB_bound a haS
      have hnot_sb : (a : ℤ) - (t : ℤ) ∉ μ.shiftedBetaSet (-1) := by
        rw [show (a : ℤ) - (t : ℤ) = ((a - t : ℕ) : ℤ) by omega,
          natCast_mem_shiftedBetaSet_neg_one_iff]; exact hnot
      exact ⟨(a : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by omega, haB⟩, (natCast_mem_shiftedBetaSet_neg_one_iff μ a).mpr haS, hnot_sb⟩,
        by omega⟩, by simp⟩
  have hU₂ :
      U₂.card = (μ.frobArmsFinset.filter fun a ↦ a < t ∧ t - 1 - a ∈ μ.frobArmsFinset).card := by
    refine Finset.card_bij (fun u _ ↦ u.toNat) (fun u hu ↦ ?_)
      (fun u₁ hu₁ u₂ hu₂ _ ↦ by simp only [U₂, Finset.mem_filter] at hu₁ hu₂; omega) fun a ha ↦ ?_
    · simp only [U₂, U, Finset.mem_filter] at hu
      rcases hu with ⟨⟨_, hu_mem, hut_not⟩, hu_nn, hut⟩
      have hcast : ((u.toNat : ℕ) : ℤ) = u := Int.toNat_of_nonneg hu_nn
      have hneg : u - (t : ℤ) = -1 - ((t - 1 - u.toNat : ℕ) : ℤ) := by omega
      rw [hneg, neg_one_sub_natCast_mem_shiftedBetaSet_iff hμ, not_not] at hut_not
      exact Finset.mem_filter.mpr ⟨(natCast_mem_shiftedBetaSet_neg_one_iff μ _).mp
        (hcast ▸ hu_mem), by omega, hut_not⟩
    · rcases Finset.mem_filter.mp ha with ⟨haS, hat, hmem_sub⟩
      have haB := hB_bound a haS
      have hnot_sb : (a : ℤ) - (t : ℤ) ∉ μ.shiftedBetaSet (-1) := by
        rw [show (a : ℤ) - (t : ℤ) = -1 - ((t - 1 - a : ℕ) : ℤ) by omega,
          neg_one_sub_natCast_mem_shiftedBetaSet_iff hμ, not_not]; exact hmem_sub
      exact ⟨(a : ℤ), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by omega, haB⟩, (natCast_mem_shiftedBetaSet_neg_one_iff μ a).mpr haS, hnot_sb⟩,
        ⟨by omega, by omega⟩⟩, by simp⟩
  have hU₃ :
      U₃.card = (μ.frobArmsFinset.filter fun a ↦ t ≤ a ∧ a - t ∉ μ.frobArmsFinset).card := by
    refine Finset.card_bij (fun u _ ↦ (-1 - u).toNat + t) (fun u hu ↦ ?_)
      (fun u₁ hu₁ u₂ hu₂ _ ↦ by simp only [U₃, Finset.mem_filter] at hu₁ hu₂; omega) fun a ha ↦ ?_
    · simp only [U₃, U, Finset.mem_filter] at hu
      rcases hu with ⟨⟨_, hu_mem, hut_not⟩, hu_neg⟩
      let b : ℕ := (-1 - u).toNat
      have hb_cast : -1 - (b : ℤ) = u := by dsimp [b]; omega
      have hb_not : b ∉ μ.frobArmsFinset :=
        (neg_one_sub_natCast_mem_shiftedBetaSet_iff hμ b).mp (hb_cast.symm ▸ hu_mem)
      rw [show u - (t : ℤ) = -1 - ((b + t : ℕ) : ℤ) by dsimp [b]; omega,
        neg_one_sub_natCast_mem_shiftedBetaSet_iff hμ, not_not] at hut_not
      exact Finset.mem_filter.mpr ⟨hut_not, by omega, by simpa [b] using hb_not⟩
    · rcases Finset.mem_filter.mp ha with ⟨haS, hta, hnot⟩
      have haB := hB_bound a haS
      let u : ℤ := -1 - ((a - t : ℕ) : ℤ)
      have hu_mem : u ∈ μ.shiftedBetaSet (-1) :=
        (neg_one_sub_natCast_mem_shiftedBetaSet_iff hμ (a - t)).mpr hnot
      have hut_not : u - (t : ℤ) ∉ μ.shiftedBetaSet (-1) := by
        rw [show u - (t : ℤ) = -1 - (a : ℤ) by dsimp [u]; omega,
          neg_one_sub_natCast_mem_shiftedBetaSet_iff hμ, not_not]; exact haS
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩, hu_mem, hut_not⟩, by dsimp [u]; omega⟩,
        by dsimp [u]; omega⟩
  rw [hsplit1, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
    hU₁, hU₂, hU₃]
  ring

end YoungDiagram

/-! ### Generating Series and the Amdeberhan--Andrews--Ono--Singh Rational Formula -/

namespace Nat.Partition

/-- The generating series `∑ n ≥ 0, |selfConjugates n| * X ^ n` in `R⟦X⟧`. -/
@[expose] noncomputable def selfConjugateSeries (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((selfConjugates n).card : R)

theorem selfConjugateSeries_def (R : Type*) [Semiring R] :
    selfConjugateSeries R = PowerSeries.mk fun n ↦ ((selfConjugates n).card : R) := rfl

@[simp, grind =]
theorem coeff_selfConjugateSeries (R : Type*) [Semiring R] (n : ℕ) :
    PowerSeries.coeff n (selfConjugateSeries R) = ((selfConjugates n).card : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_selfConjugateSeries (R : Type*) [Semiring R] :
    PowerSeries.constantCoeff (selfConjugateSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_selfConjugateSeries]
  have h0 : selfConjugates 0 = {default} := by
    ext p; simp [Subsingleton.elim p default, Partition.ext_iff]
  rw [h0, Finset.card_singleton, Nat.cast_one]

@[simp]
theorem map_selfConjugateSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    PowerSeries.map f (selfConjugateSeries R) = selfConjugateSeries S := by
  ext n
  rw [PowerSeries.coeff_map, coeff_selfConjugateSeries, coeff_selfConjugateSeries, map_natCast]

/-- Equality of formal power series `selfConjugateSeries R = oddDistinctsSeries R` over any
semiring `R`. -/
theorem selfConjugateSeries_eq_oddDistinctsSeries (R : Type*) [Semiring R] :
    selfConjugateSeries R = oddDistinctsSeries R := by
  ext n
  rw [coeff_selfConjugateSeries, coeff_oddDistinctsSeries,
    card_selfConjugates_eq_card_oddDistincts]

/-- Total multiplicity of `t`-hooks across all self-conjugate partitions of `n`:
`a*_t(n) = ∑ p ∈ selfConjugates n, p.hookCount t`. -/
@[expose] def selfConjugateHookCount (t n : ℕ) : ℕ := ∑ p ∈ selfConjugates n, p.hookCount t

theorem selfConjugateHookCount_def (t n : ℕ) :
    selfConjugateHookCount t n = ∑ p ∈ selfConjugates n, p.hookCount t := rfl

@[simp, grind =]
theorem selfConjugateHookCount_zero (n : ℕ) : selfConjugateHookCount 0 n = 0 := by
  simp [selfConjugateHookCount_def]

@[simp, grind =]
theorem selfConjugateHookCount_of_zero (t : ℕ) : selfConjugateHookCount t 0 = 0 := by
  simp [selfConjugateHookCount_def]

/-- The formal generating series `A*_t(X) = ∑ n ≥ 0, selfConjugateHookCount t n * X ^ n` in
`R⟦X⟧`. -/
@[expose] noncomputable def selfConjugateHookSeries (R : Type*) [Semiring R] (t : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (selfConjugateHookCount t n : R)

theorem selfConjugateHookSeries_def (R : Type*) [Semiring R] (t : ℕ) :
    selfConjugateHookSeries R t = PowerSeries.mk fun n ↦ (selfConjugateHookCount t n : R) := rfl

@[simp, grind =]
theorem coeff_selfConjugateHookSeries (R : Type*) [Semiring R] (t n : ℕ) :
    PowerSeries.coeff n (selfConjugateHookSeries R t) = (selfConjugateHookCount t n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_selfConjugateHookSeries (R : Type*) [Semiring R] (t : ℕ) :
    PowerSeries.constantCoeff (selfConjugateHookSeries R t) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_selfConjugateHookSeries,
    selfConjugateHookCount_of_zero, Nat.cast_zero]

@[simp]
theorem map_selfConjugateHookSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (t : ℕ) :
    PowerSeries.map f (selfConjugateHookSeries R t) = selfConjugateHookSeries S t := by
  ext n; rw [PowerSeries.coeff_map, coeff_selfConjugateHookSeries, coeff_selfConjugateHookSeries,
    map_natCast]

@[simp]
theorem selfConjugateHookSeries_zero (R : Type*) [Semiring R] :
    selfConjugateHookSeries R 0 = 0 := by
  ext n; simp

/-! #### Private Finite-Cutoff Polynomial Infrastructure for Rational Generating Series -/

private def oddWeight (S : Finset ℕ) : ℕ := ∑ a ∈ S, (2 * a + 1)

private noncomputable def subsetSeries (R : Type*) [Semiring R] (U : Finset ℕ) : R⟦X⟧ :=
  ∑ S ∈ U.powerset, (PowerSeries.X : R⟦X⟧) ^ oddWeight S

private def hookFrob (t : ℕ) (S : Finset ℕ) : ℕ :=
  2 * (S.filter fun a ↦ t ≤ a ∧ a - t ∉ S).card +
    (S.filter fun a ↦ a < t ∧ t - 1 - a ∈ S).card

private noncomputable def partASum (R : Type*) [Semiring R] (t N : ℕ) : R⟦X⟧ :=
  ∑ S ∈ (Finset.range N).powerset,
    ((S.filter fun a ↦ t ≤ a ∧ a - t ∉ S).card : R) • (PowerSeries.X : R⟦X⟧) ^ oddWeight S

private noncomputable def partBSum (R : Type*) [Semiring R] (t N : ℕ) : R⟦X⟧ :=
  ∑ S ∈ (Finset.range N).powerset,
    ((S.filter fun a ↦ a < t ∧ t - 1 - a ∈ S).card : R) • (PowerSeries.X : R⟦X⟧) ^ oddWeight S

private noncomputable def hookSubsetSum (R : Type*) [Semiring R] (t N : ℕ) : R⟦X⟧ :=
  ∑ S ∈ (Finset.range N).powerset, (hookFrob t S : R) • (PowerSeries.X : R⟦X⟧) ^ oddWeight S

private theorem erase_comm_finset (U : Finset ℕ) (a b : ℕ) :
    (U.erase a).erase b = (U.erase b).erase a := by ext x; simp only [Finset.mem_erase]; tauto

private theorem mem_range_of_mem_of_oddWeight_le {S : Finset ℕ} {m N : ℕ}
    (hm : oddWeight S = m) (hN : m ≤ N) : S ⊆ Finset.range N := by
  intro a ha; rw [Finset.mem_range]
  have hle : 2 * a + 1 ≤ ∑ x ∈ S, (2 * x + 1) :=
    Finset.single_le_sum (f := fun x ↦ 2 * x + 1) (fun _ _ ↦ Nat.zero_le _) ha
  change ∑ x ∈ S, (2 * x + 1) = m at hm; omega

private theorem hookSubsetSum_eq (R : Type*) [CommRing R] (t N : ℕ) :
    hookSubsetSum R t N = 2 * partASum R t N + partBSum R t N := by
  simp only [hookSubsetSum, hookFrob, partASum, partBSum, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, add_smul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_ofNat]; ring

private theorem oddWeight_insert {k : ℕ} {T : Finset ℕ} (hk : k ∉ T) :
    oddWeight (insert k T) = (2 * k + 1) + oddWeight T := by simp [oddWeight, Finset.sum_insert hk]

private theorem sum_powerset_filter_mem_eq (R : Type*) [CommRing R] {U : Finset ℕ} {k : ℕ}
    (hk : k ∈ U) (P : Finset ℕ → Prop) [DecidablePred P]
    (hP : ∀ S ⊆ U, k ∈ S → (P S ↔ P (S.erase k))) :
    ∑ S ∈ U.powerset.filter (fun S ↦ k ∈ S ∧ P S), (PowerSeries.X : R⟦X⟧) ^ oddWeight S =
      (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1) *
        ∑ T ∈ (U.erase k).powerset.filter P, (PowerSeries.X : R⟦X⟧) ^ oddWeight T := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun S _ ↦ S.erase k) ?_ ?_ ?_ ?_
  · intro S hS; rcases Finset.mem_filter.mp hS with ⟨hSU, hkS, hPS⟩
    have hU := Finset.mem_powerset.mp hSU
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.erase_subset_erase k hU),
      (hP S hU hkS).mp hPS⟩
  · intro S₁ h₁ S₂ h₂ heq
    rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2.1,
      ← Finset.insert_erase (Finset.mem_filter.mp h₂).2.1, heq]
  · intro T hT; rcases Finset.mem_filter.mp hT with ⟨hTU, hPT⟩
    have hU := Finset.mem_powerset.mp hTU
    have hkT : k ∉ T := fun h ↦ Finset.notMem_erase k U (hU h)
    have hinsU : insert k T ⊆ U := Finset.insert_subset hk (hU.trans (Finset.erase_subset _ _))
    exact ⟨insert k T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hinsU,
      Finset.mem_insert_self _ _, (hP (insert k T) hinsU (Finset.mem_insert_self _ _)).mpr
        (by rwa [Finset.erase_insert hkT])⟩, Finset.erase_insert hkT⟩
  · intro S hS; have hkS := (Finset.mem_filter.mp hS).2.1
    conv_lhs => rw [← Finset.insert_erase hkS]
    rw [oddWeight_insert (Finset.notMem_erase k S), pow_add]

private theorem subsetSeries_eq_one_add_mul_erase (R : Type*) [CommRing R] {U : Finset ℕ}
    {k : ℕ} (hk : k ∈ U) :
    subsetSeries R U = (1 + (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1)) * subsetSeries R (U.erase k) := by
  let P₀ := U.powerset.filter fun S ↦ k ∉ S
  let P₁ := U.powerset.filter fun S ↦ k ∈ S ∧ True
  have hsplit : U.powerset = P₀ ∪ P₁ := by
    ext S; simp only [P₀, P₁, Finset.mem_union, Finset.mem_filter, and_true]; tauto
  have hdisj : Disjoint P₀ P₁ := Finset.disjoint_left.mpr fun S h0 h1 ↦
    (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2.1
  have hP₀ : P₀ = (U.erase k).powerset := by
    ext S; simp only [P₀, Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  have h1 := sum_powerset_filter_mem_eq R hk (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl)
  simp only [Finset.filter_true] at h1
  rw [subsetSeries, hsplit, Finset.sum_union hdisj, hP₀, ← subsetSeries, h1, ← subsetSeries,
    add_mul, one_mul]

private theorem sum_filter_mem_notMem_eq (R : Type*) [CommRing R] {U : Finset ℕ}
    {a b : ℕ} (ha : a ∈ U) (hab : a ≠ b) :
    ∑ S ∈ U.powerset.filter (fun S ↦ a ∈ S ∧ b ∉ S), (PowerSeries.X : R⟦X⟧) ^ oddWeight S =
      (PowerSeries.X : R⟦X⟧) ^ (2 * a + 1) * subsetSeries R ((U.erase a).erase b) := by
  have h1 := sum_powerset_filter_mem_eq R ha (fun S ↦ b ∉ S)
    (fun S _ _ ↦ by simp [Finset.mem_erase, hab.symm])
  have hfilt : (U.erase a).powerset.filter (fun S ↦ b ∉ S) = ((U.erase a).erase b).powerset := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  rw [h1, hfilt, subsetSeries]

private theorem sum_filter_mem_mem_eq_of_ne (R : Type*) [CommRing R] {U : Finset ℕ}
    {a b : ℕ} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    ∑ S ∈ U.powerset.filter (fun S ↦ a ∈ S ∧ b ∈ S), (PowerSeries.X : R⟦X⟧) ^ oddWeight S =
      (PowerSeries.X : R⟦X⟧) ^ ((2 * a + 1) + (2 * b + 1)) *
        subsetSeries R ((U.erase a).erase b) := by
  have h1 := sum_powerset_filter_mem_eq R ha (fun S ↦ b ∈ S)
    (fun S _ _ ↦ by simp [Finset.mem_erase, hab.symm])
  have h2 := sum_powerset_filter_mem_eq R (U := U.erase a) (k := b)
    (Finset.mem_erase.mpr ⟨hab.symm, hb⟩) (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl)
  simp only [and_true, Finset.filter_true] at h2
  rw [h1, h2, ← subsetSeries, ← mul_assoc, ← pow_add]

private theorem sum_filter_mem_self_eq (R : Type*) [CommRing R] {U : Finset ℕ}
    {m : ℕ} (hm : m ∈ U) :
    ∑ S ∈ U.powerset.filter (fun S ↦ m ∈ S ∧ m ∈ S), (PowerSeries.X : R⟦X⟧) ^ oddWeight S =
      (PowerSeries.X : R⟦X⟧) ^ (2 * m + 1) * subsetSeries R (U.erase m) := by
  have h1 :
      U.powerset.filter (fun S ↦ m ∈ S ∧ m ∈ S) = U.powerset.filter (fun S ↦ m ∈ S ∧ True) := by
    ext S; simp
  have h2 := sum_powerset_filter_mem_eq R hm (fun _ ↦ True) (fun _ _ _ ↦ Iff.rfl)
  simp only [Finset.filter_true] at h2; rw [h1, h2, ← subsetSeries]

private theorem sum_range_powerset_card_filter (R : Type*) [CommRing R] (N : ℕ)
    (P : Finset ℕ → ℕ → Prop) [∀ S, DecidablePred (P S)] (I : Finset ℕ)
    (hI_iff : ∀ S ∈ (Finset.range N).powerset, ∀ a, (a ∈ S ∧ P S a) ↔ (a ∈ I ∧ a ∈ S ∧ P S a)) :
    ∑ S ∈ (Finset.range N).powerset,
      ((S.filter fun a ↦ P S a).card : R) • (PowerSeries.X : R⟦X⟧) ^ oddWeight S =
      ∑ a ∈ I, ∑ S ∈ (Finset.range N).powerset.filter (fun S ↦ a ∈ S ∧ P S a),
        (PowerSeries.X : R⟦X⟧) ^ oddWeight S := by
  have h1 : ∀ S ∈ (Finset.range N).powerset,
      ((S.filter fun a ↦ P S a).card : R) • (PowerSeries.X : R⟦X⟧) ^ oddWeight S =
        ∑ a ∈ I, if a ∈ S ∧ P S a then (PowerSeries.X : R⟦X⟧) ^ oddWeight S else 0 := by
    intro S hS
    have hcard : (S.filter fun a ↦ P S a).card = (I.filter fun a ↦ a ∈ S ∧ P S a).card := by
      congr 1; ext a; simp only [Finset.mem_filter]; exact hI_iff S hS a
    rw [hcard, Finset.card_filter, Nat.cast_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.sum_filter]

private theorem partASum_mul_identity (R : Type*) [CommRing R] {t N : ℕ} (ht : 1 ≤ t) (hN : t ≤ N) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * partASum R t N =
      (PowerSeries.X : R⟦X⟧) ^ (2 * t) *
        (∑ k ∈ Finset.Ico (N - t) N, subsetSeries R ((Finset.range N).erase k) -
          ∑ k ∈ Finset.range t, subsetSeries R ((Finset.range N).erase k)) := by
  have hswap : partASum R t N =
      ∑ b ∈ Finset.range (N - t),
        ∑ S ∈ (Finset.range N).powerset.filter (fun S ↦ b + t ∈ S ∧ b ∉ S),
          (PowerSeries.X : R⟦X⟧) ^ oddWeight S := by
    have hcard := sum_range_powerset_card_filter R N (fun S a ↦ t ≤ a ∧ a - t ∉ S)
      ((Finset.range N).filter (t ≤ ·)) (fun S hS a ↦ by
        rcases Finset.mem_powerset.mp hS with hSU
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨haS, hta, hnot⟩ ↦ ⟨⟨Finset.mem_range.mp (hSU haS), hta⟩, haS, hta, hnot⟩,
          fun ⟨_, haS, hta, hnot⟩ ↦ ⟨haS, hta, hnot⟩⟩)
    rw [partASum, hcard]
    refine Finset.sum_bij (fun a _ ↦ a - t)
      (fun a ha ↦ by simp only [Finset.mem_filter, Finset.mem_range] at ha
                     exact Finset.mem_range.mpr (by omega))
      (fun _ h₁ _ h₂ _ ↦ by simp only [Finset.mem_filter, Finset.mem_range] at h₁ h₂; omega)
      (fun b hb ↦ by rw [Finset.mem_range] at hb; exact ⟨b + t, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩)
      fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        simp_rw [Nat.sub_add_cancel ha.2]
        congr 1; ext S; simp only [Finset.mem_filter, ha.2, true_and]
  rw [hswap, Finset.mul_sum]
  have hterm : ∀ b ∈ Finset.range (N - t),
      (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) *
        ∑ S ∈ (Finset.range N).powerset.filter (fun S ↦ b + t ∈ S ∧ b ∉ S),
          (PowerSeries.X : R⟦X⟧) ^ oddWeight S =
      (PowerSeries.X : R⟦X⟧) ^ (2 * t) *
        (subsetSeries R ((Finset.range N).erase (b + t)) -
          subsetSeries R ((Finset.range N).erase b)) := by
    intro b hb; rw [Finset.mem_range] at hb
    have hbt_mem : b + t ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hb_mem : b ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hne : b + t ≠ b := by omega
    rw [sum_filter_mem_notMem_eq R hbt_mem hne,
      subsetSeries_eq_one_add_mul_erase R (U := (Finset.range N).erase (b + t))
        (Finset.mem_erase.mpr ⟨hne.symm, hb_mem⟩),
      subsetSeries_eq_one_add_mul_erase R (U := (Finset.range N).erase b)
        (Finset.mem_erase.mpr ⟨hne, hbt_mem⟩),
      erase_comm_finset (Finset.range N) b (b + t),
      show (PowerSeries.X : R⟦X⟧) ^ (2 * (b + t) + 1) =
        (PowerSeries.X : R⟦X⟧) ^ (2 * b + 1) * (PowerSeries.X : R⟦X⟧) ^ (2 * t) by
          rw [← pow_add]; congr 1; omega]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  have hshift :
      ∑ b ∈ Finset.range (N - t), subsetSeries R ((Finset.range N).erase (b + t)) =
        ∑ k ∈ Finset.Ico t N, subsetSeries R ((Finset.range N).erase k) :=
    Finset.sum_bij (fun b _ ↦ b + t)
      (fun b hb ↦ by rw [Finset.mem_range] at hb; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk; exact ⟨k - t, Finset.mem_range.mpr (by omega),
        by omega⟩)
      fun _ _ ↦ rfl
  have hsplit1 :
      ∑ k ∈ Finset.range t, subsetSeries R ((Finset.range N).erase k) +
        ∑ k ∈ Finset.Ico t N, subsetSeries R ((Finset.range N).erase k) =
      ∑ k ∈ Finset.range N, subsetSeries R ((Finset.range N).erase k) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_consecutive _ (Nat.zero_le t) hN,
      Nat.Ico_zero_eq_range]
  have hsplit2 :
      ∑ k ∈ Finset.range (N - t), subsetSeries R ((Finset.range N).erase k) +
        ∑ k ∈ Finset.Ico (N - t) N, subsetSeries R ((Finset.range N).erase k) =
      ∑ k ∈ Finset.range N, subsetSeries R ((Finset.range N).erase k) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_Ico_consecutive _ (Nat.zero_le (N - t))
      (Nat.sub_le N t), Nat.Ico_zero_eq_range]
  rw [hshift]
  have htot := hsplit1.trans hsplit2.symm
  exact eq_sub_of_add_eq (by
    calc
      ∑ k ∈ Finset.Ico t N, subsetSeries R ((Finset.range N).erase k) -
          ∑ k ∈ Finset.range (N - t), subsetSeries R ((Finset.range N).erase k) +
          ∑ k ∈ Finset.range t, subsetSeries R ((Finset.range N).erase k)
        = (∑ k ∈ Finset.range t, subsetSeries R ((Finset.range N).erase k) +
            ∑ k ∈ Finset.Ico t N, subsetSeries R ((Finset.range N).erase k)) -
            ∑ k ∈ Finset.range (N - t), subsetSeries R ((Finset.range N).erase k) := by abel
      _ = (∑ k ∈ Finset.range (N - t), subsetSeries R ((Finset.range N).erase k) +
            ∑ k ∈ Finset.Ico (N - t) N, subsetSeries R ((Finset.range N).erase k)) -
            ∑ k ∈ Finset.range (N - t), subsetSeries R ((Finset.range N).erase k) := by rw [htot]
      _ = ∑ k ∈ Finset.Ico (N - t) N, subsetSeries R ((Finset.range N).erase k) := by abel)

private theorem pair_erase_identity (R : Type*) [CommRing R] {U : Finset ℕ} {t a b : ℕ}
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) (hsum : (2 * a + 1) + (2 * b + 1) = 2 * t) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) *
      ((PowerSeries.X : R⟦X⟧) ^ ((2 * a + 1) + (2 * b + 1)) *
        subsetSeries R ((U.erase a).erase b)) =
      (PowerSeries.X : R⟦X⟧) ^ (2 * t) *
        (subsetSeries R (U.erase a) + subsetSeries R (U.erase b) - subsetSeries R U) := by
  have hP := subsetSeries_eq_one_add_mul_erase R ha
  have hPa := subsetSeries_eq_one_add_mul_erase R (U := U.erase a) (k := b)
    (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)
  have hPb := subsetSeries_eq_one_add_mul_erase R (U := U.erase b) (k := a)
    (Finset.mem_erase.mpr ⟨hab, ha⟩)
  rw [erase_comm_finset U b a] at hPb
  rw [hP, hPa, hPb, hsum]
  have hpow : (PowerSeries.X : R⟦X⟧) ^ (2 * a + 1) * (PowerSeries.X : R⟦X⟧) ^ (2 * b + 1) =
      (PowerSeries.X : R⟦X⟧) ^ (2 * t) := by rw [← pow_add, hsum]
  calc
    (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) *
        ((PowerSeries.X : R⟦X⟧) ^ (2 * t) * subsetSeries R ((U.erase a).erase b))
      = (PowerSeries.X : R⟦X⟧) ^ (2 * t) *
          ((1 - (PowerSeries.X : R⟦X⟧) ^ (2 * a + 1) * (PowerSeries.X : R⟦X⟧) ^ (2 * b + 1)) *
            subsetSeries R ((U.erase a).erase b)) := by rw [hpow]; ring
    _ = _ := by ring

private theorem partBSum_eq_sum_range (R : Type*) [CommRing R] {t N : ℕ} :
    partBSum R t N =
      ∑ a ∈ Finset.range t,
        ∑ S ∈ (Finset.range N).powerset.filter (fun S ↦ a ∈ S ∧ t - 1 - a ∈ S),
          (PowerSeries.X : R⟦X⟧) ^ oddWeight S := by
  have hcard := sum_range_powerset_card_filter R N (fun S a ↦ a < t ∧ t - 1 - a ∈ S)
    (Finset.range t) (fun S _ a ↦ by
      simp only [Finset.mem_range]
      exact ⟨fun ⟨haS, hat, hmem⟩ ↦ ⟨hat, haS, hat, hmem⟩,
        fun ⟨_, haS, hat, hmem⟩ ↦ ⟨haS, hat, hmem⟩⟩)
  rw [partBSum, hcard]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [Finset.mem_range] at ha; congr 1; ext S; simp [ha]

private theorem partBSum_pair_term (R : Type*) [CommRing R] {t N a : ℕ} (hN : t ≤ N)
    (ha : a < t) (hne : a ≠ t - 1 - a) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) *
      ∑ S ∈ (Finset.range N).powerset.filter (fun S ↦ a ∈ S ∧ t - 1 - a ∈ S),
        (PowerSeries.X : R⟦X⟧) ^ oddWeight S =
      (PowerSeries.X : R⟦X⟧) ^ (2 * t) *
        (subsetSeries R ((Finset.range N).erase a) +
          subsetSeries R ((Finset.range N).erase (t - 1 - a)) -
          subsetSeries R (Finset.range N)) := by
  have ha_mem : a ∈ Finset.range N := Finset.mem_range.mpr (ha.trans_le hN)
  have hb_mem : t - 1 - a ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  rw [sum_filter_mem_mem_eq_of_ne R ha_mem hb_mem hne]
  exact pair_erase_identity R ha_mem hb_mem hne (by omega)

private theorem partBSum_even_identity (R : Type*) [CommRing R] {t N : ℕ} (hN : t ≤ N)
    (heven : Even t) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * partBSum R t N =
      (PowerSeries.X : R⟦X⟧) ^ (2 * t) *
        (2 * ∑ k ∈ Finset.range t, subsetSeries R ((Finset.range N).erase k) -
          (t : R) • subsetSeries R (Finset.range N)) := by
  rw [partBSum_eq_sum_range, Finset.mul_sum]
  have hterm : ∀ a ∈ Finset.range t,
      (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) *
        ∑ S ∈ (Finset.range N).powerset.filter (fun S ↦ a ∈ S ∧ t - 1 - a ∈ S),
          (PowerSeries.X : R⟦X⟧) ^ oddWeight S =
      (PowerSeries.X : R⟦X⟧) ^ (2 * t) *
        (subsetSeries R ((Finset.range N).erase a) +
          subsetSeries R ((Finset.range N).erase (t - 1 - a)) -
          subsetSeries R (Finset.range N)) := fun a ha ↦ by
    have ha' := Finset.mem_range.mp ha
    rcases heven with ⟨m, rfl⟩
    exact partBSum_pair_term R hN ha' (by omega)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    Finset.sum_range_reflect (fun k ↦ subsetSeries R ((Finset.range N).erase k)) t,
    Nat.cast_smul_eq_nsmul R t]
  congr 1; simp only [nsmul_eq_mul]; ring

private theorem partBSum_odd_identity (R : Type*) [CommRing R] {t N : ℕ} (hN : t ≤ N)
    (hodd : Odd t) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * partBSum R t N =
      (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * (PowerSeries.X : R⟦X⟧) ^ t *
          subsetSeries R ((Finset.range N).erase ((t - 1) / 2)) +
        (PowerSeries.X : R⟦X⟧) ^ (2 * t) *
          (2 * ∑ k ∈ Finset.range t, subsetSeries R ((Finset.range N).erase k) -
            2 * subsetSeries R ((Finset.range N).erase ((t - 1) / 2)) -
            ((t - 1 : ℕ) : R) • subsetSeries R (Finset.range N)) := by
  have ht : 1 ≤ t := hodd.pos
  let m := (t - 1) / 2
  have hm_eq : 2 * m + 1 = t := by rcases hodd with ⟨k, rfl⟩; dsimp [m]; omega
  have hm_lt : m < t := by omega
  rw [partBSum_eq_sum_range, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hm_lt), mul_add]
  have hm_term :
      (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) *
        ∑ S ∈ (Finset.range N).powerset.filter (fun S ↦ m ∈ S ∧ t - 1 - m ∈ S),
          (PowerSeries.X : R⟦X⟧) ^ oddWeight S =
      (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * (PowerSeries.X : R⟦X⟧) ^ t *
        subsetSeries R ((Finset.range N).erase m) := by
    rw [show t - 1 - m = m by omega,
      sum_filter_mem_self_eq R (Finset.mem_range.mpr (hm_lt.trans_le hN)), hm_eq, mul_assoc]
  have hrest_term : ∀ a ∈ (Finset.range t).erase m,
      (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) *
        ∑ S ∈ (Finset.range N).powerset.filter (fun S ↦ a ∈ S ∧ t - 1 - a ∈ S),
          (PowerSeries.X : R⟦X⟧) ^ oddWeight S =
      (PowerSeries.X : R⟦X⟧) ^ (2 * t) *
        (subsetSeries R ((Finset.range N).erase a) +
          subsetSeries R ((Finset.range N).erase (t - 1 - a)) -
          subsetSeries R (Finset.range N)) := fun a ha ↦
    partBSum_pair_term R hN (Finset.mem_range.mp (Finset.mem_erase.mp ha).2)
      (by have := (Finset.mem_erase.mp ha).1; omega)
  have hreflect :
      ∑ a ∈ (Finset.range t).erase m, subsetSeries R ((Finset.range N).erase (t - 1 - a)) =
        ∑ k ∈ (Finset.range t).erase m, subsetSeries R ((Finset.range N).erase k) := by
    refine Finset.sum_bij (fun a _ ↦ t - 1 - a) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro a ha; have ha' := Finset.mem_erase.mp ha; have := Finset.mem_range.mp ha'.2
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    · intro a₁ h₁ a₂ h₂ heq
      have := Finset.mem_range.mp (Finset.mem_erase.mp h₁).2
      have := Finset.mem_range.mp (Finset.mem_erase.mp h₂).2; omega
    · intro k hk; have hk' := Finset.mem_erase.mp hk; have := Finset.mem_range.mp hk'.2
      exact ⟨t - 1 - k, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩
  rw [hm_term, Finset.mul_sum, Finset.sum_congr rfl hrest_term, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_range.mpr hm_lt), Finset.card_range, hreflect,
    Finset.sum_erase_eq_sub (Finset.mem_range.mpr hm_lt), Nat.cast_smul_eq_nsmul R (t - 1),
    nsmul_eq_mul]
  congr 1; ring

private theorem coeff_eq_of_coeff_le {R : Type*} [Semiring R] {n : ℕ} {f g : R⟦X⟧}
    (h : ∀ m ≤ n, PowerSeries.coeff m f = PowerSeries.coeff m g) (p : R⟦X⟧) :
    PowerSeries.coeff n (p * f) = PowerSeries.coeff n (p * g) := by
  simp only [PowerSeries.coeff_mul]
  exact Finset.sum_congr rfl fun x hx ↦ by
    have := Finset.mem_antidiagonal.mp hx; rw [h x.2 (by omega)]

private theorem coeff_subsetSeries_erase_eq {R : Type*} [CommRing R] {n N k : ℕ}
    (hk_ge : n ≤ k) (hk_lt : k < N) :
    ∀ m ≤ n, PowerSeries.coeff m (subsetSeries R ((Finset.range N).erase k)) =
      PowerSeries.coeff m (subsetSeries R (Finset.range N)) := by
  intro m hm
  have hdiff : subsetSeries R (Finset.range N) =
      subsetSeries R ((Finset.range N).erase k) +
        (PowerSeries.X : R⟦X⟧) ^ (2 * k + 1) * subsetSeries R ((Finset.range N).erase k) := by
    rw [subsetSeries_eq_one_add_mul_erase R (Finset.mem_range.mpr hk_lt), add_mul, one_mul]
  rw [hdiff, map_add, PowerSeries.coeff_X_pow_mul']
  simp [show ¬ (2 * k + 1 ≤ m) by omega]

private def finsetWeightEquivSelfConjugate (m N : ℕ) (hN : m ≤ N) :
    {S : Finset ℕ // S ∈ (Finset.range N).powerset.filter (fun S ↦ oddWeight S = m)} ≃
      {p : m.Partition // p ∈ selfConjugates m} where
  toFun S :=
    have hcard : (YoungDiagram.ofFrobeniusDiag S.val).card = m := by
      rw [YoungDiagram.card_ofFrobeniusDiag]; exact (Finset.mem_filter.mp S.property).2
    ⟨(YoungDiagram.ofFrobeniusDiag S.val).toPartition hcard, by
      rw [mem_selfConjugates, conjugate_eq_self_iff, YoungDiagram.ofPartition_toPartition]
      exact YoungDiagram.transpose_ofFrobeniusDiag S.val⟩
  invFun p :=
    ⟨(YoungDiagram.ofPartition p.val).frobArmsFinset,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (mem_range_of_mem_of_oddWeight_le
            (sum_frobArmsFinset_eq_of_mem_selfConjugates p.property) hN),
        sum_frobArmsFinset_eq_of_mem_selfConjugates p.property⟩⟩
  left_inv S := by
    ext a; simp [YoungDiagram.ofPartition_toPartition, YoungDiagram.frobArmsFinset_ofFrobeniusDiag]
  right_inv p := by
    apply Subtype.ext; apply YoungDiagram.ofPartition_injective
    rw [YoungDiagram.ofPartition_toPartition]
    have hsc := conjugate_eq_self_iff.mp (mem_selfConjugates.mp p.property)
    exact YoungDiagram.ofFrobeniusDiag_frobArmsFinset_of_transpose_eq hsc

private theorem coeff_subsetSeries_eq_oddDistinctsSeries (R : Type*) [CommRing R] {n N : ℕ}
    (hN : n ≤ N) :
    ∀ m ≤ n, PowerSeries.coeff m (subsetSeries R (Finset.range N)) =
      PowerSeries.coeff m (oddDistinctsSeries R) := by
  intro m hm
  rw [coeff_oddDistinctsSeries, ← card_selfConjugates_eq_card_oddDistincts, subsetSeries, map_sum]
  have hcoeff : ∀ S ∈ (Finset.range N).powerset,
      PowerSeries.coeff m ((PowerSeries.X : R⟦X⟧) ^ oddWeight S) =
        if oddWeight S = m then (1 : R) else 0 := fun S _ ↦ by
    rw [PowerSeries.coeff_X_pow]
    by_cases h : oddWeight S = m
    · rw [ite_eq_left h.symm, ite_eq_left h]
    · rw [ite_eq_right (fun heq ↦ h heq.symm), ite_eq_right h]
  rw [Finset.sum_congr rfl hcoeff, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1; rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (finsetWeightEquivSelfConjugate m N (hm.trans hN))

private theorem coeff_hookSubsetSum_eq_selfConjugateHookSeries (R : Type*) [CommRing R] {t n N : ℕ}
    (ht : 1 ≤ t) (hN : n ≤ N) :
    ∀ m ≤ n, PowerSeries.coeff m (hookSubsetSum R t N) =
      PowerSeries.coeff m (selfConjugateHookSeries R t) := by
  intro m hm
  rw [coeff_selfConjugateHookSeries, selfConjugateHookCount_def, hookSubsetSum, map_sum]
  have hcoeff : ∀ S ∈ (Finset.range N).powerset,
      PowerSeries.coeff m ((hookFrob t S : R) • (PowerSeries.X : R⟦X⟧) ^ oddWeight S) =
        if oddWeight S = m then (hookFrob t S : R) else 0 := fun S _ ↦ by
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
    by_cases h : oddWeight S = m
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
    · rw [ite_eq_right (fun heq ↦ h heq.symm), ite_eq_right h, mul_zero]
  rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_filter, Nat.cast_sum,
    ← Finset.sum_attach (selfConjugates m) (fun p ↦ (p.hookCount t : R)),
    ← Finset.sum_attach ((Finset.range N).powerset.filter (fun S ↦ oddWeight S = m))
      (fun S ↦ (hookFrob t S : R))]
  refine Finset.sum_equiv (finsetWeightEquivSelfConjugate m N (hm.trans hN)) (by simp) ?_
  intro S _; dsimp [finsetWeightEquivSelfConjugate]
  rw [hookCount_def, YoungDiagram.ofPartition_toPartition,
    YoungDiagram.hookCount_eq_of_transpose_eq (YoungDiagram.transpose_ofFrobeniusDiag S.val) ht,
    YoungDiagram.frobArmsFinset_ofFrobeniusDiag, hookFrob]

private theorem coeff_sum_Ico_erase_eq {R : Type*} [CommRing R] {t n N : ℕ}
    (hN : n + t = N) {j : ℕ} (hj : j ≤ n) :
    PowerSeries.coeff j (∑ k ∈ Finset.Ico (N - t) N, subsetSeries R ((Finset.range N).erase k)) =
      (t : R) * PowerSeries.coeff j (oddDistinctsSeries R) := by
  rw [map_sum]
  have hcongr : ∀ k ∈ Finset.Ico (N - t) N,
      PowerSeries.coeff j (subsetSeries R ((Finset.range N).erase k)) =
        PowerSeries.coeff j (subsetSeries R (Finset.range N)) := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk; exact coeff_subsetSeries_erase_eq (by omega) hk.2 j hj
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico,
    show N - (N - t) = t by omega, nsmul_eq_mul,
    coeff_subsetSeries_eq_oddDistinctsSeries R (by omega : n ≤ N) j hj]

/-- **Denominator-free Amdeberhan--Andrews--Ono--Singh identity for even hook lengths**: over any
commutative ring `R`, for `1 ≤ t` and `Even t`,
`(1 - X ^ (2 * t)) * selfConjugateHookSeries R t` equals
`((t : R) • X ^ (2 * t)) * oddDistinctsSeries R`. -/
theorem one_sub_X_pow_two_mul_selfConjugateHookSeries_even (R : Type*) [CommRing R] {t : ℕ}
    (ht : 1 ≤ t) (heven : Even t) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * selfConjugateHookSeries R t =
      ((t : R) • (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * oddDistinctsSeries R := by
  ext n; let N := n + t; have hn_le : n ≤ N := Nat.le_add_right n t
  have ht_le : t ≤ N := Nat.le_add_left t n
  have hLHS := (coeff_eq_of_coeff_le (coeff_hookSubsetSum_eq_selfConjugateHookSeries R ht hn_le)
    (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t))).symm
  have hcomb :
      (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * hookSubsetSum R t N =
        (PowerSeries.X : R⟦X⟧) ^ (2 * t) *
          (2 * ∑ k ∈ Finset.Ico (N - t) N, subsetSeries R ((Finset.range N).erase k) -
            (t : R) • subsetSeries R (Finset.range N)) := by
    rw [hookSubsetSum_eq, mul_add, ← mul_assoc, mul_comm _ (2 : R⟦X⟧), mul_assoc,
      partASum_mul_identity R ht ht_le, partBSum_even_identity R ht_le heven]; ring
  have hRHS_sub : ∀ m ≤ n,
      PowerSeries.coeff m
          (2 * ∑ k ∈ Finset.Ico (N - t) N, subsetSeries R ((Finset.range N).erase k) -
            (t : R) • subsetSeries R (Finset.range N)) =
        PowerSeries.coeff m ((t : R) • oddDistinctsSeries R) := fun m hm ↦ by
    rw [map_sub, PowerSeries.coeff_ofNat_mul, coeff_sum_Ico_erase_eq rfl hm,
      PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
      coeff_subsetSeries_eq_oddDistinctsSeries R hn_le m hm]; ring
  rw [hLHS, hcomb, coeff_eq_of_coeff_le hRHS_sub ((PowerSeries.X : R⟦X⟧) ^ (2 * t)),
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- **Denominator-free Amdeberhan--Andrews--Ono--Singh identity for odd hook lengths**: over any
commutative ring `R`, for `Odd t`,
`(1 - X ^ (2 * t)) * (1 + X ^ t) * selfConjugateHookSeries R t` equals
`(X ^ t * (1 + ((t - 1 : ℕ) : R) • X ^ t + (t : R) • X ^ (2 * t))) * oddDistinctsSeries R`. -/
theorem one_sub_X_pow_mul_selfConjugateHookSeries_odd (R : Type*) [CommRing R] {t : ℕ}
    (hodd : Odd t) :
    (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * (1 + (PowerSeries.X : R⟦X⟧) ^ t) *
        selfConjugateHookSeries R t =
      ((PowerSeries.X : R⟦X⟧) ^ t *
          (1 + ((t - 1 : ℕ) : R) • (PowerSeries.X : R⟦X⟧) ^ t +
            (t : R) • (PowerSeries.X : R⟦X⟧) ^ (2 * t))) *
        oddDistinctsSeries R := by
  have ht : 1 ≤ t := hodd.pos
  let m := (t - 1) / 2
  have hm_eq : 2 * m + 1 = t := by rcases hodd with ⟨k, rfl⟩; dsimp [m]; omega
  have hm_lt : m < t := by omega
  ext n; let N := n + t; have hn_le : n ≤ N := Nat.le_add_right n t
  have ht_le : t ≤ N := Nat.le_add_left t n
  have hLHS := (coeff_eq_of_coeff_le (coeff_hookSubsetSum_eq_selfConjugateHookSeries R ht hn_le)
    ((1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * (1 + (PowerSeries.X : R⟦X⟧) ^ t))).symm
  have hP_m : (1 + (PowerSeries.X : R⟦X⟧) ^ t) * subsetSeries R ((Finset.range N).erase m) =
      subsetSeries R (Finset.range N) := by
    have h := subsetSeries_eq_one_add_mul_erase R (U := Finset.range N)
      (Finset.mem_range.mpr (hm_lt.trans_le ht_le))
    rw [hm_eq] at h; exact h.symm
  have h1 :
      (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * hookSubsetSum R t N =
        ((1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * (PowerSeries.X : R⟦X⟧) ^ t -
            2 * (PowerSeries.X : R⟦X⟧) ^ (2 * t)) *
          subsetSeries R ((Finset.range N).erase m) +
          (PowerSeries.X : R⟦X⟧) ^ (2 * t) *
            (2 * ∑ k ∈ Finset.Ico (N - t) N, subsetSeries R ((Finset.range N).erase k) -
              ((t - 1 : ℕ) : R) • subsetSeries R (Finset.range N)) := by
    rw [hookSubsetSum_eq, mul_add, ← mul_assoc, mul_comm _ (2 : R⟦X⟧), mul_assoc,
      partASum_mul_identity R ht ht_le, partBSum_odd_identity R ht_le hodd]; ring
  have hcomb :
      (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * (1 + (PowerSeries.X : R⟦X⟧) ^ t) *
          hookSubsetSum R t N =
        ((1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * (PowerSeries.X : R⟦X⟧) ^ t -
            2 * (PowerSeries.X : R⟦X⟧) ^ (2 * t)) *
          subsetSeries R (Finset.range N) +
          (1 + (PowerSeries.X : R⟦X⟧) ^ t) * (PowerSeries.X : R⟦X⟧) ^ (2 * t) *
            (2 * ∑ k ∈ Finset.Ico (N - t) N, subsetSeries R ((Finset.range N).erase k) -
              ((t - 1 : ℕ) : R) • subsetSeries R (Finset.range N)) := by
    calc
      _ = (1 + (PowerSeries.X : R⟦X⟧) ^ t) *
            ((1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * hookSubsetSum R t N) := by ring
      _ = ((1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * (PowerSeries.X : R⟦X⟧) ^ t -
              2 * (PowerSeries.X : R⟦X⟧) ^ (2 * t)) *
            ((1 + (PowerSeries.X : R⟦X⟧) ^ t) * subsetSeries R ((Finset.range N).erase m)) +
            (1 + (PowerSeries.X : R⟦X⟧) ^ t) * (PowerSeries.X : R⟦X⟧) ^ (2 * t) *
              (2 * ∑ k ∈ Finset.Ico (N - t) N, subsetSeries R ((Finset.range N).erase k) -
                ((t - 1 : ℕ) : R) • subsetSeries R (Finset.range N)) := by rw [h1]; ring
      _ = _ := by rw [hP_m]
  have hIco : ∀ j ≤ n,
      PowerSeries.coeff j
          (2 * ∑ k ∈ Finset.Ico (N - t) N, subsetSeries R ((Finset.range N).erase k) -
            ((t - 1 : ℕ) : R) • subsetSeries R (Finset.range N)) =
        PowerSeries.coeff j (((t + 1 : ℕ) : R) • oddDistinctsSeries R) := fun j hj ↦ by
    rw [map_sub, PowerSeries.coeff_ofNat_mul, coeff_sum_Ico_erase_eq rfl hj,
      PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
      coeff_subsetSeries_eq_oddDistinctsSeries R hn_le j hj, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub ht, Nat.cast_one]; ring
  rw [hLHS, hcomb, map_add,
    coeff_eq_of_coeff_le (coeff_subsetSeries_eq_oddDistinctsSeries R hn_le) _,
    coeff_eq_of_coeff_le hIco _, ← map_add]
  congr 1
  simp only [Algebra.smul_def, Nat.cast_add, Nat.cast_sub ht, Nat.cast_one, map_add, map_sub,
    map_one, map_natCast]; ring

private theorem constantCoeff_one_sub_X_pow {R : Type*} [Ring R] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.constantCoeff (1 - (PowerSeries.X : R⟦X⟧) ^ k) = 1 := by
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]

private theorem constantCoeff_one_add_X_pow {R : Type*} [Semiring R] {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.constantCoeff (1 + (PowerSeries.X : R⟦X⟧) ^ k) = 1 := by
  rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), add_zero]

/-- **Amdeberhan--Andrews--Ono--Singh rational generating function for even hook lengths** over
any field `R`: for `1 ≤ t` and `Even t`,
`selfConjugateHookSeries R t` equals
`((t : R) • X ^ (2 * t)) * (1 - X ^ (2 * t))⁻¹ * oddDistinctsSeries R`. -/
theorem selfConjugateHookSeries_eq_even (R : Type*) [Field R] {t : ℕ} (ht : 1 ≤ t)
    (heven : Even t) :
    selfConjugateHookSeries R t =
      ((t : R) • (PowerSeries.X : R⟦X⟧) ^ (2 * t)) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t))⁻¹ * oddDistinctsSeries R := by
  have hcc : PowerSeries.constantCoeff (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) ≠ 0 := by
    rw [constantCoeff_one_sub_X_pow (by omega)]; exact one_ne_zero
  rw [mul_right_comm, PowerSeries.eq_mul_inv_iff_mul_eq hcc, mul_comm (selfConjugateHookSeries R t)]
  exact one_sub_X_pow_two_mul_selfConjugateHookSeries_even R ht heven

/-- **Amdeberhan--Andrews--Ono--Singh rational generating function for odd hook lengths** over
any field `R`: for `Odd t`,
`selfConjugateHookSeries R t` equals
`(X ^ t * (1 + ((t - 1 : ℕ) : R) • X ^ t + (t : R) • X ^ (2 * t))) *`
`((1 - X ^ (2 * t)) * (1 + X ^ t))⁻¹ * oddDistinctsSeries R`. -/
theorem selfConjugateHookSeries_eq_odd (R : Type*) [Field R] {t : ℕ} (hodd : Odd t) :
    selfConjugateHookSeries R t =
      ((PowerSeries.X : R⟦X⟧) ^ t *
          (1 + ((t - 1 : ℕ) : R) • (PowerSeries.X : R⟦X⟧) ^ t +
            (t : R) • (PowerSeries.X : R⟦X⟧) ^ (2 * t))) *
        ((1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * (1 + (PowerSeries.X : R⟦X⟧) ^ t))⁻¹ *
        oddDistinctsSeries R := by
  have ht : 1 ≤ t := hodd.pos
  have hcc : PowerSeries.constantCoeff
      ((1 - (PowerSeries.X : R⟦X⟧) ^ (2 * t)) * (1 + (PowerSeries.X : R⟦X⟧) ^ t)) ≠ 0 := by
    rw [map_mul, constantCoeff_one_sub_X_pow (by omega), constantCoeff_one_add_X_pow ht, mul_one]
    exact one_ne_zero
  rw [mul_right_comm, PowerSeries.eq_mul_inv_iff_mul_eq hcc, mul_comm (selfConjugateHookSeries R t)]
  exact one_sub_X_pow_mul_selfConjugateHookSeries_odd R hodd

/-! ### Exact Evaluations, Non-Vacuity, and Sharpness Witnesses -/

private theorem card_selfConjugates_eq_card_finsetWeight (n : ℕ) :
    (selfConjugates n).card =
      ((Finset.range n).powerset.filter (fun S ↦ oddWeight S = n)).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (finsetWeightEquivSelfConjugate n n le_rfl).symm

private theorem selfConjugateHookCount_eq_sum_finsetWeight {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    selfConjugateHookCount t n =
      ∑ S ∈ (Finset.range n).powerset.filter (fun S ↦ oddWeight S = n), hookFrob t S := by
  rw [selfConjugateHookCount_def,
    ← Finset.sum_attach (selfConjugates n) (fun p ↦ p.hookCount t),
    ← Finset.sum_attach ((Finset.range n).powerset.filter (fun S ↦ oddWeight S = n))
      (fun S ↦ hookFrob t S)]
  refine (Finset.sum_equiv (finsetWeightEquivSelfConjugate n n le_rfl) (by simp) ?_).symm
  intro S _; dsimp [finsetWeightEquivSelfConjugate]
  rw [hookCount_def, YoungDiagram.ofPartition_toPartition,
    YoungDiagram.hookCount_eq_of_transpose_eq (YoungDiagram.transpose_ofFrobeniusDiag S.val) ht,
    YoungDiagram.frobArmsFinset_ofFrobeniusDiag, hookFrob]

/-- Concrete evaluations, non-vacuity/non-tautology witnesses, `Even` vs `Odd` distinction, and
`1 ≤ t` sharpness for self-conjugate partitions and `Nat.Partition.selfConjugateHookSeries`. -/
theorem selfConjugate_witnesses :
    ((selfConjugates 0).card = 1 ∧ (selfConjugates 1).card = 1 ∧ (selfConjugates 2).card = 0 ∧
      (selfConjugates 3).card = 1 ∧ (selfConjugates 4).card = 1) ∧
    ((∃ p : (4 : ℕ).Partition, p ∈ selfConjugates 4) ∧
      (∃ q : (4 : ℕ).Partition, q ∉ selfConjugates 4)) ∧
    (selfConjugateHookCount 1 1 = 1 ∧ selfConjugateHookCount 2 1 = 0 ∧
      selfConjugateHookCount 3 1 = 0) ∧
    (selfConjugateHookCount 1 3 = 2 ∧ selfConjugateHookCount 2 3 = 0 ∧
      selfConjugateHookCount 3 3 = 1) ∧
    (selfConjugateHookCount 1 4 = 1 ∧ selfConjugateHookCount 2 4 = 2 ∧
      selfConjugateHookCount 3 4 = 1) ∧
    ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * selfConjugateHookSeries ℤ 1 ≠
      ((1 : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ 2) * oddDistinctsSeries ℤ) ∧
    ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 4) * (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 2) *
        selfConjugateHookSeries ℤ 2 ≠
      ((PowerSeries.X : ℤ⟦X⟧) ^ 2 *
          (1 + ((2 - 1 : ℕ) : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ 2 +
            (2 : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ 4)) *
        oddDistinctsSeries ℤ) ∧
    (¬ IsUnit (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * 0)) ∧
      selfConjugateHookSeries ℤ 0 = 0 ∧
      ∀ t : ℕ, 1 ≤ t →
        IsUnit (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * t)) ∧ selfConjugateHookSeries ℤ t ≠ 0) := by
  have hcards : (selfConjugates 0).card = 1 ∧ (selfConjugates 1).card = 1 ∧
      (selfConjugates 2).card = 0 ∧ (selfConjugates 3).card = 1 ∧
      (selfConjugates 4).card = 1 := by
    simp only [card_selfConjugates_eq_card_finsetWeight]; decide
  have hwit4 : (∃ p : (4 : ℕ).Partition, p ∈ selfConjugates 4) ∧
      (∃ q : (4 : ℕ).Partition, q ∉ selfConjugates 4) := by
    refine ⟨Finset.card_pos.mp (by omega), ⟨indiscrete 4, fun hmem ↦ ?_⟩⟩
    rw [mem_selfConjugates, ← YoungDiagram.ofPartition_injective.eq_iff,
      YoungDiagram.ofPartition_conjugate] at hmem
    have hr := congrArg (fun ν : YoungDiagram ↦ ν.rowLen 0) hmem
    rw [YoungDiagram.rowLen_transpose, YoungDiagram.colLen_zero_ofPartition,
      YoungDiagram.rowLen_ofPartition, indiscrete_parts (by decide)] at hr; simp at hr
  have h1 : selfConjugateHookCount 1 1 = 1 ∧ selfConjugateHookCount 2 1 = 0 ∧
      selfConjugateHookCount 3 1 = 0 := by
    simp only [selfConjugateHookCount_eq_sum_finsetWeight (by decide : 1 ≤ 1),
      selfConjugateHookCount_eq_sum_finsetWeight (by decide : 1 ≤ 2),
      selfConjugateHookCount_eq_sum_finsetWeight (by decide : 1 ≤ 3)]; decide
  have h3 : selfConjugateHookCount 1 3 = 2 ∧ selfConjugateHookCount 2 3 = 0 ∧
      selfConjugateHookCount 3 3 = 1 := by
    simp only [selfConjugateHookCount_eq_sum_finsetWeight (by decide : 1 ≤ 1),
      selfConjugateHookCount_eq_sum_finsetWeight (by decide : 1 ≤ 2),
      selfConjugateHookCount_eq_sum_finsetWeight (by decide : 1 ≤ 3)]; decide
  have h4 : selfConjugateHookCount 1 4 = 1 ∧ selfConjugateHookCount 2 4 = 2 ∧
      selfConjugateHookCount 3 4 = 1 := by
    simp only [selfConjugateHookCount_eq_sum_finsetWeight (by decide : 1 ≤ 1),
      selfConjugateHookCount_eq_sum_finsetWeight (by decide : 1 ≤ 2),
      selfConjugateHookCount_eq_sum_finsetWeight (by decide : 1 ≤ 3)]; decide
  have hnot_even :
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 2) * selfConjugateHookSeries ℤ 1 ≠
        ((1 : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ 2) * oddDistinctsSeries ℤ := by
    intro h; have hc := congrArg (PowerSeries.coeff 1) h
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by decide : ¬ 2 ≤ 1), sub_zero, coeff_selfConjugateHookSeries, h1.1,
      Nat.cast_one, one_smul, PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by decide : ¬ 2 ≤ 1)] at hc; omega
  have hnot_odd :
      (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 4) * (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 2) *
          selfConjugateHookSeries ℤ 2 ≠
        ((PowerSeries.X : ℤ⟦X⟧) ^ 2 *
            (1 + ((2 - 1 : ℕ) : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ 2 +
              (2 : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ 4)) *
          oddDistinctsSeries ℤ := by
    intro h; have hc := congrArg (PowerSeries.coeff 2) h
    have hexp :
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ 4) * (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 2) *
            selfConjugateHookSeries ℤ 2 =
          selfConjugateHookSeries ℤ 2 +
            (PowerSeries.X : ℤ⟦X⟧) ^ 2 * selfConjugateHookSeries ℤ 2 -
            (PowerSeries.X : ℤ⟦X⟧) ^ 4 *
              ((1 + (PowerSeries.X : ℤ⟦X⟧) ^ 2) * selfConjugateHookSeries ℤ 2) := by ring
    have h22 : selfConjugateHookCount 2 2 = 0 := by
      rw [selfConjugateHookCount_def,
        show selfConjugates 2 = ∅ from Finset.card_eq_zero.mp hcards.2.2.1, Finset.sum_empty]
    have hL : PowerSeries.coeff 2 ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ 4) *
        (1 + (PowerSeries.X : ℤ⟦X⟧) ^ 2) * selfConjugateHookSeries ℤ 2) = 0 := by
      rw [hexp, map_sub, map_add, coeff_selfConjugateHookSeries, h22, Nat.cast_zero,
        PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        coeff_selfConjugateHookSeries, selfConjugateHookCount_of_zero, Nat.cast_zero,
        PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide : ¬ 4 ≤ 2)]; ring
    have hR : PowerSeries.coeff 2 (((PowerSeries.X : ℤ⟦X⟧) ^ 2 *
        (1 + ((2 - 1 : ℕ) : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ 2 +
          (2 : ℤ) • (PowerSeries.X : ℤ⟦X⟧) ^ 4)) * oddDistinctsSeries ℤ) = 1 := by
      rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp [← card_selfConjugates_eq_card_oddDistincts, hcards.1]
    omega
  have hsharp :
      ¬ IsUnit (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * 0)) ∧
        selfConjugateHookSeries ℤ 0 = 0 ∧
        ∀ t : ℕ, 1 ≤ t →
          IsUnit (1 - (PowerSeries.X : ℤ⟦X⟧) ^ (2 * t)) ∧ selfConjugateHookSeries ℤ t ≠ 0 := by
    refine ⟨by simp [pow_zero], selfConjugateHookSeries_zero ℤ, fun t ht ↦ ⟨?_, ?_⟩⟩
    · rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_one_sub_X_pow (by omega)]
      exact isUnit_one
    · intro hzero
      rcases Nat.even_or_odd t with heven | hodd
      · have heq := congrArg (PowerSeries.coeff (2 * t))
          (one_sub_X_pow_two_mul_selfConjugateHookSeries_even ℤ ht heven)
        rw [hzero, mul_zero, map_zero, Algebra.smul_mul_assoc, PowerSeries.coeff_smul,
          PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_oddDistinctsSeries,
          smul_eq_mul, mul_one] at heq
        omega
      · have heq := congrArg (PowerSeries.coeff t)
          (one_sub_X_pow_mul_selfConjugateHookSeries_odd ℤ hodd)
        rw [hzero, mul_zero, map_zero, mul_assoc, PowerSeries.coeff_X_pow_mul',
          ite_eq_left le_rfl, Nat.sub_self, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
          Finset.sum_singleton] at heq
        simp [show t ≠ 0 by omega, show 2 * t ≠ 0 by omega,
          ← card_selfConjugates_eq_card_oddDistincts, hcards.1] at heq
  exact ⟨hcards, hwit4, h1, h3, h4, hnot_even, hnot_odd, hsharp⟩

end Nat.Partition

end
