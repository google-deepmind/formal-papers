module

public import PaperLib.Combinatorics.Configuration.BlockDesign
public import PaperLib.Combinatorics.Configuration.LeviGraph
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Incidence Types, Incidence-Free Pairs, Maximal Arcs, and Polarity Graphs

This module develops four reusable combinatorial-geometry primitives on point-line configurations
`(P, L)` with `[Membership P L]`, building on `Configuration.Tactical`,
`Configuration.BlockDesign`, and `Configuration.LeviGraph`:

1. Incidence structures of type `(v, b, k, r, lam)` and symmetric incidence structures (SIS),
   generalizing tactical configurations and symmetric block designs via upper bounds on pair-line
   and block-intersection counts.
2. Incidence-free pairs `(X, Y)` of point and line sets, equinumerous incidence-free pairs,
   their maximum size `Configuration.maxEquinumerousIncidenceFree`, and intersecting-block sets
   `Configuration.blocksIntersecting`.
3. Maximal `n`-arcs `Configuration.IsMaximalArc` and their exterior line sets
   `Configuration.dualArc`, together with double-counting identities in finite `(k, lam)`-block
   designs and the dual maximal-arc construction.
4. Polarity adjacency `Configuration.polarityAdj`, the polarity graph
   `Configuration.polarityGraph`, polarity cocliques `Configuration.IsPolarityCoclique`, and their
   bridge to equinumerous incidence-free pairs.

## Main declarations

- `Configuration.IsIncidenceType`, `Configuration.IsSymmetricIncidenceType`:
  `Configuration.IsIncidenceType.card_points_mul_eq`, `Configuration.IsIncidenceType.r_mul_pred_le`,
  `Configuration.IsSymmetricIncidenceType.dual`, `Configuration.IsBlockDesign.isIncidenceType`,
  `Configuration.IsBlockDesign.isSymmetricIncidenceType`, `Configuration.Iso.isIncidenceType_iff`,
  `Configuration.Iso.isSymmetricIncidenceType_iff`.
- `Configuration.IsIncidenceFree`, `Configuration.IsEquinumerousIncidenceFree`,
  `Configuration.maxEquinumerousIncidenceFree`, `Configuration.blocksIntersecting`:
  duality, isomorphism invariance, attainment, cardinality bounds, and disjointness criteria.
- `Configuration.IsMaximalArc`, `Configuration.dualArc`:
  `Configuration.IsMaximalArc.card_sub_one_mul_eq`,
  `Configuration.IsMaximalArc.secantLineCount_of_notMem`,
  `Configuration.IsMaximalArc.dualArc_lineCount_of_notMem`,
  `Configuration.IsMaximalArc.dualArc_isMaximalArc`,
  `Configuration.IsMaximalArc.card_blocksIntersecting_mul`.
- `Configuration.polarityAdj`, `Configuration.polarityGraph`, `Configuration.IsPolarityCoclique`:
  `Configuration.isPolarityCoclique_iff_isIndepSet_and_not_isAbsolutePoint`,
  `Configuration.isEquinumerousIncidenceFree_of_isPolarityCoclique`,
  `Configuration.card_le_maxEquinumerousIncidenceFree_of_isPolarityCoclique`.
- Concrete `[Nontrivial]` positive and negative witnesses on the cyclic Fano plane
  `(ZMod 7, FanoCyclicLine)` with `fanoPolarity` and on `(ZMod 4, ZModFourCycleLine)`.

## References

* Sam Spiro, Sam Adriaensen, Sam Mattheus, *Incidence-free sets and edge domination in incidence
  graphs*, arXiv:2211.14339 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Configuration

/-! ### Incidence structures of type `(v, b, k, r, lam)` and symmetric incidence structures -/

section IncidenceTypeDef

/-- An incidence structure `(P, L)` has *type `(v, b, k, r, lam)`* if it has `v` points, `b`
lines, is `(r, k)`-tactical, satisfies `1 ≤ lam`, and has maximum pair-line count equal to `lam`
over distinct pairs of points. -/
class IsIncidenceType (P L : Type*) [Membership P L] (v b k r lam : ℕ) : Prop where
  /-- The point set has cardinality `v`. -/
  card_points : Nat.card P = v
  /-- The line set has cardinality `b`. -/
  card_lines : Nat.card L = b
  /-- Every point lies on `r` lines and every line contains `k` points. -/
  isTactical : IsTactical P L r k
  /-- The maximum pair-line multiplicity `lam` is at least `1`. -/
  lam_pos : 1 ≤ lam
  /-- Every pair of distinct points lies on at most `lam` common lines. -/
  pairLineCount_le : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → pairLineCount L p₁ p₂ ≤ lam
  /-- Some pair of distinct points attains the maximum pair-line multiplicity `lam`. -/
  exists_pairLineCount_eq : ∃ p₁ p₂ : P, p₁ ≠ p₂ ∧ pairLineCount L p₁ p₂ = lam

/-- A *symmetric incidence structure* (SIS) of type `(v, k, lam)` is an incidence structure of type
`(v, v, k, k, lam)` whose maximum block-intersection count over distinct blocks also equals
`lam`. -/
class IsSymmetricIncidenceType (P L : Type*) [Membership P L] (v k lam : ℕ) : Prop extends
    IsIncidenceType P L v v k k lam where
  /-- Every pair of distinct blocks intersects in at most `lam` points. -/
  blockInterCount_le : ∀ {l₁ l₂ : L}, l₁ ≠ l₂ → blockInterCount P l₁ l₂ ≤ lam
  /-- Some pair of distinct blocks intersects in exactly `lam` points. -/
  exists_blockInterCount_eq : ∃ l₁ l₂ : L, l₁ ≠ l₂ ∧ blockInterCount P l₁ l₂ = lam

variable {P L : Type*} [Membership P L] {v b k r lam : ℕ}

/-- Explicit characterization of `Configuration.IsIncidenceType`. -/
lemma isIncidenceType_iff :
    IsIncidenceType P L v b k r lam ↔
      Nat.card P = v ∧ Nat.card L = b ∧ IsTactical P L r k ∧ 1 ≤ lam ∧
        (∀ {p₁ p₂ : P}, p₁ ≠ p₂ → pairLineCount L p₁ p₂ ≤ lam) ∧
        (∃ p₁ p₂ : P, p₁ ≠ p₂ ∧ pairLineCount L p₁ p₂ = lam) :=
  ⟨fun h ↦ ⟨h.card_points, h.card_lines, h.isTactical, h.lam_pos, h.pairLineCount_le,
      h.exists_pairLineCount_eq⟩,
    fun ⟨hp, hl, ht, hlam, hle, hex⟩ ↦ ⟨hp, hl, ht, hlam, hle, hex⟩⟩

/-- Explicit characterization of `Configuration.IsSymmetricIncidenceType`. -/
lemma isSymmetricIncidenceType_iff :
    IsSymmetricIncidenceType P L v k lam ↔
      IsIncidenceType P L v v k k lam ∧
        (∀ {l₁ l₂ : L}, l₁ ≠ l₂ → blockInterCount P l₁ l₂ ≤ lam) ∧
        (∃ l₁ l₂ : L, l₁ ≠ l₂ ∧ blockInterCount P l₁ l₂ = lam) :=
  ⟨fun h ↦ ⟨h.toIsIncidenceType, h.blockInterCount_le, h.exists_blockInterCount_eq⟩,
    fun ⟨hi, hle, hex⟩ ↦ { hi with blockInterCount_le := hle, exists_blockInterCount_eq := hex }⟩

/-- Every incidence structure of type `(v, b, k, r, lam)` has a nontrivial point set. -/
lemma IsIncidenceType.nontrivial_points [IsIncidenceType P L v b k r lam] : Nontrivial P := by
  obtain ⟨p₁, p₂, hne, -⟩ := IsIncidenceType.exists_pairLineCount_eq (P := P) (L := L)
    (v := v) (b := b) (k := k) (r := r) (lam := lam)
  exact ⟨⟨p₁, p₂, hne⟩⟩

/-- Flag double-counting identity `v * r = b * k` for a finite incidence structure of type
`(v, b, k, r, lam)`. -/
theorem IsIncidenceType.card_points_mul_eq [Finite P] [Finite L]
    [IsIncidenceType P L v b k r lam] : v * r = b * k := by
  have ht : IsTactical P L r k := IsIncidenceType.isTactical (v := v) (b := b) (lam := lam)
  have hmul := IsTactical.card_points_mul_eq_card_lines_mul (P := P) (L := L) (r := r) (k := k)
  rwa [IsIncidenceType.card_points (P := P) (L := L) (v := v) (b := b) (k := k) (r := r)
      (lam := lam),
    IsIncidenceType.card_lines (P := P) (L := L) (v := v) (b := b) (k := k) (r := r)
      (lam := lam)] at hmul

private def pointedIncidenceEquiv (p₀ : P) :
    (Σ q : {q : P // q ≠ p₀}, {l : L // p₀ ∈ l ∧ q.val ∈ l}) ≃
      (Σ l : {l : L // p₀ ∈ l}, {q : P // q ∈ l.val ∧ q ≠ p₀}) :=
  ⟨fun x ↦ ⟨⟨x.2.val, x.2.property.1⟩, ⟨x.1.val, x.2.property.2, x.1.property⟩⟩,
    fun y ↦ ⟨⟨y.2.val, y.2.property.2⟩, ⟨y.1.val, y.1.property, y.2.property.1⟩⟩, fun _ ↦ rfl, fun
        _ ↦ rfl⟩

private lemma natCard_puncturedLine [Finite P] (p₀ : P) {l : L} (hl : p₀ ∈ l) :
    Nat.card {q : P // q ∈ l ∧ q ≠ p₀} = pointCount P l - 1 := by
  classical
  cases nonempty_fintype P
  rw [Nat.card_eq_fintype_card, pointCount, Nat.card_eq_fintype_card,
    ← Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ l) (· ≠ p₀)),
    Fintype.card_subtype_compl fun x : {q : P // q ∈ l} ↦ x.val = p₀]
  have h1 : Fintype.card {x : {q : P // q ∈ l} // x.val = p₀} = 1 := by
    convert Fintype.card_subtype_eq (⟨p₀, hl⟩ : {q : P // q ∈ l}) using 2
    simp [Subtype.ext_iff]
  rw [h1]

/-- Pointed-flag counting inequality `r * (k - 1) ≤ (v - 1) * lam` for a finite incidence structure
of type `(v, b, k, r, lam)`. -/
theorem IsIncidenceType.r_mul_pred_le [Finite P] [Finite L]
    [IsIncidenceType P L v b k r lam] : r * (k - 1) ≤ (v - 1) * lam := by
  classical
  cases nonempty_fintype P; cases nonempty_fintype L
  have ht : IsTactical P L r k := IsIncidenceType.isTactical (v := v) (b := b) (lam := lam)
  obtain ⟨p₀, -, -, -⟩ := IsIncidenceType.exists_pairLineCount_eq (P := P) (L := L)
    (v := v) (b := b) (k := k) (r := r) (lam := lam)
  have hcongr := Fintype.card_congr (pointedIncidenceEquiv (L := L) p₀)
  rw [Fintype.card_sigma, Fintype.card_sigma] at hcongr
  have hright : ∑ l : {l : L // p₀ ∈ l}, Fintype.card {q : P // q ∈ l.val ∧ q ≠ p₀} =
      r * (k - 1) := by
    have hfib : ∀ l : {l : L // p₀ ∈ l},
        Fintype.card {q : P // q ∈ l.val ∧ q ≠ p₀} = k - 1 := fun l ↦ by
      rw [← Nat.card_eq_fintype_card, natCard_puncturedLine p₀ l.property, ht.pointCount_eq l.val]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, ← lineCount, ht.lineCount_eq p₀]
  have hleft : ∑ q : {q : P // q ≠ p₀}, Fintype.card {l : L // p₀ ∈ l ∧ q.val ∈ l} ≤
      (v - 1) * lam := by
    calc ∑ q : {q : P // q ≠ p₀}, Fintype.card {l : L // p₀ ∈ l ∧ q.val ∈ l}
        ≤ ∑ _q : {q : P // q ≠ p₀}, lam := Finset.sum_le_sum fun q _ ↦ by
          rw [← Nat.card_eq_fintype_card, ← pairLineCount_def]
          exact IsIncidenceType.pairLineCount_le (v := v) (b := b) (k := k) (r := r) q.property.symm
      _ = (Fintype.card P - 1) * lam := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      _ = (v - 1) * lam := by
          rw [← Nat.card_eq_fintype_card,
            IsIncidenceType.card_points (P := P) (L := L) (v := v) (b := b) (k := k) (r := r)
              (lam := lam)]
  exact hright ▸ hcongr ▸ hleft

/-- The dual of a symmetric incidence structure of type `(v, k, lam)` is again a symmetric
incidence structure of type `(v, k, lam)`. -/
theorem IsSymmetricIncidenceType.dual [IsSymmetricIncidenceType P L v k lam] :
    IsSymmetricIncidenceType (Dual L) (Dual P) v k lam where
  card_points := (Nat.card_congr Dual.ofDual).trans
    (IsIncidenceType.card_lines (P := P) (L := L) (v := v) (b := v) (k := k) (r := k) (lam := lam))
  card_lines := (Nat.card_congr Dual.ofDual).trans
    (IsIncidenceType.card_points (P := P) (L := L) (v := v) (b := v) (k := k) (r := k) (lam := lam))
  isTactical := by
    have ht : IsTactical P L k k := IsIncidenceType.isTactical (v := v) (b := v) (lam := lam)
    exact @Dual.instIsTactical P L _ k k ht
  lam_pos := IsIncidenceType.lam_pos (P := P) (L := L) (v := v) (b := v) (k := k) (r := k)
  pairLineCount_le {l₁ l₂} hne := by
    rw [Dual.pairLineCount_eq]
    exact IsSymmetricIncidenceType.blockInterCount_le (v := v) (k := k)
      (Dual.ofDual.injective.ne hne)
  exists_pairLineCount_eq := by
    obtain ⟨l₁, l₂, hne, heq⟩ := IsSymmetricIncidenceType.exists_blockInterCount_eq
      (P := P) (L := L) (v := v) (k := k) (lam := lam)
    exact ⟨Dual.toDual l₁, Dual.toDual l₂, Dual.toDual.injective.ne hne, by
      simpa [Dual.pairLineCount_eq] using heq⟩
  blockInterCount_le {p₁ p₂} hne := by
    rw [Dual.blockInterCount_eq]
    exact IsIncidenceType.pairLineCount_le (v := v) (b := v) (k := k) (r := k)
      (Dual.ofDual.injective.ne hne)
  exists_blockInterCount_eq := by
    obtain ⟨p₁, p₂, hne, heq⟩ := IsIncidenceType.exists_pairLineCount_eq
      (P := P) (L := L) (v := v) (b := v) (k := k) (r := k) (lam := lam)
    exact ⟨Dual.toDual p₁, Dual.toDual p₂, Dual.toDual.injective.ne hne, by
      simpa [Dual.blockInterCount_eq] using heq⟩

/-- Every finite `(k, lam)`-block design on at least two points with `1 ≤ lam` is an incidence
structure of type `(|P|, |L|, k, replicationNumber P k lam, lam)`. -/
theorem IsBlockDesign.isIncidenceType [Fintype P] [Fintype L] [IsBlockDesign P L k lam]
    (hP : 2 ≤ Fintype.card P) (hlam : 1 ≤ lam) :
    IsIncidenceType P L (Fintype.card P) (Fintype.card L) k (replicationNumber P k lam) lam where
  card_points := Nat.card_eq_fintype_card
  card_lines := Nat.card_eq_fintype_card
  isTactical := IsBlockDesign.isTactical
    (IsBlockDesign.two_le_of_two_le_card (L := L) (by rwa [Nat.card_eq_fintype_card]) hlam)
  lam_pos := hlam
  pairLineCount_le hne := le_of_eq (IsPairwiseBalanced.pairLineCount_eq hne)
  exists_pairLineCount_eq := by
    have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp hP
    obtain ⟨p₁, p₂, hne⟩ := exists_pair_ne P
    exact ⟨p₁, p₂, hne, IsPairwiseBalanced.pairLineCount_eq hne⟩

/-- Every finite symmetric `(k, lam)`-block design (`|P| = |L| ≥ 2`, `1 ≤ lam`) is a symmetric
incidence structure of type `(|P|, k, lam)`. -/
theorem IsBlockDesign.isSymmetricIncidenceType [Fintype P] [Fintype L] [IsBlockDesign P L k lam]
    (hcard : Fintype.card P = Fintype.card L) (hP : 2 ≤ Fintype.card P) (hlam : 1 ≤ lam) :
    IsSymmetricIncidenceType P L (Fintype.card P) k lam := by
  classical
  have hcardNat : Nat.card P = Nat.card L := by simpa only [Nat.card_eq_fintype_card] using hcard
  have hPNat : 2 ≤ Nat.card P := by rwa [Nat.card_eq_fintype_card]
  have hsym : IsSymmetricConfig P L k :=
    IsBlockDesign.isSymmetricConfig_of_card_eq (m := lam) hcardNat hPNat hlam
  have hNontrivP : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp hP
  have hNontrivL : Nontrivial L := Fintype.one_lt_card_iff_nontrivial.mp (hcard ▸ hP)
  have hblockInter : ∀ {l₁ l₂ : L}, l₁ ≠ l₂ → blockInterCount P l₁ l₂ = lam := by
    obtain ⟨l₀⟩ := hNontrivL.to_nonempty
    have hkle : k ≤ Fintype.card P := by
      have hpc := IsLineRegular.pointCount_eq (P := P) (k := k) l₀
      rw [pointCount, Nat.card_eq_fintype_card] at hpc
      exact hpc ▸ Fintype.card_subtype_le _
    rcases lt_or_eq_of_le hkle with hklt | hkeq
    · exact fun {l₁ l₂} hne ↦ IsBlockDesign.blockInterCount_eq_of_card_eq hcardNat hPNat
        (by rwa [Nat.card_eq_fintype_card]) hlam hne
    · have hall : ∀ (p : P) (l : L), p ∈ l := fun p l ↦ by
        have hpc := IsLineRegular.pointCount_eq (P := P) (k := k) l
        rw [pointCount, Nat.card_eq_fintype_card, hkeq, Fintype.card_subtype] at hpc
        have hsub : (Finset.univ.filter (· ∈ l)) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [hpc, Finset.card_univ])
        exact (Finset.mem_filter.mp (hsub ▸ Finset.mem_univ p)).2
      obtain ⟨p₁, p₂, hpne⟩ := exists_pair_ne P
      have hlam_eq : lam = Fintype.card P := by
        have hplc := IsPairwiseBalanced.pairLineCount_eq (L := L) (m := lam) hpne
        rw [pairLineCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype] at hplc
        have hfilt : (Finset.univ.filter fun l : L ↦ p₁ ∈ l ∧ p₂ ∈ l) = Finset.univ := by
          ext l; simp [hall p₁ l, hall p₂ l]
        rw [hfilt, Finset.card_univ, ← hcard] at hplc
        exact hplc.symm
      intro l₁ l₂ _
      rw [blockInterCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype, hlam_eq]
      have hfilt : (Finset.univ.filter fun p : P ↦ p ∈ l₁ ∧ p ∈ l₂) = Finset.univ := by
        ext p; simp [hall p l₁, hall p l₂]
      rw [hfilt, Finset.card_univ]
  obtain ⟨p₁, p₂, hpne⟩ := exists_pair_ne P
  obtain ⟨l₁, l₂, hlne⟩ := exists_pair_ne L
  exact
    { card_points := Nat.card_eq_fintype_card
      card_lines := Nat.card_eq_fintype_card.trans hcard.symm
      isTactical := hsym.toIsTactical
      lam_pos := hlam
      pairLineCount_le := fun hne ↦ le_of_eq (IsPairwiseBalanced.pairLineCount_eq hne)
      exists_pairLineCount_eq := ⟨p₁, p₂, hpne, IsPairwiseBalanced.pairLineCount_eq hpne⟩
      blockInterCount_le := fun hne ↦ le_of_eq (hblockInter hne)
      exists_blockInterCount_eq := ⟨l₁, l₂, hlne, hblockInter hlne⟩ }

end IncidenceTypeDef

section IsoIncidenceType

variable {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂] {v b k r lam : ℕ}

private lemma Iso.isIncidenceType_mp (e : Iso P₁ L₁ P₂ L₂)
    [IsIncidenceType P₁ L₁ v b k r lam] : IsIncidenceType P₂ L₂ v b k r lam where
  card_points := (Nat.card_congr e.pointEquiv.symm).trans
    (IsIncidenceType.card_points (P := P₁) (L := L₁) (v := v) (b := b) (k := k) (r := r)
      (lam := lam))
  card_lines := (Nat.card_congr e.lineEquiv.symm).trans
    (IsIncidenceType.card_lines (P := P₁) (L := L₁) (v := v) (b := b) (k := k) (r := r)
      (lam := lam))
  isTactical := e.isTactical_iff.mp (IsIncidenceType.isTactical (v := v) (b := b) (lam := lam))
  lam_pos := IsIncidenceType.lam_pos (P := P₁) (L := L₁) (v := v) (b := b) (k := k) (r := r)
  pairLineCount_le {p₁ p₂} hne := by
    rw [← e.symm.pairLineCount_eq p₁ p₂]
    exact IsIncidenceType.pairLineCount_le (v := v) (b := b) (k := k) (r := r)
      (e.pointEquiv.symm.injective.ne hne)
  exists_pairLineCount_eq := by
    obtain ⟨p₁, p₂, hne, heq⟩ := IsIncidenceType.exists_pairLineCount_eq
      (P := P₁) (L := L₁) (v := v) (b := b) (k := k) (r := r) (lam := lam)
    exact ⟨e.pointEquiv p₁, e.pointEquiv p₂, e.pointEquiv.injective.ne hne,
      (e.pairLineCount_eq p₁ p₂).trans heq⟩

/-- Being an incidence structure of type `(v, b, k, r, lam)` is invariant under incidence
isomorphism. -/
lemma Iso.isIncidenceType_iff (e : Iso P₁ L₁ P₂ L₂) :
    IsIncidenceType P₁ L₁ v b k r lam ↔ IsIncidenceType P₂ L₂ v b k r lam :=
  ⟨fun h ↦ @Iso.isIncidenceType_mp _ _ _ _ _ _ _ _ _ _ _ e h,
    fun h ↦ @Iso.isIncidenceType_mp _ _ _ _ _ _ _ _ _ _ _ e.symm h⟩

private lemma Iso.isSymmetricIncidenceType_mp (e : Iso P₁ L₁ P₂ L₂)
    [IsSymmetricIncidenceType P₁ L₁ v k lam] : IsSymmetricIncidenceType P₂ L₂ v k lam where
  toIsIncidenceType := e.isIncidenceType_iff.mp inferInstance
  blockInterCount_le {l₁ l₂} hne := by
    rw [← e.symm.blockInterCount_eq l₁ l₂]
    exact IsSymmetricIncidenceType.blockInterCount_le (v := v) (k := k)
      (e.lineEquiv.symm.injective.ne hne)
  exists_blockInterCount_eq := by
    obtain ⟨l₁, l₂, hne, heq⟩ := IsSymmetricIncidenceType.exists_blockInterCount_eq
      (P := P₁) (L := L₁) (v := v) (k := k) (lam := lam)
    exact ⟨e.lineEquiv l₁, e.lineEquiv l₂, e.lineEquiv.injective.ne hne,
      (e.blockInterCount_eq l₁ l₂).trans heq⟩

/-- Being a symmetric incidence structure of type `(v, k, lam)` is invariant under incidence
isomorphism. -/
lemma Iso.isSymmetricIncidenceType_iff (e : Iso P₁ L₁ P₂ L₂) :
    IsSymmetricIncidenceType P₁ L₁ v k lam ↔ IsSymmetricIncidenceType P₂ L₂ v k lam :=
  ⟨fun h ↦ @Iso.isSymmetricIncidenceType_mp _ _ _ _ _ _ _ _ _ e h,
    fun h ↦ @Iso.isSymmetricIncidenceType_mp _ _ _ _ _ _ _ _ _ e.symm h⟩

end IsoIncidenceType

/-! ### Incidence-free pairs, equinumerous pairs, and intersecting blocks -/

section IncidenceFree

/-- A pair `(X, Y)` of a point set `X ⊆ P` and a line set `Y ⊆ L` is *incidence-free* if no point
in `X` is incident to any line in `Y`. -/
def IsIncidenceFree (P L : Type*) [Membership P L] (X : Set P) (Y : Set L) : Prop :=
  ∀ p ∈ X, ∀ l ∈ Y, p ∉ l

/-- Definitional unfolding of `Configuration.IsIncidenceFree`. -/
lemma isIncidenceFree_def (P L : Type*) [Membership P L] (X : Set P) (Y : Set L) :
    IsIncidenceFree P L X Y = ∀ p ∈ X, ∀ l ∈ Y, p ∉ l := rfl

/-- A pair `(X, Y)` of finite subsets of `P` and `L` is *equinumerous incidence-free* if `X` and
`Y` are incidence-free and have the same cardinality. -/
def IsEquinumerousIncidenceFree {P L : Type*} [Membership P L]
    (X : Finset P) (Y : Finset L) : Prop :=
  IsIncidenceFree P L (X : Set P) (Y : Set L) ∧ X.card = Y.card

/-- The maximum cardinality of an equinumerous incidence-free pair `(X, Y)` in `(P, L)`. -/
noncomputable def maxEquinumerousIncidenceFree (P L : Type*) [Membership P L] : ℕ :=
  sSup {m : ℕ | ∃ (X : Finset P) (Y : Finset L), IsEquinumerousIncidenceFree X Y ∧ X.card = m}

/-- Definitional unfolding of `Configuration.maxEquinumerousIncidenceFree`. -/
lemma maxEquinumerousIncidenceFree_def (P L : Type*) [Membership P L] :
    maxEquinumerousIncidenceFree P L =
      sSup {m : ℕ | ∃ (X : Finset P) (Y : Finset L),
        IsEquinumerousIncidenceFree X Y ∧ X.card = m} := rfl

/-- The finite set of lines in `L` that are incident to at least one point of `S`. -/
noncomputable def blocksIntersecting {P : Type*} (L : Type*) [Membership P L] [Fintype L]
    (S : Finset P) : Finset L :=
  @Finset.filter L (fun l : L ↦ ∃ p ∈ S, p ∈ l) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Configuration.blocksIntersecting`. -/
lemma blocksIntersecting_def {P : Type*} (L : Type*) [Membership P L] [Fintype L]
    (S : Finset P) :
    blocksIntersecting L S =
      @Finset.filter L (fun l : L ↦ ∃ p ∈ S, p ∈ l) (Classical.decPred _) Finset.univ := rfl

section IncidenceFreeAPI

variable {P L : Type*} [Membership P L]

/-- Explicit characterization of `Configuration.IsIncidenceFree`. -/
lemma isIncidenceFree_iff {X : Set P} {Y : Set L} :
    IsIncidenceFree P L X Y ↔ ∀ p ∈ X, ∀ l ∈ Y, p ∉ l := Iff.rfl

/-- The empty point set forms an incidence-free pair with every line set. -/
@[simp] lemma isIncidenceFree_empty_left (Y : Set L) :
    IsIncidenceFree P L (∅ : Set P) Y := fun _ hp ↦ False.elim hp

/-- Every point set forms an incidence-free pair with the empty line set. -/
@[simp] lemma isIncidenceFree_empty_right (X : Set P) :
    IsIncidenceFree P L X (∅ : Set L) := fun _ _ _ hl ↦ False.elim hl

/-- Incidence-freeness is antitone in both set arguments. -/
lemma IsIncidenceFree.mono {X X' : Set P} {Y Y' : Set L}
    (h : IsIncidenceFree P L X Y) (hX : X' ⊆ X) (hY : Y' ⊆ Y) :
    IsIncidenceFree P L X' Y' := fun p hp l hl ↦ h p (hX hp) l (hY hl)

/-- Passing to the dual configuration swaps the two sets of an incidence-free pair. -/
lemma IsIncidenceFree.dual {X : Set P} {Y : Set L} (h : IsIncidenceFree P L X Y) :
    IsIncidenceFree (Dual L) (Dual P) (Dual.toDual '' Y) (Dual.toDual '' X) := by
  rintro _ ⟨l, hl, rfl⟩ _ ⟨p, hp, rfl⟩ hmem
  exact h p hp l hl (Dual.mem_toDual.mp hmem)

/-- Incidence-freeness in the dual configuration is equivalent to incidence-freeness in `(P, L)`. -/
lemma Dual.isIncidenceFree_iff {X : Set P} {Y : Set L} :
    IsIncidenceFree (Dual L) (Dual P) (Dual.toDual '' Y) (Dual.toDual '' X) ↔
      IsIncidenceFree P L X Y :=
  ⟨fun h p hp l hl hmem ↦ h (Dual.toDual l) ⟨l, hl, rfl⟩ (Dual.toDual p) ⟨p, hp, rfl⟩
      (Dual.mem_toDual.mpr hmem),
    IsIncidenceFree.dual⟩

/-- Definitional unfolding of `Configuration.IsEquinumerousIncidenceFree`. -/
lemma isEquinumerousIncidenceFree_def (X : Finset P) (Y : Finset L) :
    IsEquinumerousIncidenceFree X Y =
      (IsIncidenceFree P L (X : Set P) (Y : Set L) ∧ X.card = Y.card) := rfl

/-- Explicit characterization of `Configuration.IsEquinumerousIncidenceFree`. -/
lemma isEquinumerousIncidenceFree_iff {X : Finset P} {Y : Finset L} :
    IsEquinumerousIncidenceFree X Y ↔
      IsIncidenceFree P L (X : Set P) (Y : Set L) ∧ X.card = Y.card := Iff.rfl

/-- The empty pair `(∅, ∅)` is equinumerous incidence-free. -/
@[simp] lemma isEquinumerousIncidenceFree_empty :
    IsEquinumerousIncidenceFree (∅ : Finset P) (∅ : Finset L) :=
  ⟨by simp, rfl⟩

variable (P L) in
private lemma equinumerousIncidenceFreeSizes_nonempty :
    {m : ℕ | ∃ (X : Finset P) (Y : Finset L),
      IsEquinumerousIncidenceFree X Y ∧ X.card = m}.Nonempty :=
  ⟨0, ∅, ∅, isEquinumerousIncidenceFree_empty, rfl⟩

variable (P L) in
private lemma equinumerousIncidenceFreeSizes_bddAbove_points [Finite P] :
    BddAbove {m : ℕ | ∃ (X : Finset P) (Y : Finset L),
      IsEquinumerousIncidenceFree X Y ∧ X.card = m} := by
  cases nonempty_fintype P
  refine ⟨Fintype.card P, ?_⟩
  rintro m ⟨X, _, _, rfl⟩
  exact Finset.card_le_univ X

variable (P L) in
/-- On a finite point carrier, `Configuration.maxEquinumerousIncidenceFree P L` is attained by an
explicit equinumerous incidence-free pair `(X, Y)`. -/
theorem exists_isEquinumerousIncidenceFree_card_eq [Finite P] :
    ∃ (X : Finset P) (Y : Finset L),
      IsEquinumerousIncidenceFree X Y ∧ X.card = maxEquinumerousIncidenceFree P L := by
  cases nonempty_fintype P
  have hfin : {m : ℕ | ∃ (X : Finset P) (Y : Finset L),
      IsEquinumerousIncidenceFree X Y ∧ X.card = m}.Finite :=
    (Set.finite_Iic (Fintype.card P)).subset fun m ⟨X, _, _, hm⟩ ↦ hm ▸ Finset.card_le_univ X
  exact (equinumerousIncidenceFreeSizes_nonempty P L).csSup_mem hfin

/-- Every equinumerous incidence-free pair `(X, Y)` has cardinality at most
`Configuration.maxEquinumerousIncidenceFree P L`. -/
theorem le_maxEquinumerousIncidenceFree [Finite P] {X : Finset P} {Y : Finset L}
    (h : IsEquinumerousIncidenceFree X Y) : X.card ≤ maxEquinumerousIncidenceFree P L :=
  le_csSup (equinumerousIncidenceFreeSizes_bddAbove_points P L) ⟨X, Y, h, rfl⟩

variable (P L) in
/-- The maximum equinumerous incidence-free size is at most `Fintype.card P`. -/
theorem maxEquinumerousIncidenceFree_le_card_points [Fintype P] :
    maxEquinumerousIncidenceFree P L ≤ Fintype.card P := by
  refine csSup_le (equinumerousIncidenceFreeSizes_nonempty P L) ?_
  rintro m ⟨X, _, _, rfl⟩
  exact Finset.card_le_univ X

variable (P L) in
/-- The maximum equinumerous incidence-free size is at most `Nat.card P`. -/
theorem maxEquinumerousIncidenceFree_le_natCard_points [Finite P] :
    maxEquinumerousIncidenceFree P L ≤ Nat.card P := by
  cases nonempty_fintype P
  rw [Nat.card_eq_fintype_card]
  exact maxEquinumerousIncidenceFree_le_card_points P L

variable (P L) in
/-- The maximum equinumerous incidence-free size is at most `Fintype.card L`. -/
theorem maxEquinumerousIncidenceFree_le_card_lines [Fintype L] :
    maxEquinumerousIncidenceFree P L ≤ Fintype.card L := by
  refine csSup_le (equinumerousIncidenceFreeSizes_nonempty P L) ?_
  rintro m ⟨_, Y, hXY, rfl⟩
  exact hXY.2 ▸ Finset.card_le_univ Y

variable (P L) in
/-- The maximum equinumerous incidence-free size is at most `Nat.card L`. -/
theorem maxEquinumerousIncidenceFree_le_natCard_lines [Finite L] :
    maxEquinumerousIncidenceFree P L ≤ Nat.card L := by
  cases nonempty_fintype L
  rw [Nat.card_eq_fintype_card]
  exact maxEquinumerousIncidenceFree_le_card_lines P L

variable (P L) in
/-- Passing to the dual configuration preserves `Configuration.maxEquinumerousIncidenceFree`. -/
theorem Dual.maxEquinumerousIncidenceFree_eq :
    maxEquinumerousIncidenceFree (Dual L) (Dual P) = maxEquinumerousIncidenceFree P L := by
  rw [maxEquinumerousIncidenceFree_def, maxEquinumerousIncidenceFree_def]
  congr 1; ext m; constructor
  · rintro ⟨Y, X, hYX, rfl⟩
    refine ⟨X.map Dual.ofDual.toEmbedding, Y.map Dual.ofDual.toEmbedding, ⟨?_, ?_⟩, ?_⟩
    · intro p hp l hl hmem
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hp hl
      obtain ⟨p', hp', rfl⟩ := hp; obtain ⟨l', hl', rfl⟩ := hl
      exact hYX.1 l' hl' p' hp' (Dual.ofDual_mem.mp hmem)
    · simp [hYX.2]
    · simp [hYX.2]
  · rintro ⟨X, Y, hXY, rfl⟩
    refine ⟨Y.map Dual.toDual.toEmbedding, X.map Dual.toDual.toEmbedding, ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.coe_map, Finset.coe_map]; exact hXY.1.dual
    · simp [hXY.2]
    · simp [hXY.2]

/-- A line `l` lies in `Configuration.blocksIntersecting L S` iff it contains some point of `S`. -/
@[simp, grind =] lemma mem_blocksIntersecting [Fintype L] {S : Finset P} {l : L} :
    l ∈ blocksIntersecting L S ↔ ∃ p ∈ S, p ∈ l := by
  rw [blocksIntersecting_def, @Finset.mem_filter L _ (Classical.decPred _)]
  simp

/-- No line intersects the empty point set. -/
@[simp, grind =] lemma blocksIntersecting_empty [Fintype L] :
    blocksIntersecting L (∅ : Finset P) = ∅ := by
  ext l; simp

/-- `Configuration.blocksIntersecting` is monotone with respect to subset inclusion. -/
lemma blocksIntersecting_mono [Fintype L] {S₁ S₂ : Finset P} (h : S₁ ⊆ S₂) :
    blocksIntersecting L S₁ ⊆ blocksIntersecting L S₂ := fun _ hl ↦ by
  obtain ⟨p, hp, hpl⟩ := mem_blocksIntersecting.mp hl
  exact mem_blocksIntersecting.mpr ⟨p, h hp, hpl⟩

/-- A pair `(X, Y)` of finite sets is incidence-free iff `Y` is disjoint from
`Configuration.blocksIntersecting L X`. -/
theorem isIncidenceFree_iff_disjoint_blocksIntersecting [Fintype L]
    {X : Finset P} {Y : Finset L} :
    IsIncidenceFree P L (X : Set P) (Y : Set L) ↔ Disjoint Y (blocksIntersecting L X) := by
  rw [isIncidenceFree_iff, Finset.disjoint_left]
  exact ⟨fun h l hl hmem ↦ by
      obtain ⟨p, hp, hpl⟩ := mem_blocksIntersecting.mp hmem; exact h p hp l hl hpl,
    fun h p hp l hl hpl ↦ h hl (mem_blocksIntersecting.mpr ⟨p, hp, hpl⟩)⟩

/-- For an incidence-free pair `(X, Y)`, the intersecting-block count and `Y.card` sum to at most
`Fintype.card L`. -/
theorem card_blocksIntersecting_add_le_of_isIncidenceFree [Fintype L]
    {X : Finset P} {Y : Finset L} (h : IsIncidenceFree P L (X : Set P) (Y : Set L)) :
    (blocksIntersecting L X).card + Y.card ≤ Fintype.card L := by
  classical
  have hdisj : Disjoint (blocksIntersecting L X) Y :=
    (isIncidenceFree_iff_disjoint_blocksIntersecting.mp h).symm
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_univ _

/-- For an incidence-free pair `(X, Y)`, `(blocksIntersecting L X).card ≤ Fintype.card L - Y.card`.
-/
theorem card_blocksIntersecting_le_sub_of_isIncidenceFree [Fintype L]
    {X : Finset P} {Y : Finset L} (h : IsIncidenceFree P L (X : Set P) (Y : Set L)) :
    (blocksIntersecting L X).card ≤ Fintype.card L - Y.card := by
  have hle := card_blocksIntersecting_add_le_of_isIncidenceFree h
  omega

end IncidenceFreeAPI

section IsoIncidenceFree

variable {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]

/-- Incidence isomorphisms preserve and reflect incidence-free pairs under direct images. -/
@[simp, grind =] lemma Iso.isIncidenceFree_image_iff (e : Iso P₁ L₁ P₂ L₂)
    (X : Set P₁) (Y : Set L₁) :
    IsIncidenceFree P₂ L₂ (e.pointEquiv '' X) (e.lineEquiv '' Y) ↔ IsIncidenceFree P₁ L₁ X Y := by
  constructor
  · intro h p hp l hl hmem
    exact h (e.pointEquiv p) ⟨p, hp, rfl⟩ (e.lineEquiv l) ⟨l, hl, rfl⟩ (e.mem_iff.mpr hmem)
  · rintro h _ ⟨p, hp, rfl⟩ _ ⟨l, hl, rfl⟩ hmem
    exact h p hp l hl (e.mem_iff.mp hmem)

private lemma map_isEquinumerousIncidenceFree (e : Iso P₁ L₁ P₂ L₂)
    {X : Finset P₁} {Y : Finset L₁} (h : IsEquinumerousIncidenceFree X Y) :
    IsEquinumerousIncidenceFree (X.map e.pointEquiv.toEmbedding)
      (Y.map e.lineEquiv.toEmbedding) := by
  refine ⟨?_, by simp [h.2]⟩
  rw [Finset.coe_map, Finset.coe_map]
  exact (e.isIncidenceFree_image_iff (X : Set P₁) (Y : Set L₁)).mpr h.1

/-- Incidence isomorphisms preserve `Configuration.maxEquinumerousIncidenceFree`. -/
theorem Iso.maxEquinumerousIncidenceFree_eq (e : Iso P₁ L₁ P₂ L₂) :
    maxEquinumerousIncidenceFree P₁ L₁ = maxEquinumerousIncidenceFree P₂ L₂ := by
  rw [maxEquinumerousIncidenceFree_def, maxEquinumerousIncidenceFree_def]
  congr 1; ext m; constructor
  · rintro ⟨X, Y, hXY, rfl⟩
    exact ⟨X.map e.pointEquiv.toEmbedding, Y.map e.lineEquiv.toEmbedding,
      map_isEquinumerousIncidenceFree e hXY, Finset.card_map _⟩
  · rintro ⟨X, Y, hXY, rfl⟩
    exact ⟨X.map e.symm.pointEquiv.toEmbedding, Y.map e.symm.lineEquiv.toEmbedding,
      map_isEquinumerousIncidenceFree e.symm hXY, Finset.card_map _⟩

end IsoIncidenceFree

end IncidenceFree

/-! ### Maximal arcs and dual arcs -/

section MaximalArcs

/-- A nonempty point set `S ⊆ P` is a *maximal `n`-arc* (a `(0, n)`-character set) if every line
meets `S` in either `0` or `n` points. -/
def IsMaximalArc (P L : Type*) [Membership P L] (S : Set P) (n : ℕ) : Prop :=
  S.Nonempty ∧
    ∀ l : L, Nat.card {p : P // p ∈ S ∧ p ∈ l} = 0 ∨ Nat.card {p : P // p ∈ S ∧ p ∈ l} = n

/-- Definitional unfolding of `Configuration.IsMaximalArc`. -/
lemma isMaximalArc_def (P L : Type*) [Membership P L] (S : Set P) (n : ℕ) :
    IsMaximalArc P L S n =
      (S.Nonempty ∧ ∀ l : L, Nat.card {p : P // p ∈ S ∧ p ∈ l} = 0 ∨
        Nat.card {p : P // p ∈ S ∧ p ∈ l} = n) := rfl

/-- The *dual arc* (set of exterior lines) of a point set `S ⊆ P`: all lines containing no point of
`S`. -/
def dualArc (P L : Type*) [Membership P L] (S : Set P) : Set L :=
  {l : L | ∀ p ∈ S, p ∉ l}

/-- Definitional unfolding of `Configuration.dualArc`. -/
lemma dualArc_def (P L : Type*) [Membership P L] (S : Set P) :
    dualArc P L S = {l : L | ∀ p ∈ S, p ∉ l} := rfl

section MaximalArcsAPI

variable {P L : Type*} [Membership P L]

/-- Explicit characterization of `Configuration.IsMaximalArc`. -/
lemma isMaximalArc_iff {S : Set P} {n : ℕ} :
    IsMaximalArc P L S n ↔
      S.Nonempty ∧ ∀ l : L, Nat.card {p : P // p ∈ S ∧ p ∈ l} = 0 ∨
        Nat.card {p : P // p ∈ S ∧ p ∈ l} = n := Iff.rfl

/-- A line `l` lies in `Configuration.dualArc P L S` iff it contains no point of `S`. -/
@[simp, grind =] lemma mem_dualArc {S : Set P} {l : L} :
    l ∈ dualArc P L S ↔ ∀ p ∈ S, p ∉ l := Iff.rfl

/-- Every point set `S` is incidence-free with respect to its dual arc `dualArc P L S`. -/
theorem isIncidenceFree_dualArc (S : Set P) :
    IsIncidenceFree P L S (dualArc P L S) := fun p hp _ hl ↦ hl p hp

/-- A line set `Y` forms an incidence-free pair with `X` iff `Y ⊆ Configuration.dualArc P L X`. -/
theorem isIncidenceFree_iff_subset_dualArc {X : Set P} {Y : Set L} :
    IsIncidenceFree P L X Y ↔ Y ⊆ dualArc P L X :=
  ⟨fun h _ hl p hp ↦ h p hp _ hl, fun h p hp _ hl ↦ h hl p hp⟩

/-- Membership in `dualArc` for a `Finset` is the exact negation of membership in
`blocksIntersecting`. -/
lemma mem_dualArc_iff_notMem_blocksIntersecting [Fintype L] {S : Finset P} {l : L} :
    l ∈ dualArc P L (S : Set P) ↔ l ∉ blocksIntersecting L S := by
  simp [mem_dualArc, mem_blocksIntersecting]

/-- If a line `l` contains a point `p ∈ S` of a maximal `n`-arc `S` on a finite point set, then `l`
meets `S` in exactly `n` points. -/
lemma IsMaximalArc.card_inter_eq_of_mem [Finite P] {S : Set P} {n : ℕ}
    (hS : IsMaximalArc P L S n) {p : P} {l : L} (hpS : p ∈ S) (hpl : p ∈ l) :
    Nat.card {q : P // q ∈ S ∧ q ∈ l} = n := by
  have hpos : 0 < Nat.card {q : P // q ∈ S ∧ q ∈ l} :=
    @Nat.card_pos _ ⟨⟨p, hpS, hpl⟩⟩ inferInstance
  exact (hS.2 l).resolve_left hpos.ne'

private def arcPointedFlagEquiv (S : Finset P) (p₀ : P) :
    (Σ q : {q : P // q ∈ S ∧ q ≠ p₀}, {l : L // p₀ ∈ l ∧ q.val ∈ l}) ≃
      (Σ l : {l : L // p₀ ∈ l}, {q : P // q ∈ S ∧ q ∈ l.val ∧ q ≠ p₀}) :=
  ⟨fun x ↦ ⟨⟨x.2.val, x.2.property.1⟩, ⟨x.1.val, x.1.property.1, x.2.property.2, x.1.property.2⟩⟩,
    fun y ↦ ⟨⟨y.2.val, y.2.property.1, y.2.property.2.2⟩, ⟨y.1.val, y.1.property,
        y.2.property.2.1⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma natCard_puncturedArcInter [Finite P] {S : Finset P} {p₀ : P} {l : L}
    (hp₀S : p₀ ∈ S) (hp₀l : p₀ ∈ l) :
    Nat.card {q : P // q ∈ S ∧ q ∈ l ∧ q ≠ p₀} =
      Nat.card {q : P // q ∈ (S : Set P) ∧ q ∈ l} - 1 := by
  classical
  cases nonempty_fintype P
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let e : {q : P // q ∈ S ∧ q ∈ l ∧ q ≠ p₀} ≃
      {x : {q : P // q ∈ (S : Set P) ∧ q ∈ l} // x.val ≠ p₀} :=
    ⟨fun x ↦ ⟨⟨x.val, x.property.1, x.property.2.1⟩, x.property.2.2⟩,
      fun y ↦ ⟨y.val.val, y.val.property.1, y.val.property.2, y.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e,
    Fintype.card_subtype_compl fun x : {q : P // q ∈ (S : Set P) ∧ q ∈ l} ↦ x.val = p₀]
  have h1 : Fintype.card {x : {q : P // q ∈ (S : Set P) ∧ q ∈ l} // x.val = p₀} = 1 := by
    convert Fintype.card_subtype_eq (⟨p₀, hp₀S, hp₀l⟩ : {q : P // q ∈ (S : Set P) ∧ q ∈ l})
      using 2
    simp [Subtype.ext_iff]
  rw [h1]

/-- Pointed-flag double counting for a maximal `n`-arc `S` in a finite `r`-point-regular,
`lam`-pairwise balanced configuration: `(S.card - 1) * lam = r * (n - 1)`. -/
theorem IsMaximalArc.card_sub_one_mul_eq_of_isPointRegular [Finite P] [Finite L] {r lam : ℕ}
    [IsPointRegular P L r] [IsPairwiseBalanced P L lam] {S : Finset P} {n : ℕ}
    (hS : IsMaximalArc P L (S : Set P) n) : (S.card - 1) * lam = r * (n - 1) := by
  classical
  cases nonempty_fintype P; cases nonempty_fintype L
  obtain ⟨p₀, hp₀S⟩ := hS.1
  have hp₀ : p₀ ∈ S := Finset.mem_coe.mp hp₀S
  have hcongr := Fintype.card_congr (arcPointedFlagEquiv (L := L) S p₀)
  rw [Fintype.card_sigma, Fintype.card_sigma] at hcongr
  have hleft : ∑ q : {q : P // q ∈ S ∧ q ≠ p₀}, Fintype.card {l : L // p₀ ∈ l ∧ q.val ∈ l} =
      (S.card - 1) * lam := by
    have hfib : ∀ q : {q : P // q ∈ S ∧ q ≠ p₀},
        Fintype.card {l : L // p₀ ∈ l ∧ q.val ∈ l} = lam := fun q ↦ by
      rw [← Nat.card_eq_fintype_card, ← pairLineCount_def]
      exact IsPairwiseBalanced.pairLineCount_eq (m := lam) q.property.2.symm
    have hcardS : Fintype.card {q : P // q ∈ S ∧ q ≠ p₀} = S.card - 1 := by
      have he : {q : P // q ∈ S ∧ q ≠ p₀} ≃ {q : P // q ∈ S.erase p₀} :=
        ⟨fun q ↦ ⟨q.val, Finset.mem_erase.mpr ⟨q.property.2, q.property.1⟩⟩,
          fun q ↦ ⟨q.val, (Finset.mem_erase.mp q.property).2, (Finset.mem_erase.mp q.property).1⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Fintype.card_congr he, Fintype.card_coe, Finset.card_erase_of_mem hp₀]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardS]
  have hright : ∑ l : {l : L // p₀ ∈ l}, Fintype.card {q : P // q ∈ S ∧ q ∈ l.val ∧ q ≠ p₀} =
      r * (n - 1) := by
    have hfib : ∀ l : {l : L // p₀ ∈ l},
        Fintype.card {q : P // q ∈ S ∧ q ∈ l.val ∧ q ≠ p₀} = n - 1 := fun l ↦ by
      rw [← Nat.card_eq_fintype_card, natCard_puncturedArcInter hp₀ l.property,
        hS.card_inter_eq_of_mem hp₀S l.property]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, ← lineCount, IsPointRegular.lineCount_eq (L := L) (r := r) p₀]
  exact hleft.symm.trans (hcongr.trans hright)

/-- Pointed-flag identity `(S.card - 1) * lam = replicationNumber P k lam * (n - 1)` for a maximal
`n`-arc `S` in a finite `(k, lam)`-block design with `1 ≤ lam`. -/
theorem IsMaximalArc.card_sub_one_mul_eq [Finite P] [Finite L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hlam : 1 ≤ lam) {S : Finset P} {n : ℕ}
    (hS : IsMaximalArc P L (S : Set P) n) :
    (S.card - 1) * lam = replicationNumber P k lam * (n - 1) := by
  cases nonempty_fintype P; cases nonempty_fintype L
  rcases lt_or_ge (Fintype.card P) 2 with hPlt | hPge
  · obtain ⟨p₀, hp₀S⟩ := hS.1
    have hPpos : 1 ≤ Fintype.card P := Fintype.card_pos_iff.mpr ⟨p₀⟩
    have hP1 : Fintype.card P = 1 := by omega
    have hS1 : S.card = 1 := le_antisymm (hP1 ▸ Finset.card_le_univ S)
      (Finset.card_pos.mpr ⟨p₀, Finset.mem_coe.mp hp₀S⟩)
    rw [hS1, replicationNumber_eq_fintypeCard, hP1]
    simp
  · have hk₂ : 2 ≤ k := IsBlockDesign.two_le_of_two_le_card (L := L)
      (by rwa [Nat.card_eq_fintype_card]) hlam
    have : IsPointRegular P L (replicationNumber P k lam) := IsBlockDesign.isPointRegular hk₂
    exact hS.card_sub_one_mul_eq_of_isPointRegular

private def externalSecantFlagEquiv (S : Finset P) (q : P) :
    (Σ p : {p : P // p ∈ S}, {l : L // p.val ∈ l ∧ q ∈ l}) ≃
      (Σ l : {l : L // l ∉ dualArc P L (S : Set P) ∧ q ∈ l},
        {p : P // p ∈ (S : Set P) ∧ p ∈ l.val}) :=
  ⟨fun x ↦ ⟨⟨x.2.val, fun hda ↦ hda x.1.val x.1.property x.2.property.1, x.2.property.2⟩,
      ⟨x.1.val, x.1.property, x.2.property.1⟩⟩,
    fun y ↦ ⟨⟨y.2.val, y.2.property.1⟩, ⟨y.1.val, y.2.property.2, y.1.property.2⟩⟩, fun _ ↦ rfl,
        fun _ ↦ rfl⟩

/-- Secant-line count through an exterior point `q ∉ S` of a maximal `n`-arc `S` in a finite
`lam`-pairwise balanced configuration:
`n * Nat.card {l : L // l ∉ dualArc P L S ∧ q ∈ l} = S.card * lam`. -/
theorem IsMaximalArc.secantLineCount_of_notMem [Finite P] [Finite L] {lam : ℕ}
    [IsPairwiseBalanced P L lam] {S : Finset P} {n : ℕ}
    (hS : IsMaximalArc P L (S : Set P) n) {q : P} (hq : q ∉ S) :
    n * Nat.card {l : L // l ∉ dualArc P L (S : Set P) ∧ q ∈ l} = S.card * lam := by
  classical
  cases nonempty_fintype P; cases nonempty_fintype L
  have hcongr := Fintype.card_congr (externalSecantFlagEquiv (L := L) S q)
  rw [Fintype.card_sigma, Fintype.card_sigma] at hcongr
  have hleft : ∑ p : {p : P // p ∈ S}, Fintype.card {l : L // p.val ∈ l ∧
      q ∈ l} = S.card * lam := by
    have hfib : ∀ p : {p : P // p ∈ S}, Fintype.card {l : L // p.val ∈ l ∧ q ∈ l} = lam :=
        fun p ↦ by
      rw [← Nat.card_eq_fintype_card, ← pairLineCount_def]
      exact IsPairwiseBalanced.pairLineCount_eq (m := lam) (fun h ↦ hq (h ▸ p.property))
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_coe]
  have hright : ∑ l : {l : L // l ∉ dualArc P L (S : Set P) ∧ q ∈ l},
      Fintype.card {p : P // p ∈ (S : Set P) ∧ p ∈ l.val} =
        n * Nat.card {l : L // l ∉ dualArc P L (S : Set P) ∧ q ∈ l} := by
    have hfib : ∀ l : {l : L // l ∉ dualArc P L (S : Set P) ∧ q ∈ l},
        Fintype.card {p : P // p ∈ (S : Set P) ∧ p ∈ l.val} = n := fun l ↦ by
      have hex : ∃ p ∈ (S : Set P), p ∈ l.val := by
        by_contra hno; push Not at hno; exact l.property.1 hno
      obtain ⟨p, hpS, hpl⟩ := hex
      rw [← Nat.card_eq_fintype_card]
      exact hS.card_inter_eq_of_mem hpS hpl
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, mul_comm]
  exact hright.symm.trans (hcongr.symm.trans hleft)

/-- Exterior-line count through a point `q ∉ S` of a maximal `n`-arc `S` in a finite
`r`-point-regular, `lam`-pairwise balanced configuration:
`n * Nat.card {l : L // l ∈ dualArc P L S ∧ q ∈ l} = r - lam`. -/
theorem IsMaximalArc.dualArc_lineCount_of_notMem_of_isPointRegular [Finite P] [Finite L]
    {r lam : ℕ} [IsPointRegular P L r] [IsPairwiseBalanced P L lam] {S : Finset P} {n : ℕ}
    (hS : IsMaximalArc P L (S : Set P) n) {q : P} (hq : q ∉ S) :
    n * Nat.card {l : L // l ∈ dualArc P L (S : Set P) ∧ q ∈ l} = r - lam := by
  classical
  cases nonempty_fintype P; cases nonempty_fintype L
  obtain ⟨p₀, hp₀S⟩ := hS.1
  have hp₀ : p₀ ∈ S := Finset.mem_coe.mp hp₀S
  have hp₀q : p₀ ≠ q := fun h ↦ hq (h ▸ hp₀)
  have hlam_le : lam ≤ r := by
    rw [← IsPairwiseBalanced.pairLineCount_eq (L := L) (m := lam) hp₀q,
      ← IsPointRegular.lineCount_eq (L := L) (r := r) q, pairLineCount_def, lineCount,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective
      (fun l : {l : L // p₀ ∈ l ∧ q ∈ l} ↦ (⟨l.val, l.property.2⟩ : {l : L // q ∈ l}))
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {l : L // q ∈ l} → L) h))
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hlam0 : lam = 0 := Nat.eq_zero_of_le_zero hlam_le
    have hcard0 : Nat.card {l : L // l ∈ dualArc P L (S : Set P) ∧ q ∈ l} = 0 := by
      have hle : Nat.card {l : L // l ∈ dualArc P L (S : Set P) ∧ q ∈ l} ≤ lineCount L q := by
        rw [lineCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective
          (fun l : {l : L // l ∈ dualArc P L (S : Set P) ∧ q ∈ l} ↦
            (⟨l.val, l.property.2⟩ : {l : L // q ∈ l}))
          (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {l : L // q ∈ l} → L) h))
      rw [IsPointRegular.lineCount_eq (L := L) (r := 0) q] at hle
      exact Nat.eq_zero_of_le_zero hle
    rw [hcard0, mul_zero, hlam0, Nat.sub_zero]
  · have hn_pos : 1 ≤ n := by
      have hlpos : 0 < Fintype.card {l : L // p₀ ∈ l} := by
        rw [← Nat.card_eq_fintype_card, ← lineCount, IsPointRegular.lineCount_eq (L := L) (r := r)
          p₀]
        exact hrpos
      obtain ⟨⟨l₀, hl₀⟩⟩ := Fintype.card_pos_iff.mp hlpos
      have hcard_eq := hS.card_inter_eq_of_mem hp₀S hl₀
      have hpos : 0 < Nat.card {p : P // p ∈ (S : Set P) ∧ p ∈ l₀} :=
        @Nat.card_pos _ ⟨⟨p₀, hp₀S, hl₀⟩⟩ inferInstance
      omega
    have hsplit : Nat.card {l : L // l ∈ dualArc P L (S : Set P) ∧ q ∈ l} +
        Nat.card {l : L // l ∉ dualArc P L (S : Set P) ∧ q ∈ l} = r := by
      have he : ({l : L // l ∈ dualArc P L (S : Set P) ∧ q ∈ l} ⊕
          {l : L // l ∉ dualArc P L (S : Set P) ∧ q ∈ l}) ≃ {l : L // q ∈ l} :=
        { toFun := Sum.elim (fun x ↦ ⟨x.val, x.property.2⟩) (fun x ↦ ⟨x.val, x.property.2⟩)
          invFun := fun l ↦
            if h : l.val ∈ dualArc P L (S : Set P) then Sum.inl ⟨l.val, h, l.property⟩
            else Sum.inr ⟨l.val, h, l.property⟩
          left_inv := fun x ↦ by cases x with | inl y => simp [y.property.1] | inr y => simp
              [y.property.1]
          right_inv := fun l ↦ by by_cases h : l.val ∈ dualArc P L (S : Set P) <;> simp [h] }
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_sum,
        Fintype.card_congr he, ← Nat.card_eq_fintype_card, ← lineCount,
        IsPointRegular.lineCount_eq (L := L) (r := r) q]
    have hsec := hS.secantLineCount_of_notMem (lam := lam) hq
    have harc := hS.card_sub_one_mul_eq_of_isPointRegular (r := r) (lam := lam)
    have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
    have hS_mul : S.card * lam = r * (n - 1) + lam := by
      have hSc : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel hSpos).symm
      rw [hSc, Nat.add_mul, one_mul, harc]
    have hr_mul : n * r = r * (n - 1) + r := by
      have hnc : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
      calc n * r = r * n := mul_comm n r
        _ = r * ((n - 1) + 1) := by rw [← hnc]
        _ = r * (n - 1) + r := by rw [Nat.mul_add, mul_one]
    have hsum_mul : n * Nat.card {l : L // l ∈ dualArc P L (S : Set P) ∧ q ∈ l} +
        S.card * lam = n * r := by
      rw [← hsec, ← Nat.mul_add, hsplit]
    omega

/-- Exterior-line count through a point `q ∉ S` of a maximal `n`-arc `S` in a finite
`(k, lam)`-block design with `1 ≤ lam`:
`n * Nat.card {l : L // l ∈ dualArc P L S ∧ q ∈ l} = replicationNumber P k lam - lam`. -/
theorem IsMaximalArc.dualArc_lineCount_of_notMem [Finite P] [Finite L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hlam : 1 ≤ lam) {S : Finset P} {n : ℕ}
    (hS : IsMaximalArc P L (S : Set P) n) {q : P} (hq : q ∉ S) :
    n * Nat.card {l : L // l ∈ dualArc P L (S : Set P) ∧ q ∈ l} =
      replicationNumber P k lam - lam := by
  cases nonempty_fintype P
  obtain ⟨p₀, hp₀S⟩ := hS.1
  have hP2 : 2 ≤ Fintype.card P :=
    Fintype.one_lt_card_iff.mpr ⟨p₀, q, fun h ↦ hq (h ▸ Finset.mem_coe.mp hp₀S)⟩
  have hk₂ : 2 ≤ k := IsBlockDesign.two_le_of_two_le_card (L := L)
    (by rwa [Nat.card_eq_fintype_card]) hlam
  have : IsPointRegular P L (replicationNumber P k lam) := IsBlockDesign.isPointRegular hk₂
  exact hS.dualArc_lineCount_of_notMem_of_isPointRegular hq

/-- If the dual arc `dualArc P L S` of a maximal `n`-arc `S` in a finite `(k, lam)`-block design
(`1 ≤ lam`) is nonempty, then its image in `Dual L` is a maximal
`((replicationNumber P k lam - lam) / n)`-arc in `(Dual L, Dual P)`. -/
theorem IsMaximalArc.dualArc_isMaximalArc [Finite P] [Finite L] {k lam : ℕ}
    [IsBlockDesign P L k lam] (hlam : 1 ≤ lam) {S : Finset P} {n : ℕ}
    (hS : IsMaximalArc P L (S : Set P) n) (hD : (dualArc P L (S : Set P)).Nonempty) :
    IsMaximalArc (Dual L) (Dual P) (Dual.toDual '' dualArc P L (S : Set P))
      ((replicationNumber P k lam - lam) / n) := by
  refine ⟨hD.image Dual.toDual, fun p ↦ ?_⟩
  let q : P := Dual.ofDual p
  have he : {l : Dual L // l ∈ Dual.toDual '' dualArc P L (S : Set P) ∧ l ∈ p} ≃
      {l : L // l ∈ dualArc P L (S : Set P) ∧ q ∈ l} :=
    { toFun := fun x ↦ ⟨Dual.ofDual x.val, by
        rcases x.property.1 with ⟨l, hl, hEq⟩
        have h' : Dual.ofDual x.val = l := by rw [← hEq, Dual.ofDual_toDual]
        exact h' ▸ hl, Dual.ofDual_mem.mpr x.property.2⟩
      invFun := fun y ↦ ⟨Dual.toDual y.val, ⟨y.val, y.property.1, rfl⟩,
        Dual.ofDual_mem.mp (by simpa [q] using y.property.2)⟩
      left_inv := fun x ↦ Subtype.ext (Dual.toDual_ofDual x.val)
      right_inv := fun y ↦ Subtype.ext (Dual.ofDual_toDual y.val) }
  rw [Nat.card_congr he]
  by_cases hq : q ∈ S
  · left
    have hEmpty : IsEmpty {l : L // l ∈ dualArc P L (S : Set P) ∧ q ∈ l} :=
      ⟨fun ⟨_, hda, hql⟩ ↦ hda q (Finset.mem_coe.mpr hq) hql⟩
    exact Nat.card_eq_zero.mpr (Or.inl hEmpty)
  · right
    obtain ⟨p₀, hp₀S⟩ := hS.1
    have hp₀q : p₀ ≠ q := fun h ↦ hq (h ▸ Finset.mem_coe.mp hp₀S)
    have hplc_pos : 0 < Nat.card {l : L // p₀ ∈ l ∧ q ∈ l} := by
      rw [← pairLineCount_def, IsPairwiseBalanced.pairLineCount_eq (m := lam) hp₀q]; exact hlam
    obtain ⟨⟨l₀, hl₀p₀, -⟩⟩ := (Nat.card_pos_iff.mp hplc_pos).1
    have hn_pos : 0 < n := by
      rw [← hS.card_inter_eq_of_mem hp₀S hl₀p₀]
      exact @Nat.card_pos _ ⟨⟨p₀, hp₀S, hl₀p₀⟩⟩ inferInstance
    have hcnt := hS.dualArc_lineCount_of_notMem (k := k) hlam hq
    rw [← hcnt, Nat.mul_div_right _ hn_pos]

private def arcFlagEquiv [Fintype L] (S : Finset P) :
    (Σ p : {p : P // p ∈ S}, {l : L // p.val ∈ l}) ≃
      (Σ l : {l : L // l ∈ blocksIntersecting L S}, {p : P // p ∈ (S : Set P) ∧ p ∈ l.val}) :=
  ⟨fun x ↦ ⟨⟨x.2.val, mem_blocksIntersecting.mpr ⟨x.1.val, x.1.property, x.2.property⟩⟩, ⟨x.1.val,
      x.1.property, x.2.property⟩⟩,
    fun y ↦ ⟨⟨y.2.val, y.2.property.1⟩, ⟨y.1.val, y.2.property.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Secant-block double counting for a maximal `n`-arc `S` in a finite `r`-point-regular
configuration: `(blocksIntersecting L S).card * n = r * S.card`. -/
theorem IsMaximalArc.card_blocksIntersecting_mul [Finite P] [Fintype L] {r : ℕ}
    [IsPointRegular P L r] {S : Finset P} {n : ℕ} (hS : IsMaximalArc P L (S : Set P) n) :
    (blocksIntersecting L S).card * n = r * S.card := by
  classical
  cases nonempty_fintype P
  have hcongr := Fintype.card_congr (arcFlagEquiv (L := L) S)
  rw [Fintype.card_sigma, Fintype.card_sigma] at hcongr
  have hleft : ∑ p : {p : P // p ∈ S}, Fintype.card {l : L // p.val ∈ l} = r * S.card := by
    have hfib : ∀ p : {p : P // p ∈ S}, Fintype.card {l : L // p.val ∈ l} = r := fun p ↦ by
      rw [← Nat.card_eq_fintype_card, ← lineCount, IsPointRegular.lineCount_eq (L := L) (r := r)
        p.val]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_coe]
    exact mul_comm S.card r
  have hright : ∑ l : {l : L // l ∈ blocksIntersecting L S},
      Fintype.card {p : P // p ∈ (S : Set P) ∧ p ∈ l.val} =
        (blocksIntersecting L S).card * n := by
    have hfib : ∀ l : {l : L // l ∈ blocksIntersecting L S},
        Fintype.card {p : P // p ∈ (S : Set P) ∧ p ∈ l.val} = n := fun l ↦ by
      obtain ⟨p, hpS, hpl⟩ := mem_blocksIntersecting.mp l.property
      rw [← Nat.card_eq_fintype_card]
      exact hS.card_inter_eq_of_mem (Finset.mem_coe.mpr hpS) hpl
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_coe]
  exact hright.symm.trans (hcongr.symm.trans hleft)

/-- Block-design specialization of `Configuration.IsMaximalArc.card_blocksIntersecting_mul`:
for a finite `(k, lam)`-block design with `2 ≤ Fintype.card P` and `1 ≤ lam`,
`(blocksIntersecting L S).card * n = replicationNumber P k lam * S.card`. -/
theorem IsMaximalArc.card_blocksIntersecting_mul_of_isBlockDesign [Fintype P] [Fintype L]
    {k lam : ℕ} [IsBlockDesign P L k lam] (hP : 2 ≤ Fintype.card P) (hlam : 1 ≤ lam)
    {S : Finset P} {n : ℕ} (hS : IsMaximalArc P L (S : Set P) n) :
    (blocksIntersecting L S).card * n = replicationNumber P k lam * S.card := by
  have hk₂ : 2 ≤ k := IsBlockDesign.two_le_of_two_le_card (L := L)
    (by rwa [Nat.card_eq_fintype_card]) hlam
  have : IsPointRegular P L (replicationNumber P k lam) := IsBlockDesign.isPointRegular hk₂
  exact hS.card_blocksIntersecting_mul

end MaximalArcsAPI

end MaximalArcs

/-! ### Polarity graph and polarity cocliques -/

section PolarityGraph

variable {P L : Type*} [Membership P L]

/-- Polarity incidence relation induced by a correlation `ρ : Iso P L (Dual L) (Dual P)`: `p` is
adjacent to `q` iff `p` lies on the polar line `ρ.pointEquiv q`. -/
def polarityAdj (ρ : Iso P L (Dual L) (Dual P)) (p q : P) : Prop :=
  p ∈ Dual.ofDual (ρ.pointEquiv q)

/-- Definitional unfolding of `Configuration.polarityAdj`. -/
lemma polarityAdj_def (ρ : Iso P L (Dual L) (Dual P)) (p q : P) :
    polarityAdj ρ p q = (p ∈ Dual.ofDual (ρ.pointEquiv q)) := rfl

/-- Explicit characterization of `Configuration.polarityAdj`. -/
lemma polarityAdj_iff {ρ : Iso P L (Dual L) (Dual P)} {p q : P} :
    polarityAdj ρ p q ↔ p ∈ Dual.ofDual (ρ.pointEquiv q) := Iff.rfl

/-- Diagonal polarity adjacency `polarityAdj ρ p p` is equivalent to `IsAbsolutePoint ρ p`. -/
lemma polarityAdj_self_iff {ρ : Iso P L (Dual L) (Dual P)} {p : P} :
    polarityAdj ρ p p ↔ IsAbsolutePoint ρ p := Iff.rfl

/-- Under a polarity `ρ`, `Configuration.polarityAdj ρ` is symmetric. -/
lemma IsPolarity.polarityAdj_comm {ρ : Iso P L (Dual L) (Dual P)} (hρ : IsPolarity ρ)
    {p q : P} : polarityAdj ρ p q ↔ polarityAdj ρ q p := hρ.mem_pointEquiv_comm

/-- Decidability of `Configuration.polarityAdj` from decidable point-line incidence. -/
instance instDecidableRelPolarityAdj [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (ρ : Iso P L (Dual L) (Dual P)) : DecidableRel (polarityAdj ρ) :=
  fun p q ↦ ‹∀ p : P, ∀ l : L, Decidable (p ∈ l)› p (Dual.ofDual (ρ.pointEquiv q))

/-- The *polarity graph* of a polarity `ρ` on `(P, L)`: the loopless simple graph on `P` in which
distinct points `p ≠ q` are adjacent iff `p` lies on the polar line `ρ.pointEquiv q`. -/
def polarityGraph (ρ : Iso P L (Dual L) (Dual P)) (hρ : IsPolarity ρ) : SimpleGraph P where
  Adj p q := p ≠ q ∧ polarityAdj ρ p q
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, hρ.polarityAdj_comm.mp h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `Configuration.polarityGraph`. -/
lemma polarityGraph_def (ρ : Iso P L (Dual L) (Dual P)) (hρ : IsPolarity ρ) :
    (polarityGraph ρ hρ).Adj = fun p q ↦ p ≠ q ∧ polarityAdj ρ p q := rfl

/-- Two points `p, q` are adjacent in `Configuration.polarityGraph ρ hρ` iff `p ≠ q` and
`polarityAdj ρ p q`. -/
@[simp, grind =] lemma polarityGraph_adj {ρ : Iso P L (Dual L) (Dual P)} (hρ : IsPolarity ρ)
    {p q : P} : (polarityGraph ρ hρ).Adj p q ↔ p ≠ q ∧ polarityAdj ρ p q := Iff.rfl

/-- Decidable adjacency on `Configuration.polarityGraph` from decidable equality and incidence. -/
instance instDecidableRelPolarityGraphAdj [DecidableEq P] [∀ p : P, ∀ l : L, Decidable (p ∈ l)]
    (ρ : Iso P L (Dual L) (Dual P)) (hρ : IsPolarity ρ) : DecidableRel (polarityGraph ρ hρ).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p ≠ q ∧ polarityAdj ρ p q))

/-- A point set `C ⊆ P` is a *polarity coclique* (or totally non-incident set) for a correlation
`ρ` if `¬ polarityAdj ρ p q` holds for all `p, q ∈ C` (including `p = q`). -/
def IsPolarityCoclique (ρ : Iso P L (Dual L) (Dual P)) (C : Set P) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, ¬ polarityAdj ρ p q

/-- Definitional unfolding of `Configuration.IsPolarityCoclique`. -/
lemma isPolarityCoclique_def (ρ : Iso P L (Dual L) (Dual P)) (C : Set P) :
    IsPolarityCoclique ρ C = ∀ p ∈ C, ∀ q ∈ C, ¬ polarityAdj ρ p q := rfl

/-- Explicit characterization of `Configuration.IsPolarityCoclique`. -/
lemma isPolarityCoclique_iff {ρ : Iso P L (Dual L) (Dual P)} {C : Set P} :
    IsPolarityCoclique ρ C ↔ ∀ p ∈ C, ∀ q ∈ C, ¬ polarityAdj ρ p q := Iff.rfl

/-- The empty point set is a polarity coclique for every correlation `ρ`. -/
@[simp] lemma isPolarityCoclique_empty (ρ : Iso P L (Dual L) (Dual P)) :
    IsPolarityCoclique ρ (∅ : Set P) := fun _ hp ↦ False.elim hp

/-- Polarity cocliques are hereditary under subset inclusion. -/
lemma IsPolarityCoclique.mono {ρ : Iso P L (Dual L) (Dual P)} {C C' : Set P}
    (h : IsPolarityCoclique ρ C) (hsub : C' ⊆ C) : IsPolarityCoclique ρ C' :=
  fun p hp q hq ↦ h p (hsub hp) q (hsub hq)

/-- Every point of a polarity coclique is non-absolute. -/
lemma IsPolarityCoclique.not_isAbsolutePoint {ρ : Iso P L (Dual L) (Dual P)} {C : Set P}
    (h : IsPolarityCoclique ρ C) {p : P} (hp : p ∈ C) : ¬ IsAbsolutePoint ρ p :=
  h p hp p hp

/-- Under a polarity `ρ`, a point set `C` is a polarity coclique iff it is an independent set of
`Configuration.polarityGraph ρ hρ` containing no absolute points. -/
theorem isPolarityCoclique_iff_isIndepSet_and_not_isAbsolutePoint
    {ρ : Iso P L (Dual L) (Dual P)} (hρ : IsPolarity ρ) {C : Set P} :
    IsPolarityCoclique ρ C ↔
      (polarityGraph ρ hρ).IsIndepSet C ∧ ∀ p ∈ C, ¬ IsAbsolutePoint ρ p := by
  rw [isPolarityCoclique_iff, SimpleGraph.isIndepSet_iff]
  refine ⟨fun h ↦ ⟨fun p hp q hq _ hadj ↦ h p hp q hq hadj.2, fun p hp ↦ h p hp p hp⟩,
    fun ⟨hind, hnoabs⟩ p hp q hq hadj ↦ ?_⟩
  rcases eq_or_ne p q with rfl | hne
  · exact hnoabs p hp hadj
  · exact hind hp hq hne ⟨hne, hadj⟩

/-- Every finite polarity coclique `C` for a correlation `ρ` induces an equinumerous incidence-free
pair `(C, ρ(C))` of cardinality `C.card`. -/
theorem isEquinumerousIncidenceFree_of_isPolarityCoclique [DecidableEq L]
    {ρ : Iso P L (Dual L) (Dual P)} {C : Finset P}
    (hC : IsPolarityCoclique ρ (C : Set P)) :
    IsEquinumerousIncidenceFree C (C.image fun p ↦ Dual.ofDual (ρ.pointEquiv p)) := by
  refine ⟨fun p hp l hl hpl ↦ ?_, (Finset.card_image_of_injective C
      (Dual.ofDual.injective.comp ρ.pointEquiv.injective)).symm⟩
  have hpC : p ∈ C := Finset.mem_coe.mp hp
  obtain ⟨q, hqC, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hl)
  exact hC p (Finset.mem_coe.mpr hpC) q (Finset.mem_coe.mpr hqC) hpl

/-- Every finite polarity coclique `C` in a finite point carrier satisfies
`C.card ≤ Configuration.maxEquinumerousIncidenceFree P L`. -/
theorem card_le_maxEquinumerousIncidenceFree_of_isPolarityCoclique [Finite P]
    {ρ : Iso P L (Dual L) (Dual P)} {C : Finset P}
    (hC : IsPolarityCoclique ρ (C : Set P)) :
    C.card ≤ maxEquinumerousIncidenceFree P L := by
  classical
  exact le_maxEquinumerousIncidenceFree (isEquinumerousIncidenceFree_of_isPolarityCoclique hC)

end PolarityGraph

/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/

section ConcreteWitnesses

/-- The cyclic Fano plane `(ZMod 7, FanoCyclicLine)` is a symmetric incidence structure of type
`(7, 3, 1)`. -/
instance instIsSymmetricIncidenceTypeFanoCyclic :
    IsSymmetricIncidenceType (ZMod 7) FanoCyclicLine 7 3 1 := by
  have hcard : Fintype.card (ZMod 7) = Fintype.card FanoCyclicLine := by simp
  have h7 : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  have hsym := IsBlockDesign.isSymmetricIncidenceType (P := ZMod 7) (L := FanoCyclicLine)
    (k := 3) (lam := 1) hcard (by omega) le_rfl
  rwa [h7] at hsym

/-- The cyclic Fano plane fails `IsIncidenceType (ZMod 7) FanoCyclicLine 7 7 3 3 lam` for every
`lam ≠ 1`. -/
theorem not_isIncidenceType_fanoCyclic_of_ne_one {lam : ℕ} (hlam : lam ≠ 1) :
    ¬ IsIncidenceType (ZMod 7) FanoCyclicLine 7 7 3 3 lam := by
  intro h
  obtain ⟨p₁, p₂, hne, heq⟩ := h.exists_pairLineCount_eq
  have h1 : pairLineCount FanoCyclicLine p₁ p₂ = 1 :=
    IsPairwiseBalanced.pairLineCount_eq (P := ZMod 7) (L := FanoCyclicLine) (m := 1) hne
  exact hlam (heq.symm.trans h1)

/-- The cyclic Fano plane fails `IsSymmetricIncidenceType (ZMod 7) FanoCyclicLine 7 3 lam` for
every `lam ≠ 1`. -/
theorem not_isSymmetricIncidenceType_fanoCyclic_of_ne_one {lam : ℕ} (hlam : lam ≠ 1) :
    ¬ IsSymmetricIncidenceType (ZMod 7) FanoCyclicLine 7 3 lam :=
  fun h ↦ not_isIncidenceType_fanoCyclic_of_ne_one hlam h.toIsIncidenceType

/-- The `4`-cycle configuration `(ZMod 4, ZModFourCycleLine)` is a symmetric incidence structure of
type `(4, 2, 1)` that is not a block design, witnessing strict inequality
`2 * (2 - 1) = 2 < 3 = (4 - 1) * 1` in `Configuration.IsIncidenceType.r_mul_pred_le`. -/
instance instIsSymmetricIncidenceTypeZModFourCycle :
    IsSymmetricIncidenceType (ZMod 4) ZModFourCycleLine 4 2 1 where
  card_points := Nat.card_zmod 4
  card_lines := CyclicLine.card_eq 4 zmodFourPairSet
  isTactical := inferInstance
  lam_pos := le_rfl
  pairLineCount_le {p₁ p₂} hne := by
    rw [CyclicLine.pairLineCount_eq, zmodFourPairSet_def]
    revert p₁ p₂ hne; decide
  exists_pairLineCount_eq := ⟨0, 1, by decide, by
    rw [CyclicLine.pairLineCount_eq, zmodFourPairSet_def]; decide⟩
  blockInterCount_le {l₁ l₂} hne := by
    rw [blockInterCount_def, Nat.card_eq_fintype_card]
    have hcard : ∀ s₁ s₂ : ZMod 4, s₁ ≠ s₂ →
        Fintype.card {p : ZMod 4 // p - s₁ ∈ zmodFourPairSet ∧ p - s₂ ∈ zmodFourPairSet} ≤ 1 := by
      rw [zmodFourPairSet_def]; decide
    exact hcard l₁.shift l₂.shift (fun h ↦ hne (CyclicLine.ext h))
  exists_blockInterCount_eq := ⟨⟨0⟩, ⟨1⟩, by decide, by
    rw [blockInterCount_def, Nat.card_eq_fintype_card]
    change Fintype.card {p : ZMod 4 // p - 0 ∈ zmodFourPairSet ∧ p - 1 ∈ zmodFourPairSet} = 1
    rw [zmodFourPairSet_def]; decide⟩

/-- Positive and negative `Configuration.IsIncidenceFree` witnesses on `(ZMod 7, FanoCyclicLine)`:
`{2, 4, 5, 6}` is incidence-free with `{⟨0⟩}`, whereas `{0, 1}` is not. -/
theorem isIncidenceFree_fanoCyclic_and_not :
    IsIncidenceFree (ZMod 7) FanoCyclicLine ({2, 4, 5, 6} : Set (ZMod 7)) {⟨0⟩} ∧
      ¬ IsIncidenceFree (ZMod 7) FanoCyclicLine ({0, 1} : Set (ZMod 7)) {⟨0⟩} := by
  refine ⟨fun p hp l hl ↦ ?_, fun h ↦ ?_⟩
  · rcases Set.mem_singleton_iff.mp hl with rfl
    rw [CyclicLine.mem_iff, fanoDiffSet_def]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  · have h0 : (0 : ZMod 7) ∈ (⟨0⟩ : FanoCyclicLine) := by
      rw [CyclicLine.mem_iff, fanoDiffSet_def]; decide
    exact h 0 (Set.mem_insert 0 _) ⟨0⟩ (Set.mem_singleton _) h0

/-- The complement `{2, 4, 5, 6}` of line `⟨0⟩` in `(ZMod 7, FanoCyclicLine)` is a maximal `2`-arc
(hyperoval). -/
theorem isMaximalArc_fanoCyclic_hyperoval :
    IsMaximalArc (ZMod 7) FanoCyclicLine (({2, 4, 5, 6} : Finset (ZMod 7)) : Set (ZMod 7)) 2 := by
  refine ⟨⟨2, by simp⟩, fun l ↦ ?_⟩
  rw [Nat.card_eq_fintype_card]
  have hcnt : ∀ s : ZMod 7,
      Fintype.card {p : ZMod 7 // p ∈ ({2, 4, 5, 6} : Finset (ZMod 7)) ∧ p - s ∈ fanoDiffSet} = 0 ∨
      Fintype.card {p : ZMod 7 // p ∈ ({2, 4, 5, 6} : Finset (ZMod 7)) ∧ p - s ∈ fanoDiffSet} =
        2 := by
    rw [fanoDiffSet_def]; decide
  simpa only [Finset.mem_coe, CyclicLine.mem_iff] using hcnt l.shift

/-- The triangle `{0, 1, 2}` in `(ZMod 7, FanoCyclicLine)` is not a maximal `n`-arc for any `n : ℕ`
(line `⟨0⟩` meets it in `2` points while line `⟨2⟩` meets it in `1` point). -/
theorem not_isMaximalArc_fanoCyclic_triangle (n : ℕ) :
    ¬ IsMaximalArc (ZMod 7) FanoCyclicLine (({0, 1, 2} : Finset (ZMod 7)) : Set (ZMod 7)) n := by
  intro h
  have h0 : Nat.card {p : ZMod 7 //
      p ∈ (({0, 1, 2} : Finset (ZMod 7)) : Set (ZMod 7)) ∧ p ∈ (⟨0⟩ : FanoCyclicLine)} = 2 := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card {p : ZMod 7 //
      p ∈ ({0, 1, 2} : Finset (ZMod 7)) ∧ p - 0 ∈ fanoDiffSet} = 2
    rw [fanoDiffSet_def]; decide
  have h2 : Nat.card {p : ZMod 7 //
      p ∈ (({0, 1, 2} : Finset (ZMod 7)) : Set (ZMod 7)) ∧ p ∈ (⟨2⟩ : FanoCyclicLine)} = 1 := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card {p : ZMod 7 //
      p ∈ ({0, 1, 2} : Finset (ZMod 7)) ∧ p - 2 ∈ fanoDiffSet} = 1
    rw [fanoDiffSet_def]; decide
  have hc0 := h.2 ⟨0⟩
  have hc2 := h.2 ⟨2⟩
  omega

/-- The pair `{1, 3}` is a polarity coclique of size `2` for `Configuration.fanoPolarity`. -/
theorem isPolarityCoclique_fanoPolarity_pair :
    IsPolarityCoclique fanoPolarity (({1, 3} : Finset (ZMod 7)) : Set (ZMod 7)) := by
  intro p hp q hq
  rw [polarityAdj_iff, fanoPolarity_pointEquiv_apply, CyclicLine.mem_iff, fanoDiffSet_def]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide

/-- Sharp negative witnesses for `Configuration.IsPolarityCoclique` under `fanoPolarity`:
`{0}` is an independent set of `polarityGraph` yet fails `IsPolarityCoclique` (since `0` is
absolute), while `{1, 2}` contains no absolute points yet fails `IsPolarityCoclique` (since `1` and
`2` are adjacent in `polarityGraph`). -/
theorem not_isPolarityCoclique_fanoPolarity_absolute_and_adj :
    ((polarityGraph fanoPolarity isPolarity_fanoPolarity).IsIndepSet ({0} : Set (ZMod 7)) ∧
      ¬ IsPolarityCoclique fanoPolarity ({0} : Set (ZMod 7))) ∧
    ((∀ p ∈ ({1, 2} : Set (ZMod 7)), ¬ IsAbsolutePoint fanoPolarity p) ∧
      ¬ IsPolarityCoclique fanoPolarity ({1, 2} : Set (ZMod 7))) := by
  refine ⟨⟨fun x hx y hy hne ↦
      absurd ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm) hne,
    fun h ↦ ?_⟩, ⟨fun p hp ↦ ?_, fun h ↦ ?_⟩⟩
  · have h0 : polarityAdj fanoPolarity 0 0 := by
      rw [polarityAdj_iff, fanoPolarity_pointEquiv_apply, CyclicLine.mem_iff, fanoDiffSet_def]
      decide
    exact h 0 (Set.mem_singleton 0) 0 (Set.mem_singleton 0) h0
  · rw [isAbsolutePoint_iff, fanoPolarity_pointEquiv_apply, CyclicLine.mem_iff, fanoDiffSet_def]
    rcases hp with rfl | rfl <;> decide
  · have h12 : polarityAdj fanoPolarity 1 2 := by
      rw [polarityAdj_iff, fanoPolarity_pointEquiv_apply, CyclicLine.mem_iff, fanoDiffSet_def]
      decide
    exact h 1 (Set.mem_insert 1 _) 2 (Set.mem_insert_of_mem 1 (Set.mem_singleton 2)) h12

/-- Exact value `Configuration.maxEquinumerousIncidenceFree (ZMod 7) FanoCyclicLine = 2`:
`{1, 3}` realizes size `2` via `fanoPolarity`, while any `3` distinct points in the Fano plane
intersect at least `6` of the `7` lines. -/
theorem maxEquinumerousIncidenceFree_fanoCyclic :
    maxEquinumerousIncidenceFree (ZMod 7) FanoCyclicLine = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, Y, hXY, hcard⟩ :=
      exists_isEquinumerousIncidenceFree_card_eq (ZMod 7) FanoCyclicLine
    have hXYcard : X.card = Y.card := hXY.2
    rw [← hcard]
    by_contra hgt
    push Not at hgt
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card.mp hgt
    let L₁ : Finset FanoCyclicLine := Finset.univ.filter (p₁ ∈ ·)
    let L₂ : Finset FanoCyclicLine := Finset.univ.filter (p₂ ∈ ·)
    let L₃ : Finset FanoCyclicLine := Finset.univ.filter (p₃ ∈ ·)
    have hcardL : ∀ p : ZMod 7, (Finset.univ.filter (p ∈ · : FanoCyclicLine → Prop)).card = 3 :=
      fun p ↦ by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← lineCount]
        exact IsPointRegular.lineCount_eq (L := FanoCyclicLine) (r := 3) p
    have hcardInter : ∀ {a b : ZMod 7}, a ≠ b →
        ((Finset.univ.filter (a ∈ · : FanoCyclicLine → Prop)) ∩
          (Finset.univ.filter (b ∈ · : FanoCyclicLine → Prop))).card = 1 := fun {a b} hab ↦ by
      have heq : (Finset.univ.filter (a ∈ · : FanoCyclicLine → Prop)) ∩
          (Finset.univ.filter (b ∈ · : FanoCyclicLine → Prop)) =
            Finset.univ.filter fun l : FanoCyclicLine ↦ a ∈ l ∧ b ∈ l := by ext l; simp
      rw [heq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← pairLineCount_def]
      exact IsPairwiseBalanced.pairLineCount_eq (P := ZMod 7) (L := FanoCyclicLine) (m := 1) hab
    have hL₁₂ : (L₁ ∪ L₂).card = 5 := by
      have hu := Finset.card_union_add_card_inter L₁ L₂
      rw [hcardL p₁, hcardL p₂, hcardInter h₁₂] at hu
      omega
    have hInt3 : ((L₁ ∪ L₂) ∩ L₃).card ≤ 2 := by
      rw [Finset.union_inter_distrib_right]
      exact (Finset.card_union_le _ _).trans (by rw [hcardInter h₁₃, hcardInter h₂₃])
    have hL₁₂₃ : 6 ≤ (L₁ ∪ L₂ ∪ L₃).card := by
      have hu := Finset.card_union_add_card_inter (L₁ ∪ L₂) L₃
      rw [hL₁₂, hcardL p₃] at hu
      omega
    have hsub : L₁ ∪ L₂ ∪ L₃ ⊆ blocksIntersecting FanoCyclicLine X := by
      intro l hl
      simp only [Finset.mem_union, L₁, L₂, L₃, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      rcases hl with (h | h) | h
      · exact mem_blocksIntersecting.mpr ⟨p₁, hp₁, h⟩
      · exact mem_blocksIntersecting.mpr ⟨p₂, hp₂, h⟩
      · exact mem_blocksIntersecting.mpr ⟨p₃, hp₃, h⟩
    have h6 : 6 ≤ (blocksIntersecting FanoCyclicLine X).card :=
      hL₁₂₃.trans (Finset.card_le_card hsub)
    have hle7 : (blocksIntersecting FanoCyclicLine X).card + Y.card ≤ 7 := by
      have hle := card_blocksIntersecting_add_le_of_isIncidenceFree hXY.1
      rwa [CyclicLine.fintypeCard_eq] at hle
    omega
  · have h2 := card_le_maxEquinumerousIncidenceFree_of_isPolarityCoclique
      isPolarityCoclique_fanoPolarity_pair
    have hcard13 : ({1, 3} : Finset (ZMod 7)).card = 2 := by decide
    rwa [hcard13] at h2

end ConcreteWitnesses

end Configuration

end
