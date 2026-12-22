module

public import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangle

import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness

/-!
# Ovoid and Spread Colorings, Glynn–Butler Bound, and Symplectic Quadrangle `W(2)`

Ovoid and spread independence/coloring characterizations on generalized quadrangles
$\mathrm{GQ}(s, t)$, Butler's chromatic lower bound, the Glynn–Butler strict half-size ovoid
intersection bound on $\mathrm{GQ}(q, q)$ (both in `ℕ` and as `< 1 / 2` in `ℚ`), and the
$\mathbb{F}_2$-linear construction of the self-dual symplectic generalized quadrangle $W(2)$ of
order $(2, 2)$ inside `BlockIncidence` with its six $5$-element ovoids and sharp Butler and
Glynn–Butler properties.

## Main declarations

- `IsGeneralizedQuadrangle.card_le_of_isIndepSet`,
  `IsGeneralizedQuadrangle.isNIndepSet_iff_isOvoid`,
  `IsGeneralizedQuadrangle.colorable_collinearityGraph_iff_exists_ovoid_partition`,
  `IsGeneralizedQuadrangle.lt_chromaticNumber_collinearityGraph_of_butlerOddOvoidInter`,
  `IsGeneralizedQuadrangle.card_eq_of_isSpread`,
  `IsGeneralizedQuadrangle.colorable_compl_iff_exists_isSpread`,
  `IsGeneralizedQuadrangle.mul_card_inter_lt_card_of_glynnButlerOvoidBound`,
  `IsGeneralizedQuadrangle.div_card_inter_lt_one_half_of_glynnButlerOvoidBound`: ovoid and spread
  cardinality/coloring characterizations, Butler's obstruction, and the Glynn–Butler bound.
- `BlockIncidence.symplecticFormF2`, `BlockIncidence.isAlt_symplecticFormF2`,
  `BlockIncidence.nondegenerate_symplecticFormF2`, `BlockIncidence.symplecticW2PointEquiv`,
  `BlockIncidence.symplecticW2Subspace`, `BlockIncidence.IsTotallyIsotropicPlane`,
  `BlockIncidence.symplecticW2LineEquiv`: alternating nondegenerate bilinear form on
  `Fin 4 → ZMod 2` and point/totally-isotropic-plane equivalences.
- `BlockIncidence.symplecticW2Lines`, `BlockIncidence.collinear_symplecticW2Lines_iff`,
  `BlockIncidence.instIsGeneralizedQuadrangleSymplecticW2`, `BlockIncidence.symplecticW2Duality`,
  `BlockIncidence.isPolarity_symplecticW2Duality`, `BlockIncidence.symplecticW2Ovoid`,
  `BlockIncidence.isOvoid_symplecticW2Lines_iff`, `BlockIncidence.symplecticW2OvoidEquiv`,
  `BlockIncidence.card_ovoids_symplecticW2Lines`,
  `BlockIncidence.butlerOddOvoidInter_symplecticW2Lines`,
  `BlockIncidence.glynnButlerOvoidBound_symplecticW2Lines`,
  `BlockIncidence.not_glynnButlerOvoidBound_one_symplecticW2Lines`,
  `BlockIncidence.not_glynnButlerOvoidBound_zero_symplecticW2Lines`: `W(2)` as a self-dual
  `GQ(2, 2)` with a configuration polarity, its `6` ovoids, and sharp Butler and Glynn–Butler
  bounds.
-/

@[expose] public section

namespace IsGeneralizedQuadrangle
open BlockIncidence
variable {P L : Type*} [Fintype L] {blocks : L → Finset P} {s t : ℕ}

/-- Double-counting incidence identity `∑ l, #(I ∩ blocks l) = #I * (t + 1)` on `GQ(s, t)`. -/
lemma sum_card_inter_lines_eq [DecidableEq P] [hQ : IsGeneralizedQuadrangle blocks s t]
    (I : Finset P) : ∑ l : L, (I ∩ blocks l).card = I.card * (t + 1) := by
  calc ∑ l : L, (I ∩ blocks l).card
      = ∑ l : L, ∑ x ∈ I, if x ∈ blocks l then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
    _ = ∑ x ∈ I, ∑ l : L, if x ∈ blocks l then 1 else 0 := Finset.sum_comm
    _ = ∑ x ∈ I, (pointPencil blocks x).card :=
        Finset.sum_congr rfl fun x _ ↦ (card_pointPencil_eq_sum_ite blocks x).symm
    _ = I.card * (t + 1) := by simp [hQ.card_pointPencil]

/-- Every independent set `I` of `collinearityGraph blocks` satisfies `#I ≤ s * t + 1`. -/
theorem card_le_of_isIndepSet [IsGeneralizedQuadrangle blocks s t] {I : Finset P}
    (hI : (collinearityGraph blocks).IsIndepSet (I : Set P)) : I.card ≤ s * t + 1 := by
  classical
  have hsum := sum_card_inter_lines_eq (blocks := blocks) (s := s) (t := t) I
  have hle : ∑ l : L, (I ∩ blocks l).card ≤ Fintype.card L :=
    (Finset.sum_le_sum fun l _ ↦ card_inter_line_le_one_of_isIndepSet hI l).trans (by simp)
  rw [hsum, card_lines_eq (blocks := blocks) (s := s) (t := t)] at hle
  exact Nat.le_of_mul_le_mul_right (by linarith : I.card * (t + 1) ≤ (s * t + 1) * (t + 1))
    (by omega)

/-- Every ovoid `O` of `GQ(s, t)` has cardinality `s * t + 1`. -/
theorem card_eq_of_isOvoid [IsGeneralizedQuadrangle blocks s t] {O : Finset P}
    (hO : IsOvoid blocks O) : O.card = s * t + 1 := by
  classical
  have hsum := sum_card_inter_lines_eq (blocks := blocks) (s := s) (t := t) O
  rw [Finset.sum_congr rfl (fun l _ ↦ (isOvoid_iff_card blocks O).mp hO l), Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one,
    card_lines_eq (blocks := blocks) (s := s) (t := t)] at hsum
  exact Nat.eq_of_mul_eq_mul_right (by omega)
    (by linarith : O.card * (t + 1) = (s * t + 1) * (t + 1))

/-- `O` is an `(s * t + 1)`-independent set of `collinearityGraph blocks` iff `O` is an ovoid. -/
theorem isNIndepSet_iff_isOvoid [IsGeneralizedQuadrangle blocks s t] (O : Finset P) :
    (collinearityGraph blocks).IsNIndepSet (s * t + 1) O ↔ IsOvoid blocks O := by
  classical
  refine ⟨fun hC ↦ (isOvoid_iff_card blocks O).mpr fun l ↦ ?_,
    fun hO ↦ ⟨isIndepSet_of_isOvoid hO, card_eq_of_isOvoid (blocks := blocks) (s := s) (t := t) hO⟩⟩
  rw [SimpleGraph.isNIndepSet_iff] at hC
  have hle := card_inter_line_le_one_of_isIndepSet hC.1 l
  by_contra hne1
  have hsum_lt : ∑ l' : L, (O ∩ blocks l').card < ∑ _l' : L, 1 :=
    Finset.sum_lt_sum (fun l' _ ↦ card_inter_line_le_one_of_isIndepSet hC.1 l')
      ⟨l, Finset.mem_univ l, by omega⟩
  have hsum_eq := sum_card_inter_lines_eq (blocks := blocks) (s := s) (t := t) O
  rw [hC.2] at hsum_eq
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    card_lines_eq (blocks := blocks) (s := s) (t := t)] at hsum_lt
  linarith

/-- `(collinearityGraph blocks).indepNum = s * t + 1` iff `blocks` admits an ovoid. -/
theorem indepNum_collinearityGraph_eq_iff_exists_isOvoid [IsGeneralizedQuadrangle blocks s t] :
    (collinearityGraph blocks).indepNum = s * t + 1 ↔ ∃ O : Finset P, IsOvoid blocks O := by
  have : Finite P := finite_points (blocks := blocks) (s := s) (t := t)
  rw [← SimpleGraph.cliqueNum_compl]
  refine ⟨fun hcl ↦ ?_, fun ⟨O, hO⟩ ↦ ?_⟩
  · obtain ⟨O, hO⟩ := (collinearityGraph blocks)ᶜ.exists_isNClique_cliqueNum
    rw [hcl, (collinearityGraph blocks).isNClique_compl,
      isNIndepSet_iff_isOvoid (blocks := blocks) (s := s) (t := t)] at hO
    exact ⟨O, hO⟩
  · have hs := (collinearityGraph blocks).isNClique_compl.mpr
      ((isNIndepSet_iff_isOvoid (blocks := blocks) (s := s) (t := t) O).mpr hO)
    refine le_antisymm ?_ (hs.card_eq ▸ hs.isClique.card_le_cliqueNum)
    obtain ⟨I, hI⟩ := (collinearityGraph blocks)ᶜ.exists_isNClique_cliqueNum
    exact hI.card_eq ▸ card_le_of_isIndepSet (blocks := blocks) (s := s) (t := t)
      ((collinearityGraph blocks).isClique_compl.mp hI.isClique)

/-- `(collinearityGraph blocks).Colorable (s + 1)` iff `P` partitions into `s + 1` disjoint
ovoids. -/
theorem colorable_collinearityGraph_iff_exists_ovoid_partition
    [IsGeneralizedQuadrangle blocks s t] :
    (collinearityGraph blocks).Colorable (s + 1) ↔
      ∃ O : Fin (s + 1) → Finset P, (∀ i : Fin (s + 1), IsOvoid blocks (O i)) ∧
        (∀ i j : Fin (s + 1), i ≠ j → Disjoint (O i) (O j)) ∧ (⋃ i, (O i : Set P)) = Set.univ := by
  classical
  have : Finite P := finite_points (blocks := blocks) (s := s) (t := t)
  cases nonempty_fintype P
  constructor
  · rintro ⟨c⟩
    let O : Fin (s + 1) → Finset P := fun i ↦ Finset.univ.filter (c · = i)
    have hbi : Finset.univ.biUnion O = Finset.univ := by ext x; simp [O]
    have hind : ∀ i, (collinearityGraph blocks).IsIndepSet (O i : Set P) := fun i x hx y hy _ hadj ↦
      c.valid hadj ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hdisj := Set.pairwiseDisjoint_filter c (Finset.univ : Finset (Fin (s + 1))) Finset.univ
    have hsum_card : ∑ i : Fin (s + 1), (O i).card = (s + 1) * (s * t + 1) := by
      have hc := congrArg Finset.card hbi
      rwa [Finset.card_biUnion hdisj, Finset.card_univ,
        card_points_eq (blocks := blocks) (s := s) (t := t)] at hc
    refine ⟨O, fun i ↦ (isNIndepSet_iff_isOvoid (blocks := blocks) (s := s) (t := t) _).mp
      ⟨hind i, ?_⟩, fun i j hij ↦ hdisj (Finset.mem_univ i) (Finset.mem_univ j) hij,
      by ext x; simp [O]⟩
    have hle_i := card_le_of_isIndepSet (blocks := blocks) (s := s) (t := t) (hind i)
    by_contra hne
    have hsum_lt : ∑ j : Fin (s + 1), (O j).card < ∑ _j : Fin (s + 1), (s * t + 1) :=
      Finset.sum_lt_sum (fun j _ ↦ card_le_of_isIndepSet (blocks := blocks) (s := s) (t := t)
        (hind j)) ⟨i, Finset.mem_univ i, by omega⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt; omega
  · rintro ⟨O, hO, _, huniv⟩
    choose col hcol using fun x : P ↦ Set.mem_iUnion.mp (huniv ▸ Set.mem_univ x)
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro x y hadj h_eq
    exact isIndepSet_of_isOvoid (hO (col y)) (h_eq ▸ hcol x) (hcol y) hadj.ne hadj

/-- Chromatic-number form of `colorable_collinearityGraph_iff_exists_ovoid_partition`. -/
theorem chromaticNumber_collinearityGraph_eq_iff_exists_ovoid_partition
    [hQ : IsGeneralizedQuadrangle blocks s t] :
    (collinearityGraph blocks).chromaticNumber = s + 1 ↔
      ∃ O : Fin (s + 1) → Finset P, (∀ i : Fin (s + 1), IsOvoid blocks (O i)) ∧
        (∀ i j : Fin (s + 1), i ≠ j → Disjoint (O i) (O j)) ∧ (⋃ i, (O i : Set P)) = Set.univ := by
  obtain ⟨l₀, _⟩ := hQ.lines_nonempty
  have hcl := isNClique_lines (blocks := blocks) (s := s) (t := t) l₀
  have hle : (s + 1 : ℕ∞) ≤ (collinearityGraph blocks).chromaticNumber := by
    simpa [hcl.card_eq] using hcl.isClique.card_le_chromaticNumber
  rw [← colorable_collinearityGraph_iff_exists_ovoid_partition (blocks := blocks) (s := s) (t := t),
    ← (collinearityGraph blocks).chromaticNumber_le_iff_colorable (n := s + 1)]
  push_cast; rw [le_antisymm_iff, and_iff_left hle]

/-- **Butler's Obstruction**: `ButlerOddOvoidInter blocks` and `0 < s` forbid `(s + 1)`-coloring of
`collinearityGraph blocks`. -/
theorem not_colorable_collinearityGraph_of_butlerOddOvoidInter
    [IsGeneralizedQuadrangle blocks s t] (hs : 0 < s) (hodd : ButlerOddOvoidInter blocks) :
    ¬ (collinearityGraph blocks).Colorable (s + 1) := by
  rw [colorable_collinearityGraph_iff_exists_ovoid_partition (blocks := blocks) (s := s) (t := t)]
  rintro ⟨O, hO, hdisj, huniv⟩
  have hne_i : ∀ i : Fin (s + 1), (O i).Nonempty := fun i ↦ Finset.card_pos.mp
    (by rw [card_eq_of_isOvoid (blocks := blocks) (s := s) (t := t) (hO i)]; omega)
  have hinj : Function.Injective (fun i : Fin (s + 1) ↦ (O i : Set P)) := fun i j hij ↦ by
    by_contra hne
    obtain ⟨x, hx⟩ := hne_i i
    exact Finset.disjoint_left.mp (hdisj i j hne) hx (Finset.coe_inj.mp hij ▸ hx)
  have hP' : Setoid.IsPartition (Set.range (fun i : Fin (s + 1) ↦ (O i : Set P))) :=
    ⟨fun ⟨i, hi⟩ ↦ let ⟨x, hx⟩ := hne_i i; Set.notMem_empty x (hi ▸ hx),
     fun x ↦ by
       obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (huniv ▸ Set.mem_univ x)
       refine ⟨(O i : Set P), ⟨⟨i, rfl⟩, hxi⟩, ?_⟩
       rintro B ⟨⟨j, rfl⟩, hxj⟩
       by_contra hne_B
       exact Finset.disjoint_left.mp (hdisj j i (fun h ↦ hne_B (h ▸ rfl))) hxj hxi⟩
  exact not_exists_ovoid_partition_of_butlerOddOvoidInter hodd hP'
    ⟨_, ⟨⟨0, by omega⟩, rfl⟩, _, ⟨⟨1, by omega⟩, rfl⟩, hinj.ne (by simp [Fin.ext_iff])⟩
    (by rintro B ⟨i, rfl⟩; exact ⟨O i, hO i, rfl⟩)

/-- **Butler's Chromatic Lower Bound**: `ButlerOddOvoidInter blocks` and `0 < s` imply
`(s + 1 : ℕ∞) < (collinearityGraph blocks).chromaticNumber`. -/
theorem lt_chromaticNumber_collinearityGraph_of_butlerOddOvoidInter
    [hQ : IsGeneralizedQuadrangle blocks s t] (hs : 0 < s) (hodd : ButlerOddOvoidInter blocks) :
    (s + 1 : ℕ∞) < (collinearityGraph blocks).chromaticNumber := by
  obtain ⟨l₀, _⟩ := hQ.lines_nonempty
  have hcl := isNClique_lines (blocks := blocks) (s := s) (t := t) l₀
  have hle : (s + 1 : ℕ∞) ≤ (collinearityGraph blocks).chromaticNumber := by
    simpa [hcl.card_eq] using hcl.isClique.card_le_chromaticNumber
  refine lt_of_le_of_ne hle fun heq ↦
    not_colorable_collinearityGraph_of_butlerOddOvoidInter (blocks := blocks) (s := s) (t := t)
      hs hodd ?_
  rw [← (collinearityGraph blocks).chromaticNumber_le_iff_colorable (n := s + 1)]
  push_cast; exact heq.symm.le

/-- Every spread `S` of `GQ(s, t)` has cardinality `#S = s * t + 1`. -/
theorem card_eq_of_isSpread [hQ : IsGeneralizedQuadrangle blocks s t] {S : Finset L}
    (hS : IsSpread blocks S) : S.card = s * t + 1 := by
  classical
  have : Finite P := finite_points (blocks := blocks) (s := s) (t := t)
  cases nonempty_fintype P
  have hbi : S.biUnion blocks = Finset.univ := Finset.ext fun x ↦ by
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact let ⟨l, ⟨hlS, hxl⟩, _⟩ := hS x; ⟨l, hlS, hxl⟩
  have hdisj : Set.PairwiseDisjoint (S : Set L) blocks := fun l₁ hl₁ l₂ hl₂ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ((hS x).unique ⟨hl₁, hx₁⟩ ⟨hl₂, hx₂⟩)
  have hcard := congrArg Finset.card hbi
  rw [Finset.card_biUnion hdisj, Finset.card_univ,
    card_points_eq (blocks := blocks) (s := s) (t := t),
    Finset.sum_const_nat (fun l _ ↦ hQ.card_lines l)] at hcard
  exact Nat.eq_of_mul_eq_mul_right (by omega)
    (by linarith : S.card * (s + 1) = (s * t + 1) * (s + 1))

/-- Every proper `c`-coloring of `(collinearityGraph blocks)ᶜ` satisfies `s * t + 1 ≤ c`. -/
lemma le_of_colorable_compl [hQ : IsGeneralizedQuadrangle blocks s t] {c : ℕ}
    (hc : (collinearityGraph blocks)ᶜ.Colorable c) : s * t + 1 ≤ c := by
  classical
  have : Finite P := finite_points (blocks := blocks) (s := s) (t := t)
  cases nonempty_fintype P
  rcases hc with ⟨col⟩
  let C : Fin c → Finset P := fun i ↦ Finset.univ.filter (col · = i)
  have hcl : ∀ i : Fin c, (collinearityGraph blocks).IsClique (C i : Set P) := by
    intro i x hx y hy hxy; by_contra hnot
    exact col.valid ⟨hxy, hnot⟩ ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hle_i : ∀ i : Fin c, (C i).card ≤ s + 1 := fun i ↦
    let ⟨l, hsub⟩ := exists_subset_lines_of_isClique (blocks := blocks) (s := s) (t := t) (hcl i)
    (Finset.card_le_card hsub).trans (hQ.card_lines l).le
  have hc_bi := congrArg Finset.card (show Finset.univ.biUnion C = Finset.univ by ext x; simp [C])
  have hdisj := Set.pairwiseDisjoint_filter col (Finset.univ : Finset (Fin c)) Finset.univ
  rw [Finset.card_biUnion hdisj, Finset.card_univ,
    card_points_eq (blocks := blocks) (s := s) (t := t)] at hc_bi
  have hsum_le : ∑ i : Fin c, (C i).card ≤ c * (s + 1) :=
    (Finset.sum_le_sum fun i _ ↦ hle_i i).trans (by simp)
  exact Nat.le_of_mul_le_mul_right (by linarith : (s * t + 1) * (s + 1) ≤ c * (s + 1)) (by omega)

/-- `(collinearityGraph blocks)ᶜ.Colorable (s * t + 1)` iff `blocks` admits a spread. -/
theorem colorable_compl_iff_exists_isSpread [hQ : IsGeneralizedQuadrangle blocks s t] :
    (collinearityGraph blocks)ᶜ.Colorable (s * t + 1) ↔ ∃ S : Finset L, IsSpread blocks S := by
  classical
  have : Finite P := finite_points (blocks := blocks) (s := s) (t := t)
  cases nonempty_fintype P
  constructor
  · rintro ⟨col⟩
    let C : Fin (s * t + 1) → Finset P := fun i ↦ Finset.univ.filter (col · = i)
    have hcl : ∀ i, (collinearityGraph blocks).IsClique (C i : Set P) := fun i x hx y hy hxy ↦ by
      by_contra hnot
      exact col.valid ⟨hxy, hnot⟩
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    have hle_i : ∀ i, (C i).card ≤ s + 1 := fun i ↦
      let ⟨l, hsub⟩ := exists_subset_lines_of_isClique (blocks := blocks) (s := s) (t := t) (hcl i)
      (Finset.card_le_card hsub).trans (hQ.card_lines l).le
    have hsum_eq : ∑ i : Fin (s * t + 1), (C i).card = (s + 1) * (s * t + 1) := by
      have hc_bi := congrArg Finset.card
        (show Finset.univ.biUnion C = Finset.univ by ext x; simp [C])
      have hdisj :=
        Set.pairwiseDisjoint_filter col (Finset.univ : Finset (Fin (s * t + 1))) Finset.univ
      rwa [Finset.card_biUnion hdisj, Finset.card_univ,
        card_points_eq (blocks := blocks) (s := s) (t := t)] at hc_bi
    have hNcl : ∀ i, (collinearityGraph blocks).IsNClique (s + 1) (C i) := fun i ↦ by
      refine ⟨hcl i, ?_⟩
      have hi := hle_i i; by_contra hne
      have hsum_lt : ∑ j : Fin (s * t + 1), (C j).card < ∑ _j : Fin (s * t + 1), (s + 1) :=
        Finset.sum_lt_sum (fun j _ ↦ hle_i j) ⟨i, Finset.mem_univ i, by omega⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
      linarith
    choose l hl using fun i ↦
      (isNClique_collinearityGraph_iff (blocks := blocks) (s := s) (t := t) (C i)).mp (hNcl i)
    refine ⟨Finset.univ.image l, fun x ↦ ⟨l (col x),
      ⟨Finset.mem_image_of_mem l (Finset.mem_univ _), by rw [← hl (col x)]; simp [C]⟩, ?_⟩⟩
    rintro m ⟨hmS, hxm⟩
    rcases Finset.mem_image.mp hmS with ⟨j, _, rfl⟩
    rw [← hl j] at hxm; rw [(Finset.mem_filter.mp hxm).2]
  · rintro ⟨S, hS⟩
    choose col hcol using fun x : P ↦
      let ⟨l, ⟨hlS, hxl⟩, _⟩ := hS x; (⟨⟨l, hlS⟩, hxl⟩ : ∃ l : S, x ∈ blocks l.val)
    have hc : (collinearityGraph blocks)ᶜ.Colorable (Fintype.card S) := by
      refine (SimpleGraph.Coloring.mk col ?_).colorable
      intro x y hadj h_eq
      rw [SimpleGraph.compl_adj] at hadj
      exact hadj.2 ((collinearityGraph_adj blocks x y).mpr
        ⟨hadj.1, (col y).val, h_eq ▸ hcol x, hcol y⟩)
    rwa [Fintype.card_coe, card_eq_of_isSpread (blocks := blocks) (s := s) (t := t) hS] at hc

/-- Chromatic-number characterization of spread existence on `(collinearityGraph blocks)ᶜ`. -/
theorem chromaticNumber_compl_eq_iff_exists_isSpread [IsGeneralizedQuadrangle blocks s t] :
    (collinearityGraph blocks)ᶜ.chromaticNumber = s * t + 1 ↔
      ∃ S : Finset L, IsSpread blocks S := by
  have hle : (s * t + 1 : ℕ∞) ≤ (collinearityGraph blocks)ᶜ.chromaticNumber := by
    rcases eq_or_ne (collinearityGraph blocks)ᶜ.chromaticNumber ⊤ with htop | hne
    · simp [htop]
    · have hle_nat : ((s * t + 1 : ℕ) : ℕ∞) ≤
          (((collinearityGraph blocks)ᶜ.chromaticNumber.toNat : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr (le_of_colorable_compl (blocks := blocks) (s := s) (t := t)
          ((collinearityGraph blocks)ᶜ.colorable_of_chromaticNumber_ne_top hne))
      rwa [ENat.natCast_toNat hne] at hle_nat
  rw [← colorable_compl_iff_exists_isSpread (blocks := blocks) (s := s) (t := t),
    ← (collinearityGraph blocks)ᶜ.chromaticNumber_le_iff_colorable (n := s * t + 1)]
  push_cast; rw [le_antisymm_iff, and_iff_left hle]

/-- **Glynn–Butler Strict Half-Size Bound**: on `GQ(q, q)`, `GlynnButlerOvoidBound blocks q` implies
`2 * #(O₁ ∩ O₂) < #O₁` for distinct ovoids `O₁ ≠ O₂`. -/
theorem mul_card_inter_lt_card_of_glynnButlerOvoidBound [DecidableEq P] {q : ℕ}
    [IsGeneralizedQuadrangle blocks q q] (hgb : GlynnButlerOvoidBound blocks q)
    {O₁ O₂ : Finset P} (hO₁ : IsOvoid blocks O₁) (hO₂ : IsOvoid blocks O₂) (hne : O₁ ≠ O₂) :
    2 * (O₁ ∩ O₂).card < O₁.card := by
  have hmul : 2 * (O₁ ∩ O₂).card ≤ q * (q - 1) :=
    (Nat.mul_le_mul_left 2 ((glynnButlerOvoidBound_iff_card blocks q).mp hgb hO₁ hO₂ hne)).trans
      (Nat.mul_div_le (q * (q - 1)) 2)
  have hlt : q * (q - 1) < q * q + 1 := by
    rcases q with _ | q
    · simp
    · simp only [Nat.add_sub_cancel]; nlinarith
  have hcard := card_eq_of_isOvoid (blocks := blocks) (s := q) (t := q) hO₁
  omega

/-- **Glynn–Butler Rational Half-Size Bound**: on `GQ(q, q)`, `GlynnButlerOvoidBound blocks q`
implies `((O₁ ∩ O₂).card : ℚ) / (O₁.card : ℚ) < 1 / 2` for distinct ovoids `O₁ ≠ O₂` (where
`O₁.card = q * q + 1 > 0`). -/
theorem div_card_inter_lt_one_half_of_glynnButlerOvoidBound [DecidableEq P] {q : ℕ}
    [IsGeneralizedQuadrangle blocks q q] (hgb : GlynnButlerOvoidBound blocks q)
    {O₁ O₂ : Finset P} (hO₁ : IsOvoid blocks O₁) (hO₂ : IsOvoid blocks O₂) (hne : O₁ ≠ O₂) :
    ((O₁ ∩ O₂).card : ℚ) / (O₁.card : ℚ) < 1 / 2 := by
  have hlt := mul_card_inter_lt_card_of_glynnButlerOvoidBound (blocks := blocks) hgb hO₁ hO₂ hne
  have hpos_nat : 0 < O₁.card := by
    rw [card_eq_of_isOvoid (blocks := blocks) (s := q) (t := q) hO₁]; omega
  have hpos : (0 : ℚ) < (O₁.card : ℚ) := Nat.cast_pos.mpr hpos_nat
  have hlt_rat : (2 : ℚ) * ((O₁ ∩ O₂).card : ℚ) < (O₁.card : ℚ) := by exact_mod_cast hlt
  rw [div_lt_div_iff₀ hpos two_pos]
  linarith

end IsGeneralizedQuadrangle

namespace BlockIncidence
section SymplecticQuadrangleW2

/-- Canonical alternating bilinear form `x₀y₁ + x₁y₀ + x₂y₃ + x₃y₂` on `Fin 4 → ZMod 2`. -/
def symplecticFormF2 : LinearMap.BilinForm (ZMod 2) (Fin 4 → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun x y ↦ x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y z ↦ by simp only [Pi.add_apply]; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Coordinate formula for the standard alternating form `BlockIncidence.symplecticFormF2`. -/
@[simp, grind =] lemma symplecticFormF2_apply (x y : Fin 4 → ZMod 2) :
    symplecticFormF2 x y = x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 := rfl

/-- `symplecticFormF2` is alternating (`B(x, x) = 0`). -/
theorem isAlt_symplecticFormF2 : symplecticFormF2.IsAlt := fun x ↦ by
  simp only [symplecticFormF2_apply]
  rw [mul_comm (x 1) (x 0), mul_comm (x 3) (x 2), CharTwo.add_self_eq_zero, zero_add,
    CharTwo.add_self_eq_zero]

/-- Symmetry of `symplecticFormF2` over `ZMod 2`. -/
lemma symplecticFormF2_comm (x y : Fin 4 → ZMod 2) :
    symplecticFormF2 x y = symplecticFormF2 y x := by simp only [symplecticFormF2_apply]; ring

/-- Every nonzero vector in `Fin 4 → ZMod 2` pairs nontrivially with some vector under
`symplecticFormF2`. -/
theorem exists_symplecticFormF2_ne_zero {x : Fin 4 → ZMod 2} (hx : x ≠ 0) :
    ∃ y : Fin 4 → ZMod 2, symplecticFormF2 x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  fin_cases i
  · exact ⟨Pi.single 1 1, by simpa [symplecticFormF2_apply] using hi⟩
  · exact ⟨Pi.single 0 1, by simpa [symplecticFormF2_apply] using hi⟩
  · exact ⟨Pi.single 3 1, by simpa [symplecticFormF2_apply] using hi⟩
  · exact ⟨Pi.single 2 1, by simpa [symplecticFormF2_apply] using hi⟩

/-- `symplecticFormF2` is nondegenerate on `Fin 4 → ZMod 2`. -/
theorem nondegenerate_symplecticFormF2 : symplecticFormF2.Nondegenerate :=
  ⟨fun x hx ↦ by
     by_contra hne; obtain ⟨y, hy⟩ := exists_symplecticFormF2_ne_zero hne; exact hy (hx y),
   fun y hy ↦ by
     by_contra hne; obtain ⟨x, hx⟩ := exists_symplecticFormF2_ne_zero hne
     rw [symplecticFormF2_comm] at hx; exact hx (hy x)⟩

/-- Binary coordinate vector in `(Fin 4 → ZMod 2) \ {0}` encoding `x.val + 1` for `x : Fin 15`. -/
def symplecticW2Vec (x : Fin 15) (k : Fin 4) : ZMod 2 :=
  if Nat.testBit (x.val + 1) k.val then 1 else 0

/-- Coordinate evaluation of `BlockIncidence.symplecticW2Vec`. -/
@[simp, grind =] lemma symplecticW2Vec_apply (x : Fin 15) (k : Fin 4) :
    symplecticW2Vec x k = if Nat.testBit (x.val + 1) k.val then 1 else 0 := rfl

/-- Binary valuation `∑ k, 2^k * (v k).val ∈ {0, ..., 15}` of `v : Fin 4 → ZMod 2`. -/
def symplecticW2Nat (v : Fin 4 → ZMod 2) : ℕ :=
  (v 0).val + 2 * (v 1).val + 4 * (v 2).val + 8 * (v 3).val

/-- Canonical bijection between `Fin 15` and nonzero vectors in `Fin 4 → ZMod 2`. -/
def symplecticW2PointEquiv : Fin 15 ≃ {v : Fin 4 → ZMod 2 // v ≠ 0} where
  toFun x := ⟨symplecticW2Vec x, by revert x; decide⟩
  invFun v := ⟨symplecticW2Nat v.val - 1, by
    have hpos : 0 < symplecticW2Nat v.val :=
      (by decide : ∀ w : Fin 4 → ZMod 2, w ≠ 0 → 0 < symplecticW2Nat w) v.val v.property
    have hle : symplecticW2Nat v.val ≤ 15 :=
      (by decide : ∀ w : Fin 4 → ZMod 2, symplecticW2Nat w ≤ 15) v.val
    omega⟩
  left_inv x := by ext; dsimp; revert x; decide
  right_inv v := by rcases v with ⟨v, hv⟩; ext k; dsimp; revert v hv k; decide

/-- The underlying nonzero vector of `BlockIncidence.symplecticW2PointEquiv x` is
`BlockIncidence.symplecticW2Vec x`. -/
@[simp, grind =] lemma coe_symplecticW2PointEquiv_apply (x : Fin 15) :
    (symplecticW2PointEquiv x : Fin 4 → ZMod 2) = symplecticW2Vec x := rfl

/-- Plücker incidence operator on `Fin 4 → ZMod 2` cutting out the `l`-th totally isotropic
plane. -/
def symplecticW2PluckerFun (l : Fin 15) (x : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 :=
  let p02 := symplecticW2Vec l 0; let p13 := symplecticW2Vec l 1
  let p03 := symplecticW2Vec l 2; let p12 := symplecticW2Vec l 3
  let p01 := p02 * p13 + p03 * p12
  fun | 0 => x 0 * p12 + x 1 * p02 + x 2 * p01 | 1 => x 0 * p13 + x 1 * p03 + x 3 * p01
      | 2 => x 0 * p01 + x 2 * p03 + x 3 * p02 | 3 => x 1 * p01 + x 2 * p13 + x 3 * p12

/-- Bundled `ZMod 2`-linear Plücker operator `symplecticW2PluckerFun`. -/
def symplecticW2PluckerMap (l : Fin 15) : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun := symplecticW2PluckerFun l
  map_add' x y := by
    ext i; fin_cases i <;> simp only [symplecticW2PluckerFun, Pi.add_apply] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp only [symplecticW2PluckerFun, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
      <;> ring

/-- The `l`-th totally isotropic `2`-dimensional subspace of `Fin 4 → ZMod 2`. -/
def symplecticW2Subspace (l : Fin 15) : Submodule (ZMod 2) (Fin 4 → ZMod 2) :=
  LinearMap.ker (symplecticW2PluckerMap l)

/-- A vector `x` belongs to `BlockIncidence.symplecticW2Subspace l` iff it lies in the kernel of
`BlockIncidence.symplecticW2PluckerFun l`. -/
@[simp, grind =] lemma mem_symplecticW2Subspace_iff (l : Fin 15) (x : Fin 4 → ZMod 2) :
    x ∈ symplecticW2Subspace l ↔ symplecticW2PluckerFun l x = 0 := Iff.rfl

/-- Predicate asserting that `W ≤ (Fin 4 → ZMod 2)` is a `2`-dimensional totally isotropic plane. -/
def IsTotallyIsotropicPlane (W : Submodule (ZMod 2) (Fin 4 → ZMod 2)) : Prop :=
  Module.finrank (ZMod 2) W = 2 ∧ ∀ u ∈ W, ∀ v ∈ W, symplecticFormF2 u v = 0

/-- Characterization of `BlockIncidence.IsTotallyIsotropicPlane` by dimension `2` and vanishing of
`BlockIncidence.symplecticFormF2` on `W`. -/
@[simp, grind =] lemma isTotallyIsotropicPlane_iff (W : Submodule (ZMod 2) (Fin 4 → ZMod 2)) :
    IsTotallyIsotropicPlane W ↔
      Module.finrank (ZMod 2) W = 2 ∧ ∀ u ∈ W, ∀ v ∈ W, symplecticFormF2 u v = 0 := Iff.rfl

/-- Negative witness: the zero subspace `⊥` is not a totally isotropic plane. -/
theorem not_isTotallyIsotropicPlane_bot :
    ¬ IsTotallyIsotropicPlane (⊥ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) := by
  simp [isTotallyIsotropicPlane_iff]

/-- Negative witness: the ambient space `⊤` is not totally isotropic under `symplecticFormF2`. -/
theorem not_isTotallyIsotropicPlane_top :
    ¬ IsTotallyIsotropicPlane (⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) := by
  intro h
  have h01 := h.2 (Pi.single 0 1) trivial (Pi.single 1 1) trivial
  revert h01; decide

/-- Boolean Plücker incidence test for `W(2)`. -/
def symplecticW2Incident (x l : Fin 15) : Bool :=
  symplecticW2PluckerFun l (symplecticW2Vec x) 0 == 0 &&
  symplecticW2PluckerFun l (symplecticW2Vec x) 1 == 0 &&
  symplecticW2PluckerFun l (symplecticW2Vec x) 2 == 0 &&
  symplecticW2PluckerFun l (symplecticW2Vec x) 3 == 0

/-- Indexed line family of the symplectic generalized quadrangle `W(2)` on `Fin 15`. -/
def symplecticW2Lines (l : Fin 15) : Finset (Fin 15) :=
  Finset.univ.filter (symplecticW2Incident · l)

/-- Definitional unfolding of `BlockIncidence.symplecticW2Lines`. -/
lemma symplecticW2Lines_def (l : Fin 15) :
    symplecticW2Lines l = Finset.univ.filter (symplecticW2Incident · l) := rfl

/-- Membership in `BlockIncidence.symplecticW2Lines l` is equivalent to
`BlockIncidence.symplecticW2Incident x l = true`. -/
@[simp, grind =] lemma mem_symplecticW2Lines (x l : Fin 15) :
    x ∈ symplecticW2Lines l ↔ symplecticW2Incident x l = true := by simp [symplecticW2Lines]

/-- Point `x` lies on `symplecticW2Lines l` iff its coordinate vector lies in
`symplecticW2Subspace l`. -/
theorem mem_symplecticW2Lines_iff_mem_subspace (x l : Fin 15) :
    x ∈ symplecticW2Lines l ↔
      (symplecticW2PointEquiv x : Fin 4 → ZMod 2) ∈ symplecticW2Subspace l := by
  rw [mem_symplecticW2Lines, coe_symplecticW2PointEquiv_apply, mem_symplecticW2Subspace_iff]
  simp only [symplecticW2Incident, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption,
    fun h ↦ ⟨⟨⟨congrFun h 0, congrFun h 1⟩, congrFun h 2⟩, congrFun h 3⟩⟩

/-- Collinearity in `symplecticW2Lines` coincides with orthogonality under `symplecticFormF2`. -/
theorem collinear_symplecticW2Lines_iff (x y : Fin 15) :
    Collinear symplecticW2Lines x y ↔
      symplecticFormF2 (symplecticW2PointEquiv x).val (symplecticW2PointEquiv y).val = 0 := by
  simp only [collinear_iff, mem_symplecticW2Lines, coe_symplecticW2PointEquiv_apply]
  fin_cases x <;> revert y <;> decide

/-- The symplectic geometry `W(2)` (`symplecticW2Lines`) realizes `GQ(2, 2)`. -/
instance instIsGeneralizedQuadrangleSymplecticW2 :
    IsGeneralizedQuadrangle symplecticW2Lines 2 2 where
  lines_nonempty := ⟨0, Finset.mem_univ 0⟩
  card_lines l := by revert l; decide
  card_pointPencil x := by rw [card_pointPencil_eq_sum_ite]; revert x; decide
  inter_lines_subsingleton l₁ l₂ hne := by
    have hcard : (symplecticW2Lines l₁ ∩ symplecticW2Lines l₂).card ≤ 1 := by
      revert hne; fin_cases l₁ <;> revert l₂ <;> decide
    exact fun x hx y hy ↦
      Finset.card_le_one.mp hcard x (Finset.mem_inter.mpr hx) y (Finset.mem_inter.mpr hy)
  existsUnique_collinear_on_line x l hx := by
    have hcard : ((symplecticW2Lines l).filter
        (fun y ↦ symplecticFormF2 (symplecticW2Vec x) (symplecticW2Vec y) = 0)).card = 1 := by
      revert hx; fin_cases x <;> revert l <;> decide
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
    have hymem := Finset.mem_filter.mp (hy ▸ Finset.mem_singleton_self y)
    refine ⟨y, ⟨hymem.1, (collinear_symplecticW2Lines_iff x y).mpr hymem.2⟩, fun z hz ↦ ?_⟩
    exact Finset.mem_singleton.mp (hy ▸ Finset.mem_filter.mpr
      ⟨hz.1, (collinear_symplecticW2Lines_iff x z).mp hz.2⟩)

private lemma val_symm_eq {u : Fin 4 → ZMod 2} (hu0 : u ≠ 0) :
    (symplecticW2PointEquiv (symplecticW2PointEquiv.symm ⟨u, hu0⟩)).val = u :=
  congrArg Subtype.val (symplecticW2PointEquiv.apply_symm_apply ⟨u, hu0⟩)

/-- Every `symplecticW2Subspace l` is a totally isotropic plane in `Fin 4 → ZMod 2`. -/
theorem isTotallyIsotropicPlane_symplecticW2Subspace (l : Fin 15) :
    IsTotallyIsotropicPlane (symplecticW2Subspace l) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, fun u hu v hv ↦ ?_⟩
  · classical
    have hfilter : (Finset.univ.filter fun x : Fin 4 → ZMod 2 ↦
        symplecticW2PluckerFun l x 0 == 0 && symplecticW2PluckerFun l x 1 == 0 &&
        symplecticW2PluckerFun l x 2 == 0 && symplecticW2PluckerFun l x 3 == 0).card = 4 := by
      fin_cases l <;> decide
    have hcard : Fintype.card (symplecticW2Subspace l) = 4 := by
      rw [Fintype.card_subtype]
      refine Eq.trans (congrArg Finset.card ?_) hfilter
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_symplecticW2Subspace_iff,
        Bool.and_eq_true, beq_iff_eq]
      exact ⟨fun h ↦ ⟨⟨⟨congrFun h 0, congrFun h 1⟩, congrFun h 2⟩, congrFun h 3⟩,
        fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ↦ funext fun i ↦ by fin_cases i <;> assumption⟩
    have hm := Module.card_eq_pow_finrank (K := ZMod 2) (V := symplecticW2Subspace l)
    rw [hcard, ZMod.card] at hm
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hm.symm
  · rcases eq_or_ne u 0 with rfl | hu0; · simp
    rcases eq_or_ne v 0 with rfl | hv0; · simp
    have hcol : Collinear symplecticW2Lines (symplecticW2PointEquiv.symm ⟨u, hu0⟩)
        (symplecticW2PointEquiv.symm ⟨v, hv0⟩) :=
      ⟨l, (mem_symplecticW2Lines_iff_mem_subspace _ l).mpr (by rwa [val_symm_eq hu0]),
        (mem_symplecticW2Lines_iff_mem_subspace _ l).mpr (by rwa [val_symm_eq hv0])⟩
    rwa [collinear_symplecticW2Lines_iff, val_symm_eq hu0, val_symm_eq hv0] at hcol

/-- `symplecticW2Subspace` bijects `Fin 15` onto totally isotropic planes of `Fin 4 → ZMod 2`. -/
lemma bijective_symplecticW2SubspaceSubtype :
    Function.Bijective (fun l : Fin 15 ↦
      (⟨symplecticW2Subspace l, isTotallyIsotropicPlane_symplecticW2Subspace l⟩ :
        {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // IsTotallyIsotropicPlane W})) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun l₁ l₂ h ↦ IsGeneralizedQuadrangle.lines_injective_of_pos
    (blocks := symplecticW2Lines) (s := 2) (t := 2) (by omega)
    (Finset.ext fun x ↦ by
      have hsub : symplecticW2Subspace l₁ = symplecticW2Subspace l₂ := congrArg Subtype.val h
      simp only [mem_symplecticW2Lines_iff_mem_subspace, hsub]),
    ?_⟩
  rintro ⟨W, hW⟩
  classical
  let TW : Finset (Fin 4 → ZMod 2) := Finset.univ.filter (· ∈ W)
  have hTW_card : TW.card = 4 := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hW.1]
    norm_num
  have h0TW : (0 : Fin 4 → ZMod 2) ∈ TW := Finset.mem_filter.mpr ⟨Finset.mem_univ _, W.zero_mem⟩
  have herase : 1 < (TW.erase 0).card := by rw [Finset.card_erase_of_mem h0TW, hTW_card]; omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp herase
  have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
  have huW : u ∈ W := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
  have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
  have hvW : v ∈ W := (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
  obtain ⟨l, hxl, hyl⟩ : Collinear symplecticW2Lines (symplecticW2PointEquiv.symm ⟨u, hu0⟩)
      (symplecticW2PointEquiv.symm ⟨v, hv0⟩) := by
    rw [collinear_symplecticW2Lines_iff, val_symm_eq hu0, val_symm_eq hv0]
    exact hW.2 u huW v hvW
  have hul : u ∈ symplecticW2Subspace l := by
    rwa [← val_symm_eq hu0, ← mem_symplecticW2Lines_iff_mem_subspace]
  have hvl : v ∈ symplecticW2Subspace l := by
    rwa [← val_symm_eq hv0, ← mem_symplecticW2Lines_iff_mem_subspace]
  have hadd2 : ∀ w : Fin 4 → ZMod 2, w + w = 0 := fun w ↦
    funext fun i ↦ CharTwo.add_self_eq_zero (w i)
  let P4 : Finset (Fin 4 → ZMod 2) := {0, u, v, u + v}
  have hP4_card : P4.card = 4 := by
    have h0a : (0 : Fin 4 → ZMod 2) ∉ ({u, v, u + v} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hu0.symm, hv0.symm, fun h ↦ huv ?_⟩
      calc u = u + 0 := (add_zero u).symm
        _ = u + (u + v) := by rw [h]
        _ = (u + u) + v := (add_assoc u u v).symm
        _ = v := by rw [hadd2 u, zero_add]
    have hab' : u ∉ ({v, u + v} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨huv, fun h ↦ hv0 (add_left_cancel (h.symm.trans (add_zero u).symm))⟩
    have hbab : v ∉ ({u + v} : Finset _) := by
      simp only [Finset.mem_singleton]
      exact fun h ↦ hu0 (add_right_cancel (h.symm.trans (zero_add v).symm))
    rw [Finset.card_insert_of_notMem h0a, Finset.card_insert_of_notMem hab',
      Finset.card_insert_of_notMem hbab, Finset.card_singleton]
  have hsubW : P4 ⊆ TW := fun w hw ↦ by
    simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hw with rfl | rfl | rfl | rfl
    · exact W.zero_mem
    · exact huW
    · exact hvW
    · exact W.add_mem huW hvW
  let Tl : Finset (Fin 4 → ZMod 2) := Finset.univ.filter (· ∈ symplecticW2Subspace l)
  have hTl_card : Tl.card = 4 := by
    rw [← Fintype.card_subtype, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
      (isTotallyIsotropicPlane_symplecticW2Subspace l).1]; norm_num
  have hsubl : P4 ⊆ Tl := fun w hw ↦ by
    simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hw with rfl | rfl | rfl | rfl
    · exact (symplecticW2Subspace l).zero_mem
    · exact hul
    · exact hvl
    · exact (symplecticW2Subspace l).add_mem hul hvl
  have hTW_eq : Tl = TW := (Finset.eq_of_subset_of_card_le hsubl (by omega)).symm.trans
    (Finset.eq_of_subset_of_card_le hsubW (by omega))
  exact ⟨l, Subtype.ext (Submodule.ext fun w ↦ by
    simpa only [Tl, TW, Finset.mem_filter, Finset.mem_univ, true_and] using
      Finset.ext_iff.mp hTW_eq w)⟩

/-- Canonical bijection identifying the `15` lines of `W(2)` with totally isotropic planes in
`Fin 4 → ZMod 2`. -/
noncomputable def symplecticW2LineEquiv :
    Fin 15 ≃ {W : Submodule (ZMod 2) (Fin 4 → ZMod 2) // IsTotallyIsotropicPlane W} :=
  Equiv.ofBijective _ bijective_symplecticW2SubspaceSubtype

/-- The underlying totally isotropic plane of `BlockIncidence.symplecticW2LineEquiv l` is
`BlockIncidence.symplecticW2Subspace l`. -/
@[simp, grind =] lemma coe_symplecticW2LineEquiv_apply (l : Fin 15) :
    (symplecticW2LineEquiv l : Submodule (ZMod 2) (Fin 4 → ZMod 2)) = symplecticW2Subspace l := rfl

/-- Canonical self-duality (symplectic polarity) of `W(2)`. -/
def symplecticW2Duality : Duality symplecticW2Lines :=
  Duality.mkOfEquivs (Equiv.refl (Fin 15)) (Equiv.refl (Fin 15)) fun x l ↦ by
    simp only [Equiv.refl_apply, mem_symplecticW2Lines]; fin_cases x <;> revert l <;> decide

/-- Point-to-line evaluation of `BlockIncidence.symplecticW2Duality`. -/
@[simp, grind =] lemma symplecticW2Duality_pointToLine_apply (x : Fin 15) :
    Duality.pointToLine symplecticW2Duality x = x := rfl

/-- Line-to-point evaluation of `BlockIncidence.symplecticW2Duality`. -/
@[simp, grind =] lemma symplecticW2Duality_lineToPoint_apply (l : Fin 15) :
    Duality.lineToPoint symplecticW2Duality l = l := rfl

/-- The canonical self-duality `symplecticW2Duality` of `W(2)` is a configuration polarity. -/
theorem isPolarity_symplecticW2Duality : Configuration.IsPolarity symplecticW2Duality :=
  fun _ ↦ rfl

/-- Explicit family of all `6` ovoids of `W(2)`, each of cardinality `5`. -/
def symplecticW2Ovoid : Fin 6 → Finset (Fin 15)
  | 0 => {0, 1, 6, 10, 14}
  | 1 => {0, 2, 5, 9, 13}
  | 2 => {1, 2, 4, 8, 12}
  | 3 => {3, 7, 12, 13, 14}
  | 4 => {3, 8, 9, 10, 11}
  | 5 => {4, 5, 6, 7, 11}

/-- Each ovoid `BlockIncidence.symplecticW2Ovoid i` meets every line of `W(2)` in a unique
point. -/
@[simp, grind =] lemma card_symplecticW2Ovoid_inter_lines (i : Fin 6) (l : Fin 15) :
    (symplecticW2Ovoid i ∩ symplecticW2Lines l).card = 1 := by fin_cases i <;> revert l <;> decide

/-- Each `symplecticW2Ovoid i` is an ovoid of `W(2)`. -/
theorem isOvoid_symplecticW2Ovoid (i : Fin 6) : IsOvoid symplecticW2Lines (symplecticW2Ovoid i) :=
  (isOvoid_iff_card symplecticW2Lines _).mpr (card_symplecticW2Ovoid_inter_lines i)

/-- Every ovoid `symplecticW2Ovoid i` of `W(2)` has cardinality `5`. -/
@[simp, grind =] theorem card_symplecticW2Ovoid (i : Fin 6) : (symplecticW2Ovoid i).card = 5 :=
  IsGeneralizedQuadrangle.card_eq_of_isOvoid (blocks := symplecticW2Lines) (s := 2) (t := 2)
    (isOvoid_symplecticW2Ovoid i)

/-- The six ovoids `symplecticW2Ovoid` are pairwise distinct. -/
theorem symplecticW2Ovoid_injective : Function.Injective symplecticW2Ovoid := by
  intro i j h; revert i j h; decide

/-- Any two distinct ovoids `symplecticW2Ovoid i` and `symplecticW2Ovoid j` (`i ≠ j`) intersect in
`1` point. -/
theorem card_symplecticW2Ovoid_inter_of_ne {i j : Fin 6} (hij : i ≠ j) :
    (symplecticW2Ovoid i ∩ symplecticW2Ovoid j).card = 1 := by revert i j hij; decide

/-- The absolute-line set `symplecticW2Ovoid 0` is simultaneously a spread of `W(2)`. -/
theorem isSpread_symplecticW2Ovoid_zero : IsSpread symplecticW2Lines (symplecticW2Ovoid 0) := by
  have hmap : (symplecticW2Ovoid 0).map (Duality.pointToLine symplecticW2Duality).toEmbedding =
      symplecticW2Ovoid 0 := by
    rw [show Duality.pointToLine symplecticW2Duality = Equiv.refl (Fin 15) from
      Equiv.ext symplecticW2Duality_pointToLine_apply]
    exact Finset.map_refl
  rw [← hmap, Duality.isSpread_map_iff_isOvoid]
  exact isOvoid_symplecticW2Ovoid 0

/-- Classification of ovoids of `W(2)`: `O` is an ovoid iff `O = symplecticW2Ovoid i` for some
`i`. -/
theorem isOvoid_symplecticW2Lines_iff (O : Finset (Fin 15)) :
    IsOvoid symplecticW2Lines O ↔ ∃ i : Fin 6, O = symplecticW2Ovoid i := by
  rw [isOvoid_iff_card]
  refine ⟨fun hO ↦ ?_, fun ⟨i, h⟩ ↦ h ▸ card_symplecticW2Ovoid_inter_lines i⟩
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp (hO 0)
  obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp (hO 1)
  obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.mp (hO 6)
  obtain ⟨x₃, hx₃⟩ := Finset.card_eq_one.mp (hO 10)
  obtain ⟨x₄, hx₄⟩ := Finset.card_eq_one.mp (hO 14)
  have h0 : x₀ ∈ symplecticW2Lines 0 := (Finset.mem_inter.mp (hx₀ ▸ Finset.mem_singleton_self x₀)).2
  have h1 : x₁ ∈ symplecticW2Lines 1 := (Finset.mem_inter.mp (hx₁ ▸ Finset.mem_singleton_self x₁)).2
  have h2 : x₂ ∈ symplecticW2Lines 6 := (Finset.mem_inter.mp (hx₂ ▸ Finset.mem_singleton_self x₂)).2
  have h3 : x₃ ∈ symplecticW2Lines 10 :=
    (Finset.mem_inter.mp (hx₃ ▸ Finset.mem_singleton_self x₃)).2
  have h4 : x₄ ∈ symplecticW2Lines 14 :=
    (Finset.mem_inter.mp (hx₄ ▸ Finset.mem_singleton_self x₄)).2
  have huniv : symplecticW2Lines 0 ∪ symplecticW2Lines 1 ∪ symplecticW2Lines 6 ∪
      symplecticW2Lines 10 ∪ symplecticW2Lines 14 = Finset.univ := by decide
  have hO_eq : O = {x₀, x₁, x₂, x₃, x₄} := by
    calc O = O ∩ Finset.univ := (Finset.inter_univ O).symm
      _ = (O ∩ symplecticW2Lines 0) ∪ (O ∩ symplecticW2Lines 1) ∪ (O ∩ symplecticW2Lines 6) ∪
            (O ∩ symplecticW2Lines 10) ∪ (O ∩ symplecticW2Lines 14) := by
        rw [← huniv]; simp only [Finset.inter_union_distrib_left]
      _ = {x₀} ∪ {x₁} ∪ {x₂} ∪ {x₃} ∪ {x₄} := by rw [hx₀, hx₁, hx₂, hx₃, hx₄]
      _ = {x₀, x₁, x₂, x₃, x₄} := by ext; simp
  have hO' : ∀ l : Fin 15,
      (({x₀, x₁, x₂, x₃, x₄} : Finset (Fin 15)) ∩ symplecticW2Lines l).card = 1 := hO_eq ▸ hO
  rw [hO_eq]
  have ha₀_cases : x₀ = 0 ∨ x₀ = 3 ∨ x₀ = 4 :=
    (by decide : ∀ z : Fin 15, z ∈ symplecticW2Lines 0 → z = 0 ∨ z = 3 ∨ z = 4) x₀ h0
  rcases ha₀_cases with rfl | rfl | rfl <;>
    exact (by decide : ∀ a₁ ∈ symplecticW2Lines 1, ∀ a₂ ∈ symplecticW2Lines 6,
      ∀ a₃ ∈ symplecticW2Lines 10, ∀ a₄ ∈ symplecticW2Lines 14,
      (∀ l : Fin 15, (({_, a₁, a₂, a₃, a₄} : Finset (Fin 15)) ∩ symplecticW2Lines l).card = 1) →
      ∃ i : Fin 6, {_, a₁, a₂, a₃, a₄} = symplecticW2Ovoid i) x₁ h1 x₂ h2 x₃ h3 x₄ h4 hO'

/-- Canonical bijection between `Fin 6` and the `6` ovoids of `W(2)` (`Finset` subtype). -/
noncomputable def symplecticW2OvoidEquiv :
    Fin 6 ≃ {O : Finset (Fin 15) // IsOvoid symplecticW2Lines O} :=
  Equiv.ofBijective (fun i ↦ ⟨symplecticW2Ovoid i, isOvoid_symplecticW2Ovoid i⟩)
    ⟨fun _ _ h ↦ symplecticW2Ovoid_injective (congrArg Subtype.val h),
     fun ⟨O, hO⟩ ↦ let ⟨i, hi⟩ := (isOvoid_symplecticW2Lines_iff O).mp hO; ⟨i, Subtype.ext hi.symm⟩⟩

/-- The underlying finset of `BlockIncidence.symplecticW2OvoidEquiv i` is
`BlockIncidence.symplecticW2Ovoid i`. -/
@[simp, grind =] lemma coe_symplecticW2OvoidEquiv_apply (i : Fin 6) :
    (symplecticW2OvoidEquiv i : Finset (Fin 15)) = symplecticW2Ovoid i := rfl

/-- Canonical bijection between `Fin 6` and the `6` ovoids of `W(2)` (`Set` subtype). -/
noncomputable def symplecticW2OvoidSetEquiv :
    Fin 6 ≃ {O : Set (Fin 15) // IsOvoid.set symplecticW2Lines O} :=
  Equiv.ofBijective
    (fun i ↦ ⟨(symplecticW2Ovoid i : Set (Fin 15)), ⟨symplecticW2Ovoid i,
      isOvoid_symplecticW2Ovoid i, rfl⟩⟩)
    ⟨fun _ _ h ↦ symplecticW2Ovoid_injective (Finset.coe_inj.mp (congrArg Subtype.val h)),
     fun ⟨O, F, hF, hEq⟩ ↦
       let ⟨i, hi⟩ := (isOvoid_symplecticW2Lines_iff F).mp hF
       ⟨i, Subtype.ext (hi ▸ hEq)⟩⟩

/-- The underlying set of `BlockIncidence.symplecticW2OvoidSetEquiv i` is the coercion of
`BlockIncidence.symplecticW2Ovoid i`. -/
@[simp, grind =] lemma symplecticW2OvoidSetEquiv_apply (i : Fin 6) :
    (symplecticW2OvoidSetEquiv i : Set (Fin 15)) = (symplecticW2Ovoid i : Set (Fin 15)) := rfl

/-- The symplectic generalized quadrangle `W(2)` possesses `6` ovoids (`Finset` subtype). -/
theorem card_ovoids_symplecticW2Lines :
    Fintype.card {O : Finset (Fin 15) // IsOvoid symplecticW2Lines O} = 6 := by
  rw [← Fintype.card_congr symplecticW2OvoidEquiv, Fintype.card_fin]

/-- The symplectic generalized quadrangle `W(2)` possesses `6` ovoids (`Set` subtype). -/
theorem card_ovoidSets_symplecticW2Lines :
    Nat.card {O : Set (Fin 15) // IsOvoid.set symplecticW2Lines O} = 6 := by
  rw [← Nat.card_congr symplecticW2OvoidSetEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `W(2)` satisfies Butler's odd ovoid-intersection property (`ButlerOddOvoidInter`). -/
theorem butlerOddOvoidInter_symplecticW2Lines : ButlerOddOvoidInter symplecticW2Lines := by
  rw [butlerOddOvoidInter_iff_card]
  intro O₁ O₂ hO₁ hO₂
  obtain ⟨i, rfl⟩ := (isOvoid_symplecticW2Lines_iff O₁).mp hO₁
  obtain ⟨j, rfl⟩ := (isOvoid_symplecticW2Lines_iff O₂).mp hO₂
  rcases eq_or_ne i j with rfl | hij
  · rw [Finset.inter_self, card_symplecticW2Ovoid]; exact ⟨2, rfl⟩
  · rw [card_symplecticW2Ovoid_inter_of_ne hij]; exact ⟨0, rfl⟩

/-- Consequently, the collinearity graph of `W(2)` has chromatic number strictly exceeding `3`. -/
theorem lt_chromaticNumber_collinearityGraph_symplecticW2Lines :
    (3 : ℕ∞) < (collinearityGraph symplecticW2Lines).chromaticNumber :=
  IsGeneralizedQuadrangle.lt_chromaticNumber_collinearityGraph_of_butlerOddOvoidInter
    (blocks := symplecticW2Lines) (s := 2) (t := 2) (by omega)
    butlerOddOvoidInter_symplecticW2Lines

/-- `W(2)` satisfies the sharp Glynn–Butler ovoid bound at `q = 2` (`2 * (2 - 1) / 2 = 1`). -/
theorem glynnButlerOvoidBound_symplecticW2Lines : GlynnButlerOvoidBound symplecticW2Lines 2 := by
  rw [glynnButlerOvoidBound_iff_card]
  intro O₁ O₂ hO₁ hO₂ hne
  obtain ⟨i, rfl⟩ := (isOvoid_symplecticW2Lines_iff O₁).mp hO₁
  obtain ⟨j, rfl⟩ := (isOvoid_symplecticW2Lines_iff O₂).mp hO₂
  have hij : i ≠ j := fun h ↦ hne (congrArg symplecticW2Ovoid h)
  rw [card_symplecticW2Ovoid_inter_of_ne hij]

/-- Sharpness witness: `W(2)` violates `GlynnButlerOvoidBound` at `q = 1`. -/
theorem not_glynnButlerOvoidBound_one_symplecticW2Lines :
    ¬ GlynnButlerOvoidBound symplecticW2Lines 1 := by
  rw [glynnButlerOvoidBound_iff_card]
  intro h
  have hne : symplecticW2Ovoid 0 ≠ symplecticW2Ovoid 1 :=
    fun heq ↦ absurd (symplecticW2Ovoid_injective heq) (by decide)
  have hle := h (isOvoid_symplecticW2Ovoid 0) (isOvoid_symplecticW2Ovoid 1) hne
  rw [card_symplecticW2Ovoid_inter_of_ne (by decide)] at hle; omega

/-- Sharpness witness: `W(2)` violates `GlynnButlerOvoidBound` at `q = 0`. -/
theorem not_glynnButlerOvoidBound_zero_symplecticW2Lines :
    ¬ GlynnButlerOvoidBound symplecticW2Lines 0 := by
  rw [glynnButlerOvoidBound_iff_card]
  intro h
  have hne : symplecticW2Ovoid 0 ≠ symplecticW2Ovoid 1 :=
    fun heq ↦ absurd (symplecticW2Ovoid_injective heq) (by decide)
  have hle := h (isOvoid_symplecticW2Ovoid 0) (isOvoid_symplecticW2Ovoid 1) hne
  rw [card_symplecticW2Ovoid_inter_of_ne (by decide)] at hle; omega

end SymplecticQuadrangleW2
end BlockIncidence
