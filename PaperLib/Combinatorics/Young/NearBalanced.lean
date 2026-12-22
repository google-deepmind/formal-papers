module

public import PaperLib.Combinatorics.Young.DoubledPartition
public import PaperLib.Combinatorics.Young.FrobeniusSymbol

/-!
# Durfee Squares, Frobenius Arm–Leg Coordinates, and Near-Balanced Young Diagrams

Combinatorics of near-balanced Young diagrams (`YoungDiagram.IsNearBalanced`,
`YoungDiagram.balancedHookCount`) following Fischer–Konvalinka, together with the `Fin`-indexed
Frobenius arm–leg interface (`YoungDiagram.durfeeLen`, `YoungDiagram.frobArm`,
`YoungDiagram.frobLeg`, `YoungDiagram.ofFrobenius`, `YoungDiagram.equivFrobenius`) factored onto
the canonical Durfee square `YoungDiagram.durfee` and Frobenius symbol API
(`YoungDiagram.frobeniusArm`, `YoungDiagram.frobeniusLeg`, `YoungDiagram.ofFrobeniusSets`,
`YoungDiagram.equivFrobeniusSets`).

## Main declarations

- `YoungDiagram.durfeeLen`, `YoungDiagram.frobArm`, `YoungDiagram.frobLeg`: `Fin`-indexed
  wrappers around `YoungDiagram.durfee`, `YoungDiagram.frobeniusArm`, and
  `YoungDiagram.frobeniusLeg`.
- `YoungDiagram.ofFrobenius`, `YoungDiagram.equivFrobenius`: bijective Frobenius reconstruction of
  Young diagrams factored through `YoungDiagram.ofFrobeniusSets` and
  `YoungDiagram.equivFrobeniusSets`, together with
  `YoungDiagram.card_eq_durfeeLen_add_sum_frobArm_add_frobLeg`.
- `YoungDiagram.IsNearBalanced`, `YoungDiagram.balancedHookCount`: near-balanced Young diagrams
  (`a_i = b_i ∨ a_i = b_i + 1`) and the balanced-hook count exponent identity
  `YoungDiagram.durfeeLen_add_sum_frobLeg_sub_frobArm_eq_balancedHookCount`.

## References

* Florian Aigner, Ilse Fischer, *The relation between alternating sign matrices and descending
  plane partitions: $n+3$ pairs of equivalent statistics*, arXiv:2106.11568 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace YoungDiagram

/-! ### Durfee square and Frobenius arm/leg coordinates -/

/-- The Durfee square side length `durfeeLen μ` of a Young diagram `μ`, factored onto
`YoungDiagram.durfee`. -/
@[expose] def durfeeLen (μ : YoungDiagram) : ℕ := μ.durfee

/-- Identification of `YoungDiagram.durfeeLen` with `YoungDiagram.durfee`. -/
theorem durfeeLen_eq_durfee (μ : YoungDiagram) : μ.durfeeLen = μ.durfee := rfl

theorem durfeeLen_def (μ : YoungDiagram) :
    μ.durfeeLen = (μ.cells.filter fun c ↦ c.1 = c.2).card := by
  rw [durfeeLen_eq_durfee, ← Finset.card_range μ.durfee]
  refine Finset.card_bij (fun i _ ↦ (i, i)) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
    fun c hc ↦ ?_
  · exact Finset.mem_filter.mpr
      ⟨(mem_cells (i, i)).mpr (lt_durfee_iff.mp (Finset.mem_range.mp hi)), rfl⟩
  · rcases Finset.mem_filter.mp hc with ⟨hmem, heq⟩
    have hcc : (c.1, c.1) ∈ μ := by
      rcases c with ⟨r, s⟩; dsimp at heq ⊢; subst heq; exact (mem_cells _).mp hmem
    exact ⟨c.1, Finset.mem_range.mpr (lt_durfee_iff.mpr hcc), Prod.ext rfl heq⟩

/-- The diagonal indices of `μ` form the initial interval `Finset.range μ.durfeeLen`. -/
theorem filter_range_lt_rowLen_eq_range_durfeeLen (μ : YoungDiagram) {N : ℕ}
    (hN : μ.colLen 0 ≤ N) :
    (Finset.range N).filter (fun i ↦ i < μ.rowLen i) = Finset.range μ.durfeeLen := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, ← mem_iff_lt_rowLen, durfeeLen_eq_durfee,
    lt_durfee_iff]
  exact ⟨And.right, fun h ↦ ⟨(lt_colLen_zero_of_mem h).trans_le hN, h⟩⟩

/-- A diagonal cell `(i, i)` lies in `μ` if and only if `i < μ.durfeeLen`. -/
@[simp, grind =] theorem diag_mem_iff_lt_durfeeLen {μ : YoungDiagram} {i : ℕ} :
    (i, i) ∈ μ ↔ i < μ.durfeeLen := lt_durfee_iff.symm

/-- Row-length characterization of `durfeeLen`: `i < μ.durfeeLen ↔ i < μ.rowLen i`. -/
theorem lt_durfeeLen_iff_lt_rowLen {μ : YoungDiagram} {i : ℕ} :
    i < μ.durfeeLen ↔ i < μ.rowLen i := lt_durfee_iff.trans mem_iff_lt_rowLen

/-- Column-length characterization of `durfeeLen`: `i < μ.durfeeLen ↔ i < μ.colLen i`. -/
theorem lt_durfeeLen_iff_lt_colLen {μ : YoungDiagram} {i : ℕ} :
    i < μ.durfeeLen ↔ i < μ.colLen i := lt_durfee_iff.trans mem_iff_lt_colLen

@[simp] theorem durfeeLen_bot : (⊥ : YoungDiagram).durfeeLen = 0 := durfee_bot

@[simp] theorem durfeeLen_eq_zero_iff {μ : YoungDiagram} : μ.durfeeLen = 0 ↔ μ = ⊥ :=
  durfee_eq_zero_iff

@[simp] theorem durfeeLen_transpose (μ : YoungDiagram) : μ.transpose.durfeeLen = μ.durfeeLen :=
  durfee_transpose μ

theorem durfeeLen_le_rowLen_zero (μ : YoungDiagram) : μ.durfeeLen ≤ μ.rowLen 0 := by
  rcases Nat.eq_zero_or_pos μ.durfeeLen with h0 | hpos; · omega
  have hmem := le_durfee_iff_subset.mp le_rfl 0 hpos (μ.durfee - 1) (Nat.sub_lt hpos Nat.one_pos)
  have := mem_iff_lt_rowLen.mp hmem; rw [durfeeLen_eq_durfee]; omega

theorem durfeeLen_le_colLen_zero (μ : YoungDiagram) : μ.durfeeLen ≤ μ.colLen 0 := by
  simpa using μ.transpose.durfeeLen_le_rowLen_zero

theorem durfeeLen_mono {μ ν : YoungDiagram} (h : μ ≤ ν) : μ.durfeeLen ≤ ν.durfeeLen :=
  durfee_mono h

/-- The `i`-th Frobenius arm length `a_i(μ) = μ.frobeniusArm i` for `i : Fin μ.durfeeLen`. -/
@[expose] def frobArm (μ : YoungDiagram) (i : Fin μ.durfeeLen) : ℕ := μ.frobeniusArm i.val

/-- Identification of `YoungDiagram.frobArm` with `YoungDiagram.frobeniusArm`. -/
theorem frobArm_eq_frobeniusArm (μ : YoungDiagram) (i : Fin μ.durfeeLen) :
    μ.frobArm i = μ.frobeniusArm i.val := rfl

theorem frobArm_def (μ : YoungDiagram) (i : Fin μ.durfeeLen) :
    μ.frobArm i = μ.rowLen i.val - (i.val + 1) := by
  rw [frobArm_eq_frobeniusArm, frobeniusArm_eq_rowLen_sub]; omega

@[simp, grind =] theorem frobArm_apply (μ : YoungDiagram) (i : Fin μ.durfeeLen) :
    μ.frobArm i = μ.rowLen i.val - (i.val + 1) := μ.frobArm_def i

/-- The `i`-th Frobenius leg length `b_i(μ) = μ.frobeniusLeg i` for `i : Fin μ.durfeeLen`. -/
@[expose] def frobLeg (μ : YoungDiagram) (i : Fin μ.durfeeLen) : ℕ := μ.frobeniusLeg i.val

/-- Identification of `YoungDiagram.frobLeg` with `YoungDiagram.frobeniusLeg`. -/
theorem frobLeg_eq_frobeniusLeg (μ : YoungDiagram) (i : Fin μ.durfeeLen) :
    μ.frobLeg i = μ.frobeniusLeg i.val := rfl

theorem frobLeg_def (μ : YoungDiagram) (i : Fin μ.durfeeLen) :
    μ.frobLeg i = μ.colLen i.val - (i.val + 1) := by
  rw [frobLeg_eq_frobeniusLeg, frobeniusLeg_eq_colLen_sub]; omega

@[simp, grind =] theorem frobLeg_apply (μ : YoungDiagram) (i : Fin μ.durfeeLen) :
    μ.frobLeg i = μ.colLen i.val - (i.val + 1) := μ.frobLeg_def i

theorem frobArm_add_succ (μ : YoungDiagram) (i : Fin μ.durfeeLen) :
    μ.frobArm i + (i.val + 1) = μ.rowLen i.val := by
  have := lt_durfeeLen_iff_lt_rowLen.mp i.isLt; rw [frobArm_def]; omega

theorem frobLeg_add_succ (μ : YoungDiagram) (i : Fin μ.durfeeLen) :
    μ.frobLeg i + (i.val + 1) = μ.colLen i.val := by
  have := lt_durfeeLen_iff_lt_colLen.mp i.isLt; rw [frobLeg_def]; omega

theorem strictAnti_frobArm (μ : YoungDiagram) : StrictAnti μ.frobArm := fun _ j hij ↦
  frobeniusArm_lt_frobeniusArm hij j.isLt

theorem strictAnti_frobLeg (μ : YoungDiagram) : StrictAnti μ.frobLeg := fun _ j hij ↦
  frobeniusLeg_lt_frobeniusLeg hij j.isLt

theorem frobArm_transpose (μ : YoungDiagram) (i : Fin μ.transpose.durfeeLen) :
    μ.transpose.frobArm i = μ.frobLeg (i.cast (durfeeLen_transpose μ)) :=
  frobeniusArm_transpose μ i.val

theorem frobLeg_transpose (μ : YoungDiagram) (i : Fin μ.transpose.durfeeLen) :
    μ.transpose.frobLeg i = μ.frobArm (i.cast (durfeeLen_transpose μ)) :=
  frobeniusLeg_transpose μ i.val

/-- Cell-count decomposition of `μ` into its Durfee cells, Frobenius arms, and Frobenius legs:
`μ.card = μ.durfeeLen + ∑ i, (μ.frobArm i + μ.frobLeg i)`. -/
theorem card_eq_durfeeLen_add_sum_frobArm_add_frobLeg (μ : YoungDiagram) :
    μ.card = μ.durfeeLen + ∑ i : Fin μ.durfeeLen, (μ.frobArm i + μ.frobLeg i) := by
  rw [card_eq_durfee_add_sum_frobenius]
  exact congrArg (μ.durfee + ·)
    (Fin.sum_univ_eq_sum_range (fun i ↦ μ.frobeniusArm i + μ.frobeniusLeg i) μ.durfee).symm

/-! ### Frobenius reconstruction factored onto `ofFrobeniusSets` and `equivFrobeniusSets` -/

/-- Reconstructed cell finset from Durfee size `l` and Frobenius arm/leg sequences
`a, b : Fin l → ℕ`. -/
def frobCells {l : ℕ} (a b : Fin l → ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.biUnion fun k : Fin l ↦
    ((Finset.Ico k.val (a k + k.val + 1)).image fun j ↦ (k.val, j)) ∪
      ((Finset.Ico (k.val + 1) (b k + k.val + 1)).image fun i ↦ (i, k.val))

theorem mem_frobCells_iff {l : ℕ} {a b : Fin l → ℕ} {i j : ℕ} :
    (i, j) ∈ frobCells a b ↔
      (if i ≤ j then ∃ hi : i < l, j < a ⟨i, hi⟩ + i + 1
       else ∃ hj : j < l, i < b ⟨j, hj⟩ + j + 1) := by
  simp only [frobCells, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
  split_ifs with hij
  · refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hi, hj⟩ ↦ ⟨⟨i, hi⟩, Or.inl ⟨j, ⟨hij, hj⟩, rfl, rfl⟩⟩⟩
    rcases hk with ⟨j', ⟨_, hja⟩, rfl, rfl⟩ | ⟨i', ⟨hki, _⟩, rfl, rfl⟩
    · exact ⟨k.isLt, hja⟩
    · omega
  · refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨hj, hi⟩ ↦
      ⟨⟨j, hj⟩, Or.inr ⟨i, ⟨by dsimp; omega, by simpa using hi⟩, rfl, rfl⟩⟩⟩
    rcases hk with ⟨j', ⟨hkj, _⟩, rfl, rfl⟩ | ⟨i', ⟨_, hib⟩, rfl, rfl⟩
    · omega
    · exact ⟨k.isLt, hib⟩

private theorem strictAnti_eq_of_image_eq {l : ℕ} {f g : Fin l → ℕ}
    (hf : StrictAnti f) (hg : StrictAnti g) (himg : Finset.univ.image f = Finset.univ.image g) :
    f = g := by
  have hcard : (Finset.univ.image g).card = l := by
    rw [Finset.card_image_of_injective _ hg.injective, Finset.card_fin]
  have hf_emb : (fun k : Fin l ↦ f (Fin.rev k)) = ⇑((Finset.univ.image g).orderEmbOfFin hcard) :=
    Finset.orderEmbOfFin_unique hcard
      (fun k ↦ himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
      (fun _ _ h ↦ hf (Fin.rev_lt_rev.mpr h))
  have hg_emb : (fun k : Fin l ↦ g (Fin.rev k)) = ⇑((Finset.univ.image g).orderEmbOfFin hcard) :=
    Finset.orderEmbOfFin_unique hcard
      (fun k ↦ Finset.mem_image_of_mem g (Finset.mem_univ _))
      (fun _ _ h ↦ hg (Fin.rev_lt_rev.mpr h))
  funext i
  simpa [Fin.rev_rev] using congrFun (hf_emb.trans hg_emb.symm) (Fin.rev i)

/-- Reconstruction of a Young diagram from its Frobenius notation
`(a_0, …, a_{l-1} | b_0, …, b_{l-1})` for strictly decreasing sequences `a, b : Fin l → ℕ`,
factored onto `YoungDiagram.ofFrobeniusSets`. -/
@[expose] def ofFrobenius {l : ℕ} (a b : Fin l → ℕ) (ha : StrictAnti a) (hb : StrictAnti b) :
    YoungDiagram :=
  ofFrobeniusSets (Finset.univ.image a) (Finset.univ.image b)
    (by rw [Finset.card_image_of_injective _ ha.injective,
      Finset.card_image_of_injective _ hb.injective])

/-- Identification of `YoungDiagram.ofFrobenius` with `YoungDiagram.ofFrobeniusSets`. -/
theorem ofFrobenius_eq_ofFrobeniusSets {l : ℕ} (a b : Fin l → ℕ) (ha : StrictAnti a)
    (hb : StrictAnti b) :
    ofFrobenius a b ha hb =
      ofFrobeniusSets (Finset.univ.image a) (Finset.univ.image b)
        (by rw [Finset.card_image_of_injective _ ha.injective,
          Finset.card_image_of_injective _ hb.injective]) := rfl

@[simp] theorem durfeeLen_ofFrobenius {l : ℕ} (a b : Fin l → ℕ) (ha : StrictAnti a)
    (hb : StrictAnti b) : (ofFrobenius a b ha hb).durfeeLen = l := by
  rw [durfeeLen_eq_durfee, ofFrobenius_eq_ofFrobeniusSets, durfee_ofFrobeniusSets,
    Finset.card_image_of_injective _ ha.injective, Finset.card_fin]

theorem frobArm_ofFrobenius {l : ℕ} (a b : Fin l → ℕ) (ha : StrictAnti a)
    (hb : StrictAnti b) (i : Fin (ofFrobenius a b ha hb).durfeeLen) :
    (ofFrobenius a b ha hb).frobArm i = a (i.cast (durfeeLen_ofFrobenius a b ha hb)) := by
  let μ := ofFrobenius a b ha hb
  have hd : μ.durfeeLen = l := durfeeLen_ofFrobenius a b ha hb
  have hfun : (fun k : Fin l ↦ μ.frobArm (k.cast hd.symm)) = a := by
    refine strictAnti_eq_of_image_eq (fun _ _ h ↦ μ.strictAnti_frobArm h) ha ?_
    have htop : μ.frobeniusTop = Finset.univ.image a := by
      rw [show μ = ofFrobenius a b ha hb from rfl, ofFrobenius_eq_ofFrobeniusSets,
        frobeniusTop_ofFrobeniusSets]
    rw [← htop]; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_frobeniusTop_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.val, by rw [← durfeeLen_eq_durfee, hd]; exact k.isLt, hk⟩,
      fun ⟨k, hk, hx⟩ ↦ ⟨⟨k, by rw [← hd]; exact hk⟩, hx⟩⟩
  simpa using congrFun hfun (i.cast hd)

theorem frobLeg_ofFrobenius {l : ℕ} (a b : Fin l → ℕ) (ha : StrictAnti a)
    (hb : StrictAnti b) (j : Fin (ofFrobenius a b ha hb).durfeeLen) :
    (ofFrobenius a b ha hb).frobLeg j = b (j.cast (durfeeLen_ofFrobenius a b ha hb)) := by
  let μ := ofFrobenius a b ha hb
  have hd : μ.durfeeLen = l := durfeeLen_ofFrobenius a b ha hb
  have hfun : (fun k : Fin l ↦ μ.frobLeg (k.cast hd.symm)) = b := by
    refine strictAnti_eq_of_image_eq (fun _ _ h ↦ μ.strictAnti_frobLeg h) hb ?_
    have hbot : μ.frobeniusBot = Finset.univ.image b := by
      rw [show μ = ofFrobenius a b ha hb from rfl, ofFrobenius_eq_ofFrobeniusSets,
        frobeniusBot_ofFrobeniusSets]
    rw [← hbot]; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_frobeniusBot_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.val, by rw [← durfeeLen_eq_durfee, hd]; exact k.isLt, hk⟩,
      fun ⟨k, hk, hx⟩ ↦ ⟨⟨k, by rw [← hd]; exact hk⟩, hx⟩⟩
  simpa using congrFun hfun (j.cast hd)

@[simp] theorem rowLen_ofFrobenius_of_lt {l : ℕ} (a b : Fin l → ℕ) (ha : StrictAnti a)
    (hb : StrictAnti b) (i : Fin l) :
    (ofFrobenius a b ha hb).rowLen i.val = a i + i.val + 1 := by
  have h := (ofFrobenius a b ha hb).frobArm_add_succ
    (i.cast (durfeeLen_ofFrobenius a b ha hb).symm)
  rw [frobArm_ofFrobenius, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast] at h; omega

@[simp] theorem colLen_ofFrobenius_of_lt {l : ℕ} (a b : Fin l → ℕ) (ha : StrictAnti a)
    (hb : StrictAnti b) (j : Fin l) :
    (ofFrobenius a b ha hb).colLen j.val = b j + j.val + 1 := by
  have h := (ofFrobenius a b ha hb).frobLeg_add_succ
    (j.cast (durfeeLen_ofFrobenius a b ha hb).symm)
  rw [frobLeg_ofFrobenius, Fin.cast_cast, Fin.cast_eq_self, Fin.val_cast] at h; omega

theorem mem_ofFrobenius_iff {l : ℕ} {a b : Fin l → ℕ} {ha : StrictAnti a} {hb : StrictAnti b}
    {i j : ℕ} :
    (i, j) ∈ ofFrobenius a b ha hb ↔
      (if i ≤ j then ∃ hi : i < l, j < a ⟨i, hi⟩ + i + 1
       else ∃ hj : j < l, i < b ⟨j, hj⟩ + j + 1) := by
  let μ := ofFrobenius a b ha hb
  have hd : μ.durfeeLen = l := durfeeLen_ofFrobenius a b ha hb
  split_ifs with hij
  · refine ⟨fun hmem ↦ ?_, fun ⟨hi, hj⟩ ↦ ?_⟩
    · have hi : i < l := hd ▸ diag_mem_iff_lt_durfeeLen.mp (μ.up_left_mem le_rfl hij hmem)
      exact ⟨hi, (rowLen_ofFrobenius_of_lt a b ha hb ⟨i, hi⟩) ▸ mem_iff_lt_rowLen.mp hmem⟩
    · exact mem_iff_lt_rowLen.mpr ((rowLen_ofFrobenius_of_lt a b ha hb ⟨i, hi⟩).symm ▸ hj)
  · refine ⟨fun hmem ↦ ?_, fun ⟨hj, hi⟩ ↦ ?_⟩
    · have hj : j < l :=
        hd ▸ diag_mem_iff_lt_durfeeLen.mp (μ.up_left_mem (not_le.mp hij).le le_rfl hmem)
      exact ⟨hj, (colLen_ofFrobenius_of_lt a b ha hb ⟨j, hj⟩) ▸ mem_iff_lt_colLen.mp hmem⟩
    · exact mem_iff_lt_colLen.mpr ((colLen_ofFrobenius_of_lt a b ha hb ⟨j, hj⟩).symm ▸ hi)

@[simp] theorem ofFrobenius_frobArm_frobLeg (μ : YoungDiagram) :
    ofFrobenius μ.frobArm μ.frobLeg μ.strictAnti_frobArm μ.strictAnti_frobLeg = μ := by
  refine eq_of_frobeniusTop_eq_and_frobeniusBot_eq ?_ ?_
  · rw [ofFrobenius_eq_ofFrobeniusSets, frobeniusTop_ofFrobeniusSets]
    ext a; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_frobeniusTop_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩, fun ⟨i, hi, ha⟩ ↦ ⟨⟨i, hi⟩, ha⟩⟩
  · rw [ofFrobenius_eq_ofFrobeniusSets, frobeniusBot_ofFrobeniusSets]
    ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_frobeniusBot_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, hi⟩, fun ⟨i, hi, hb⟩ ↦ ⟨⟨i, hi⟩, hb⟩⟩

private theorem image_betaDescElem (S : Finset ℕ) :
    Finset.univ.image (betaDescElem S) = S := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact betaDescElem_mem S r
  · rw [Finset.card_image_of_injective _ (strictAnti_betaDescElem S).injective, Finset.card_fin]

private theorem betaDescElem_image_eq {l : ℕ} {f : Fin l → ℕ} (hf : StrictAnti f)
    (hcard : (Finset.univ.image f).card = l) (i : Fin (Finset.univ.image f).card) :
    betaDescElem (Finset.univ.image f) i = f (i.cast hcard) := by
  have hfun : (fun k : Fin l ↦ betaDescElem (Finset.univ.image f) (k.cast hcard.symm)) = f := by
    refine strictAnti_eq_of_image_eq (fun _ _ h ↦ strictAnti_betaDescElem _ h) hf ?_
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · rcases Finset.mem_image.mp (betaDescElem_mem (Finset.univ.image f) (k.cast hcard.symm))
        with ⟨a, _, ha⟩
      exact ⟨a, ha.trans hk⟩
    · have hmem : x ∈ Finset.univ.image (betaDescElem (Finset.univ.image f)) := by
        rw [image_betaDescElem]; exact hk ▸ Finset.mem_image_of_mem f (Finset.mem_univ k)
      rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
      exact ⟨r.cast hcard, by simpa using hr⟩
  simpa using congrFun hfun (i.cast hcard)

private theorem frobSigma_ext {d l : ℕ}
    {p : {p : (Fin d → ℕ) × (Fin d → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2}}
    {q : {p : (Fin l → ℕ) × (Fin l → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2}}
    (hd : d = l) (h1 : ∀ i : Fin d, p.val.1 i = q.val.1 (i.cast hd))
    (h2 : ∀ j : Fin d, p.val.2 j = q.val.2 (j.cast hd)) :
    (⟨d, p⟩ : Σ k : ℕ, {p : (Fin k → ℕ) × (Fin k → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2}) =
      ⟨l, q⟩ := by
  subst hd
  exact congrArg (Sigma.mk d) (Subtype.ext (Prod.ext
    (funext fun i ↦ by simpa using h1 i) (funext fun j ↦ by simpa using h2 j)))

private def frobeniusSetsEquivStrictAnti :
    {p : Finset ℕ × Finset ℕ // p.1.card = p.2.card} ≃
      Σ l : ℕ, {p : (Fin l → ℕ) × (Fin l → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2} where
  toFun p :=
    ⟨p.val.1.card,
      ⟨(betaDescElem p.val.1, fun i ↦ betaDescElem p.val.2 (i.cast p.property)),
        strictAnti_betaDescElem p.val.1,
        fun _ _ h ↦ strictAnti_betaDescElem p.val.2 h⟩⟩
  invFun x :=
    ⟨(Finset.univ.image x.2.val.1, Finset.univ.image x.2.val.2),
      by rw [Finset.card_image_of_injective _ x.2.property.1.injective,
        Finset.card_image_of_injective _ x.2.property.2.injective]⟩
  left_inv p := by
    ext1; refine Prod.ext (image_betaDescElem p.val.1) ?_
    rw [← image_betaDescElem p.val.2]; ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.cast p.property, hi⟩, fun ⟨j, hj⟩ ↦ ⟨j.cast p.property.symm, by simpa
        using hj⟩⟩
  right_inv := fun ⟨l, ⟨⟨a, b⟩, ha, hb⟩⟩ ↦ by
    have hcard : (Finset.univ.image a).card = l := by
      rw [Finset.card_image_of_injective _ ha.injective, Finset.card_fin]
    have hcard' : (Finset.univ.image b).card = l := by
      rw [Finset.card_image_of_injective _ hb.injective, Finset.card_fin]
    exact frobSigma_ext hcard (fun i ↦ betaDescElem_image_eq ha hcard i)
      (fun j ↦ (betaDescElem_image_eq hb hcard' (j.cast _)).trans (by simp [Fin.cast_cast]))

/-- Canonical bijection between Young diagrams and Frobenius arm/leg data
`Σ l : ℕ, {p : (Fin l → ℕ) × (Fin l → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2}`, factored through
`YoungDiagram.equivFrobeniusSets`. -/
def equivFrobenius :
    YoungDiagram ≃ Σ l : ℕ, {p : (Fin l → ℕ) × (Fin l → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2} :=
  equivFrobeniusSets.trans frobeniusSetsEquivStrictAnti

@[simp] theorem equivFrobenius_fst (μ : YoungDiagram) : (equivFrobenius μ).1 = μ.durfeeLen := by
  change (equivFrobeniusSets μ : Finset ℕ × Finset ℕ).1.card = μ.durfeeLen
  rw [equivFrobeniusSets_apply, durfeeLen_eq_durfee, card_frobeniusTop]

@[simp] theorem equivFrobenius_symm_apply
    (x : Σ l : ℕ, {p : (Fin l → ℕ) × (Fin l → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2}) :
    equivFrobenius.symm x = ofFrobenius x.2.val.1 x.2.val.2 x.2.property.1 x.2.property.2 :=
  equivFrobeniusSets_symm_apply _

/-! ### Near-balanced Young diagrams -/

/-- A Young diagram `μ` is **near-balanced** (Fischer–Konvalinka) if for every diagonal cell
`i : Fin μ.durfeeLen`, its Frobenius arm `a_i` equals either `b_i` or `b_i + 1`. -/
def IsNearBalanced (μ : YoungDiagram) : Prop :=
  ∀ i : Fin μ.durfeeLen, μ.frobArm i = μ.frobLeg i ∨ μ.frobArm i = μ.frobLeg i + 1

@[simp, grind =] theorem isNearBalanced_iff {μ : YoungDiagram} :
    μ.IsNearBalanced ↔
      ∀ i : Fin μ.durfeeLen, μ.frobArm i = μ.frobLeg i ∨ μ.frobArm i = μ.frobLeg i + 1 := Iff.rfl

/-- Row/column length characterization of `IsNearBalanced` across diagonal cells `(i, i) ∈ μ`. -/
theorem isNearBalanced_iff_rowLen_colLen {μ : YoungDiagram} :
    μ.IsNearBalanced ↔
      ∀ i : ℕ, (i, i) ∈ μ → μ.rowLen i = μ.colLen i ∨ μ.rowLen i = μ.colLen i + 1 := by
  rw [isNearBalanced_iff]; refine ⟨fun h i hmem ↦ ?_, fun h i ↦ ?_⟩
  · have hi : i < μ.durfeeLen := diag_mem_iff_lt_durfeeLen.mp hmem
    have ha := μ.frobArm_add_succ ⟨i, hi⟩; have hb := μ.frobLeg_add_succ ⟨i, hi⟩
    dsimp at ha hb; rcases h ⟨i, hi⟩ with heq | heq <;> omega
  · have ha := μ.frobArm_add_succ i; have hb := μ.frobLeg_add_succ i
    rcases h i.val (diag_mem_iff_lt_durfeeLen.mpr i.isLt) with heq | heq <;> omega

/-- Constructive decidability of `YoungDiagram.IsNearBalanced`. -/
instance instDecidableIsNearBalanced (μ : YoungDiagram) : Decidable μ.IsNearBalanced :=
  decidable_of_iff _ isNearBalanced_iff.symm

/-- The empty Young diagram is near-balanced. -/
theorem isNearBalanced_bot : (⊥ : YoungDiagram).IsNearBalanced := fun i ↦
  Fin.elim0 (durfeeLen_bot ▸ i)

/-- Every self-conjugate Young diagram (`μ.transpose = μ`) is near-balanced. -/
theorem isNearBalanced_of_transpose_eq {μ : YoungDiagram} (hμ : μ.transpose = μ) :
    μ.IsNearBalanced := fun i ↦ Or.inl <| by
  rw [frobArm_apply, frobLeg_apply]
  have hcol : μ.colLen i.val = μ.rowLen i.val := by
    simpa [rowLen_transpose] using congrArg (fun ν : YoungDiagram ↦ ν.rowLen i.val) hμ
  rw [hcol]

/-- The number of diagonal cells `i : Fin μ.durfeeLen` of `μ` having a balanced hook
(`μ.frobArm i = μ.frobLeg i`). -/
def balancedHookCount (μ : YoungDiagram) : ℕ :=
  (Finset.univ.filter fun i : Fin μ.durfeeLen ↦ μ.frobArm i = μ.frobLeg i).card

theorem balancedHookCount_def (μ : YoungDiagram) :
    μ.balancedHookCount =
      (Finset.univ.filter fun i : Fin μ.durfeeLen ↦ μ.frobArm i = μ.frobLeg i).card := (rfl)

@[simp] theorem balancedHookCount_bot : (⊥ : YoungDiagram).balancedHookCount = 0 := by
  rw [balancedHookCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i ↦ Fin.elim0 (durfeeLen_bot ▸ i)

theorem balancedHookCount_le_durfeeLen (μ : YoungDiagram) :
    μ.balancedHookCount ≤ μ.durfeeLen :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin μ.durfeeLen)

/-- For a near-balanced Young diagram `μ`, the Fischer–Konvalinka Frobenius weight exponent
`l + ∑_{i=0}^{l-1} (b_i - a_i)` in `ℤ` equals `μ.balancedHookCount`. -/
theorem durfeeLen_add_sum_frobLeg_sub_frobArm_eq_balancedHookCount {μ : YoungDiagram}
    (hμ : μ.IsNearBalanced) :
    (μ.durfeeLen : ℤ) + ∑ i : Fin μ.durfeeLen, ((μ.frobLeg i : ℤ) - (μ.frobArm i : ℤ)) =
      (μ.balancedHookCount : ℤ) := by
  have hl : (μ.durfeeLen : ℤ) = ∑ _i : Fin μ.durfeeLen, (1 : ℤ) := by simp
  rw [hl, ← Finset.sum_add_distrib, balancedHookCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hμ i with heq | heq
  · rw [ite_eq_left heq, heq]; simp
  · rw [ite_eq_right (by omega : μ.frobArm i ≠ μ.frobLeg i), heq]; push_cast; ring

/-- Positive non-vacuity witness for `IsNearBalanced`: the partition `(3, 2)` has Durfee size `2`,
Frobenius arms `(2, 0)`, Frobenius legs `(1, 0)`, is near-balanced (and not self-conjugate), and
has `balancedHookCount = 1`. -/
theorem exists_isNearBalanced :
    ∃ μ : YoungDiagram, μ ≠ ⊥ ∧ μ.transpose ≠ μ ∧ μ.IsNearBalanced ∧ μ.durfeeLen = 2 ∧
      μ.balancedHookCount = 1 := by
  let a : Fin 2 → ℕ := ![2, 0]; let b : Fin 2 → ℕ := ![1, 0]
  have ha : StrictAnti a := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have hb : StrictAnti b := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [b] at hij ⊢
  have hr0 : (ofFrobenius a b ha hb).rowLen 0 = 3 := rowLen_ofFrobenius_of_lt a b ha hb 0
  have hc0 : (ofFrobenius a b ha hb).colLen 0 = 2 := colLen_ofFrobenius_of_lt a b ha hb 0
  refine ⟨ofFrobenius a b ha hb, fun hbot ↦ by rw [hbot, rowLen_bot] at hr0; omega,
    fun htr ↦ by
      have := congrArg (fun ν : YoungDiagram ↦ ν.rowLen 0) htr
      rw [rowLen_transpose, hc0, hr0] at this; omega,
    fun i ↦ ?_, durfeeLen_ofFrobenius a b ha hb, ?_⟩
  · rw [frobArm_ofFrobenius, frobLeg_ofFrobenius]
    rcases i.cast (durfeeLen_ofFrobenius a b ha hb) with ⟨_ | _ | k, hk⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
    · omega
  · rw [balancedHookCount_def]
    let hd := durfeeLen_ofFrobenius a b ha hb
    have hbij :
        (Finset.univ.filter fun i : Fin (ofFrobenius a b ha hb).durfeeLen ↦
          (ofFrobenius a b ha hb).frobArm i = (ofFrobenius a b ha hb).frobLeg i).card =
        (Finset.univ.filter fun j : Fin 2 ↦ a j = b j).card :=
      Finset.card_bij (fun i _ ↦ i.cast hd)
        (fun i hi ↦ by
          rcases Finset.mem_filter.mp hi with ⟨_, heq⟩
          rw [frobArm_ofFrobenius, frobLeg_ofFrobenius] at heq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        (fun _ _ _ _ h ↦ (Fin.cast_injective hd) h)
        fun j hj ↦ ⟨j.cast hd.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩
    rw [hbij]; decide

/-- Negative non-vacuity witness for `IsNearBalanced`: the `1 × 3` single-row Young diagram `(3)`
has Frobenius arm `2` and leg `0`, hence is not near-balanced. -/
theorem exists_not_isNearBalanced : ∃ μ : YoungDiagram, ¬ μ.IsNearBalanced := by
  let a : Fin 1 → ℕ := ![2]; let b : Fin 1 → ℕ := ![0]
  have ha : StrictAnti a := Subsingleton.strictAnti _
  have hb : StrictAnti b := Subsingleton.strictAnti _
  refine ⟨ofFrobenius a b ha hb, fun hnb ↦ ?_⟩
  have h := hnb ((0 : Fin 1).cast (durfeeLen_ofFrobenius a b ha hb).symm)
  simp only [frobArm_ofFrobenius, frobLeg_ofFrobenius, Fin.cast_cast, Fin.cast_eq_self] at h
  dsimp [a, b] at h; omega

end YoungDiagram

end
