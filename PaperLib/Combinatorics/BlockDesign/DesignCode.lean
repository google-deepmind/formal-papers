module

public import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangle
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Design Linear Codes, Automorphism Embeddings, Matrix Extensions, and Tonchev's Theorem

Indexed `1-(v, k, r)` block designs on `blocks : B → Finset P` bridged to
`Configuration.IsTactical`, `0`-`1` incidence matrices bridged to `Configuration.incidenceMatrix`,
unified semiring-general row-span design linear codes (`BlockIncidence.designCode`), modular
block-intersection regularity, weakly self-orthogonal and self-orthogonal designs, design
isomorphisms and full automorphism groups (`Configuration.Iso` / `Configuration.Collineation`)
with canonical homomorphisms into `TauCeti.permutationAut` (over any `Semiring`) and
`TauCeti.monomialAut` (over any `CommSemiring`), horizontal `Matrix.fromCols` extensions
(`Matrix.extendIdLeft`, `Matrix.extendOnesRight`, `Matrix.extendIdLeftOnesRight`), constant-row-sum
linear equivalence and rank invariance (including `s = 0 → c = 0`), Euclidean self-orthogonality
and self-duality criteria, and Tonchev's characteristic-`p` and binary theorems.

## Main declarations

- `BlockIncidence.IsOneDesign`, `BlockIncidence.IsOneDesign.isTactical`,
  `BlockIncidence.incidenceMatrix`, `BlockIncidence.designCode`, `BlockIncidence.HasBlockInterMod`,
  `BlockIncidence.IsWeaklySelfOrthogonal`, `BlockIncidence.IsSelfOrthogonalDesign`: `1-(v, k, r)`
  designs, tactical configuration bridge, incidence matrices, unified semiring-general design codes,
  and modular/self-orthogonal block intersections.
- `BlockIncidence.Iso`, `BlockIncidence.Aut`, `BlockIncidence.autToPointPerm`,
  `BlockIncidence.autToBlockPerm`, `BlockIncidence.autToCodePermAut`,
  `BlockIncidence.autToCodeMonomialAut`: `Configuration`-backed design isomorphisms, automorphism
  group, permutation projections, and embeddings into `TauCeti.permutationAut` and
  `TauCeti.monomialAut`.
- `Matrix.extendIdLeft`, `Matrix.extendOnesRight`, `Matrix.extendIdLeftOnesRight`,
  `Matrix.generatedByExtendOnesRightEquiv`, `Matrix.generatedByExtendOnesRightZeroEquiv`,
  `Matrix.generatedByExtendOnesRightEquivOfImp`, `Matrix.finrank_generatedBy_extendOnesRight`,
  `Matrix.isSelfOrthogonal_span_range_row_of_dotProduct`: `Matrix.fromCols` horizontal extensions,
  row dot products, constant-row-sum linear equivalences, and row-span Euclidean self-orthogonality.
- `BlockIncidence.HasBlockInterMod.isSelfOrthogonal_designCode`,
  `BlockIncidence.HasBlockInterMod.isSelfOrthogonal_span_extendIdLeftOnesRight`,
  `BlockIncidence.HasBlockInterMod.isSelfOrthogonal_span_extendIdLeft`,
  `BlockIncidence.HasBlockInterMod.isSelfOrthogonal_span_extendOnesRight`,
  `BlockIncidence.HasBlockInterMod.isSelfDual_extendIdLeft`,
  `BlockIncidence.tonchev_isSelfOrthogonal_extendIdLeftOnesRight_zmod2`,
  `BlockIncidence.tonchev_isSelfDual_extendIdLeft_zmod2`, `BlockIncidence.pairPartitionBlocksFin4`:
  Tonchev's theorem in characteristic `p` and all four binary parity cases, with `Fin 4` witnesses.

## References

* Makoto Araya, Masaaki Harada, Hadi Kharaghani, Ali Mohammadian, Behruz Tayfeh-Rezaie, *On the
  classification of skew Hadamard matrices of order 36 and related structures*, arXiv:2402.11074
  (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix

namespace BlockIncidence

section OneDesignAndIncidenceMatrix
variable {P B : Type*}

/-- Double-counting identity `∑ b : B, #(blocks b) = ∑ x : P, #(pointPencil blocks x)`. -/
theorem sum_card_blocks_eq_sum_card_pointPencil [Fintype P] [Fintype B] (blocks : B → Finset P) :
    ∑ b : B, (blocks b).card = ∑ x : P, (pointPencil blocks x).card := by
  have h := Configuration.sum_lineCount_eq_sum_pointCount P (Line blocks)
  simp only [Line.lineCount_eq, Line.pointCount_eq] at h
  rw [← (Line.equiv blocks).symm.sum_comp] at h
  simpa only [Line.equiv_symm_apply] using h.symm

/-- Mixin class asserting that `blocks : B → Finset P` on finite `P, B` is a `1-(v, k, r)` design:
`|P| = v`, every block has cardinality `k`, and every point lies in `r` blocks. -/
class IsOneDesign [Fintype P] [Fintype B] (blocks : B → Finset P) (v k r : ℕ) : Prop where
  /-- The point set `P` has cardinality `v`. -/
  card_points : Fintype.card P = v
  /-- Every block `blocks b` has cardinality `k`. -/
  card_blocks : ∀ b : B, (blocks b).card = k
  /-- Every point `x : P` lies in `r` blocks. -/
  card_pointPencil : ∀ x : P, (pointPencil blocks x).card = r

/-- Characterization of `IsOneDesign blocks v k r` by point count, block sizes, and degrees. -/
@[simp, grind =]
lemma isOneDesign_iff [Fintype P] [Fintype B] (blocks : B → Finset P) (v k r : ℕ) :
    IsOneDesign blocks v k r ↔ Fintype.card P = v ∧ (∀ b : B, (blocks b).card = k) ∧
      ∀ x : P, (pointPencil blocks x).card = r :=
  ⟨fun h ↦ ⟨h.card_points, h.card_blocks, h.card_pointPencil⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Canonical `Configuration.IsTactical` bridge: every `1-(v, k, r)` design is `(r, k)`-tactical
on `(P, Line blocks)`. -/
theorem IsOneDesign.isTactical [Fintype P] [Fintype B] {blocks : B → Finset P} {v k r : ℕ}
    [hD : IsOneDesign blocks v k r] : Configuration.IsTactical P (Line blocks) r k where
  finite_linesThrough _ := inferInstance
  lineCount_eq x := (Line.lineCount_eq blocks x).trans (hD.card_pointPencil x)
  finite_pointsOn _ := inferInstance
  pointCount_eq l := (Line.pointCount_eq l).trans (hD.card_blocks l.index)

/-- Fundamental double-counting identity `Fintype.card B * k = v * r` for a `1-(v, k, r)` design. -/
theorem IsOneDesign.card_blocks_mul_eq [Fintype P] [Fintype B] {blocks : B → Finset P} {v k r : ℕ}
    [hD : IsOneDesign blocks v k r] : Fintype.card B * k = v * r := by
  have := hD.isTactical
  have h := Configuration.IsTactical.fintypeCard_points_mul_eq_fintypeCard_lines_mul
    (P := P) (L := Line blocks) (r := r) (k := k)
  rw [hD.card_points, Line.fintypeCard_eq] at h
  exact h.symm

/-- The `B × P` `0`-`1` block–point incidence matrix of `blocks : B → Finset P` over `R`, realized
via `Configuration.incidenceMatrix R P (Line blocks)`. -/
noncomputable def incidenceMatrix (R : Type*) [Zero R] [One R] (blocks : B → Finset P) :
    Matrix B P R :=
  Matrix.of fun b x ↦ Configuration.incidenceMatrix R P (Line blocks) x ⟨b⟩

/-- Definitional expansion of `incidenceMatrix R blocks`. -/
lemma incidenceMatrix_def (R : Type*) [Zero R] [One R] (blocks : B → Finset P) :
    incidenceMatrix R blocks =
      Matrix.of fun b x ↦ Configuration.incidenceMatrix R P (Line blocks) x ⟨b⟩ := rfl

/-- Bridge identifying `incidenceMatrix R blocks` with the reindexed transpose of
`Configuration.incidenceMatrix R P (Line blocks)`. -/
lemma incidenceMatrix_eq_transpose_configuration (R : Type*) [Zero R] [One R]
    (blocks : B → Finset P) :
    incidenceMatrix R blocks =
      (Configuration.incidenceMatrix R P (Line blocks))ᵀ.submatrix
        (Line.equiv blocks).symm id := rfl

/-- Entry `(b, x)` of `BlockIncidence.incidenceMatrix R blocks` equals `1` when `x ∈ blocks b`. -/
@[simp, grind =]
lemma incidenceMatrix_apply_of_mem (R : Type*) [Zero R] [One R] {blocks : B → Finset P}
    {b : B} {x : P} (h : x ∈ blocks b) : incidenceMatrix R blocks b x = 1 :=
  Configuration.incidenceMatrix_apply_of_mem (l := (⟨b⟩ : Line blocks)) h

/-- Entry `(b, x)` of `BlockIncidence.incidenceMatrix R blocks` equals `0` when `x ∉ blocks b`. -/
@[simp, grind =]
lemma incidenceMatrix_apply_of_notMem (R : Type*) [Zero R] [One R] {blocks : B → Finset P}
    {b : B} {x : P} (h : x ∉ blocks b) : incidenceMatrix R blocks b x = 0 :=
  Configuration.incidenceMatrix_apply_of_notMem (l := (⟨b⟩ : Line blocks)) h

/-- Entrywise `if`-`then`-`else` evaluation of `incidenceMatrix R blocks`. -/
lemma incidenceMatrix_apply (R : Type*) [Zero R] [One R] (blocks : B → Finset P) (b : B) (x : P)
    [Decidable (x ∈ blocks b)] :
    incidenceMatrix R blocks b x = if x ∈ blocks b then 1 else 0 := by
  by_cases h : x ∈ blocks b <;> simp [h]

/-- Row sum of `incidenceMatrix R blocks` equals `#(blocks b)` cast into `R`. -/
theorem sum_incidenceMatrix_row (R : Type*) [AddCommMonoidWithOne R] [Fintype P]
    (blocks : B → Finset P) (b : B) :
    ∑ x : P, incidenceMatrix R blocks b x = ((blocks b).card : R) := by
  classical simp_rw [incidenceMatrix_apply]; simp

/-- Column sum of `incidenceMatrix R blocks` equals `#(pointPencil blocks x)` cast into `R`. -/
theorem sum_incidenceMatrix_col (R : Type*) [AddCommMonoidWithOne R] [Fintype B]
    (blocks : B → Finset P) (x : P) :
    ∑ b : B, incidenceMatrix R blocks b x = ((pointPencil blocks x).card : R) := by
  classical simp_rw [incidenceMatrix_apply]; rw [Finset.sum_boole]
  exact congrArg Nat.cast (congrArg Finset.card (Finset.ext fun b ↦ by simp))

/-- In a `1-(v, k, r)` design, every row of `incidenceMatrix R blocks` sums to `(k : R)`. -/
theorem IsOneDesign.sum_incidenceMatrix_row_eq [Fintype P] [Fintype B] {blocks : B → Finset P}
    {v k r : ℕ} [hD : IsOneDesign blocks v k r] (R : Type*) [AddCommMonoidWithOne R] (b : B) :
    ∑ x : P, incidenceMatrix R blocks b x = (k : R) := by
  rw [sum_incidenceMatrix_row, hD.card_blocks b]

/-- In a `1-(v, k, r)` design, every column of `incidenceMatrix R blocks` sums to `(r : R)`. -/
theorem IsOneDesign.sum_incidenceMatrix_col_eq [Fintype P] [Fintype B] {blocks : B → Finset P}
    {v k r : ℕ} [hD : IsOneDesign blocks v k r] (R : Type*) [AddCommMonoidWithOne R] (x : P) :
    ∑ b : B, incidenceMatrix R blocks b x = (r : R) := by
  rw [sum_incidenceMatrix_col, hD.card_pointPencil x]

/-- Row dot product of `incidenceMatrix R blocks` equals `#(blocks i ∩ blocks j)` in `R`. -/
theorem incidenceMatrix_row_dotProduct (R : Type*) [NonAssocSemiring R] [Fintype P]
    [DecidableEq P] (blocks : B → Finset P) (i j : B) :
    incidenceMatrix R blocks i ⬝ᵥ incidenceMatrix R blocks j =
      ((blocks i ∩ blocks j).card : R) := by
  calc incidenceMatrix R blocks i ⬝ᵥ incidenceMatrix R blocks j
      = ∑ x : P, if x ∈ blocks i ∧ x ∈ blocks j then (1 : R) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by
          by_cases hi : x ∈ blocks i <;> by_cases hj : x ∈ blocks j <;> simp [hi, hj]
    _ = ∑ x : P, if x ∈ blocks i ∩ blocks j then (1 : R) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by simp only [Finset.mem_inter]
    _ = ((blocks i ∩ blocks j).card : R) := by rw [Finset.sum_boole, Finset.filter_univ_mem]

/-- Self dot product of row `i` of `incidenceMatrix R blocks` equals `#(blocks i)` in `R`. -/
@[simp, grind =]
theorem incidenceMatrix_row_dotProduct_self (R : Type*) [NonAssocSemiring R] [Fintype P]
    (blocks : B → Finset P) (i : B) :
    incidenceMatrix R blocks i ⬝ᵥ incidenceMatrix R blocks i = ((blocks i).card : R) := by
  classical rw [incidenceMatrix_row_dotProduct, Finset.inter_self]

/-- Linear design code `C_R(blocks)` of `blocks : B → Finset P` over any semiring `R`, defined as
the `R`-span of the rows of `incidenceMatrix R blocks`. -/
noncomputable def designCode (R : Type*) [Semiring R] (blocks : B → Finset P) :
    TauCeti.LinearCode R P :=
  Submodule.span R (Set.range (incidenceMatrix R blocks).row)

/-- Definitional expansion of `designCode R blocks` as the row span of
`incidenceMatrix R blocks`. -/
lemma designCode_def (R : Type*) [Semiring R] (blocks : B → Finset P) :
    designCode R blocks = Submodule.span R (Set.range (incidenceMatrix R blocks).row) := rfl

/-- Over a field `F` with finite block index type `B`, `designCode F blocks` coincides with
`(incidenceMatrix F blocks).generatedBy`. -/
@[simp, grind =]
lemma designCode_eq_generatedBy (F : Type*) [Field F] [Fintype B] (blocks : B → Finset P) :
    designCode F blocks = (incidenceMatrix F blocks).generatedBy :=
  (incidenceMatrix F blocks).generatedBy_eq_span_rows.symm

/-- Every row of `incidenceMatrix R blocks` belongs to `designCode R blocks`. -/
lemma incidenceMatrix_row_mem_designCode (R : Type*) [Semiring R] (blocks : B → Finset P)
    (b : B) : incidenceMatrix R blocks b ∈ designCode R blocks :=
  Submodule.subset_span ⟨b, rfl⟩

end OneDesignAndIncidenceMatrix

section ModularIntersectionsAndAutomorphisms
variable {P B : Type*}

/-- Modular block-intersection condition: `#(blocks i) ≡ a [MOD p]` for all `i` and
`#(blocks i ∩ blocks j) ≡ d [MOD p]` for all `i ≠ j`. -/
def HasBlockInterMod [DecidableEq P] (blocks : B → Finset P) (p a d : ℕ) : Prop :=
  (∀ i : B, (blocks i).card ≡ a [MOD p]) ∧
    ∀ ⦃i j : B⦄, i ≠ j → (blocks i ∩ blocks j).card ≡ d [MOD p]

/-- Characterization of `BlockIncidence.HasBlockInterMod` by block sizes and pairwise intersection
sizes modulo `p`. -/
@[simp, grind =]
lemma hasBlockInterMod_iff [DecidableEq P] (blocks : B → Finset P) (p a d : ℕ) :
    HasBlockInterMod blocks p a d ↔ (∀ i : B, (blocks i).card ≡ a [MOD p]) ∧
      ∀ ⦃i j : B⦄, i ≠ j → (blocks i ∩ blocks j).card ≡ d [MOD p] := Iff.rfl

/-- Under `HasBlockInterMod blocks p a d` and `[CharP R p]`, every row of `incidenceMatrix R blocks`
has self dot product `(a : R)`. -/
theorem HasBlockInterMod.incidenceMatrix_row_dotProduct_self_eq [Fintype P] [DecidableEq P]
    {blocks : B → Finset P} {p a d : ℕ} (hD : HasBlockInterMod blocks p a d) (R : Type*)
    [NonAssocSemiring R] [CharP R p] (i : B) :
    incidenceMatrix R blocks i ⬝ᵥ incidenceMatrix R blocks i = (a : R) :=
  (incidenceMatrix_row_dotProduct_self R blocks i).trans (CharP.natCast_eq_natCast' R p (hD.1 i))

/-- Under `HasBlockInterMod blocks p a d` and `[CharP R p]`, distinct rows `i ≠ j` of
`incidenceMatrix R blocks` have dot product `(d : R)`. -/
theorem HasBlockInterMod.incidenceMatrix_row_dotProduct_eq_of_ne [Fintype P] [DecidableEq P]
    {blocks : B → Finset P} {p a d : ℕ} (hD : HasBlockInterMod blocks p a d) (R : Type*)
    [NonAssocSemiring R] [CharP R p] {i j : B} (hij : i ≠ j) :
    incidenceMatrix R blocks i ⬝ᵥ incidenceMatrix R blocks j = (d : R) :=
  (incidenceMatrix_row_dotProduct R blocks i j).trans (CharP.natCast_eq_natCast' R p (hD.2 hij))

/-- Weakly self-orthogonal design of block size `k`: `#(blocks i) = k` and uniform intersection
parity across all `i ≠ j`. -/
def IsWeaklySelfOrthogonal [DecidableEq P] (blocks : B → Finset P) (k : ℕ) : Prop :=
  (∀ i : B, (blocks i).card = k) ∧ ∃ d < 2, ∀ ⦃i j : B⦄, i ≠ j → (blocks i ∩ blocks j).card % 2 = d

/-- Characterization of `BlockIncidence.IsWeaklySelfOrthogonal` by constant block size `k` and
uniform pairwise intersection parity. -/
@[simp, grind =]
lemma isWeaklySelfOrthogonal_iff [DecidableEq P] (blocks : B → Finset P) (k : ℕ) :
    IsWeaklySelfOrthogonal blocks k ↔ (∀ i : B, (blocks i).card = k) ∧
      ∃ d < 2, ∀ ⦃i j : B⦄, i ≠ j → (blocks i ∩ blocks j).card % 2 = d := Iff.rfl

/-- Every weakly self-orthogonal design satisfies `HasBlockInterMod blocks 2 (k % 2) d`. -/
theorem IsWeaklySelfOrthogonal.exists_hasBlockInterMod_two [DecidableEq P] {blocks : B → Finset P}
    {k : ℕ} (hD : IsWeaklySelfOrthogonal blocks k) : ∃ d < 2, HasBlockInterMod blocks 2 (k % 2) d :=
  let ⟨d, hd2, hd⟩ := hD.2
  ⟨d, hd2, fun i ↦ by rw [Nat.ModEq, hD.1 i, Nat.mod_mod],
    fun _ _ hij ↦ by rw [Nat.ModEq, hd hij, Nat.mod_eq_of_lt hd2]⟩

/-- Self-orthogonal design of block size `k`: `k` is even, `#(blocks i) = k`, and all distinct
block intersections `#(blocks i ∩ blocks j)` (`i ≠ j`) are even. -/
def IsSelfOrthogonalDesign [DecidableEq P] (blocks : B → Finset P) (k : ℕ) : Prop :=
  Even k ∧ (∀ i : B, (blocks i).card = k) ∧ ∀ ⦃i j : B⦄, i ≠ j → Even (blocks i ∩ blocks j).card

/-- Characterization of `BlockIncidence.IsSelfOrthogonalDesign` by even constant block size `k` and
even pairwise block intersections. -/
@[simp, grind =]
lemma isSelfOrthogonalDesign_iff [DecidableEq P] (blocks : B → Finset P) (k : ℕ) :
    IsSelfOrthogonalDesign blocks k ↔ Even k ∧ (∀ i : B, (blocks i).card = k) ∧
      ∀ ⦃i j : B⦄, i ≠ j → Even (blocks i ∩ blocks j).card := Iff.rfl

/-- Every self-orthogonal design satisfies `HasBlockInterMod blocks 2 0 0`. -/
theorem IsSelfOrthogonalDesign.hasBlockInterMod_two [DecidableEq P] {blocks : B → Finset P} {k : ℕ}
    (hD : IsSelfOrthogonalDesign blocks k) : HasBlockInterMod blocks 2 0 0 :=
  ⟨fun i ↦ by rw [Nat.ModEq, hD.2.1 i, Nat.even_iff.mp hD.1, Nat.zero_mod],
   fun _ _ hij ↦ by rw [Nat.ModEq, Nat.even_iff.mp (hD.2.2 hij), Nat.zero_mod]⟩

/-- Every self-orthogonal design of block size `k` is weakly self-orthogonal of block size `k`. -/
theorem IsSelfOrthogonalDesign.isWeaklySelfOrthogonal [DecidableEq P] {blocks : B → Finset P}
    {k : ℕ} (hD : IsSelfOrthogonalDesign blocks k) : IsWeaklySelfOrthogonal blocks k :=
  ⟨hD.2.1, 0, by decide, fun _ _ hij ↦ Nat.even_iff.mp (hD.2.2 hij)⟩

/-- Bundled isomorphism between indexed block families `blocks₁ : B₁ → Finset P₁` and
`blocks₂ : B₂ → Finset P₂`, realized as `Configuration.Iso P₁ (Line blocks₁) P₂ (Line blocks₂)`. -/
abbrev Iso {P₁ B₁ P₂ B₂ : Type*} (blocks₁ : B₁ → Finset P₁) (blocks₂ : B₂ → Finset P₂) :
    Type _ :=
  Configuration.Iso P₁ (Line blocks₁) P₂ (Line blocks₂)

namespace Iso

/-- Construct an incidence isomorphism `Iso blocks₁ blocks₂` from explicit bijections `P₁ ≃ P₂`
and `B₁ ≃ B₂` preserving and reflecting block membership. -/
def mkOfEquivs {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}
    (pointEquiv : P₁ ≃ P₂) (blockEquiv : B₁ ≃ B₂)
    (mem_blocks_iff : ∀ (x : P₁) (b : B₁), pointEquiv x ∈ blocks₂ (blockEquiv b) ↔ x ∈ blocks₁ b) :
    Iso blocks₁ blocks₂ where
  pointEquiv := pointEquiv
  lineEquiv := (Line.equiv blocks₁).trans (blockEquiv.trans (Line.equiv blocks₂).symm)
  mem_iff' {x l} := mem_blocks_iff x l.index

/-- Definitional unfolding of `BlockIncidence.Iso.mkOfEquivs`. -/
lemma mkOfEquivs_def {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}
    (pointEquiv : P₁ ≃ P₂) (blockEquiv : B₁ ≃ B₂)
    (mem_blocks_iff : ∀ (x : P₁) (b : B₁), pointEquiv x ∈ blocks₂ (blockEquiv b) ↔ x ∈ blocks₁ b) :
    Iso.mkOfEquivs pointEquiv blockEquiv mem_blocks_iff =
      ⟨pointEquiv, (Line.equiv blocks₁).trans (blockEquiv.trans (Line.equiv blocks₂).symm),
        fun {x l} ↦ mem_blocks_iff x l.index⟩ := rfl

/-- Underlying bijection `B₁ ≃ B₂` on block indices induced by `e : Iso blocks₁ blocks₂`. -/
def blockEquiv {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}
    (e : Iso blocks₁ blocks₂) : B₁ ≃ B₂ :=
  (Line.equiv blocks₁).symm.trans (e.lineEquiv.trans (Line.equiv blocks₂))

/-- Definitional unfolding of `BlockIncidence.Iso.blockEquiv`. -/
lemma blockEquiv_def {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}
    (e : Iso blocks₁ blocks₂) :
    Iso.blockEquiv e =
      (Line.equiv blocks₁).symm.trans (e.lineEquiv.trans (Line.equiv blocks₂)) := rfl

/-- The point bijection of `BlockIncidence.Iso.mkOfEquivs` is the supplied `pointEquiv`. -/
@[simp, grind =]
lemma pointEquiv_mkOfEquivs {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁}
    {blocks₂ : B₂ → Finset P₂} (pointEquiv : P₁ ≃ P₂) (blockEquiv : B₁ ≃ B₂)
    (mem_blocks_iff : ∀ (x : P₁) (b : B₁), pointEquiv x ∈ blocks₂ (blockEquiv b) ↔ x ∈ blocks₁ b) :
    (Iso.mkOfEquivs pointEquiv blockEquiv mem_blocks_iff).pointEquiv = pointEquiv := rfl

/-- The block bijection of `BlockIncidence.Iso.mkOfEquivs` is the supplied `blockEquiv`. -/
@[simp, grind =]
lemma blockEquiv_mkOfEquivs {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁}
    {blocks₂ : B₂ → Finset P₂} (pointEquiv : P₁ ≃ P₂) (blockEquiv : B₁ ≃ B₂)
    (mem_blocks_iff : ∀ (x : P₁) (b : B₁), pointEquiv x ∈ blocks₂ (blockEquiv b) ↔ x ∈ blocks₁ b) :
    Iso.blockEquiv (Iso.mkOfEquivs pointEquiv blockEquiv mem_blocks_iff) = blockEquiv := by
  ext; rfl

/-- The identity block-family isomorphism induces `Equiv.refl B` on block indices. -/
@[simp, grind =]
lemma blockEquiv_refl (blocks : B → Finset P) :
    Iso.blockEquiv (Configuration.Iso.refl P (Line blocks)) = Equiv.refl B := by
  ext; rfl

/-- Inverting a block-family isomorphism inverts its induced `BlockIncidence.Iso.blockEquiv`. -/
@[simp, grind =]
lemma blockEquiv_symm {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}
    (e : Iso blocks₁ blocks₂) : Iso.blockEquiv e.symm = (Iso.blockEquiv e).symm := by
  ext; rfl

/-- Composing block-family isomorphisms composes their induced `BlockIncidence.Iso.blockEquiv`s. -/
@[simp, grind =]
lemma blockEquiv_trans {P₁ B₁ P₂ B₂ P₃ B₃ : Type*} {blocks₁ : B₁ → Finset P₁}
    {blocks₂ : B₂ → Finset P₂} {blocks₃ : B₃ → Finset P₃}
    (e₁ : Iso blocks₁ blocks₂) (e₂ : Iso blocks₂ blocks₃) :
    Iso.blockEquiv (e₁.trans e₂) = (Iso.blockEquiv e₁).trans (Iso.blockEquiv e₂) := by
  ext; rfl

/-- Incidence preservation and reflection of `e : Iso blocks₁ blocks₂` in terms of `blocks`. -/
lemma mem_blocks_iff {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁} {blocks₂ : B₂ → Finset P₂}
    (e : Iso blocks₁ blocks₂) (x : P₁) (b : B₁) :
    e.pointEquiv x ∈ blocks₂ (Iso.blockEquiv e b) ↔ x ∈ blocks₁ b :=
  e.mem_iff (p := x) (l := ⟨b⟩)

/-- Incidence equivalence transported along `e.pointEquiv.symm`. -/
lemma mem_blocks_symm_iff {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁}
    {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) (y : P₂) (b : B₁) :
    e.pointEquiv.symm y ∈ blocks₁ b ↔ y ∈ blocks₂ (Iso.blockEquiv e b) :=
  e.pointEquiv_symm_mem_iff (p := y) (l := ⟨b⟩)

/-- Over any semiring `R`, a block-family isomorphism `e` maps row `b` of `incidenceMatrix R`
to row `Iso.blockEquiv e b` via `LinearEquiv.funCongrLeft R R e.pointEquiv.symm`. -/
theorem funCongrLeft_incidenceMatrix_row {P₁ B₁ P₂ B₂ : Type*} {blocks₁ : B₁ → Finset P₁}
    {blocks₂ : B₂ → Finset P₂} (e : Iso blocks₁ blocks₂) (R : Type*) [Semiring R] (b : B₁) :
    LinearEquiv.funCongrLeft R R e.pointEquiv.symm (incidenceMatrix R blocks₁ b) =
      incidenceMatrix R blocks₂ (Iso.blockEquiv e b) := by
  ext y; classical
  change incidenceMatrix R blocks₁ b (e.pointEquiv.symm y) =
    incidenceMatrix R blocks₂ (Iso.blockEquiv e b) y
  rw [incidenceMatrix_apply, incidenceMatrix_apply]
  exact if_congr (Iso.mem_blocks_symm_iff e y b) rfl rfl

end Iso

/-- Full automorphism group `Aut blocks` of an indexed block family `blocks : B → Finset P`,
realized as `Configuration.Collineation P (Line blocks)`. -/
abbrev Aut (blocks : B → Finset P) : Type _ := Configuration.Collineation P (Line blocks)

namespace Aut

/-- Construct an automorphism `Aut blocks` from explicit permutations of `P` and `B` preserving
and reflecting block membership. -/
def mkOfEquivs {blocks : B → Finset P} (pointEquiv : Equiv.Perm P) (blockEquiv : Equiv.Perm B)
    (mem_blocks_iff : ∀ (x : P) (b : B), pointEquiv x ∈ blocks (blockEquiv b) ↔ x ∈ blocks b) :
    Aut blocks :=
  ⟨Iso.mkOfEquivs pointEquiv blockEquiv mem_blocks_iff⟩

/-- Definitional unfolding of `BlockIncidence.Aut.mkOfEquivs`. -/
lemma mkOfEquivs_def {blocks : B → Finset P} (pointEquiv : Equiv.Perm P)
    (blockEquiv : Equiv.Perm B)
    (mem_blocks_iff : ∀ (x : P) (b : B), pointEquiv x ∈ blocks (blockEquiv b) ↔ x ∈ blocks b) :
    Aut.mkOfEquivs pointEquiv blockEquiv mem_blocks_iff =
      ⟨Iso.mkOfEquivs pointEquiv blockEquiv mem_blocks_iff⟩ := rfl

/-- The underlying `BlockIncidence.Iso` of `BlockIncidence.Aut.mkOfEquivs` is
`BlockIncidence.Iso.mkOfEquivs`. -/
@[simp, grind =]
lemma toIso_mkOfEquivs {blocks : B → Finset P} (pointEquiv : Equiv.Perm P)
    (blockEquiv : Equiv.Perm B)
    (mem_blocks_iff : ∀ (x : P) (b : B), pointEquiv x ∈ blocks (blockEquiv b) ↔ x ∈ blocks b) :
    (Aut.mkOfEquivs pointEquiv blockEquiv mem_blocks_iff).toIso =
      Iso.mkOfEquivs pointEquiv blockEquiv mem_blocks_iff := rfl

/-- Underlying permutation `Equiv.Perm B` on block indices induced by `g : Aut blocks`. -/
def blockEquiv {blocks : B → Finset P} (g : Aut blocks) : Equiv.Perm B :=
  Iso.blockEquiv g.toIso

/-- Definitional unfolding of `BlockIncidence.Aut.blockEquiv`. -/
lemma blockEquiv_def {blocks : B → Finset P} (g : Aut blocks) :
    Aut.blockEquiv g = Iso.blockEquiv g.toIso := rfl

/-- The block permutation of `BlockIncidence.Aut.mkOfEquivs` is the supplied `blockEquiv`. -/
@[simp, grind =]
lemma blockEquiv_mkOfEquivs {blocks : B → Finset P} (pointEquiv : Equiv.Perm P)
    (blockEquiv : Equiv.Perm B)
    (mem_blocks_iff : ∀ (x : P) (b : B), pointEquiv x ∈ blocks (blockEquiv b) ↔ x ∈ blocks b) :
    Aut.blockEquiv (Aut.mkOfEquivs pointEquiv blockEquiv mem_blocks_iff) = blockEquiv := by
  ext; rfl

/-- The identity automorphism induces the identity permutation on block indices. -/
@[simp, grind =]
lemma one_blockEquiv {blocks : B → Finset P} : Aut.blockEquiv (1 : Aut blocks) = 1 := by
  ext; rfl

/-- `BlockIncidence.Aut.blockEquiv` preserves multiplication of automorphisms. -/
@[simp, grind =]
lemma mul_blockEquiv {blocks : B → Finset P} (g h : Aut blocks) :
    Aut.blockEquiv (g * h) = Aut.blockEquiv g * Aut.blockEquiv h := by
  ext; rfl

/-- `BlockIncidence.Aut.blockEquiv` preserves inverses of automorphisms. -/
@[simp, grind =]
lemma inv_blockEquiv {blocks : B → Finset P} (g : Aut blocks) :
    Aut.blockEquiv g⁻¹ = (Aut.blockEquiv g)⁻¹ := by
  ext; rfl

/-- Incidence preservation and reflection of `g : Aut blocks` in terms of `blocks`. -/
lemma mem_blocks_iff {blocks : B → Finset P} (g : Aut blocks) (x : P) (b : B) :
    g.pointEquiv x ∈ blocks (Aut.blockEquiv g b) ↔ x ∈ blocks b :=
  Iso.mem_blocks_iff g.toIso x b

/-- Incidence equivalence of `g : Aut blocks` transported along `g.pointEquiv.symm`. -/
lemma mem_blocks_symm_iff {blocks : B → Finset P} (g : Aut blocks) (y : P) (b : B) :
    g.pointEquiv.symm y ∈ blocks b ↔ y ∈ blocks (Aut.blockEquiv g b) :=
  Iso.mem_blocks_symm_iff g.toIso y b

end Aut

/-- Canonical projection homomorphism `Aut blocks →* Equiv.Perm P`. -/
def autToPointPerm (blocks : B → Finset P) : Aut blocks →* Equiv.Perm P :=
  Configuration.Collineation.pointPermHom

/-- Definitional unfolding of `BlockIncidence.autToPointPerm`. -/
lemma autToPointPerm_def (blocks : B → Finset P) :
    autToPointPerm blocks =
      (Configuration.Collineation.pointPermHom : Aut blocks →* Equiv.Perm P) := rfl

/-- Evaluation of `BlockIncidence.autToPointPerm` on an automorphism `g`. -/
@[simp, grind =] lemma autToPointPerm_apply {blocks : B → Finset P} (g : Aut blocks) :
    autToPointPerm blocks g = g.pointEquiv := rfl

/-- Canonical projection homomorphism `Aut blocks →* Equiv.Perm B`, obtained by conjugating
`Configuration.Collineation.linePermHom` along `Line.equiv blocks`. -/
def autToBlockPerm (blocks : B → Finset P) : Aut blocks →* Equiv.Perm B :=
  ((Line.equiv blocks).permCongrHom.toMonoidHom).comp Configuration.Collineation.linePermHom

/-- Definitional unfolding of `BlockIncidence.autToBlockPerm`. -/
lemma autToBlockPerm_def (blocks : B → Finset P) :
    autToBlockPerm blocks =
      ((Line.equiv blocks).permCongrHom.toMonoidHom).comp
        Configuration.Collineation.linePermHom := rfl

/-- Evaluation of `BlockIncidence.autToBlockPerm` on an automorphism `g`. -/
@[simp, grind =] lemma autToBlockPerm_apply {blocks : B → Finset P} (g : Aut blocks) :
    autToBlockPerm blocks g = Aut.blockEquiv g := by
  ext; rfl

/-- Over any semiring `R`, every design automorphism induces a coordinate permutation automorphism
in `TauCeti.permutationAut (designCode R blocks)`. -/
theorem funCongrLeft_mem_permutationAut_designCode (R : Type*) [Semiring R]
    {blocks : B → Finset P} (g : Aut blocks) :
    LinearEquiv.funCongrLeft R R g.pointEquiv.symm ∈
      TauCeti.permutationAut (designCode R blocks) := by
  have hle : ∀ h : Aut blocks,
      (designCode R blocks).map (LinearEquiv.funCongrLeft R R h.pointEquiv.symm).toLinearMap ≤
        designCode R blocks := fun h ↦ by
    rw [designCode_def, Submodule.map_span_le]
    rintro _ ⟨b, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, Matrix.row_def,
      Iso.funCongrLeft_incidenceMatrix_row h.toIso R b]
    exact Submodule.subset_span ⟨Aut.blockEquiv h b, rfl⟩
  refine TauCeti.mem_permutationAut.mpr ⟨TauCeti.funCongrLeft_mem_permutationGroup g.pointEquiv,
    le_antisymm (hle g) fun x hx ↦ Submodule.mem_map.mpr
      ⟨LinearEquiv.funCongrLeft R R g.pointEquiv x, hle g⁻¹ ⟨x, hx, rfl⟩,
        funext fun y ↦ congrArg x (g.pointEquiv.apply_symm_apply y)⟩⟩

/-- Canonical group homomorphism `Aut blocks →* TauCeti.permutationAut (designCode R blocks)`
over any semiring `R`. -/
noncomputable def autToCodePermAut (R : Type*) [Semiring R] (blocks : B → Finset P) :
    Aut blocks →* TauCeti.permutationAut (designCode R blocks) :=
  ⟨⟨fun g ↦ ⟨LinearEquiv.funCongrLeft R R g.pointEquiv.symm,
    funCongrLeft_mem_permutationAut_designCode R g⟩,
    Subtype.ext (LinearEquiv.ext fun _ ↦ funext fun _ ↦ rfl)⟩,
    fun _ _ ↦ Subtype.ext (LinearEquiv.ext fun _ ↦ funext fun _ ↦ rfl)⟩

/-- The underlying linear equivalence of `BlockIncidence.autToCodePermAut R blocks g` is coordinate
permutation by `g.pointEquiv.symm`. -/
@[simp, grind =]
lemma coe_autToCodePermAut_apply (R : Type*) [Semiring R] (blocks : B → Finset P) (g : Aut blocks) :
    (autToCodePermAut R blocks g : (P → R) ≃ₗ[R] (P → R)) =
      LinearEquiv.funCongrLeft R R g.pointEquiv.symm := rfl

/-- Canonical group homomorphism `Aut blocks →* TauCeti.monomialAut (designCode R blocks)` over
any commutative semiring `R`. -/
noncomputable def autToCodeMonomialAut (R : Type*) [CommSemiring R] (blocks : B → Finset P) :
    Aut blocks →* TauCeti.monomialAut (designCode R blocks) :=
  (Subgroup.inclusion TauCeti.permutationAut_le_monomialAut).comp (autToCodePermAut R blocks)

/-- The underlying linear equivalence of `BlockIncidence.autToCodeMonomialAut R blocks g` is
coordinate permutation by `g.pointEquiv.symm`. -/
@[simp, grind =]
lemma coe_autToCodeMonomialAut_apply (R : Type*) [CommSemiring R] (blocks : B → Finset P)
    (g : Aut blocks) : (autToCodeMonomialAut R blocks g : (P → R) ≃ₗ[R] (P → R)) =
      LinearEquiv.funCongrLeft R R g.pointEquiv.symm := rfl

end ModularIntersectionsAndAutomorphisms

end BlockIncidence

namespace Matrix

section Extensions
variable {R K m n : Type*}

/-- Horizontal extension `[c I_m | M] : Matrix m (m ⊕ n) R` prepending `c • 1` on the left via
`Matrix.fromCols`. -/
noncomputable def extendIdLeft [Zero R] (c : R) (M : Matrix m n R) : Matrix m (m ⊕ n) R := by
  classical exact Matrix.fromCols (Matrix.diagonal fun _ ↦ c) M

/-- Definitional unfolding of `Matrix.extendIdLeft`. -/
lemma extendIdLeft_def [Zero R] (c : R) (M : Matrix m n R) :
    extendIdLeft c M = Matrix.fromCols (@Matrix.diagonal m R (Classical.decEq m) _ fun _ ↦ c) M :=
  rfl

/-- Under `[DecidableEq m]`, `extendIdLeft c M` equals `fromCols (diagonal fun _ ↦ c) M`. -/
lemma extendIdLeft_eq_fromCols [Zero R] [DecidableEq m] (c : R) (M : Matrix m n R) :
    extendIdLeft c M = Matrix.fromCols (Matrix.diagonal fun _ ↦ c) M := by
  ext i (j | j)
  · by_cases h : i = j <;> simp [extendIdLeft_def, h]
  · rfl

/-- Left-block entry evaluation of `Matrix.extendIdLeft c M`. -/
@[simp, grind =]
lemma extendIdLeft_inl [Zero R] [DecidableEq m] (c : R) (M : Matrix m n R) (i j : m) :
    extendIdLeft c M i (Sum.inl j) = if i = j then c else 0 := by
  rw [extendIdLeft_eq_fromCols, Matrix.fromCols_apply_inl, Matrix.diagonal_apply]

/-- Right-block entry evaluation of `Matrix.extendIdLeft c M`. -/
@[simp, grind =]
lemma extendIdLeft_inr [Zero R] (c : R) (M : Matrix m n R) (i : m) (j : n) :
    extendIdLeft c M i (Sum.inr j) = M i j := rfl

/-- Horizontal extension `[M | c 1] : Matrix m (n ⊕ Unit) R` appending a constant column `c` via
`Matrix.fromCols`. -/
def extendOnesRight (c : R) (M : Matrix m n R) : Matrix m (n ⊕ Unit) R :=
  Matrix.fromCols M (Matrix.of fun _ _ ↦ c)

/-- Definitional unfolding of `Matrix.extendOnesRight`. -/
lemma extendOnesRight_def (c : R) (M : Matrix m n R) :
    extendOnesRight c M = Matrix.fromCols M (Matrix.of fun _ _ ↦ c) := rfl

/-- Left-block entry evaluation of `Matrix.extendOnesRight c M`. -/
@[simp, grind =]
lemma extendOnesRight_inl (c : R) (M : Matrix m n R) (i : m) (j : n) :
    extendOnesRight c M i (Sum.inl j) = M i j := rfl

/-- Appended constant-column entry evaluation of `Matrix.extendOnesRight c M`. -/
@[simp, grind =]
lemma extendOnesRight_inr (c : R) (M : Matrix m n R) (i : m) (u : Unit) :
    extendOnesRight c M i (Sum.inr u) = c := rfl

/-- Two-sided horizontal extension `[c₁ I_m | M | c₂ 1] : Matrix m ((m ⊕ n) ⊕ Unit) R`. -/
noncomputable def extendIdLeftOnesRight [Zero R] (c₁ c₂ : R) (M : Matrix m n R) :
    Matrix m ((m ⊕ n) ⊕ Unit) R :=
  extendOnesRight c₂ (extendIdLeft c₁ M)

/-- Definitional unfolding of `Matrix.extendIdLeftOnesRight`. -/
lemma extendIdLeftOnesRight_def [Zero R] (c₁ c₂ : R) (M : Matrix m n R) :
    extendIdLeftOnesRight c₁ c₂ M = extendOnesRight c₂ (extendIdLeft c₁ M) := rfl

/-- Left diagonal-block entry evaluation of `Matrix.extendIdLeftOnesRight c₁ c₂ M`. -/
@[simp, grind =]
lemma extendIdLeftOnesRight_inl_inl [Zero R] [DecidableEq m] (c₁ c₂ : R) (M : Matrix m n R)
    (i j : m) :
    extendIdLeftOnesRight c₁ c₂ M i (Sum.inl (Sum.inl j)) = if i = j then c₁ else 0 := by
  simp [extendIdLeftOnesRight_def]

/-- Middle-block entry evaluation of `Matrix.extendIdLeftOnesRight c₁ c₂ M`. -/
@[simp, grind =]
lemma extendIdLeftOnesRight_inl_inr [Zero R] (c₁ c₂ : R) (M : Matrix m n R) (i : m) (j : n) :
    extendIdLeftOnesRight c₁ c₂ M i (Sum.inl (Sum.inr j)) = M i j := rfl

/-- Right constant-column entry evaluation of `Matrix.extendIdLeftOnesRight c₁ c₂ M`. -/
@[simp, grind =]
lemma extendIdLeftOnesRight_inr [Zero R] (c₁ c₂ : R) (M : Matrix m n R) (i : m) (u : Unit) :
    extendIdLeftOnesRight c₁ c₂ M i (Sum.inr u) = c₂ := rfl

/-- Row dot-product formula for `Matrix.extendIdLeft`. -/
theorem extendIdLeft_row_dotProduct [Semiring R] [Fintype m] [DecidableEq m] [Fintype n]
    (c : R) (M : Matrix m n R) (i j : m) :
    extendIdLeft c M i ⬝ᵥ extendIdLeft c M j = (if i = j then c ^ 2 else 0) + M i ⬝ᵥ M j := by
  simp only [dotProduct, Fintype.sum_sum_type, extendIdLeft_inl, extendIdLeft_inr]; congr 1
  rcases eq_or_ne i j with rfl | hij
  · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp [sq]
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rcases eq_or_ne i k with rfl | hik <;> [simp [Ne.symm hij]; simp [hik]]

/-- Row dot-product formula for `Matrix.extendOnesRight`. -/
theorem extendOnesRight_row_dotProduct [Semiring R] [Fintype n] (c : R) (M : Matrix m n R)
    (i j : m) : extendOnesRight c M i ⬝ᵥ extendOnesRight c M j = M i ⬝ᵥ M j + c ^ 2 := by
  simp [dotProduct, Fintype.sum_sum_type, sq]

/-- Row dot-product formula for `Matrix.extendIdLeftOnesRight`. -/
theorem extendIdLeftOnesRight_row_dotProduct [Semiring R] [Fintype m] [DecidableEq m] [Fintype n]
    (c₁ c₂ : R) (M : Matrix m n R) (i j : m) :
    extendIdLeftOnesRight c₁ c₂ M i ⬝ᵥ extendIdLeftOnesRight c₁ c₂ M j =
      (if i = j then c₁ ^ 2 else 0) + M i ⬝ᵥ M j + c₂ ^ 2 := by
  rw [extendIdLeftOnesRight_def, extendOnesRight_row_dotProduct, extendIdLeft_row_dotProduct]

/-- When `IsUnit c`, the rows of `extendIdLeft c M` are linearly independent. -/
theorem linearIndependent_row_extendIdLeft [Semiring R] {c : R} (hc : IsUnit c)
    (M : Matrix m n R) : LinearIndependent R (extendIdLeft c M).row := by
  classical
  rw [extendIdLeft_eq_fromCols]
  refine Matrix.linearIndependent_row_fromCols_of_left ?_ M
  obtain ⟨u, rfl⟩ := hc
  let f : (m → R) →ₗ[R] (m → R) :=
    { toFun := fun v j ↦ v j * (↑u⁻¹ : R)
      map_add' := fun _ _ ↦ funext fun _ ↦ add_mul _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ mul_assoc _ _ _ }
  refine LinearIndependent.of_comp f ?_
  convert Pi.linearIndependent_single_one m R using 1
  ext i j
  by_cases h : i = j <;> simp [f, h]

/-- Over a field `K`, if `IsUnit c`, `(extendIdLeft c M).generatedBy` has dimension `|m|`. -/
theorem finrank_generatedBy_extendIdLeft [Field K] [Fintype m] {c : K} (hc : IsUnit c)
    (M : Matrix m n K) : Module.finrank K (extendIdLeft c M).generatedBy = Fintype.card m := by
  rw [generatedBy_eq_span_rows, finrank_span_eq_card (linearIndependent_row_extendIdLeft hc M)]

/-- When `IsUnit c₁`, the rows of `extendIdLeftOnesRight c₁ c₂ M` are linearly independent. -/
theorem linearIndependent_row_extendIdLeftOnesRight [Semiring R] {c₁ : R} (hc₁ : IsUnit c₁)
    (c₂ : R) (M : Matrix m n R) : LinearIndependent R (extendIdLeftOnesRight c₁ c₂ M).row :=
  Matrix.linearIndependent_row_fromCols_of_left (linearIndependent_row_extendIdLeft hc₁ M) _

/-- Over a field `K`, if `IsUnit c₁`, `(extendIdLeftOnesRight c₁ c₂ M).generatedBy` has dimension
`Fintype.card m`. -/
theorem finrank_generatedBy_extendIdLeftOnesRight [Field K] [Fintype m] {c₁ : K} (hc₁ : IsUnit c₁)
    (c₂ : K) (M : Matrix m n K) :
    Module.finrank K (extendIdLeftOnesRight c₁ c₂ M).generatedBy = Fintype.card m := by
  rw [generatedBy_eq_span_rows,
    finrank_span_eq_card (linearIndependent_row_extendIdLeftOnesRight hc₁ c₂ M)]

/-- Ambient coordinate extension linear map `(n → R) →ₗ[R] (n ⊕ Unit → R)` appending
`(c * s_inv) * ∑ j, v j`. -/
def extendOnesRightLinearMap [CommSemiring R] [Fintype n] (c s_inv : R) :
    (n → R) →ₗ[R] (n ⊕ Unit → R) where
  toFun v := Sum.elim v (fun _ ↦ (c * s_inv) * ∑ j : n, v j)
  map_add' u v := by ext (j | _) <;> simp [Finset.sum_add_distrib, mul_add]
  map_smul' a v := by ext (j | _) <;> simp [← Finset.mul_sum, mul_left_comm]

/-- Left-block coordinate evaluation of `Matrix.extendOnesRightLinearMap`. -/
@[simp, grind =]
lemma extendOnesRightLinearMap_inl [CommSemiring R] [Fintype n] (c s_inv : R) (v : n → R) (j : n) :
    extendOnesRightLinearMap c s_inv v (Sum.inl j) = v j := rfl

/-- Appended coordinate evaluation of `Matrix.extendOnesRightLinearMap`. -/
@[simp, grind =]
lemma extendOnesRightLinearMap_inr [CommSemiring R] [Fintype n] (c s_inv : R) (v : n → R)
    (u : Unit) : extendOnesRightLinearMap c s_inv v (Sum.inr u) = (c * s_inv) * ∑ j : n, v j := rfl

private lemma vecMul_extendOnesRightLinearMap [CommSemiring R] [Fintype m] [Fintype n]
    (c : R) {s s_inv : R} (hs : s * s_inv = 1) (M : Matrix m n R)
    (hrow : ∀ i : m, ∑ j : n, M i j = s) (a : m → R) :
    extendOnesRightLinearMap c s_inv (a ᵥ* M) = a ᵥ* extendOnesRight c M := by
  ext (j | u); · simp [vecMul, dotProduct]
  · simp only [extendOnesRightLinearMap_inr, vecMul, dotProduct, extendOnesRight_inr]
    have hsum : ∑ j : n, ∑ i : m, a i * M i j = (∑ i : m, a i) * s := by
      rw [Finset.sum_comm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hrow i]
    rw [hsum]; calc c * s_inv * ((∑ i : m, a i) * s) = (∑ i : m, a i) * c * (s * s_inv) := by ring
      _ = ∑ i : m, a i * c := by rw [hs, mul_one, Finset.sum_mul]

/-- Canonical `K`-linear equivalence `M.generatedBy ≃ₗ[K] (extendOnesRight c M).generatedBy` when
every row of `M` has constant invertible sum `s`. -/
noncomputable def generatedByExtendOnesRightEquiv [Field K] [Fintype m] [Fintype n] (c : K)
    {s : K} (hs : IsUnit s) (M : Matrix m n K) (hrow : ∀ i : m, ∑ j : n, M i j = s) :
    M.generatedBy ≃ₗ[K] (extendOnesRight c M).generatedBy where
  toFun x := ⟨extendOnesRightLinearMap c (↑hs.unit⁻¹ : K) x.val, by
    obtain ⟨a, ha⟩ := mem_generatedBy_iff.mp x.property
    exact mem_generatedBy_iff.mpr
      ⟨a, (vecMul_extendOnesRightLinearMap c hs.mul_val_inv M hrow a).symm.trans (congrArg _ ha)⟩⟩
  map_add' x y := Subtype.ext (map_add (extendOnesRightLinearMap c (↑hs.unit⁻¹ : K)) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (extendOnesRightLinearMap c (↑hs.unit⁻¹ : K)) r x.val)
  invFun y := ⟨y.val ∘ Sum.inl, by
    obtain ⟨a, ha⟩ := mem_generatedBy_iff.mp y.property
    exact mem_generatedBy_iff.mpr ⟨a, funext fun j ↦ by
      simpa [vecMul, dotProduct] using congrFun ha (Sum.inl j)⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv y := by
    apply Subtype.ext; obtain ⟨a, ha⟩ := mem_generatedBy_iff.mp y.property
    have hinl : y.val ∘ Sum.inl = a ᵥ* M := funext fun j ↦ by
      simpa [vecMul, dotProduct] using (congrFun ha (Sum.inl j)).symm
    change extendOnesRightLinearMap c (↑hs.unit⁻¹ : K) (y.val ∘ Sum.inl) = y.val
    rw [hinl, vecMul_extendOnesRightLinearMap c hs.mul_val_inv M hrow a, ha]

/-- Forward ambient evaluation of `Matrix.generatedByExtendOnesRightEquiv`. -/
@[simp, grind =]
lemma coe_generatedByExtendOnesRightEquiv_apply [Field K] [Fintype m] [Fintype n] (c : K)
    {s : K} (hs : IsUnit s) (M : Matrix m n K) (hrow : ∀ i : m, ∑ j : n, M i j = s)
    (x : M.generatedBy) : (generatedByExtendOnesRightEquiv c hs M hrow x : n ⊕ Unit → K) =
      extendOnesRightLinearMap c (↑hs.unit⁻¹ : K) x.val := rfl

/-- Inverse ambient evaluation of `Matrix.generatedByExtendOnesRightEquiv` as projection to `n`. -/
@[simp, grind =]
lemma coe_generatedByExtendOnesRightEquiv_symm_apply [Field K] [Fintype m] [Fintype n] (c : K)
    {s : K} (hs : IsUnit s) (M : Matrix m n K) (hrow : ∀ i : m, ∑ j : n, M i j = s)
    (y : (extendOnesRight c M).generatedBy) :
    ((generatedByExtendOnesRightEquiv c hs M hrow).symm y : n → K) = y.val ∘ Sum.inl := rfl

/-- Explicit `K`-linear equivalence `(extendOnesRight 0 M).generatedBy ≃ₗ[K] M.generatedBy`
via projection `y ↦ y ∘ Sum.inl` and zero-padding `x ↦ Sum.elim x 0`. -/
noncomputable def generatedByExtendOnesRightZeroEquiv [Field K] [Fintype m] (M : Matrix m n K) :
    (extendOnesRight 0 M).generatedBy ≃ₗ[K] M.generatedBy where
  toFun y := ⟨y.val ∘ Sum.inl, by
    obtain ⟨a, ha⟩ := mem_generatedBy_iff.mp y.property
    exact mem_generatedBy_iff.mpr ⟨a, funext fun j ↦ by
      simpa [vecMul, dotProduct] using congrFun ha (Sum.inl j)⟩⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun x := ⟨Sum.elim x.val 0, by
    obtain ⟨a, ha⟩ := mem_generatedBy_iff.mp x.property
    exact mem_generatedBy_iff.mpr ⟨a, funext fun k ↦ by
      cases k <;> simp [vecMul, dotProduct, ← ha]⟩⟩
  left_inv y := by
    apply Subtype.ext; obtain ⟨a, ha⟩ := mem_generatedBy_iff.mp y.property
    ext (j | u); · rfl
    · simpa [vecMul, dotProduct] using congrFun ha (Sum.inr u)
  right_inv _ := Subtype.ext rfl

/-- Forward ambient evaluation of `Matrix.generatedByExtendOnesRightZeroEquiv` as projection to
`n`. -/
@[simp, grind =]
lemma coe_generatedByExtendOnesRightZeroEquiv_apply [Field K] [Fintype m] (M : Matrix m n K)
    (y : (extendOnesRight 0 M).generatedBy) :
    (generatedByExtendOnesRightZeroEquiv M y : n → K) = y.val ∘ Sum.inl := rfl

/-- Inverse ambient evaluation of `Matrix.generatedByExtendOnesRightZeroEquiv` as zero-padding. -/
@[simp, grind =]
lemma coe_generatedByExtendOnesRightZeroEquiv_symm_apply [Field K] [Fintype m] (M : Matrix m n K)
    (x : M.generatedBy) :
    ((generatedByExtendOnesRightZeroEquiv M).symm x : n ⊕ Unit → K) = Sum.elim x.val 0 := rfl

/-- Canonical `K`-linear equivalence `(extendOnesRight c M).generatedBy ≃ₗ[K] M.generatedBy` when
every row of `M` sums to `s` and `s = 0 → c = 0`. -/
noncomputable def generatedByExtendOnesRightEquivOfImp [Field K] [Fintype m] [Fintype n] (c : K)
    {s : K} (M : Matrix m n K) (hrow : ∀ i : m, ∑ j : n, M i j = s) (hsc : s = 0 → c = 0) :
    (extendOnesRight c M).generatedBy ≃ₗ[K] M.generatedBy :=
  @dite _ (s = 0) (Classical.propDecidable (s = 0))
    (fun hs ↦ (LinearEquiv.ofEq _ _ (by rw [hsc hs])).trans (generatedByExtendOnesRightZeroEquiv M))
    (fun hs ↦ (generatedByExtendOnesRightEquiv c (IsUnit.mk0 s hs) M hrow).symm)

/-- Forward ambient evaluation of `Matrix.generatedByExtendOnesRightEquivOfImp` as projection to
`n`. -/
@[simp, grind =]
lemma coe_generatedByExtendOnesRightEquivOfImp_apply [Field K] [Fintype m] [Fintype n] (c : K)
    {s : K} (M : Matrix m n K) (hrow : ∀ i : m, ∑ j : n, M i j = s) (hsc : s = 0 → c = 0)
    (y : (extendOnesRight c M).generatedBy) :
    (generatedByExtendOnesRightEquivOfImp c M hrow hsc y : n → K) = y.val ∘ Sum.inl := by
  dsimp only [generatedByExtendOnesRightEquivOfImp]; split_ifs <;> rfl

/-- Left-block evaluation of the inverse of `Matrix.generatedByExtendOnesRightEquivOfImp`. -/
@[simp, grind =]
lemma coe_generatedByExtendOnesRightEquivOfImp_symm_apply_inl [Field K] [Fintype m] [Fintype n]
    (c : K) {s : K} (M : Matrix m n K) (hrow : ∀ i : m, ∑ j : n, M i j = s) (hsc : s = 0 → c = 0)
    (x : M.generatedBy) (j : n) :
    ((generatedByExtendOnesRightEquivOfImp c M hrow hsc).symm x : n ⊕ Unit → K) (Sum.inl j) =
      x.val j := by dsimp only [generatedByExtendOnesRightEquivOfImp]; split_ifs <;> rfl

/-- When every row of `M` has constant invertible sum `s`, appending `c 1` preserves `finrank` of
`Matrix.generatedBy`. -/
theorem finrank_generatedBy_extendOnesRight_of_isUnit [Field K] [Fintype m] [Fintype n] (c : K)
    {s : K} (hs : IsUnit s) (M : Matrix m n K) (hrow : ∀ i : m, ∑ j : n, M i j = s) :
    Module.finrank K (extendOnesRight c M).generatedBy = Module.finrank K M.generatedBy :=
  (generatedByExtendOnesRightEquiv c hs M hrow).symm.finrank_eq

/-- When every row of `M` sums to `s` with `s = 0 → c = 0`, appending `c 1` preserves `finrank` of
`Matrix.generatedBy`. -/
theorem finrank_generatedBy_extendOnesRight [Field K] [Fintype m] [Fintype n] (c : K)
    {s : K} (M : Matrix m n K) (hrow : ∀ i : m, ∑ j : n, M i j = s) (hsc : s = 0 → c = 0) :
    Module.finrank K (extendOnesRight c M).generatedBy = Module.finrank K M.generatedBy :=
  (generatedByExtendOnesRightEquivOfImp c M hrow hsc).finrank_eq

/-- Row-orthogonality criterion for `Submodule.IsSelfOrthogonal` on
`Submodule.span R (Set.range M.row)` over any commutative semiring `R`. -/
theorem isSelfOrthogonal_span_range_row_of_dotProduct [CommSemiring R] [Fintype n]
    (M : Matrix m n R) (hortho : ∀ i j : m, M i ⬝ᵥ M j = 0) :
    (Submodule.span R (Set.range M.row)).IsSelfOrthogonal := by
  rw [Submodule.isSelfOrthogonal_iff_le, Submodule.span_le]; rintro _ ⟨j, rfl⟩
  change M.row j ∈ (Submodule.span R (Set.range M.row)).euclideanDual
  rw [Submodule.mem_euclideanDual_span]; rintro _ ⟨i, rfl⟩; exact hortho i j

/-- Euclidean self-orthogonality criterion for the row span of `extendIdLeft c M` over any
commutative semiring `R`. -/
theorem isSelfOrthogonal_span_extendIdLeft [CommSemiring R] [Fintype m] [Fintype n] (c : R)
    (M : Matrix m n R) (hdiag : ∀ i : m, c ^ 2 + M i ⬝ᵥ M i = 0)
    (hoff : ∀ ⦃i j : m⦄, i ≠ j → M i ⬝ᵥ M j = 0) :
    (Submodule.span R (Set.range (extendIdLeft c M).row)).IsSelfOrthogonal := by
  classical
  refine isSelfOrthogonal_span_range_row_of_dotProduct _ fun i j ↦ ?_
  rw [extendIdLeft_row_dotProduct]
  rcases eq_or_ne i j with rfl | hij <;> [simpa using hdiag i; simp [hij, hoff hij]]

/-- Euclidean self-orthogonality criterion for the row span of `extendOnesRight c M` over any
commutative semiring `R`. -/
theorem isSelfOrthogonal_span_extendOnesRight [CommSemiring R] [Fintype n] (c : R)
    (M : Matrix m n R) (hortho : ∀ i j : m, M i ⬝ᵥ M j + c ^ 2 = 0) :
    (Submodule.span R (Set.range (extendOnesRight c M).row)).IsSelfOrthogonal :=
  isSelfOrthogonal_span_range_row_of_dotProduct _ fun i j ↦ by
    rw [extendOnesRight_row_dotProduct, hortho i j]

/-- Euclidean self-orthogonality criterion for the row span of `extendIdLeftOnesRight c₁ c₂ M` over
any commutative semiring `R`. -/
theorem isSelfOrthogonal_span_extendIdLeftOnesRight [CommSemiring R] [Fintype m] [Fintype n]
    (c₁ c₂ : R) (M : Matrix m n R) (hdiag : ∀ i : m, c₁ ^ 2 + M i ⬝ᵥ M i + c₂ ^ 2 = 0)
    (hoff : ∀ ⦃i j : m⦄, i ≠ j → M i ⬝ᵥ M j + c₂ ^ 2 = 0) :
    (Submodule.span R (Set.range (extendIdLeftOnesRight c₁ c₂ M).row)).IsSelfOrthogonal := by
  classical
  refine isSelfOrthogonal_span_range_row_of_dotProduct _ fun i j ↦ ?_
  rw [extendIdLeftOnesRight_row_dotProduct]
  rcases eq_or_ne i j with rfl | hij <;> [simpa using hdiag i; simp [hij, hoff hij]]

/-- Row-orthogonality criterion for `Submodule.IsSelfOrthogonal` on `M.generatedBy`. -/
theorem isSelfOrthogonal_generatedBy_of_row_dotProduct [Field K] [Fintype m] [Fintype n]
    (M : Matrix m n K) (hortho : ∀ i j : m, M i ⬝ᵥ M j = 0) : M.generatedBy.IsSelfOrthogonal := by
  rw [generatedBy_eq_span_rows]; exact isSelfOrthogonal_span_range_row_of_dotProduct M hortho

/-- Euclidean self-orthogonality criterion for `(extendIdLeft c M).generatedBy`. -/
theorem isSelfOrthogonal_generatedBy_extendIdLeft [Field K] [Fintype m] [Fintype n] (c : K)
    (M : Matrix m n K) (hdiag : ∀ i : m, c ^ 2 + M i ⬝ᵥ M i = 0)
    (hoff : ∀ ⦃i j : m⦄, i ≠ j → M i ⬝ᵥ M j = 0) :
    (extendIdLeft c M).generatedBy.IsSelfOrthogonal := by
  rw [generatedBy_eq_span_rows]; exact isSelfOrthogonal_span_extendIdLeft c M hdiag hoff

/-- Euclidean self-duality criterion for `(extendIdLeft c M).generatedBy` when
`Fintype.card m = Fintype.card n` and `c ≠ 0`. -/
theorem isSelfDual_generatedBy_extendIdLeft [Field K] [Fintype m] [Fintype n] {c : K} (hc : c ≠ 0)
    (M : Matrix m n K) (hcard : Fintype.card m = Fintype.card n)
    (hdiag : ∀ i : m, c ^ 2 + M i ⬝ᵥ M i = 0) (hoff : ∀ ⦃i j : m⦄, i ≠ j → M i ⬝ᵥ M j = 0) :
    (extendIdLeft c M).generatedBy.IsSelfDual :=
  Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq.mpr
    ⟨isSelfOrthogonal_generatedBy_extendIdLeft c M hdiag hoff, by
      rw [finrank_generatedBy_extendIdLeft (IsUnit.mk0 c hc) M, Fintype.card_sum, hcard, two_mul]⟩

/-- Euclidean self-orthogonality criterion for `(extendOnesRight c M).generatedBy`. -/
theorem isSelfOrthogonal_generatedBy_extendOnesRight [Field K] [Fintype m] [Fintype n] (c : K)
    (M : Matrix m n K) (hortho : ∀ i j : m, M i ⬝ᵥ M j + c ^ 2 = 0) :
    (extendOnesRight c M).generatedBy.IsSelfOrthogonal := by
  rw [generatedBy_eq_span_rows]; exact isSelfOrthogonal_span_extendOnesRight c M hortho

/-- Euclidean self-orthogonality criterion for `(extendIdLeftOnesRight c₁ c₂ M).generatedBy`. -/
theorem isSelfOrthogonal_generatedBy_extendIdLeftOnesRight [Field K] [Fintype m] [Fintype n]
    (c₁ c₂ : K) (M : Matrix m n K) (hdiag : ∀ i : m, c₁ ^ 2 + M i ⬝ᵥ M i + c₂ ^ 2 = 0)
    (hoff : ∀ ⦃i j : m⦄, i ≠ j → M i ⬝ᵥ M j + c₂ ^ 2 = 0) :
    (extendIdLeftOnesRight c₁ c₂ M).generatedBy.IsSelfOrthogonal := by
  rw [generatedBy_eq_span_rows]
  exact isSelfOrthogonal_span_extendIdLeftOnesRight c₁ c₂ M hdiag hoff

end Extensions

end Matrix

namespace BlockIncidence

section TonchevCharP
variable {P B R F : Type*} [Fintype P] [DecidableEq P]

/-- Characteristic-`p` self-orthogonality of `designCode R blocks` over any commutative semiring `R`
of characteristic `p` under `HasBlockInterMod blocks p a d`. -/
theorem HasBlockInterMod.isSelfOrthogonal_designCode [CommSemiring R] {blocks : B → Finset P}
    {p a d : ℕ} [CharP R p] (hD : HasBlockInterMod blocks p a d) (ha : (a : R) = 0)
    (hd : (d : R) = 0) : (designCode R blocks).IsSelfOrthogonal := by
  rw [designCode_def]
  refine Matrix.isSelfOrthogonal_span_range_row_of_dotProduct _ fun i j ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · rw [hD.incidenceMatrix_row_dotProduct_self_eq R i, ha]
  · rw [hD.incidenceMatrix_row_dotProduct_eq_of_ne R hij, hd]

/-- Characteristic-`p` self-orthogonality of the row span of `[c₁ I_B | M_R | c₂ 1]` over any
commutative semiring `R` of characteristic `p`. -/
theorem HasBlockInterMod.isSelfOrthogonal_span_extendIdLeftOnesRight [Fintype B] [CommSemiring R]
    {blocks : B → Finset P} {p a d : ℕ} [CharP R p] (hD : HasBlockInterMod blocks p a d)
    (c₁ c₂ : R) (hdiag : c₁ ^ 2 + (a : R) + c₂ ^ 2 = 0) (hoff : (d : R) + c₂ ^ 2 = 0) :
    (Submodule.span R (Set.range
      (Matrix.extendIdLeftOnesRight c₁ c₂ (incidenceMatrix R blocks)).row)).IsSelfOrthogonal :=
  Matrix.isSelfOrthogonal_span_extendIdLeftOnesRight c₁ c₂ _
    (fun i ↦ by rw [hD.incidenceMatrix_row_dotProduct_self_eq R i, hdiag])
    (fun _ _ hij ↦ by rw [hD.incidenceMatrix_row_dotProduct_eq_of_ne R hij, hoff])

/-- Characteristic-`p` self-orthogonality of the row span of `[c I_B | M_R]` over any commutative
semiring `R` of characteristic `p`. -/
theorem HasBlockInterMod.isSelfOrthogonal_span_extendIdLeft [Fintype B] [CommSemiring R]
    {blocks : B → Finset P} {p a d : ℕ} [CharP R p] (hD : HasBlockInterMod blocks p a d) (c : R)
    (hdiag : c ^ 2 + (a : R) = 0) (hd : (d : R) = 0) :
    (Submodule.span R
      (Set.range (Matrix.extendIdLeft c (incidenceMatrix R blocks)).row)).IsSelfOrthogonal :=
  Matrix.isSelfOrthogonal_span_extendIdLeft c _
    (fun i ↦ by rw [hD.incidenceMatrix_row_dotProduct_self_eq R i, hdiag])
    (fun _ _ hij ↦ by rw [hD.incidenceMatrix_row_dotProduct_eq_of_ne R hij, hd])

/-- Characteristic-`p` self-orthogonality of the row span of `[M_R | c 1]` over any commutative
semiring `R` of characteristic `p`. -/
theorem HasBlockInterMod.isSelfOrthogonal_span_extendOnesRight [CommSemiring R]
    {blocks : B → Finset P} {p a d : ℕ} [CharP R p] (hD : HasBlockInterMod blocks p a d) (c : R)
    (ha : (a : R) + c ^ 2 = 0) (hd : (d : R) + c ^ 2 = 0) :
    (Submodule.span R
      (Set.range (Matrix.extendOnesRight c (incidenceMatrix R blocks)).row)).IsSelfOrthogonal :=
  Matrix.isSelfOrthogonal_span_extendOnesRight c _ fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · rw [hD.incidenceMatrix_row_dotProduct_self_eq R i, ha]
    · rw [hD.incidenceMatrix_row_dotProduct_eq_of_ne R hij, hd]

/-- Characteristic-`p` self-orthogonality of `[c₁ I_B | M | c₂ 1]` over a field `F`. -/
theorem HasBlockInterMod.isSelfOrthogonal_extendIdLeftOnesRight [Fintype B] [Field F]
    {blocks : B → Finset P} {p a d : ℕ} [CharP F p] (hD : HasBlockInterMod blocks p a d)
    (c₁ c₂ : F) (hdiag : c₁ ^ 2 + (a : F) + c₂ ^ 2 = 0) (hoff : (d : F) + c₂ ^ 2 = 0) :
    (Matrix.extendIdLeftOnesRight c₁ c₂
      (incidenceMatrix F blocks)).generatedBy.IsSelfOrthogonal := by
  rw [Matrix.generatedBy_eq_span_rows]
  exact hD.isSelfOrthogonal_span_extendIdLeftOnesRight c₁ c₂ hdiag hoff

/-- Characteristic-`p` self-orthogonality of `[c I_B | M]` over a field `F`. -/
theorem HasBlockInterMod.isSelfOrthogonal_extendIdLeft [Fintype B] [Field F]
    {blocks : B → Finset P} {p a d : ℕ} [CharP F p] (hD : HasBlockInterMod blocks p a d) (c : F)
    (hdiag : c ^ 2 + (a : F) = 0) (hd : (d : F) = 0) :
    (Matrix.extendIdLeft c (incidenceMatrix F blocks)).generatedBy.IsSelfOrthogonal := by
  rw [Matrix.generatedBy_eq_span_rows]; exact hD.isSelfOrthogonal_span_extendIdLeft c hdiag hd

/-- Characteristic-`p` self-duality of `[c I_B | M]` when `|B| = |P|` and `c ≠ 0`. -/
theorem HasBlockInterMod.isSelfDual_extendIdLeft [Fintype B] [Field F] {blocks : B → Finset P}
    {p a d : ℕ} [CharP F p] (hD : HasBlockInterMod blocks p a d) {c : F} (hc : c ≠ 0)
    (hcard : Fintype.card B = Fintype.card P) (hdiag : c ^ 2 + (a : F) = 0) (hd : (d : F) = 0) :
    (Matrix.extendIdLeft c (incidenceMatrix F blocks)).generatedBy.IsSelfDual :=
  Matrix.isSelfDual_generatedBy_extendIdLeft hc _ hcard
    (fun i ↦ by rw [hD.incidenceMatrix_row_dotProduct_self_eq F i, hdiag])
    (fun _ _ hij ↦ by rw [hD.incidenceMatrix_row_dotProduct_eq_of_ne F hij, hd])

/-- Characteristic-`p` self-orthogonality of `[M | c 1]` over a field `F`. -/
theorem HasBlockInterMod.isSelfOrthogonal_extendOnesRight [Fintype B] [Field F]
    {blocks : B → Finset P} {p a d : ℕ} [CharP F p] (hD : HasBlockInterMod blocks p a d) (c : F)
    (ha : (a : F) + c ^ 2 = 0) (hd : (d : F) + c ^ 2 = 0) :
    (Matrix.extendOnesRight c (incidenceMatrix F blocks)).generatedBy.IsSelfOrthogonal := by
  rw [Matrix.generatedBy_eq_span_rows]; exact hD.isSelfOrthogonal_span_extendOnesRight c ha hd

end TonchevCharP

section TonchevBinaryAndWitnesses
variable {P B : Type*}

/-- **Tonchev's Theorem (Case 1 — even `k`, even `d`)**: every self-orthogonal design generates a
binary self-orthogonal `designCode (ZMod 2) blocks`. -/
theorem IsSelfOrthogonalDesign.isSelfOrthogonal_designCode_zmod2 [Fintype P] [DecidableEq P]
    {blocks : B → Finset P} {k : ℕ} (hD : IsSelfOrthogonalDesign blocks k) :
    (designCode (ZMod 2) blocks).IsSelfOrthogonal :=
  hD.hasBlockInterMod_two.isSelfOrthogonal_designCode (R := ZMod 2) rfl rfl

/-- **Tonchev's Theorem (Case 2 — even `k`, odd `d`)**: `[I_B | M | 1]` generates a binary
self-orthogonal code of length `|B| + |P| + 1`. -/
theorem tonchev_isSelfOrthogonal_extendIdLeftOnesRight_zmod2 [Fintype P] [Fintype B]
    [DecidableEq P] {blocks : B → Finset P} {k : ℕ} (hk_even : Even k)
    (hk : ∀ b : B, (blocks b).card = k)
    (hinter : ∀ ⦃i j : B⦄, i ≠ j → Odd (blocks i ∩ blocks j).card) :
    (Matrix.extendIdLeftOnesRight 1 1
      (incidenceMatrix (ZMod 2) blocks)).generatedBy.IsSelfOrthogonal :=
  HasBlockInterMod.isSelfOrthogonal_extendIdLeftOnesRight (a := 0) (d := 1)
    ⟨fun i ↦ by rw [Nat.ModEq, hk i, Nat.even_iff.mp hk_even, Nat.zero_mod],
     fun _ _ hij ↦ by rw [Nat.ModEq, Nat.odd_iff.mp (hinter hij), Nat.one_mod]⟩
    1 1 (by decide) (by decide)

/-- Dimension `|B|` of the binary code generated by `[I_B | M | 1]`. -/
theorem tonchev_finrank_extendIdLeftOnesRight_zmod2 [Fintype B] (blocks : B → Finset P) :
    Module.finrank (ZMod 2)
      (Matrix.extendIdLeftOnesRight 1 1 (incidenceMatrix (ZMod 2) blocks)).generatedBy =
      Fintype.card B :=
  Matrix.finrank_generatedBy_extendIdLeftOnesRight isUnit_one 1 _

/-- **Tonchev's Theorem (Case 3 — odd `k`, even `d`)**: `[I_B | M]` generates a binary
self-orthogonal code of length `|B| + |P|` and dimension `|B|`. -/
theorem tonchev_isSelfOrthogonal_extendIdLeft_zmod2 [Fintype P] [Fintype B] [DecidableEq P]
    {blocks : B → Finset P} {k : ℕ} (hk_odd : Odd k) (hk : ∀ b : B, (blocks b).card = k)
    (hinter : ∀ ⦃i j : B⦄, i ≠ j → Even (blocks i ∩ blocks j).card) :
    (Matrix.extendIdLeft 1 (incidenceMatrix (ZMod 2) blocks)).generatedBy.IsSelfOrthogonal :=
  HasBlockInterMod.isSelfOrthogonal_extendIdLeft (a := 1) (d := 0)
    ⟨fun i ↦ by rw [Nat.ModEq, hk i, Nat.odd_iff.mp hk_odd, Nat.one_mod],
     fun _ _ hij ↦ by rw [Nat.ModEq, Nat.even_iff.mp (hinter hij), Nat.zero_mod]⟩ 1 (by decide) rfl

/-- Dimension `|B|` of the binary code generated by `[I_B | M]`. -/
theorem tonchev_finrank_extendIdLeft_zmod2 [Fintype B] (blocks : B → Finset P) :
    Module.finrank (ZMod 2)
      (Matrix.extendIdLeft 1 (incidenceMatrix (ZMod 2) blocks)).generatedBy = Fintype.card B :=
  Matrix.finrank_generatedBy_extendIdLeft isUnit_one _

/-- **Tonchev's Self-Dual Corollary (Case 3 with `|B| = |P|`)**: when `k` is odd, distinct block
intersections are even, and `Fintype.card B = Fintype.card P`, `[I_B | M]` generates a binary
self-dual code. -/
theorem tonchev_isSelfDual_extendIdLeft_zmod2 [Fintype P] [Fintype B] [DecidableEq P]
    {blocks : B → Finset P} {k : ℕ} (hk_odd : Odd k) (hk : ∀ b : B, (blocks b).card = k)
    (hinter : ∀ ⦃i j : B⦄, i ≠ j → Even (blocks i ∩ blocks j).card)
    (hcard : Fintype.card B = Fintype.card P) :
    (Matrix.extendIdLeft 1 (incidenceMatrix (ZMod 2) blocks)).generatedBy.IsSelfDual :=
  HasBlockInterMod.isSelfDual_extendIdLeft (a := 1) (d := 0)
    ⟨fun i ↦ by rw [Nat.ModEq, hk i, Nat.odd_iff.mp hk_odd, Nat.one_mod],
     fun _ _ hij ↦ by rw [Nat.ModEq, Nat.even_iff.mp (hinter hij), Nat.zero_mod]⟩
    one_ne_zero hcard (by decide) rfl

/-- **Tonchev's Theorem (Case 4 — odd `k`, odd `d`)**: `[M | 1]` generates a binary self-orthogonal
code of length `|P| + 1`. -/
theorem tonchev_isSelfOrthogonal_extendOnesRight_zmod2 [Fintype P] [Fintype B] [DecidableEq P]
    {blocks : B → Finset P} {k : ℕ} (hk_odd : Odd k) (hk : ∀ b : B, (blocks b).card = k)
    (hinter : ∀ ⦃i j : B⦄, i ≠ j → Odd (blocks i ∩ blocks j).card) :
    (Matrix.extendOnesRight 1 (incidenceMatrix (ZMod 2) blocks)).generatedBy.IsSelfOrthogonal :=
  HasBlockInterMod.isSelfOrthogonal_extendOnesRight (a := 1) (d := 1)
    ⟨fun i ↦ by rw [Nat.ModEq, hk i, Nat.odd_iff.mp hk_odd, Nat.one_mod],
     fun _ _ hij ↦ by rw [Nat.ModEq, Nat.odd_iff.mp (hinter hij), Nat.one_mod]⟩
    1 (by decide) (by decide)

/-- In Case 4 (odd `k`), `[M | 1]` has the same binary code dimension as `designCode (ZMod 2)`. -/
theorem tonchev_finrank_extendOnesRight_zmod2 [Finite P] [Fintype B] {blocks : B → Finset P}
    {k : ℕ} (hk_odd : Odd k) (hk : ∀ b : B, (blocks b).card = k) :
    Module.finrank (ZMod 2)
      (Matrix.extendOnesRight 1 (incidenceMatrix (ZMod 2) blocks)).generatedBy =
      Module.finrank (ZMod 2) (designCode (ZMod 2) blocks) := by
  cases nonempty_fintype P; rw [designCode_eq_generatedBy]
  refine Matrix.finrank_generatedBy_extendOnesRight_of_isUnit 1 (s := (1 : ZMod 2)) isUnit_one _
    fun b ↦ ?_
  rw [sum_incidenceMatrix_row, hk b]
  exact CharP.natCast_eq_natCast' (ZMod 2) 2 (by rw [Nat.ModEq, Nat.odd_iff.mp hk_odd, Nat.one_mod])

/-- Concrete `1-(4, 2, 1)` pair-partition block family `{0, 1}, {2, 3}` on `Fin 4`. -/
def pairPartitionBlocksFin4 (i : Fin 2) : Finset (Fin 4) := if i = 0 then {0, 1} else {2, 3}

/-- Definitional unfolding of `BlockIncidence.pairPartitionBlocksFin4`. -/
lemma pairPartitionBlocksFin4_def (i : Fin 2) :
    pairPartitionBlocksFin4 i = if i = 0 then {0, 1} else {2, 3} := rfl

/-- The `0`-th block of `BlockIncidence.pairPartitionBlocksFin4` is `{0, 1}`. -/
@[simp, grind =] lemma pairPartitionBlocksFin4_zero : pairPartitionBlocksFin4 0 = {0, 1} := rfl

/-- The `1`-st block of `BlockIncidence.pairPartitionBlocksFin4` is `{2, 3}`. -/
@[simp, grind =] lemma pairPartitionBlocksFin4_one : pairPartitionBlocksFin4 1 = {2, 3} := rfl

/-- `pairPartitionBlocksFin4` realizes a `1-(4, 2, 1)` design on `Fin 4`. -/
instance instIsOneDesignPairPartitionFin4 : IsOneDesign pairPartitionBlocksFin4 4 2 1 where
  card_points := by decide
  card_blocks := by decide
  card_pointPencil x := by rw [card_pointPencil_eq_sum_ite]; revert x; decide

/-- `pairPartitionBlocksFin4` is a self-orthogonal design of block size `2` on `Fin 4`. -/
theorem isSelfOrthogonalDesign_pairPartitionBlocksFin4 :
    IsSelfOrthogonalDesign pairPartitionBlocksFin4 2 := by
  rw [isSelfOrthogonalDesign_iff]; refine ⟨by decide, by decide, ?_⟩
  intro i j hij; revert i j hij; decide

/-- Joint `[Nontrivial]` positive witness for `IsOneDesign`, `IsSelfOrthogonalDesign`,
`IsWeaklySelfOrthogonal`, and `HasBlockInterMod` on `Fin 4`. -/
theorem exists_nontrivial_isSelfOrthogonalDesign :
    ∃ (P B : Type) (_ : Nontrivial P) (_ : Fintype P) (_ : Fintype B) (_ : DecidableEq P)
      (blocks : B → Finset P), IsOneDesign blocks 4 2 1 ∧ IsSelfOrthogonalDesign blocks 2 ∧
      IsWeaklySelfOrthogonal blocks 2 ∧ HasBlockInterMod blocks 2 0 0 :=
  ⟨Fin 4, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    pairPartitionBlocksFin4, inferInstance, isSelfOrthogonalDesign_pairPartitionBlocksFin4,
    isSelfOrthogonalDesign_pairPartitionBlocksFin4.isWeaklySelfOrthogonal,
    isSelfOrthogonalDesign_pairPartitionBlocksFin4.hasBlockInterMod_two⟩

/-- Negative witness: constant empty blocks on `Fin 4` fail `IsOneDesign`. -/
theorem exists_not_isOneDesign_fin4 :
    ∃ blocks : Fin 2 → Finset (Fin 4), ¬ IsOneDesign blocks 4 2 1 :=
  ⟨fun _ ↦ ∅, fun h ↦ by have h0 := h.card_blocks 0; simp at h0⟩

/-- Negative witness: overlapping pairs `{0, 1}, {1, 2}` on `Fin 4` fail
`IsSelfOrthogonalDesign` of block size `2`. -/
theorem exists_not_isSelfOrthogonalDesign_fin4 :
    ∃ blocks : Fin 2 → Finset (Fin 4), ¬ IsSelfOrthogonalDesign blocks 2 := by
  refine ⟨fun i ↦ if i = 0 then {0, 1} else {1, 2}, fun h ↦ ?_⟩
  have h01 := h.2.2 (show (0 : Fin 2) ≠ 1 by decide); revert h01; decide

/-- Negative witness: the three pairs `{0, 1}, {2, 3}, {0, 2}` on `Fin 4` have both even and odd
pairwise intersections and thus fail `IsWeaklySelfOrthogonal` of block size `2`. -/
theorem exists_not_isWeaklySelfOrthogonal_fin4 :
    ∃ blocks : Fin 3 → Finset (Fin 4), ¬ IsWeaklySelfOrthogonal blocks 2 := by
  refine ⟨fun | 0 => {0, 1} | 1 => {2, 3} | 2 => {0, 2}, fun h ↦ ?_⟩
  rcases h.2 with ⟨d, _, hd⟩
  have h01 := hd (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := hd (show (0 : Fin 3) ≠ 2 by decide)
  have heq : (({0, 1} : Finset (Fin 4)) ∩ {2, 3}).card % 2 =
      (({0, 1} : Finset (Fin 4)) ∩ {0, 2}).card % 2 := h01.trans h02.symm
  revert heq; decide

/-- Negative witness: overlapping pairs `{0, 1}, {1, 2}` on `Fin 4` fail
`HasBlockInterMod blocks 2 0 0`. -/
theorem exists_not_hasBlockInterMod_fin4 :
    ∃ blocks : Fin 2 → Finset (Fin 4), ¬ HasBlockInterMod blocks 2 0 0 := by
  refine ⟨fun i ↦ if i = 0 then {0, 1} else {1, 2}, fun h ↦ ?_⟩
  have h01 := h.2 (show (0 : Fin 2) ≠ 1 by decide); revert h01; decide

end TonchevBinaryAndWitnesses

end BlockIncidence
