module

public import PaperLib.Combinatorics.Configuration.Tactical

/-!
# Block Designs, Incidence Matrices, Fisher's Inequality, and Symmetric Designs

Pairwise balanced configurations, `(k, m)`-block designs, Steiner `2`-designs, `0`-`1` incidence
matrices, Gram and rank-one perturbation determinants, Fisher's inequality, Ryser's dual design
theorem, and Schützenberger's even-`v` theorem on `(P, L)` with `[Membership P L]`.

## Main declarations

- `Configuration.pairLineCount`, `Configuration.blockInterCount`, `Configuration.IsBlockDesign`,
  `Configuration.IsPairwiseBalanced`, `Configuration.IsSteinerTwoDesign`,
  `Configuration.replicationNumber`: design classes, `PartialLinear` bridges, and divisibility.
- `Configuration.incidenceMatrix`, `Configuration.det_smul_one_add_smul_ones`,
  `Configuration.det_incidenceMatrix_mul_transpose`: incidence matrix, Gram matrix, and determinant.
- `Configuration.IsBlockDesign.card_points_le_card_lines`,
  `Configuration.instIsSteinerTwoDesignFinsetCardTwo`: Fisher's inequality and `S(2, 2, 4)`.
- `Configuration.IsBlockDesign.dual_of_card_eq`,
  `Configuration.IsBlockDesign.isSquare_sub_of_even_card`,
  `Configuration.not_isBlockDesign_twentyTwo_seven_two`,
  `Configuration.ProjectivePlane.instIsSteinerTwoDesign`, `Configuration.FanoComplLine`: Ryser's and
  Schützenberger's theorems, `(22, 7, 2)` nonexistence, projective plane and `(7, 4, 2)` witnesses.
-/

@[expose] public section
open scoped Matrix
namespace Configuration

section PairAndBlockCounts
/-- Number of lines passing simultaneously through points `p₁` and `p₂`. -/
noncomputable def pairLineCount {P : Type*} (L : Type*) [Membership P L] (p₁ p₂ : P) : ℕ :=
  Nat.card {l : L // p₁ ∈ l ∧ p₂ ∈ l}

/-- Definitional unfolding of `Configuration.pairLineCount`. -/
lemma pairLineCount_def {P : Type*} (L : Type*) [Membership P L] (p₁ p₂ : P) :
    pairLineCount L p₁ p₂ = Nat.card {l : L // p₁ ∈ l ∧ p₂ ∈ l} := rfl

/-- The diagonal `pairLineCount L p p` equals `lineCount L p`. -/
@[simp, grind =] lemma pairLineCount_self {P : Type*} (L : Type*) [Membership P L] (p : P) :
    pairLineCount L p p = lineCount L p :=
  Nat.card_congr ⟨fun l ↦ ⟨l.val, l.property.1⟩, fun l ↦ ⟨l.val, l.property, l.property⟩, fun _ ↦
      rfl, fun _ ↦ rfl⟩

/-- Symmetry of `Configuration.pairLineCount` in its two point arguments. -/
lemma pairLineCount_comm {P : Type*} (L : Type*) [Membership P L] (p₁ p₂ : P) :
    pairLineCount L p₁ p₂ = pairLineCount L p₂ p₁ :=
  Nat.card_congr ⟨fun l ↦ ⟨l.val, l.property.symm⟩, fun l ↦ ⟨l.val, l.property.symm⟩, fun _ ↦ rfl,
      fun _ ↦ rfl⟩

/-- Number of points lying simultaneously on blocks `l₁` and `l₂`. -/
noncomputable def blockInterCount (P : Type*) {L : Type*} [Membership P L] (l₁ l₂ : L) : ℕ :=
  Nat.card {p : P // p ∈ l₁ ∧ p ∈ l₂}

/-- Definitional unfolding of `Configuration.blockInterCount`. -/
lemma blockInterCount_def (P : Type*) {L : Type*} [Membership P L] (l₁ l₂ : L) :
    blockInterCount P l₁ l₂ = Nat.card {p : P // p ∈ l₁ ∧ p ∈ l₂} := rfl

/-- The diagonal `blockInterCount P l l` equals `pointCount P l`. -/
@[simp, grind =] lemma blockInterCount_self (P : Type*) {L : Type*} [Membership P L] (l : L) :
    blockInterCount P l l = pointCount P l :=
  Nat.card_congr ⟨fun p ↦ ⟨p.val, p.property.1⟩, fun p ↦ ⟨p.val, p.property, p.property⟩, fun _ ↦
      rfl, fun _ ↦ rfl⟩

/-- Symmetry of `Configuration.blockInterCount` in its two block arguments. -/
lemma blockInterCount_comm (P : Type*) {L : Type*} [Membership P L] (l₁ l₂ : L) :
    blockInterCount P l₁ l₂ = blockInterCount P l₂ l₁ :=
  Nat.card_congr ⟨fun p ↦ ⟨p.val, p.property.symm⟩, fun p ↦ ⟨p.val, p.property.symm⟩, fun _ ↦ rfl,
      fun _ ↦ rfl⟩

/-- In `(Dual L, Dual P)`, `pairLineCount` equals `blockInterCount` of the underlying blocks. -/
@[simp, grind =] lemma Dual.pairLineCount_eq {P L : Type*} [Membership P L] (l₁ l₂ : Dual L) :
    pairLineCount (Dual P) l₁ l₂ = blockInterCount P (Dual.ofDual l₁) (Dual.ofDual l₂) :=
  Nat.card_congr
    ⟨fun p ↦ ⟨Dual.ofDual p.val, Dual.ofDual_mem.mpr p.property.1, Dual.ofDual_mem.mpr
        p.property.2⟩,
      fun p ↦ ⟨Dual.toDual p.val, Dual.ofDual_mem.mp
          (by simpa [Dual.ofDual_toDual] using p.property.1),
        Dual.ofDual_mem.mp (by simpa [Dual.ofDual_toDual] using p.property.2)⟩,
      fun p ↦ Subtype.ext (Dual.toDual_ofDual p.val), fun p ↦ Subtype.ext
          (Dual.ofDual_toDual p.val)⟩

/-- In `(Dual L, Dual P)`, `blockInterCount` equals `pairLineCount` of the underlying points. -/
lemma Dual.blockInterCount_eq {P L : Type*} [Membership P L] (p₁ p₂ : Dual P) :
    blockInterCount (Dual L) p₁ p₂ = pairLineCount L (Dual.ofDual p₁) (Dual.ofDual p₂) :=
  Nat.card_congr
    ⟨fun l ↦ ⟨Dual.ofDual l.val, Dual.ofDual_mem.mpr l.property.1, Dual.ofDual_mem.mpr
        l.property.2⟩,
      fun l ↦ ⟨Dual.toDual l.val, Dual.ofDual_mem.mp
          (by simpa [Dual.ofDual_toDual] using l.property.1),
        Dual.ofDual_mem.mp (by simpa [Dual.ofDual_toDual] using l.property.2)⟩,
      fun l ↦ Subtype.ext (Dual.toDual_ofDual l.val), fun l ↦ Subtype.ext
          (Dual.ofDual_toDual l.val)⟩
end PairAndBlockCounts

namespace Iso
variable {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
/-- Equivalence between lines joining `p₁, p₂` and lines joining their images under `e`. -/
def pairLinesEquiv (e : Iso P₁ L₁ P₂ L₂) (p₁ p₂ : P₁) :
    {l : L₁ // p₁ ∈ l ∧ p₂ ∈ l} ≃ {l : L₂ // e.pointEquiv p₁ ∈ l ∧ e.pointEquiv p₂ ∈ l} :=
  ⟨fun l ↦ ⟨e.lineEquiv l.val, e.mem_iff.mpr l.property.1, e.mem_iff.mpr l.property.2⟩,
    fun l ↦ ⟨e.lineEquiv.symm l.val, e.pointEquiv_mem_iff.mp l.property.1, e.pointEquiv_mem_iff.mp
        l.property.2⟩,
    fun l ↦ Subtype.ext (e.lineEquiv.symm_apply_apply l.val),
    fun l ↦ Subtype.ext (e.lineEquiv.apply_symm_apply l.val)⟩

/-- Underlying line of `e.pairLinesEquiv p₁ p₂ l` is `e.lineEquiv l.1`. -/
@[simp, grind =] lemma coe_pairLinesEquiv (e : Iso P₁ L₁ P₂ L₂) (p₁ p₂ : P₁)
    (l : {l : L₁ // p₁ ∈ l ∧ p₂ ∈ l}) : (e.pairLinesEquiv p₁ p₂ l : L₂) = e.lineEquiv l.val := rfl

/-- Underlying line of `(e.pairLinesEquiv p₁ p₂).symm l` is `e.lineEquiv.symm l.1`. -/
@[simp, grind =] lemma coe_pairLinesEquiv_symm (e : Iso P₁ L₁ P₂ L₂) (p₁ p₂ : P₁)
    (l : {l : L₂ // e.pointEquiv p₁ ∈ l ∧ e.pointEquiv p₂ ∈ l}) :
    ((e.pairLinesEquiv p₁ p₂).symm l : L₁) = e.lineEquiv.symm l.val := rfl

/-- Incidence isomorphisms preserve `Configuration.pairLineCount`. -/
@[simp, grind =] lemma pairLineCount_eq (e : Iso P₁ L₁ P₂ L₂) (p₁ p₂ : P₁) :
    pairLineCount L₂ (e.pointEquiv p₁) (e.pointEquiv p₂) = pairLineCount L₁ p₁ p₂ :=
  (Nat.card_congr (e.pairLinesEquiv p₁ p₂)).symm

/-- Equivalence between common points of `l₁, l₂` and common points of their images under `e`. -/
def blockInterEquiv (e : Iso P₁ L₁ P₂ L₂) (l₁ l₂ : L₁) :
    {p : P₁ // p ∈ l₁ ∧ p ∈ l₂} ≃ {p : P₂ // p ∈ e.lineEquiv l₁ ∧ p ∈ e.lineEquiv l₂} :=
  ⟨fun p ↦ ⟨e.pointEquiv p.val, e.mem_iff.mpr p.property.1, e.mem_iff.mpr p.property.2⟩,
    fun p ↦ ⟨e.pointEquiv.symm p.val, e.mem_lineEquiv_iff.mp p.property.1, e.mem_lineEquiv_iff.mp
        p.property.2⟩,
    fun p ↦ Subtype.ext (e.pointEquiv.symm_apply_apply p.val),
    fun p ↦ Subtype.ext (e.pointEquiv.apply_symm_apply p.val)⟩

/-- Underlying point of `e.blockInterEquiv l₁ l₂ p` is `e.pointEquiv p.1`. -/
@[simp, grind =] lemma coe_blockInterEquiv (e : Iso P₁ L₁ P₂ L₂) (l₁ l₂ : L₁)
    (p : {p : P₁ // p ∈ l₁ ∧ p ∈ l₂}) : (e.blockInterEquiv l₁ l₂ p : P₂) = e.pointEquiv p.val := rfl

/-- Underlying point of `(e.blockInterEquiv l₁ l₂).symm p` is `e.pointEquiv.symm p.1`. -/
@[simp, grind =] lemma coe_blockInterEquiv_symm (e : Iso P₁ L₁ P₂ L₂) (l₁ l₂ : L₁)
    (p : {p : P₂ // p ∈ e.lineEquiv l₁ ∧ p ∈ e.lineEquiv l₂}) :
    ((e.blockInterEquiv l₁ l₂).symm p : P₁) = e.pointEquiv.symm p.val := rfl

/-- Incidence isomorphisms preserve `Configuration.blockInterCount`. -/
@[simp, grind =] lemma blockInterCount_eq (e : Iso P₁ L₁ P₂ L₂) (l₁ l₂ : L₁) :
    blockInterCount P₂ (e.lineEquiv l₁) (e.lineEquiv l₂) = blockInterCount P₁ l₁ l₂ :=
  (Nat.card_congr (e.blockInterEquiv l₁ l₂)).symm
end Iso
/-- A configuration `(P, L)` is *`m`-pairwise balanced* if distinct points share finitely many
(`m`) lines. -/
class IsPairwiseBalanced (P L : Type*) [Membership P L] (m : ℕ) : Prop where
  /-- Every pair of distinct points lies on finitely many common lines. -/
  finite_pairLines : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → Finite {l : L // p₁ ∈ l ∧ p₂ ∈ l} := by
    intro _ _ _; infer_instance
  /-- Every pair of distinct points has `pairLineCount` equal to `m`. -/
  pairLineCount_eq : ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → pairLineCount L p₁ p₂ = m

/-- A `(k, m)`-block design is a `k`-line-regular, `m`-pairwise balanced configuration. -/
class IsBlockDesign (P L : Type*) [Membership P L] (k m : ℕ) : Prop extends
    IsLineRegular P L k, IsPairwiseBalanced P L m

/-- A Steiner `2`-design of block size `k` is a `(k, 1)`-block design with `2 ≤ k`. -/
class IsSteinerTwoDesign (P L : Type*) [Membership P L] (k : ℕ) : Prop extends
    IsBlockDesign P L k 1 where
  /-- Every block has size at least `2`. -/
  two_le : 2 ≤ k
section DesignAPI
variable {P L : Type*} [Membership P L] {k m : ℕ}
/-- Explicit characterization of `Configuration.IsPairwiseBalanced`. -/
@[simp, grind =] lemma isPairwiseBalanced_iff : IsPairwiseBalanced P L m ↔
    (∀ {p₁ p₂ : P}, p₁ ≠ p₂ → Finite {l : L // p₁ ∈ l ∧ p₂ ∈ l}) ∧
      ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → pairLineCount L p₁ p₂ = m :=
  ⟨fun h ↦ ⟨h.finite_pairLines, h.pairLineCount_eq⟩, fun ⟨hf, h⟩ ↦ ⟨hf, h⟩⟩

/-- Explicit characterization of `Configuration.IsBlockDesign`. -/
@[simp, grind =] lemma isBlockDesign_iff : IsBlockDesign P L k m ↔
    ((∀ l : L, Finite {p : P // p ∈ l}) ∧ ∀ l : L, pointCount P l = k) ∧
      (∀ {p₁ p₂ : P}, p₁ ≠ p₂ → Finite {l : L // p₁ ∈ l ∧ p₂ ∈ l}) ∧
      ∀ {p₁ p₂ : P}, p₁ ≠ p₂ → pairLineCount L p₁ p₂ = m :=
  ⟨fun h ↦ ⟨⟨h.finite_pointsOn, h.pointCount_eq⟩, h.finite_pairLines, h.pairLineCount_eq⟩,
    fun ⟨⟨hfl, hl⟩, hfp, hp⟩ ↦ { finite_pointsOn := hfl, pointCount_eq := hl,
                                 finite_pairLines := hfp, pairLineCount_eq := hp }⟩

/-- Explicit characterization of `Configuration.IsSteinerTwoDesign`. -/
@[simp, grind =] lemma isSteinerTwoDesign_iff :
    IsSteinerTwoDesign P L k ↔ (∀ l : L, pointCount P l = k) ∧
      (∀ {p₁ p₂ : P}, p₁ ≠ p₂ → pairLineCount L p₁ p₂ = 1) ∧ 2 ≤ k :=
  ⟨fun h ↦ ⟨h.pointCount_eq, h.pairLineCount_eq, h.two_le⟩, fun ⟨hl, hp, hk⟩ ↦
    { finite_pointsOn := fun l ↦ Nat.finite_of_card_ne_zero (by rw [← pointCount, hl l]; omega)
      pointCount_eq := hl
      finite_pairLines := fun hne ↦
        Nat.finite_of_card_ne_zero (by rw [← pairLineCount_def, hp hne]; decide)
      pairLineCount_eq := hp, two_le := hk }⟩

/-- Pairwise balance of `(Dual L, Dual P)` as finite uniform block-intersection count. -/
lemma Dual.isPairwiseBalanced_iff : IsPairwiseBalanced (Dual L) (Dual P) m ↔
    (∀ {l₁ l₂ : L}, l₁ ≠ l₂ → Finite {p : P // p ∈ l₁ ∧ p ∈ l₂}) ∧
      ∀ {l₁ l₂ : L}, l₁ ≠ l₂ → blockInterCount P l₁ l₂ = m :=
  Configuration.isPairwiseBalanced_iff.trans <| and_congr
    ⟨fun hf _ _ hne ↦ @Finite.of_equiv _ _ (hf (Dual.toDual.injective.ne hne))
      ⟨fun p ↦ ⟨Dual.ofDual p.val, p.property.1, p.property.2⟩, fun p ↦ ⟨Dual.toDual p.val,
          p.property.1, p.property.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩,
     fun hf _ _ hne ↦ @Finite.of_equiv _ _ (hf (Dual.ofDual.injective.ne hne))
      ⟨fun p ↦ ⟨Dual.toDual p.val, p.property.1, p.property.2⟩, fun p ↦ ⟨Dual.ofDual p.val,
          p.property.1, p.property.2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
    ⟨fun h _ _ hne ↦ by simpa [Dual.pairLineCount_eq] using h (Dual.toDual.injective.ne hne),
      fun h _ _ hne ↦ (Dual.pairLineCount_eq _ _).trans (h (Dual.ofDual.injective.ne hne))⟩

/-- In a `1`-pairwise balanced configuration, distinct points lie on a unique common line. -/
theorem IsPairwiseBalanced.existsUnique_line [IsPairwiseBalanced P L 1] {p₁ p₂ : P}
    (hne : p₁ ≠ p₂) : ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l := by
  obtain ⟨⟨l, hl⟩, huniq⟩ :=
    Nat.card_eq_one_iff_exists.mp (IsPairwiseBalanced.pairLineCount_eq (L := L) hne)
  exact ⟨l, hl, fun l' hl' ↦ congrArg Subtype.val (huniq ⟨l', hl'⟩)⟩

/-- Every `1`-pairwise balanced configuration is partial linear. -/
instance instPartialLinearOfIsPairwiseBalancedOne [IsPairwiseBalanced P L 1] : PartialLinear P L :=
  partialLinear_iff.mpr fun {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ ↦ by
    rcases eq_or_ne p₁ p₂ with rfl | hp
    · exact Or.inl rfl
    · obtain ⟨l, -, huniq⟩ := IsPairwiseBalanced.existsUnique_line (L := L) hp
      exact Or.inr ((huniq l₁ ⟨h₁₁, h₂₁⟩).trans (huniq l₂ ⟨h₁₂, h₂₂⟩).symm)

/-- In a Steiner `2`-design, every pair of distinct points lies on a unique block. -/
theorem IsSteinerTwoDesign.existsUnique_line [IsSteinerTwoDesign P L k] {p₁ p₂ : P}
    (hne : p₁ ≠ p₂) : ∃! l : L, p₁ ∈ l ∧ p₂ ∈ l := IsPairwiseBalanced.existsUnique_line hne

/-- Every Steiner `2`-design is partial linear. -/
lemma IsSteinerTwoDesign.partialLinear [IsSteinerTwoDesign P L k] : PartialLinear P L :=
  inferInstance
end DesignAPI

section IsoDesign
variable {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂] {k m : ℕ}
/-- Pairwise balance is invariant under incidence isomorphism. -/
lemma Iso.isPairwiseBalanced_iff (e : Iso P₁ L₁ P₂ L₂) :
    IsPairwiseBalanced P₁ L₁ m ↔ IsPairwiseBalanced P₂ L₂ m := by
  simp only [Configuration.isPairwiseBalanced_iff]
  exact ⟨fun ⟨hf, h⟩ ↦ ⟨fun hne ↦ @Finite.of_equiv _ _ (hf (e.pointEquiv.symm.injective.ne hne))
      (e.symm.pairLinesEquiv _ _).symm,
      fun hne ↦ (e.symm.pairLineCount_eq _ _).symm.trans (h (e.pointEquiv.symm.injective.ne hne))⟩,
    fun ⟨hf, h⟩ ↦ ⟨fun hne ↦ @Finite.of_equiv _ _ (hf (e.pointEquiv.injective.ne hne))
      (e.pairLinesEquiv _ _).symm,
      fun hne ↦ (e.pairLineCount_eq _ _).symm.trans (h (e.pointEquiv.injective.ne hne))⟩⟩

/-- Being a `(k, m)`-block design is invariant under incidence isomorphism. -/
lemma Iso.isBlockDesign_iff (e : Iso P₁ L₁ P₂ L₂) :
    IsBlockDesign P₁ L₁ k m ↔ IsBlockDesign P₂ L₂ k m := by
  rw [Configuration.isBlockDesign_iff, Configuration.isBlockDesign_iff,
    ← Configuration.isLineRegular_iff, ← Configuration.isPairwiseBalanced_iff,
    ← Configuration.isLineRegular_iff, ← Configuration.isPairwiseBalanced_iff,
    e.isLineRegular_iff, e.isPairwiseBalanced_iff]

/-- Being a Steiner `2`-design of block size `k` is invariant under incidence isomorphism. -/
lemma Iso.isSteinerTwoDesign_iff (e : Iso P₁ L₁ P₂ L₂) :
    IsSteinerTwoDesign P₁ L₁ k ↔ IsSteinerTwoDesign P₂ L₂ k := by
  simp only [Configuration.isSteinerTwoDesign_iff]
  exact ⟨fun ⟨hl, hp, hk⟩ ↦ ⟨fun l ↦ (e.symm.pointCount_eq l).symm.trans (hl _),
      fun hne ↦ (e.symm.pairLineCount_eq _ _).symm.trans (hp (e.pointEquiv.symm.injective.ne hne)),
      hk⟩, fun ⟨hl, hp, hk⟩ ↦ ⟨fun l ↦ (e.pointCount_eq l).symm.trans (hl _),
      fun hne ↦ (e.pairLineCount_eq _ _).symm.trans (hp (e.pointEquiv.injective.ne hne)), hk⟩⟩
end IsoDesign

section ReplicationAndDivisibility
/-- Replication number `⌊(|P| - 1) * m / (k - 1)⌋` of a `(k, m)`-block design on `P`. -/
noncomputable def replicationNumber (P : Type*) (k m : ℕ) : ℕ := (Nat.card P - 1) * m / (k - 1)

/-- Definitional unfolding of `Configuration.replicationNumber`. -/
lemma replicationNumber_def (P : Type*) (k m : ℕ) :
    replicationNumber P k m = (Nat.card P - 1) * m / (k - 1) := rfl

/-- `Fintype.card` expression for `Configuration.replicationNumber`. -/
lemma replicationNumber_eq_fintypeCard (P : Type*) [Fintype P] (k m : ℕ) :
    replicationNumber P k m = (Fintype.card P - 1) * m / (k - 1) := by simp [replicationNumber_def]

variable {P L : Type*} [Membership P L] {k m : ℕ}

private def pointedFlagSigmaEquiv (p : P) :
    (Σ q : {q : P // q ≠ p}, {l : L // p ∈ l ∧ q.val ∈ l}) ≃
      (Σ l : {l : L // p ∈ l}, {q : P // q ∈ l.val ∧ q ≠ p}) :=
  ⟨fun x ↦ ⟨⟨x.2.val, x.2.property.1⟩, ⟨x.1.val, x.2.property.2, x.1.property⟩⟩,
    fun y ↦ ⟨⟨y.2.val, y.2.property.2⟩, ⟨y.1.val, y.1.property, y.2.property.1⟩⟩, fun _ ↦ rfl, fun
        _ ↦ rfl⟩

private lemma card_puncturedBlock [Finite P] (p : P) {l : L} (hpl : p ∈ l) :
    Nat.card {q : P // q ∈ l ∧ q ≠ p} = pointCount P l - 1 := by
  classical
  cases nonempty_fintype P; simp only [pointCount, Nat.card_eq_fintype_card]
  rw [← Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ l) (· ≠ p)),
    Fintype.card_subtype_compl fun x : {q : P // q ∈ l} ↦ x.val = p]
  have h1 : Fintype.card {x : {q : P // q ∈ l} // x.val = p} = 1 := by
    convert Fintype.card_subtype_eq (⟨p, hpl⟩ : {q : P // q ∈ l}) using 2; simp [Subtype.ext_iff]
  rw [h1]

/-- Pointed-flag double counting (`Fintype.card`): `lineCount L p * (k - 1) = (|P| - 1) * m`. -/
theorem IsBlockDesign.lineCount_mul_pred_eq_fintypeCard [Fintype P] [Finite L]
    [IsBlockDesign P L k m] (p : P) : lineCount L p * (k - 1) = (Fintype.card P - 1) * m := by
  classical
  cases nonempty_fintype L
  have hcongr := Fintype.card_congr (pointedFlagSigmaEquiv (L := L) p)
  rw [Fintype.card_sigma, Fintype.card_sigma] at hcongr
  have hleft : ∑ q : {q : P // q ≠ p}, Fintype.card {l : L // p ∈ l ∧ q.val ∈ l} =
      (Fintype.card P - 1) * m := by
    have hfib : ∀ q : {q : P // q ≠ p}, Fintype.card {l : L // p ∈ l ∧ q.val ∈ l} = m := fun q ↦ by
      rw [← Nat.card_eq_fintype_card, ← pairLineCount_def]
      exact IsPairwiseBalanced.pairLineCount_eq (m := m) q.property.symm
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hright : ∑ l : {l : L // p ∈ l}, Fintype.card {q : P // q ∈ l.val ∧ q ≠ p} =
      lineCount L p * (k - 1) := by
    have hfib : ∀ l : {l : L // p ∈ l}, Fintype.card {q : P // q ∈ l.val ∧ q ≠ p} = k - 1 :=
      fun l ↦ by rw [← Nat.card_eq_fintype_card, card_puncturedBlock p l.property,
        IsLineRegular.pointCount_eq (P := P) (k := k) l.val]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, ← lineCount]
  exact hright.symm.trans (hcongr.symm.trans hleft)

/-- Pointed-flag double counting (`Nat.card`): `lineCount L p * (k - 1) = (Nat.card P - 1) * m`. -/
theorem IsBlockDesign.lineCount_mul_pred_eq [Finite P] [Finite L] [IsBlockDesign P L k m] (p : P) :
    lineCount L p * (k - 1) = (Nat.card P - 1) * m := by
  cases nonempty_fintype P; cases nonempty_fintype L
  simpa only [Nat.card_eq_fintype_card] using
    IsBlockDesign.lineCount_mul_pred_eq_fintypeCard (P := P) (L := L) (k := k) (m := m) p

/-- Subtraction-free form: `lineCount L p + (Nat.card P - 1) * m = lineCount L p * k`. -/
theorem IsBlockDesign.lineCount_add_card_pred_mul_eq [Finite P] [Finite L]
    [IsBlockDesign P L k m] (p : P) : lineCount L p + (Nat.card P - 1) * m = lineCount L p * k := by
  rw [← IsBlockDesign.lineCount_mul_pred_eq (P := P) (L := L) (k := k) (m := m) p]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · classical
    cases nonempty_fintype P; cases nonempty_fintype L
    have hempty : IsEmpty {l : L // p ∈ l} := ⟨fun ⟨l, hpl⟩ ↦ by
      have hpc : Fintype.card {q : P // q ∈ l} = 0 := by
        rw [← Nat.card_eq_fintype_card, ← pointCount]
        exact IsLineRegular.pointCount_eq (P := P) (k := 0) l
      exact Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨⟨p, hpl⟩⟩) hpc⟩
    simp [lineCount]
  · rw [add_comm, ← Nat.mul_add_one, Nat.sub_add_cancel hk]

/-- In a finite `(k, m)`-block design with `2 ≤ k`, `lineCount L p = replicationNumber P k m`. -/
theorem IsBlockDesign.lineCount_eq_replicationNumber [Finite P] [Finite L]
    [IsBlockDesign P L k m] (hk : 2 ≤ k) (p : P) : lineCount L p = replicationNumber P k m := by
  rw [replicationNumber_def,
    ← IsBlockDesign.lineCount_mul_pred_eq (P := P) (L := L) (k := k) (m := m) p,
    Nat.mul_div_cancel _ (by omega)]

/-- A finite `(k, m)`-block design with `2 ≤ k` is `replicationNumber P k m`-point-regular. -/
theorem IsBlockDesign.isPointRegular [Finite P] [Finite L] [IsBlockDesign P L k m] (hk : 2 ≤ k) :
    IsPointRegular P L (replicationNumber P k m) :=
  { lineCount_eq := IsBlockDesign.lineCount_eq_replicationNumber hk }

/-- A finite `(k, m)`-block design with `2 ≤ k` is `(replicationNumber P k m, k)`-tactical. -/
theorem IsBlockDesign.isTactical [Finite P] [Finite L] [IsBlockDesign P L k m] (hk : 2 ≤ k) :
    IsTactical P L (replicationNumber P k m) k :=
  { lineCount_eq := IsBlockDesign.lineCount_eq_replicationNumber hk,
    pointCount_eq := IsLineRegular.pointCount_eq }

/-- For `[Nonempty P]` and `2 ≤ k`, `replicationNumber P k m * (k - 1) = (Nat.card P - 1) * m`. -/
theorem IsBlockDesign.replicationNumber_mul_pred_eq [Finite P] [Finite L] [Nonempty P]
    [IsBlockDesign P L k m] (hk : 2 ≤ k) :
    replicationNumber P k m * (k - 1) = (Nat.card P - 1) * m := by
  obtain ⟨p⟩ := ‹Nonempty P›
  rw [← IsBlockDesign.lineCount_eq_replicationNumber (L := L) (k := k) (m := m) hk p]
  exact IsBlockDesign.lineCount_mul_pred_eq p

/-- Divisibility `(k - 1) ∣ (Nat.card P - 1) * m` for `[Nonempty P]` and `2 ≤ k`. -/
theorem IsBlockDesign.pred_dvd_card_pred_mul [Finite P] [Finite L] [Nonempty P]
    [IsBlockDesign P L k m] (hk : 2 ≤ k) : (k - 1) ∣ (Nat.card P - 1) * m :=
  ⟨_, (IsBlockDesign.replicationNumber_mul_pred_eq (L := L) hk).symm.trans (mul_comm _ _)⟩

/-- Total-flag identity `Nat.card P * replicationNumber P k m = Nat.card L * k` for `2 ≤ k`. -/
theorem IsBlockDesign.card_points_mul_replicationNumber_eq [Finite P] [Finite L]
    [IsBlockDesign P L k m] (hk : 2 ≤ k) :
    Nat.card P * replicationNumber P k m = Nat.card L * k := by
  have := IsBlockDesign.isTactical (P := P) (L := L) (m := m) hk
  exact IsTactical.card_points_mul_eq_card_lines_mul

/-- `Fintype.card` version of `IsBlockDesign.card_points_mul_replicationNumber_eq`. -/
theorem IsBlockDesign.fintypeCard_points_mul_replicationNumber_eq [Fintype P] [Fintype L]
    [IsBlockDesign P L k m] (hk : 2 ≤ k) :
    Fintype.card P * replicationNumber P k m = Fintype.card L * k := by
  have := IsBlockDesign.isTactical (P := P) (L := L) (m := m) hk
  exact IsTactical.fintypeCard_points_mul_eq_fintypeCard_lines_mul

/-- Second parameter divisibility `k * (k - 1) ∣ Nat.card P * (Nat.card P - 1) * m` for `2 ≤ k`. -/
theorem IsBlockDesign.mul_pred_dvd_card_mul_pred_mul [Finite P] [Finite L]
    [IsBlockDesign P L k m] (hk : 2 ≤ k) :
    k * (k - 1) ∣ Nat.card P * (Nat.card P - 1) * m := by
  by_cases hP : Nonempty P
  · refine ⟨Nat.card L, ?_⟩
    calc Nat.card P * (Nat.card P - 1) * m
        = Nat.card P * (replicationNumber P k m * (k - 1)) := by
          rw [Nat.mul_assoc, IsBlockDesign.replicationNumber_mul_pred_eq (L := L) hk]
      _ = Nat.card L * k * (k - 1) := by
          rw [← Nat.mul_assoc, IsBlockDesign.card_points_mul_replicationNumber_eq (L := L) hk]
      _ = k * (k - 1) * Nat.card L := by ring
  · have : IsEmpty P := not_nonempty_iff.mp hP; simp

/-- In a finite `(k, m)`-block design on a `[Nontrivial]` point set with `1 ≤ m`, `2 ≤ k`. -/
theorem IsBlockDesign.two_le_of_nontrivial [Finite P] [Finite L] [Nontrivial P]
    [IsBlockDesign P L k m] (hm : 1 ≤ m) : 2 ≤ k := by
  classical
  cases nonempty_fintype P; cases nonempty_fintype L
  obtain ⟨p₁, p₂, hne⟩ := exists_pair_ne P
  have hplc : 0 < Fintype.card {l : L // p₁ ∈ l ∧ p₂ ∈ l} := by
    rw [← Nat.card_eq_fintype_card, ← pairLineCount_def,
      IsPairwiseBalanced.pairLineCount_eq (m := m) hne]; omega
  obtain ⟨⟨l, hp₁, hp₂⟩⟩ := Fintype.card_pos_iff.mp hplc
  have hcard : 2 ≤ Fintype.card {p : P // p ∈ l} :=
    Fintype.one_lt_card_iff.mpr ⟨⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, Subtype.coe_ne_coe.mp hne⟩
  rwa [← Nat.card_eq_fintype_card, ← pointCount,
    IsLineRegular.pointCount_eq (P := P) (k := k) l] at hcard

/-- In a finite `(k, m)`-block design with `2 ≤ Nat.card P` and `1 ≤ m`, `2 ≤ k`. -/
theorem IsBlockDesign.two_le_of_two_le_card [Finite P] [Finite L] [IsBlockDesign P L k m]
    (hP : 2 ≤ Nat.card P) (hm : 1 ≤ m) : 2 ≤ k :=
  @IsBlockDesign.two_le_of_nontrivial P L _ k m _ _ (Finite.one_lt_card_iff_nontrivial.mp hP) _ hm

/-- In a finite incomplete `(k, m)`-block design, `m < replicationNumber P k m`. -/
theorem IsBlockDesign.lt_replicationNumber [Finite P] [Finite L] [IsBlockDesign P L k m]
    (hP : 2 ≤ Nat.card P) (hk : k < Nat.card P) (hm : 1 ≤ m) : m < replicationNumber P k m := by
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hP
  have hk₂ : 2 ≤ k := IsBlockDesign.two_le_of_two_le_card (L := L) hP hm
  have hlt : m * (k - 1) < replicationNumber P k m * (k - 1) := by
    rw [IsBlockDesign.replicationNumber_mul_pred_eq (P := P) (L := L) (m := m) hk₂, mul_comm m]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hm
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- `Fintype.card` version of `IsBlockDesign.lt_replicationNumber`. -/
theorem IsBlockDesign.lt_replicationNumber_of_fintypeCard [Fintype P] [Finite L]
    [IsBlockDesign P L k m] (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P) (hm : 1 ≤ m) :
    m < replicationNumber P k m :=
  IsBlockDesign.lt_replicationNumber (L := L) (by rwa [Nat.card_eq_fintype_card])
    (by rwa [Nat.card_eq_fintype_card]) hm

/-- In a finite incomplete `(k, m)`-block design, every `p : P` satisfies `m < lineCount L p`. -/
theorem IsBlockDesign.lt_lineCount [Finite P] [Finite L] [IsBlockDesign P L k m]
    (hP : 2 ≤ Nat.card P) (hk : k < Nat.card P) (hm : 1 ≤ m) (p : P) : m < lineCount L p := by
  rw [IsBlockDesign.lineCount_eq_replicationNumber (k := k) (m := m)
    (IsBlockDesign.two_le_of_two_le_card (L := L) hP hm) p]
  exact IsBlockDesign.lt_replicationNumber (L := L) hP hk hm
end ReplicationAndDivisibility

section IncidenceMatrix
/-- The `P × L` `0`-`1` point-line incidence matrix of `(P, L)` over `R`. -/
noncomputable def incidenceMatrix (R : Type*) [Zero R] [One R] (P L : Type*) [Membership P L] :
    Matrix P L R := Matrix.of fun p l ↦ by classical exact if p ∈ l then 1 else 0

/-- Definitional unfolding of `Configuration.incidenceMatrix`. -/
lemma incidenceMatrix_def (R : Type*) [Zero R] [One R] (P L : Type*) [Membership P L] :
    incidenceMatrix R P L = .of fun p l ↦ @ite R (p ∈ l) (Classical.propDecidable _) 1 0 := rfl

section Apply
variable {R : Type*} [Zero R] [One R] {P L : Type*} [Membership P L]
/-- If `p ∈ l`, the `(p, l)`-entry of `incidenceMatrix R P L` is `1`. -/
@[simp, grind =] lemma incidenceMatrix_apply_of_mem {p : P} {l : L} (h : p ∈ l) :
    incidenceMatrix R P L p l = 1 := by simp [incidenceMatrix_def, h]

/-- If `p ∉ l`, the `(p, l)`-entry of `incidenceMatrix R P L` is `0`. -/
@[simp, grind =] lemma incidenceMatrix_apply_of_notMem {p : P} {l : L} (h : p ∉ l) :
    incidenceMatrix R P L p l = 0 := by simp [incidenceMatrix_def, h]

/-- Entrywise `if`-expression for `Configuration.incidenceMatrix` with a decidable incidence
relation. -/
lemma incidenceMatrix_apply (p : P) (l : L) [Decidable (p ∈ l)] :
    incidenceMatrix R P L p l = if p ∈ l then 1 else 0 := by by_cases h : p ∈ l <;> simp [h]

/-- Over a carrier with `1 ≠ 0`, the `(p, l)`-entry of `incidenceMatrix R P L` is `1` iff
`p ∈ l`. -/
@[simp, grind =] lemma incidenceMatrix_apply_eq_one_iff [NeZero (1 : R)] {p : P} {l : L} :
    incidenceMatrix R P L p l = 1 ↔ p ∈ l := by
  by_cases h : p ∈ l <;>
    [simp [h]; exact iff_of_false ((incidenceMatrix_apply_of_notMem h).trans_ne zero_ne_one) h]

/-- Over a carrier with `1 ≠ 0`, the `(p, l)`-entry of `incidenceMatrix R P L` is `0` iff
`p ∉ l`. -/
@[simp, grind =] lemma incidenceMatrix_apply_eq_zero_iff [NeZero (1 : R)] {p : P} {l : L} :
    incidenceMatrix R P L p l = 0 ↔ p ∉ l := by
  by_cases h : p ∈ l <;>
    [exact iff_of_false ((incidenceMatrix_apply_of_mem h).trans_ne one_ne_zero) (· h); simp [h]]
end Apply

/-- The `(l, p)`-entry of the dual incidence matrix equals the `(ofDual l, ofDual p)`-entry of
`(incidenceMatrix R P L)ᵀ`. -/
@[simp, grind =] lemma Dual.incidenceMatrix_apply (R : Type*) [Zero R] [One R]
    {P L : Type*} [Membership P L] (l : Dual L) (p : Dual P) :
    incidenceMatrix R (Dual L) (Dual P) l p =
      (incidenceMatrix R P L)ᵀ (Dual.ofDual l) (Dual.ofDual p) := by
  rw [Matrix.transpose_apply]
  by_cases h : Dual.ofDual p ∈ Dual.ofDual l
  · rw [incidenceMatrix_apply_of_mem h, incidenceMatrix_apply_of_mem (Dual.ofDual_mem.mp h)]
  · rw [incidenceMatrix_apply_of_notMem h,
      incidenceMatrix_apply_of_notMem (mt Dual.ofDual_mem.mpr h)]

/-- `(incidenceMatrix R P L)ᵀ` is `incidenceMatrix R (Dual L) (Dual P)` reindexed by `toDual`. -/
lemma incidenceMatrix_transpose_dual (R : Type*) [Zero R] [One R] (P L : Type*) [Membership P L] :
    (incidenceMatrix R P L)ᵀ =
      (incidenceMatrix R (Dual L) (Dual P)).submatrix Dual.toDual Dual.toDual := by ext l p; simp

/-- Dual counterpart of `incidenceMatrix_transpose_dual`. -/
lemma Dual.incidenceMatrix_eq_transpose_submatrix (R : Type*) [Zero R] [One R]
    (P L : Type*) [Membership P L] :
    incidenceMatrix R (Dual L) (Dual P) =
      (incidenceMatrix R P L)ᵀ.submatrix Dual.ofDual Dual.ofDual := by ext l p; simp

/-- Functoriality of `Configuration.incidenceMatrix` under any map preserving `0` and `1`. -/
lemma map_incidenceMatrix {R S : Type*} [Zero R] [One R] [Zero S] [One S]
    (P L : Type*) [Membership P L] (f : R → S) (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) :
    (incidenceMatrix R P L).map f = incidenceMatrix S P L := by
  ext p l; by_cases h : p ∈ l <;> simp [h, hf₀, hf₁]

/-- Functoriality of `Configuration.incidenceMatrix` along `0`- and `1`-preserving homomorphisms. -/
@[simp, grind =] lemma map_incidenceMatrix_hom {F R S : Type*} [Zero R] [One R] [Zero S] [One S]
    [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S]
    (f : F) (P L : Type*) [Membership P L] :
    (incidenceMatrix R P L).map f = incidenceMatrix S P L :=
  map_incidenceMatrix P L f (map_zero f) (map_one f)

/-- Incidence isomorphisms pull back `Configuration.incidenceMatrix` via `Matrix.submatrix`. -/
lemma Iso.incidenceMatrix_submatrix (R : Type*) [Zero R] [One R]
    {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) :
    (incidenceMatrix R P₂ L₂).submatrix e.pointEquiv e.lineEquiv = incidenceMatrix R P₁ L₁ := by
  ext p l; by_cases h : p ∈ l <;> [simp [h, e.mem_iff.mpr h]; simp [h, mt e.mem_iff.mp h]]
end IncidenceMatrix

section GramAndDet
/-- Row sum of `Configuration.incidenceMatrix` over a finite block type equals `lineCount`. -/
lemma sum_incidenceMatrix_row (R : Type*) [Semiring R] {P : Type*} (L : Type*) [Membership P L]
    [Fintype L] (p : P) : ∑ l : L, incidenceMatrix R P L p l = (lineCount L p : R) := by
  classical
  simp_rw [incidenceMatrix_apply]
  rw [Finset.sum_boole, lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Column sum of `Configuration.incidenceMatrix` over a finite point type equals `pointCount`. -/
lemma sum_incidenceMatrix_col (R : Type*) [Semiring R] (P : Type*) {L : Type*} [Membership P L]
    [Fintype P] (l : L) : ∑ p : P, incidenceMatrix R P L p l = (pointCount P l : R) := by
  classical
  simp_rw [incidenceMatrix_apply]
  rw [Finset.sum_boole, pointCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Every `(p₁, p₂)`-entry of `N * Nᵀ` over a semiring equals `pairLineCount L p₁ p₂` in `R`. -/
theorem incidenceMatrix_mul_transpose_apply (R : Type*) [Semiring R] {P : Type*} (L : Type*)
    [Membership P L] [Fintype L] (p₁ p₂ : P) :
    (incidenceMatrix R P L * (incidenceMatrix R P L)ᵀ) p₁ p₂ = (pairLineCount L p₁ p₂ : R) := by
  classical
  rw [Matrix.mul_apply]
  have hterm : ∀ l : L, incidenceMatrix R P L p₁ l * (incidenceMatrix R P L)ᵀ l p₂ =
      if p₁ ∈ l ∧ p₂ ∈ l then (1 : R) else 0 := fun l ↦ by
    rw [Matrix.transpose_apply, incidenceMatrix_apply, incidenceMatrix_apply]
    by_cases h₁ : p₁ ∈ l <;> by_cases h₂ : p₂ ∈ l <;> simp [h₁, h₂]
  simp_rw [hterm]
  rw [Finset.sum_boole, pairLineCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Diagonal entries of `N * Nᵀ` equal `lineCount L p` cast to `R`. -/
@[simp, grind =] theorem incidenceMatrix_mul_transpose_diag (R : Type*) [Semiring R]
    {P : Type*} (L : Type*) [Membership P L] [Fintype L] (p : P) :
    (incidenceMatrix R P L * (incidenceMatrix R P L)ᵀ) p p = (lineCount L p : R) := by
  rw [incidenceMatrix_mul_transpose_apply, pairLineCount_self]

/-- Off-diagonal entries of `N * Nᵀ` in an `m`-pairwise balanced configuration equal `m` in `R`. -/
lemma IsPairwiseBalanced.incidenceMatrix_mul_transpose_apply_of_ne (R : Type*) [Semiring R]
    {P L : Type*} [Membership P L] [Fintype L] {m : ℕ} [IsPairwiseBalanced P L m]
    {p₁ p₂ : P} (hne : p₁ ≠ p₂) :
    (incidenceMatrix R P L * (incidenceMatrix R P L)ᵀ) p₁ p₂ = (m : R) := by
  rw [incidenceMatrix_mul_transpose_apply, IsPairwiseBalanced.pairLineCount_eq (m := m) hne]

/-- Combined diagonal/off-diagonal entry formula for `N * Nᵀ`. -/
theorem incidenceMatrix_mul_transpose_apply_ite (R : Type*) [Semiring R] {P : Type*} (L : Type*)
    [Membership P L] [DecidableEq P] [Fintype L] (p₁ p₂ : P) :
    (incidenceMatrix R P L * (incidenceMatrix R P L)ᵀ) p₁ p₂ =
      if p₁ = p₂ then (lineCount L p₁ : R) else (pairLineCount L p₁ p₂ : R) := by
  rcases eq_or_ne p₁ p₂ with rfl | h <;> simp [*, incidenceMatrix_mul_transpose_apply]

/-- Every `(l₁, l₂)`-entry of `Nᵀ * N` equals `blockInterCount P l₁ l₂` in `R`. -/
theorem incidenceMatrix_transpose_mul_apply (R : Type*) [Semiring R] (P : Type*) {L : Type*}
    [Membership P L] [Fintype P] (l₁ l₂ : L) :
    ((incidenceMatrix R P L)ᵀ * incidenceMatrix R P L) l₁ l₂ = (blockInterCount P l₁ l₂ : R) := by
  classical
  have hterm : ∀ p : P, (incidenceMatrix R P L)ᵀ l₁ p * incidenceMatrix R P L p l₂ =
      if p ∈ l₁ ∧ p ∈ l₂ then (1 : R) else 0 := fun p ↦ by
    by_cases h₁ : p ∈ l₁ <;> by_cases h₂ : p ∈ l₂ <;> simp [h₁, h₂]
  simp_rw [Matrix.mul_apply, hterm]
  rw [Finset.sum_boole, blockInterCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Diagonal entries of `Nᵀ * N` equal `pointCount P l` cast to `R`. -/
@[simp, grind =] theorem incidenceMatrix_transpose_mul_diag (R : Type*) [Semiring R]
    (P : Type*) {L : Type*} [Membership P L] [Fintype P] (l : L) :
    ((incidenceMatrix R P L)ᵀ * incidenceMatrix R P L) l l = (pointCount P l : R) := by
  rw [incidenceMatrix_transpose_mul_apply, blockInterCount_self]

/-- Combined diagonal/off-diagonal entry formula for `Nᵀ * N`. -/
theorem incidenceMatrix_transpose_mul_apply_ite (R : Type*) [Semiring R] (P : Type*) {L : Type*}
    [Membership P L] [Fintype P] [DecidableEq L] (l₁ l₂ : L) :
    ((incidenceMatrix R P L)ᵀ * incidenceMatrix R P L) l₁ l₂ =
      if l₁ = l₂ then (pointCount P l₁ : R) else (blockInterCount P l₁ l₂ : R) := by
  rcases eq_or_ne l₁ l₂ with rfl | h <;> simp [*, incidenceMatrix_transpose_mul_apply]

/-- Gram matrix identity `N * Nᵀ = (r - m) • 1 + m • J` over a ring `R`. -/
theorem incidenceMatrix_mul_transpose_eq (R : Type*) [Ring R] (P L : Type*) [Membership P L]
    [DecidableEq P] [Fintype L] {r m : ℕ}
    [IsPointRegular P L r] [IsPairwiseBalanced P L m] :
    incidenceMatrix R P L * (incidenceMatrix R P L)ᵀ =
      ((r : R) - (m : R)) • (1 : Matrix P P R) + (m : R) • Matrix.of fun _ _ ↦ (1 : R) := by
  ext p₁ p₂; rcases eq_or_ne p₁ p₂ with rfl | h
  · rw [incidenceMatrix_mul_transpose_diag, IsPointRegular.lineCount_eq (L := L) (r := r) p₁]; simp
  · rw [IsPairwiseBalanced.incidenceMatrix_mul_transpose_apply_of_ne R (m := m) h]; simp [h]

/-- Rank-one perturbation determinant `det (a • 1 + b • J) = (a + |P| * b) * a ^ (|P| - 1)`. -/
theorem det_smul_one_add_smul_ones {R P : Type*} [CommRing R] [Fintype P] [DecidableEq P]
    [Nonempty P] (a b : R) :
    (a • (1 : Matrix P P R) + b • Matrix.of fun _ _ ↦ (1 : R)).det =
      (a + Fintype.card P * b) * a ^ (Fintype.card P - 1) := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  let S₁ := {p : P // p = p₀}; let S₂ := {p : P // p ≠ p₀}
  let e : S₁ ⊕ S₂ ≃ P := Equiv.sumCompl (· = p₀)
  have hcard2 : Fintype.card S₂ = Fintype.card P - 1 := by
    have hsum := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_subtype_eq p₀] at hsum; omega
  let _ : Unique S₁ := { default := ⟨p₀, rfl⟩, uniq := fun x ↦ Subtype.ext x.property }
  let M : Matrix P P R := a • 1 + b • Matrix.of fun _ _ ↦ 1
  have hM : M.submatrix e e = Matrix.fromBlocks (Matrix.of fun _ _ ↦ a + b)
      (Matrix.of fun _ _ ↦ b) (Matrix.of fun _ _ ↦ b) (a • 1 + b • Matrix.of fun _ _ ↦ 1) := by
    ext (i | i) (j | j)
    · have hij : i = j := Subsingleton.elim i j; subst hij; simp [M, e]
    · have hij : e (Sum.inl i) ≠ e (Sum.inr j) :=
        fun h ↦ j.property (h.symm.trans i.property); simp [M, hij]
    · have hij : e (Sum.inr i) ≠ e (Sum.inl j) :=
        fun h ↦ i.property (h.trans j.property); simp [M, hij]
    · rcases eq_or_ne i j with rfl | hij <;>
        [simp [M, e]; simp [M, hij, e.injective.ne (Sum.inr_injective.ne hij)]]
  let L₁ : Matrix (S₁ ⊕ S₂) (S₁ ⊕ S₂) R := Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ -1) 1
  let R₁ : Matrix (S₁ ⊕ S₂) (S₁ ⊕ S₂) R := Matrix.fromBlocks 1 0 (Matrix.of fun _ _ ↦ 1) 1
  have hprod : L₁ * M.submatrix e e * R₁ = Matrix.fromBlocks
      (Matrix.of fun _ _ ↦ a + Fintype.card P * b) (Matrix.of fun _ _ ↦ b) 0 (a • 1) := by
    rw [hM]
    simp only [L₁, R₁, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    ext (i | i) (j | j)
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
        mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard2]
      rw [Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨p₀⟩), Nat.cast_one]; ring
    · rfl
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.zero_apply, Matrix.mul_apply,
        Fintype.sum_unique, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
      have hsum : ∑ x : S₂, (-1 * b + (a * (1 : Matrix S₂ S₂ R) i x + b)) = a := by
        rw [Finset.sum_eq_single i (fun x _ hxi ↦ by simp [hxi.symm])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
      rw [hsum]; ring
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hdet_sub : (M.submatrix e e).det = M.det := by
    simpa only [Matrix.reindex_apply, Equiv.symm_symm] using Matrix.det_reindex_self e.symm M
  have hdet_eq : (L₁ * M.submatrix e e * R₁).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, show L₁.det = 1 by simp [L₁, Matrix.det_fromBlocks_zero₁₂],
      show R₁.det = 1 by simp [R₁, Matrix.det_fromBlocks_zero₁₂], one_mul, mul_one, hdet_sub]
  rw [← hdet_eq, hprod, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique, Matrix.of_apply,
    Matrix.det_smul, Matrix.det_one, mul_one, hcard2]

/-- Gram determinant `det (N * Nᵀ) = r * k * (r - m) ^ (|P| - 1)` over any commutative ring `R`. -/
theorem det_incidenceMatrix_mul_transpose (R : Type*) [CommRing R] (P L : Type*) [Membership P L]
    [Fintype P] [DecidableEq P] [Fintype L] [Nonempty P] {r k m : ℕ}
    [IsPointRegular P L r] [IsBlockDesign P L k m] :
    (incidenceMatrix R P L * (incidenceMatrix R P L)ᵀ).det =
      (r : R) * (k : R) * ((r : R) - (m : R)) ^ (Fintype.card P - 1) := by
  obtain ⟨p₀⟩ := ‹Nonempty P›
  rw [incidenceMatrix_mul_transpose_eq R P L (r := r) (m := m), det_smul_one_add_smul_ones]
  have hnat : r + (Fintype.card P - 1) * m = r * k := by
    rw [← IsPointRegular.lineCount_eq (L := L) (r := r) p₀, ← Nat.card_eq_fintype_card]
    exact IsBlockDesign.lineCount_add_card_pred_mul_eq (L := L) (k := k) (m := m) p₀
  have hcast := congrArg (Nat.cast (R := R)) hnat
  push_cast [Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨p₀⟩)] at hcast
  rw [show (r : R) - (m : R) + Fintype.card P * (m : R) =
      (r : R) + ((Fintype.card P : R) - 1) * (m : R) by ring, hcast]
end GramAndDet

section FishersInequality
/-- **Fisher's inequality** (`Fintype.card` form): `Fintype.card P ≤ Fintype.card L`. -/
theorem IsBlockDesign.fintypeCard_points_le_fintypeCard_lines {P L : Type*} [Membership P L]
    [Fintype P] [Fintype L] {k m : ℕ} [IsBlockDesign P L k m]
    (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P) (hm : 1 ≤ m) :
    Fintype.card P ≤ Fintype.card L := by
  classical
  have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp hP
  have hk₂ : 2 ≤ k := IsBlockDesign.two_le_of_nontrivial (P := P) (L := L) hm
  have hmr := IsBlockDesign.lt_replicationNumber_of_fintypeCard (L := L) (k := k) hP hk hm
  have : IsPointRegular P L (replicationNumber P k m) := IsBlockDesign.isPointRegular hk₂
  let N : Matrix P L ℚ := incidenceMatrix ℚ P L
  have hdet_pos : 0 < (N * Nᵀ).det := by
    rw [det_incidenceMatrix_mul_transpose ℚ P L (r := replicationNumber P k m) (k := k) (m := m)]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
      (pow_pos (sub_pos.mpr (Nat.cast_lt.mpr hmr)) _)
  have hunit : IsUnit (N * Nᵀ).det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  have hinj : Function.Injective (Matrix.mulVecLin Nᵀ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    calc v = ((N * Nᵀ)⁻¹ * (N * Nᵀ)) *ᵥ v := by
          rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
      _ = (N * Nᵀ)⁻¹ *ᵥ (N *ᵥ (Nᵀ *ᵥ v)) := by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hv, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hdim := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_pi ℚ, Module.finrank_pi ℚ] at hdim

/-- **Fisher's inequality** (`Nat.card` form): `Nat.card P ≤ Nat.card L`. -/
theorem IsBlockDesign.card_points_le_card_lines {P L : Type*} [Membership P L]
    [Finite P] [Finite L] {k m : ℕ} [IsBlockDesign P L k m]
    (hP : 2 ≤ Nat.card P) (hk : k < Nat.card P) (hm : 1 ≤ m) : Nat.card P ≤ Nat.card L := by
  cases nonempty_fintype P; cases nonempty_fintype L
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact IsBlockDesign.fintypeCard_points_le_fintypeCard_lines
    (by rwa [← Nat.card_eq_fintype_card]) (by rwa [← Nat.card_eq_fintype_card]) hm

/-- Natural point-block incidence on `{s : Finset P // s.card = k}`. -/
instance instMembershipFinsetCard {P : Type*} {k : ℕ} :
    Membership P {s : Finset P // s.card = k} := ⟨fun s p ↦ p ∈ s.val⟩

/-- Membership in a `k`-element finite subset block reduces to `Finset` membership. -/
@[simp, grind =] lemma mem_finsetCard_iff {P : Type*} {k : ℕ} {p : P}
    {s : {s : Finset P // s.card = k}} : p ∈ s ↔ p ∈ s.val := Iff.rfl

/-- Decidable incidence on `{s : Finset P // s.card = k}` when `DecidableEq P`. -/
instance instDecidableMemFinsetCard {P : Type*} [DecidableEq P] {k : ℕ} (p : P)
    (s : {s : Finset P // s.card = k}) : Decidable (p ∈ s) :=
        inferInstanceAs (Decidable (p ∈ s.val))

/-- The `2`-element finite subsets of any type `P` form a Steiner `2`-design of block size `2`. -/
instance instIsSteinerTwoDesignFinsetCardTwo (P : Type*) :
    IsSteinerTwoDesign P {s : Finset P // s.card = 2} 2 :=
  isSteinerTwoDesign_iff.mpr ⟨fun s ↦ (Nat.card_eq_fintype_card (α := {p : P // p ∈ s.val})).trans
    ((Fintype.card_coe s.val).trans s.property), fun {p₁ p₂} hne ↦ by
      classical
      rw [pairLineCount_def, Nat.card_eq_one_iff_exists]
      refine ⟨⟨⟨{p₁, p₂}, Finset.card_pair hne⟩, by simp⟩, fun ⟨s, hs₁, hs₂⟩ ↦ ?_⟩
      apply Subtype.ext; apply Subtype.ext
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [s.property, Finset.card_pair hne])).symm
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        [exact hs₁; rwa [Finset.mem_singleton.mp hx']], le_rfl⟩

/-- Strict inequality witness in Fisher's inequality: `S(2, 2, 4)` on `Fin 4` satisfies `4 < 6`. -/
theorem card_finFour_lt_card_finsetCardTwo :
    IsSteinerTwoDesign (Fin 4) {s : Finset (Fin 4) // s.card = 2} 2 ∧
      Nat.card (Fin 4) = 4 ∧ Nat.card {s : Finset (Fin 4) // s.card = 2} = 6 ∧
      Nat.card (Fin 4) < Nat.card {s : Finset (Fin 4) // s.card = 2} := by
  have hblocks : Nat.card {s : Finset (Fin 4) // s.card = 2} = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  exact ⟨inferInstance, by simp, hblocks, by rw [Nat.card_fin, hblocks]; omega⟩
end FishersInequality

section RyserAndSchutzenberger
variable {P L : Type*} [Membership P L] {k m : ℕ}
/-- When `Nat.card P = Nat.card L ≥ 2` and `1 ≤ m`, `replicationNumber P k m = k`. -/
theorem IsBlockDesign.replicationNumber_eq_of_card_eq [Finite P] [Finite L]
    [IsBlockDesign P L k m] (hcard : Nat.card P = Nat.card L) (hP : 2 ≤ Nat.card P) (hm : 1 ≤ m) :
    replicationNumber P k m = k := by
  have hk₂ : 2 ≤ k := IsBlockDesign.two_le_of_two_le_card (L := L) hP hm
  have hmul := IsBlockDesign.card_points_mul_replicationNumber_eq (P := P) (L := L) (m := m) hk₂
  rw [← hcard] at hmul; exact Nat.eq_of_mul_eq_mul_left (by omega) hmul

/-- A finite `(k, m)`-block design with `Nat.card P = Nat.card L ≥ 2` and `1 ≤ m` is symmetric. -/
theorem IsBlockDesign.isSymmetricConfig_of_card_eq [Finite P] [Finite L]
    [IsBlockDesign P L k m] (hcard : Nat.card P = Nat.card L) (hP : 2 ≤ Nat.card P) (hm : 1 ≤ m) :
    IsSymmetricConfig P L k := by
  have hk₂ : 2 ≤ k := IsBlockDesign.two_le_of_two_le_card (L := L) hP hm
  have hrep := IsBlockDesign.replicationNumber_eq_of_card_eq (L := L) (k := k) (m := m) hcard hP hm
  exact { lineCount_eq := fun p ↦ (IsBlockDesign.lineCount_eq_replicationNumber (k := k)
            (m := m) hk₂ p).trans hrep, pointCount_eq := IsLineRegular.pointCount_eq }

/-- Parameter identity `k * (k - 1) = (Nat.card P - 1) * m` when `Nat.card P = Nat.card L ≥ 2`. -/
theorem IsBlockDesign.mul_pred_eq_card_pred_mul_of_card_eq [Finite P] [Finite L]
    [IsBlockDesign P L k m] (hcard : Nat.card P = Nat.card L) (hP : 2 ≤ Nat.card P) (hm : 1 ≤ m) :
    k * (k - 1) = (Nat.card P - 1) * m := by
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hP
  have hk₂ : 2 ≤ k := IsBlockDesign.two_le_of_two_le_card (L := L) hP hm
  nth_rw 1 [← IsBlockDesign.replicationNumber_eq_of_card_eq (L := L) (k := k) (m := m) hcard hP hm]
  exact IsBlockDesign.replicationNumber_mul_pred_eq (L := L) (k := k) (m := m) hk₂

private lemma submatrix_sigma_mul_transpose {R : Type*} [Semiring R] [Fintype P] [Fintype L]
    (σ : P ≃ L) :
    (Matrix.of fun p q ↦ incidenceMatrix R P L p (σ q)) *
        (Matrix.of fun p q ↦ incidenceMatrix R P L p (σ q))ᵀ =
      incidenceMatrix R P L * (incidenceMatrix R P L)ᵀ := by
  ext p₁ p₂; rw [Matrix.mul_apply, Matrix.mul_apply]
  exact σ.sum_comp fun l ↦ incidenceMatrix R P L p₁ l * incidenceMatrix R P L p₂ l

/-- Square incidence determinant `(det M) ^ 2 = k ^ 2 * (k - m) ^ (|P| - 1)` over `CommRing R`. -/
theorem IsBlockDesign.det_sq_incidenceMatrix_submatrix_eq (R : Type*) [CommRing R]
    [Fintype P] [DecidableEq P] [IsBlockDesign P L k m]
    (hP : 2 ≤ Fintype.card P) (hm : 1 ≤ m) (σ : P ≃ L) :
    (Matrix.of fun p q ↦ incidenceMatrix R P L p (σ q)).det ^ 2 =
      (k : R) ^ 2 * ((k : R) - (m : R)) ^ (Fintype.card P - 1) := by
  let _ : Fintype L := Fintype.ofEquiv P σ
  have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp hP
  have hPnat : 2 ≤ Nat.card P := by rwa [Nat.card_eq_fintype_card]
  have : IsPointRegular P L k :=
    (IsBlockDesign.isSymmetricConfig_of_card_eq (Nat.card_congr σ) hPnat hm).toIsPointRegular
  let M : Matrix P P R := Matrix.of fun p q ↦ incidenceMatrix R P L p (σ q)
  calc M.det ^ 2 = (M * Mᵀ).det := by rw [sq, Matrix.det_mul, Matrix.det_transpose]
    _ = (incidenceMatrix R P L * (incidenceMatrix R P L)ᵀ).det := by
        rw [submatrix_sigma_mul_transpose σ]
    _ = (k : R) * (k : R) * ((k : R) - (m : R)) ^ (Fintype.card P - 1) :=
        det_incidenceMatrix_mul_transpose R P L (r := k) (k := k) (m := m)
    _ = (k : R) ^ 2 * ((k : R) - (m : R)) ^ (Fintype.card P - 1) := by ring

/-- Over `ℤ`, `(det M) ^ 2 = k ^ 2 * (k - m) ^ (|P| - 1)` and `0 < (det M) ^ 2`. -/
theorem IsBlockDesign.det_sq_incidenceMatrix_submatrix_pos
    [Fintype P] [DecidableEq P] [IsBlockDesign P L k m]
    (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P) (hm : 1 ≤ m) (σ : P ≃ L) :
    (Matrix.of fun p q ↦ incidenceMatrix ℤ P L p (σ q)).det ^ 2 =
        (k : ℤ) ^ 2 * ((k : ℤ) - (m : ℤ)) ^ (Fintype.card P - 1) ∧
      0 < (Matrix.of fun p q ↦ incidenceMatrix ℤ P L p (σ q)).det ^ 2 := by
  let _ : Fintype L := Fintype.ofEquiv P σ
  have heq := IsBlockDesign.det_sq_incidenceMatrix_submatrix_eq (k := k) (m := m) ℤ hP hm σ
  refine ⟨heq, ?_⟩; rw [heq]
  have hPnat : 2 ≤ Nat.card P := by rwa [Nat.card_eq_fintype_card]
  have hknat : k < Nat.card P := by rwa [Nat.card_eq_fintype_card]
  have hmk : m < k := by
    rw [← IsBlockDesign.replicationNumber_eq_of_card_eq (L := L) (k := k) (m := m)
      (Nat.card_congr σ) hPnat hm]
    exact IsBlockDesign.lt_replicationNumber (L := L) hPnat hknat hm
  exact mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) 2)
    (pow_pos (sub_pos.mpr (Nat.cast_lt.mpr hmk)) _)

/-- Over `ℚ`, the square incidence matrix `M` of a symmetric `(v, k, m)`-design is invertible and
commutes with the all-ones matrix `J`. -/
theorem IsBlockDesign.isUnit_and_commute_incidenceMatrix_submatrix
    [Fintype P] [DecidableEq P] [IsBlockDesign P L k m]
    (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P) (hm : 1 ≤ m) (σ : P ≃ L) :
    IsUnit (Matrix.of fun p q ↦ incidenceMatrix ℚ P L p (σ q)) ∧
      Commute (Matrix.of fun p q ↦ incidenceMatrix ℚ P L p (σ q))
        (Matrix.of fun _ _ ↦ (1 : ℚ)) := by
  let _ : Fintype L := Fintype.ofEquiv P σ
  have hcard : Nat.card P = Nat.card L := Nat.card_congr σ
  have hPnat : 2 ≤ Nat.card P := by rwa [Nat.card_eq_fintype_card]
  have hknat : k < Nat.card P := by rwa [Nat.card_eq_fintype_card]
  have : IsPointRegular P L k :=
    (IsBlockDesign.isSymmetricConfig_of_card_eq hcard hPnat hm).toIsPointRegular
  have hmk : m < k :=
    (IsBlockDesign.replicationNumber_eq_of_card_eq (L := L) (k := k) (m := m) hcard hPnat hm) ▸
      IsBlockDesign.lt_replicationNumber (L := L) hPnat hknat hm
  let M : Matrix P P ℚ := Matrix.of fun p q ↦ incidenceMatrix ℚ P L p (σ q)
  let J : Matrix P P ℚ := Matrix.of fun _ _ ↦ 1
  have hdet_pos : 0 < M.det ^ 2 := by
    rw [IsBlockDesign.det_sq_incidenceMatrix_submatrix_eq (k := k) (m := m) ℚ hP hm σ]
    exact mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) 2)
      (pow_pos (sub_pos.mpr (Nat.cast_lt.mpr hmk)) _)
  have hMJ : M * J = (k : ℚ) • J := by
    ext p _; rw [Matrix.mul_apply]; simp only [M, J, Matrix.of_apply, mul_one, Matrix.smul_apply,
      smul_eq_mul, σ.sum_comp (fun l ↦ incidenceMatrix ℚ P L p l), sum_incidenceMatrix_row,
      IsPointRegular.lineCount_eq (L := L) (r := k) p]
  have hJM : J * M = (k : ℚ) • J := by
    ext _ q; rw [Matrix.mul_apply]; simp only [M, J, Matrix.of_apply, one_mul, Matrix.smul_apply,
      smul_eq_mul, mul_one, sum_incidenceMatrix_col,
      IsLineRegular.pointCount_eq (P := P) (k := k) (σ q)]
  exact ⟨(Matrix.isUnit_iff_isUnit_det M).mpr
    (isUnit_iff_ne_zero.mpr fun h0 ↦ hdet_pos.ne' (by simp [h0])), hMJ.trans hJM.symm⟩

/-- **Ryser's matrix identity**: for `σ : P ≃ L`, `Mᵀ * M = (k - m) • 1 + m • J` over `ℚ`. -/
theorem IsBlockDesign.transpose_mul_incidenceMatrix_submatrix_eq
    [Fintype P] [DecidableEq P] [IsBlockDesign P L k m]
    (hP : 2 ≤ Fintype.card P) (hk : k < Fintype.card P) (hm : 1 ≤ m) (σ : P ≃ L) :
    (Matrix.of fun p q ↦ incidenceMatrix ℚ P L p (σ q))ᵀ *
        (Matrix.of fun p q ↦ incidenceMatrix ℚ P L p (σ q)) =
      ((k : ℚ) - (m : ℚ)) • (1 : Matrix P P ℚ) + (m : ℚ) • Matrix.of fun _ _ ↦ (1 : ℚ) := by
  let _ : Fintype L := Fintype.ofEquiv P σ
  have hPnat : 2 ≤ Nat.card P := by rwa [Nat.card_eq_fintype_card]
  have : IsPointRegular P L k :=
    (IsBlockDesign.isSymmetricConfig_of_card_eq (Nat.card_congr σ) hPnat hm).toIsPointRegular
  obtain ⟨hM, hcomm⟩ := IsBlockDesign.isUnit_and_commute_incidenceMatrix_submatrix
    (P := P) (L := L) (k := k) (m := m) hP hk hm σ
  have hunit : IsUnit (Matrix.of fun p q ↦ incidenceMatrix ℚ P L p (σ q)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM
  let M : Matrix P P ℚ := Matrix.of fun p q ↦ incidenceMatrix ℚ P L p (σ q)
  let J : Matrix P P ℚ := Matrix.of fun _ _ ↦ 1
  have hJ_conj : M⁻¹ * J * M = J := by
    rw [Matrix.mul_assoc, ← hcomm.eq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit,
      Matrix.one_mul]
  have hMMt : M * Mᵀ = ((k : ℚ) - (m : ℚ)) • (1 : Matrix P P ℚ) + (m : ℚ) • J := by
    rw [submatrix_sigma_mul_transpose σ]; exact incidenceMatrix_mul_transpose_eq ℚ P L
  calc Mᵀ * M = (M⁻¹ * M) * Mᵀ * M := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
    _ = M⁻¹ * (((k : ℚ) - (m : ℚ)) • 1 + (m : ℚ) • J) * M := by simp only [Matrix.mul_assoc, hMMt]
    _ = ((k : ℚ) - (m : ℚ)) • (M⁻¹ * M) + (m : ℚ) • (M⁻¹ * J * M) := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = ((k : ℚ) - (m : ℚ)) • 1 + (m : ℚ) • J := by rw [Matrix.nonsing_inv_mul _ hunit, hJ_conj]

/-- **Ryser's theorem**: when `Nat.card P = Nat.card L`, distinct blocks share `m` points. -/
theorem IsBlockDesign.blockInterCount_eq_of_card_eq [Finite P] [Finite L] [IsBlockDesign P L k m]
    (hcard : Nat.card P = Nat.card L) (hP : 2 ≤ Nat.card P) (hk : k < Nat.card P) (hm : 1 ≤ m)
    {l₁ l₂ : L} (hne : l₁ ≠ l₂) : blockInterCount P l₁ l₂ = m := by
  classical
  cases nonempty_fintype P; cases nonempty_fintype L
  let σ : P ≃ L := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hcard)
  have hMtM := IsBlockDesign.transpose_mul_incidenceMatrix_submatrix_eq
    (P := P) (L := L) (k := k) (m := m)
    (by rwa [← Nat.card_eq_fintype_card]) (by rwa [← Nat.card_eq_fintype_card]) hm σ
  have hentry := congr_fun (congr_fun hMtM (σ.symm l₁)) (σ.symm l₂)
  have hlhs : ((Matrix.of fun p q ↦ incidenceMatrix ℚ P L p (σ q))ᵀ *
      (Matrix.of fun p q ↦ incidenceMatrix ℚ P L p (σ q))) (σ.symm l₁) (σ.symm l₂) =
        (blockInterCount P l₁ l₂ : ℚ) := by
    rw [← incidenceMatrix_transpose_mul_apply ℚ P l₁ l₂, Matrix.mul_apply, Matrix.mul_apply]
    simp [σ.apply_symm_apply]
  rw [hlhs] at hentry
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, σ.symm.injective.ne hne,
    ite_false, Matrix.of_apply, smul_eq_mul, mul_zero, mul_one, zero_add] at hentry
  exact Nat.cast_injective hentry

/-- **Ryser's dual design theorem**: `(Dual L, Dual P)` is a `(k, m)`-design when `|P| = |L|`. -/
theorem IsBlockDesign.dual_of_card_eq [Finite P] [Finite L] [IsBlockDesign P L k m]
    (hcard : Nat.card P = Nat.card L) (hP : 2 ≤ Nat.card P) (hk : k < Nat.card P) (hm : 1 ≤ m) :
    IsBlockDesign (Dual L) (Dual P) k m := by
  have := (IsBlockDesign.isSymmetricConfig_of_card_eq (k := k) hcard hP hm).toIsPointRegular
  exact { toIsLineRegular := inferInstance
          toIsPairwiseBalanced := Dual.isPairwiseBalanced_iff.mpr ⟨fun _ ↦ inferInstance,
            fun hne ↦ IsBlockDesign.blockInterCount_eq_of_card_eq hcard hP hk hm hne⟩ }

/-- **Schützenberger's theorem**: if `Even (Nat.card P)` and `|P| = |L|`, `IsSquare (k - m)`. -/
theorem IsBlockDesign.isSquare_sub_of_even_card [Finite P] [Finite L] [IsBlockDesign P L k m]
    (hcard : Nat.card P = Nat.card L) (heven : Even (Nat.card P))
    (hk : k < Nat.card P) (hm : 1 ≤ m) : IsSquare (k - m) := by
  classical
  cases nonempty_fintype P; cases nonempty_fintype L
  have hP : 2 ≤ Nat.card P := by obtain ⟨t, ht⟩ := heven; omega
  have hmk : m < k := by
    rw [← IsBlockDesign.replicationNumber_eq_of_card_eq (L := L) (k := k) (m := m) hcard hP hm]
    exact IsBlockDesign.lt_replicationNumber (L := L) hP hk hm
  let σ : P ≃ L := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hcard)
  have hdet := (IsBlockDesign.det_sq_incidenceMatrix_submatrix_pos (P := P) (L := L) (k := k)
    (m := m) (by rwa [← Nat.card_eq_fintype_card]) (by rwa [← Nat.card_eq_fintype_card]) hm σ).1
  let d : ℕ := (Matrix.of fun p q ↦ incidenceMatrix ℤ P L p (σ q)).det.natAbs
  have hnat_eq : d ^ 2 = k ^ 2 * (k - m) ^ (Fintype.card P - 1) := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hmk.le,
      Int.natCast_natAbs, sq_abs]; exact hdet
  obtain ⟨t, ht⟩ : ∃ t : ℕ, Fintype.card P = 2 * t := by
    obtain ⟨t, ht⟩ := heven; exact ⟨t, by rw [← Nat.card_eq_fintype_card, ht, two_mul]⟩
  have hexp : Fintype.card P - 1 = 2 * (t - 1) + 1 := by
    have : 2 ≤ Fintype.card P := by rwa [← Nat.card_eq_fintype_card]
    omega
  let b : ℕ := k * (k - m) ^ (t - 1)
  have hsq_eq : d ^ 2 = (k - m) * b ^ 2 := by rw [hnat_eq, hexp]; dsimp only [b]; ring
  have ha_ne : k - m ≠ 0 := by omega
  have hb_ne : b ≠ 0 := mul_ne_zero (by omega) (pow_ne_zero _ ha_ne)
  rw [Nat.isSquare_iff_even_factorization]; intro q _
  have hfac := congrArg (fun n : ℕ ↦ n.factorization q) hsq_eq
  rw [Nat.factorization_pow, Nat.factorization_mul ha_ne (pow_ne_zero 2 hb_ne),
    Nat.factorization_pow] at hfac
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfac
  exact ⟨d.factorization q - b.factorization q, by omega⟩

/-- `Fintype.card` version of **Schützenberger's theorem**. -/
theorem IsBlockDesign.isSquare_sub_of_even_fintypeCard [Fintype P] [Fintype L]
    [IsBlockDesign P L k m] (hcard : Fintype.card P = Fintype.card L)
    (heven : Even (Fintype.card P)) (hk : k < Fintype.card P) (hm : 1 ≤ m) : IsSquare (k - m) :=
  IsBlockDesign.isSquare_sub_of_even_card (P := P) (L := L) (k := k) (m := m)
    (by simpa only [Nat.card_eq_fintype_card] using hcard)
    (by simpa only [Nat.card_eq_fintype_card] using heven)
    (by rwa [Nat.card_eq_fintype_card]) hm

/-- No symmetric `(22, 7, 2)`-block design exists on any finite carriers `(P, L)`. -/
theorem not_isBlockDesign_twentyTwo_seven_two [Finite P] [Finite L]
    (hP : Nat.card P = 22) (hL : Nat.card L = 22) : ¬ IsBlockDesign P L 7 2 := by
  intro hdes
  obtain ⟨s, hs⟩ := hdes.isSquare_sub_of_even_card (hP.trans hL.symm)
    (by rw [hP]; exact ⟨11, rfl⟩) (by omega) (by omega)
  rcases lt_or_ge s 3 with hs3 | hs3 <;> [interval_cases s <;> omega; nlinarith]
end RyserAndSchutzenberger
/-- `(22, 7, 2)` satisfies parameter divisibility yet admits no symmetric block design. -/
theorem twentyTwo_seven_two_divisibility_and_nonexistence :
    7 * (7 - 1) = (22 - 1) * 2 ∧ 7 * (7 - 1) ∣ 22 * (22 - 1) * 2 ∧
      ∀ (P L : Type*) [Membership P L] [Finite P] [Finite L],
        Nat.card P = 22 → Nat.card L = 22 → ¬ IsBlockDesign P L 7 2 :=
  ⟨rfl, ⟨22, rfl⟩, fun _ _ _ _ _ hP hL ↦ not_isBlockDesign_twentyTwo_seven_two hP hL⟩

section ProjectivePlanesAndWitnesses
namespace ProjectivePlane
/-- Every finite projective plane of order `n` is a Steiner `2`-design with block size `n + 1`. -/
instance instIsSteinerTwoDesign {P L : Type*} [Membership P L]
    [Finite P] [Finite L] [ProjectivePlane P L] :
    IsSteinerTwoDesign P L (order P L + 1) where
  pointCount_eq := pointCount_eq P
  pairLineCount_eq {p₁ p₂} hne := by
    rw [pairLineCount_def, Nat.card_eq_one_iff_exists]
    obtain ⟨l, hl, huniq⟩ := HasLines.existsUnique_line P L p₁ p₂ hne
    exact ⟨⟨l, hl⟩, fun l' ↦ Subtype.ext (huniq l'.val l'.property)⟩
  two_le := by have := one_lt_order P L; omega
end ProjectivePlane
/-- In `(ZMod n, CyclicLine n D)` (`[NeZero n]`), `pairLineCount` counts translates by `p₂ - p₁`. -/
lemma CyclicLine.pairLineCount_eq {n : ℕ} [NeZero n] (D : Finset (ZMod n)) (p₁ p₂ : ZMod n) :
    pairLineCount (CyclicLine n D) p₁ p₂ = (D.filter fun d ↦ d + (p₂ - p₁) ∈ D).card := by
  let e : {l : CyclicLine n D // p₁ ∈ l ∧ p₂ ∈ l} ≃
      {d : ZMod n // d ∈ D.filter fun d ↦ d + (p₂ - p₁) ∈ D} :=
    { toFun := fun l ↦ ⟨p₁ - l.val.shift, Finset.mem_filter.mpr ⟨l.property.1, by
        have h : p₁ - l.val.shift + (p₂ - p₁) = p₂ - l.val.shift := by abel
        rw [h]; exact l.property.2⟩⟩
      invFun := fun d ↦ ⟨(CyclicLine.equiv n D).symm (p₁ - d.val), by
        have hd := Finset.mem_filter.mp d.property
        rw [CyclicLine.mem_iff, CyclicLine.mem_iff, ← CyclicLine.equiv_apply,
          Equiv.apply_symm_apply]
        refine ⟨by simpa using hd.1, ?_⟩
        have h : p₂ - (p₁ - d.val) = d.val + (p₂ - p₁) := by abel
        rw [h]; exact hd.2⟩
      left_inv := fun l ↦ Subtype.ext <| (CyclicLine.equiv n D).injective <| by
        rw [Equiv.apply_symm_apply, CyclicLine.equiv_apply, sub_sub_cancel]
      right_inv := fun d ↦ Subtype.ext (sub_sub_cancel p₁ d.val) }
  rw [pairLineCount_def, Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_coe]

/-- Difference-set criterion for `IsPairwiseBalanced (ZMod n) (CyclicLine n D) m`. -/
lemma CyclicLine.isPairwiseBalanced_of_filter_card_eq {n : ℕ} [NeZero n] {D : Finset (ZMod n)}
    {m : ℕ} (hD : ∀ x : ZMod n, x ≠ 0 → (D.filter fun d ↦ d + x ∈ D).card = m) :
    IsPairwiseBalanced (ZMod n) (CyclicLine n D) m where
  pairLineCount_eq {p₁ p₂} hne := by
    rw [CyclicLine.pairLineCount_eq]; exact hD (p₂ - p₁) (sub_ne_zero.mpr hne.symm)

/-- `(ZMod 7, FanoCyclicLine)` is a Steiner `2`-design of block size `3`. -/
instance instIsSteinerTwoDesignFanoCyclic : IsSteinerTwoDesign (ZMod 7) FanoCyclicLine 3 where
  pointCount_eq := IsLineRegular.pointCount_eq
  pairLineCount_eq {p₁ p₂} hne := (CyclicLine.isPairwiseBalanced_of_filter_card_eq
    (by rw [fanoDiffSet_def]; decide)).pairLineCount_eq hne
  two_le := by decide

/-- Complementary cyclic difference set `{2, 4, 5, 6}` in `ZMod 7` for the Fano complement. -/
def fanoComplDiffSet : Finset (ZMod 7) := {2, 4, 5, 6}

/-- Definitional unfolding of `Configuration.fanoComplDiffSet`. -/
lemma fanoComplDiffSet_def : fanoComplDiffSet = ({2, 4, 5, 6} : Finset (ZMod 7)) := rfl

/-- Membership in `fanoComplDiffSet` is the exact negation of membership in `fanoDiffSet`. -/
lemma mem_fanoComplDiffSet_iff (x : ZMod 7) : x ∈ fanoComplDiffSet ↔ x ∉ fanoDiffSet := by
  rw [fanoComplDiffSet_def, fanoDiffSet_def]; revert x; decide

/-- Block carrier for the complement of the Fano plane on `ZMod 7`. -/
abbrev FanoComplLine : Type := CyclicLine 7 fanoComplDiffSet

/-- A point `p : ZMod 7` lies on `l : FanoComplLine` iff `p - l.shift ∉ fanoDiffSet`. -/
lemma FanoComplLine.mem_iff_notMem_fanoDiffSet {p : ZMod 7} {l : FanoComplLine} :
    p ∈ l ↔ p - l.shift ∉ fanoDiffSet := by rw [CyclicLine.mem_iff, mem_fanoComplDiffSet_iff]

/-- The complement of the Fano plane `(ZMod 7, FanoComplLine)` is `4`-symmetric. -/
instance instIsSymmetricConfigFanoCompl : IsSymmetricConfig (ZMod 7) FanoComplLine 4 where
  lineCount_eq p := (CyclicLine.lineCount_eq fanoComplDiffSet p).trans
    (by rw [fanoComplDiffSet_def]; decide)
  pointCount_eq l := (CyclicLine.pointCount_eq fanoComplDiffSet l).trans
    (by rw [fanoComplDiffSet_def]; decide)

/-- The complement of the Fano plane `(ZMod 7, FanoComplLine)` is a `(4, 2)`-block design. -/
instance instIsBlockDesignFanoCompl : IsBlockDesign (ZMod 7) FanoComplLine 4 2 where
  pointCount_eq := IsLineRegular.pointCount_eq
  pairLineCount_eq {p₁ p₂} hne := (CyclicLine.isPairwiseBalanced_of_filter_card_eq
    (by rw [fanoComplDiffSet_def]; decide)).pairLineCount_eq hne

/-- `(ZMod 7, FanoComplLine)` is not a Steiner `2`-design for any block size `k`. -/
theorem not_isSteinerTwoDesign_fanoCompl (k : ℕ) :
    ¬ IsSteinerTwoDesign (ZMod 7) FanoComplLine k := by
  intro h
  have h1 : pairLineCount FanoComplLine (0 : ZMod 7) 1 = 1 := h.pairLineCount_eq (by decide)
  have h2 : pairLineCount FanoComplLine (0 : ZMod 7) 1 = 2 :=
    IsPairwiseBalanced.pairLineCount_eq (P := ZMod 7) (L := FanoComplLine) (m := 2) (by decide)
  omega

/-- `(ZMod 4, ZModFourCycleLine)` fails `IsPairwiseBalanced` for every `m : ℕ`. -/
theorem not_isPairwiseBalanced_zmodFourCycle (m : ℕ) :
    ¬ IsPairwiseBalanced (ZMod 4) ZModFourCycleLine m := by
  intro h
  have h01 : pairLineCount ZModFourCycleLine (0 : ZMod 4) 1 = 1 := by
    rw [CyclicLine.pairLineCount_eq, zmodFourPairSet_def]; decide
  have h02 : pairLineCount ZModFourCycleLine (0 : ZMod 4) 2 = 0 := by
    rw [CyclicLine.pairLineCount_eq, zmodFourPairSet_def]; decide
  have hm1 : m = 1 := (h.pairLineCount_eq (p₁ := 0) (p₂ := 1) (by decide)).symm.trans h01
  have hm0 : m = 0 := (h.pairLineCount_eq (p₁ := 0) (p₂ := 2) (by decide)).symm.trans h02
  omega

/-- `(ZMod 4, ZModFourCycleLine)` is not a `(k, m)`-block design for any `k, m : ℕ`. -/
theorem not_isBlockDesign_zmodFourCycle (k m : ℕ) :
    ¬ IsBlockDesign (ZMod 4) ZModFourCycleLine k m :=
  fun h ↦ not_isPairwiseBalanced_zmodFourCycle m h.toIsPairwiseBalanced
end ProjectivePlanesAndWitnesses
end Configuration

end
