module

public import PaperLib.Combinatorics.Configuration.MOLS
public import PaperLib.Combinatorics.Configuration.BlockDesign
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Combinatorial `k`-Nets, MOLS Equivalence, Binary Incidence Rank, and `4`-Net Relations

Combinatorial `k`-nets of order `n` (Bruck nets), their constructive correspondence with
`(k - 2)`-tuples of mutually orthogonal Latin squares (`ExistsMOLS`), their incidence Gram matrix
identity, binary (`ZMod 2`) line relations and trivial parallel-class relations, the sharp `ZMod 2`
incidence-rank bound `k * n - k + 1`, parallel-class complementation, and Howard's uniform-type
theorem for binary relations in `4`-nets of order `n ≡ 2 (mod 4)`.

## Main declarations

- `Configuration.IsNet`, `Configuration.isNet_iff`, `Configuration.IsNet.partialLinear`,
  `Configuration.IsNet.equivalence_parallel`, `Configuration.IsNet.isTactical`,
  `Configuration.parallel_iff_disjoint_of_ne`, `Configuration.IsNet.parallelClass`,
  `Configuration.IsNet.existsUnique_mem_of_class`, `Configuration.Iso.isNet_iff`.
- `Configuration.MOLSLine.isNet`, `Configuration.IsNet.exists_mutuallyOrthogonal`,
  `Configuration.ExistsNet`, `Configuration.ExistsMOLS`, `Configuration.existsNet_iff_existsMOLS`.
- `Configuration.IsNet.incidenceMatrix_transpose_mul_apply`: Gram identity over `ℤ`.
- `Configuration.IsBinaryRelation`, `Configuration.mulVec_indicator_eq_zero_iff`,
  `Configuration.trivialRelationSubmodule`, `Configuration.classConstantEvenSubmodule`,
  `Configuration.IsTrivialRelation`, `Configuration.IsNontrivialRelation`,
  `Configuration.IsNet.rank_incidenceMatrix_zmodTwo_le`,
  `Configuration.IsNet.exists_add_mem_trivialRelationSubmodule_card_gt_half_le_one`,
  `Configuration.IsNet.exists_eq_type_of_isBinaryRelation_four`.
- `Configuration.zmodThreeMOLS`, `Configuration.isNet_zmodThreeMOLS`,
  `Configuration.rank_incidenceMatrix_zmodThreeMOLS_le`, `Configuration.not_isNet_finset_four_one`.

## References

* Curtis Bright, Amadou Keita, Brett Stevens, *Orthogonal Latin Squares of Order Ten with Two
  Relations: A SAT Investigation*, arXiv:2509.09633 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace Configuration

/-! ### Combinatorial `k`-nets of order `n` -/

/-- A combinatorial *`k`-net of order `n`* (Bruck net) on `(P, L)` is a finite `(k, n)`-tactical
point-line configuration with `n ^ 2` points and `k * n` lines whose lines partition into `k`
parallel classes of size `n` such that non-parallel lines intersect in a unique point. -/
class IsNet (P L : Type*) [Membership P L] (k n : ℕ) : Prop where
  /-- Point carrier is finite. -/
  finite_points : Finite P := by infer_instance
  /-- Line carrier is finite. -/
  finite_lines : Finite L := by infer_instance
  /-- Total number of points is `n ^ 2`. -/
  card_points : Nat.card P = n ^ 2
  /-- Total number of lines is `k * n`. -/
  card_lines : Nat.card L = k * n
  /-- Every point lies on exactly `k` lines. -/
  point_regular : IsPointRegular P L k
  /-- Every line contains exactly `n` points. -/
  line_regular : IsLineRegular P L n
  /-- Existence of a `Fin k`-labeling of parallel classes, each of cardinality `n`. -/
  exists_parallelClasses : ∃ cls : L → Fin k,
    (∀ l₁ l₂, cls l₁ = cls l₂ ↔ Parallel P l₁ l₂) ∧
      (∀ c : Fin k, Nat.card {l : L // cls l = c} = n)
  /-- Any two non-parallel lines meet in a unique point. -/
  existsUnique_inter_of_not_parallel : ∀ {l₁ l₂ : L},
    ¬ Parallel P l₁ l₂ → ∃! p : P, p ∈ l₁ ∧ p ∈ l₂

section NetBasic

section ImplicitPL

variable {P L : Type*} [Membership P L] {k n : ℕ}

/-- Explicit characterization of `Configuration.IsNet`. -/
@[simp, grind =] lemma isNet_iff :
    IsNet P L k n ↔
      Finite P ∧ Finite L ∧ Nat.card P = n ^ 2 ∧ Nat.card L = k * n ∧
        IsPointRegular P L k ∧ IsLineRegular P L n ∧
        (∃ cls : L → Fin k,
          (∀ l₁ l₂, cls l₁ = cls l₂ ↔ Parallel P l₁ l₂) ∧
            (∀ c : Fin k, Nat.card {l : L // cls l = c} = n)) ∧
        (∀ {l₁ l₂ : L}, ¬ Parallel P l₁ l₂ → ∃! p : P, p ∈ l₁ ∧ p ∈ l₂) :=
  ⟨fun h ↦ ⟨h.finite_points, h.finite_lines, h.card_points, h.card_lines, h.point_regular,
      h.line_regular, h.exists_parallelClasses, h.existsUnique_inter_of_not_parallel⟩,
    fun ⟨hfp, hfl, hcp, hcl, hpr, hlr, hcls, hinter⟩ ↦
      { finite_points := hfp, finite_lines := hfl, card_points := hcp, card_lines := hcl,
        point_regular := hpr, line_regular := hlr, exists_parallelClasses := hcls,
        existsUnique_inter_of_not_parallel := hinter }⟩

/-- Every `k`-net of order `n` is partial linear. -/
theorem IsNet.partialLinear [IsNet P L k n] : PartialLinear P L := by
  refine partialLinear_iff.mpr fun {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ ↦ ?_
  by_cases hpar : Parallel P l₁ l₂
  · exact Or.inr (hpar.eq_of_mem h₁₁ h₁₂)
  · obtain ⟨p, -, huniq⟩ := IsNet.existsUnique_inter_of_not_parallel (k := k) (n := n) hpar
    exact Or.inl ((huniq p₁ ⟨h₁₁, h₁₂⟩).trans (huniq p₂ ⟨h₂₁, h₂₂⟩).symm)

/-- Every `k`-net of order `n` is `(k, n)`-tactical. -/
theorem IsNet.isTactical [IsNet P L k n] : IsTactical P L k n :=
  { finite_linesThrough := (IsNet.point_regular (P := P) (L := L) (k := k) (n :=
      n)).finite_linesThrough
    lineCount_eq := (IsNet.point_regular (P := P) (L := L) (k := k) (n := n)).lineCount_eq
    finite_pointsOn := (IsNet.line_regular (P := P) (L := L) (k := k) (n := n)).finite_pointsOn
    pointCount_eq := (IsNet.line_regular (P := P) (L := L) (k := k) (n := n)).pointCount_eq }

/-- Distinct lines in a point-line configuration are parallel if and only if they are disjoint. -/
theorem parallel_iff_disjoint_of_ne {l₁ l₂ : L} (hne : l₁ ≠ l₂) :
    Parallel P l₁ l₂ ↔ ∀ p : P, ¬ (p ∈ l₁ ∧ p ∈ l₂) :=
  ⟨fun h ↦ h.resolve_left hne, Or.inr⟩

/-- In a `k`-net of order `n` with `1 ≤ n`, every line contains at least one point. -/
theorem IsNet.exists_mem_line [IsNet P L k n] (hn : 1 ≤ n) (l : L) : ∃ p : P, p ∈ l := by
  have hlr : IsLineRegular P L n := IsNet.line_regular (k := k)
  have hpos : 0 < Nat.card {p : P // p ∈ l} := by rw [← pointCount, hlr.pointCount_eq l]; omega
  obtain ⟨⟨p, hp⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨p, hp⟩

/-- In a `k`-net of order `n` with `1 ≤ n`, two lines are disjoint if and only if they are distinct
and parallel. -/
theorem IsNet.disjoint_iff_ne_and_parallel [IsNet P L k n] (hn : 1 ≤ n) {l₁ l₂ : L} :
    (∀ p : P, ¬ (p ∈ l₁ ∧ p ∈ l₂)) ↔ l₁ ≠ l₂ ∧ Parallel P l₁ l₂ := by
  refine ⟨fun hd ↦ ⟨?_, Or.inr hd⟩, fun ⟨hne, hpar⟩ ↦ hpar.resolve_left hne⟩
  rintro rfl
  obtain ⟨p, hp⟩ := IsNet.exists_mem_line (k := k) hn l₁
  exact hd p ⟨hp, hp⟩

end ImplicitPL

/-- Parallelism is an equivalence relation on the lines of any `k`-net. -/
theorem IsNet.equivalence_parallel (P L : Type*) [Membership P L] {k n : ℕ} [IsNet P L k n] :
    Equivalence (Parallel P (L := L)) := by
  obtain ⟨cls, hcls, -⟩ := IsNet.exists_parallelClasses (P := P) (L := L) (k := k) (n := n)
  exact ⟨Parallel.refl, Parallel.symm, fun h₁₂ h₂₃ ↦
    (hcls _ _).mp (((hcls _ _).mpr h₁₂).trans ((hcls _ _).mpr h₂₃))⟩

/-- Chosen parallel-class labeling `L → Fin k` of `[IsNet P L k n]`. -/
noncomputable def IsNet.parallelClass (P L : Type*) [Membership P L] (k n : ℕ) [IsNet P L k n] :
    L → Fin k :=
  (IsNet.exists_parallelClasses (P := P) (L := L) (k := k) (n := n)).choose

/-- Two lines have the same `IsNet.parallelClass` if and only if they are parallel. -/
@[simp, grind =] lemma IsNet.parallelClass_eq_iff {P L : Type*} [Membership P L] {k n : ℕ}
    [IsNet P L k n] {l₁ l₂ : L} :
    IsNet.parallelClass P L k n l₁ = IsNet.parallelClass P L k n l₂ ↔ Parallel P l₁ l₂ :=
  (IsNet.exists_parallelClasses (P := P) (L := L) (k := k) (n := n)).choose_spec.1 l₁ l₂

/-- Every parallel class of `[IsNet P L k n]` contains exactly `n` lines. -/
lemma IsNet.card_parallelClass_eq (P L : Type*) [Membership P L] (k n : ℕ) [IsNet P L k n]
    (c : Fin k) : Nat.card {l : L // IsNet.parallelClass P L k n l = c} = n :=
  (IsNet.exists_parallelClasses (P := P) (L := L) (k := k) (n := n)).choose_spec.2 c

/-- Through every point `p : P` and every parallel class `c : Fin k` of a `k`-net, there is a
unique line of class `c` containing `p`. -/
theorem IsNet.existsUnique_mem_of_class (P L : Type*) [Membership P L] (k n : ℕ) [IsNet P L k n]
    (p : P) (c : Fin k) :
    ∃! l : L, IsNet.parallelClass P L k n l = c ∧ p ∈ l := by
  classical
  have hfl : Finite L := IsNet.finite_lines (P := P) (k := k) (n := n)
  have hpr : IsPointRegular P L k := IsNet.point_regular (n := n)
  cases nonempty_fintype L
  let φ : {l : L // p ∈ l} → Fin k := fun l ↦ IsNet.parallelClass P L k n l.val
  have hinj : Function.Injective φ := fun l₁ l₂ h ↦ Subtype.ext <|
    ((IsNet.parallelClass_eq_iff (P := P) (L := L) (k := k) (n :=
        n)).mp h).eq_of_mem l₁.property l₂.property
  have hcard : Fintype.card {l : L // p ∈ l} = Fintype.card (Fin k) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← lineCount, hpr.lineCount_eq p]
  obtain ⟨⟨l, hpl⟩, rfl⟩ := ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩).2 c
  refine ⟨l, ⟨rfl, hpl⟩, fun l' ⟨hcl', hpl'⟩ ↦ ?_⟩
  have heq : (⟨l', hpl'⟩ : {l : L // p ∈ l}) = ⟨l, hpl⟩ := hinj hcl'
  exact congrArg Subtype.val heq

/-- Bijection between the pencil of lines through `p : P` and the parallel classes `Fin k`. -/
@[expose] noncomputable def IsNet.linesThroughEquivFin (P L : Type*) [Membership P L] (k n : ℕ)
    [IsNet P L k n] (p : P) : {l : L // p ∈ l} ≃ Fin k :=
  Equiv.ofBijective (fun l ↦ IsNet.parallelClass P L k n l.val)
    ⟨fun l₁ l₂ h ↦ Subtype.ext
      (((IsNet.parallelClass_eq_iff (P := P) (L := L) (k := k) (n :=
          n)).mp h).eq_of_mem l₁.property l₂.property),
     fun c ↦ let ⟨l, ⟨hcl, hpl⟩, _⟩ := IsNet.existsUnique_mem_of_class P L k n p c; ⟨⟨l, hpl⟩, hcl⟩⟩

@[simp, grind =] lemma IsNet.linesThroughEquivFin_apply (P L : Type*) [Membership P L] (k n : ℕ)
    [IsNet P L k n] (p : P) (l : {l : L // p ∈ l}) :
    IsNet.linesThroughEquivFin P L k n p l = IsNet.parallelClass P L k n l.val := rfl

/-- Unique line of parallel class `c : Fin k` passing through `p : P`. -/
noncomputable def IsNet.lineOfClass (P L : Type*) [Membership P L] (k n : ℕ) [IsNet P L k n]
    (p : P) (c : Fin k) : L :=
  (IsNet.existsUnique_mem_of_class P L k n p c).choose

@[simp, grind =] lemma IsNet.parallelClass_lineOfClass (P L : Type*) [Membership P L] (k n : ℕ)
    [IsNet P L k n] (p : P) (c : Fin k) :
    IsNet.parallelClass P L k n (IsNet.lineOfClass P L k n p c) = c :=
  (IsNet.existsUnique_mem_of_class P L k n p c).choose_spec.1.1

@[simp] lemma IsNet.mem_lineOfClass (P L : Type*) [Membership P L] (k n : ℕ) [IsNet P L k n]
    (p : P) (c : Fin k) : p ∈ IsNet.lineOfClass P L k n p c :=
  (IsNet.existsUnique_mem_of_class P L k n p c).choose_spec.1.2

lemma IsNet.eq_lineOfClass_iff (P L : Type*) [Membership P L] (k n : ℕ) [IsNet P L k n]
    {p : P} {c : Fin k} {l : L} :
    l = IsNet.lineOfClass P L k n p c ↔
      IsNet.parallelClass P L k n l = c ∧ p ∈ l :=
  ⟨by rintro rfl; exact ⟨IsNet.parallelClass_lineOfClass P L k n p c,
      IsNet.mem_lineOfClass P L k n p c⟩,
    fun h ↦ (IsNet.existsUnique_mem_of_class P L k n p c).choose_spec.2 l h⟩

/-- Being a `k`-net of order `n` is transported forward along an incidence isomorphism. -/
theorem Iso.isNet {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂] {k n : ℕ}
    (e : Iso P₁ L₁ P₂ L₂) [IsNet P₁ L₁ k n] : IsNet P₂ L₂ k n := by
  have hfp₁ : Finite P₁ := IsNet.finite_points (L := L₁) (k := k) (n := n)
  have hfl₁ : Finite L₁ := IsNet.finite_lines (P := P₁) (k := k) (n := n)
  obtain ⟨cls, hcls, hcard⟩ := IsNet.exists_parallelClasses (P := P₁) (L := L₁) (k := k) (n := n)
  refine
    { finite_points := Finite.of_equiv P₁ e.pointEquiv
      finite_lines := Finite.of_equiv L₁ e.lineEquiv
      card_points := (Nat.card_congr e.pointEquiv.symm).trans
        (IsNet.card_points (P := P₁) (L := L₁) (k := k))
      card_lines := (Nat.card_congr e.lineEquiv.symm).trans
        (IsNet.card_lines (P := P₁) (L := L₁) (n := n))
      point_regular := e.isPointRegular_iff.mp (IsNet.point_regular (n := n))
      line_regular := e.isLineRegular_iff.mp (IsNet.line_regular (k := k))
      exists_parallelClasses := ⟨fun l ↦ cls (e.lineEquiv.symm l),
        fun l₁ l₂ ↦ (hcls _ _).trans (e.symm.parallel_iff (l₁ := l₁) (l₂ := l₂)), fun c ↦ ?_⟩
      existsUnique_inter_of_not_parallel := fun {l₁ l₂} hnp ↦ ?_ }
  · let ec : {l : L₂ // cls (e.lineEquiv.symm l) = c} ≃ {l : L₁ // cls l = c} :=
      ⟨fun l ↦ ⟨e.lineEquiv.symm l.val, l.property⟩, fun l ↦ ⟨e.lineEquiv l.val, by simpa using
          l.property⟩,
        fun l ↦ Subtype.ext (e.lineEquiv.apply_symm_apply l.val),
        fun l ↦ Subtype.ext (e.lineEquiv.symm_apply_apply l.val)⟩
    exact (Nat.card_congr ec).trans (hcard c)
  · obtain ⟨p, hp, huniq⟩ := IsNet.existsUnique_inter_of_not_parallel (k := k) (n := n)
      (mt (e.symm.parallel_iff (l₁ := l₁) (l₂ := l₂)).mp hnp)
    refine ⟨e.pointEquiv p, ⟨e.pointEquiv_mem_iff.mpr hp.1, e.pointEquiv_mem_iff.mpr hp.2⟩,
      fun q hq ↦ e.pointEquiv.symm.injective ?_⟩
    simpa using huniq (e.pointEquiv.symm q) ⟨e.symm.mem_iff.mpr hq.1, e.symm.mem_iff.mpr hq.2⟩

/-- Being a `k`-net of order `n` is invariant under incidence isomorphism. -/
theorem Iso.isNet_iff {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂] {k n : ℕ}
    (e : Iso P₁ L₁ P₂ L₂) : IsNet P₁ L₁ k n ↔ IsNet P₂ L₂ k n :=
  ⟨fun _ ↦ e.isNet, fun _ ↦ e.symm.isNet⟩

/-- Every finite combinatorial affine plane of order `n` is an `(n + 1)`-net of order `n`. -/
theorem AffinePlane.isNet {P L : Type*} [Membership P L] [Finite P] [Finite L] [AffinePlane P L] :
    IsNet P L (AffinePlane.order P L + 1) (AffinePlane.order P L) := by
  classical
  have : Finite (Direction P L) :=
    Finite.of_surjective (directionOf P (L := L)) directionOf_surjective
  cases nonempty_fintype (Direction P L)
  have hdir_card : Fintype.card (Direction P L) = AffinePlane.order P L + 1 :=
    Nat.card_eq_fintype_card.symm.trans AffinePlane.card_direction_eq
  let eD : Direction P L ≃ Fin (AffinePlane.order P L + 1) := Fintype.equivFinOfCardEq hdir_card
  refine
    { card_points := AffinePlane.card_points_eq P L
      card_lines := (AffinePlane.card_lines_eq P L).trans (Nat.mul_comm _ _)
      point_regular := inferInstance
      line_regular := inferInstance
      exists_parallelClasses := ⟨fun l ↦ eD (directionOf P l),
        fun _ _ ↦ eD.injective.eq_iff.trans directionOf_eq_iff, fun c ↦ ?_⟩
      existsUnique_inter_of_not_parallel := AffinePlane.existsUnique_inter_of_not_parallel }
  obtain ⟨l₀, hl₀⟩ := directionOf_surjective (P := P) (eD.symm c)
  have heq : ∀ l : L, eD (directionOf P l) = c ↔ Parallel P l l₀ := fun l ↦ by
    rw [← eD.eq_symm_apply, ← hl₀, directionOf_eq_iff]
  let ec : {l : L // eD (directionOf P l) = c} ≃ {l : L // Parallel P l l₀} :=
    ⟨fun l ↦ ⟨l.val, (heq l.val).mp l.property⟩, fun l ↦ ⟨l.val,
        (heq l.val).mpr l.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Nat.card_congr ec).trans (AffinePlane.card_parallelClass_eq l₀)

end NetBasic

/-! ### Constructive bridge between `k`-nets and `(k - 2)`-MOLS -/

section MOLSBridge

private def molsLineClass {α ι : Type*} {F : ι → LatinSquare α} : MOLSLine F → Bool ⊕ ι
  | .vertical _ => Sum.inl false
  | .horizontal _ => Sum.inl true
  | .symbol k _ => Sum.inr k

private lemma molsLine_disjoint_of_same_class {α ι : Type*} {F : ι → LatinSquare α}
    {l₁ l₂ : MOLSLine F} (hcls : molsLineClass l₁ = molsLineClass l₂) (hne : l₁ ≠ l₂) :
    ∀ p : α × α, ¬ (p ∈ l₁ ∧ p ∈ l₂) := by
  match l₁, l₂, hcls with
  | .vertical _, .vertical _, _ =>
    exact fun _ ⟨h₁, h₂⟩ ↦ hne (congrArg MOLSLine.vertical (h₁.symm.trans h₂))
  | .horizontal _, .horizontal _, _ =>
    exact fun _ ⟨h₁, h₂⟩ ↦ hne (congrArg MOLSLine.horizontal (h₁.symm.trans h₂))
  | .symbol k₁ _, .symbol _ _, hcls =>
    cases Sum.inr.inj hcls
    exact fun _ ⟨h₁, h₂⟩ ↦ hne (congrArg (MOLSLine.symbol k₁) (h₁.symm.trans h₂))

private lemma molsLine_existsUnique_inter_of_ne_class {α ι : Type*} {F : ι → LatinSquare α}
    (hF : LatinSquare.AreMutuallyOrthogonal F) {l₁ l₂ : MOLSLine F}
    (hcls : molsLineClass l₁ ≠ molsLineClass l₂) :
    ∃! p : α × α, p ∈ l₁ ∧ p ∈ l₂ := by
  cases l₁ with
  | vertical x =>
    cases l₂ with
    | vertical _ => exact False.elim (hcls rfl)
    | horizontal y => exact ⟨(x, y), ⟨rfl, rfl⟩, fun _ ⟨h₁, h₂⟩ ↦ Prod.ext h₁ h₂⟩
    | symbol k c =>
      exact ⟨(x, (F k).ldiv x c), ⟨rfl, (F k).apply_ldiv x c⟩,
        fun _ ⟨h₁, h₂⟩ ↦ Prod.ext h₁ (((F k).ldiv_eq_iff.mpr (h₁ ▸ h₂)).symm)⟩
  | horizontal y =>
    cases l₂ with
    | vertical x => exact ⟨(x, y), ⟨rfl, rfl⟩, fun _ ⟨h₁, h₂⟩ ↦ Prod.ext h₂ h₁⟩
    | horizontal _ => exact False.elim (hcls rfl)
    | symbol k c =>
      exact ⟨((F k).rdiv c y, y), ⟨rfl, (F k).apply_rdiv c y⟩,
        fun _ ⟨h₁, h₂⟩ ↦ Prod.ext (((F k).rdiv_eq_iff.mpr (h₁ ▸ h₂)).symm) h₁⟩
  | symbol k₁ c₁ =>
    cases l₂ with
    | vertical x =>
      exact ⟨(x, (F k₁).ldiv x c₁), ⟨(F k₁).apply_ldiv x c₁, rfl⟩,
        fun _ ⟨h₁, h₂⟩ ↦ Prod.ext h₂ (((F k₁).ldiv_eq_iff.mpr (h₂ ▸ h₁)).symm)⟩
    | horizontal y =>
      exact ⟨((F k₁).rdiv c₁ y, y), ⟨(F k₁).apply_rdiv c₁ y, rfl⟩,
        fun _ ⟨h₁, h₂⟩ ↦ Prod.ext (((F k₁).rdiv_eq_iff.mpr (h₂ ▸ h₁)).symm) h₂⟩
    | symbol k₂ c₂ =>
      obtain ⟨p, hp, huniq⟩ := (hF (fun e ↦ hcls (congrArg Sum.inr e))).existsUnique (c₁, c₂)
      exact ⟨p, Prod.mk.inj hp, fun q ⟨h₁, h₂⟩ ↦ huniq q (Prod.ext h₁ h₂)⟩

private lemma molsLine_parallel_iff_class_eq {α ι : Type*} {F : ι → LatinSquare α}
    (hF : LatinSquare.AreMutuallyOrthogonal F) (l₁ l₂ : MOLSLine F) :
    molsLineClass l₁ = molsLineClass l₂ ↔ Parallel (α × α) l₁ l₂ := by
  refine ⟨fun hcls ↦ ?_, fun hpar ↦ ?_⟩
  · rcases eq_or_ne l₁ l₂ with rfl | hne
    · exact Parallel.refl l₁
    · exact Or.inr (molsLine_disjoint_of_same_class hcls hne)
  · by_contra hne_cls
    obtain ⟨p, hp, -⟩ := molsLine_existsUnique_inter_of_ne_class hF hne_cls
    exact hpar.elim (fun e ↦ hne_cls (e ▸ rfl)) (fun hd ↦ hd p hp)

/-- Any mutually orthogonal family `F : ι → LatinSquare α` on a finite carrier `α` and finite index
type `ι` defines a `(Fintype.card ι + 2)`-net of order `Fintype.card α` on
`(α × α, Configuration.MOLSLine F)`. -/
theorem MOLSLine.isNet {α ι : Type*} [Fintype α] [Fintype ι] {F : ι → LatinSquare α}
    (hF : LatinSquare.AreMutuallyOrthogonal F) :
    IsNet (α × α) (MOLSLine F) (Fintype.card ι + 2) (Fintype.card α) := by
  classical
  let _ : Fintype (MOLSLine F) := Fintype.ofEquiv _ (MOLSLine.equivSumProd F).symm
  have hcp : Nat.card (α × α) = Fintype.card α ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, sq]
  have hcl : Nat.card (MOLSLine F) = (Fintype.card ι + 2) * Fintype.card α := by
    rw [Nat.card_congr (MOLSLine.equivSumProd F), Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]; ring
  have hpr : IsPointRegular (α × α) (MOLSLine F) (Fintype.card ι + 2) := by
    refine { lineCount_eq := fun ⟨x, y⟩ ↦ ?_ }
    let ep : {l : MOLSLine F // (x, y) ∈ l} ≃ Bool ⊕ ι :=
      { toFun := fun l ↦ molsLineClass l.val
        invFun := fun
          | Sum.inl false => ⟨.vertical x, rfl⟩
          | Sum.inl true => ⟨.horizontal y, rfl⟩
          | Sum.inr k => ⟨.symbol k (F k x y), rfl⟩
        left_inv := fun ⟨l, hl⟩ ↦ by cases l <;> exact Subtype.ext (by subst hl; rfl)
        right_inv := fun | Sum.inl false => rfl | Sum.inl true => rfl | Sum.inr _ => rfl }
    rw [lineCount, Nat.card_congr ep, Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_bool, add_comm]
  have hlr : IsLineRegular (α × α) (MOLSLine F) (Fintype.card α) := by
    refine { pointCount_eq := fun l ↦ ?_ }
    rw [pointCount]
    cases l with
    | vertical x =>
      exact (Nat.card_congr ⟨fun p ↦ p.val.2, fun y ↦ ⟨(x, y), rfl⟩,
        fun ⟨⟨_, _⟩, hx⟩ ↦ Subtype.ext (Prod.ext hx.symm rfl), fun _ ↦ rfl⟩).trans
        Nat.card_eq_fintype_card
    | horizontal y =>
      exact (Nat.card_congr ⟨fun p ↦ p.val.1, fun x ↦ ⟨(x, y), rfl⟩,
        fun ⟨⟨_, _⟩, hy⟩ ↦ Subtype.ext (Prod.ext rfl hy.symm), fun _ ↦ rfl⟩).trans
        Nat.card_eq_fintype_card
    | symbol k c =>
      exact (Nat.card_congr ⟨fun p ↦ p.val.1, fun x ↦ ⟨(x, (F k).ldiv x c), (F k).apply_ldiv x c⟩,
        fun ⟨⟨_, _⟩, hxy⟩ ↦ Subtype.ext (Prod.ext rfl ((F k).ldiv_eq_iff.mpr hxy)),
        fun _ ↦ rfl⟩).trans Nat.card_eq_fintype_card
  let eC : Bool ⊕ ι ≃ Fin (Fintype.card ι + 2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_bool, add_comm])
  refine
    { card_points := hcp, card_lines := hcl, point_regular := hpr, line_regular := hlr
      exists_parallelClasses := ⟨fun l ↦ eC (molsLineClass l),
        fun l₁ l₂ ↦ eC.injective.eq_iff.trans (molsLine_parallel_iff_class_eq hF l₁ l₂), fun c ↦ ?_⟩
      existsUnique_inter_of_not_parallel := fun {l₁ l₂} hnp ↦
        molsLine_existsUnique_inter_of_ne_class hF
          (mt (molsLine_parallel_iff_class_eq hF l₁ l₂).mp hnp) }
  have hfib : ∀ b : Bool ⊕ ι,
      Nat.card {l : MOLSLine F // molsLineClass l = b} = Fintype.card α := by
    rintro (b | k)
    · cases b
      · exact (Nat.card_congr ⟨fun ⟨l, hl⟩ ↦ match l, hl with | .vertical x, _ => x,
          fun x ↦ ⟨.vertical x, rfl⟩, fun ⟨l, hl⟩ ↦ match l, hl with | .vertical _, _ => rfl,
          fun _ ↦ rfl⟩).trans Nat.card_eq_fintype_card
      · exact (Nat.card_congr ⟨fun ⟨l, hl⟩ ↦ match l, hl with | .horizontal y, _ => y,
          fun y ↦ ⟨.horizontal y, rfl⟩, fun ⟨l, hl⟩ ↦ match l, hl with | .horizontal _, _ => rfl,
          fun _ ↦ rfl⟩).trans Nat.card_eq_fintype_card
    · exact (Nat.card_congr ⟨fun ⟨l, hl⟩ ↦ match l, hl with | .symbol _ c, _ => c,
        fun c ↦ ⟨.symbol k c, rfl⟩,
        fun ⟨l, hl⟩ ↦ match l, hl with | .symbol _ _, hl => by cases Sum.inr.inj hl; rfl,
        fun _ ↦ rfl⟩).trans Nat.card_eq_fintype_card
  let ec : {l : MOLSLine F // eC (molsLineClass l) = c} ≃
      {l : MOLSLine F // molsLineClass l = eC.symm c} :=
    ⟨fun l ↦ ⟨l.val, (eC.symm_apply_eq.mpr l.property.symm).symm⟩,
      fun l ↦ ⟨l.val, by rw [l.property, eC.apply_symm_apply]⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Nat.card_congr ec).trans (hfib (eC.symm c))

section NetToMOLS

/-- Grid coordinatization of the point carrier `P` of a `k`-net by two distinct parallel classes
`c₁ ≠ c₂` (`P ≃ {l // cls l = c₁} × {l // cls l = c₂}`). -/
private noncomputable def netPointEquivClassProd (P L : Type*) [Membership P L] (k n : ℕ)
    [IsNet P L k n] {c₁ c₂ : Fin k} (hc : c₁ ≠ c₂) :
    P ≃ {l : L // IsNet.parallelClass P L k n l = c₁} ×
      {l : L // IsNet.parallelClass P L k n l = c₂} where
  toFun p :=
    (⟨IsNet.lineOfClass P L k n p c₁, IsNet.parallelClass_lineOfClass P L k n p c₁⟩,
      ⟨IsNet.lineOfClass P L k n p c₂, IsNet.parallelClass_lineOfClass P L k n p c₂⟩)
  invFun q :=
    have hnp : ¬ Parallel P q.1.val q.2.val := fun hpar ↦ hc (q.1.property.symm.trans
      (((IsNet.parallelClass_eq_iff (P := P) (L := L) (k := k) (n :=
          n)).mpr hpar).trans q.2.property))
    (IsNet.existsUnique_inter_of_not_parallel (k := k) (n := n) hnp).choose
  left_inv p := by
    dsimp only
    have hnp : ¬ Parallel P (IsNet.lineOfClass P L k n p c₁) (IsNet.lineOfClass P L k n p c₂) :=
      fun hpar ↦ hc ((IsNet.parallelClass_lineOfClass P L k n p c₁).symm.trans
        (((IsNet.parallelClass_eq_iff (P := P) (L := L) (k := k) (n := n)).mpr hpar).trans
          (IsNet.parallelClass_lineOfClass P L k n p c₂)))
    exact ((IsNet.existsUnique_inter_of_not_parallel (k := k) (n := n) hnp).choose_spec.2 p
      ⟨IsNet.mem_lineOfClass P L k n p c₁, IsNet.mem_lineOfClass P L k n p c₂⟩).symm
  right_inv := fun ⟨q₁, q₂⟩ ↦ by
    dsimp only
    have hnp : ¬ Parallel P q₁.val q₂.val := fun hpar ↦ hc (q₁.property.symm.trans
      (((IsNet.parallelClass_eq_iff (P := P) (L := L) (k := k) (n :=
          n)).mpr hpar).trans q₂.property))
    have hp := (IsNet.existsUnique_inter_of_not_parallel (k := k) (n := n) hnp).choose_spec.1
    exact Prod.ext
      (Subtype.ext ((IsNet.eq_lineOfClass_iff P L k n).mpr ⟨q₁.property, hp.1⟩).symm)
      (Subtype.ext ((IsNet.eq_lineOfClass_iff P L k n).mpr ⟨q₂.property, hp.2⟩).symm)

/-- Construct a family of `k - 2` mutually orthogonal Latin squares of order `n` on `Fin n` from
any `k`-net of order `n` with `2 ≤ k`. -/
theorem IsNet.exists_mutuallyOrthogonal (P L : Type*) [Membership P L] {k n : ℕ} [IsNet P L k n]
    (hk : 2 ≤ k) :
    ∃ F : Fin (k - 2) → LatinSquare (Fin n), LatinSquare.AreMutuallyOrthogonal F := by
  classical
  have hfl : Finite L := IsNet.finite_lines (P := P) (k := k) (n := n)
  cases nonempty_fintype L
  let c₀ : Fin k := ⟨0, by omega⟩
  let c₁ : Fin k := ⟨1, by omega⟩
  have hc₀₁ : c₀ ≠ c₁ := by simp [c₀, c₁]
  let eClass : ∀ c : Fin k, {l : L // IsNet.parallelClass P L k n l = c} ≃ Fin n := fun c ↦
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans
      (IsNet.card_parallelClass_eq P L k n c))
  let grid : Fin n × Fin n ≃ P :=
    ((eClass c₀).symm.prodCongr (eClass c₁).symm).trans
      (netPointEquivClassProd P L k n hc₀₁).symm
  have hgrid_c₀ : ∀ i j : Fin n,
      IsNet.lineOfClass P L k n (grid (i, j)) c₀ = ((eClass c₀).symm i).val := fun i j ↦
    congrArg (·.1.val) ((netPointEquivClassProd P L k n hc₀₁).apply_symm_apply
      ((eClass c₀).symm i, (eClass c₁).symm j))
  have hgrid_c₁ : ∀ i j : Fin n,
      IsNet.lineOfClass P L k n (grid (i, j)) c₁ = ((eClass c₁).symm j).val := fun i j ↦
    congrArg (·.2.val) ((netPointEquivClassProd P L k n hc₀₁).apply_symm_apply
      ((eClass c₀).symm i, (eClass c₁).symm j))
  let idx : Fin (k - 2) → Fin k := fun m ↦ ⟨m.val + 2, by omega⟩
  have heq_pt : ∀ (p q : P) {a b : Fin k}, a ≠ b →
      IsNet.lineOfClass P L k n p a = IsNet.lineOfClass P L k n q a →
      IsNet.lineOfClass P L k n p b = IsNet.lineOfClass P L k n q b → p = q := by
    intro p q a b hab ha hb
    have hnp : ¬ Parallel P (IsNet.lineOfClass P L k n p a) (IsNet.lineOfClass P L k n p b) :=
      fun hpar ↦ hab ((IsNet.parallelClass_lineOfClass P L k n p a).symm.trans
        (((IsNet.parallelClass_eq_iff (P := P) (L := L) (k := k) (n := n)).mpr hpar).trans
          (IsNet.parallelClass_lineOfClass P L k n p b)))
    obtain ⟨_, -, huniq⟩ := IsNet.existsUnique_inter_of_not_parallel (k := k) (n := n) hnp
    exact (huniq p ⟨IsNet.mem_lineOfClass P L k n p a, IsNet.mem_lineOfClass P L k n p b⟩).trans
      (huniq q ⟨ha ▸ IsNet.mem_lineOfClass P L k n q a,
        hb ▸ IsNet.mem_lineOfClass P L k n q b⟩).symm
  let sq : Fin (k - 2) → LatinSquare (Fin n) := fun m ↦
    { toFun := fun i j ↦ eClass (idx m)
        ⟨IsNet.lineOfClass P L k n (grid (i, j)) (idx m),
          IsNet.parallelClass_lineOfClass P L k n _ _⟩
      row_bijective := fun i ↦ Finite.injective_iff_bijective.mp fun j₁ j₂ hj ↦
        (Prod.mk.inj (grid.injective (heq_pt (grid (i, j₁)) (grid (i, j₂))
          (a := idx m) (b := c₀)
          (fun h ↦ by have hv := congrArg Fin.val h; dsimp [idx, c₀] at hv; omega)
          (congrArg Subtype.val ((eClass (idx m)).injective hj))
          ((hgrid_c₀ i j₁).trans (hgrid_c₀ i j₂).symm)))).2
      col_bijective := fun j ↦ Finite.injective_iff_bijective.mp fun i₁ i₂ hi ↦
        (Prod.mk.inj (grid.injective (heq_pt (grid (i₁, j)) (grid (i₂, j))
          (a := idx m) (b := c₁)
          (fun h ↦ by have hv := congrArg Fin.val h; dsimp [idx, c₁] at hv; omega)
          (congrArg Subtype.val ((eClass (idx m)).injective hi))
          ((hgrid_c₁ i₁ j).trans (hgrid_c₁ i₂ j).symm)))).1 }
  refine ⟨sq, fun m₁ m₂ hm ↦ ?_⟩
  change (sq m₁).Orthogonal (sq m₂)
  rw [LatinSquare.orthogonal_iff_injective]
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hpair
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hpair
  exact grid.injective (heq_pt (grid (i₁, j₁)) (grid (i₂, j₂)) (a := idx m₁) (b := idx m₂)
    (fun h ↦ hm (Fin.ext (by have hv := congrArg Fin.val h; dsimp [idx] at hv; omega)))
    (congrArg Subtype.val ((eClass (idx m₁)).injective h₁))
    (congrArg Subtype.val ((eClass (idx m₂)).injective h₂)))

end NetToMOLS

/-- Existence of a combinatorial `k`-net of order `n`. -/
@[expose] def ExistsNet (k n : ℕ) : Prop :=
  ∃ (P L : Type) (_ : Membership P L), IsNet P L k n

/-- Definitional unfolding of `Configuration.ExistsNet`. -/
lemma existsNet_def (k n : ℕ) :
    ExistsNet k n = (∃ (P L : Type) (_ : Membership P L), IsNet P L k n) := rfl

@[simp, grind =] lemma existsNet_iff {k n : ℕ} :
    ExistsNet k n ↔ ∃ (P L : Type) (_ : Membership P L), IsNet P L k n := Iff.rfl

/-- Existence of a family of `m` mutually orthogonal Latin squares of order `n` on `Fin n`. -/
@[expose] def ExistsMOLS (m n : ℕ) : Prop :=
  ∃ F : Fin m → LatinSquare (Fin n), LatinSquare.AreMutuallyOrthogonal F

/-- Definitional unfolding of `Configuration.ExistsMOLS`. -/
lemma existsMOLS_def (m n : ℕ) :
    ExistsMOLS m n =
      (∃ F : Fin m → LatinSquare (Fin n), LatinSquare.AreMutuallyOrthogonal F) := rfl

@[simp, grind =] lemma existsMOLS_iff {m n : ℕ} :
    ExistsMOLS m n ↔
      ∃ F : Fin m → LatinSquare (Fin n), LatinSquare.AreMutuallyOrthogonal F := Iff.rfl

/-- `LatinSquare.ExistsCompleteMOLS n` agrees with `Configuration.ExistsMOLS (n - 1) n`. -/
@[grind =] lemma existsMOLS_pred_iff_existsCompleteMOLS (n : ℕ) :
    ExistsMOLS (n - 1) n ↔ LatinSquare.ExistsCompleteMOLS n := Iff.rfl

/-- Any `k`-net of order `n` in arbitrary universes witnesses `Configuration.ExistsNet k n`. -/
theorem existsNet_of_isNet {P L : Type*} [Membership P L] {k n : ℕ} [IsNet P L k n] :
    ExistsNet k n := by
  classical
  have hfp : Finite P := IsNet.finite_points (L := L) (k := k) (n := n)
  have hfl : Finite L := IsNet.finite_lines (P := P) (k := k) (n := n)
  cases nonempty_fintype P; cases nonempty_fintype L
  let eP : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let eL : L ≃ Fin (Fintype.card L) := Fintype.equivFin L
  let inst : Membership (Fin (Fintype.card P)) (Fin (Fintype.card L)) :=
    ⟨fun l p ↦ eP.symm p ∈ eL.symm l⟩
  let iso : @Iso P L (Fin (Fintype.card P)) (Fin (Fintype.card L)) _ inst :=
    ⟨eP, eL, fun {p l} ↦ by change eP.symm (eP p) ∈ eL.symm (eL l) ↔ p ∈ l; simp⟩
  exact ⟨Fin (Fintype.card P), Fin (Fintype.card L), inst, iso.isNet⟩

/-- Two-way existence equivalence: for every `2 ≤ k` and `n : ℕ` (in particular for all `1 ≤ n`),
a `k`-net of order `n` exists if and only if `k - 2` mutually orthogonal Latin squares of order `n`
exist. -/
theorem existsNet_iff_existsMOLS {k n : ℕ} (hk : 2 ≤ k) :
    ExistsNet k n ↔ ExistsMOLS (k - 2) n := by
  refine ⟨fun ⟨P, L, _, _⟩ ↦ IsNet.exists_mutuallyOrthogonal P L hk, fun ⟨F, hF⟩ ↦ ?_⟩
  have hnet : IsNet (Fin n × Fin n) (MOLSLine F) (Fintype.card (Fin (k - 2)) + 2)
      (Fintype.card (Fin n)) := MOLSLine.isNet hF
  rw [Fintype.card_fin, Fintype.card_fin, Nat.sub_add_cancel hk] at hnet
  exact existsNet_of_isNet (P := Fin n × Fin n) (L := MOLSLine F)

/-- Specialization to `4`-nets: a `4`-net of order `n` exists if and only if a pair of orthogonal
Latin squares of order `n` exists. -/
theorem existsNet_four_iff_existsMOLS_two (n : ℕ) :
    ExistsNet 4 n ↔ ExistsMOLS 2 n :=
  existsNet_iff_existsMOLS (by decide : 2 ≤ 4)

end MOLSBridge

/-! ### Incidence Gram matrix identity for `k`-nets -/

section GramIdentity

/-- Block intersection count in a `k`-net of order `n`: a line with itself has `n` points, distinct
parallel lines share `0` points, and non-parallel lines share `1` point. -/
theorem IsNet.blockInterCount_eq {P L : Type*} [Membership P L] (k n : ℕ) [IsNet P L k n]
    [DecidableEq L] [DecidableRel (Parallel P (L := L))] (l₁ l₂ : L) :
    blockInterCount P l₁ l₂ =
      if l₁ = l₂ then n else if Parallel P l₁ l₂ then 0 else 1 := by
  have hlr : IsLineRegular P L n := IsNet.line_regular (k := k)
  rcases eq_or_ne l₁ l₂ with rfl | hne
  · simp [hlr.pointCount_eq l₁]
  · simp only [hne, ↓reduceIte]
    by_cases hpar : Parallel P l₁ l₂
    · simp only [hpar, ↓reduceIte, blockInterCount_def]
      exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨p, hp⟩ ↦ hpar.resolve_left hne p hp⟩)
    · simp only [hpar, ↓reduceIte, blockInterCount_def]
      obtain ⟨p, hp, huniq⟩ := IsNet.existsUnique_inter_of_not_parallel (k := k) (n := n) hpar
      have : Unique {q : P // q ∈ l₁ ∧ q ∈ l₂} :=
        { default := ⟨p, hp⟩, uniq := fun ⟨q, hq⟩ ↦ Subtype.ext (huniq q hq) }
      exact Nat.card_unique

/-- **Incidence matrix Gram identity** for a `k`-net of order `n` over any semiring `R`:
`((incidenceMatrix R P L)ᵀ * incidenceMatrix R P L) l₁ l₂` equals `n` if `l₁ = l₂`, `0` if
`l₁ ≠ l₂` and `Parallel P l₁ l₂`, and `1` if `¬ Parallel P l₁ l₂`. -/
theorem IsNet.incidenceMatrix_transpose_mul_apply_semiring (R : Type*) [Semiring R]
    {P L : Type*} [Membership P L] (k n : ℕ) [IsNet P L k n] [Fintype P]
    [DecidableEq L] [DecidableRel (Parallel P (L := L))] (l₁ l₂ : L) :
    ((incidenceMatrix R P L)ᵀ * incidenceMatrix R P L) l₁ l₂ =
      if l₁ = l₂ then (n : R) else if Parallel P l₁ l₂ then 0 else 1 := by
  rw [Configuration.incidenceMatrix_transpose_mul_apply, IsNet.blockInterCount_eq k n]
  split_ifs <;> simp

/-- **Incidence matrix Gram identity** over `ℤ`:
`((incidenceMatrix ℤ P L)ᵀ * incidenceMatrix ℤ P L) l₁ l₂` equals `(n : ℤ)` on the diagonal, `0`
on distinct parallel lines, and `1` on non-parallel lines. -/
theorem IsNet.incidenceMatrix_transpose_mul_apply {P L : Type*} [Membership P L] {k n : ℕ}
    [IsNet P L k n] [Fintype P] [DecidableEq L] [DecidableRel (Parallel P (L := L))]
    (l₁ l₂ : L) :
    ((incidenceMatrix ℤ P L)ᵀ * incidenceMatrix ℤ P L) l₁ l₂ =
      if l₁ = l₂ then (n : ℤ) else if Parallel P l₁ l₂ then 0 else 1 :=
  IsNet.incidenceMatrix_transpose_mul_apply_semiring ℤ k n l₁ l₂

end GramIdentity

/-! ### Binary (`ZMod 2`) line relations, trivial relations, rank bound, and complementation -/

section BinaryRelations

/-- A subset of lines `R : Set L` is a *binary relation* on `(P, L)` if every point `p : P` is
incident to an even number of lines in `R`. -/
@[expose] def IsBinaryRelation (P L : Type*) [Membership P L] (R : Set L) : Prop :=
  ∀ p : P, Even (Nat.card {l : L // l ∈ R ∧ p ∈ l})

lemma isBinaryRelation_def (P L : Type*) [Membership P L] (R : Set L) :
    IsBinaryRelation P L R = ∀ p : P, Even (Nat.card {l : L // l ∈ R ∧ p ∈ l}) := rfl

@[simp, grind =] lemma isBinaryRelation_iff {P L : Type*} [Membership P L] {R : Set L} :
    IsBinaryRelation P L R ↔ ∀ p : P, Even (Nat.card {l : L // l ∈ R ∧ p ∈ l}) := Iff.rfl

lemma isBinaryRelation_empty (P L : Type*) [Membership P L] :
    IsBinaryRelation P L (∅ : Set L) := fun _ ↦ by simp

/-- Characteristic vector `L → ZMod 2` of a set of lines `R : Set L`, defined as
`R.indicator (fun _ ↦ 1)`. -/
@[expose] noncomputable def lineIndicator {L : Type*} (R : Set L) : L → ZMod 2 :=
  R.indicator (fun _ ↦ 1)

lemma lineIndicator_def {L : Type*} (R : Set L) : lineIndicator R = R.indicator (fun _ ↦ 1) := rfl

@[simp, grind =] lemma lineIndicator_apply_of_mem {L : Type*} {R : Set L} {l : L} (hl : l ∈ R) :
    lineIndicator R l = 1 := Set.indicator_of_mem hl _

@[simp, grind =] lemma lineIndicator_apply_of_notMem {L : Type*} {R : Set L} {l : L} (hl : l ∉ R) :
    lineIndicator R l = 0 := Set.indicator_of_notMem hl _

@[simp, grind =] lemma lineIndicator_empty (L : Type*) : lineIndicator (∅ : Set L) = 0 := by
  ext l; simp

/-- Support set `{l : L | v l ≠ 0}` of a `ZMod 2` vector on `L`. -/
@[expose] def lineSupport {L : Type*} (v : L → ZMod 2) : Set L := {l : L | v l ≠ 0}

lemma lineSupport_def {L : Type*} (v : L → ZMod 2) : lineSupport v = {l : L | v l ≠ 0} := rfl

@[simp, grind =] lemma mem_lineSupport_iff {L : Type*} {v : L → ZMod 2} {l : L} :
    l ∈ lineSupport v ↔ v l ≠ 0 := Iff.rfl

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x; exacts [Or.inl rfl, Or.inr rfl]

private lemma zmod_two_ne_zero_iff {x : ZMod 2} : x ≠ 0 ↔ x = 1 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> decide

lemma mem_lineSupport_iff_eq_one {L : Type*} {v : L → ZMod 2} {l : L} :
    l ∈ lineSupport v ↔ v l = 1 := zmod_two_ne_zero_iff

@[simp, grind =] lemma lineSupport_lineIndicator {L : Type*} (R : Set L) :
    lineSupport (lineIndicator R) = R := by ext l; by_cases hl : l ∈ R <;> simp [hl]

@[simp, grind =] lemma lineIndicator_lineSupport {L : Type*} (v : L → ZMod 2) :
    lineIndicator (lineSupport v) = v := by
  ext l; rcases eq_or_ne (v l) 0 with h0 | h1
  · simp [h0]
  · rw [lineIndicator_apply_of_mem (mem_lineSupport_iff.mpr h1), zmod_two_ne_zero_iff.mp h1]

@[simp] lemma lineSupport_zero (L : Type*) : lineSupport (0 : L → ZMod 2) = ∅ := by ext l; simp

lemma lineSupport_nonempty_iff {L : Type*} {v : L → ZMod 2} :
    (lineSupport v).Nonempty ↔ v ≠ 0 :=
  Set.ne_empty_iff_nonempty.symm.trans ⟨fun h hv ↦ h (hv ▸ lineSupport_zero L),
    fun hv h ↦ hv (by rw [← lineIndicator_lineSupport v, h, lineIndicator_empty])⟩

/-- Entrywise formula for `(incidenceMatrix (ZMod 2) P L *ᵥ R.indicator (fun _ ↦ 1)) p` as the
modulo-`2` cast of `Nat.card {l : L // l ∈ R ∧ p ∈ l}`. -/
lemma mulVec_indicator_apply (P L : Type*) [Membership P L] [Fintype L] (R : Set L) (p : P) :
    (incidenceMatrix (ZMod 2) P L *ᵥ R.indicator (fun _ ↦ (1 : ZMod 2))) p =
      (Nat.card {l : L // l ∈ R ∧ p ∈ l} : ZMod 2) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ l : L,
      incidenceMatrix (ZMod 2) P L p l * R.indicator (fun _ ↦ (1 : ZMod 2)) l =
        if l ∈ R ∧ p ∈ l then (1 : ZMod 2) else 0 := fun l ↦ by
    by_cases hR : l ∈ R <;> by_cases hp : p ∈ l <;> simp [hR, hp]
  simp_rw [hterm, Finset.sum_boole]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- **Kernel–relation equivalence**: On a configuration with `[Fintype L]`, the indicator vector
`R.indicator (fun _ ↦ 1)` lies in the kernel of `incidenceMatrix (ZMod 2) P L` if and only if
`IsBinaryRelation P L R` holds. -/
theorem mulVec_indicator_eq_zero_iff (P L : Type*) [Membership P L] [Fintype L] (R : Set L) :
    incidenceMatrix (ZMod 2) P L *ᵥ R.indicator (fun _ ↦ (1 : ZMod 2)) = 0 ↔
      IsBinaryRelation P L R := by
  rw [funext_iff, isBinaryRelation_iff]
  refine forall_congr' fun p ↦ ?_
  rw [Pi.zero_apply, mulVec_indicator_apply, ZMod.natCast_eq_zero_iff_even]

/-- A vector `v : L → ZMod 2` lies in `LinearMap.ker (incidenceMatrix (ZMod 2) P L).mulVecLin` if
and only if its support `lineSupport v` is a binary relation on `(P, L)`. -/
theorem mem_ker_incidenceMatrix_zmodTwo_iff (P L : Type*) [Membership P L] [Fintype L]
    (v : L → ZMod 2) :
    v ∈ LinearMap.ker (incidenceMatrix (ZMod 2) P L).mulVecLin ↔
      IsBinaryRelation P L (lineSupport v) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← mulVec_indicator_eq_zero_iff,
    ← lineIndicator_def, lineIndicator_lineSupport]

section TrivialRelationsAndRank

/-- Characteristic vector of parallel class `c : Fin k` in `[IsNet P L k n]`. -/
@[expose] noncomputable def parallelClassVec (P L : Type*) [Membership P L] (k n : ℕ)
    [IsNet P L k n] (c : Fin k) : L → ZMod 2 :=
  lineIndicator {l : L | IsNet.parallelClass P L k n l = c}

@[simp, grind =] lemma parallelClassVec_apply_of_eq {P L : Type*} [Membership P L] (k n : ℕ)
    [IsNet P L k n] {c : Fin k} {l : L} (h : IsNet.parallelClass P L k n l = c) :
    parallelClassVec P L k n c l = 1 :=
  lineIndicator_apply_of_mem h

@[simp, grind =] lemma parallelClassVec_apply_of_ne {P L : Type*} [Membership P L] (k n : ℕ)
    [IsNet P L k n] {c : Fin k} {l : L} (h : IsNet.parallelClass P L k n l ≠ c) :
    parallelClassVec P L k n c l = 0 :=
  lineIndicator_apply_of_notMem h

/-- Multiplying `incidenceMatrix (ZMod 2) P L` by `parallelClassVec P L k n c` gives `fun _ ↦ 1`. -/
lemma mulVec_parallelClassVec (P L : Type*) [Membership P L] (k n : ℕ) [IsNet P L k n] [Fintype L]
    (c : Fin k) :
    incidenceMatrix (ZMod 2) P L *ᵥ parallelClassVec P L k n c = fun _ ↦ 1 := by
  ext p
  rw [parallelClassVec, lineIndicator_def, mulVec_indicator_apply]
  obtain ⟨l, hl, huniq⟩ := IsNet.existsUnique_mem_of_class P L k n p c
  have : Unique {l' : L // l' ∈ {l' : L | IsNet.parallelClass P L k n l' = c} ∧ p ∈ l'} :=
    { default := ⟨l, hl⟩, uniq := fun ⟨l', hl'⟩ ↦ Subtype.ext (huniq l' hl') }
  rw [Nat.card_unique, Nat.cast_one]

/-- Subspace of *trivial binary relations* of a `k`-net `(P, L)`, defined as the `ZMod 2`-span of
pairwise sums `parallelClassVec c₁ + parallelClassVec c₂` (characteristic vectors of unions of two
distinct parallel classes). -/
@[expose] noncomputable def trivialRelationSubmodule (P L : Type*) [Membership P L] (k n : ℕ)
    [IsNet P L k n] : Submodule (ZMod 2) (L → ZMod 2) :=
  Submodule.span (ZMod 2)
    {v : L → ZMod 2 | ∃ c₁ c₂ : Fin k, v = parallelClassVec P L k n c₁ +
      parallelClassVec P L k n c₂}

/-- Subspace of parallel-class-constant vectors with even class support in `[IsNet P L k n]`. -/
@[expose] noncomputable def classConstantEvenSubmodule (P L : Type*) [Membership P L] (k n : ℕ)
    [IsNet P L k n] : Submodule (ZMod 2) (L → ZMod 2) where
  carrier := {v : L → ZMod 2 | ∃ u : Fin k → ZMod 2, (∑ c : Fin k, u c = 0) ∧
    ∀ l : L, v l = u (IsNet.parallelClass P L k n l)}
  add_mem' := by
    rintro v₁ v₂ ⟨u₁, hu₁, hv₁⟩ ⟨u₂, hu₂, hv₂⟩
    exact ⟨u₁ + u₂, by simp only [Pi.add_apply, Finset.sum_add_distrib, hu₁, hu₂, add_zero],
      fun l ↦ by simp [hv₁ l, hv₂ l]⟩
  zero_mem' := ⟨0, by simp, fun _ ↦ rfl⟩
  smul_mem' := by
    rintro a v ⟨u, hu, hv⟩
    exact ⟨a • u, by simp [← Finset.mul_sum, hu], fun l ↦ by simp [hv l]⟩

/-- Every vector in `trivialRelationSubmodule P L k n` lies in the kernel of
`incidenceMatrix (ZMod 2) P L`. -/
theorem trivialRelationSubmodule_le_ker (P L : Type*) [Membership P L] (k n : ℕ) [IsNet P L k n]
    [Fintype L] :
    trivialRelationSubmodule P L k n ≤
      LinearMap.ker (incidenceMatrix (ZMod 2) P L).mulVecLin := by
  rw [trivialRelationSubmodule, Submodule.span_le]
  rintro v ⟨c₁, c₂, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_add, Matrix.mulVecLin_apply,
    Matrix.mulVecLin_apply, mulVec_parallelClassVec, mulVec_parallelClassVec]
  ext; change (1 : ZMod 2) + 1 = 0; decide

/-- For every `k, n`, `trivialRelationSubmodule P L k n` equals `classConstantEvenSubmodule`. -/
theorem trivialRelationSubmodule_eq_classConstantEven (P L : Type*) [Membership P L] (k n : ℕ)
    [IsNet P L k n] :
    trivialRelationSubmodule P L k n = classConstantEvenSubmodule P L k n := by
  apply le_antisymm
  · rw [trivialRelationSubmodule, Submodule.span_le]
    rintro v ⟨c₁, c₂, rfl⟩
    classical
    let u : Fin k → ZMod 2 := Pi.single c₁ 1 + Pi.single c₂ 1
    refine ⟨u, ?_, fun l ↦ ?_⟩
    · simp only [u, Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']
      decide
    · simp only [Pi.add_apply, u]
      congr 1
      · by_cases h₁ : IsNet.parallelClass P L k n l = c₁
        · rw [parallelClassVec_apply_of_eq k n h₁, h₁, Pi.single_eq_same]
        · rw [parallelClassVec_apply_of_ne k n h₁, Pi.single_eq_of_ne h₁]
      · by_cases h₂ : IsNet.parallelClass P L k n l = c₂
        · rw [parallelClassVec_apply_of_eq k n h₂, h₂, Pi.single_eq_same]
        · rw [parallelClassVec_apply_of_ne k n h₂, Pi.single_eq_of_ne h₂]
  · rintro v ⟨u, hu, hv⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hv0 : v = 0 := by ext l; exact Fin.elim0 (IsNet.parallelClass P L 0 n l)
      exact hv0 ▸ Submodule.zero_mem _
    · classical
      let c₀ : Fin k := ⟨0, hk⟩
      have hdecomp : v = ∑ c : Fin k, u c •
          (parallelClassVec P L k n c + parallelClassVec P L k n c₀) := by
        ext l
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib]
        have h1 : ∑ c : Fin k, u c * parallelClassVec P L k n c l =
            u (IsNet.parallelClass P L k n l) := by
          rw [Finset.sum_eq_single (IsNet.parallelClass P L k n l)]
          · simp
          · intro c _ hc; rw [parallelClassVec_apply_of_ne k n hc.symm, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [h1, ← Finset.sum_mul, hu, zero_mul, add_zero, hv l]
      rw [hdecomp]
      exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨c, c₀, rfl⟩)

/-- When `1 ≤ n`, `trivialRelationSubmodule` is precisely the set of parallel-class-constant
vectors in `ker (incidenceMatrix (ZMod 2) P L)`. -/
theorem IsNet.mem_trivialRelationSubmodule_iff (P L : Type*) [Membership P L] (k n : ℕ)
    [IsNet P L k n] [Fintype L] (hn : 1 ≤ n) (v : L → ZMod 2) :
    v ∈ trivialRelationSubmodule P L k n ↔
      v ∈ LinearMap.ker (incidenceMatrix (ZMod 2) P L).mulVecLin ∧
        ∀ l₁ l₂ : L, Parallel P l₁ l₂ → v l₁ = v l₂ := by
  refine ⟨fun hv ↦ ⟨trivialRelationSubmodule_le_ker P L k n hv, ?_⟩, fun ⟨hker, hconst⟩ ↦ ?_⟩
  · rw [trivialRelationSubmodule_eq_classConstantEven] at hv
    obtain ⟨u, -, hu⟩ := hv
    exact fun l₁ l₂ hpar ↦
      (hu l₁).trans (((IsNet.parallelClass_eq_iff (P := P) (L := L) (k := k) (n := n)).mpr hpar) ▸
        (hu l₂).symm)
  · rw [trivialRelationSubmodule_eq_classConstantEven]
    have hcardP : 0 < Nat.card P := by
      rw [IsNet.card_points (P := P) (L := L) (k := k) (n := n)]; positivity
    obtain ⟨p₀⟩ := (Nat.card_pos_iff.mp hcardP).1
    let u : Fin k → ZMod 2 := fun c ↦ v (IsNet.lineOfClass P L k n p₀ c)
    have hvl : ∀ l : L, v l = u (IsNet.parallelClass P L k n l) := fun l ↦
      hconst l _ ((IsNet.parallelClass_eq_iff (P := P) (L := L) (k := k) (n := n)).mp
        (IsNet.parallelClass_lineOfClass P L k n p₀ _).symm)
    have hv_sum : v = ∑ c : Fin k, u c • parallelClassVec P L k n c := by
      ext l
      rw [Finset.sum_apply, Finset.sum_eq_single (IsNet.parallelClass P L k n l)]
      · simp [hvl l]
      · intro c _ hc; simp [parallelClassVec_apply_of_ne k n hc.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hmul : (incidenceMatrix (ZMod 2) P L).mulVecLin v p₀ = ∑ c : Fin k, u c := by
      rw [hv_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul, Pi.smul_apply, Matrix.mulVecLin_apply, mulVec_parallelClassVec]; simp
    rw [LinearMap.mem_ker] at hker
    exact ⟨u, by rw [← hmul, hker, Pi.zero_apply], hvl⟩

/-- A subset of lines `R : Set L` of a `k`-net is a *trivial relation* if its `ZMod 2` indicator
vector lies in `trivialRelationSubmodule P L k n`. -/
@[expose] def IsTrivialRelation (P L : Type*) [Membership P L] (k n : ℕ) [IsNet P L k n]
    (R : Set L) : Prop :=
  lineIndicator R ∈ trivialRelationSubmodule P L k n

lemma isTrivialRelation_def (P L : Type*) [Membership P L] (k n : ℕ) [IsNet P L k n] (R : Set L) :
    IsTrivialRelation P L k n R = (lineIndicator R ∈ trivialRelationSubmodule P L k n) := rfl

@[simp, grind =] lemma isTrivialRelation_iff {P L : Type*} [Membership P L] {k n : ℕ}
    [IsNet P L k n] {R : Set L} :
    IsTrivialRelation P L k n R ↔ lineIndicator R ∈ trivialRelationSubmodule P L k n := Iff.rfl

/-- A subset of lines `R : Set L` of a `k`-net is a *nontrivial binary relation* if it is a binary
relation that is not trivial. -/
@[expose] def IsNontrivialRelation (P L : Type*) [Membership P L] (k n : ℕ) [IsNet P L k n]
    (R : Set L) : Prop :=
  IsBinaryRelation P L R ∧ ¬ IsTrivialRelation P L k n R

lemma isNontrivialRelation_def (P L : Type*) [Membership P L] (k n : ℕ) [IsNet P L k n]
    (R : Set L) :
    IsNontrivialRelation P L k n R = (IsBinaryRelation P L R ∧ ¬ IsTrivialRelation P L k n R) :=
  rfl

@[simp, grind =] lemma isNontrivialRelation_iff {P L : Type*} [Membership P L] {k n : ℕ}
    [IsNet P L k n] {R : Set L} :
    IsNontrivialRelation P L k n R ↔ IsBinaryRelation P L R ∧ ¬ IsTrivialRelation P L k n R :=
  Iff.rfl

/-- Every nontrivial binary relation is nonempty. -/
theorem IsNontrivialRelation.nonempty {P L : Type*} [Membership P L] {k n : ℕ} [IsNet P L k n]
    {R : Set L} (h : IsNontrivialRelation P L k n R) : R.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  rintro rfl
  exact h.2 (by rw [isTrivialRelation_iff, lineIndicator_empty]; exact Submodule.zero_mem _)

/-- When `1 ≤ n`, the trivial relation subspace of a `k`-net has dimension at least `k - 1`,
witnessed by `k - 1` linearly independent pairwise parallel-class sums. -/
theorem IsNet.le_finrank_trivialRelationSubmodule (P L : Type*) [Membership P L] {k n : ℕ}
    [IsNet P L k n] (hn : 1 ≤ n) :
    k - 1 ≤ Module.finrank (ZMod 2) (trivialRelationSubmodule P L k n) := by
  rcases eq_or_lt_of_le (Nat.zero_le (k - 1)) with h0 | hpos
  · omega
  · let c₀ : Fin k := ⟨0, by omega⟩
    let fam : Fin (k - 1) → trivialRelationSubmodule P L k n := fun i ↦
      ⟨parallelClassVec P L k n ⟨i.val + 1, by omega⟩ + parallelClassVec P L k n c₀,
        Submodule.subset_span ⟨⟨i.val + 1, by omega⟩, c₀, rfl⟩⟩
    have hli : LinearIndependent (ZMod 2) fam := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hcard_cls : 0 < Nat.card {l : L //
          IsNet.parallelClass P L k n l = ⟨i.val + 1, by omega⟩} := by
        rw [IsNet.card_parallelClass_eq P L k n]; omega
      obtain ⟨⟨l, hl⟩⟩ := (Nat.card_pos_iff.mp hcard_cls).1
      have hval := congrArg (fun x : trivialRelationSubmodule P L k n ↦ (x : L → ZMod 2) l) hg
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at hval
      have hne₀ : IsNet.parallelClass P L k n l ≠ c₀ := by
        rw [hl]; intro h; have hv := congrArg Fin.val h; dsimp [c₀] at hv; omega
      rw [Finset.sum_eq_single i] at hval
      · simpa [fam, parallelClassVec_apply_of_eq k n hl,
          parallelClassVec_apply_of_ne k n hne₀] using hval
      · intro j _ hji
        have hnej : IsNet.parallelClass P L k n l ≠ ⟨j.val + 1, by omega⟩ := by
          rw [hl]; intro h; apply hji; ext; have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [fam, parallelClassVec_apply_of_ne k n hnej, parallelClassVec_apply_of_ne k n hne₀]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    have : Finite L := IsNet.finite_lines (P := P) (k := k) (n := n)
    simpa using hli.fintype_card_le_finrank

/-- **Sharp `ZMod 2` rank upper bound for `k`-nets**: for any `k`-net `(P, L)` of order `n` with
`1 ≤ k` and `1 ≤ n`, `(incidenceMatrix (ZMod 2) P L).rank ≤ k * n - k + 1`. -/
theorem IsNet.rank_incidenceMatrix_zmodTwo_le (P L : Type*) [Membership P L] {k n : ℕ}
    [IsNet P L k n] (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (incidenceMatrix (ZMod 2) P L).rank ≤ k * n - k + 1 := by
  have : Finite L := IsNet.finite_lines (P := P) (k := k) (n := n)
  cases nonempty_fintype L
  have hker_le : k - 1 ≤
      Module.finrank (ZMod 2) (LinearMap.ker (incidenceMatrix (ZMod 2) P L).mulVecLin) :=
    (IsNet.le_finrank_trivialRelationSubmodule P L hn).trans
      (Submodule.finrank_mono (trivialRelationSubmodule_le_ker P L k n))
  have hrn := LinearMap.finrank_range_add_finrank_ker (incidenceMatrix (ZMod 2) P L).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hcardL : Fintype.card L = k * n :=
    Nat.card_eq_fintype_card.symm.trans (IsNet.card_lines (P := P) (L := L) (k := k) (n := n))
  have hkn : k ≤ k * n := Nat.le_mul_of_pos_right k (by omega)
  rw [← (incidenceMatrix (ZMod 2) P L).finrank_range_mulVecLin]
  omega

/-- **Parallel-class complementation lemma**: every `ZMod 2` vector `v : L → ZMod 2` can be
translated by a trivial relation `t ∈ trivialRelationSubmodule P L k n` so that `v + t` has
support exceeding `n / 2` in at most one parallel class `c : Fin k`. -/
theorem IsNet.exists_add_mem_trivialRelationSubmodule_card_gt_half_le_one
    (P L : Type*) [Membership P L] (k n : ℕ) [IsNet P L k n] (v : L → ZMod 2) :
    ∃ t ∈ trivialRelationSubmodule P L k n,
      (Finset.univ.filter fun c : Fin k ↦
        n / 2 < Nat.card {l : L // l ∈ lineSupport (v + t) ∧
          IsNet.parallelClass P L k n l = c}).card ≤ 1 := by
  classical
  have : Finite L := IsNet.finite_lines (P := P) (k := k) (n := n)
  cases nonempty_fintype L
  let big : Finset (Fin k) := Finset.univ.filter fun c : Fin k ↦
    n / 2 < Nat.card {l : L // l ∈ lineSupport v ∧ IsNet.parallelClass P L k n l = c}
  let flipSet : Finset (Fin k) :=
    if Even big.card then big else if h : big.Nonempty then big.erase h.choose else ∅
  have hflip_even : Even flipSet.card := by
    dsimp [flipSet]
    split_ifs with heven hne
    · exact heven
    · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp heven
      rw [Finset.card_erase_of_mem hne.choose_spec]; exact ⟨m, by omega⟩
    · simp
  let t : L → ZMod 2 := ∑ c ∈ flipSet, parallelClassVec P L k n c
  have ht_on_class : ∀ (c : Fin k) (l : L), IsNet.parallelClass P L k n l = c →
      t l = if c ∈ flipSet then 1 else 0 := by
    intro c l hl
    simp only [t, Finset.sum_apply]
    split_ifs with hc
    · rw [Finset.sum_eq_single c]
      · exact parallelClassVec_apply_of_eq k n hl
      · intro c' _ hc'; exact parallelClassVec_apply_of_ne k n (hl ▸ hc'.symm)
      · intro habs; exact absurd hc habs
    · exact Finset.sum_eq_zero fun c' hc' ↦
        parallelClassVec_apply_of_ne k n (hl ▸ fun e ↦ hc (e ▸ hc'))
  have ht_mem : t ∈ trivialRelationSubmodule P L k n := by
    rw [trivialRelationSubmodule_eq_classConstantEven]
    refine ⟨fun c ↦ if c ∈ flipSet then 1 else 0, ?_,
      fun l ↦ ht_on_class (IsNet.parallelClass P L k n l) l rfl⟩
    simpa [ZMod.natCast_eq_zero_iff_even] using hflip_even
  have hcard_class : ∀ c : Fin k,
      Nat.card {l : L // l ∈ lineSupport (v + t) ∧ IsNet.parallelClass P L k n l = c} =
        if c ∈ flipSet then
          n - Nat.card {l : L // l ∈ lineSupport v ∧ IsNet.parallelClass P L k n l = c}
        else
          Nat.card {l : L // l ∈ lineSupport v ∧ IsNet.parallelClass P L k n l = c} := by
    intro c
    split_ifs with hc
    · have hiff : ∀ l : {l : L // IsNet.parallelClass P L k n l = c},
          l.val ∈ lineSupport (v + t) ↔ l.val ∉ lineSupport v := by
        intro ⟨l, hl⟩
        have htl : t l = 1 := by simpa [hc] using ht_on_class c l hl
        simp only [mem_lineSupport_iff, Pi.add_apply, htl, not_not]
        rcases zmod_two_eq_zero_or_one (v l) with hv0 | hv1 <;> [simp [hv0]; (rw [hv1]; decide)]
      let e1 : {l : L // l ∈ lineSupport (v + t) ∧ IsNet.parallelClass P L k n l = c} ≃
          {x : {l : L // IsNet.parallelClass P L k n l = c} // x.val ∉ lineSupport v} :=
        ⟨fun ⟨l, h1, h2⟩ ↦ ⟨⟨l, h2⟩, (hiff ⟨l, h2⟩).mp h1⟩,
          fun ⟨⟨l, h2⟩, h1⟩ ↦ ⟨l, (hiff ⟨l, h2⟩).mpr h1, h2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let e2 : {l : L // l ∈ lineSupport v ∧ IsNet.parallelClass P L k n l = c} ≃
          {x : {l : L // IsNet.parallelClass P L k n l = c} // x.val ∈ lineSupport v} :=
        ⟨fun ⟨l, h1, h2⟩ ↦ ⟨⟨l, h2⟩, h1⟩, fun ⟨⟨l, h2⟩, h1⟩ ↦ ⟨l, h1, h2⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr e1, Nat.card_congr e2, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card,
        IsNet.card_parallelClass_eq P L k n c]
    · refine Nat.card_congr ⟨fun ⟨l, h1, h2⟩ ↦ ⟨l, ?_, h2⟩, fun ⟨l, h1, h2⟩ ↦ ⟨l, ?_, h2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ <;>
        (have htl : t l = 0 := by simpa [hc] using ht_on_class c l h2
         simpa [mem_lineSupport_iff, htl] using h1)
  refine ⟨t, ht_mem, ?_⟩
  have hsub : (Finset.univ.filter fun c : Fin k ↦
      n / 2 < Nat.card {l : L // l ∈ lineSupport (v + t) ∧
        IsNet.parallelClass P L k n l = c}) ⊆ big \ flipSet := by
    intro c hc
    have hc' := (Finset.mem_filter.mp hc).2
    rw [hcard_class c] at hc'
    split_ifs at hc' with hcf
    · exfalso
      have hcbig : c ∈ big := by
        dsimp [flipSet] at hcf
        split_ifs at hcf with heven hne
        · exact hcf
        · exact Finset.mem_of_mem_erase hcf
        · exact absurd hcf (Finset.notMem_empty c)
      have hgt := (Finset.mem_filter.mp hcbig).2
      omega
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc'⟩, hcf⟩
  refine (Finset.card_le_card hsub).trans ?_
  dsimp [flipSet]
  split_ifs with heven hne
  · simp
  · have hsdiff : big \ big.erase hne.choose = {hne.choose} := by
      ext c
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      exact ⟨fun ⟨hb, hnot⟩ ↦ Classical.byContradiction fun hne' ↦ hnot ⟨hne', hb⟩,
        by rintro rfl; exact ⟨hne.choose_spec, fun ⟨hne', _⟩ ↦ hne' rfl⟩⟩
    rw [hsdiff, Finset.card_singleton]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Set-level corollary of parallel-class complementation: if `R : Set L` is a nontrivial binary
relation in `[IsNet P L k n]`, there exists a nonempty nontrivial binary relation `R' : Set L` such
that at most one parallel class contains more than `n / 2` lines of `R'`. -/
theorem IsNet.exists_isNontrivialRelation_card_gt_half_le_one
    (P L : Type*) [Membership P L] (k n : ℕ) [IsNet P L k n]
    {R : Set L} (hR : IsNontrivialRelation P L k n R) :
    ∃ R' : Set L, IsNontrivialRelation P L k n R' ∧ R'.Nonempty ∧
      (Finset.univ.filter fun c : Fin k ↦
        n / 2 < Nat.card {l : L // l ∈ R' ∧ IsNet.parallelClass P L k n l = c}).card ≤ 1 := by
  classical
  have : Finite L := IsNet.finite_lines (P := P) (k := k) (n := n)
  cases nonempty_fintype L
  obtain ⟨t, ht, hcard⟩ :=
    IsNet.exists_add_mem_trivialRelationSubmodule_card_gt_half_le_one P L k n (lineIndicator R)
  let R' : Set L := lineSupport (lineIndicator R + t)
  have hker_v : lineIndicator R ∈ LinearMap.ker (incidenceMatrix (ZMod 2) P L).mulVecLin := by
    rw [mem_ker_incidenceMatrix_zmodTwo_iff, lineSupport_lineIndicator]; exact hR.1
  have hbin' : IsBinaryRelation P L R' :=
    (mem_ker_incidenceMatrix_zmodTwo_iff P L (lineIndicator R + t)).mp
      (Submodule.add_mem _ hker_v (trivialRelationSubmodule_le_ker P L k n ht))
  have hnot_triv' : ¬ IsTrivialRelation P L k n R' := by
    rw [isTrivialRelation_iff, lineIndicator_lineSupport]
    intro hmem
    exact hR.2 (by simpa [isTrivialRelation_iff] using Submodule.sub_mem _ hmem ht)
  have hnontriv' : IsNontrivialRelation P L k n R' := ⟨hbin', hnot_triv'⟩
  exact ⟨R', hnontriv', hnontriv'.nonempty, hcard⟩

end TrivialRelationsAndRank

end BinaryRelations

/-! ### Howard's uniform-type theorem for `4`-nets of order `n ≡ 2 (mod 4)` -/

section FourNetUniformType

private lemma fin_four_sum_sub {c : Fin 4 → ℕ} (hc : ∀ a, c a ≤ ∑ i : Fin 4, c i) :
    ∑ a : Fin 4, ((∑ i : Fin 4, c i) - c a) = 3 * ∑ i : Fin 4, c i := by
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  simp only [Fin.sum_univ_four] at h0 h1 h2 h3 ⊢; omega

private lemma eq_or_eq_of_mul_eq_int {x y A B : ℤ} (h : x * (B - x) = A ∧ y * (B - y) = A) :
    x = y ∨ x + y = B := by
  have hdiff : (x - y) * (x + y - B) = 0 := by
    calc (x - y) * (x + y - B) = -(x * (B - x) - y * (B - y)) := by ring
      _ = -(A - A) := by rw [h.1, h.2]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hdiff).imp sub_eq_zero.mp sub_eq_zero.mp

/-- **Howard's uniform-type theorem for `4`-nets of order `n ≡ 2 (mod 4)`**:
In a `4`-net `(P, L)` of order `n` with `n % 4 = 2`, if `R : Set L` is a nonempty binary relation
(`IsBinaryRelation P L R`) such that at least three parallel classes each contain at most `n / 2`
lines of `R`, then there exists an even `m : ℕ` with `n ≤ 3 * m` and `2 * m < n` such that every
parallel class contains exactly `m` lines of `R`. -/
theorem IsNet.exists_eq_type_of_isBinaryRelation_four (P L : Type*) [Membership P L] {n : ℕ}
    [IsNet P L 4 n] (hn4 : n % 4 = 2) {R : Set L} (hR : IsBinaryRelation P L R)
    (hne : R.Nonempty)
    (hle_three : 3 ≤ (Finset.univ.filter fun a : Fin 4 ↦
      Nat.card {l : L // l ∈ R ∧ IsNet.parallelClass P L 4 n l = a} ≤ n / 2).card) :
    ∃ m : ℕ, Even m ∧ n ≤ 3 * m ∧ 2 * m < n ∧
      ∀ a : Fin 4, Nat.card {l : L // l ∈ R ∧ IsNet.parallelClass P L 4 n l = a} = m := by
  classical
  have : Finite P := IsNet.finite_points (L := L) (k := 4) (n := n)
  have : Finite L := IsNet.finite_lines (P := P) (k := 4) (n := n)
  have hpr : IsPointRegular P L 4 := IsNet.point_regular (n := n)
  have hlr : IsLineRegular P L n := IsNet.line_regular (k := 4)
  cases nonempty_fintype P; cases nonempty_fintype L
  have hn2 : 2 ≤ n := by omega
  let Rfin : Finset L := Finset.univ.filter (· ∈ R)
  let cls : L → Fin 4 := IsNet.parallelClass P L 4 n
  let C : Fin 4 → Finset L := fun a ↦ Finset.univ.filter (fun l ↦ cls l = a)
  let RC : Fin 4 → Finset L := fun a ↦ Finset.univ.filter (fun l ↦ l ∈ R ∧ cls l = a)
  let c : Fin 4 → ℕ := fun a ↦ (RC a).card
  have hc_eq : ∀ a : Fin 4,
      Nat.card {l : L // l ∈ R ∧ IsNet.parallelClass P L 4 n l = a} = c a := fun a ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hC_card : ∀ a : Fin 4, (C a).card = n := fun a ↦ by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact IsNet.card_parallelClass_eq P L 4 n a
  have hRC_sub : ∀ a : Fin 4, RC a ⊆ C a := fun a l hl ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ l, (Finset.mem_filter.mp hl).2.2⟩
  let S : ℕ := ∑ a : Fin 4, c a
  have hc_le_S : ∀ a : Fin 4, c a ≤ S := fun a ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  have hRcard : Rfin.card = S := by
    have hpart : Rfin = Finset.univ.biUnion RC := by
      ext m; simp only [Rfin, RC, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun hm ↦ ⟨cls m, hm, rfl⟩, fun ⟨_, hm, _⟩ ↦ hm⟩
    rw [hpart, Finset.card_biUnion fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun m h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2)]
  let deg : P → ℕ := fun p ↦ (Rfin.filter (p ∈ ·)).card
  have hdeg_even : ∀ p : P, Even (deg p) := fun p ↦ by
    have heq : deg p = Nat.card {l : L // l ∈ R ∧ p ∈ l} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact congrArg Finset.card (by ext l; simp [Rfin])
    exact heq ▸ hR p
  have hdeg_le_four : ∀ p : P, deg p ≤ 4 := fun p ↦ by
    have h4 : (Finset.univ.filter (fun l : L ↦ p ∈ l)).card = 4 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← lineCount, hpr.lineCount_eq p]
    exact h4 ▸ Finset.card_le_card fun l hl ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ l, (Finset.mem_filter.mp hl).2⟩
  let P4 : Finset P := Finset.univ.filter (fun p ↦ deg p = 4)
  let P0 : Finset P := Finset.univ.filter (fun p ↦ deg p = 0)
  have hmem_R_of_deg_four : ∀ {p : P} {l : L}, deg p = 4 → p ∈ l → l ∈ R := by
    intro p l hp4 hpl
    have hsub : Rfin.filter (p ∈ ·) ⊆ Finset.univ.filter (fun m : L ↦ p ∈ m) := fun m hm ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, (Finset.mem_filter.mp hm).2⟩
    have hcard4 : (Finset.univ.filter (fun m : L ↦ p ∈ m)).card = 4 := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← lineCount, hpr.lineCount_eq p]
    have heq := Finset.eq_of_subset_of_card_le hsub (by change _ ≤ deg p; omega)
    have hl_in : l ∈ Rfin.filter (p ∈ ·) :=
      heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ l, hpl⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hl_in).1).2
  have hnotMem_R_of_deg_zero : ∀ {p : P} {l : L}, deg p = 0 → p ∈ l → l ∉ R := fun hp0 hpl hlR ↦
    absurd hp0 (ne_of_gt (Finset.card_pos.mpr
      ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlR⟩, hpl⟩⟩))
  have hline_card : ∀ l : L, (Finset.univ.filter (fun p : P ↦ p ∈ l)).card = n := fun l ↦ by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← pointCount, hlr.pointCount_eq l]
  have hline_sum : ∀ (a : Fin 4) (l : L), cls l = a →
      ∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ l),
        (Finset.univ.filter (fun m : L ↦ m ∈ R ∧ cls m ≠ a ∧ p ∈ m)).card = S - c a := by
    intro a l hla
    have hswap :
        ∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ l),
          (Finset.univ.filter (fun m : L ↦ m ∈ R ∧ cls m ≠ a ∧ p ∈ m)).card =
        ∑ m ∈ Finset.univ.filter (fun m : L ↦ m ∈ R ∧ cls m ≠ a),
          (Finset.univ.filter (fun p : P ↦ p ∈ l ∧ p ∈ m)).card := by
      simp only [Finset.card_filter]
      calc ∑ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ l),
              ∑ m : L, (if m ∈ R ∧ cls m ≠ a ∧ p ∈ m then 1 else 0)
          = ∑ p : P, ∑ m : L,
              (if p ∈ l ∧ m ∈ R ∧ cls m ≠ a ∧ p ∈ m then 1 else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hpl : p ∈ l <;> simp [hpl]
        _ = ∑ m : L, ∑ p : P,
              (if p ∈ l ∧ m ∈ R ∧ cls m ≠ a ∧ p ∈ m then 1 else 0) := Finset.sum_comm
        _ = ∑ m ∈ Finset.univ.filter (fun m : L ↦ m ∈ R ∧ cls m ≠ a),
              ∑ p : P, (if p ∈ l ∧ p ∈ m then 1 else 0) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            by_cases hm : m ∈ R ∧ cls m ≠ a
            · simp [hm.1, hm.2]
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
              refine Finset.sum_eq_zero fun p _ ↦ ?_
              simp only [ite_eq_right_iff]; rintro ⟨_, h1, h2, _⟩; exact False.elim (hm ⟨h1, h2⟩)
    rw [hswap]
    have hone : ∀ m ∈ Finset.univ.filter (fun m : L ↦ m ∈ R ∧ cls m ≠ a),
        (Finset.univ.filter (fun p : P ↦ p ∈ l ∧ p ∈ m)).card = 1 := by
      intro m hm; rw [Finset.mem_filter] at hm
      obtain ⟨p, hp, huniq⟩ := IsNet.existsUnique_inter_of_not_parallel (k := 4) (n := n)
        (fun hpar ↦ hm.2.2
          (((IsNet.parallelClass_eq_iff (P := P) (L := L) (k := 4) (n := n)).mpr hpar).symm.trans
            hla))
      exact Finset.card_eq_one.mpr ⟨p, by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hq ↦ huniq q hq, by rintro rfl; exact hp⟩⟩
    rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]
    have hsdiff : Finset.univ.filter (fun m : L ↦ m ∈ R ∧ cls m ≠ a) = Rfin \ RC a := by
      ext m; simp only [Rfin, RC, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨_, h3⟩ ↦ h2 h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 ⟨h1, h3⟩⟩⟩
    have hinter : RC a ∩ Rfin = RC a := Finset.inter_eq_left.mpr fun m hm ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, (Finset.mem_filter.mp hm).2.1⟩
    rw [hsdiff, Finset.card_sdiff, hinter, hRcard]
  have hdeg_split : ∀ (a : Fin 4) (l : L), cls l = a → ∀ p : P, p ∈ l →
      deg p = (if l ∈ R then 1 else 0) +
        (Finset.univ.filter (fun m : L ↦ m ∈ R ∧ cls m ≠ a ∧ p ∈ m)).card := by
    intro a l hla p hpl
    have hsame : ∀ m : L, m ∈ R → cls m = a → p ∈ m → m = l := fun m _ hma hpm ↦
      ((IsNet.parallelClass_eq_iff (P := P) (L := L) (k := 4) (n := n)).mp
        (hma.trans hla.symm)).eq_of_mem hpm hpl
    split_ifs with hlR
    · have hins : Rfin.filter (p ∈ ·) =
          insert l (Finset.univ.filter (fun m : L ↦ m ∈ R ∧ cls m ≠ a ∧ p ∈ m)) := by
        ext m; simp only [Rfin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun ⟨hmR, hpm⟩ ↦ if hma : cls m = a then Or.inl (hsame m hmR hma hpm)
            else Or.inr ⟨hmR, hma, hpm⟩,
          by rintro (rfl | ⟨hmR, _, hpm⟩); exacts [⟨hlR, hpl⟩, ⟨hmR, hpm⟩]⟩
      have hnotMem : l ∉ Finset.univ.filter (fun m : L ↦ m ∈ R ∧ cls m ≠ a ∧ p ∈ m) := by
        simp [hla]
      dsimp [deg]; rw [hins, Finset.card_insert_of_notMem hnotMem, add_comm]
    · rw [zero_add]
      exact congrArg Finset.card (by
        ext m; simp only [Rfin, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hmR, hpm⟩ ↦ ⟨hmR, fun hma ↦ hlR (hsame m hmR hma hpm ▸ hmR), hpm⟩,
          fun ⟨hmR, _, hpm⟩ ↦ ⟨hmR, hpm⟩⟩)
  have hline_in_R : ∀ (a : Fin 4) (l : L), l ∈ R → cls l = a →
      S - c a = n + 2 * (P4.filter (· ∈ l)).card := by
    intro a l hlR hla; rw [← hline_sum a l hla]
    have hterm : ∀ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ l),
        (Finset.univ.filter (fun m : L ↦ m ∈ R ∧ cls m ≠ a ∧ p ∈ m)).card =
          1 + 2 * if p ∈ P4 then 1 else 0 := by
      intro p hp
      have hsp := hdeg_split a l hla p (Finset.mem_filter.mp hp).2
      have hle4 := hdeg_le_four p; obtain ⟨r, hr⟩ := hdeg_even p
      have hp4_iff : p ∈ P4 ↔ deg p = 4 := by simp [P4]
      split_ifs at hsp ⊢ with hp4
      · have := hp4_iff.mp hp4; omega
      · have := mt hp4_iff.mpr hp4; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      mul_one, hline_card l, ← Finset.mul_sum, Finset.sum_boole]
    exact congrArg (fun t ↦ n + 2 * Finset.card t) (by ext p; simp [P4, and_comm])
  have hline_not_R : ∀ (a : Fin 4) (l : L), l ∉ R → cls l = a →
      (S - c a) + 2 * (P0.filter (· ∈ l)).card = 2 * n := by
    intro a l hlR hla; rw [← hline_sum a l hla]
    have hterm : ∀ p ∈ Finset.univ.filter (fun p : P ↦ p ∈ l),
        (Finset.univ.filter (fun m : L ↦ m ∈ R ∧ cls m ≠ a ∧ p ∈ m)).card +
          2 * (if p ∈ P0 then 1 else 0) = 2 := by
      intro p hp
      have hpl : p ∈ l := (Finset.mem_filter.mp hp).2
      have hsp := hdeg_split a l hla p hpl
      have hle4 := hdeg_le_four p; obtain ⟨r, hr⟩ := hdeg_even p
      have hne4 : deg p ≠ 4 := fun hd4 ↦ hlR (hmem_R_of_deg_four hd4 hpl)
      have hp0_iff : p ∈ P0 ↔ deg p = 0 := by simp [P0]
      split_ifs at hsp ⊢ with hp0
      · have := hp0_iff.mp hp0; omega
      · have := mt hp0_iff.mpr hp0; omega
    have hsum2 := Finset.sum_congr (s₁ := Finset.univ.filter (fun p : P ↦ p ∈ l)) rfl hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hline_card l, mul_comm n 2,
      ← Finset.mul_sum, Finset.sum_boole] at hsum2
    have hfilt : (Finset.univ.filter (fun p : P ↦ p ∈ l)).filter (· ∈ P0) =
        P0.filter (· ∈ l) := by ext p; simp [P0, and_comm]
    rwa [hfilt] at hsum2
  have heven_sub : ∀ a : Fin 4, Even (S - c a) := fun a ↦ by
    by_cases hpos : 0 < c a
    · obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
      have := hline_in_R a l (Finset.mem_filter.mp hl).2.1 (Finset.mem_filter.mp hl).2.2
      exact ⟨2 * (n / 4) + 1 + (P4.filter (· ∈ l)).card, by omega⟩
    · have hlt : (RC a).card < (C a).card := by rw [hC_card a]; change c a < n; omega
      obtain ⟨l, hlC, hlRC⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
        ⟨hRC_sub a, fun e ↦ absurd (congrArg Finset.card e) (ne_of_lt hlt)⟩)
      have hla : cls l = a := (Finset.mem_filter.mp hlC).2
      have := hline_not_R a l (fun hr ↦ hlRC (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hr, hla⟩))
        hla
      exact ⟨n - (P0.filter (· ∈ l)).card, by omega⟩
  have hS_even : Even S := by
    have h3S : Even (3 * S) := by
      rw [← fin_four_sum_sub hc_le_S, Fin.sum_univ_four]
      exact (((heven_sub 0).add (heven_sub 1)).add (heven_sub 2)).add (heven_sub 3)
    exact (Nat.even_mul.mp h3S).resolve_left (by decide)
  have hc_even : ∀ a : Fin 4, Even (c a) := fun a ↦ by
    have := hc_le_S a; obtain ⟨u, _⟩ := hS_even; obtain ⟨v, _⟩ := heven_sub a
    exact ⟨u - v, by omega⟩
  have hP4_eq : ∀ a : Fin 4, 2 * P4.card = c a * (S - c a - n) := fun a ↦ by
    have hbi : P4 = (RC a).biUnion (fun l ↦ P4.filter (· ∈ l)) := by
      ext p; simp only [RC, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hp4 ↦ ?_, fun ⟨_, _, hp4, _⟩ ↦ hp4⟩
      obtain ⟨l, ⟨hla, hpl⟩, -⟩ := IsNet.existsUnique_mem_of_class P L 4 n p a
      exact ⟨l, ⟨hmem_R_of_deg_four (Finset.mem_filter.mp hp4).2 hpl, hla⟩, hp4, hpl⟩
    have hdisj : (RC a : Set L).PairwiseDisjoint (fun l ↦ P4.filter (· ∈ l)) :=
      fun l₁ hl₁ l₂ hl₂ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne <|
        ((IsNet.parallelClass_eq_iff (P := P) (L := L) (k := 4) (n := n)).mp
          ((Finset.mem_filter.mp hl₁).2.2.trans (Finset.mem_filter.mp hl₂).2.2.symm)).eq_of_mem
          (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
    have hcard4 : P4.card = ∑ l ∈ RC a, (P4.filter (· ∈ l)).card := by
      conv_lhs => rw [hbi, Finset.card_biUnion hdisj]
    rw [hcard4, Finset.mul_sum, Finset.sum_congr rfl (g := fun _ ↦ S - c a - n) fun l hl ↦ by
      have := hline_in_R a l (Finset.mem_filter.mp hl).2.1 (Finset.mem_filter.mp hl).2.2; omega,
      Finset.sum_const, smul_eq_mul]
  have hP0_eq : ∀ a : Fin 4, 2 * P0.card = (n - c a) * (2 * n - (S - c a)) := fun a ↦ by
    let comp : Finset L := Finset.univ.filter (fun l ↦ l ∉ R ∧ cls l = a)
    have hcomp_card : comp.card = n - c a := by
      have hsdiff : comp = C a \ RC a := by
        ext l; simp only [comp, C, RC, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_sdiff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun ⟨h3, _⟩ ↦ h1 h3⟩, fun ⟨h2, h1⟩ ↦ ⟨fun h3 ↦ h1 ⟨h3, h2⟩, h2⟩⟩
      rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr (hRC_sub a), hC_card a]
    have hbi : P0 = comp.biUnion (fun l ↦ P0.filter (· ∈ l)) := by
      ext p; simp only [comp, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hp0 ↦ ?_, fun ⟨_, _, hp0, _⟩ ↦ hp0⟩
      obtain ⟨l, ⟨hla, hpl⟩, -⟩ := IsNet.existsUnique_mem_of_class P L 4 n p a
      exact ⟨l, ⟨hnotMem_R_of_deg_zero (Finset.mem_filter.mp hp0).2 hpl, hla⟩, hp0, hpl⟩
    have hdisj : (comp : Set L).PairwiseDisjoint (fun l ↦ P0.filter (· ∈ l)) :=
      fun l₁ hl₁ l₂ hl₂ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne <|
        ((IsNet.parallelClass_eq_iff (P := P) (L := L) (k := 4) (n := n)).mp
          ((Finset.mem_filter.mp hl₁).2.2.trans (Finset.mem_filter.mp hl₂).2.2.symm)).eq_of_mem
          (Finset.mem_filter.mp hp₁).2 (Finset.mem_filter.mp hp₂).2
    have hcard0 : P0.card = ∑ l ∈ comp, (P0.filter (· ∈ l)).card := by
      conv_lhs => rw [hbi, Finset.card_biUnion hdisj]
    rw [hcard0, Finset.mul_sum, Finset.sum_congr rfl (g := fun _ ↦ 2 * n - (S - c a)) fun l hl ↦ by
      have := hline_not_R a l (Finset.mem_filter.mp hl).2.1 (Finset.mem_filter.mp hl).2.2; omega,
      Finset.sum_const, smul_eq_mul, hcomp_card]
  have hsum_deg : ∑ p : P, deg p = n * S := by
    have hswap : ∑ p : P, deg p = ∑ l ∈ Rfin, (Finset.univ.filter (fun p : P ↦ p ∈ l)).card := by
      simp_rw [deg, Finset.card_filter]; rw [Finset.sum_comm]
    rw [hswap, Finset.sum_congr rfl fun l _ ↦ hline_card l, Finset.sum_const, smul_eq_mul,
      mul_comm, hRcard]
  have hcardP : Fintype.card P = n ^ 2 :=
    Nat.card_eq_fintype_card.symm.trans (IsNet.card_points (P := P) (L := L) (k := 4) (n := n))
  have hglobal : n * S + 2 * P0.card = 2 * n ^ 2 + 2 * P4.card := by
    have hpt : ∀ p : P,
        deg p + 2 * (if p ∈ P0 then 1 else 0) = 2 + 2 * (if p ∈ P4 then 1 else 0) := fun p ↦ by
      have := hdeg_le_four p; obtain ⟨r, _⟩ := hdeg_even p
      have hp0_iff : p ∈ P0 ↔ deg p = 0 := by simp [P0]
      have hp4_iff : p ∈ P4 ↔ deg p = 4 := by simp [P4]
      split_ifs with hp0 hp4 hp4
      · have := hp0_iff.mp hp0; have := hp4_iff.mp hp4; omega
      · have := hp0_iff.mp hp0; omega
      · have := hp4_iff.mp hp4; omega
      · have := mt hp0_iff.mpr hp0; have := mt hp4_iff.mpr hp4; omega
    have hsum_pt := Finset.sum_congr (s₁ := (Finset.univ : Finset P)) rfl fun p _ ↦ hpt p
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcardP, smul_eq_mul,
      ← Finset.mul_sum, Finset.sum_boole, Finset.filter_univ_mem, hsum_deg] at hsum_pt
    simpa [Nat.mul_comm 2 (n ^ 2)] using hsum_pt
  have hS_pos : 0 < S := by
    obtain ⟨l₀, hl₀⟩ := hne
    have hpos : 0 < c (cls l₀) := Finset.card_pos.mpr
      ⟨l₀, Finset.mem_filter.mpr ⟨Finset.mem_univ l₀, hl₀, rfl⟩⟩
    have := hc_le_S (cls l₀); omega
  have hn_le_sub_of_pos : ∀ a : Fin 4, 0 < c a → n ≤ S - c a := fun a hpos ↦ by
    obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
    have := hline_in_R a l (Finset.mem_filter.mp hl).2.1 (Finset.mem_filter.mp hl).2.2; omega
  have hsub_le_two_n_of_lt : ∀ a : Fin 4, c a < n → S - c a ≤ 2 * n := fun a hlt ↦ by
    have hlt' : (RC a).card < (C a).card := by rw [hC_card a]; exact hlt
    obtain ⟨l, hlC, hlRC⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hRC_sub a, fun e ↦ absurd (congrArg Finset.card e) (ne_of_lt hlt')⟩)
    have hla : cls l = a := (Finset.mem_filter.mp hlC).2
    have := hline_not_R a l (fun hr ↦ hlRC (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hr, hla⟩)) hla
    omega
  have hquad_int : ∀ a : Fin 4,
      (c a : ℤ) * (((S : ℤ) - (n : ℤ)) - (c a : ℤ)) = 2 * (P4.card : ℤ) := fun a ↦ by
    rcases Nat.eq_zero_or_pos (c a) with h0 | hpos
    · have hle2n : S ≤ 2 * n := by have := hsub_le_two_n_of_lt a (by omega); omega
      have hp0 : 2 * P0.card = n * (2 * n - S) := by
        have := hP0_eq a; rwa [h0, Nat.sub_zero, Nat.sub_zero] at this
      have hp0_int : 2 * (P0.card : ℤ) = (n : ℤ) * (2 * (n : ℤ) - (S : ℤ)) := by
        zify [hle2n] at hp0; exact hp0
      have hglob_int : (n : ℤ) * (S : ℤ) + 2 * (P0.card : ℤ) =
          2 * (n : ℤ) ^ 2 + 2 * (P4.card : ℤ) := by exact_mod_cast hglobal
      have hp4_zero : (2 : ℤ) * (P4.card : ℤ) = 0 := by linarith
      rw [h0, Nat.cast_zero, zero_mul, hp4_zero]
    · have hnle : n ≤ S - c a := hn_le_sub_of_pos a hpos
      have hleS : c a ≤ S := hc_le_S a
      have hp4 := hP4_eq a
      zify [hnle, hleS] at hp4; linarith
  let small : Finset (Fin 4) := Finset.univ.filter (fun a : Fin 4 ↦ c a ≤ n / 2)
  have hsmall_card : 3 ≤ small.card := by simpa only [small, hc_eq] using hle_three
  have htwo_lt_of_small : ∀ a ∈ small, 2 * c a < n := fun a ha ↦ by
    have := (Finset.mem_filter.mp ha).2; obtain ⟨_, _⟩ := hc_even a; omega
  have hc_or_sum : ∀ a b : Fin 4, c a = c b ∨ c a + c b + n = S := fun a b ↦
    (eq_or_eq_of_mul_eq_int ⟨hquad_int a, hquad_int b⟩).imp Int.ofNat.inj (fun _ ↦ by omega)
  have htwo_lt_all : ∀ w : Fin 4, 2 * c w < n := by
    intro w
    by_contra hw_ge
    have hw_not_small : w ∉ small := fun hw ↦ hw_ge (htwo_lt_of_small w hw)
    have hsub_erase : small ⊆ Finset.univ.erase w := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun e ↦ hw_not_small (e ▸ hx), Finset.mem_univ x⟩
    have herase_card : (Finset.univ.erase w).card = 3 := by simp
    have hsmall_eq : small = Finset.univ.erase w :=
      Finset.eq_of_subset_of_card_le hsub_erase (by omega)
    have hmem_of_ne : ∀ x : Fin 4, x ≠ w → 2 * c x < n := fun x hxw ↦
      htwo_lt_of_small x (hsmall_eq ▸ Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ x⟩)
    have hS4 : S = c 0 + c 1 + c 2 + c 3 := Fin.sum_univ_four c
    fin_cases w <;> dsimp at hw_ge hmem_of_ne
    · have : n ≤ 2 * c 0 := not_lt.mp hw_ge; have := hmem_of_ne 1 (by decide)
      have := hmem_of_ne 2 (by decide); have := hmem_of_ne 3 (by decide)
      have := (hc_or_sum 1 0).resolve_left (by omega); omega
    · have : n ≤ 2 * c 1 := not_lt.mp hw_ge; have := hmem_of_ne 0 (by decide)
      have := hmem_of_ne 2 (by decide); have := hmem_of_ne 3 (by decide)
      have := (hc_or_sum 0 1).resolve_left (by omega); omega
    · have : n ≤ 2 * c 2 := not_lt.mp hw_ge; have := hmem_of_ne 0 (by decide)
      have := hmem_of_ne 1 (by decide); have := hmem_of_ne 3 (by decide)
      have := (hc_or_sum 0 2).resolve_left (by omega); omega
    · have : n ≤ 2 * c 3 := not_lt.mp hw_ge; have := hmem_of_ne 0 (by decide)
      have := hmem_of_ne 1 (by decide); have := hmem_of_ne 2 (by decide)
      have := (hc_or_sum 0 3).resolve_left (by omega); omega
  have hc_const : ∀ a : Fin 4, c a = c 0 := by
    have := htwo_lt_all 0; have := htwo_lt_all 1
    have := htwo_lt_all 2; have := htwo_lt_all 3
    have hS4 : S = c 0 + c 1 + c 2 + c 3 := Fin.sum_univ_four c
    intro a; fin_cases a
    · rfl
    · rcases hc_or_sum 1 0 with h | h <;> [exact h; omega]
    · rcases hc_or_sum 2 0 with h | h <;> [exact h; omega]
    · rcases hc_or_sum 3 0 with h | h <;> [exact h; omega]
  have hS_eq : S = 4 * c 0 := by
    rw [show S = c 0 + c 1 + c 2 + c 3 from Fin.sum_univ_four c,
      hc_const 1, hc_const 2, hc_const 3]; ring
  have hn_le : n ≤ 3 * c 0 := by have := hn_le_sub_of_pos 0 (by omega); omega
  exact ⟨c 0, hc_even 0, hn_le, htwo_lt_all 0, fun a ↦ (hc_const a) ▸ hc_eq a⟩

end FourNetUniformType

/-! ### Concrete `[Nontrivial]` `4`-net(`3`) witness and negative witness -/

section Witnesses

/-- Explicit pair of mutually orthogonal Latin squares over `ZMod 3` built from
`LatinSquare.linearField` at units `1` and `2`. -/
@[expose] def zmodThreeMOLS : Fin 2 → LatinSquare (ZMod 3) :=
  ![LatinSquare.linearField (Units.mk0 1 (by decide)),
    LatinSquare.linearField (Units.mk0 2 (by decide))]

/-- The `Fin 2`-indexed family `Configuration.zmodThreeMOLS` is mutually orthogonal. -/
theorem areMutuallyOrthogonal_zmodThreeMOLS :
    LatinSquare.AreMutuallyOrthogonal zmodThreeMOLS := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact LatinSquare.orthogonal_linearField fun h ↦ by
      have hv : (1 : ZMod 3) = 2 := congrArg Units.val h; revert hv; decide
  · exact LatinSquare.orthogonal_linearField fun h ↦ by
      have hv : (2 : ZMod 3) = 1 := congrArg Units.val h; revert hv; decide
  · exact absurd rfl hij

/-- Concrete `[Nontrivial]` `4`-net of order `3` on `(ZMod 3 × ZMod 3, MOLSLine zmodThreeMOLS)`
with `9` points and `12` lines. -/
theorem isNet_zmodThreeMOLS :
    IsNet (ZMod 3 × ZMod 3) (MOLSLine zmodThreeMOLS) 4 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa [ZMod.card] using MOLSLine.isNet areMutuallyOrthogonal_zmodThreeMOLS

/-- Canonical `Fintype` instance on `MOLSLine zmodThreeMOLS` for matrix rank evaluation. -/
@[expose, instance_reducible]
def fintypeMOLSLineZModThree : Fintype (MOLSLine zmodThreeMOLS) :=
  Fintype.ofEquiv _ (MOLSLine.equivSumProd zmodThreeMOLS).symm

/-- Non-vacuity witness for the sharp `ZMod 2` rank bound on the concrete `4`-net of order `3`:
`(incidenceMatrix (ZMod 2) (ZMod 3 × ZMod 3) (MOLSLine zmodThreeMOLS)).rank ≤ 9`
(`4 * 3 - 4 + 1 = 9`). -/
theorem rank_incidenceMatrix_zmodThreeMOLS_le :
    (incidenceMatrix (ZMod 2) (ZMod 3 × ZMod 3) (MOLSLine zmodThreeMOLS)).rank ≤ 9 := by
  have : IsNet (ZMod 3 × ZMod 3) (MOLSLine zmodThreeMOLS) 4 3 := isNet_zmodThreeMOLS
  exact IsNet.rank_incidenceMatrix_zmodTwo_le (ZMod 3 × ZMod 3) (MOLSLine zmodThreeMOLS)
    (by decide : 1 ≤ 4) (by decide : 1 ≤ 3)

/-- Negative witness: `(Unit, Finset Unit)` with standard `Finset` membership is not a `4`-net of
order `1` (since `Finset Unit` has `2 ≠ 4 * 1` lines). -/
theorem not_isNet_finset_four_one :
    ¬ IsNet Unit (Finset Unit) 4 1 := by
  intro h
  have hcl := h.card_lines
  rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_unit] at hcl
  omega

end Witnesses

end Configuration

end
