module

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedHomology.Boundary
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare

/-!
# Oriented Simplicial Homology Groups and Ordered Comparison

Order-free oriented simplicial cycles `Z_p(K)`, boundaries `B_p(K) ≤ Z_p(K)`, oriented homology
groups `H_p(K) = Z_p(K) / B_p(K)` (both `ℕ`-graded and `ℤ`-graded), homologous chains, the
canonical chain-complex isomorphism comparing `K.OrientedHomology p` with
`K.SimplicialHomology ℤ p` when the vertex type carries a linear order (showing independence of the
linear order), the augmentation `H_0` star theorem, and concrete witnesses on `Fin 3`.

## Main declarations

* `AbstractSimplicialComplex.orientedCycles`, `AbstractSimplicialComplex.orientedBoundaries`,
  `AbstractSimplicialComplex.orientedBoundaries_le_orientedCycles`,
  `AbstractSimplicialComplex.OrientedHomology`,
  `AbstractSimplicialComplex.orientedHomologyClass`,
  `AbstractSimplicialComplex.OrientedHomology.lift`,
  `AbstractSimplicialComplex.orientedHomologyEquivCyclesOfIsEmpty`: `ℕ`-graded oriented cycles,
  boundaries, and homology groups with quotient API.
* `AbstractSimplicialComplex.orientedCyclesInt`,
  `AbstractSimplicialComplex.orientedBoundariesInt`,
  `AbstractSimplicialComplex.orientedBoundariesInt_le_orientedCyclesInt`,
  `AbstractSimplicialComplex.OrientedHomologyInt`,
  `AbstractSimplicialComplex.orientedHomologyIntEquivNat`,
  `AbstractSimplicialComplex.subsingleton_orientedHomologyInt_of_neg`: `ℤ`-graded oriented homology
  vanishing in negative degrees and matching `K.OrientedHomology n` in non-negative degrees.
* `AbstractSimplicialComplex.OrientedChain.IsHomologous`,
  `AbstractSimplicialComplex.OrientedChain.IsHomologousToZero`,
  `AbstractSimplicialComplex.OrientedChain.isEquivalence_isHomologous`,
  `AbstractSimplicialComplex.orientedHomologyClass_eq_iff_isHomologous`: homologous chains and
  equality of homology classes.
* `AbstractSimplicialComplex.canonicalOrdering`,
  `AbstractSimplicialComplex.canonicalOrientationChoice`,
  `AbstractSimplicialComplex.orientedChainEquivOrdered`,
  `AbstractSimplicialComplex.orientedChainLinearEquivOrdered`,
  `AbstractSimplicialComplex.orientedChainEquivOrdered_comp_orientedBoundary`,
  `AbstractSimplicialComplex.orientedCyclesEquivOrdered`,
  `AbstractSimplicialComplex.orientedBoundariesEquivOrdered`,
  `AbstractSimplicialComplex.orientedHomologyEquivOrdered`,
  `AbstractSimplicialComplex.simplicialHomologyEquivOfLinearOrder`: canonical comparison with
  ordered simplicial homology and independence of linear vertex order.
* `AbstractSimplicialComplex.orientedAugmentation`,
  `AbstractSimplicialComplex.orientedAugmentation_comp_orientedBoundary`,
  `AbstractSimplicialComplex.orientedHomologyZeroEquivIntOfStar`: augmentation and `H_0 ≃+ ℤ` for
  star-connected complexes.
* `AbstractSimplicialComplex.orientedHomologyStandardSuccSimplexBoundaryOneOne`,
  `AbstractSimplicialComplex.orientedHomologyStandardSuccSimplexBoundaryOneZero`,
  `AbstractSimplicialComplex.subsingleton_orientedHomology_standardSuccSimplexBoundary_one_ge_two`,
  `AbstractSimplicialComplex.subsingleton_orientedHomology_top_fin_three_one`,
  `AbstractSimplicialComplex.orientedHomologyTopFinThreeZero`,
  `AbstractSimplicialComplex.isHomologous_top_fin_three_two_edges`: concrete hollow-triangle and
  filled-triangle witnesses on `Fin 3`.
-/

@[expose] public section

namespace AbstractSimplicialComplex

universe u v

/-! ### 1. Oriented cycles, boundaries, and homology groups (`ℕ`-graded) -/

section HomologyGroup

variable {ι : Type u}

/-- The additive subgroup of oriented `p`-cycles of `K`: all `0`-chains in degree `0` and
`ker (orientedBoundary K q)` in degree `p = q + 1`. -/
noncomputable def orientedCycles (K : AbstractSimplicialComplex ι) :
    (p : ℕ) → AddSubgroup (K.OrientedChain p)
  | 0 => ⊤
  | q + 1 => (orientedBoundary K q).ker

/-- Definitional characterization of `orientedCycles`. -/
theorem orientedCycles_def (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.orientedCycles p = match p with
      | 0 => ⊤
      | q + 1 => (orientedBoundary K q).ker := rfl

/-- In degree `0`, every oriented chain is a `0`-cycle. -/
@[simp, grind =]
theorem orientedCycles_zero (K : AbstractSimplicialComplex ι) :
    K.orientedCycles 0 = ⊤ := rfl

/-- In degree `q + 1`, `orientedCycles` is the kernel of `orientedBoundary K q`. -/
@[simp, grind =]
theorem orientedCycles_succ (K : AbstractSimplicialComplex ι) (q : ℕ) :
    K.orientedCycles (q + 1) = (orientedBoundary K q).ker := rfl

/-- Every `0`-chain belongs to `K.orientedCycles 0`. -/
theorem mem_orientedCycles_zero (K : AbstractSimplicialComplex ι) (c : K.OrientedChain 0) :
    c ∈ K.orientedCycles 0 := trivial

/-- An oriented `(q + 1)`-chain is a `(q + 1)`-cycle if and only if its boundary vanishes. -/
@[grind =]
theorem mem_orientedCycles_succ_iff (K : AbstractSimplicialComplex ι) {q : ℕ}
    (c : K.OrientedChain (q + 1)) :
    c ∈ K.orientedCycles (q + 1) ↔ orientedBoundary K q c = 0 := Iff.rfl

/-- The additive subgroup of oriented `p`-boundaries of `K`, defined as the range of
`orientedBoundary K p : K.OrientedChain (p + 1) →+ K.OrientedChain p`. -/
noncomputable def orientedBoundaries (K : AbstractSimplicialComplex ι) (p : ℕ) :
    AddSubgroup (K.OrientedChain p) :=
  (orientedBoundary K p).range

/-- Definitional equation for `orientedBoundaries`. -/
theorem orientedBoundaries_def (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.orientedBoundaries p = (orientedBoundary K p).range := rfl

/-- An oriented `p`-chain is a `p`-boundary if and only if it lies in the image of
`orientedBoundary K p`. -/
@[simp, grind =]
theorem mem_orientedBoundaries_iff (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.OrientedChain p) :
    c ∈ K.orientedBoundaries p ↔ ∃ d : K.OrientedChain (p + 1), orientedBoundary K p d = c :=
  Iff.rfl

/-- Every oriented `p`-boundary is an oriented `p`-cycle: `B_p(K) ≤ Z_p(K)`. -/
theorem orientedBoundaries_le_orientedCycles (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.orientedBoundaries p ≤ K.orientedCycles p := by
  cases p with
  | zero => exact le_top
  | succ q =>
    rw [orientedBoundaries_def, orientedCycles_succ, AddMonoidHom.range_le_ker_iff]
    exact orientedBoundary_comp_orientedBoundary K q

/-- The `p`-th oriented simplicial homology group `H_p(K) = Z_p(K) / B_p(K)` of an abstract
simplicial complex `K`. -/
def OrientedHomology (K : AbstractSimplicialComplex ι) (p : ℕ) : Type u :=
  K.orientedCycles p ⧸ (K.orientedBoundaries p).addSubgroupOf (K.orientedCycles p)

noncomputable instance instAddCommGroupOrientedHomology (K : AbstractSimplicialComplex ι) (p : ℕ) :
    AddCommGroup (K.OrientedHomology p) :=
  inferInstanceAs (AddCommGroup
    (K.orientedCycles p ⧸ (K.orientedBoundaries p).addSubgroupOf (K.orientedCycles p)))

noncomputable instance instModuleIntOrientedHomology (K : AbstractSimplicialComplex ι) (p : ℕ) :
    Module ℤ (K.OrientedHomology p) :=
  AddCommGroup.toIntModule _

/-- The canonical quotient homomorphism `Z_p(K) →+ H_p(K)`. -/
noncomputable def orientedHomologyClassHom (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.orientedCycles p →+ K.OrientedHomology p :=
  QuotientAddGroup.mk' ((K.orientedBoundaries p).addSubgroupOf (K.orientedCycles p))

/-- The homology class `[z] ∈ H_p(K)` represented by an oriented `p`-cycle `z ∈ Z_p(K)`. -/
noncomputable def orientedHomologyClass {K : AbstractSimplicialComplex ι} {p : ℕ}
    (z : K.orientedCycles p) : K.OrientedHomology p :=
  QuotientAddGroup.mk' ((K.orientedBoundaries p).addSubgroupOf (K.orientedCycles p)) z

/-- Applying `orientedHomologyClassHom` yields `orientedHomologyClass`. -/
@[simp]
theorem orientedHomologyClassHom_apply (K : AbstractSimplicialComplex ι) (p : ℕ)
    (z : K.orientedCycles p) :
    orientedHomologyClassHom K p z = orientedHomologyClass z := rfl

/-- Every homology class in `K.OrientedHomology p` is represented by some cycle. -/
theorem orientedHomologyClass_surjective (K : AbstractSimplicialComplex ι) (p : ℕ) :
    Function.Surjective (orientedHomologyClass (K := K) (p := p)) :=
  QuotientAddGroup.mk_surjective

/-- Induction principle for `K.OrientedHomology p` via cycle representatives. -/
theorem orientedHomology_ind {K : AbstractSimplicialComplex ι} {p : ℕ}
    {motive : K.OrientedHomology p → Prop} (h : ∀ z, motive (orientedHomologyClass z))
    (x : K.OrientedHomology p) : motive x :=
  QuotientAddGroup.induction_on x h

/-- The homology class of the zero cycle is `0`. -/
@[simp]
theorem orientedHomologyClass_zero (K : AbstractSimplicialComplex ι) (p : ℕ) :
    orientedHomologyClass (0 : K.orientedCycles p) = 0 :=
  (orientedHomologyClassHom K p).map_zero

/-- Homology classes add via cycle addition. -/
@[simp]
theorem orientedHomologyClass_add {K : AbstractSimplicialComplex ι} {p : ℕ}
    (z₁ z₂ : K.orientedCycles p) :
    orientedHomologyClass (z₁ + z₂) = orientedHomologyClass z₁ + orientedHomologyClass z₂ :=
  (orientedHomologyClassHom K p).map_add z₁ z₂

/-- Homology classes negate via cycle negation. -/
@[simp]
theorem orientedHomologyClass_neg {K : AbstractSimplicialComplex ι} {p : ℕ}
    (z : K.orientedCycles p) :
    orientedHomologyClass (-z) = -orientedHomologyClass z :=
  (orientedHomologyClassHom K p).map_neg z

/-- Homology classes subtract via cycle subtraction. -/
@[simp]
theorem orientedHomologyClass_sub {K : AbstractSimplicialComplex ι} {p : ℕ}
    (z₁ z₂ : K.orientedCycles p) :
    orientedHomologyClass (z₁ - z₂) = orientedHomologyClass z₁ - orientedHomologyClass z₂ :=
  (orientedHomologyClassHom K p).map_sub z₁ z₂

/-- Homology classes respect integer scalar multiplication. -/
@[simp]
theorem orientedHomologyClass_zsmul {K : AbstractSimplicialComplex ι} {p : ℕ}
    (n : ℤ) (z : K.orientedCycles p) :
    orientedHomologyClass (n • z) = n • orientedHomologyClass z :=
  map_zsmul (orientedHomologyClassHom K p) n z

/-- A cycle represents `0` in `H_p(K)` if and only if its underlying chain is a `p`-boundary. -/
@[simp, grind =]
theorem orientedHomologyClass_eq_zero_iff {K : AbstractSimplicialComplex ι} {p : ℕ}
    (z : K.orientedCycles p) :
    orientedHomologyClass z = 0 ↔ z.val ∈ K.orientedBoundaries p := by
  change (QuotientAddGroup.mk z :
      K.orientedCycles p ⧸ (K.orientedBoundaries p).addSubgroupOf (K.orientedCycles p)) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

/-- Two cycles represent the same homology class if and only if their difference is a boundary. -/
@[grind =]
theorem orientedHomologyClass_eq_iff {K : AbstractSimplicialComplex ι} {p : ℕ}
    (z₁ z₂ : K.orientedCycles p) :
    orientedHomologyClass z₁ = orientedHomologyClass z₂ ↔
      z₁.val - z₂.val ∈ K.orientedBoundaries p := by
  rw [← sub_eq_zero, ← orientedHomologyClass_sub, orientedHomologyClass_eq_zero_iff]
  rfl

/-- Universal property of `K.OrientedHomology p`: any homomorphism `φ : K.orientedCycles p →+ G`
vanishing on `K.orientedBoundaries p` descends uniquely to `K.OrientedHomology p →+ G`. -/
noncomputable def OrientedHomology.lift {K : AbstractSimplicialComplex ι} {p : ℕ}
    {G : Type v} [AddCommGroup G] (φ : K.orientedCycles p →+ G)
    (hφ : ∀ z : K.orientedCycles p, z.val ∈ K.orientedBoundaries p → φ z = 0) :
    K.OrientedHomology p →+ G :=
  QuotientAddGroup.lift ((K.orientedBoundaries p).addSubgroupOf (K.orientedCycles p)) φ
    fun z hz ↦ hφ z hz

/-- Evaluating `OrientedHomology.lift` on a homology class recovers `φ z`. -/
@[simp]
theorem OrientedHomology.lift_class {K : AbstractSimplicialComplex ι} {p : ℕ}
    {G : Type v} [AddCommGroup G] (φ : K.orientedCycles p →+ G)
    (hφ : ∀ z : K.orientedCycles p, z.val ∈ K.orientedBoundaries p → φ z = 0)
    (z : K.orientedCycles p) :
    OrientedHomology.lift φ hφ (orientedHomologyClass z) = φ z := rfl

/-- If `K` has no `p`-cells, then `K.OrientedChain p` is trivial (`Subsingleton`). -/
theorem subsingleton_orientedChain_of_isEmpty (K : AbstractSimplicialComplex ι) (p : ℕ)
    [IsEmpty (K.RealizationCell p)] : Subsingleton (K.OrientedChain p) := by
  obtain ⟨ω⟩ := nonempty_orientationChoice K p
  exact (orientedChainEquivFinsupp ω).toEquiv.subsingleton

/-- If `K` has no `p`-cells, then `K.OrientedHomology p` is trivial (`Subsingleton`). -/
theorem subsingleton_orientedHomology_of_isEmpty (K : AbstractSimplicialComplex ι) (p : ℕ)
    [IsEmpty (K.RealizationCell p)] : Subsingleton (K.OrientedHomology p) := by
  have : Subsingleton (K.OrientedChain p) := subsingleton_orientedChain_of_isEmpty K p
  exact ⟨fun x y ↦ by
    induction x using orientedHomology_ind with
    | h zx =>
      induction y using orientedHomology_ind with
      | h zy => exact congrArg orientedHomologyClass (Subtype.ext
          (Subsingleton.elim zx.val zy.val))⟩

/-- If `K` has no `(p + 1)`-cells, then `K.orientedBoundaries p = ⊥`. -/
theorem orientedBoundaries_eq_bot_of_isEmpty (K : AbstractSimplicialComplex ι) (p : ℕ)
    [IsEmpty (K.RealizationCell (p + 1))] : K.orientedBoundaries p = ⊥ := by
  have : Subsingleton (K.OrientedChain (p + 1)) := subsingleton_orientedChain_of_isEmpty K (p + 1)
  rw [eq_bot_iff]
  rintro x ⟨d, rfl⟩
  rw [Subsingleton.elim d 0, map_zero]
  rfl

/-- If `K` has no `(p + 1)`-cells, then `K.OrientedHomology p ≃+ K.orientedCycles p`. -/
noncomputable def orientedHomologyEquivCyclesOfIsEmpty (K : AbstractSimplicialComplex ι) (p : ℕ)
    [IsEmpty (K.RealizationCell (p + 1))] :
    K.OrientedHomology p ≃+ K.orientedCycles p :=
  let φ : K.OrientedHomology p →+ K.orientedCycles p :=
    OrientedHomology.lift (AddMonoidHom.id _) fun z hz ↦ by
      rw [orientedBoundaries_eq_bot_of_isEmpty K p, AddSubgroup.mem_bot] at hz
      exact Subtype.ext hz
  { toFun := φ
    invFun := orientedHomologyClass
    left_inv := fun x ↦ by
      induction x using orientedHomology_ind with
      | h z => rfl
    right_inv := fun z ↦ rfl
    map_add' := φ.map_add }

/-- Evaluating `orientedHomologyEquivCyclesOfIsEmpty` on a homology class recovers its cycle. -/
@[simp]
theorem orientedHomologyEquivCyclesOfIsEmpty_class (K : AbstractSimplicialComplex ι) (p : ℕ)
    [IsEmpty (K.RealizationCell (p + 1))] (z : K.orientedCycles p) :
    orientedHomologyEquivCyclesOfIsEmpty K p (orientedHomologyClass z) = z := rfl

/-- Evaluating the inverse of `orientedHomologyEquivCyclesOfIsEmpty` on a cycle yields its
homology class. -/
@[simp]
theorem orientedHomologyEquivCyclesOfIsEmpty_symm_apply (K : AbstractSimplicialComplex ι) (p : ℕ)
    [IsEmpty (K.RealizationCell (p + 1))] (z : K.orientedCycles p) :
    (orientedHomologyEquivCyclesOfIsEmpty K p).symm z = orientedHomologyClass z := rfl

/-- If every `p`-cycle is a `p`-boundary (`B_p(K) = Z_p(K)`), then `K.OrientedHomology p` is
trivial (`Subsingleton`). -/
theorem subsingleton_orientedHomology_of_boundaries_eq_cycles {K : AbstractSimplicialComplex ι}
    {p : ℕ} (h : K.orientedBoundaries p = K.orientedCycles p) :
    Subsingleton (K.OrientedHomology p) :=
  ⟨fun x y ↦ by
    induction x using orientedHomology_ind with
    | h zx =>
      induction y using orientedHomology_ind with
      | h zy =>
        rw [orientedHomologyClass_eq_iff, h]
        exact (K.orientedCycles p).sub_mem zx.property zy.property⟩

end HomologyGroup

/-! ### 2. `ℤ`-graded homology and homologous chains -/

section GradedAndHomologous

variable {ι : Type u}

/-- The additive subgroup of `ℤ`-graded oriented `p`-cycles
`Z_p(K) = ker (orientedBoundaryInt K p)`. -/
noncomputable def orientedCyclesInt (K : AbstractSimplicialComplex ι) (p : ℤ) :
    AddSubgroup (K.OrientedChainInt p) :=
  (orientedBoundaryInt K p).ker

/-- Definitional equation for `orientedCyclesInt`. -/
theorem orientedCyclesInt_def (K : AbstractSimplicialComplex ι) (p : ℤ) :
    K.orientedCyclesInt p = (orientedBoundaryInt K p).ker := rfl

/-- A `ℤ`-graded oriented chain is a cycle if and only if its boundary vanishes. -/
@[simp]
theorem mem_orientedCyclesInt_iff (K : AbstractSimplicialComplex ι) {p : ℤ}
    (c : K.OrientedChainInt p) :
    c ∈ K.orientedCyclesInt p ↔ orientedBoundaryInt K p c = 0 := Iff.rfl

/-- For `p ≤ 0`, every chain in `K.OrientedChainInt p` is a cycle (`Z_p(K) = ⊤`). -/
theorem orientedCyclesInt_eq_top_of_nonpos (K : AbstractSimplicialComplex ι) {p : ℤ}
    (hp : p ≤ 0) : K.orientedCyclesInt p = ⊤ := by
  rw [orientedCyclesInt_def, orientedBoundaryInt_eq_zero_of_nonpos K hp]
  ext c
  simp

private lemma orientedBoundaryInt_orientedChainIntCast (K : AbstractSimplicialComplex ι)
    {p q : ℤ} (h : p = q) (x : K.OrientedChainInt p) :
    orientedBoundaryInt K q (orientedChainIntCast K h x) =
      orientedChainIntCast K (by rw [h]) (orientedBoundaryInt K p x) := by
  subst h
  rfl

/-- The additive subgroup of `ℤ`-graded oriented `p`-boundaries `B_p(K) = im (∂_{p+1})`. -/
noncomputable def orientedBoundariesInt (K : AbstractSimplicialComplex ι) (p : ℤ) :
    AddSubgroup (K.OrientedChainInt p) :=
  ((orientedChainIntCast K (by omega : p + 1 - 1 = p)).toAddMonoidHom.comp
    (orientedBoundaryInt K (p + 1))).range

/-- Definitional equation for `orientedBoundariesInt`. -/
theorem orientedBoundariesInt_def (K : AbstractSimplicialComplex ι) (p : ℤ) :
    K.orientedBoundariesInt p =
      ((orientedChainIntCast K (by omega : p + 1 - 1 = p)).toAddMonoidHom.comp
        (orientedBoundaryInt K (p + 1))).range := rfl

/-- Every `ℤ`-graded `p`-boundary is a `p`-cycle. -/
theorem orientedBoundariesInt_le_orientedCyclesInt (K : AbstractSimplicialComplex ι) (p : ℤ) :
    K.orientedBoundariesInt p ≤ K.orientedCyclesInt p := by
  rintro x ⟨d, rfl⟩
  rw [mem_orientedCyclesInt_iff]
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [orientedBoundaryInt_orientedChainIntCast K (by omega : p + 1 - 1 = p),
    orientedBoundaryInt_orientedBoundaryInt K (p + 1) d, map_zero]

/-- The `ℤ`-graded `p`-th oriented homology group `H_p(K) = Z_p(K) / B_p(K)`. -/
def OrientedHomologyInt (K : AbstractSimplicialComplex ι) (p : ℤ) : Type u :=
  K.orientedCyclesInt p ⧸ (K.orientedBoundariesInt p).addSubgroupOf (K.orientedCyclesInt p)

noncomputable instance instAddCommGroupOrientedHomologyInt (K : AbstractSimplicialComplex ι)
    (p : ℤ) :
    AddCommGroup (K.OrientedHomologyInt p) :=
  inferInstanceAs (AddCommGroup
    (K.orientedCyclesInt p ⧸ (K.orientedBoundariesInt p).addSubgroupOf (K.orientedCyclesInt p)))

noncomputable instance instModuleIntOrientedHomologyInt (K : AbstractSimplicialComplex ι) (p : ℤ) :
    Module ℤ (K.OrientedHomologyInt p) :=
  AddCommGroup.toIntModule _

/-- A degree-`n` (`n : ℕ`) chain in `K.OrientedChainInt n` is a `ℤ`-graded cycle if and only if
its `ℕ`-graded image lies in `K.orientedCycles n`. -/
theorem mem_orientedCyclesInt_ofNat_iff (K : AbstractSimplicialComplex ι) (n : ℕ)
    (c : K.OrientedChainInt n) :
    c ∈ K.orientedCyclesInt n ↔ K.orientedChainIntEquivNat n c ∈ K.orientedCycles n := by
  cases n with
  | zero =>
    have h0 : ((0 : ℕ) : ℤ) ≤ 0 := le_refl 0
    rw [orientedCyclesInt_eq_top_of_nonpos K h0, orientedCycles_zero]
    simp
  | succ q =>
    rw [mem_orientedCyclesInt_iff, mem_orientedCycles_succ_iff]
    constructor
    · intro h
      have h' := orientedChainIntEquivNat_orientedBoundaryInt K
        (p := ((q + 1 : ℕ) : ℤ)) (q := q) rfl (by omega) c
      rw [h, map_zero, map_zero] at h'
      exact h'.symm
    · intro h
      have hp : ((q + 1 : ℕ) : ℤ) - 1 = (q : ℤ) := by omega
      have h' := orientedChainIntEquivNat_orientedBoundaryInt K
        (p := ((q + 1 : ℕ) : ℤ)) (q := q) rfl hp c
      rw [orientedChainIntCast_rfl] at h'
      change orientedBoundary K q (K.orientedChainIntEquivNat (q + 1) c) = 0 at h
      rw [h] at h'
      exact (orientedChainIntCast K hp).injective
        ((K.orientedChainIntEquivNat q).injective
          (by rw [h', map_zero, map_zero]))

/-- A degree-`n` (`n : ℕ`) chain in `K.OrientedChainInt n` is a `ℤ`-graded boundary if and only if
its `ℕ`-graded image lies in `K.orientedBoundaries n`. -/
theorem mem_orientedBoundariesInt_ofNat_iff (K : AbstractSimplicialComplex ι) (n : ℕ)
    (c : K.OrientedChainInt n) :
    c ∈ K.orientedBoundariesInt n ↔ K.orientedChainIntEquivNat n c ∈ K.orientedBoundaries n := by
  rw [orientedBoundariesInt_def, mem_orientedBoundaries_iff]
  simp only [AddMonoidHom.mem_range, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨K.orientedChainIntEquivNat (n + 1)
      (orientedChainIntCast K (by omega : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ)) d), ?_⟩
    have hbd := orientedChainIntEquivNat_orientedBoundaryInt K
      (p := (n : ℤ) + 1) (q := n) (by omega) (by omega) d
    rw [← hbd, hd]
  · rintro ⟨d, hd⟩
    refine ⟨orientedChainIntCast K (by omega : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1)
      ((K.orientedChainIntEquivNat (n + 1)).symm d), ?_⟩
    apply (K.orientedChainIntEquivNat n).injective
    have hbd := orientedChainIntEquivNat_orientedBoundaryInt K
      (p := (n : ℤ) + 1) (q := n) (by omega) (by omega)
      (orientedChainIntCast K (by omega : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1)
        ((K.orientedChainIntEquivNat (n + 1)).symm d))
    rw [orientedChainIntCast_trans, orientedChainIntCast_rfl,
      (K.orientedChainIntEquivNat (n + 1)).apply_symm_apply, hd] at hbd
    exact hbd

/-- Canonical additive isomorphism identifying `K.OrientedHomologyInt n` (`n : ℕ`) with
`K.OrientedHomology n`. -/
noncomputable def orientedHomologyIntEquivNat (K : AbstractSimplicialComplex ι) (n : ℕ) :
    K.OrientedHomologyInt n ≃+ K.OrientedHomology n :=
  let eZ : K.orientedCyclesInt n ≃+ K.orientedCycles n :=
    { toFun := fun z ↦ ⟨K.orientedChainIntEquivNat n z.val,
        (mem_orientedCyclesInt_ofNat_iff K n z.val).mp z.property⟩
      invFun := fun z ↦ ⟨(K.orientedChainIntEquivNat n).symm z.val,
        (mem_orientedCyclesInt_ofNat_iff K n _).mpr
          (by rw [(K.orientedChainIntEquivNat n).apply_symm_apply]; exact z.property)⟩
      left_inv := fun z ↦ Subtype.ext ((K.orientedChainIntEquivNat n).symm_apply_apply z.val)
      right_inv := fun z ↦ Subtype.ext ((K.orientedChainIntEquivNat n).apply_symm_apply z.val)
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add (K.orientedChainIntEquivNat n) z₁.val z₂.val) }
  QuotientAddGroup.congr
    ((K.orientedBoundariesInt n).addSubgroupOf (K.orientedCyclesInt n))
    ((K.orientedBoundaries n).addSubgroupOf (K.orientedCycles n))
    eZ
    (by
      ext z
      simp only [AddSubgroup.mem_map, AddSubgroup.mem_addSubgroupOf, Subtype.exists]
      constructor
      · rintro ⟨x, hxZ, hxB, rfl⟩
        exact (mem_orientedBoundariesInt_ofNat_iff K n x).mp hxB
      · intro hz
        refine ⟨(K.orientedChainIntEquivNat n).symm z.val,
          (mem_orientedCyclesInt_ofNat_iff K n _).mpr
            (by rw [(K.orientedChainIntEquivNat n).apply_symm_apply]; exact z.property),
          (mem_orientedBoundariesInt_ofNat_iff K n _).mpr
            (by rw [(K.orientedChainIntEquivNat n).apply_symm_apply]; exact hz), ?_⟩
        exact Subtype.ext ((K.orientedChainIntEquivNat n).apply_symm_apply z.val))

/-- In negative degrees `p < 0`, `K.OrientedHomologyInt p` is trivial (`Subsingleton`). -/
theorem subsingleton_orientedHomologyInt_of_neg {K : AbstractSimplicialComplex ι} {p : ℤ}
    (hp : p < 0) : Subsingleton (K.OrientedHomologyInt p) := by
  have : Subsingleton (K.OrientedChainInt p) := subsingleton_orientedChainInt_of_neg hp
  exact ⟨fun x y ↦ by
    induction x using QuotientAddGroup.induction_on with
    | _ zx =>
      induction y using QuotientAddGroup.induction_on with
      | _ zy =>
        exact congrArg QuotientAddGroup.mk (Subtype.ext (Subsingleton.elim zx.val zy.val))⟩

namespace OrientedChain

/-- Two oriented `p`-chains `c₁, c₂` are homologous if `c₁ - c₂` is a `p`-boundary. -/
def IsHomologous {K : AbstractSimplicialComplex ι} {p : ℕ} (c₁ c₂ : K.OrientedChain p) : Prop :=
  c₁ - c₂ ∈ K.orientedBoundaries p

/-- Definitional characterization of `OrientedChain.IsHomologous`. -/
theorem isHomologous_def {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c₁ c₂ : K.OrientedChain p) :
    c₁.IsHomologous c₂ = (c₁ - c₂ ∈ K.orientedBoundaries p) := rfl

/-- Characterization of `OrientedChain.IsHomologous`. -/
@[simp, grind =]
theorem isHomologous_iff {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c₁ c₂ : K.OrientedChain p) :
    c₁.IsHomologous c₂ ↔ ∃ d : K.OrientedChain (p + 1), orientedBoundary K p d = c₁ - c₂ :=
  Iff.rfl

/-- An oriented `p`-chain `c` is homologous to zero if `c` is a `p`-boundary. -/
def IsHomologousToZero {K : AbstractSimplicialComplex ι} {p : ℕ} (c : K.OrientedChain p) : Prop :=
  c ∈ K.orientedBoundaries p

/-- Definitional characterization of `OrientedChain.IsHomologousToZero`. -/
theorem isHomologousToZero_def {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.OrientedChain p) :
    c.IsHomologousToZero = (c ∈ K.orientedBoundaries p) := rfl

/-- Characterization of `OrientedChain.IsHomologousToZero`. -/
@[simp, grind =]
theorem isHomologousToZero_iff {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.OrientedChain p) :
    c.IsHomologousToZero ↔ ∃ d : K.OrientedChain (p + 1), orientedBoundary K p d = c :=
  Iff.rfl

/-- `c` is homologous to `0` if and only if `c` is homologous to zero. -/
theorem isHomologous_zero_right {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.OrientedChain p) : c.IsHomologous 0 ↔ c.IsHomologousToZero := by
  rw [isHomologous_def, sub_zero, isHomologousToZero_def]

/-- Reflexivity of `OrientedChain.IsHomologous`. -/
@[refl]
theorem isHomologous_refl {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.OrientedChain p) : c.IsHomologous c := by
  rw [isHomologous_def, sub_self]
  exact (K.orientedBoundaries p).zero_mem

/-- Symmetry of `OrientedChain.IsHomologous`. -/
@[symm]
theorem isHomologous_symm {K : AbstractSimplicialComplex ι} {p : ℕ}
    {c₁ c₂ : K.OrientedChain p} (h : c₁.IsHomologous c₂) : c₂.IsHomologous c₁ := by
  rw [isHomologous_def] at h ⊢
  rw [← neg_sub]
  exact (K.orientedBoundaries p).neg_mem h

/-- Transitivity of `OrientedChain.IsHomologous`. -/
theorem isHomologous_trans {K : AbstractSimplicialComplex ι} {p : ℕ}
    {c₁ c₂ c₃ : K.OrientedChain p} (h₁₂ : c₁.IsHomologous c₂) (h₂₃ : c₂.IsHomologous c₃) :
    c₁.IsHomologous c₃ := by
  rw [isHomologous_def] at h₁₂ h₂₃ ⊢
  have hsum : (c₁ - c₂) + (c₂ - c₃) = c₁ - c₃ := by abel
  rw [← hsum]
  exact (K.orientedBoundaries p).add_mem h₁₂ h₂₃

/-- Being homologous is an equivalence relation on `K.OrientedChain p`. -/
theorem isEquivalence_isHomologous (K : AbstractSimplicialComplex ι) (p : ℕ) :
    Equivalence (OrientedChain.IsHomologous (K := K) (p := p)) :=
  ⟨isHomologous_refl, fun h ↦ isHomologous_symm h, fun h₁ h₂ ↦ isHomologous_trans h₁ h₂⟩

end OrientedChain

/-- Two oriented `p`-cycles represent the same homology class in `K.OrientedHomology p` if and
only if they are homologous. -/
theorem orientedHomologyClass_eq_iff_isHomologous {K : AbstractSimplicialComplex ι} {p : ℕ}
    (z₁ z₂ : K.orientedCycles p) :
    orientedHomologyClass z₁ = orientedHomologyClass z₂ ↔ z₁.val.IsHomologous z₂.val :=
  orientedHomologyClass_eq_iff z₁ z₂

/-- An oriented `p`-cycle represents `0` in `K.OrientedHomology p` if and only if it is
homologous to zero. -/
theorem orientedHomologyClass_eq_zero_iff_isHomologousToZero {K : AbstractSimplicialComplex ι}
    {p : ℕ} (z : K.orientedCycles p) :
    orientedHomologyClass z = 0 ↔ z.val.IsHomologousToZero :=
  orientedHomologyClass_eq_zero_iff z

end GradedAndHomologous

/-! ### 3. Canonical comparison with ordered simplicial homology -/

section OrderedComparison

private lemma ofOrdering_eq_ofMap {ι : Type u} (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (o : SimplexOrdering c.val.val p)
    (g : Fin (p + 1) ↪ ι) (hmem : Finset.univ.map g ∈ K)
    (hg : ∀ j, g j = (o j : ι)) :
    OrientedSimplex.ofOrdering K c o = OrientedSimplex.ofMap K g hmem := by
  have hset : c.val.val = Finset.univ.map g := by
    ext x
    rw [Finset.mem_map]
    exact ⟨fun hx ↦ ⟨o.symm ⟨x, hx⟩, Finset.mem_univ _,
      (hg _).trans (congrArg Subtype.val (o.apply_symm_apply ⟨x, hx⟩))⟩,
      fun ⟨j, _, hj⟩ ↦ ((hg j).symm.trans hj) ▸ (o j).property⟩
  obtain ⟨⟨s, hs⟩, hc⟩ := c
  dsimp only at hset
  subst hset
  rw [OrientedSimplex.ofMap_def, OrientedSimplex.ofOrdering_eq_ofOrdering_iff,
    SimplexOrdering.equiv_def]
  have hperm : SimplexOrdering.permBetween o (SimplexOrdering.ofEmbedding g) = 1 := by
    refine Equiv.ext fun j ↦ ?_
    simp only [SimplexOrdering.permBetween_apply, Equiv.Perm.coe_one, id_eq]
    rw [o.symm_apply_eq]
    exact Subtype.ext (hg j)
  rw [hperm]
  exact Subgroup.one_mem _

variable {ι : Type u} [LinearOrder ι]

/-- The canonical vertex ordering of a `p`-cell induced by a linear order on `ι`, given by
`RealizationCell.vertexEmbedding`. -/
noncomputable def canonicalOrdering {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.RealizationCell p) : SimplexOrdering c.val.val p :=
  Equiv.ofBijective (fun i ↦ ⟨c.vertexEmbedding i, c.vertexEmbedding_mem i⟩)
    ⟨fun _ _ h ↦ c.vertexEmbedding.injective (congrArg Subtype.val h),
     fun ⟨x, hx⟩ ↦ by
       have hx' : x ∈ Finset.univ.image c.vertexEmbedding := by
         rwa [RealizationCell.image_vertexEmbedding]
       obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
       exact ⟨i, rfl⟩⟩

/-- Evaluating `canonicalOrdering c` at `i` yields `c.vertexEmbedding i`. -/
@[simp]
theorem canonicalOrdering_apply_val {K : AbstractSimplicialComplex ι} {p : ℕ}
    (c : K.RealizationCell p) (i : Fin (p + 1)) :
    (canonicalOrdering c i : ι) = c.vertexEmbedding i := rfl

/-- Canonical orientation choice on `K` induced by a linear order on `ι`, orienting each cell via
its strictly increasing vertex enumeration `RealizationCell.vertexEmbedding`. -/
noncomputable def canonicalOrientationChoice (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.OrientationChoice p :=
  fun c ↦ SimplexOrientation.mk (canonicalOrdering c)

/-- Canonical `ℤ`-linear equivalence identifying `K.OrientedChain p` with
`TauCeti.OrderedSimplicialChain K ℤ p`. -/
noncomputable def orientedChainLinearEquivOrdered (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.OrientedChain p ≃ₗ[ℤ] TauCeti.OrderedSimplicialChain K ℤ p :=
  orientedChainEquivFinsupp (canonicalOrientationChoice K p)

/-- Canonical additive equivalence identifying `K.OrientedChain p` with
`TauCeti.OrderedSimplicialChain K ℤ p`. -/
noncomputable def orientedChainEquivOrdered (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.OrientedChain p ≃+ TauCeti.OrderedSimplicialChain K ℤ p :=
  (orientedChainLinearEquivOrdered K p).toAddEquiv

/-- Applying `orientedChainEquivOrdered` agrees with `orientedChainLinearEquivOrdered`. -/
theorem orientedChainEquivOrdered_apply (K : AbstractSimplicialComplex ι) (p : ℕ)
    (c : K.OrientedChain p) :
    orientedChainEquivOrdered K p c = orientedChainLinearEquivOrdered K p c := rfl

/-- Applying `orientedChainEquivOrdered.symm` agrees with `orientedChainLinearEquivOrdered.symm`. -/
theorem orientedChainEquivOrdered_symm_apply (K : AbstractSimplicialComplex ι) (p : ℕ)
    (f : TauCeti.OrderedSimplicialChain K ℤ p) :
    (orientedChainEquivOrdered K p).symm f = (orientedChainLinearEquivOrdered K p).symm f := rfl

/-- `orientedChainLinearEquivOrdered` maps the canonically oriented elementary chain of `c` to
`Finsupp.single c 1`. -/
@[simp]
theorem orientedChainLinearEquivOrdered_elementaryChain (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) :
    orientedChainLinearEquivOrdered K p
        (elementaryChain ((canonicalOrientationChoice K p).simplex c)) =
      Finsupp.single c 1 :=
  orientedChainEquivFinsupp_elementaryChain_simplex (canonicalOrientationChoice K p) c

/-- `(orientedChainLinearEquivOrdered K p).symm` maps `Finsupp.single c a` to
`a • elementaryChain ((canonicalOrientationChoice K p).simplex c)`. -/
@[simp]
theorem orientedChainLinearEquivOrdered_symm_single (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell p) (a : ℤ) :
    (orientedChainLinearEquivOrdered K p).symm (Finsupp.single c a) =
      a • elementaryChain ((canonicalOrientationChoice K p).simplex c) :=
  orientedChainEquivFinsupp_symm_single (canonicalOrientationChoice K p) c a

private lemma canonicalOrientationChoice_simplex_eq_ofMap (K : AbstractSimplicialComplex ι)
    {p : ℕ} (c : K.RealizationCell p) (hmem : Finset.univ.map c.vertexEmbedding ∈ K) :
    (canonicalOrientationChoice K p).simplex c =
      OrientedSimplex.ofMap K c.vertexEmbedding hmem :=
  ofOrdering_eq_ofMap K c (canonicalOrdering c) c.vertexEmbedding hmem
    fun _ ↦ rfl

private lemma faceDelete_canonical_eq (K : AbstractSimplicialComplex ι) {p : ℕ}
    (c : K.RealizationCell (p + 1)) (i : Fin (p + 2)) :
    OrientedSimplex.faceDelete K c (canonicalOrdering c) i =
      (canonicalOrientationChoice K p).simplex (c.face i) := by
  have hmem : Finset.univ.map (c.face i).vertexEmbedding ∈ K := by
    rw [Finset.map_eq_image, RealizationCell.image_vertexEmbedding]
    exact (c.face i).val.property
  rw [canonicalOrientationChoice_simplex_eq_ofMap K (c.face i) hmem,
    OrientedSimplex.faceDelete_def, OrientedSimplex.ofMap_eq_ofMap_iff]
  refine ⟨1, Subgroup.one_mem _, funext fun j ↦ ?_⟩
  simp only [Equiv.Perm.coe_one, Function.comp_id, OrientedSimplex.faceDeleteEmbedding_apply,
    canonicalOrdering_apply_val]
  have hv := congrFun (RealizationCell.vertexEmbedding_face c i) j
  exact hv.symm

/-- `orientedChainLinearEquivOrdered` intertwines `orientedBoundaryLinearMap K p` and
`TauCeti.OrderedSimplicialChain.boundary ℤ p`. -/
theorem orientedChainLinearEquivOrdered_comp_orientedBoundaryLinearMap
    (K : AbstractSimplicialComplex ι) (p : ℕ) :
    (orientedChainLinearEquivOrdered K p).toLinearMap.comp (orientedBoundaryLinearMap K p) =
      (TauCeti.OrderedSimplicialChain.boundary (K := K) ℤ p).comp
        (orientedChainLinearEquivOrdered K (p + 1)).toLinearMap := by
  refine (orientedChainBasis (canonicalOrientationChoice K (p + 1))).ext fun c ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    orientedChainBasis_apply, orientedBoundaryLinearMap_apply,
    orientedChainLinearEquivOrdered_elementaryChain,
    TauCeti.OrderedSimplicialChain.boundary_single]
  change orientedChainLinearEquivOrdered K p
      (orientedBoundary K p
        (elementaryChain (OrientedSimplex.ofOrdering K c (canonicalOrdering c)))) = _
  rw [orientedBoundary_elementaryChain_ofOrdering, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, faceDelete_canonical_eq, orientedChainLinearEquivOrdered_elementaryChain]

/-- `orientedChainEquivOrdered` intertwines `orientedBoundary K p` and
`TauCeti.OrderedSimplicialChain.boundary ℤ p`. -/
theorem orientedChainEquivOrdered_comp_orientedBoundary
    (K : AbstractSimplicialComplex ι) (p : ℕ) :
    (orientedChainEquivOrdered K p).toAddMonoidHom.comp (orientedBoundary K p) =
      (TauCeti.OrderedSimplicialChain.boundary (K := K) ℤ p).toAddMonoidHom.comp
        (orientedChainEquivOrdered K (p + 1)).toAddMonoidHom := by
  refine AddMonoidHom.ext fun c ↦ ?_
  exact LinearMap.congr_fun
    (orientedChainLinearEquivOrdered_comp_orientedBoundaryLinearMap K p) c

/-- Evaluation form of `orientedChainEquivOrdered_comp_orientedBoundary`. -/
@[simp]
theorem orientedChainEquivOrdered_orientedBoundary (K : AbstractSimplicialComplex ι) (p : ℕ)
    (c : K.OrientedChain (p + 1)) :
    orientedChainEquivOrdered K p (orientedBoundary K p c) =
      TauCeti.OrderedSimplicialChain.boundary (K := K) ℤ p
        (orientedChainEquivOrdered K (p + 1) c) :=
  DFunLike.congr_fun (orientedChainEquivOrdered_comp_orientedBoundary K p) c

/-- Evaluation form for `(orientedChainEquivOrdered K (p + 1)).symm`. -/
@[simp]
theorem orientedBoundary_orientedChainEquivOrdered_symm (K : AbstractSimplicialComplex ι) (p : ℕ)
    (f : TauCeti.OrderedSimplicialChain K ℤ (p + 1)) :
    orientedBoundary K p ((orientedChainEquivOrdered K (p + 1)).symm f) =
      (orientedChainEquivOrdered K p).symm
        (TauCeti.OrderedSimplicialChain.boundary (K := K) ℤ p f) := by
  apply (orientedChainEquivOrdered K p).injective
  rw [orientedChainEquivOrdered_orientedBoundary, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]

/-- A chain `c` is an oriented `p`-cycle if and only if its image under
`orientedChainEquivOrdered K p` lies in `ker (K.orderedOutBoundary ℤ p)`. -/
theorem mem_orientedCycles_iff_mem_ker_orderedOutBoundary (K : AbstractSimplicialComplex ι)
    (p : ℕ) (c : K.OrientedChain p) :
    c ∈ K.orientedCycles p ↔
      orientedChainEquivOrdered K p c ∈ LinearMap.ker (K.orderedOutBoundary ℤ p) := by
  cases p with
  | zero => simp [orderedOutBoundary_zero]
  | succ q =>
    rw [mem_orientedCycles_succ_iff, LinearMap.mem_ker, orderedOutBoundary_succ]
    change orientedBoundary K q c = 0 ↔
      TauCeti.OrderedSimplicialChain.boundary (K := K) ℤ q
        (orientedChainEquivOrdered K (q + 1) c) = 0
    rw [← orientedChainEquivOrdered_orientedBoundary,
      (orientedChainEquivOrdered K q).map_eq_zero_iff]

/-- A chain `c` is an oriented `p`-boundary if and only if its image under
`orientedChainEquivOrdered K p` lies in
`LinearMap.range (TauCeti.OrderedSimplicialChain.boundary ℤ p)`. -/
theorem mem_orientedBoundaries_iff_mem_range_orderedBoundary (K : AbstractSimplicialComplex ι)
    (p : ℕ) (c : K.OrientedChain p) :
    c ∈ K.orientedBoundaries p ↔
      orientedChainEquivOrdered K p c ∈
        LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℤ p) := by
  rw [mem_orientedBoundaries_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨orientedChainEquivOrdered K (p + 1) d,
      (orientedChainEquivOrdered_orientedBoundary K p d).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨(orientedChainEquivOrdered K (p + 1)).symm y, ?_⟩
    apply (orientedChainEquivOrdered K p).injective
    rw [orientedChainEquivOrdered_orientedBoundary, AddEquiv.apply_symm_apply, hy]

/-- Canonical additive isomorphism identifying `K.orientedCycles p` with
`LinearMap.ker (K.orderedOutBoundary ℤ p)`. -/
noncomputable def orientedCyclesEquivOrdered (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.orientedCycles p ≃+ LinearMap.ker (K.orderedOutBoundary ℤ p) where
  toFun z := ⟨orientedChainEquivOrdered K p z.val,
    (mem_orientedCycles_iff_mem_ker_orderedOutBoundary K p z.val).mp z.property⟩
  invFun w := ⟨(orientedChainEquivOrdered K p).symm w.val,
    (mem_orientedCycles_iff_mem_ker_orderedOutBoundary K p _).mpr
      (by rw [(orientedChainEquivOrdered K p).apply_symm_apply]; exact w.property)⟩
  left_inv z := Subtype.ext ((orientedChainEquivOrdered K p).symm_apply_apply z.val)
  right_inv w := Subtype.ext ((orientedChainEquivOrdered K p).apply_symm_apply w.val)
  map_add' z₁ z₂ := Subtype.ext (map_add (orientedChainEquivOrdered K p) z₁.val z₂.val)

/-- Canonical additive isomorphism identifying `K.orientedBoundaries p` with
`LinearMap.range (TauCeti.OrderedSimplicialChain.boundary ℤ p)`. -/
noncomputable def orientedBoundariesEquivOrdered (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.orientedBoundaries p ≃+
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) ℤ p) where
  toFun b := ⟨orientedChainEquivOrdered K p b.val,
    (mem_orientedBoundaries_iff_mem_range_orderedBoundary K p b.val).mp b.property⟩
  invFun w := ⟨(orientedChainEquivOrdered K p).symm w.val,
    (mem_orientedBoundaries_iff_mem_range_orderedBoundary K p _).mpr
      (by rw [(orientedChainEquivOrdered K p).apply_symm_apply]; exact w.property)⟩
  left_inv b := Subtype.ext ((orientedChainEquivOrdered K p).symm_apply_apply b.val)
  right_inv w := Subtype.ext ((orientedChainEquivOrdered K p).apply_symm_apply w.val)
  map_add' b₁ b₂ := Subtype.ext (map_add (orientedChainEquivOrdered K p) b₁.val b₂.val)

/-- Canonical additive isomorphism identifying order-free oriented homology `K.OrientedHomology p`
with ordered simplicial homology `K.SimplicialHomology ℤ p`. -/
noncomputable def orientedHomologyEquivOrdered (K : AbstractSimplicialComplex ι) (p : ℕ) :
    K.OrientedHomology p ≃+ K.SimplicialHomology ℤ p where
  toFun :=
    OrientedHomology.lift
      ((Submodule.mkQ _).toAddMonoidHom.comp
        (orientedCyclesEquivOrdered K p).toAddMonoidHom)
      fun z hz ↦ by
        simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_comap, Submodule.coe_subtype]
        exact (mem_orientedBoundaries_iff_mem_range_orderedBoundary K p z.val).mp hz
  invFun :=
    (Submodule.liftQ _
      ((orientedHomologyClassHom K p).comp
        (orientedCyclesEquivOrdered K p).symm.toAddMonoidHom).toIntLinearMap
      fun w hw ↦ by
        rw [LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.comp_apply,
          AddEquiv.coe_toAddMonoidHom, orientedHomologyClassHom_apply,
          orientedHomologyClass_eq_zero_iff]
        rw [Submodule.mem_comap, Submodule.coe_subtype] at hw
        refine (mem_orientedBoundaries_iff_mem_range_orderedBoundary K p _).mpr ?_
        change (orientedChainEquivOrdered K p) ((orientedChainEquivOrdered K p).symm w.val) ∈ _
        rw [(orientedChainEquivOrdered K p).apply_symm_apply]
        exact hw)
  left_inv x := by
    induction x using orientedHomology_ind with
    | h z =>
      change Submodule.liftQ _ _ _ (Submodule.Quotient.mk (orientedCyclesEquivOrdered K p z)) =
        orientedHomologyClass z
      rw [Submodule.liftQ_apply]
      simp [orientedCyclesEquivOrdered]
  right_inv y := by
    induction y using Submodule.Quotient.induction_on with
    | _ w =>
      change OrientedHomology.lift _ _
          (orientedHomologyClass ((orientedCyclesEquivOrdered K p).symm w)) =
        Submodule.Quotient.mk w
      rw [OrientedHomology.lift_class]
      simp [orientedCyclesEquivOrdered]
  map_add' x₁ x₂ := map_add _ x₁ x₂

/-- Order independence of ordered simplicial homology: for any two linear orders on `ι`, the
resulting integral ordered simplicial homology groups are canonically isomorphic via
`K.OrientedHomology p`. -/
noncomputable def simplicialHomologyEquivOfLinearOrder {ι : Type u}
    (h₁ : LinearOrder ι) (h₂ : LinearOrder ι)
    (K : AbstractSimplicialComplex ι) (p : ℕ) :
    @AbstractSimplicialComplex.SimplicialHomology ι h₁ K ℤ inferInstance p ≃+
      @AbstractSimplicialComplex.SimplicialHomology ι h₂ K ℤ inferInstance p :=
  (@orientedHomologyEquivOrdered ι h₁ K p).symm.trans
    (@orientedHomologyEquivOrdered ι h₂ K p)

end OrderedComparison

end AbstractSimplicialComplex

end

public section

namespace AbstractSimplicialComplex

/-! ### 4. Augmentation, star `H_0` theorem, and concrete `Fin 3` witnesses -/

section AugmentationAndWitnesses

universe u
variable {ι : Type u}

/-- The augmentation homomorphism `ε : K.OrientedChain 0 →+ ℤ`, summing the coefficients of a
`0`-chain. -/
noncomputable def orientedAugmentation (K : AbstractSimplicialComplex ι) :
    K.OrientedChain 0 →+ ℤ :=
  OrientedChain.lift (fun _ : K.OrientedSimplex 0 ↦ (1 : ℤ))
    fun {_ _} h ↦ (OrientedSimplex.not_isOpposite_zero _ _ h).elim

/-- Evaluating `orientedAugmentation` on any elementary `0`-chain returns `1`. -/
@[simp]
theorem orientedAugmentation_elementaryChain (K : AbstractSimplicialComplex ι)
    (σ : K.OrientedSimplex 0) :
    K.orientedAugmentation (elementaryChain σ) = 1 :=
  OrientedChain.lift_elementaryChain (fun _ : K.OrientedSimplex 0 ↦ (1 : ℤ))
    (fun {_ _} h ↦ (OrientedSimplex.not_isOpposite_zero _ _ h).elim) σ

/-- The augmentation vanishes on all `0`-boundaries: `ε ∘ ∂_0 = 0`. -/
theorem orientedAugmentation_comp_orientedBoundary (K : AbstractSimplicialComplex ι) :
    K.orientedAugmentation.comp (orientedBoundary K 0) = 0 := by
  refine OrientedChain.hom_ext_elementaryChain fun σ ↦ ?_
  obtain ⟨o, ho⟩ := σ.exists_ofOrdering
  rw [← ho, AddMonoidHom.comp_apply, orientedBoundary_elementaryChain_ofOrdering,
    Fin.sum_univ_two, map_add, map_zsmul, map_zsmul, orientedAugmentation_elementaryChain,
    orientedAugmentation_elementaryChain]
  simp

private lemma one_face_of_ne [DecidableEq ι] {K : AbstractSimplicialComplex ι} (v₀ w : ι)
    (hne : w ≠ v₀) (hmem : ({v₀, w} : Finset ι) ∈ K) :
    ∃ (e : K.OrientedSimplex 1) (σ₀ σw : K.OrientedSimplex 0),
      σ₀.face = RealizationCell.vertex K v₀ ∧
      σw.face = RealizationCell.vertex K w ∧
      orientedBoundary K 0 (elementaryChain e) = elementaryChain σw - elementaryChain σ₀ := by
  let g : Fin 2 ↪ ι :=
    { toFun := fun i ↦ if i = 0 then v₀ else w
      inj' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [hne.symm] }
  have hg_val0 : g 0 = v₀ := rfl
  have hg_val1 : g 1 = w :=
    show (if (1 : Fin 2) = 0 then v₀ else w) = w from
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
  have hs00 : (0 : Fin 2).succAbove 0 = 1 := rfl
  have hs10 : (1 : Fin 2).succAbove 0 = 0 := rfl
  have hgmem : Finset.univ.map g ∈ K := by
    have hset : Finset.univ.map g = ({v₀, w} : Finset ι) := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.exists_fin_two,
        Fin.isValue, Finset.mem_insert, Finset.mem_singleton, hg_val0, hg_val1, eq_comm]
    rw [hset]
    exact hmem
  have hsetW : Finset.univ.map ((Fin.succAboveEmb 0).trans g) = {w} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Fin.coe_succAboveEmb, Finset.mem_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ by rw [Fin.eq_zero a, hs00, hg_val1] at ha; exact ha.symm,
      fun h ↦ ⟨0, by rw [hs00, hg_val1, h]⟩⟩
  have hset₀ : Finset.univ.map ((Fin.succAboveEmb 1).trans g) = {v₀} := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.trans_apply,
      Fin.coe_succAboveEmb, Finset.mem_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ by rw [Fin.eq_zero a, hs10, hg_val0] at ha; exact ha.symm,
      fun h ↦ ⟨0, by rw [hs10, hg_val0, h]⟩⟩
  have hKi : ∀ i : Fin 2, Finset.univ.map ((Fin.succAboveEmb i).trans g) ∈ K := by
    rintro ⟨i, hi⟩
    match i, hi with
    | 0, _ => exact hsetW ▸ K.singleton_mem w
    | 1, _ => exact hset₀ ▸ K.singleton_mem v₀
  let e := OrientedSimplex.ofMap K g hgmem
  let σ₀ := OrientedSimplex.ofMap K ((Fin.succAboveEmb 1).trans g) (hKi 1)
  let σw := OrientedSimplex.ofMap K ((Fin.succAboveEmb 0).trans g) (hKi 0)
  refine ⟨e, σ₀, σw,
    RealizationCell.ext ((OrientedSimplex.ofMap_face_val K _ _).trans
      (hset₀.trans (RealizationCell.vertex_val K v₀).symm)),
    RealizationCell.ext ((OrientedSimplex.ofMap_face_val K _ _).trans
      (hsetW.trans (RealizationCell.vertex_val K w).symm)), ?_⟩
  rw [orientedBoundary_elementaryChain, orientedBoundarySimplex_ofMap K g hgmem hKi,
    Fin.sum_univ_two]
  simp [σw, σ₀, sub_eq_add_neg]

/-- If `K` has a star vertex `v₀` adjacent to every other vertex `w ≠ v₀`, then
`K.OrientedHomology 0 ≃+ ℤ`. -/
noncomputable def orientedHomologyZeroEquivIntOfStar [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (v₀ : ι)
    (hstar : ∀ w : ι, w ≠ v₀ → ({v₀, w} : Finset ι) ∈ K) :
    K.OrientedHomology 0 ≃+ ℤ := by
  let g₀ : Fin 1 ↪ ι := ⟨fun _ ↦ v₀, fun _ _ _ ↦ Fin.ext (by omega)⟩
  have hg₀0 : g₀ 0 = v₀ := rfl
  have hg₀ : Finset.univ.map g₀ ∈ K := by
    have hset : Finset.univ.map g₀ = {v₀} := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by rw [Fin.eq_zero i, hg₀0] at hi; exact hi.symm,
        fun h ↦ ⟨0, h ▸ hg₀0⟩⟩
    rw [hset]; exact K.singleton_mem v₀
  let σ₀ : K.OrientedSimplex 0 := OrientedSimplex.ofMap K g₀ hg₀
  have hσ₀_face : σ₀.face = RealizationCell.vertex K v₀ := by
    apply RealizationCell.ext
    ext x
    simp only [σ₀, OrientedSimplex.ofMap_face_val, RealizationCell.vertex_val,
      Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ ↦ by rw [Fin.eq_zero i, hg₀0] at hi; exact hi.symm,
      fun h ↦ ⟨0, h ▸ hg₀0⟩⟩
  have helem_sub : ∀ σ : K.OrientedSimplex 0,
      elementaryChain σ - elementaryChain σ₀ ∈ K.orientedBoundaries 0 := by
    intro σ
    obtain ⟨o, -⟩ := σ.exists_ofOrdering
    let w : ι := (o 0 : ι)
    by_cases hw : w = v₀
    · have hface : σ.face = σ₀.face := by
        apply RealizationCell.ext
        ext x
        rw [hσ₀_face, RealizationCell.vertex_val, Finset.mem_singleton]
        constructor
        · intro hx
          have h0 : o.symm ⟨x, hx⟩ = 0 := Fin.ext (by omega)
          have hval := congrArg (fun j : Fin 1 ↦ (o j : ι)) h0
          rw [o.apply_symm_apply] at hval
          exact hval.trans hw
        · rintro rfl
          exact hw ▸ (o 0).property
      have hσ : σ = σ₀ := by
        obtain ⟨c, ω⟩ := σ; obtain ⟨c₀, ω₀⟩ := σ₀
        dsimp only at hface; subst hface
        exact congrArg (OrientedSimplex.mk c) (Subsingleton.elim ω ω₀)
      rw [hσ, sub_self]
      exact (K.orientedBoundaries 0).zero_mem
    · obtain ⟨e, σ₀', σw, h0, hw_face, hbd⟩ := one_face_of_ne v₀ w hw (hstar w hw)
      have hσ₀' : σ₀' = σ₀ := by
        have hfeq : σ₀'.face = σ₀.face := h0.trans hσ₀_face.symm
        obtain ⟨c, ω⟩ := σ₀'; obtain ⟨c₀, ω₀⟩ := σ₀
        dsimp only at hfeq; subst hfeq
        exact congrArg (OrientedSimplex.mk c) (Subsingleton.elim ω ω₀)
      have hσw_face : σ.face = σw.face := by
        rw [hw_face]
        apply RealizationCell.ext
        ext x
        rw [RealizationCell.vertex_val, Finset.mem_singleton]
        constructor
        · intro hx
          have h0 : o.symm ⟨x, hx⟩ = 0 := Fin.ext (by omega)
          have hval := congrArg (fun j : Fin 1 ↦ (o j : ι)) h0
          rw [o.apply_symm_apply] at hval
          exact hval
        · rintro rfl
          exact (o 0).property
      have hσw : σ = σw := by
        obtain ⟨c, ω⟩ := σ; obtain ⟨cw, ωw⟩ := σw
        dsimp only at hσw_face; subst hσw_face
        exact congrArg (OrientedSimplex.mk c) (Subsingleton.elim ω ωw)
      rw [hσw, ← hσ₀', ← hbd]
      exact ⟨elementaryChain e, rfl⟩
  have hker_eq : K.orientedBoundaries 0 = K.orientedAugmentation.ker := by
    apply le_antisymm
    · rw [orientedBoundaries_def, AddMonoidHom.range_le_ker_iff]
      exact orientedAugmentation_comp_orientedBoundary K
    · intro z hz
      rw [AddMonoidHom.mem_ker] at hz
      obtain ⟨ω⟩ := nonempty_orientationChoice K 0
      have hdecomp : z = (orientedChainEquivFinsupp ω z).sum
          (fun c a ↦ a • elementaryChain (ω.simplex c)) :=
        eq_finsupp_sum_elementaryChain ω z
      have haug_sum : ∑ x ∈ (orientedChainEquivFinsupp ω z).support,
          orientedChainEquivFinsupp ω z x = 0 := by
        have hz' := congrArg K.orientedAugmentation hdecomp
        rw [hz, Finsupp.sum, map_sum] at hz'
        simpa [smul_eq_mul] using hz'.symm
      have hsub : z = ∑ c ∈ (orientedChainEquivFinsupp ω z).support,
          orientedChainEquivFinsupp ω z c •
            (elementaryChain (ω.simplex c) - elementaryChain σ₀) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
        rw [haug_sum, zero_smul, sub_zero]
        exact hdecomp
      rw [hsub]
      exact AddSubgroup.sum_mem _ fun c _ ↦
        AddSubgroup.zsmul_mem _ (helem_sub (ω.simplex c)) _
  let ψ : K.orientedCycles 0 →+ ℤ :=
    K.orientedAugmentation.comp (AddSubgroup.subtype (K.orientedCycles 0))
  have hψ_ker : ψ.ker = (K.orientedBoundaries 0).addSubgroupOf (K.orientedCycles 0) := by
    ext ⟨z, hz⟩
    simp only [ψ, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
      AddSubgroup.mem_addSubgroupOf, hker_eq]
  have hψ_surj : Function.Surjective ψ := fun n ↦
    ⟨⟨n • elementaryChain σ₀, trivial⟩, by
      dsimp only [ψ]
      rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, map_zsmul,
        orientedAugmentation_elementaryChain, smul_eq_mul, mul_one]⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hψ_ker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj)

/-! #### Concrete triangle witnesses on `Fin 3` -/

private lemma fin3_edge_eq_or {K : AbstractSimplicialComplex (Fin 3)}
    {e01 e12 e20 : K.OrientedSimplex 1}
    (h01 : e01.face.val.val = {0, 1}) (h12 : e12.face.val.val = {1, 2})
    (h20 : e20.face.val.val = {0, 2}) (σ : K.OrientedSimplex 1) :
    (σ = e01 ∨ σ = e01.opposite (by omega)) ∨
    (σ = e12 ∨ σ = e12.opposite (by omega)) ∨
    (σ = e20 ∨ σ = e20.opposite (by omega)) := by
  have hmem : ∀ s : Finset (Fin 3), s.card = 2 →
      s = {0, 1} ∨ s = {1, 2} ∨ s = {0, 2} := by decide
  have hor := hmem σ.face.val.val σ.face.property
  have helper : ∀ (τ : K.OrientedSimplex 1), σ.face = τ.face →
      σ = τ ∨ σ = τ.opposite (by omega) := by
    intro τ hface
    obtain ⟨c, ω⟩ := σ; obtain ⟨c', ω'⟩ := τ; dsimp only at hface; subst hface
    rcases SimplexOrientation.eq_or_eq_opposite (by omega) ω ω' with h | h
    · exact Or.inl (congrArg (OrientedSimplex.mk c) h)
    · exact Or.inr (congrArg (OrientedSimplex.mk c) h)
  rcases hor with h | h | h
  · exact Or.inl (helper e01 (RealizationCell.ext (h.trans h01.symm)))
  · exact Or.inr (Or.inl (helper e12 (RealizationCell.ext (h.trans h12.symm))))
  · exact Or.inr (Or.inr (helper e20 (RealizationCell.ext (h.trans h20.symm))))

private lemma hz_elem_of_ne {K : AbstractSimplicialComplex (Fin 3)} {p : ℕ}
    {a b : K.OrientedSimplex p} {s t : Finset (Fin 3)}
    (ha : a.face.val.val = s) (hb : b.face.val.val = t) (hne : t ≠ s) :
    elementaryChain a b = 0 :=
  elementaryChain_apply_of_ne_face fun h ↦
    hne (hb.symm.trans ((congrArg (fun x ↦ x.val.val) h).trans ha))

private noncomputable def fin3Chain1Equiv {K : AbstractSimplicialComplex (Fin 3)}
    (e01 e12 e20 : K.OrientedSimplex 1)
    (h01 : e01.face.val.val = {0, 1}) (h12 : e12.face.val.val = {1, 2})
    (h20 : e20.face.val.val = {0, 2}) :
    K.OrientedChain 1 ≃+ (Fin 3 → ℤ) where
  toFun c := ![c e01, c e12, c e20]
  invFun v := v 0 • elementaryChain e01 + v 1 • elementaryChain e12 + v 2 • elementaryChain e20
  left_inv c := by
    refine OrientedChain.ext_apply fun σ ↦ ?_
    rcases fin3_edge_eq_or h01 h12 h20 σ with (rfl | rfl) | (rfl | rfl) | (rfl | rfl)
    · simp [hz_elem_of_ne h12 h01 (by decide), hz_elem_of_ne h20 h01 (by decide)]
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
      simp [hz_elem_of_ne h12 h01 (by decide), hz_elem_of_ne h20 h01 (by decide)]
    · simp [hz_elem_of_ne h01 h12 (by decide), hz_elem_of_ne h20 h12 (by decide)]
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
      simp [hz_elem_of_ne h01 h12 (by decide), hz_elem_of_ne h20 h12 (by decide)]
    · simp [hz_elem_of_ne h01 h20 (by decide), hz_elem_of_ne h12 h20 (by decide)]
    · rw [OrientedChain.map_opposite_eq_neg, OrientedChain.map_opposite_eq_neg]
      simp [hz_elem_of_ne h01 h20 (by decide), hz_elem_of_ne h12 h20 (by decide)]
  right_inv v := by
    ext i; fin_cases i
    · simp [hz_elem_of_ne h12 h01 (by decide), hz_elem_of_ne h20 h01 (by decide)]
    · simp [hz_elem_of_ne h01 h12 (by decide), hz_elem_of_ne h20 h12 (by decide)]
    · simp [hz_elem_of_ne h01 h20 (by decide), hz_elem_of_ne h12 h20 (by decide)]
  map_add' c₁ c₂ := by ext i; fin_cases i <;> rfl

private lemma mem_image_fin1 {K : AbstractSimplicialComplex (Fin 3)} (k : Fin 3) :
    Finset.univ.image (fun _ : Fin 1 ↦ k) ∈ K := by
  have hset : Finset.univ.image (fun _ : Fin 1 ↦ k) = {k} := by ext x; simp
  rw [hset]
  exact K.singleton_mem k

private lemma mem_image_fin2 {K : AbstractSimplicialComplex (Fin 3)} {a b : Fin 3}
    (h : ({a, b} : Finset (Fin 3)) ∈ K) :
    Finset.univ.image ![a, b] ∈ K := by
  have hset : Finset.univ.image ![a, b] = {a, b} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Finset.mem_insert, Finset.mem_singleton, eq_comm]
  rw [hset]
  exact h

private noncomputable def fin3Vertex (K : AbstractSimplicialComplex (Fin 3)) (k : Fin 3) :
    K.OrientedSimplex 0 :=
  OrientedSimplex.ofTuple K (fun _ : Fin 1 ↦ k) (fun _ _ _ ↦ Fin.ext (by omega))
    (mem_image_fin1 k)

private lemma fin3Vertex_face (K : AbstractSimplicialComplex (Fin 3)) (k : Fin 3) :
    (fin3Vertex K k).face.val.val = {k} := by
  have h : (fin3Vertex K k).face.val.val = Finset.univ.image (fun _ : Fin 1 ↦ k) :=
    OrientedSimplex.ofTuple_face K (fun _ : Fin 1 ↦ k) _ (mem_image_fin1 k)
  rw [h]
  ext x; simp

private lemma boundary_fin3Edge (K : AbstractSimplicialComplex (Fin 3)) {a b : Fin 3}
    (hab : a ≠ b) (hmem : Finset.univ.image ![a, b] ∈ K) :
    orientedBoundary K 0
        (elementaryChain (OrientedSimplex.ofTuple K ![a, b]
          (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) hmem)) =
      elementaryChain (fin3Vertex K b) - elementaryChain (fin3Vertex K a) := by
  have h1 : Finset.univ.image (fun _ : Fin 1 ↦ ![a, b] 1) ∈ K := mem_image_fin1 b
  have h0 : Finset.univ.image (fun _ : Fin 1 ↦ ![a, b] 0) ∈ K := mem_image_fin1 a
  rw [orientedBoundary_elementaryChain_zero_succ K ![a, b]
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all) hmem h1 h0]
  rfl

private lemma fin3_cycle_eq_zsmul {K : AbstractSimplicialComplex (Fin 3)}
    (h01m : ({0, 1} : Finset (Fin 3)) ∈ K) (h12m : ({1, 2} : Finset (Fin 3)) ∈ K)
    (h20m : ({0, 2} : Finset (Fin 3)) ∈ K)
    (z : K.OrientedChain 1) (hz : z ∈ K.orientedCycles 1) :
    let e01 := OrientedSimplex.ofTuple K ![0, 1] (by decide) (mem_image_fin2 h01m)
    let e12 := OrientedSimplex.ofTuple K ![1, 2] (by decide) (mem_image_fin2 h12m)
    let e20 := OrientedSimplex.ofTuple K ![2, 0] (by decide)
      (mem_image_fin2 (by rwa [Finset.pair_comm]))
    z = z e01 • (elementaryChain e01 + elementaryChain e12 + elementaryChain e20) := by
  intro e01 e12 e20
  have h01f : e01.face.val.val = {0, 1} :=
    (OrientedSimplex.ofTuple_face K ![0, 1] _ _).trans (by decide)
  have h12f : e12.face.val.val = {1, 2} :=
    (OrientedSimplex.ofTuple_face K ![1, 2] _ _).trans (by decide)
  have h20f : e20.face.val.val = {0, 2} :=
    (OrientedSimplex.ofTuple_face K ![2, 0] _ _).trans (by decide)
  have hdecomp : z = z e01 • elementaryChain e01 + z e12 • elementaryChain e12 +
      z e20 • elementaryChain e20 :=
    ((fin3Chain1Equiv e01 e12 e20 h01f h12f h20f).symm_apply_apply z).symm
  have hbd : orientedBoundary K 0 z = 0 := (mem_orientedCycles_succ_iff K z).mp hz
  have hbd' : (z e20 - z e01) • elementaryChain (fin3Vertex K 0) +
      (z e01 - z e12) • elementaryChain (fin3Vertex K 1) +
      (z e12 - z e20) • elementaryChain (fin3Vertex K 2) = 0 := by
    have h1 := congrArg (orientedBoundary K 0) hdecomp
    rw [hbd, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
      boundary_fin3Edge K (by decide : (0 : Fin 3) ≠ 1),
      boundary_fin3Edge K (by decide : (1 : Fin 3) ≠ 2),
      boundary_fin3Edge K (by decide : (2 : Fin 3) ≠ 0)] at h1
    have h2 : z e01 • (elementaryChain (fin3Vertex K 1) - elementaryChain (fin3Vertex K 0)) +
        z e12 • (elementaryChain (fin3Vertex K 2) - elementaryChain (fin3Vertex K 1)) +
        z e20 • (elementaryChain (fin3Vertex K 0) - elementaryChain (fin3Vertex K 2)) =
        (z e20 - z e01) • elementaryChain (fin3Vertex K 0) +
        (z e01 - z e12) • elementaryChain (fin3Vertex K 1) +
        (z e12 - z e20) • elementaryChain (fin3Vertex K 2) := by
      simp only [smul_sub, sub_smul]
      abel
    rw [h2] at h1
    exact h1.symm
  have hv_zero : ∀ {i j : Fin 3}, i ≠ j →
      elementaryChain (fin3Vertex K i) (fin3Vertex K j) = 0 := by
    intro i j hij
    refine elementaryChain_apply_of_ne_face fun h ↦ hij ?_
    have hset : ({j} : Finset (Fin 3)) = {i} := by
      rw [← fin3Vertex_face K j, ← fin3Vertex_face K i, h]
    exact (Finset.singleton_inj.mp hset).symm
  have hcoeff0 : z e20 - z e01 = 0 := by
    have h0 := congrArg (fun c : K.OrientedChain 0 ↦ c (fin3Vertex K 0)) hbd'
    simpa [hv_zero (by decide : (1 : Fin 3) ≠ 0), hv_zero (by decide : (2 : Fin 3) ≠ 0)] using h0
  have hcoeff1 : z e01 - z e12 = 0 := by
    have h1 := congrArg (fun c : K.OrientedChain 0 ↦ c (fin3Vertex K 1)) hbd'
    simpa [hv_zero (by decide : (0 : Fin 3) ≠ 1), hv_zero (by decide : (2 : Fin 3) ≠ 1)] using h1
  have heq12 : z e12 = z e01 := (sub_eq_zero.mp hcoeff1).symm
  have heq20 : z e20 = z e01 := sub_eq_zero.mp hcoeff0
  conv_lhs => rw [hdecomp]
  rw [heq12, heq20, smul_add, smul_add]

private lemma fin3_fundamental_cycle_mem {K : AbstractSimplicialComplex (Fin 3)}
    (h01m : ({0, 1} : Finset (Fin 3)) ∈ K) (h12m : ({1, 2} : Finset (Fin 3)) ∈ K)
    (h20m : ({0, 2} : Finset (Fin 3)) ∈ K) :
    let e01 := OrientedSimplex.ofTuple K ![0, 1] (by decide) (mem_image_fin2 h01m)
    let e12 := OrientedSimplex.ofTuple K ![1, 2] (by decide) (mem_image_fin2 h12m)
    let e20 := OrientedSimplex.ofTuple K ![2, 0] (by decide)
      (mem_image_fin2 (by rwa [Finset.pair_comm]))
    elementaryChain e01 + elementaryChain e12 + elementaryChain e20 ∈ K.orientedCycles 1 := by
  intro e01 e12 e20
  rw [mem_orientedCycles_succ_iff, map_add, map_add,
    boundary_fin3Edge K (by decide : (0 : Fin 3) ≠ 1),
    boundary_fin3Edge K (by decide : (1 : Fin 3) ≠ 2),
    boundary_fin3Edge K (by decide : (2 : Fin 3) ≠ 0)]
  abel

/-- On the hollow triangle `standardSuccSimplexBoundary 1` on `Fin 3`, the first oriented homology
group is isomorphic to `ℤ`. -/
noncomputable def orientedHomologyStandardSuccSimplexBoundaryOneOne :
    (standardSuccSimplexBoundary 1).OrientedHomology 1 ≃+ ℤ := by
  let K := standardSuccSimplexBoundary 1
  have h01m : ({0, 1} : Finset (Fin 3)) ∈ K := by rw [mem_standardSuccSimplexBoundary_iff]; decide
  have h12m : ({1, 2} : Finset (Fin 3)) ∈ K := by rw [mem_standardSuccSimplexBoundary_iff]; decide
  have h20m : ({0, 2} : Finset (Fin 3)) ∈ K := by rw [mem_standardSuccSimplexBoundary_iff]; decide
  have hempty : IsEmpty (K.RealizationCell 2) := ⟨fun c ↦ by
    have hlt := Finset.card_lt_card (mem_standardSuccSimplexBoundary_iff.mp c.val.property).2
    rw [c.property, Finset.card_fin] at hlt
    omega⟩
  let e01 := OrientedSimplex.ofTuple K ![0, 1] (by decide) (mem_image_fin2 h01m)
  let e12 := OrientedSimplex.ofTuple K ![1, 2] (by decide) (mem_image_fin2 h12m)
  let e20 := OrientedSimplex.ofTuple K ![2, 0] (by decide)
    (mem_image_fin2 (by rwa [Finset.pair_comm]))
  let z₀ : K.OrientedChain 1 := elementaryChain e01 + elementaryChain e12 + elementaryChain e20
  have hz₀ : z₀ ∈ K.orientedCycles 1 := fin3_fundamental_cycle_mem h01m h12m h20m
  have hz₀_eval : z₀ e01 = 1 := by
    have h01f : e01.face.val.val = {0, 1} :=
      (OrientedSimplex.ofTuple_face K ![0, 1] _ _).trans (by decide)
    have h12f : e12.face.val.val = {1, 2} :=
      (OrientedSimplex.ofTuple_face K ![1, 2] _ _).trans (by decide)
    have h20f : e20.face.val.val = {0, 2} :=
      (OrientedSimplex.ofTuple_face K ![2, 0] _ _).trans (by decide)
    simp [z₀, hz_elem_of_ne h12f h01f (by decide), hz_elem_of_ne h20f h01f (by decide)]
  let eZ : ℤ ≃+ K.orientedCycles 1 :=
    { toFun := fun n ↦ ⟨n • z₀, (K.orientedCycles 1).zsmul_mem hz₀ n⟩
      invFun := fun z ↦ z.val e01
      left_inv := fun n ↦ by simp [hz₀_eval]
      right_inv := fun z ↦ Subtype.ext (fin3_cycle_eq_zsmul h01m h12m h20m z.val z.property).symm
      map_add' := fun n₁ n₂ ↦ Subtype.ext (add_zsmul z₀ n₁ n₂) }
  exact (@orientedHomologyEquivCyclesOfIsEmpty (Fin 3) K 1 hempty).trans eZ.symm

/-- On the hollow triangle `standardSuccSimplexBoundary 1` on `Fin 3`, the zeroth oriented
homology group is isomorphic to `ℤ`. -/
noncomputable def orientedHomologyStandardSuccSimplexBoundaryOneZero :
    (standardSuccSimplexBoundary 1).OrientedHomology 0 ≃+ ℤ :=
  orientedHomologyZeroEquivIntOfStar (standardSuccSimplexBoundary 1) 0 fun w hw ↦ by
    rw [mem_standardSuccSimplexBoundary_iff]
    refine ⟨Finset.insert_nonempty _ _, Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h ↦ ?_⟩⟩
    have hcard := congrArg Finset.card h
    rw [Finset.card_pair hw.symm, Finset.card_fin] at hcard
    omega

/-- On the hollow triangle `standardSuccSimplexBoundary 1` on `Fin 3`, oriented homology vanishes
in all degrees `p ≥ 2`. -/
theorem subsingleton_orientedHomology_standardSuccSimplexBoundary_one_ge_two {p : ℕ}
    (hp : 2 ≤ p) :
    Subsingleton ((standardSuccSimplexBoundary 1).OrientedHomology p) := by
  have : IsEmpty ((standardSuccSimplexBoundary 1).RealizationCell p) := ⟨fun c ↦ by
    have hlt := Finset.card_lt_card (mem_standardSuccSimplexBoundary_iff.mp c.val.property).2
    rw [c.property, Finset.card_fin] at hlt
    omega⟩
  exact subsingleton_orientedHomology_of_isEmpty (standardSuccSimplexBoundary 1) p

/-- On the filled triangle `⊤ : AbstractSimplicialComplex (Fin 3)`, the first oriented homology
group is trivial (`Subsingleton`). -/
theorem subsingleton_orientedHomology_top_fin_three_one :
    Subsingleton ((⊤ : AbstractSimplicialComplex (Fin 3)).OrientedHomology 1) := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  have h01m : ({0, 1} : Finset (Fin 3)) ∈ K :=
    TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)
  have h12m : ({1, 2} : Finset (Fin 3)) ∈ K :=
    TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)
  have h20m : ({0, 2} : Finset (Fin 3)) ∈ K :=
    TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)
  let e01 := OrientedSimplex.ofTuple K ![0, 1] (by decide) (mem_image_fin2 h01m)
  let e12 := OrientedSimplex.ofTuple K ![1, 2] (by decide) (mem_image_fin2 h12m)
  let e20 := OrientedSimplex.ofTuple K ![2, 0] (by decide)
    (mem_image_fin2 (by rwa [Finset.pair_comm]))
  let e02 := OrientedSimplex.ofTuple K ![0, 2] (by decide) (mem_image_fin2 h20m)
  have h20_opp : e20 = e02.opposite (by omega) := by
    rw [OrientedSimplex.opposite_ofTuple K (by omega) ![0, 2] (by decide) (mem_image_fin2 h20m),
      OrientedSimplex.ofTuple_eq_ofTuple_iff]
    refine ⟨1, Subgroup.one_mem _, funext fun i ↦ by fin_cases i <;> rfl⟩
  have hbd_t : orientedBoundary K 1
      (elementaryChain (OrientedSimplex.ofTuple K id Function.injective_id
        (Finset.univ_nonempty.image _))) =
      elementaryChain e01 + elementaryChain e12 + elementaryChain e20 := by
    rw [orientedBoundary_top_fin_three_triangle]
    have hs12 : OrientedSimplex.ofTuple K ![(1 : Fin 3), 2] (by decide)
        (Finset.univ_nonempty.image _) = e12 :=
      (OrientedSimplex.ofTuple_eq_ofTuple_iff K _ _ _ _).mpr ⟨1, Subgroup.one_mem _, rfl⟩
    have hs02 : OrientedSimplex.ofTuple K ![(0 : Fin 3), 2] (by decide)
        (Finset.univ_nonempty.image _) = e02 :=
      (OrientedSimplex.ofTuple_eq_ofTuple_iff K _ _ _ _).mpr ⟨1, Subgroup.one_mem _, rfl⟩
    have hs01 : OrientedSimplex.ofTuple K ![(0 : Fin 3), 1] (by decide)
        (Finset.univ_nonempty.image _) = e01 :=
      (OrientedSimplex.ofTuple_eq_ofTuple_iff K _ _ _ _).mpr ⟨1, Subgroup.one_mem _, rfl⟩
    rw [hs12, hs02, hs01, h20_opp, elementaryChain_opposite]
    abel
  refine subsingleton_orientedHomology_of_boundaries_eq_cycles (le_antisymm
    (orientedBoundaries_le_orientedCycles K 1) fun z hz ↦ ?_)
  have hz_eq := fin3_cycle_eq_zsmul h01m h12m h20m z hz
  refine ⟨z e01 • elementaryChain (OrientedSimplex.ofTuple K id Function.injective_id
    (Finset.univ_nonempty.image _)), ?_⟩
  rw [map_zsmul, hbd_t, ← hz_eq]

/-- On the filled triangle `⊤ : AbstractSimplicialComplex (Fin 3)`, the zeroth oriented homology
group is isomorphic to `ℤ`. -/
noncomputable def orientedHomologyTopFinThreeZero :
    (⊤ : AbstractSimplicialComplex (Fin 3)).OrientedHomology 0 ≃+ ℤ :=
  orientedHomologyZeroEquivIntOfStar (⊤ : AbstractSimplicialComplex (Fin 3)) 0 fun _ _ ↦
    TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty _ _)

/-- In `⊤ : AbstractSimplicialComplex (Fin 3)`, the `2`-edge path `[0, 1] + [1, 2]` is
homologous to the opposite edge `[0, 2] = -[2, 0]`. -/
theorem isHomologous_top_fin_three_two_edges :
    let K : AbstractSimplicialComplex (Fin 3) := ⊤
    let e01 := OrientedSimplex.ofTuple K ![0, 1] (by decide) (Finset.univ_nonempty.image _)
    let e12 := OrientedSimplex.ofTuple K ![1, 2] (by decide) (Finset.univ_nonempty.image _)
    let e02 := OrientedSimplex.ofTuple K ![0, 2] (by decide) (Finset.univ_nonempty.image _)
    (elementaryChain e01 + elementaryChain e12).IsHomologous (elementaryChain e02) := by
  intro K e01 e12 e02
  refine ⟨elementaryChain (OrientedSimplex.ofTuple K id Function.injective_id
    (Finset.univ_nonempty.image _)), ?_⟩
  rw [orientedBoundary_top_fin_three_triangle]
  have hs12 : OrientedSimplex.ofTuple K ![(1 : Fin 3), 2] (by decide)
      (Finset.univ_nonempty.image _) = e12 :=
    (OrientedSimplex.ofTuple_eq_ofTuple_iff K _ _ _ _).mpr ⟨1, Subgroup.one_mem _, rfl⟩
  have hs02 : OrientedSimplex.ofTuple K ![(0 : Fin 3), 2] (by decide)
      (Finset.univ_nonempty.image _) = e02 :=
    (OrientedSimplex.ofTuple_eq_ofTuple_iff K _ _ _ _).mpr ⟨1, Subgroup.one_mem _, rfl⟩
  have hs01 : OrientedSimplex.ofTuple K ![(0 : Fin 3), 1] (by decide)
      (Finset.univ_nonempty.image _) = e01 :=
    (OrientedSimplex.ofTuple_eq_ofTuple_iff K _ _ _ _).mpr ⟨1, Subgroup.one_mem _, rfl⟩
  rw [hs12, hs02, hs01]
  abel

end AugmentationAndWitnesses

end AbstractSimplicialComplex

end
