module

public import PaperLib.Algebra.Tropical.Prevaluation.BendingLocus
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Rank-Two Tropical Grassmannian and the Four-Point Ultrametric Criterion

This module formalizes the rank-two Plücker map, the Plücker ideal of `2 × 2` minors of a generic
`2 × ι` matrix, the three-term Plücker quadrics, and the max-plus rank-two tropical Grassmannian
`MvPolynomial.tropicalGrassmannianTwo`, culminating in the Speyer–Sturmfels characterization of
`TGr(2, ι)` by the four-point tree-metric condition under standard Lean axioms:

1. **Off-Diagonal Unordered Pairs and Symmetric Matrix Bridges**: `MvPolynomial.Sym2OffDiag ι`,
   `MvPolynomial.sym2OffDiagMk`, `MvPolynomial.sym2OffDiagExtend`, and
   `MvPolynomial.sym2OffDiagRestrict` translate between unordered pairs `{i, j}` (`i ≠ j`) and
   symmetric dissimilarity functions `ι → ι → α`.
2. **Rank-Two Plücker Map, Plücker Ideal, and Three-Term Quadrics**: `MvPolynomial.pluckerTwoGen`,
   `MvPolynomial.pluckerTwoEval`, and `MvPolynomial.pluckerTwoIdeal` define the `2 × 2`-minor map
   `k[p_{ij}] → k[x_{0,i}, x_{1,i}]` and its kernel, and `MvPolynomial.pluckerTwoQuadric` builds
   `p_{ij} p_{lm} - p_{il} p_{jm} + p_{im} p_{jl} ∈ pluckerTwoIdeal k ι` for `i < j < l < m`.
3. **Max-Plus Tropical Grassmannian `TGr(2, ι)` and the Four-Point Theorem**:
   `MvPolynomial.toMaxTropicalDual` embeds `σ → ℝ` into `(MaxTropical (WithBot ℝ))ᵒᵈ` and
   `MvPolynomial.tropicalGrassmannianTwo k ι` defines the max-plus tropicalization of
   `pluckerTwoIdeal k ι`. Over any characteristic-zero field `k` and finite linearly ordered `ι`,
   `MvPolynomial.mem_tropicalGrassmannianTwo_iff_fourPoint` proves that `w ∈ TGr(2, ι)` iff the
   maximum among `w {i,j} + w {l,m}`, `w {i,l} + w {j,m}`, and `w {i,m} + w {j,l}` is attained at
   least twice for all `i < j < l < m`, via an explicit ultrametric lift into
   `AddMonoidAlgebra k ℝ` equipped with its max-support tropical valuation.
4. **Symmetric Function Bridge, Field Invariance, and `Fin 4` Witnesses**:
   `MvPolynomial.sym2OffDiagRestrict_mem_tropicalGrassmannianTwo_iff`,
   `MvPolynomial.tropicalGrassmannianTwo_eq_of_charZero`, and concrete positive and negative
   witnesses on `Fin 4` over `ℚ`.

## Main declarations

* `MvPolynomial.Sym2OffDiag`, `MvPolynomial.sym2OffDiagMk`, `MvPolynomial.sym2OffDiagMk_comm`,
  `MvPolynomial.sym2OffDiagExtend`, `MvPolynomial.sym2OffDiagRestrict`
* `MvPolynomial.pluckerTwoGen`, `MvPolynomial.pluckerTwoGen_mk_of_lt`,
  `MvPolynomial.pluckerTwoEval`, `MvPolynomial.pluckerTwoIdeal`,
  `MvPolynomial.mem_pluckerTwoIdeal_iff`, `MvPolynomial.pluckerTwoQuadric`,
  `MvPolynomial.pluckerTwoQuadric_mem_pluckerTwoIdeal`
* `MvPolynomial.toMaxTropicalDual`, `MvPolynomial.tropicalGrassmannianTwo`,
  `MvPolynomial.mem_tropicalGrassmannianTwo_iff`,
  `MvPolynomial.fourPoint_of_mem_tropicalGrassmannianTwo`,
  `MvPolynomial.mem_tropicalGrassmannianTwo_iff_fourPoint`,
  `MvPolynomial.mem_tropicalGrassmannianTwo_iff_forall_pairwise_ne`,
  `MvPolynomial.mem_tropicalGrassmannianTwo_iff_forall_pluckerTwoQuadric`,
  `MvPolynomial.tropicalGrassmannianTwo_eq_of_charZero`,
  `MvPolynomial.sym2OffDiagRestrict_mem_tropicalGrassmannianTwo_iff`
* `MvPolynomial.caterpillarWeightFinFour`,
  `MvPolynomial.caterpillarWeightFinFour_mem_tropicalGrassmannianTwo`,
  `MvPolynomial.singleEdgeWeightFinFour`,
  `MvPolynomial.singleEdgeWeightFinFour_notMem_tropicalGrassmannianTwo`

## References

* Franklin Ashworth, Oliver Clarke, Jeffrey Giansiracusa, Jackson Jones, Julio Quijas-Aceves, et
  al., *The phylogenetic rank of a graph*, arXiv:2609.19372 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace MvPolynomial

/-! ### Off-Diagonal Unordered Pairs and Symmetric Function Bridges -/

/-- Off-diagonal unordered pairs `{i, j}` (`i ≠ j`) in `ι`, as a subtype of `Sym2 ι`. -/
abbrev Sym2OffDiag (ι : Type*) := {e : Sym2 ι // ¬ e.IsDiag}

/-- Canonical constructor assembling `{i, j} : Sym2OffDiag ι` from `hij : i ≠ j`. -/
def sym2OffDiagMk {ι : Type*} {i j : ι} (hij : i ≠ j) : Sym2OffDiag ι :=
  ⟨s(i, j), fun h ↦ hij (Sym2.mk_isDiag_iff.mp h)⟩

theorem sym2OffDiagMk_def {ι : Type*} {i j : ι} (hij : i ≠ j) :
    (sym2OffDiagMk hij : Sym2 ι) = s(i, j) := by rfl

@[simp, grind =]
theorem coe_sym2OffDiagMk {ι : Type*} {i j : ι} (hij : i ≠ j) :
    (sym2OffDiagMk hij : Sym2 ι) = s(i, j) := by rfl

/-- Symmetry of the unordered off-diagonal pair constructor: `{i, j} = {j, i}`. -/
theorem sym2OffDiagMk_comm {ι : Type*} {i j : ι} (hij : i ≠ j) :
    sym2OffDiagMk hij = sym2OffDiagMk hij.symm := Subtype.ext Sym2.eq_swap

/-- Over a linearly ordered `ι`, every `e : Sym2OffDiag ι` arises from a pair `i < j`. -/
theorem exists_lt_eq_sym2OffDiagMk {ι : Type*} [LinearOrder ι] (e : Sym2OffDiag ι) :
    ∃ (i j : ι) (hij : i < j), e = sym2OffDiagMk hij.ne := by
  rcases e with ⟨q, hq⟩
  induction q using Sym2.ind with
  | _ a b =>
    rcases lt_or_gt_of_ne (fun h ↦ hq (Sym2.mk_isDiag_iff.mpr h)) with hlt | hgt
    · exact ⟨a, b, hlt, rfl⟩
    · exact ⟨b, a, hgt, Subtype.ext Sym2.eq_swap⟩

/-- Two strictly ordered off-diagonal pair constructors agree iff both endpoints agree. -/
theorem sym2OffDiagMk_eq_iff_of_lt {ι : Type*} [Preorder ι] {i j i' j' : ι}
    (hij : i < j) (hij' : i' < j') :
    sym2OffDiagMk hij.ne = sym2OffDiagMk hij'.ne ↔ i = i' ∧ j = j' := by
  rw [Subtype.ext_iff, coe_sym2OffDiagMk, coe_sym2OffDiagMk, Sym2.eq_iff]
  refine ⟨fun h ↦ h.elim id fun ⟨h1, h2⟩ ↦ ?_, Or.inl⟩
  subst h1; subst h2; exact absurd (hij.trans hij') (lt_irrefl i)

/-- Zero-diagonal symmetric extension of `w : Sym2OffDiag ι → α` to `ι → ι → α`. -/
noncomputable def sym2OffDiagExtend {ι α : Type*} [Zero α] (w : Sym2OffDiag ι → α)
    (i j : ι) : α :=
  @dite _ (i = j) (Classical.propDecidable (i = j)) (fun _ ↦ 0) (fun h ↦ w (sym2OffDiagMk h))

theorem sym2OffDiagExtend_def {ι α : Type*} [Zero α] (w : Sym2OffDiag ι → α) (i j : ι) :
    sym2OffDiagExtend w i j = @dite _ (i = j) (Classical.propDecidable (i = j)) (fun _ ↦ 0)
      (fun h ↦ w (sym2OffDiagMk h)) := by rfl

@[simp, grind =]
theorem sym2OffDiagExtend_self {ι α : Type*} [Zero α] (w : Sym2OffDiag ι → α) (i : ι) :
    sym2OffDiagExtend w i i = 0 := by
  rw [sym2OffDiagExtend_def]; split_ifs with h
  · rfl
  · exact absurd rfl h

@[simp, grind =]
theorem sym2OffDiagExtend_of_ne {ι α : Type*} [Zero α] (w : Sym2OffDiag ι → α) {i j : ι}
    (hij : i ≠ j) : sym2OffDiagExtend w i j = w (sym2OffDiagMk hij) := by
  rw [sym2OffDiagExtend_def]; split_ifs with h
  · exact absurd h hij
  · rfl

/-- Symmetry of `MvPolynomial.sym2OffDiagExtend` in its two arguments. -/
theorem sym2OffDiagExtend_comm {ι α : Type*} [Zero α] (w : Sym2OffDiag ι → α) (i j : ι) :
    sym2OffDiagExtend w i j = sym2OffDiagExtend w j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [sym2OffDiagExtend_of_ne w hij, sym2OffDiagExtend_of_ne w (Ne.symm hij),
      sym2OffDiagMk_comm]

/-- Restriction of a symmetric two-variable function `d : ι → ι → α` (`∀ i j, d i j = d j i`) to
`Sym2OffDiag ι → α` via `Sym2.lift`. -/
def sym2OffDiagRestrict {ι α : Type*} (d : ι → ι → α) (hd : ∀ i j, d i j = d j i)
    (e : Sym2OffDiag ι) : α :=
  Sym2.lift ⟨d, hd⟩ e.val

theorem sym2OffDiagRestrict_def {ι α : Type*} (d : ι → ι → α) (hd : ∀ i j, d i j = d j i) :
    sym2OffDiagRestrict d hd = fun e ↦ Sym2.lift ⟨d, hd⟩ e.val := by rfl

@[simp, grind =]
theorem sym2OffDiagRestrict_mk {ι α : Type*} (d : ι → ι → α) (hd : ∀ i j, d i j = d j i)
    {i j : ι} (hij : i ≠ j) : sym2OffDiagRestrict d hd (sym2OffDiagMk hij) = d i j := by rfl

/-- Extending the off-diagonal restriction of a zero-diagonal symmetric map recovers the map. -/
@[simp]
theorem sym2OffDiagExtend_sym2OffDiagRestrict {ι α : Type*} [Zero α] (d : ι → ι → α)
    (hd : ∀ i j, d i j = d j i) (hdiag : ∀ i, d i i = 0) (i j : ι) :
    sym2OffDiagExtend (sym2OffDiagRestrict d hd) i j = d i j := by
  by_cases hij : i = j
  · subst hij; rw [sym2OffDiagExtend_self, hdiag]
  · rw [sym2OffDiagExtend_of_ne _ hij, sym2OffDiagRestrict_mk]

/-! ### Rank-Two Plücker Map, Plücker Ideal, and Three-Term Plücker Quadrics -/

private noncomputable def pluckerTwoMinorAux (k : Type*) [CommRing k] {ι : Type*} [LinearOrder ι]
    (i j : ι) : MvPolynomial (Fin 2 × ι) k :=
  if i < j then X (0, i) * X (1, j) - X (0, j) * X (1, i)
  else if j < i then X (0, j) * X (1, i) - X (0, i) * X (1, j) else 0

private theorem pluckerTwoMinorAux_symm (k : Type*) [CommRing k] {ι : Type*} [LinearOrder ι]
    (i j : ι) : pluckerTwoMinorAux k i j = pluckerTwoMinorAux k j i := by
  dsimp only [pluckerTwoMinorAux]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, lt_asymm hij]
  · simp
  · simp [hji, lt_asymm hji]

/-- The `2 × 2` minor `X (0, i) * X (1, j) - X (0, j) * X (1, i)` (`i < j`) in
`MvPolynomial (Fin 2 × ι) k` indexed by an unordered off-diagonal pair `e : Sym2OffDiag ι`. -/
noncomputable def pluckerTwoGen (k : Type*) [CommRing k] {ι : Type*} [LinearOrder ι]
    (e : Sym2OffDiag ι) : MvPolynomial (Fin 2 × ι) k :=
  Sym2.lift ⟨pluckerTwoMinorAux k, pluckerTwoMinorAux_symm k⟩ e.val

/-- Explicit `Sym2.lift` characterization of `MvPolynomial.pluckerTwoGen` on `sym2OffDiagMk`. -/
theorem pluckerTwoGen_mk (k : Type*) [CommRing k] {ι : Type*} [LinearOrder ι] {i j : ι}
    (hij : i ≠ j) :
    pluckerTwoGen k (sym2OffDiagMk hij) =
      if i < j then X (0, i) * X (1, j) - X (0, j) * X (1, i)
      else X (0, j) * X (1, i) - X (0, i) * X (1, j) := by
  change pluckerTwoMinorAux k i j = _
  dsimp only [pluckerTwoMinorAux]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · simp [hlt]
  · simp [lt_asymm hgt, hgt]

/-- On an ordered pair `i < j`, `pluckerTwoGen k` evaluates to `X (0, i) * X (1, j) - X (0, j) *
X (1, i)`. -/
@[simp, grind =]
theorem pluckerTwoGen_mk_of_lt {k : Type*} [CommRing k] {ι : Type*} [LinearOrder ι] {i j : ι}
    (hij : i < j) :
    pluckerTwoGen k (sym2OffDiagMk hij.ne) = X (0, i) * X (1, j) - X (0, j) * X (1, i) := by
  rw [pluckerTwoGen_mk, ite_eq_left_iff]; exact fun h ↦ absurd hij h

/-- The `k`-algebra homomorphism `MvPolynomial (Sym2OffDiag ι) k →ₐ[k] MvPolynomial (Fin 2 × ι) k`
evaluating each Plücker variable `X {i, j}` at its `2 × 2` minor `pluckerTwoGen k {i, j}`. -/
noncomputable def pluckerTwoEval (k : Type*) [CommRing k] (ι : Type*) [LinearOrder ι] :
    MvPolynomial (Sym2OffDiag ι) k →ₐ[k] MvPolynomial (Fin 2 × ι) k :=
  MvPolynomial.aeval (pluckerTwoGen k)

theorem pluckerTwoEval_def (k : Type*) [CommRing k] (ι : Type*) [LinearOrder ι] :
    pluckerTwoEval k ι = MvPolynomial.aeval (pluckerTwoGen k) := by rfl

@[simp, grind =]
theorem pluckerTwoEval_X (k : Type*) [CommRing k] {ι : Type*} [LinearOrder ι]
    (e : Sym2OffDiag ι) : pluckerTwoEval k ι (X e) = pluckerTwoGen k e := by
  rw [pluckerTwoEval_def, aeval_X]

/-- The *rank-two Plücker ideal* `I_{2, ι} ⊆ k[p_{ij}]`, defined as the kernel of
`pluckerTwoEval k ι`. -/
noncomputable def pluckerTwoIdeal (k : Type*) [CommRing k] (ι : Type*) [LinearOrder ι] :
    Ideal (MvPolynomial (Sym2OffDiag ι) k) :=
  RingHom.ker (pluckerTwoEval k ι).toRingHom

theorem pluckerTwoIdeal_def (k : Type*) [CommRing k] (ι : Type*) [LinearOrder ι] :
    pluckerTwoIdeal k ι = RingHom.ker (pluckerTwoEval k ι).toRingHom := by rfl

@[simp, grind =]
theorem mem_pluckerTwoIdeal_iff {k : Type*} [CommRing k] {ι : Type*} [LinearOrder ι]
    {p : MvPolynomial (Sym2OffDiag ι) k} :
    p ∈ pluckerTwoIdeal k ι ↔ pluckerTwoEval k ι p = 0 := by
  rw [pluckerTwoIdeal_def, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- The three-term Plücker quadric `X {i,j} * X {l,m} - X {i,l} * X {j,m} + X {i,m} * X {j,l}`
associated to `i < j < l < m` in `ι`. -/
noncomputable def pluckerTwoQuadric (k : Type*) [CommRing k] {ι : Type*} [LinearOrder ι]
    {i j l m : ι} (hij : i < j) (hjl : j < l) (hlm : l < m) : MvPolynomial (Sym2OffDiag ι) k :=
  X (sym2OffDiagMk hij.ne) * X (sym2OffDiagMk hlm.ne) -
    X (sym2OffDiagMk (hij.trans hjl).ne) * X (sym2OffDiagMk (hjl.trans hlm).ne) +
    X (sym2OffDiagMk (hij.trans (hjl.trans hlm)).ne) * X (sym2OffDiagMk hjl.ne)

theorem pluckerTwoQuadric_def (k : Type*) [CommRing k] {ι : Type*} [LinearOrder ι]
    {i j l m : ι} (hij : i < j) (hjl : j < l) (hlm : l < m) :
    pluckerTwoQuadric k hij hjl hlm =
      X (sym2OffDiagMk hij.ne) * X (sym2OffDiagMk hlm.ne) -
        X (sym2OffDiagMk (hij.trans hjl).ne) * X (sym2OffDiagMk (hjl.trans hlm).ne) +
        X (sym2OffDiagMk (hij.trans (hjl.trans hlm)).ne) * X (sym2OffDiagMk hjl.ne) := by rfl

/-- Every three-term Plücker quadric lies in `pluckerTwoIdeal k ι`. -/
theorem pluckerTwoQuadric_mem_pluckerTwoIdeal (k : Type*) [CommRing k] {ι : Type*} [LinearOrder ι]
    {i j l m : ι} (hij : i < j) (hjl : j < l) (hlm : l < m) :
    pluckerTwoQuadric k hij hjl hlm ∈ pluckerTwoIdeal k ι := by
  rw [mem_pluckerTwoIdeal_iff, pluckerTwoQuadric_def]
  simp only [map_add, map_sub, map_mul, pluckerTwoEval_X, pluckerTwoGen_mk_of_lt hij,
    pluckerTwoGen_mk_of_lt hlm, pluckerTwoGen_mk_of_lt (hij.trans hjl),
    pluckerTwoGen_mk_of_lt (hjl.trans hlm), pluckerTwoGen_mk_of_lt (hij.trans (hjl.trans hlm)),
    pluckerTwoGen_mk_of_lt hjl]
  ring

/-! ### Max-Plus Tropical Grassmannian `TGr(2, ι)` and Necessity of the Four-Point Condition -/

/-- Canonical embedding of `w : σ → ℝ` into `(MaxTropical (WithBot ℝ))ᵒᵈ`. -/
def toMaxTropicalDual {σ : Type*} (w : σ → ℝ) : σ → (MaxTropical (WithBot ℝ))ᵒᵈ :=
  fun e ↦ OrderDual.toDual (MaxTropical.trop (↑(w e) : WithBot ℝ))

theorem toMaxTropicalDual_def {σ : Type*} (w : σ → ℝ) :
    toMaxTropicalDual w =
      fun e ↦ OrderDual.toDual (MaxTropical.trop (↑(w e) : WithBot ℝ)) := by rfl

@[simp, grind =]
theorem toMaxTropicalDual_apply {σ : Type*} (w : σ → ℝ) (e : σ) :
    toMaxTropicalDual w e = OrderDual.toDual (MaxTropical.trop (↑(w e) : WithBot ℝ)) := by rfl

/-- The *rank-two tropical Grassmannian* `TGr_k(2, ι) ⊆ (Sym2OffDiag ι → ℝ)` in the max-plus
convention, defined via `MvPolynomial.tropVariety` of `pluckerTwoIdeal k ι`. -/
def tropicalGrassmannianTwo (k : Type*) [CommRing k] (ι : Type*) [LinearOrder ι] :
    Set (Sym2OffDiag ι → ℝ) :=
  {w | toMaxTropicalDual w ∈
    MvPolynomial.tropVariety (MaxTropical (WithBot ℝ))ᵒᵈ (pluckerTwoIdeal k ι)}

theorem tropicalGrassmannianTwo_def (k : Type*) [CommRing k] (ι : Type*) [LinearOrder ι] :
    tropicalGrassmannianTwo k ι =
      {w | toMaxTropicalDual w ∈
        MvPolynomial.tropVariety (MaxTropical (WithBot ℝ))ᵒᵈ (pluckerTwoIdeal k ι)} := by rfl

@[simp, grind =]
theorem mem_tropicalGrassmannianTwo_iff {k : Type*} [CommRing k] {ι : Type*} [LinearOrder ι]
    {w : Sym2OffDiag ι → ℝ} :
    w ∈ tropicalGrassmannianTwo k ι ↔
      toMaxTropicalDual w ∈
        MvPolynomial.tropVariety (MaxTropical (WithBot ℝ))ᵒᵈ (pluckerTwoIdeal k ι) := by
  rw [tropicalGrassmannianTwo_def, Set.mem_ofPred_eq]

private theorem toMaxTropicalDual_mul_eq {r s : ℝ} :
    (OrderDual.toDual (MaxTropical.trop (↑r : WithBot ℝ)) : (MaxTropical (WithBot ℝ))ᵒᵈ) *
      OrderDual.toDual (MaxTropical.trop (↑s : WithBot ℝ)) =
      OrderDual.toDual (MaxTropical.trop (↑(r + s) : WithBot ℝ)) := by
  apply OrderDual.ofDual.injective; apply MaxTropical.untrop_injective; simp [WithBot.coe_add]

private theorem toMaxTropicalDual_le_iff {r s : ℝ} :
    (OrderDual.toDual (MaxTropical.trop (↑r : WithBot ℝ)) : (MaxTropical (WithBot ℝ))ᵒᵈ) ≤
      OrderDual.toDual (MaxTropical.trop (↑s : WithBot ℝ)) ↔ s ≤ r := by
  change MaxTropical.trop (↑s : WithBot ℝ) ≤ MaxTropical.trop (↑r : WithBot ℝ) ↔ s ≤ r
  rw [← MaxTropical.untrop_le_iff, MaxTropical.untrop_trop, MaxTropical.untrop_trop,
    WithBot.coe_le_coe]

private theorem coeff_X_mul_X {R σ : Type*} [CommRing R] [DecidableEq (σ →₀ ℕ)] (a b : σ)
    (m : σ →₀ ℕ) :
    (X a * X b : MvPolynomial σ R).coeff m =
      if m = Finsupp.single a 1 + Finsupp.single b 1 then 1 else 0 := by
  classical
  have hmon : (X a * X b : MvPolynomial σ R) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
  rw [hmon, coeff_monomial]; congr 1

/-- Bending-locus characterization of `pluckerTwoQuadric` on finite real weights over any
nontrivial commutative ring `k`: `toMaxTropicalDual w` lies in the tropical bending locus of
`pluckerTwoQuadric k hij hjl hlm` if and only if the maximum of the three Plücker sums is attained
at least twice. -/
theorem mem_tropBendingLocus_pluckerTwoQuadric_iff (k : Type*) [CommRing k] [Nontrivial k]
    {ι : Type*} [LinearOrder ι] {w : Sym2OffDiag ι → ℝ} {i j l m : ι}
    (hij : i < j) (hjl : j < l) (hlm : l < m) :
    toMaxTropicalDual w ∈
        tropBendingLocus (MaxTropical (WithBot ℝ))ᵒᵈ (pluckerTwoQuadric k hij hjl hlm) ↔
      let s₁ := w (sym2OffDiagMk hij.ne) + w (sym2OffDiagMk hlm.ne)
      let s₂ := w (sym2OffDiagMk (hij.trans hjl).ne) + w (sym2OffDiagMk (hjl.trans hlm).ne)
      let s₃ := w (sym2OffDiagMk (hij.trans (hjl.trans hlm)).ne) + w (sym2OffDiagMk hjl.ne)
      s₁ ≤ max s₂ s₃ ∧ s₂ ≤ max s₁ s₃ ∧ s₃ ≤ max s₁ s₂ := by
  classical
  have hil := hij.trans hjl; have him := hil.trans hlm; have hjm := hjl.trans hlm
  set e₁₂ := sym2OffDiagMk hij.ne; set e₃₄ := sym2OffDiagMk hlm.ne
  set e₁₃ := sym2OffDiagMk hil.ne; set e₂₄ := sym2OffDiagMk hjm.ne
  set e₁₄ := sym2OffDiagMk him.ne; set e₂₃ := sym2OffDiagMk hjl.ne
  set m₁ : Sym2OffDiag ι →₀ ℕ := Finsupp.single e₁₂ 1 + Finsupp.single e₃₄ 1
  set m₂ : Sym2OffDiag ι →₀ ℕ := Finsupp.single e₁₃ 1 + Finsupp.single e₂₄ 1
  set m₃ : Sym2OffDiag ι →₀ ℕ := Finsupp.single e₁₄ 1 + Finsupp.single e₂₃ 1
  have he12_34 : e₁₂ ≠ e₃₄ := fun h ↦ hil.ne ((sym2OffDiagMk_eq_iff_of_lt hij hlm).mp h).1
  have he12_13 : e₁₂ ≠ e₁₃ := fun h ↦ hjl.ne ((sym2OffDiagMk_eq_iff_of_lt hij hil).mp h).2
  have he12_24 : e₁₂ ≠ e₂₄ := fun h ↦ hij.ne ((sym2OffDiagMk_eq_iff_of_lt hij hjm).mp h).1
  have he12_14 : e₁₂ ≠ e₁₄ := fun h ↦ hjm.ne ((sym2OffDiagMk_eq_iff_of_lt hij him).mp h).2
  have he12_23 : e₁₂ ≠ e₂₃ := fun h ↦ hij.ne ((sym2OffDiagMk_eq_iff_of_lt hij hjl).mp h).1
  have he13_24 : e₁₃ ≠ e₂₄ := fun h ↦ hij.ne ((sym2OffDiagMk_eq_iff_of_lt hil hjm).mp h).1
  have he13_14 : e₁₃ ≠ e₁₄ := fun h ↦ hlm.ne ((sym2OffDiagMk_eq_iff_of_lt hil him).mp h).2
  have he13_23 : e₁₃ ≠ e₂₃ := fun h ↦ hij.ne ((sym2OffDiagMk_eq_iff_of_lt hil hjl).mp h).1
  have hm12 : m₁ ≠ m₂ := fun h ↦ by
    have h' := Finsupp.ext_iff.mp h e₁₂
    simp [m₁, m₂, he12_34.symm, he12_13.symm, he12_24.symm] at h'
  have hm13 : m₁ ≠ m₃ := fun h ↦ by
    have h' := Finsupp.ext_iff.mp h e₁₂
    simp [m₁, m₃, he12_34.symm, he12_14.symm, he12_23.symm] at h'
  have hm23 : m₂ ≠ m₃ := fun h ↦ by
    have h' := Finsupp.ext_iff.mp h e₁₃
    simp [m₂, m₃, he13_24.symm, he13_14.symm, he13_23.symm] at h'
  have hsupp : (pluckerTwoQuadric k hij hjl hlm).support = {m₁, m₂, m₃} := by
    ext n
    rw [mem_support_iff, pluckerTwoQuadric_def, AddMonoidAlgebra.coeff_add, add_apply,
      AddMonoidAlgebra.coeff_sub, sub_apply, coeff_X_mul_X e₁₂ e₃₄, coeff_X_mul_X e₁₃ e₂₄,
      coeff_X_mul_X e₁₄ e₂₃, show Finsupp.single e₁₂ 1 + Finsupp.single e₃₄ 1 = m₁ from rfl,
      show Finsupp.single e₁₃ 1 + Finsupp.single e₂₄ 1 = m₂ from rfl,
      show Finsupp.single e₁₄ 1 + Finsupp.single e₂₃ 1 = m₃ from rfl,
      Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    by_cases hn1 : n = m₁
    · subst hn1; simp [hm12, hm13]
    · by_cases hn2 : n = m₂
      · subst hn2; simp [hm12.symm, hm23]
      · by_cases hn3 : n = m₃
        · subst hn3; simp [hm13.symm, hm23.symm]
        · simp [hn1, hn2, hn3]
  have heval : ∀ a b : Sym2OffDiag ι,
      tropMonomialEval (toMaxTropicalDual w) (Finsupp.single a 1 + Finsupp.single b 1) =
        OrderDual.toDual (MaxTropical.trop (↑(w a + w b) : WithBot ℝ)) := fun a b ↦ by
    rw [tropMonomialEval_add, tropMonomialEval_single, tropMonomialEval_single, pow_one, pow_one,
      toMaxTropicalDual_apply, toMaxTropicalDual_apply, toMaxTropicalDual_mul_eq]
  have heval1 := heval e₁₂ e₃₄; have heval2 := heval e₁₃ e₂₄; have heval3 := heval e₁₄ e₂₃
  have hne0 : ∀ r : ℝ,
      (OrderDual.toDual (MaxTropical.trop (↑r : WithBot ℝ)) : (MaxTropical (WithBot ℝ))ᵒᵈ) ≠ 0 :=
    fun r hr ↦ by
      have h1 : MaxTropical.trop (↑r : WithBot ℝ) = 0 := OrderDual.ofDual.injective hr
      exact WithBot.coe_ne_bot (congrArg MaxTropical.untrop h1)
  have hmem3 : ∀ {n}, n ∈ ({m₁, m₂, m₃} : Finset _) ↔ n = m₁ ∨ n = m₂ ∨ n = m₃ := by simp
  rw [mem_tropBendingLocus_iff_zero_or_exists_ne_le, hsupp]
  dsimp only
  constructor
  · intro hall
    refine ⟨?_, ?_, ?_⟩
    · rcases hall m₁ (by simp) with h0 | ⟨n, hn, hnm, hle⟩
      · exact absurd h0 (heval1 ▸ hne0 _)
      · rcases hmem3.mp hn with rfl | rfl | rfl
        · exact absurd rfl hnm
        · exact (toMaxTropicalDual_le_iff.mp (heval1 ▸ heval2 ▸ hle)).trans (le_max_left _ _)
        · exact (toMaxTropicalDual_le_iff.mp (heval1 ▸ heval3 ▸ hle)).trans (le_max_right _ _)
    · rcases hall m₂ (by simp) with h0 | ⟨n, hn, hnm, hle⟩
      · exact absurd h0 (heval2 ▸ hne0 _)
      · rcases hmem3.mp hn with rfl | rfl | rfl
        · exact (toMaxTropicalDual_le_iff.mp (heval2 ▸ heval1 ▸ hle)).trans (le_max_left _ _)
        · exact absurd rfl hnm
        · exact (toMaxTropicalDual_le_iff.mp (heval2 ▸ heval3 ▸ hle)).trans (le_max_right _ _)
    · rcases hall m₃ (by simp) with h0 | ⟨n, hn, hnm, hle⟩
      · exact absurd h0 (heval3 ▸ hne0 _)
      · rcases hmem3.mp hn with rfl | rfl | rfl
        · exact (toMaxTropicalDual_le_iff.mp (heval3 ▸ heval1 ▸ hle)).trans (le_max_left _ _)
        · exact (toMaxTropicalDual_le_iff.mp (heval3 ▸ heval2 ▸ hle)).trans (le_max_right _ _)
        · exact absurd rfl hnm
  · rintro ⟨h1, h2, h3⟩ n hn
    right
    rcases hmem3.mp hn with rfl | rfl | rfl
    · exact (le_max_iff.mp h1).elim
        (fun h ↦ ⟨m₂, by simp, hm12.symm, heval1 ▸ heval2 ▸ toMaxTropicalDual_le_iff.mpr h⟩)
        (fun h ↦ ⟨m₃, by simp, hm13.symm, heval1 ▸ heval3 ▸ toMaxTropicalDual_le_iff.mpr h⟩)
    · exact (le_max_iff.mp h2).elim
        (fun h ↦ ⟨m₁, by simp, hm12, heval2 ▸ heval1 ▸ toMaxTropicalDual_le_iff.mpr h⟩)
        (fun h ↦ ⟨m₃, by simp, hm23.symm, heval2 ▸ heval3 ▸ toMaxTropicalDual_le_iff.mpr h⟩)
    · exact (le_max_iff.mp h3).elim
        (fun h ↦ ⟨m₁, by simp, hm13, heval3 ▸ heval1 ▸ toMaxTropicalDual_le_iff.mpr h⟩)
        (fun h ↦ ⟨m₂, by simp, hm23, heval3 ▸ heval2 ▸ toMaxTropicalDual_le_iff.mpr h⟩)

/-- Over any nontrivial commutative ring `k`, every vector `w ∈ tropicalGrassmannianTwo k ι`
satisfies the four-point tropical Plücker condition for all `i < j < l < m`. -/
theorem fourPoint_of_mem_tropicalGrassmannianTwo {k : Type*} [CommRing k] [Nontrivial k]
    {ι : Type*} [LinearOrder ι] {w : Sym2OffDiag ι → ℝ}
    (hw : w ∈ tropicalGrassmannianTwo k ι) {i j l m : ι}
    (hij : i < j) (hjl : j < l) (hlm : l < m) :
    let s₁ := w (sym2OffDiagMk hij.ne) + w (sym2OffDiagMk hlm.ne)
    let s₂ := w (sym2OffDiagMk (hij.trans hjl).ne) + w (sym2OffDiagMk (hjl.trans hlm).ne)
    let s₃ := w (sym2OffDiagMk (hij.trans (hjl.trans hlm)).ne) + w (sym2OffDiagMk hjl.ne)
    s₁ ≤ max s₂ s₃ ∧ s₂ ≤ max s₁ s₃ ∧ s₃ ≤ max s₁ s₂ :=
  (mem_tropBendingLocus_pluckerTwoQuadric_iff k hij hjl hlm).mp
    (mem_tropVariety_iff.mp (mem_tropicalGrassmannianTwo_iff.mp hw) _
      (pluckerTwoQuadric_mem_pluckerTwoIdeal k hij hjl hlm))

/-! ### Equivalence of Ordered and Unordered Four-Point Conditions -/

private theorem fin_four_fourPoint_perm {d : Fin 4 → Fin 4 → ℝ} (hd : ∀ x y, d x y = d y x)
    (h1 : d 0 1 + d 2 3 ≤ max (d 0 2 + d 1 3) (d 0 3 + d 1 2))
    (h2 : d 0 2 + d 1 3 ≤ max (d 0 1 + d 2 3) (d 0 3 + d 1 2))
    (h3 : d 0 3 + d 1 2 ≤ max (d 0 1 + d 2 3) (d 0 2 + d 1 3))
    {p q r t : Fin 4} (hpq : p ≠ q) (hpr : p ≠ r) (hpt : p ≠ t)
    (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t) :
    d p q + d r t ≤ max (d p r + d q t) (d p t + d q r) := by
  have hd10 := hd 1 0; have hd20 := hd 2 0; have hd30 := hd 3 0
  have hd21 := hd 2 1; have hd31 := hd 3 1; have hd32 := hd 3 2
  have hs1 : d 2 3 + d 0 1 = d 0 1 + d 2 3 := add_comm _ _
  have hs2 : d 1 3 + d 0 2 = d 0 2 + d 1 3 := add_comm _ _
  have hs3 : d 1 2 + d 0 3 = d 0 3 + d 1 2 := add_comm _ _
  have h1' := max_comm (d 0 2 + d 1 3) (d 0 3 + d 1 2) ▸ h1
  have h2' := max_comm (d 0 1 + d 2 3) (d 0 3 + d 1 2) ▸ h2
  have h3' := max_comm (d 0 1 + d 2 3) (d 0 2 + d 1 3) ▸ h3
  have hf2 : ∀ h, (⟨2, h⟩ : Fin 4) = 2 := fun _ ↦ rfl
  have hf3 : ∀ h, (⟨3, h⟩ : Fin 4) = 3 := fun _ ↦ rfl
  fin_cases p <;> fin_cases q <;> (try exact absurd rfl hpq) <;>
    fin_cases r <;> (try exact absurd rfl hpr) <;> (try exact absurd rfl hqr) <;>
    fin_cases t <;> (try exact absurd rfl hpt) <;> (try exact absurd rfl hqt) <;>
    (try exact absurd rfl hrt) <;> dsimp only <;>
    rw [Fin.zero_eta, Fin.mk_one, hf2, hf3] <;>
    (try rw [hd10]) <;> (try rw [hd20]) <;> (try rw [hd30]) <;>
    (try rw [hd21]) <;> (try rw [hd31]) <;> (try rw [hd32]) <;>
    (try rw [hs1]) <;> (try rw [hs2]) <;> (try rw [hs3]) <;>
    (first | exact h1 | exact h1' | exact h2 | exact h2' | exact h3 | exact h3')

private theorem pairwise_fourPoint_iff_ordered {ι : Type*} [LinearOrder ι]
    {w : Sym2OffDiag ι → ℝ} :
    (∀ {i j l m : ι} (hij : i < j) (hjl : j < l) (hlm : l < m),
      let s₁ := w (sym2OffDiagMk hij.ne) + w (sym2OffDiagMk hlm.ne)
      let s₂ := w (sym2OffDiagMk (hij.trans hjl).ne) + w (sym2OffDiagMk (hjl.trans hlm).ne)
      let s₃ := w (sym2OffDiagMk (hij.trans (hjl.trans hlm)).ne) + w (sym2OffDiagMk hjl.ne)
      s₁ ≤ max s₂ s₃ ∧ s₂ ≤ max s₁ s₃ ∧ s₃ ≤ max s₁ s₂) ↔
    (∀ i j l m : ι, i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      sym2OffDiagExtend w i j + sym2OffDiagExtend w l m ≤
        max (sym2OffDiagExtend w i l + sym2OffDiagExtend w j m)
          (sym2OffDiagExtend w i m + sym2OffDiagExtend w j l)) := by
  constructor
  · intro hord a b c d hab hac had hbc hbd hcd
    let s : Finset ι := {a, b, c, d}
    let f : Fin 4 ≃o s := s.orderIsoOfFin (by simp [s, hab, hac, had, hbc, hbd, hcd])
    have hf01 : (f 0 : ι) < f 1 := f.strictMono (by decide : (0 : Fin 4) < 1)
    have hf12 : (f 1 : ι) < f 2 := f.strictMono (by decide : (1 : Fin 4) < 2)
    have hf23 : (f 2 : ι) < f 3 := f.strictMono (by decide : (2 : Fin 4) < 3)
    obtain ⟨h1, h2, h3⟩ := hord hf01 hf12 hf23
    let d4 : Fin 4 → Fin 4 → ℝ := fun x y ↦ sym2OffDiagExtend w (f x) (f y)
    have hd_lt : ∀ {u v : Fin 4} (huv : (f u : ι) < f v), d4 u v = w (sym2OffDiagMk huv.ne) :=
      fun huv ↦ sym2OffDiagExtend_of_ne w huv.ne
    let pa : Fin 4 := f.symm ⟨a, by simp [s]⟩; let pb : Fin 4 := f.symm ⟨b, by simp [s]⟩
    let pc : Fin 4 := f.symm ⟨c, by simp [s]⟩; let pd : Fin 4 := f.symm ⟨d, by simp [s]⟩
    have hfa : (f pa : ι) = a := congrArg Subtype.val (f.apply_symm_apply _)
    have hfb : (f pb : ι) = b := congrArg Subtype.val (f.apply_symm_apply _)
    have hfc : (f pc : ι) = c := congrArg Subtype.val (f.apply_symm_apply _)
    have hfd : (f pd : ι) = d := congrArg Subtype.val (f.apply_symm_apply _)
    have key := fin_four_fourPoint_perm (fun x y ↦ sym2OffDiagExtend_comm w (f x) (f y))
      (by rwa [← hd_lt hf01, ← hd_lt hf23, ← hd_lt (hf01.trans hf12), ← hd_lt (hf12.trans hf23),
        ← hd_lt (hf01.trans (hf12.trans hf23)), ← hd_lt hf12] at h1)
      (by rwa [← hd_lt hf01, ← hd_lt hf23, ← hd_lt (hf01.trans hf12), ← hd_lt (hf12.trans hf23),
        ← hd_lt (hf01.trans (hf12.trans hf23)), ← hd_lt hf12] at h2)
      (by rwa [← hd_lt hf01, ← hd_lt hf23, ← hd_lt (hf01.trans hf12), ← hd_lt (hf12.trans hf23),
        ← hd_lt (hf01.trans (hf12.trans hf23)), ← hd_lt hf12] at h3)
      (fun h ↦ hab (hfa ▸ hfb ▸ congrArg (fun x ↦ (f x : ι)) h))
      (fun h ↦ hac (hfa ▸ hfc ▸ congrArg (fun x ↦ (f x : ι)) h))
      (fun h ↦ had (hfa ▸ hfd ▸ congrArg (fun x ↦ (f x : ι)) h))
      (fun h ↦ hbc (hfb ▸ hfc ▸ congrArg (fun x ↦ (f x : ι)) h))
      (fun h ↦ hbd (hfb ▸ hfd ▸ congrArg (fun x ↦ (f x : ι)) h))
      (fun h ↦ hcd (hfc ▸ hfd ▸ congrArg (fun x ↦ (f x : ι)) h))
    simpa only [d4, hfa, hfb, hfc, hfd] using key
  · intro hpair i j l m hij hjl hlm
    have hil := hij.trans hjl; have him := hil.trans hlm; have hjm := hjl.trans hlm
    dsimp only
    rw [← sym2OffDiagExtend_of_ne w hij.ne, ← sym2OffDiagExtend_of_ne w hlm.ne,
      ← sym2OffDiagExtend_of_ne w hil.ne, ← sym2OffDiagExtend_of_ne w hjm.ne,
      ← sym2OffDiagExtend_of_ne w him.ne, ← sym2OffDiagExtend_of_ne w hjl.ne]
    refine ⟨hpair i j l m hij.ne hil.ne him.ne hjl.ne hjm.ne hlm.ne, ?_, ?_⟩
    · simpa only [sym2OffDiagExtend_comm w l j] using
        hpair i l j m hil.ne hij.ne him.ne hjl.ne.symm hlm.ne hjm.ne
    · simpa only [sym2OffDiagExtend_comm w m l, sym2OffDiagExtend_comm w m j] using
        hpair i m j l him.ne hij.ne hil.ne hjm.ne.symm hlm.ne.symm hjl.ne

/-! ### Max-Degree Tropical Valuation on `AddMonoidAlgebra k ℝ` and Ultrametric Lift -/

private noncomputable def addMonoidAlgebraMaxSup {k : Type*} [Field k]
    (f : AddMonoidAlgebra k ℝ) : WithBot ℝ :=
  f.coeff.support.sup fun x : ℝ ↦ (↑x : WithBot ℝ)

private theorem addMonoidAlgebraMaxSup_zero {k : Type*} [Field k] :
    addMonoidAlgebraMaxSup (0 : AddMonoidAlgebra k ℝ) = ⊥ := by
  simp [addMonoidAlgebraMaxSup]

private theorem addMonoidAlgebraMaxSup_eq_coe_max' {k : Type*} [Field k]
    {f : AddMonoidAlgebra k ℝ} (hf : f.coeff.support.Nonempty) :
    addMonoidAlgebraMaxSup f = ↑(f.coeff.support.max' hf) := by
  apply le_antisymm
  · exact Finset.sup_le fun x hx ↦ WithBot.coe_le_coe.mpr (Finset.le_max' f.coeff.support x hx)
  · exact Finset.le_sup (f := fun x : ℝ ↦ (↑x : WithBot ℝ))
      (Finset.max'_mem f.coeff.support hf)

private theorem addMonoidAlgebraMaxSup_mul {k : Type*} [Field k] (f g : AddMonoidAlgebra k ℝ) :
    addMonoidAlgebraMaxSup (f * g) = addMonoidAlgebraMaxSup f + addMonoidAlgebraMaxSup g := by
  classical
  by_cases hf : f = 0
  · subst hf; simp [addMonoidAlgebraMaxSup_zero]
  · by_cases hg : g = 0
    · subst hg; simp [addMonoidAlgebraMaxSup_zero]
    · have hfs : f.coeff.support.Nonempty :=
        Finsupp.support_nonempty_iff.mpr fun h ↦ hf (AddMonoidAlgebra.ext (h.trans rfl))
      have hgs : g.coeff.support.Nonempty :=
        Finsupp.support_nonempty_iff.mpr fun h ↦ hg (AddMonoidAlgebra.ext (h.trans rfl))
      set a := f.coeff.support.max' hfs; set b := g.coeff.support.max' hgs
      rw [addMonoidAlgebraMaxSup_eq_coe_max' hfs, addMonoidAlgebraMaxSup_eq_coe_max' hgs,
        ← WithBot.coe_add]
      apply le_antisymm
      · refine Finset.sup_le fun x hx ↦ ?_
        rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at hx
        obtain ⟨x₁, hx₁, hsum₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        obtain ⟨x₂, hx₂, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum₂
        by_cases heq : x₁ + x₂ = x
        · subst heq
          exact WithBot.coe_le_coe.mpr (add_le_add (Finset.le_max' f.coeff.support x₁ hx₁)
            (Finset.le_max' g.coeff.support x₂ hx₂))
        · exact absurd (ite_eq_right_iff.mpr fun h ↦ absurd h heq) hterm
      · have hab_mem : a + b ∈ (f * g).coeff.support := by
          rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single a]
          · rw [Finsupp.sum_eq_single b]
            · simp only [ite_true]
              exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem f.coeff.support hfs))
                (Finsupp.mem_support_iff.mp (Finset.max'_mem g.coeff.support hgs))
            · intro y hy hyb
              have hlt := lt_of_le_of_ne (Finset.le_max' _ y (Finsupp.mem_support_iff.mpr hy)) hyb
              exact ite_eq_right_iff.mpr fun heq ↦ absurd heq (by linarith)
            · exact fun h ↦ absurd h (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hgs))
          · intro x hx hxa
            have hlt := lt_of_le_of_ne (Finset.le_max' _ x (Finsupp.mem_support_iff.mpr hx)) hxa
            refine Finset.sum_eq_zero fun y hy ↦ ?_
            have hle := Finset.le_max' g.coeff.support y hy
            exact ite_eq_right_iff.mpr fun heq ↦ absurd heq (by linarith)
          · exact fun h ↦ absurd h (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hfs))
        exact Finset.le_sup (f := fun x : ℝ ↦ (↑x : WithBot ℝ)) hab_mem

private noncomputable def addMonoidAlgebraMaxValuation (k : Type*) [Field k] :
    TropicalValuation k (AddMonoidAlgebra k ℝ) (MaxTropical (WithBot ℝ))ᵒᵈ where
  toFun f := OrderDual.toDual (MaxTropical.trop (addMonoidAlgebraMaxSup f))
  map_zero' := by rw [addMonoidAlgebraMaxSup_zero]; rfl
  add_le_map_add' f g := by
    classical
    change MaxTropical.trop (addMonoidAlgebraMaxSup (f + g)) ≤
      MaxTropical.trop (addMonoidAlgebraMaxSup f) + MaxTropical.trop (addMonoidAlgebraMaxSup g)
    rw [← MaxTropical.untrop_le_iff, MaxTropical.untrop_add, MaxTropical.untrop_trop,
      MaxTropical.untrop_trop, MaxTropical.untrop_trop]
    change (f + g).coeff.support.sup _ ≤ f.coeff.support.sup _ ⊔ g.coeff.support.sup _
    rw [← Finset.sup_union, AddMonoidAlgebra.coeff_add]
    exact Finset.sup_mono Finsupp.support_add
  map_smul_ne_zero' {c} hc f := by
    change OrderDual.toDual (MaxTropical.trop ((c • f).coeff.support.sup _)) = _
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.support_smul_eq hc]; rfl
  map_one' := by
    have hsupp : (1 : AddMonoidAlgebra k ℝ).coeff.support = {0} := by
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single]
      exact Finsupp.support_single 0 one_ne_zero
    change OrderDual.toDual (MaxTropical.trop (addMonoidAlgebraMaxSup 1)) = 1
    rw [addMonoidAlgebraMaxSup, hsupp, Finset.sup_singleton]; rfl
  map_mul' f g := by
    apply OrderDual.ofDual.injective; apply MaxTropical.untrop_injective
    simp [addMonoidAlgebraMaxSup_mul]

private theorem addMonoidAlgebraMaxValuation_single_one (k : Type*) [Field k] (r : ℝ) :
    addMonoidAlgebraMaxValuation k (AddMonoidAlgebra.single r 1) =
      OrderDual.toDual (MaxTropical.trop (↑r : WithBot ℝ)) := by
  have hsupp : (AddMonoidAlgebra.single r (1 : k)).coeff.support = {r} := by
    rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.support_single r one_ne_zero
  change OrderDual.toDual
    (MaxTropical.trop ((AddMonoidAlgebra.single r (1 : k)).coeff.support.sup _)) = _
  rw [hsupp, Finset.sup_singleton]

private theorem mem_tropicalGrassmannianTwo_of_aeval {k : Type*} [Field k]
    {ι : Type*} [LinearOrder ι] {w : Sym2OffDiag ι → ℝ}
    (b : Fin 2 × ι → AddMonoidAlgebra k ℝ)
    (hb : ∀ {i j : ι} (hij : i < j),
      addMonoidAlgebraMaxValuation k (aeval b (pluckerTwoGen k (sym2OffDiagMk hij.ne))) =
        OrderDual.toDual (MaxTropical.trop (↑(w (sym2OffDiagMk hij.ne)) : WithBot ℝ))) :
    w ∈ tropicalGrassmannianTwo k ι := by
  let v := addMonoidAlgebraMaxValuation k
  let c : Sym2OffDiag ι → AddMonoidAlgebra k ℝ := fun e ↦ aeval b (pluckerTwoGen k e)
  have hker : pluckerTwoIdeal k ι ≤ RingHom.ker (aeval c).toRingHom := by
    intro p hp
    have hcomp : aeval c = (aeval b).comp (pluckerTwoEval k ι) := by ext e; simp [c]
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hcomp, AlgHom.comp_apply,
      mem_pluckerTwoIdeal_iff.mp hp, map_zero]
  have hvc : (fun e ↦ v (c e)) = toMaxTropicalDual w := by
    funext e; obtain ⟨i, j, hij, rfl⟩ := exists_lt_eq_sym2OffDiagMk e; exact hb hij
  rw [mem_tropicalGrassmannianTwo_iff, ← hvc]
  exact tropVariety_antitone _ hker (v.mem_tropVariety_ker_aeval c)

private theorem mem_tropicalGrassmannianTwo_of_pairwise_fourPoint
    (k : Type*) [Field k] [CharZero k] {ι : Type*} [Finite ι] [LinearOrder ι]
    {w : Sym2OffDiag ι → ℝ}
    (hw : ∀ i j l m : ι, i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
      sym2OffDiagExtend w i j + sym2OffDiagExtend w l m ≤
        max (sym2OffDiagExtend w i l + sym2OffDiagExtend w j m)
          (sym2OffDiagExtend w i m + sym2OffDiagExtend w j l)) :
    w ∈ tropicalGrassmannianTwo k ι := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let v := addMonoidAlgebraMaxValuation k
  rcases isEmpty_or_nonempty ι with hemp | hne
  · exact mem_tropicalGrassmannianTwo_of_aeval (fun p ↦ (hemp.false p.2).elim)
      fun {i} _ _ ↦ (hemp.false i).elim
  · obtain ⟨r⟩ := hne
    let wSym : ι → ι → ℝ := sym2OffDiagExtend w
    let rawVal : ι × ι → ℝ := fun p ↦ wSym p.1 r + wSym p.2 r - wSym p.1 p.2
    let C : ℝ := (Finset.univ : Finset (ι × ι)).inf' ⟨(r, r), Finset.mem_univ _⟩ rawVal
    have hC_le : ∀ x y : ι, C ≤ wSym x r + wSym y r - wSym x y := fun x y ↦
      Finset.inf'_le rawVal (Finset.mem_univ (x, y))
    let a : ι → ℝ := fun i ↦ if i = r then C else wSym i r
    let u : ι → ι → ℝ := fun i j ↦ (a i + a j - wSym i j) / 2
    have hu_comm : ∀ i j : ι, u i j = u j i := fun i j ↦ by
      dsimp only [u, wSym]; rw [add_comm (a i) (a j), sym2OffDiagExtend_comm w i j]
    have hu_right_r : ∀ i : ι, i ≠ r → u i r = C / 2 := fun i hir ↦ by
      dsimp only [u, a]; simp only [hir, ↓reduceIte]; ring
    have hu_left_r : ∀ j : ι, j ≠ r → u r j = C / 2 := fun j hjr ↦ by
      rw [hu_comm r j, hu_right_r j hjr]
    have hu_ultra : ∀ {i j l : ι}, i ≠ j → j ≠ l → i ≠ l → min (u i j) (u j l) ≤ u i l := by
      intro i j l hij hjl hil
      by_cases hir : i = r
      · subst hir; rw [hu_left_r j hij.symm, hu_left_r l hil.symm]; exact min_le_left _ _
      · by_cases hlr : l = r
        · subst hlr; rw [hu_right_r j hjl, hu_right_r i hir]; exact min_le_right _ _
        · by_cases hjr : j = r
          · subst hjr; rw [hu_right_r i hir, hu_left_r l hjl.symm, min_self]
            have hbound := hC_le i l
            dsimp only [u, a]; simp only [hir, hlr, ↓reduceIte]; linarith
          · have h4 := hw i l j r hil hij hir hjl.symm hlr hjr
            rw [sym2OffDiagExtend_comm w l j] at h4
            dsimp only [u, a, wSym]; simp only [hir, hjr, hlr, ↓reduceIte]
            exact (le_max_iff.mp h4).elim (fun h ↦ (min_le_left _ _).trans (by linarith))
              (fun h ↦ (min_le_right _ _).trans (by linarith))
    let cls : ℝ → ι → Finset ι := fun s i ↦ Finset.univ.filter fun x ↦ i = x ∨ s < u i x
    have hcls_eq_of_lt : ∀ {s : ℝ} {i j : ι}, s < u i j → cls s i = cls s j := by
      intro s i j hs; ext x
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      have htrans : ∀ {p q : ι}, p = q ∨ s < u p q → (q = x ∨ s < u q x) → p = x ∨ s < u p x := by
        intro p q hpq hqx
        rcases hpq with rfl | hpq'
        · exact hqx
        · rcases hqx with rfl | hqx'
          · exact Or.inr hpq'
          · by_cases hpq_eq : p = q
            · subst hpq_eq; exact Or.inr hqx'
            · by_cases hqx_eq : q = x
              · subst hqx_eq; exact Or.inr hpq'
              · exact (eq_or_ne p x).elim Or.inl fun hpx ↦
                  Or.inr ((lt_min hpq' hqx').trans_le (hu_ultra hpq_eq hqx_eq hpx))
      exact ⟨htrans (Or.inr (hu_comm i j ▸ hs)), htrans (Or.inr hs)⟩
    have hcls_ne_at_u : ∀ {i j : ι}, i ≠ j → cls (u i j) j ≠ cls (u i j) i := by
      intro i j hij heq
      have hj_mem : j ∈ cls (u i j) i := heq ▸ by simp [cls]
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
      exact hj_mem.elim hij (lt_irrefl _)
    let S : Finset ℝ := (Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2).image fun p ↦ u p.1 p.2
    have hu_mem_S : ∀ {i j : ι}, i ≠ j → u i j ∈ S := fun {i j} hij ↦
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
    let eFin := Fintype.equivFin (Finset ι)
    let α : Finset ι → k := fun C_set ↦ (((eFin C_set).val + 1 : ℕ) : k)
    have hα_inj : Function.Injective α := fun C₁ C₂ h ↦
      eFin.injective (Fin.ext (Nat.add_right_cancel (Nat.cast_injective h)))
    let P : ι → AddMonoidAlgebra k ℝ := fun i ↦
      ∑ s ∈ S, AddMonoidAlgebra.single (-2 * s) (α (cls s i))
    have hsum_apply : ∀ (g : ℝ → ℝ →₀ k) (x : ℝ), (∑ s ∈ S, g s) x = ∑ s ∈ S, g s x :=
      fun g x ↦ map_sum (FunLike.evalLinearMap ℕ (ℝ →₀ k) x) g S
    have hval_diff : ∀ {i j : ι}, i ≠ j →
        v (P j - P i) = OrderDual.toDual (MaxTropical.trop (↑(-2 * u i j) : WithBot ℝ)) := by
      intro i j hij
      have hsub_coeff : (P j - P i).coeff =
          ∑ s ∈ S, Finsupp.single (-2 * s) (α (cls s j) - α (cls s i)) := by
        dsimp only [P]
        rw [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
        ext x; simp [Finsupp.single_apply, sub_eq_add_neg]
      have hmem_supp : -2 * u i j ∈ (P j - P i).coeff.support := by
        rw [Finsupp.mem_support_iff, hsub_coeff, hsum_apply, Finset.sum_eq_single (u i j)]
        · rw [Finsupp.single_eq_same]
          exact sub_ne_zero.mpr fun h ↦ hcls_ne_at_u hij (hα_inj h)
        · exact fun s _ hsu ↦ Finsupp.single_eq_of_ne (by intro heq; apply hsu; linarith)
        · exact fun hnot ↦ absurd (hu_mem_S hij) hnot
      have hsup_eq : addMonoidAlgebraMaxSup (P j - P i) = (↑(-2 * u i j) : WithBot ℝ) := by
        apply le_antisymm
        · refine Finset.sup_le fun x hx ↦ ?_
          rw [Finsupp.mem_support_iff, hsub_coeff, hsum_apply] at hx
          obtain ⟨s, _, hsx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
          by_cases heq : -2 * s = x
          · subst heq; rw [Finsupp.single_eq_same] at hsx
            have hnot_lt : ¬ s < u i j := fun hlt ↦ hsx (by rw [hcls_eq_of_lt hlt, sub_self])
            exact WithBot.coe_le_coe.mpr (by linarith [not_lt.mp hnot_lt])
          · exact absurd (Finsupp.single_eq_of_ne (Ne.symm heq)) hsx
        · exact Finset.le_sup (f := fun x : ℝ ↦ (↑x : WithBot ℝ)) hmem_supp
      change OrderDual.toDual (MaxTropical.trop (addMonoidAlgebraMaxSup (P j - P i))) = _
      rw [hsup_eq]
    let M₀ : ι → AddMonoidAlgebra k ℝ := fun i ↦ AddMonoidAlgebra.single (a i) 1
    let M₁ : ι → AddMonoidAlgebra k ℝ := fun i ↦ M₀ i * P i
    refine mem_tropicalGrassmannianTwo_of_aeval (fun p ↦ if p.1 = 0 then M₀ p.2 else M₁ p.2)
      fun {i j} hij ↦ ?_
    have hce : aeval (fun p : Fin 2 × ι ↦ if p.1 = 0 then M₀ p.2 else M₁ p.2)
        (pluckerTwoGen k (sym2OffDiagMk hij.ne)) = (M₀ i * M₀ j) * (P j - P i) := by
      rw [pluckerTwoGen_mk_of_lt hij]
      simp only [map_sub, map_mul, aeval_X, ite_true,
        show (1 : Fin 2) ≠ 0 by decide, ite_false, M₁]
      ring
    rw [hce, v.map_mul, v.map_mul, addMonoidAlgebraMaxValuation_single_one,
      addMonoidAlgebraMaxValuation_single_one, hval_diff hij.ne,
      toMaxTropicalDual_mul_eq, toMaxTropicalDual_mul_eq]
    have hexp : a i + a j + -2 * u i j = w (sym2OffDiagMk hij.ne) := by
      have hw_ij : wSym i j = w (sym2OffDiagMk hij.ne) := sym2OffDiagExtend_of_ne w hij.ne
      dsimp only [u]; linarith
    rw [hexp]

/-! ### Main Speyer–Sturmfels Theorem, Corollaries, and `Fin 4` Witnesses -/

/-- **Speyer–Sturmfels Four-Point Characterization of the Rank-Two Tropical Grassmannian**:
over any characteristic-zero field `k` and finite linearly ordered index type `ι`, a real weight
vector `w : Sym2OffDiag ι → ℝ` belongs to `tropicalGrassmannianTwo k ι` if and only if for every
strictly increasing quadruple `i < j < l < m` in `ι`, the maximum among
`w {i, j} + w {l, m}`, `w {i, l} + w {j, m}`, and `w {i, m} + w {j, l}` is attained at least
twice. -/
theorem mem_tropicalGrassmannianTwo_iff_fourPoint
    (k : Type*) [Field k] [CharZero k] {ι : Type*} [Finite ι] [LinearOrder ι]
    {w : Sym2OffDiag ι → ℝ} :
    w ∈ tropicalGrassmannianTwo k ι ↔
      ∀ {i j l m : ι} (hij : i < j) (hjl : j < l) (hlm : l < m),
        let s₁ := w (sym2OffDiagMk hij.ne) + w (sym2OffDiagMk hlm.ne)
        let s₂ := w (sym2OffDiagMk (hij.trans hjl).ne) + w (sym2OffDiagMk (hjl.trans hlm).ne)
        let s₃ := w (sym2OffDiagMk (hij.trans (hjl.trans hlm)).ne) + w (sym2OffDiagMk hjl.ne)
        s₁ ≤ max s₂ s₃ ∧ s₂ ≤ max s₁ s₃ ∧ s₃ ≤ max s₁ s₂ :=
  ⟨fun hw _ _ _ _ hij hjl hlm ↦ fourPoint_of_mem_tropicalGrassmannianTwo hw hij hjl hlm,
    fun hord ↦ mem_tropicalGrassmannianTwo_of_pairwise_fourPoint k
      (pairwise_fourPoint_iff_ordered.mp hord)⟩

/-- Unordered pairwise-distinct four-point characterization of `tropicalGrassmannianTwo k ι` in
terms of the zero-diagonal symmetric extension `sym2OffDiagExtend w`. -/
theorem mem_tropicalGrassmannianTwo_iff_forall_pairwise_ne
    (k : Type*) [Field k] [CharZero k] {ι : Type*} [Finite ι] [LinearOrder ι]
    {w : Sym2OffDiag ι → ℝ} :
    w ∈ tropicalGrassmannianTwo k ι ↔
      ∀ i j l m : ι, i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
        sym2OffDiagExtend w i j + sym2OffDiagExtend w l m ≤
          max (sym2OffDiagExtend w i l + sym2OffDiagExtend w j m)
            (sym2OffDiagExtend w i m + sym2OffDiagExtend w j l) := by
  rw [mem_tropicalGrassmannianTwo_iff_fourPoint, pairwise_fourPoint_iff_ordered]

/-- On finite real weight vectors `w : Sym2OffDiag ι → ℝ` over a characteristic-zero field `k` and
finite linearly ordered `ι`, the three-term Plücker quadrics cut out `tropicalGrassmannianTwo k ι`
inside the tropical torus. -/
theorem mem_tropicalGrassmannianTwo_iff_forall_pluckerTwoQuadric
    (k : Type*) [Field k] [CharZero k] {ι : Type*} [Finite ι] [LinearOrder ι]
    {w : Sym2OffDiag ι → ℝ} :
    w ∈ tropicalGrassmannianTwo k ι ↔
      ∀ {i j l m : ι} (hij : i < j) (hjl : j < l) (hlm : l < m),
        toMaxTropicalDual w ∈
          tropBendingLocus (MaxTropical (WithBot ℝ))ᵒᵈ (pluckerTwoQuadric k hij hjl hlm) := by
  rw [mem_tropicalGrassmannianTwo_iff_fourPoint]
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun l ↦ forall_congr' fun m ↦
    forall_congr' fun hij ↦ forall_congr' fun hjl ↦ forall_congr' fun hlm ↦
      (mem_tropBendingLocus_pluckerTwoQuadric_iff k hij hjl hlm).symm

/-- Ground-field invariance of `tropicalGrassmannianTwo` across characteristic-zero fields: for
any characteristic-zero fields `k₁` and `k₂` and finite linearly ordered `ι`,
`tropicalGrassmannianTwo k₁ ι = tropicalGrassmannianTwo k₂ ι`. -/
theorem tropicalGrassmannianTwo_eq_of_charZero
    (k₁ k₂ : Type*) [Field k₁] [CharZero k₁] [Field k₂] [CharZero k₂]
    (ι : Type*) [Finite ι] [LinearOrder ι] :
    tropicalGrassmannianTwo k₁ ι = tropicalGrassmannianTwo k₂ ι := by
  ext w
  rw [mem_tropicalGrassmannianTwo_iff_fourPoint k₁, mem_tropicalGrassmannianTwo_iff_fourPoint k₂]

/-- Bridge criterion for symmetric two-argument functions `d : ι → ι → ℝ`: the off-diagonal
restriction `sym2OffDiagRestrict d hd` belongs to `tropicalGrassmannianTwo k ι` if and only if `d`
satisfies the four-point tree inequality on all pairwise distinct quadruples in `ι`. -/
theorem sym2OffDiagRestrict_mem_tropicalGrassmannianTwo_iff
    (k : Type*) [Field k] [CharZero k] {ι : Type*} [Finite ι] [LinearOrder ι]
    {d : ι → ι → ℝ} (hd : ∀ i j, d i j = d j i) :
    sym2OffDiagRestrict d hd ∈ tropicalGrassmannianTwo k ι ↔
      ∀ i j l m : ι, i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
        d i j + d l m ≤ max (d i l + d j m) (d i m + d j l) := by
  rw [mem_tropicalGrassmannianTwo_iff_forall_pairwise_ne]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ forall_congr' fun l ↦ forall_congr' fun m ↦
    forall_congr' fun hij ↦ forall_congr' fun hil ↦ forall_congr' fun him ↦
      forall_congr' fun hjl ↦ forall_congr' fun hjm ↦ forall_congr' fun hlm ↦ ?_
  simp only [sym2OffDiagExtend_of_ne _ hij, sym2OffDiagExtend_of_ne _ hlm,
    sym2OffDiagExtend_of_ne _ hil, sym2OffDiagExtend_of_ne _ hjm,
    sym2OffDiagExtend_of_ne _ him, sym2OffDiagExtend_of_ne _ hjl, sym2OffDiagRestrict_mk]

/-- Non-constant tree-split Plücker weight vector on `Fin 4` separating `{0, 1}` from `{2, 3}`,
assigning `0` to `{0, 1}` and `{2, 3}` and `1` to the four cross-pairs. -/
def caterpillarWeightFinFour : Sym2OffDiag (Fin 4) → ℝ :=
  sym2OffDiagRestrict (fun i j : Fin 4 ↦ if (i.val < 2 ↔ j.val < 2) then (0 : ℝ) else 1)
    (fun i j ↦ by simp only [Iff.comm])

@[simp]
theorem caterpillarWeightFinFour_mk {i j : Fin 4} (hij : i ≠ j) :
    caterpillarWeightFinFour (sym2OffDiagMk hij) =
      if (i.val < 2 ↔ j.val < 2) then (0 : ℝ) else 1 := by rfl

/-- Non-vacuity witness on `Fin 4` over `ℚ`: `caterpillarWeightFinFour` is a non-constant weight
vector belonging to `tropicalGrassmannianTwo ℚ (Fin 4)`. -/
theorem caterpillarWeightFinFour_mem_tropicalGrassmannianTwo :
    caterpillarWeightFinFour ∈ tropicalGrassmannianTwo ℚ (Fin 4) ∧
      caterpillarWeightFinFour (sym2OffDiagMk (by decide : (0 : Fin 4) ≠ 1)) ≠
        caterpillarWeightFinFour (sym2OffDiagMk (by decide : (0 : Fin 4) ≠ 2)) := by
  refine ⟨(mem_tropicalGrassmannianTwo_iff_fourPoint ℚ).mpr fun {i j l m} hij hjl hlm ↦ ?_, ?_⟩
  · have hi : i = 0 := Fin.ext (by omega); have hj : j = 1 := Fin.ext (by omega)
    have hl : l = 2 := Fin.ext (by omega); have hm : m = 3 := Fin.ext (by omega)
    subst hi; subst hj; subst hl; subst hm
    dsimp only; simp only [caterpillarWeightFinFour_mk]; norm_num
  · simp only [caterpillarWeightFinFour_mk]; norm_num

/-- Plücker weight vector on `Fin 4` assigning `2` to `{0, 1}` and `0` to the remaining five
off-diagonal pairs, violating the four-point condition with unique maximum `2 > 0`. -/
def singleEdgeWeightFinFour : Sym2OffDiag (Fin 4) → ℝ :=
  sym2OffDiagRestrict (fun i j : Fin 4 ↦ if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (2 : ℝ) else 0)
    (fun i j ↦ by
      simp only [show ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ↔ ((j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0))
        by tauto])

@[simp]
theorem singleEdgeWeightFinFour_mk {i j : Fin 4} (hij : i ≠ j) :
    singleEdgeWeightFinFour (sym2OffDiagMk hij) =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (2 : ℝ) else 0 := by rfl

/-- Non-tautology and sharpness witness on `Fin 4` over `ℚ`: `singleEdgeWeightFinFour` violates
the four-point condition and therefore does not belong to `tropicalGrassmannianTwo ℚ (Fin 4)`. -/
theorem singleEdgeWeightFinFour_notMem_tropicalGrassmannianTwo :
    singleEdgeWeightFinFour ∉ tropicalGrassmannianTwo ℚ (Fin 4) := by
  intro hmem
  have h4 := fourPoint_of_mem_tropicalGrassmannianTwo hmem
    (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)
  dsimp only at h4; simp only [singleEdgeWeightFinFour_mk] at h4; norm_num at h4

end MvPolynomial
