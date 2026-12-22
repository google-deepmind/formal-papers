module

public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular
public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Matrix

/-!
# Projective Two-Weight Codes and Strongly Regular Code Graphs (Calderbank–Kantor)

Develops the Calderbank–Kantor correspondence between projective two-weight linear codes over finite
fields and strongly regular Cayley-type difference graphs on the message space:

1. **Projective column cone and code graph (`Matrix.projectiveColCone`, `Matrix.codeGraph`)**:
   nonzero scalar multiples of the columns of a generator matrix `G : Matrix κ ι F`, equivalence to
   generated `1`-dimensional spans, exact projectivity bridge for `C.IsGeneratorMatrix G`, exact
   cone cardinality `|ι| * (|F| - 1)`, and regularity of `G.codeGraph` of degree
   `K = |ι| * (|F| - 1)` on `N = |F| ^ |κ|` vertices.
2. **Additive characters and Fourier eigenvalues (`Matrix.codeGraphChar`)**:
   orthogonality and Fourier inversion for `χ_a(v) = AddChar.FiniteField.stdAddChar F (a ⬝ᵥ v)`,
   and the exact eigenvalue identity
   `A *ᵥ χ_a = (K - q * hammingNorm (a ᵥ* G)) • χ_a` (with `a ᵥ* G ∈ C` and `a ≠ 0 → a ᵥ* G ≠ 0`
   under `LinearIndependent F G.row`).
3. **Forward Calderbank–Kantor theorem**:
   for a projective two-weight code with nonzero weights `w₁, w₂` and full-row-rank generator
   matrix `G`, proves `(A - r₁ • 1) * (A - r₂ • 1) = μ_ℤ • J` (`rᵢ = K - q * wᵢ`),
   `N * μ_ℤ = q^2 * w₁ * w₂`, strong regularity `(N, K, λ, μ)` with explicit integer and `.toNat`
   formulas (`Matrix.calderbankKantorLambda`, `Matrix.calderbankKantorMu`), the empty-length case,
   and connectedness when `0 < μ` (equivalently `0 < w₁ ∧ 0 < w₂`) and `K + 1 < N`. (The converse
   Calderbank–Kantor theorem and concrete witnesses live in
   `PaperLib.InformationTheory.Coding.CalderbankKantorConverse`.)

## Main declarations

* `Matrix.projectiveColCone`, `Matrix.projectiveColCone_def`, `Matrix.mem_projectiveColCone_iff`,
  `Matrix.neg_mem_projectiveColCone_iff`, `Matrix.zero_notMem_projectiveColCone`,
  `Matrix.mem_projectiveColCone_iff_span_mem_range`, `Matrix.ncard_projectiveColCone`.
* `TauCeti.LinearCode.IsGeneratorMatrix.isFullLength_iff_col_ne_zero`,
  `TauCeti.LinearCode.IsGeneratorMatrix.isProjective_iff_cols`.
* `Matrix.codeGraph`, `Matrix.codeGraph_adj_iff`,
  `Matrix.codeGraph_adj_iff_mem_projectiveColCone`, `Matrix.degree_codeGraph`,
  `Matrix.isRegularOfDegree_codeGraph`.
* `Matrix.codeGraphChar`, `Matrix.sum_codeGraphChar_mul_star_eq_ite`,
  `Matrix.sum_codeGraphChar_star_mul_eq_ite`, `Matrix.codeGraph_adjMatrix_mulVec_codeGraphChar`,
  `Matrix.codeGraph_adjMatrix_mulVec_codeGraphChar_zero`.
* `Matrix.calderbankKantorLambdaInt`, `Matrix.calderbankKantorMuInt`,
  `Matrix.calderbankKantorLambda`, `Matrix.calderbankKantorMu`,
  `Matrix.codeGraph_adjMatrix_sub_mul_sub_int`, `Matrix.codeGraph_adjMatrix_sub_mul_sub`,
  `Matrix.isSRGWith_codeGraph`, `Matrix.exists_isSRGWith_codeGraph`,
  `Matrix.connected_codeGraph_of_isSRGWith`, `Matrix.connected_codeGraph_of_twoWeight`.

## References

* Ziling Heng, Dexiang Li, Jiao Du, Fuling Chen, *A family of projective two-weight linear
  codes*, arXiv:2103.13633 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Matrix
open TauCeti (LinearCode)

/-! ### 1. Projective Column Cone, Projectivity Bridge, and Code Graph -/

namespace Matrix

section ProjectiveCone

variable {F ι κ : Type*}

/-- The projective column cone of a matrix `G : Matrix κ ι F`, consisting of all nonzero scalar
multiples `a • G.col i` (`a ≠ 0`) of its columns. -/
def projectiveColCone [Zero F] [Mul F] (G : Matrix κ ι F) : Set (κ → F) :=
  {v | ∃ i : ι, ∃ a : F, a ≠ 0 ∧ v = a • G.col i}

/-- Definitional expansion of `Matrix.projectiveColCone`. -/
theorem projectiveColCone_def [Zero F] [Mul F] (G : Matrix κ ι F) :
    G.projectiveColCone = {v | ∃ i : ι, ∃ a : F, a ≠ 0 ∧ v = a • G.col i} := rfl

/-- Membership characterization for `Matrix.projectiveColCone`. -/
@[simp, grind =]
theorem mem_projectiveColCone_iff [Zero F] [Mul F] (G : Matrix κ ι F) (v : κ → F) :
    v ∈ G.projectiveColCone ↔ ∃ i : ι, ∃ a : F, a ≠ 0 ∧ v = a • G.col i := Iff.rfl

/-- `Matrix.projectiveColCone G` is symmetric under negation over any ring. -/
theorem neg_mem_projectiveColCone_iff [Ring F] (G : Matrix κ ι F) (v : κ → F) :
    -v ∈ G.projectiveColCone ↔ v ∈ G.projectiveColCone := by
  simp only [mem_projectiveColCone_iff]
  constructor
  · rintro ⟨i, a, ha, hv⟩
    exact ⟨i, -a, neg_ne_zero.mpr ha, by rw [neg_smul, ← hv, neg_neg]⟩
  · rintro ⟨i, a, ha, rfl⟩
    exact ⟨i, -a, neg_ne_zero.mpr ha, (neg_smul a (G.col i)).symm⟩

/-- Every column of `G` belongs to `G.projectiveColCone` over a nontrivial semiring. -/
theorem col_mem_projectiveColCone [Semiring F] [Nontrivial F] (G : Matrix κ ι F) (i : ι) :
    G.col i ∈ G.projectiveColCone :=
  ⟨i, 1, one_ne_zero, (one_smul F (G.col i)).symm⟩

/-- Over a field, `0` does not lie in `G.projectiveColCone` when every column of `G` is nonzero. -/
theorem zero_notMem_projectiveColCone [Field F] {G : Matrix κ ι F} (hcol : ∀ i, G.col i ≠ 0) :
    (0 : κ → F) ∉ G.projectiveColCone := by
  rintro ⟨i, a, ha, h0⟩
  rcases smul_eq_zero.mp h0.symm with rfl | hci
  · exact ha rfl
  · exact hcol i hci

/-- When every column of `G` is nonzero, `v ∈ G.projectiveColCone` iff `span F {v}` equals
`span F {G.col i}` for some column `i`. -/
theorem mem_projectiveColCone_iff_span_mem_range [Field F] {G : Matrix κ ι F}
    (hcol : ∀ i, G.col i ≠ 0) (v : κ → F) :
    v ∈ G.projectiveColCone ↔
      Submodule.span F {v} ∈ Set.range (fun i ↦ Submodule.span F {G.col i}) := by
  simp only [mem_projectiveColCone_iff, Set.mem_range]
  constructor
  · rintro ⟨i, a, ha, rfl⟩
    exact ⟨i, (Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha) (G.col i)).symm⟩
  · rintro ⟨i, hspan⟩
    have hmem : G.col i ∈ Submodule.span F {v} := by
      rw [← hspan]; exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hmem
    have hb0 : b ≠ 0 := by rintro rfl; rw [zero_smul] at hb; exact hcol i hb.symm
    exact ⟨i, b⁻¹, inv_ne_zero hb0, by rw [← hb, smul_smul, inv_mul_cancel₀ hb0, one_smul]⟩

end ProjectiveCone

end Matrix

namespace TauCeti.LinearCode

section ProjectivityBridge

variable {F ι κ : Type*} [Field F] [Fintype κ]

/-- A linear code with finite-row generator matrix `G` is full-length iff every column of `G` is
nonzero. -/
theorem IsGeneratorMatrix.isFullLength_iff_col_ne_zero {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) : C.IsFullLength ↔ ∀ i : ι, G.col i ≠ 0 := by
  rw [isFullLength_iff]
  have hgen : ∀ x, x ∈ C ↔ ∃ a : κ → F, a ᵥ* G = x := fun x ↦ by
    rw [← (isGeneratorMatrix_def C G).mp hG, Matrix.mem_generatedBy_iff]
  constructor
  · intro hfull i h0
    obtain ⟨c, hc, hci⟩ := hfull i
    obtain ⟨a, rfl⟩ := (hgen c).mp hc
    apply hci
    change ∑ r : κ, a r * G r i = 0
    simp only [show ∀ r : κ, G r i = G.col i r from fun _ ↦ rfl, h0, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero]
  · intro hcol i
    obtain ⟨r, hr⟩ := Function.ne_iff.mp (hcol i)
    classical
    let e : κ → F := Pi.single r (1 : F)
    refine ⟨e ᵥ* G, (hgen _).mpr ⟨e, rfl⟩, ?_⟩
    change ∑ k : κ, e k * G k i ≠ 0
    simpa [e, Pi.single_apply] using hr

/-- Every column of a generator matrix of a full-length code is nonzero. -/
theorem IsGeneratorMatrix.col_ne_zero {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hfull : C.IsFullLength) (i : ι) : G.col i ≠ 0 :=
  (hG.isFullLength_iff_col_ne_zero.mp hfull) i

/-- A linear code with finite-row generator matrix `G` is projective iff every column of `G` is
nonzero and no two distinct columns are scalar multiples of each other. -/
theorem IsGeneratorMatrix.isProjective_iff_cols {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) :
    C.IsProjective ↔
      (∀ i : ι, G.col i ≠ 0) ∧ ∀ i j : ι, i ≠ j → ¬ ∃ a : F, G.col i = a • G.col j := by
  rw [isProjective_iff, hG.isFullLength_iff_col_ne_zero]
  refine and_congr_right fun _ ↦ forall₃_congr fun i j _ ↦ ?_
  have hgen : ∀ x, x ∈ C ↔ ∃ a : κ → F, a ᵥ* G = x := fun x ↦ by
    rw [← (isGeneratorMatrix_def C G).mp hG, Matrix.mem_generatedBy_iff]
  refine not_congr (exists_congr fun a ↦ ?_)
  constructor
  · intro h
    ext r
    classical
    let e : κ → F := Pi.single r (1 : F)
    have hr := h (e ᵥ* G) ((hgen _).mpr ⟨e, rfl⟩)
    change ∑ k : κ, e k * G k i = a * ∑ k : κ, e k * G k j at hr
    simpa [e, Pi.single_apply, Matrix.col_apply] using hr
  · intro hcol c hc
    obtain ⟨x, rfl⟩ := (hgen c).mp hc
    change ∑ r : κ, x r * G r i = a * ∑ r : κ, x r * G r j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hr := congrFun hcol r
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hr
    rw [hr]; ring

/-- Distinct columns of a generator matrix of a projective code are never scalar multiples. -/
theorem IsGeneratorMatrix.col_ne_smul_col {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hproj : C.IsProjective) {i j : ι} (hij : i ≠ j) (a : F) :
    G.col i ≠ a • G.col j :=
  fun h ↦ (hG.isProjective_iff_cols.mp hproj).2 i j hij ⟨a, h⟩

end ProjectivityBridge

end LinearCode
end TauCeti

namespace Matrix

section CodeGraph

/-- The cardinality of `G.projectiveColCone` equals `|ι| * (|F| - 1)` whenever `G` has nonzero
columns that are pairwise non-proportional. -/
theorem ncard_projectiveColCone_of_cols {F ι κ : Type*} [Field F] [Fintype F] [Fintype ι]
    {G : Matrix κ ι F} (hcol : ∀ i, G.col i ≠ 0)
    (hind : ∀ i j : ι, i ≠ j → ¬ ∃ a : F, G.col i = a • G.col j) :
    G.projectiveColCone.ncard = Fintype.card ι * (Fintype.card F - 1) := by
  classical
  let f : ι × {a : F // a ≠ 0} → κ → F := fun p ↦ p.2.val • G.col p.1
  have hfinj : Function.Injective f := by
    rintro ⟨i₁, ⟨a₁, ha₁⟩⟩ ⟨i₂, ⟨a₂, ha₂⟩⟩ hEq
    dsimp [f] at hEq
    have hi : i₁ = i₂ := by
      by_contra hne
      exact hind i₁ i₂ hne
        ⟨a₁⁻¹ * a₂, by rw [mul_smul, ← hEq, smul_smul, inv_mul_cancel₀ ha₁, one_smul]⟩
    subst hi
    have ha : a₁ = a₂ := by
      rcases smul_eq_zero.mp (show (a₁ - a₂) • G.col i₁ = 0 by rw [sub_smul, hEq, sub_self]) with
        h0 | h0
      · exact sub_eq_zero.mp h0
      · exact absurd h0 (hcol i₁)
    exact Prod.ext rfl (Subtype.ext ha)
  have hrange : Set.range f = G.projectiveColCone := by
    ext v
    simp only [Set.mem_range, Prod.exists, Subtype.exists, mem_projectiveColCone_iff, f]
    exact ⟨fun ⟨i, a, ha, h⟩ ↦ ⟨i, a, ha, h.symm⟩, fun ⟨i, a, ha, h⟩ ↦ ⟨i, a, ha, h.symm⟩⟩
  rw [← hrange, Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- The cardinality of `G.projectiveColCone` equals `|ι| * (|F| - 1)` when `G` generates a
projective linear code. -/
theorem ncard_projectiveColCone {F ι κ : Type*} [Field F] [Fintype F] [Fintype ι] [Fintype κ]
    {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hproj : C.IsProjective) :
    G.projectiveColCone.ncard = Fintype.card ι * (Fintype.card F - 1) :=
  have hcols := hG.isProjective_iff_cols.mp hproj
  ncard_projectiveColCone_of_cols hcols.1 hcols.2

/-- Filtered-finset cardinality of `G.projectiveColCone`. -/
theorem card_filter_mem_projectiveColCone {F ι κ : Type*} [Field F] [Fintype F] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hproj : C.IsProjective)
    [DecidablePred (· ∈ G.projectiveColCone)] :
    (Finset.univ.filter fun v : κ → F ↦ v ∈ G.projectiveColCone).card =
      Fintype.card ι * (Fintype.card F - 1) := by
  have hnc := ncard_projectiveColCone hG hproj
  rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card, Fintype.card_of_subtype _
    (fun x ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x)))] at hnc

/-- The code graph `G.codeGraph` on `κ → F` associated to a matrix `G : Matrix κ ι F`:
two vertices `u, v : κ → F` are adjacent iff `u ≠ v` and `u - v ∈ G.projectiveColCone`. -/
def codeGraph {F ι κ : Type*} [Ring F] (G : Matrix κ ι F) : SimpleGraph (κ → F) where
  Adj u v := u ≠ v ∧ u - v ∈ G.projectiveColCone
  symm := ⟨fun u v h ↦
    ⟨h.1.symm, by rw [← neg_sub u v, neg_mem_projectiveColCone_iff]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Characterization of adjacency in `Matrix.codeGraph G`. -/
@[simp, grind =]
theorem codeGraph_adj_iff {F ι κ : Type*} [Ring F] (G : Matrix κ ι F) (u v : κ → F) :
    G.codeGraph.Adj u v ↔ u ≠ v ∧ u - v ∈ G.projectiveColCone := Iff.rfl

/-- Computable adjacency decidability for `Matrix.codeGraph G` over a finite ring. -/
instance instDecidableRelCodeGraphAdj {F ι κ : Type*} [Ring F] [Fintype F] [Fintype ι]
    [Fintype κ] [DecidableEq F] (G : Matrix κ ι F) :
    DecidableRel G.codeGraph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ ∃ i : ι, ∃ a : F, a ≠ 0 ∧ u - v = a • G.col i)
    (codeGraph_adj_iff G u v).symm

/-- When every column of `G` is nonzero, `u ≠ v` is redundant in `G.codeGraph.Adj u v`. -/
theorem codeGraph_adj_iff_mem_projectiveColCone_of_cols {F ι κ : Type*} [Field F]
    {G : Matrix κ ι F} (hcol : ∀ i, G.col i ≠ 0) (u v : κ → F) :
    G.codeGraph.Adj u v ↔ u - v ∈ G.projectiveColCone := by
  rw [codeGraph_adj_iff]
  refine ⟨And.right, fun hmem ↦ ⟨fun heq ↦ ?_, hmem⟩⟩
  subst heq; rw [sub_self] at hmem; exact zero_notMem_projectiveColCone hcol hmem

/-- When `G` generates a full-length code, `u` and `v` are adjacent in `G.codeGraph` iff
`u - v ∈ G.projectiveColCone`. -/
theorem codeGraph_adj_iff_mem_projectiveColCone {F ι κ : Type*} [Field F] [Fintype κ]
    {C : LinearCode F ι} {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G)
    (hfull : C.IsFullLength) (u v : κ → F) :
    G.codeGraph.Adj u v ↔ u - v ∈ G.projectiveColCone :=
  codeGraph_adj_iff_mem_projectiveColCone_of_cols (hG.isFullLength_iff_col_ne_zero.mp hfull) u v

/-- Over a field, `0` is adjacent to every nonzero column `G.col i` in `G.codeGraph`. -/
theorem codeGraph_adj_zero_col {F ι κ : Type*} [Field F] {G : Matrix κ ι F}
    (hcol : ∀ j, G.col j ≠ 0) (i : ι) :
    G.codeGraph.Adj 0 (G.col i) := by
  rw [codeGraph_adj_iff_mem_projectiveColCone_of_cols hcol]
  exact ⟨i, -1, neg_ne_zero.mpr one_ne_zero, by rw [zero_sub, neg_one_smul]⟩

/-- Every vertex of `G.codeGraph` has degree `|ι| * (|F| - 1)` when `G` generates a projective
code. -/
theorem degree_codeGraph {F ι κ : Type*} [Field F] [Fintype F] [Fintype ι] [Fintype κ]
    [DecidableEq κ] {C : LinearCode F ι} {G : Matrix κ ι F} [DecidableRel G.codeGraph.Adj]
    (hG : C.IsGeneratorMatrix G) (hproj : C.IsProjective) (u : κ → F) :
    G.codeGraph.degree u = Fintype.card ι * (Fintype.card F - 1) := by
  classical
  rw [← G.codeGraph.card_neighborFinset_eq_degree, ← card_filter_mem_projectiveColCone hG hproj]
  refine Finset.card_bij (fun v _ ↦ u - v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ sub_right_injective h)
    (fun w hw ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset,
      codeGraph_adj_iff_mem_projectiveColCone hG hproj.isFullLength] at hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  · refine ⟨u - w, ?_, sub_sub_cancel u w⟩
    rw [SimpleGraph.mem_neighborFinset,
      codeGraph_adj_iff_mem_projectiveColCone hG hproj.isFullLength, sub_sub_cancel]
    exact (Finset.mem_filter.mp hw).2

/-- When `G` generates a projective code, `G.codeGraph` is regular of degree `|ι| * (|F| - 1)`. -/
theorem isRegularOfDegree_codeGraph {F ι κ : Type*} [Field F] [Fintype F] [Fintype ι] [Fintype κ]
    [DecidableEq κ] {C : LinearCode F ι} {G : Matrix κ ι F} [DecidableRel G.codeGraph.Adj]
    (hG : C.IsGeneratorMatrix G) (hproj : C.IsProjective) :
    G.codeGraph.IsRegularOfDegree (Fintype.card ι * (Fintype.card F - 1)) :=
  fun u ↦ degree_codeGraph hG hproj u

end CodeGraph

/-! ### 2. Additive Characters and Fourier Eigenvalues of `codeGraph G` -/

section FourierEigenvalues

/-- The additive character `v ↦ AddChar.FiniteField.stdAddChar F (a ⬝ᵥ v)` on `κ → F` attached
to `a : κ → F`. -/
noncomputable def codeGraphChar (F : Type*) {κ : Type*} [Field F] [Fintype F] [Fintype κ]
    (a : κ → F) : (κ → F) → ℂ :=
  fun v ↦ AddChar.FiniteField.stdAddChar F (a ⬝ᵥ v)

/-- Definitional expansion of `Matrix.codeGraphChar`. -/
theorem codeGraphChar_def (F : Type*) {κ : Type*} [Field F] [Fintype F] [Fintype κ]
    (a v : κ → F) :
    codeGraphChar F a v = AddChar.FiniteField.stdAddChar F (a ⬝ᵥ v) := rfl

/-- Evaluation of `Matrix.codeGraphChar`. -/
@[simp, grind =]
theorem codeGraphChar_apply (F : Type*) {κ : Type*} [Field F] [Fintype F] [Fintype κ]
    (a v : κ → F) :
    codeGraphChar F a v = AddChar.FiniteField.stdAddChar F (a ⬝ᵥ v) := rfl

/-- The character at `a = 0` is the constant-one function. -/
@[simp]
theorem codeGraphChar_zero (F : Type*) {κ : Type*} [Field F] [Fintype F] [Fintype κ] :
    codeGraphChar F (0 : κ → F) = fun _ ↦ 1 := by
  ext v; simp

/-- Every character `codeGraphChar F a` takes value `1` at `0 : κ → F`. -/
theorem codeGraphChar_apply_zero (F : Type*) {κ : Type*} [Field F] [Fintype F] [Fintype κ]
    (a : κ → F) :
    codeGraphChar F a 0 = 1 := by
  simp

/-- Every value of `codeGraphChar F a` is nonzero in `ℂ`. -/
theorem codeGraphChar_ne_zero (F : Type*) {κ : Type*} [Field F] [Fintype F] [Fintype κ]
    (a v : κ → F) :
    codeGraphChar F a v ≠ 0 :=
  AddChar.FiniteField.stdAddChar_apply_ne_zero F (a ⬝ᵥ v)

private lemma star_stdAddChar {F : Type*} [Field F] [Finite F] (x : F) :
    star (AddChar.FiniteField.stdAddChar F x) = AddChar.FiniteField.stdAddChar F (-x) := by
  have _ : CharP F (ringChar F) := ringChar.charP F
  rw [RCLike.star_def, AddChar.starComp_apply (CharP.char_is_prime F _).pos, AddChar.inv_apply',
    AddChar.map_neg_eq_inv]

private lemma sum_stdAddChar_dotProduct_eq_ite {F κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype κ] [DecidableEq κ] (c : κ → F) :
    ∑ v : κ → F, AddChar.FiniteField.stdAddChar F (c ⬝ᵥ v) =
      if c = 0 then (Fintype.card F ^ Fintype.card κ : ℂ) else 0 := by
  let dotHom : (κ → F) →+ F :=
    { toFun := fun v ↦ c ⬝ᵥ v
      map_zero' := dotProduct_zero c
      map_add' := fun v₁ v₂ ↦ dotProduct_add c v₁ v₂ }
  let χ : AddChar (κ → F) ℂ := (AddChar.FiniteField.stdAddChar F).compAddMonoidHom dotHom
  change ∑ v : κ → F, χ v = _
  split_ifs with hc
  · subst hc
    rw [AddChar.sum_eq_card_of_eq_one (by ext v; simp [χ, dotHom]), Fintype.card_fun, Nat.cast_pow]
  · refine AddChar.sum_eq_zero_of_ne_one ?_
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hc
    obtain ⟨y, hy⟩ := AddChar.ne_one_iff.mp (AddChar.FiniteField.stdAddChar_ne_one F)
    rw [AddChar.ne_one_iff]
    refine ⟨Pi.single r ((c r)⁻¹ * y), ?_⟩
    simpa [χ, dotHom, mul_left_comm, ← mul_assoc, mul_inv_cancel₀ hr] using hy

/-- **Column orthogonality of `codeGraphChar`**:
`∑ v, χ_a(v) * star (χ_b(v)) = q^|κ|` if `a = b` and `0` otherwise. -/
theorem sum_codeGraphChar_mul_star_eq_ite {F κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype κ] [DecidableEq κ] (a b : κ → F) :
    ∑ v : κ → F, codeGraphChar F a v * star (codeGraphChar F b v) =
      if a = b then (Fintype.card F ^ Fintype.card κ : ℂ) else 0 := by
  have hterm : ∀ v : κ → F, codeGraphChar F a v * star (codeGraphChar F b v) =
      AddChar.FiniteField.stdAddChar F ((a - b) ⬝ᵥ v) := fun v ↦ by
    rw [codeGraphChar_apply, codeGraphChar_apply, star_stdAddChar, ← AddChar.map_add_eq_mul,
      sub_dotProduct, sub_eq_add_neg]
  simp_rw [hterm, sum_stdAddChar_dotProduct_eq_ite, sub_eq_zero]

/-- **Row orthogonality / Fourier inversion of `codeGraphChar`**:
`∑ a, star (χ_a(u)) * χ_a(v) = q^|κ|` if `u = v` and `0` otherwise. -/
theorem sum_codeGraphChar_star_mul_eq_ite {F κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype κ] [DecidableEq κ] (u v : κ → F) :
    ∑ a : κ → F, star (codeGraphChar F a u) * codeGraphChar F a v =
      if u = v then (Fintype.card F ^ Fintype.card κ : ℂ) else 0 := by
  have hterm : ∀ a : κ → F, star (codeGraphChar F a u) * codeGraphChar F a v =
      AddChar.FiniteField.stdAddChar F ((v - u) ⬝ᵥ a) := fun a ↦ by
    rw [codeGraphChar_apply, codeGraphChar_apply, star_stdAddChar, mul_comm,
      ← AddChar.map_add_eq_mul, dotProduct_comm a v, dotProduct_comm a u, sub_dotProduct,
      sub_eq_add_neg]
  simp_rw [hterm, sum_stdAddChar_dotProduct_eq_ite, sub_eq_zero, eq_comm]

/-- Every message-matrix product `a ᵥ* G` lies in `C` when `C.IsGeneratorMatrix G`. -/
theorem vecMul_mem_of_isGeneratorMatrix {F ι κ : Type*} [Field F] [Fintype κ]
    {C : LinearCode F ι} {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) (a : κ → F) :
    a ᵥ* G ∈ C := by
  rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG, Matrix.mem_generatedBy_iff]
  exact ⟨a, rfl⟩

/-- When the rows of `G` are linearly independent, every nonzero message vector `a ≠ 0` maps to
a nonzero codeword `a ᵥ* G ≠ 0`. -/
theorem vecMul_ne_zero_of_linearIndependent_row {F ι κ : Type*} [Field F] [Fintype κ]
    {G : Matrix κ ι F} (hli : LinearIndependent F G.row) {a : κ → F} (ha : a ≠ 0) :
    a ᵥ* G ≠ 0 := by
  intro h0; apply ha
  have hlin : ∑ r : κ, a r • G.row r = 0 := by
    simpa only [Matrix.row_apply'] using (Matrix.vecMul_eq_sum a G).symm.trans h0
  exact funext (Fintype.linearIndependent_iff.mp hli a hlin)

/-- **Fourier eigenvalue identity on `codeGraph G`**: for a projective code `C` with generator
matrix `G`, the complex adjacency matrix of `G.codeGraph` acts on `codeGraphChar F a` by the
scalar `|ι| * (|F| - 1) - |F| * hammingNorm (a ᵥ* G)`. -/
theorem codeGraph_adjMatrix_mulVec_codeGraphChar {F ι κ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [Fintype κ] [DecidableEq κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} [DecidableRel G.codeGraph.Adj] (hG : C.IsGeneratorMatrix G)
    (hproj : C.IsProjective) (a : κ → F) :
    G.codeGraph.adjMatrix ℂ *ᵥ codeGraphChar F a =
      (((Fintype.card ι * (Fintype.card F - 1) : ℕ) : ℂ) -
        (Fintype.card F : ℂ) * (hammingNorm (a ᵥ* G) : ℂ)) • codeGraphChar F a := by
  classical
  have hcols := hG.isProjective_iff_cols.mp hproj
  ext u
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hsum_u : ∑ v : κ → F, G.codeGraph.adjMatrix ℂ u v * codeGraphChar F a v =
      codeGraphChar F a u *
        ∑ w ∈ Finset.univ.filter (fun w : κ → F ↦ w ∈ G.projectiveColCone),
          AddChar.FiniteField.stdAddChar F (a ⬝ᵥ w) := by
    have hshift :
        ∑ v : κ → F, G.codeGraph.adjMatrix ℂ u v * codeGraphChar F a v =
          ∑ w : κ → F, G.codeGraph.adjMatrix ℂ u (u + w) * codeGraphChar F a (u + w) :=
      (Fintype.sum_equiv (Equiv.addLeft u) _ _ fun _ ↦ rfl).symm
    rw [hshift, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hadj_iff : G.codeGraph.Adj u (u + w) ↔ w ∈ G.projectiveColCone := by
      rw [codeGraph_adj_iff_mem_projectiveColCone hG hproj.isFullLength, sub_add_cancel_left,
        neg_mem_projectiveColCone_iff]
    rw [SimpleGraph.adjMatrix_apply]
    by_cases hw : w ∈ G.projectiveColCone
    · simp only [hadj_iff, hw, ↓reduceIte, codeGraphChar_apply, dotProduct_add,
        AddChar.map_add_eq_mul]
      ring
    · simp only [hadj_iff, hw, ↓reduceIte, zero_mul]
  have hsum_cone :
      ∑ w ∈ Finset.univ.filter (fun w : κ → F ↦ w ∈ G.projectiveColCone),
          AddChar.FiniteField.stdAddChar F (a ⬝ᵥ w) =
        ∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ.erase (0 : F)),
          AddChar.FiniteField.stdAddChar F (a ⬝ᵥ (p.2 • G.col p.1)) := by
    refine (Finset.sum_bij (fun (p : ι × F) _ ↦ p.2 • G.col p.1) ?_ ?_ ?_ ?_).symm
    · intro ⟨i, c⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_erase, true_and] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, c, hp.1, rfl⟩⟩
    · intro ⟨i₁, c₁⟩ hp₁ ⟨i₂, c₂⟩ hp₂ hEq
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_erase, true_and] at hp₁ hp₂
      have hi : i₁ = i₂ := by
        by_contra hne
        exact hcols.2 i₁ i₂ hne ⟨c₁⁻¹ * c₂, by
          rw [mul_smul, ← hEq, smul_smul, inv_mul_cancel₀ hp₁.1, one_smul]⟩
      subst hi
      have hc : c₁ = c₂ := by
        rcases smul_eq_zero.mp (show (c₁ - c₂) • G.col i₁ = 0 by rw [sub_smul, hEq, sub_self]) with
          h | h
        · exact sub_eq_zero.mp h
        · exact absurd h (hcols.1 i₁)
      exact Prod.ext rfl hc
    · intro w hw
      obtain ⟨i, c, hc, rfl⟩ := (Finset.mem_filter.mp hw).2
      exact ⟨(i, c), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩⟩, rfl⟩
    · intro _ _; rfl
  have hsum_prod :
      ∑ p ∈ (Finset.univ : Finset ι) ×ˢ (Finset.univ.erase (0 : F)),
          AddChar.FiniteField.stdAddChar F (a ⬝ᵥ (p.2 • G.col p.1)) =
        ((Fintype.card ι * (Fintype.card F - 1) : ℕ) : ℂ) -
          (Fintype.card F : ℂ) * (hammingNorm (a ᵥ* G) : ℂ) := by
    rw [Finset.sum_product]
    have hinner : ∀ i : ι,
        ∑ c ∈ Finset.univ.erase (0 : F),
            AddChar.FiniteField.stdAddChar F (a ⬝ᵥ (c • G.col i)) =
          ((Fintype.card F - 1 : ℕ) : ℂ) -
            if (a ᵥ* G) i ≠ 0 then (Fintype.card F : ℂ) else 0 := fun i ↦ by
      have hdot : ∀ c : F, a ⬝ᵥ (c • G.col i) = c * (a ᵥ* G) i := fun c ↦ by
        rw [dotProduct_smul, smul_eq_mul]; rfl
      simp_rw [hdot]
      by_cases hi : (a ᵥ* G) i = 0
      · simp [hi, Finset.card_erase_of_mem (Finset.mem_univ (0 : F))]
      · rw [AddChar.sum_mulShift_erase_zero_of_ne_zero
            (AddChar.FiniteField.isPrimitive_stdAddChar F) hi,
          Nat.cast_sub Fintype.card_pos, Nat.cast_one]
        simp [hi]
    simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [hammingNorm, Finset.card_filter, Finset.sum_mul, mul_comm (Fintype.card F : ℂ)]
  rw [hsum_u, hsum_cone, hsum_prod, mul_comm]

/-- On the constant-one character `χ₀ = 1`, `G.codeGraph.adjMatrix ℂ` acts by the degree
`|ι| * (|F| - 1)`. -/
theorem codeGraph_adjMatrix_mulVec_codeGraphChar_zero {F ι κ : Type*} [Field F] [Fintype F]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} [DecidableRel G.codeGraph.Adj] (hG : C.IsGeneratorMatrix G)
    (hproj : C.IsProjective) :
    G.codeGraph.adjMatrix ℂ *ᵥ codeGraphChar F (0 : κ → F) =
      ((Fintype.card ι * (Fintype.card F - 1) : ℕ) : ℂ) • codeGraphChar F (0 : κ → F) := by
  classical
  simpa using codeGraph_adjMatrix_mulVec_codeGraphChar hG hproj (0 : κ → F)

/-- Constant-one eigenvector identity `A *ᵥ 1 = K • 1` on `G.codeGraph`. -/
theorem codeGraph_adjMatrix_mulVec_one {F ι κ : Type*} [Field F] [Fintype F]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} [DecidableRel G.codeGraph.Adj] (hG : C.IsGeneratorMatrix G)
    (hproj : C.IsProjective) :
    G.codeGraph.adjMatrix ℂ *ᵥ (fun _ : κ → F ↦ (1 : ℂ)) =
      ((Fintype.card ι * (Fintype.card F - 1) : ℕ) : ℂ) • (fun _ : κ → F ↦ (1 : ℂ)) := by
  simpa [codeGraphChar_zero] using codeGraph_adjMatrix_mulVec_codeGraphChar_zero hG hproj

end FourierEigenvalues

/-! ### 3. Forward Calderbank–Kantor Theorem -/

section CalderbankKantorParams

/-- Signed integer expression for the Calderbank–Kantor SRG parameter `λ`:
`K ^ 2 + 3 * K - q * (w₁ + w₂) - K * q * (w₁ + w₂) + q ^ 2 * w₁ * w₂`, where `K = n * (q - 1)`. -/
def calderbankKantorLambdaInt (q n w₁ w₂ : ℕ) : ℤ :=
  let K : ℤ := (n : ℤ) * ((q : ℤ) - 1)
  K ^ 2 + 3 * K - (q : ℤ) * ((w₁ : ℤ) + (w₂ : ℤ)) -
    K * (q : ℤ) * ((w₁ : ℤ) + (w₂ : ℤ)) + (q : ℤ) ^ 2 * (w₁ : ℤ) * (w₂ : ℤ)

/-- Signed integer expression for the Calderbank–Kantor SRG parameter `μ`:
`K ^ 2 + K - K * q * (w₁ + w₂) + q ^ 2 * w₁ * w₂`, where `K = n * (q - 1)`. -/
def calderbankKantorMuInt (q n w₁ w₂ : ℕ) : ℤ :=
  let K : ℤ := (n : ℤ) * ((q : ℤ) - 1)
  K ^ 2 + K - K * (q : ℤ) * ((w₁ : ℤ) + (w₂ : ℤ)) +
    (q : ℤ) ^ 2 * (w₁ : ℤ) * (w₂ : ℤ)

/-- Natural-number Calderbank–Kantor SRG parameter `λ`. -/
def calderbankKantorLambda (q n w₁ w₂ : ℕ) : ℕ :=
  (calderbankKantorLambdaInt q n w₁ w₂).toNat

/-- Natural-number Calderbank–Kantor SRG parameter `μ`. -/
def calderbankKantorMu (q n w₁ w₂ : ℕ) : ℕ :=
  (calderbankKantorMuInt q n w₁ w₂).toNat

/-- Definitional expansion of `Matrix.calderbankKantorLambdaInt`. -/
theorem calderbankKantorLambdaInt_def (q n w₁ w₂ : ℕ) :
    calderbankKantorLambdaInt q n w₁ w₂ =
      ((n : ℤ) * ((q : ℤ) - 1)) ^ 2 + 3 * ((n : ℤ) * ((q : ℤ) - 1)) -
        (q : ℤ) * ((w₁ : ℤ) + (w₂ : ℤ)) -
        ((n : ℤ) * ((q : ℤ) - 1)) * (q : ℤ) * ((w₁ : ℤ) + (w₂ : ℤ)) +
        (q : ℤ) ^ 2 * (w₁ : ℤ) * (w₂ : ℤ) := rfl

/-- Definitional expansion of `Matrix.calderbankKantorMuInt`. -/
theorem calderbankKantorMuInt_def (q n w₁ w₂ : ℕ) :
    calderbankKantorMuInt q n w₁ w₂ =
      ((n : ℤ) * ((q : ℤ) - 1)) ^ 2 + ((n : ℤ) * ((q : ℤ) - 1)) -
        ((n : ℤ) * ((q : ℤ) - 1)) * (q : ℤ) * ((w₁ : ℤ) + (w₂ : ℤ)) +
        (q : ℤ) ^ 2 * (w₁ : ℤ) * (w₂ : ℤ) := rfl

/-- Definitional expansion of `Matrix.calderbankKantorLambda`. -/
theorem calderbankKantorLambda_def (q n w₁ w₂ : ℕ) :
    calderbankKantorLambda q n w₁ w₂ = (calderbankKantorLambdaInt q n w₁ w₂).toNat := rfl

/-- Definitional expansion of `Matrix.calderbankKantorMu`. -/
theorem calderbankKantorMu_def (q n w₁ w₂ : ℕ) :
    calderbankKantorMu q n w₁ w₂ = (calderbankKantorMuInt q n w₁ w₂).toNat := rfl

/-- Eigenvalue form `μ_ℤ = K + r₁ * r₂` where `rᵢ = K - q * wᵢ`. -/
theorem calderbankKantorMuInt_eq_add_mul (q n w₁ w₂ : ℕ) :
    let K : ℤ := (n : ℤ) * ((q : ℤ) - 1)
    calderbankKantorMuInt q n w₁ w₂ =
      K + (K - (q : ℤ) * (w₁ : ℤ)) * (K - (q : ℤ) * (w₂ : ℤ)) := by
  rw [calderbankKantorMuInt_def]; ring

/-- Eigenvalue form `λ_ℤ = K + r₁ * r₂ + r₁ + r₂` where `rᵢ = K - q * wᵢ`. -/
theorem calderbankKantorLambdaInt_eq_add_mul (q n w₁ w₂ : ℕ) :
    let K : ℤ := (n : ℤ) * ((q : ℤ) - 1)
    calderbankKantorLambdaInt q n w₁ w₂ =
      K + (K - (q : ℤ) * (w₁ : ℤ)) * (K - (q : ℤ) * (w₂ : ℤ)) +
        (K - (q : ℤ) * (w₁ : ℤ)) + (K - (q : ℤ) * (w₂ : ℤ)) := by
  rw [calderbankKantorLambdaInt_def]; ring

private lemma int_mul_sub_one_eq_natCast {q n : ℕ} (hq : 1 ≤ q) :
    ((n * (q - 1) : ℕ) : ℤ) = (n : ℤ) * ((q : ℤ) - 1) := by
  rw [Nat.cast_mul, Nat.cast_sub hq, Nat.cast_one]

end CalderbankKantorParams

section ForwardCalderbankKantor

private lemma adjMatrix_sq_apply_eq_card_commonNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (G.adjMatrix ℤ ^ 2) u v = (Fintype.card (G.commonNeighbors u v) : ℤ) := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk,
    @Fintype.card_congr _ _ (G.fintypeSetWalkLength u v 2) _
      (G.walkLengthTwoEquivCommonNeighbors u v)]

private lemma adjMatrix_sq_apply_self {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (G.adjMatrix ℤ ^ 2) u u = (G.degree u : ℤ) := by
  rw [adjMatrix_sq_apply_eq_card_commonNeighbors]
  congr 1
  rw [← G.card_neighborFinset_eq_degree]
  change Fintype.card {w : V | G.Adj u w ∧ G.Adj u w} = (G.neighborFinset u).card
  rw [Fintype.card_subtype]
  congr 1
  ext w
  simp

private lemma matrix_sub_smul_one_mul_sub_smul_one {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] (A : Matrix V V R) (r₁ r₂ : R) :
    (A - r₁ • 1) * (A - r₂ • 1) = A ^ 2 - (r₁ + r₂) • A + (r₁ * r₂) • (1 : Matrix V V R) := by
  ext x y
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, ← sq, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Polynomial matrix identity of Calderbank–Kantor (over `ℤ`)**:
for a projective two-weight code with weights `w₁, w₂` and full-row-rank generator matrix `G`,
`(A - r₁ • 1) * (A - r₂ • 1) = μ_ℤ • J` where `A = G.codeGraph.adjMatrix ℤ` and
`rᵢ = K - q * wᵢ`. -/
theorem codeGraph_adjMatrix_sub_mul_sub_int {F ι κ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [Fintype κ] [DecidableEq κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} [DecidableRel G.codeGraph.Adj] (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) (hproj : C.IsProjective) {w₁ w₂ : ℕ}
    (hw : ∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂) :
    let K : ℤ := (Fintype.card ι : ℤ) * ((Fintype.card F : ℤ) - 1)
    let r₁ : ℤ := K - (Fintype.card F : ℤ) * (w₁ : ℤ)
    let r₂ : ℤ := K - (Fintype.card F : ℤ) * (w₂ : ℤ)
    (G.codeGraph.adjMatrix ℤ - r₁ • (1 : Matrix (κ → F) (κ → F) ℤ)) *
        (G.codeGraph.adjMatrix ℤ - r₂ • (1 : Matrix (κ → F) (κ → F) ℤ)) =
      calderbankKantorMuInt (Fintype.card F) (Fintype.card ι) w₁ w₂ •
        Matrix.of (fun _ _ ↦ (1 : ℤ)) := by
  classical
  let q : ℕ := Fintype.card F
  let n : ℕ := Fintype.card ι
  let K_nat : ℕ := n * (q - 1)
  let K : ℤ := (n : ℤ) * ((q : ℤ) - 1)
  have hK_eq : (K_nat : ℤ) = K := int_mul_sub_one_eq_natCast Fintype.card_pos
  let r₁ : ℤ := K - (q : ℤ) * (w₁ : ℤ)
  let r₂ : ℤ := K - (q : ℤ) * (w₂ : ℤ)
  let A : Matrix (κ → F) (κ → F) ℤ := G.codeGraph.adjMatrix ℤ
  let M : Matrix (κ → F) (κ → F) ℤ := (A - r₁ • 1) * (A - r₂ • 1)
  let N : ℕ := q ^ Fintype.card κ
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos Fintype.card_pos _).ne'
  have hcastA : G.codeGraph.adjMatrix ℂ = A.map (Int.castRingHom ℂ) := by
    ext u v; by_cases hadj : G.codeGraph.Adj u v <;> simp [A, SimpleGraph.adjMatrix_apply]
  let AC : Matrix (κ → F) (κ → F) ℂ := G.codeGraph.adjMatrix ℂ
  let MC : Matrix (κ → F) (κ → F) ℂ := (AC - (r₁ : ℂ) • 1) * (AC - (r₂ : ℂ) • 1)
  have hMC_eq : MC = M.map (Int.castRingHom ℂ) := by
    dsimp [MC, M, AC]; rw [hcastA]
    ext u v
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Int.coe_castRingHom, Int.cast_sum, Int.cast_mul, Int.cast_sub]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> simp
  have hMC_char : ∀ a : κ → F,
      MC *ᵥ codeGraphChar F a =
        (((K : ℂ) - (q : ℂ) * (hammingNorm (a ᵥ* G) : ℂ) - (r₁ : ℂ)) *
          ((K : ℂ) - (q : ℂ) * (hammingNorm (a ᵥ* G) : ℂ) - (r₂ : ℂ))) •
          codeGraphChar F a := fun a ↦ by
    have heig := codeGraph_adjMatrix_mulVec_codeGraphChar hG hproj a
    change AC *ᵥ codeGraphChar F a =
        ((K_nat : ℂ) - (q : ℂ) * (hammingNorm (a ᵥ* G) : ℂ)) • codeGraphChar F a at heig
    rw [show (K_nat : ℂ) = (K : ℂ) from by exact_mod_cast hK_eq] at heig
    have hstep : ∀ s : ℂ, (AC - s • 1) *ᵥ codeGraphChar F a =
        (((K : ℂ) - (q : ℂ) * (hammingNorm (a ᵥ* G) : ℂ)) - s) • codeGraphChar F a := fun s ↦ by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, ← sub_smul]
    dsimp [MC]
    rw [← Matrix.mulVec_mulVec, hstep r₂, Matrix.mulVec_smul, hstep r₁, smul_smul, mul_comm]
  have hMC_const : ∀ u v : κ → F, (N : ℂ) * MC u v = ((K : ℂ) - r₁) * ((K : ℂ) - r₂) := by
    intro u v
    have hvec : (N : ℂ) • (Pi.single v (1 : ℂ) : (κ → F) → ℂ) =
        ∑ a : κ → F, star (codeGraphChar F a v) • codeGraphChar F a := by
      ext x
      rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, sum_codeGraphChar_star_mul_eq_ite v x]
      by_cases hxv : x = v
      · subst hxv; simp [N, q]
      · simp [hxv, Ne.symm hxv]
    have hact := congrArg (fun f ↦ (MC *ᵥ f) u) hvec
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_sum] at hact
    have hsingle : (MC *ᵥ Pi.single v (1 : ℂ)) u = MC u v := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hsingle] at hact
    rw [hact]
    simp_rw [Matrix.mulVec_smul, hMC_char]
    have hzero : ∀ a ∈ (Finset.univ : Finset (κ → F)), a ≠ 0 →
        star (codeGraphChar F a v) •
          ((((K : ℂ) - (q : ℂ) * (hammingNorm (a ᵥ* G) : ℂ) - (r₁ : ℂ)) *
            ((K : ℂ) - (q : ℂ) * (hammingNorm (a ᵥ* G) : ℂ) - (r₂ : ℂ))) •
            codeGraphChar F a) = 0 := fun a _ ha0 ↦ by
      rcases hw (a ᵥ* G) (vecMul_mem_of_isGeneratorMatrix hG a)
          (vecMul_ne_zero_of_linearIndependent_row hli ha0) with hw1 | hw2
      · have h0 : (K : ℂ) - (q : ℂ) * (hammingNorm (a ᵥ* G) : ℂ) - (r₁ : ℂ) = 0 := by
          rw [hw1]; dsimp [r₁]; push_cast; ring
        rw [h0, zero_mul, zero_smul, smul_zero]
      · have h0 : (K : ℂ) - (q : ℂ) * (hammingNorm (a ᵥ* G) : ℂ) - (r₂ : ℂ) = 0 := by
          rw [hw2]; dsimp [r₂]; push_cast; ring
        rw [h0, mul_zero, zero_smul, smul_zero]
    rw [Finset.sum_apply, Finset.sum_eq_single 0 (fun a ha ha0 ↦ by
        rw [hzero a ha ha0, Pi.zero_apply]) (fun hnot ↦ absurd (Finset.mem_univ 0) hnot)]
    simp [Matrix.zero_vecMul, hammingNorm_zero, codeGraphChar_zero]
  have hM_eq_zero : ∀ u v : κ → F, M u v = M 0 0 := fun u v ↦ by
    have h4 : MC u v = MC 0 0 :=
      mul_left_cancel₀ hN_ne ((hMC_const u v).trans (hMC_const 0 0).symm)
    rw [hMC_eq] at h4
    exact Int.cast_injective (by simpa only [Matrix.map_apply, Int.coe_castRingHom] using h4)
  have hM00 : M 0 0 = calderbankKantorMuInt q n w₁ w₂ := by
    have hdiag : (A ^ 2) 0 0 = K := by
      rw [adjMatrix_sq_apply_self, degree_codeGraph hG hproj 0, hK_eq]
    have hA00 : A 0 0 = 0 := by simp [A, SimpleGraph.adjMatrix_apply]
    change ((A - r₁ • 1) * (A - r₂ • 1)) 0 0 = _
    rw [matrix_sub_smul_one_mul_sub_smul_one, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul,
      hdiag, hA00, mul_zero, sub_zero, mul_one]
    exact (calderbankKantorMuInt_eq_add_mul q n w₁ w₂).symm
  ext u v; dsimp [M] at hM_eq_zero hM00; rw [hM_eq_zero u v, hM00]; simp [q, n]

/-- **Polynomial matrix identity of Calderbank–Kantor (over any commutative ring `R`)**:
`(A - r₁ • 1) * (A - r₂ • 1) = μ_ℤ • J`. -/
theorem codeGraph_adjMatrix_sub_mul_sub {F ι κ : Type*} (R : Type*) [CommRing R]
    [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ] [DecidableEq κ]
    {C : LinearCode F ι} {G : Matrix κ ι F} [DecidableRel G.codeGraph.Adj]
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (hproj : C.IsProjective)
    {w₁ w₂ : ℕ} (hw : ∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂) :
    let K : R := ((Fintype.card ι : ℕ) : R) * (((Fintype.card F : ℕ) : R) - 1)
    let r₁ : R := K - ((Fintype.card F : ℕ) : R) * (w₁ : R)
    let r₂ : R := K - ((Fintype.card F : ℕ) : R) * (w₂ : R)
    (G.codeGraph.adjMatrix R - r₁ • (1 : Matrix (κ → F) (κ → F) R)) *
        (G.codeGraph.adjMatrix R - r₂ • (1 : Matrix (κ → F) (κ → F) R)) =
      (calderbankKantorMuInt (Fintype.card F) (Fintype.card ι) w₁ w₂ : R) •
        Matrix.of (fun _ _ ↦ (1 : R)) := by
  classical
  have hz := codeGraph_adjMatrix_sub_mul_sub_int hG hli hproj hw
  have hadj_cast : ∀ a b, (Int.castRingHom R) (G.codeGraph.adjMatrix ℤ a b) =
      G.codeGraph.adjMatrix R a b := fun a b ↦ by
    by_cases h : G.codeGraph.Adj a b <;> simp [SimpleGraph.adjMatrix_apply]
  have hone_cast : ∀ a b, (Int.castRingHom R) ((1 : Matrix (κ → F) (κ → F) ℤ) a b) =
      (1 : Matrix (κ → F) (κ → F) R) a b := fun a b ↦ by
    by_cases h : a = b <;> simp [Matrix.one_apply, h]
  ext u v
  have huv := congrArg (fun M : Matrix (κ → F) (κ → F) ℤ ↦ (Int.castRingHom R) (M u v)) hz
  simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    map_sum, map_mul, map_sub, map_natCast, map_one, Int.coe_castRingHom, hadj_cast,
    hone_cast] at huv ⊢
  exact huv

/-- Exact divisibility relation `(q ^ |κ|) * μ_ℤ = q ^ 2 * w₁ * w₂` under the Calderbank–Kantor
hypotheses. -/
theorem card_mul_calderbankKantorMuInt_eq {F ι κ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (hproj : C.IsProjective)
    {w₁ w₂ : ℕ} (hw : ∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂) :
    (Fintype.card F ^ Fintype.card κ : ℤ) *
        calderbankKantorMuInt (Fintype.card F) (Fintype.card ι) w₁ w₂ =
      (Fintype.card F : ℤ) ^ 2 * (w₁ : ℤ) * (w₂ : ℤ) := by
  classical
  have hmat := codeGraph_adjMatrix_sub_mul_sub_int hG hli hproj hw
  let K : ℤ := (Fintype.card ι : ℤ) * ((Fintype.card F : ℤ) - 1)
  let r₁ : ℤ := K - (Fintype.card F : ℤ) * (w₁ : ℤ)
  let r₂ : ℤ := K - (Fintype.card F : ℤ) * (w₂ : ℤ)
  let A : Matrix (κ → F) (κ → F) ℤ := G.codeGraph.adjMatrix ℤ
  let ones : (κ → F) → ℤ := fun _ ↦ 1
  have hA1 : A *ᵥ ones = K • ones := by
    ext u
    have hdeg := degree_codeGraph hG hproj u
    rw [← G.codeGraph.card_neighborFinset_eq_degree] at hdeg
    simp only [Matrix.mulVec, dotProduct, ones, mul_one, Pi.smul_apply, smul_eq_mul, A]
    have hterm : ∀ v : κ → F, G.codeGraph.adjMatrix ℤ u v =
        if v ∈ G.codeGraph.neighborFinset u then (1 : ℤ) else 0 := fun v ↦ by
      by_cases hv : G.codeGraph.Adj u v <;> simp [SimpleGraph.adjMatrix_apply]
    simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one, hdeg,
      int_mul_sub_one_eq_natCast Fintype.card_pos]
    rfl
  have hstep : ∀ s : ℤ, (A - s • 1) *ᵥ ones = (K - s) • ones := fun s ↦ by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hA1, sub_smul]
  have hL : (((A - r₁ • 1) * (A - r₂ • 1)) *ᵥ ones) 0 = (K - r₁) * (K - r₂) := by
    rw [← Matrix.mulVec_mulVec, hstep r₂, Matrix.mulVec_smul, hstep r₁, smul_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm]
    simp [ones, mul_comm]
  have hR : ((calderbankKantorMuInt (Fintype.card F) (Fintype.card ι) w₁ w₂ •
      Matrix.of (fun _ _ ↦ (1 : ℤ))) *ᵥ ones) 0 =
      (Fintype.card F ^ Fintype.card κ : ℤ) *
        calderbankKantorMuInt (Fintype.card F) (Fintype.card ι) w₁ w₂ := by
    simp [Matrix.mulVec, dotProduct, ones, mul_comm]
  have heq := congrArg (fun M : Matrix (κ → F) (κ → F) ℤ ↦ (M *ᵥ ones) 0) hmat
  change (((A - r₁ • 1) * (A - r₂ • 1)) *ᵥ ones) 0 = _ at heq
  exact (hL.symm.trans (heq.trans hR)).symm.trans (by dsimp [r₁, r₂]; ring)

/-- Nonnegativity of `calderbankKantorMuInt` under the Calderbank–Kantor hypotheses. -/
theorem nonneg_calderbankKantorMuInt_of_twoWeight {F ι κ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (hproj : C.IsProjective)
    {w₁ w₂ : ℕ} (hw : ∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂) :
    0 ≤ calderbankKantorMuInt (Fintype.card F) (Fintype.card ι) w₁ w₂ := by
  have hpos : (0 : ℤ) < (Fintype.card F ^ Fintype.card κ : ℤ) := by
    have : 0 < Fintype.card F := Fintype.card_pos; positivity
  have hprod : 0 ≤ (Fintype.card F ^ Fintype.card κ : ℤ) *
      calderbankKantorMuInt (Fintype.card F) (Fintype.card ι) w₁ w₂ := by
    rw [card_mul_calderbankKantorMuInt_eq hG hli hproj hw]; positivity
  exact nonneg_of_mul_nonneg_right hprod hpos

/-- Exact integer-cast equality for `calderbankKantorMu` under the Calderbank–Kantor hypotheses. -/
theorem coe_calderbankKantorMu_of_twoWeight {F ι κ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (hproj : C.IsProjective)
    {w₁ w₂ : ℕ} (hw : ∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂) :
    (calderbankKantorMu (Fintype.card F) (Fintype.card ι) w₁ w₂ : ℤ) =
      calderbankKantorMuInt (Fintype.card F) (Fintype.card ι) w₁ w₂ :=
  Int.toNat_of_nonneg (nonneg_calderbankKantorMuInt_of_twoWeight hG hli hproj hw)

private lemma commonNeighbors_codeGraph_of_adj {F ι κ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [Fintype κ] [DecidableEq κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} [DecidableRel G.codeGraph.Adj] (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) (hproj : C.IsProjective) {w₁ w₂ : ℕ}
    (hw : ∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂)
    {u v : κ → F} (hadj : G.codeGraph.Adj u v) :
    (Fintype.card (G.codeGraph.commonNeighbors u v) : ℤ) =
      calderbankKantorLambdaInt (Fintype.card F) (Fintype.card ι) w₁ w₂ := by
  classical
  have hmat := codeGraph_adjMatrix_sub_mul_sub_int hG hli hproj hw
  dsimp only at hmat
  rw [matrix_sub_smul_one_mul_sub_smul_one] at hmat
  have huv := congrArg (fun M : Matrix (κ → F) (κ → F) ℤ ↦ M u v) hmat
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply_ne hadj.ne, SimpleGraph.adjMatrix_apply, hadj, ↓reduceIte,
    adjMatrix_sq_apply_eq_card_commonNeighbors, smul_eq_mul, mul_one, mul_zero, add_zero] at huv
  rw [calderbankKantorLambdaInt_eq_add_mul]
  linarith [calderbankKantorMuInt_eq_add_mul (Fintype.card F) (Fintype.card ι) w₁ w₂]

/-- Nonnegativity of `calderbankKantorLambdaInt` when `ι` is nonempty. -/
theorem nonneg_calderbankKantorLambdaInt_of_twoWeight {F ι κ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [Nonempty ι] [Fintype κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hproj : C.IsProjective) {w₁ w₂ : ℕ}
    (hw : ∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂) :
    0 ≤ calderbankKantorLambdaInt (Fintype.card F) (Fintype.card ι) w₁ w₂ := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hadj := codeGraph_adj_zero_col (hG.isFullLength_iff_col_ne_zero.mp hproj.isFullLength) i₀
  rw [← commonNeighbors_codeGraph_of_adj hG hli hproj hw hadj]
  exact Int.natCast_nonneg _

/-- Exact integer-cast equality for `calderbankKantorLambda` when `ι` is nonempty. -/
theorem coe_calderbankKantorLambda_of_twoWeight {F ι κ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [Nonempty ι] [Fintype κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hproj : C.IsProjective) {w₁ w₂ : ℕ}
    (hw : ∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂) :
    (calderbankKantorLambda (Fintype.card F) (Fintype.card ι) w₁ w₂ : ℤ) =
      calderbankKantorLambdaInt (Fintype.card F) (Fintype.card ι) w₁ w₂ :=
  Int.toNat_of_nonneg (nonneg_calderbankKantorLambdaInt_of_twoWeight hG hli hproj hw)

/-- **Forward Calderbank–Kantor Theorem (explicit parameters)**:
for any projective two-weight code `C` with full-row-rank generator matrix `G` and nonzero weights
contained in `{w₁, w₂}`, `G.codeGraph` is strongly regular with parameters
`(q^k, n*(q-1), calderbankKantorLambda q n w₁ w₂, calderbankKantorMu q n w₁ w₂)`. -/
theorem isSRGWith_codeGraph {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    [DecidableRel G.codeGraph.Adj] (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row)
    (hproj : C.IsProjective) {w₁ w₂ : ℕ}
    (hw : ∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂) :
    G.codeGraph.IsSRGWith (Fintype.card F ^ Fintype.card κ)
      (Fintype.card ι * (Fintype.card F - 1))
      (calderbankKantorLambda (Fintype.card F) (Fintype.card ι) w₁ w₂)
      (calderbankKantorMu (Fintype.card F) (Fintype.card ι) w₁ w₂) := by
  classical
  refine
    { card := Fintype.card_fun
      regular := isRegularOfDegree_codeGraph hG hproj
      of_adj := fun u v hadj ↦ ?_
      of_not_adj := fun u v hne hnadj ↦ ?_ }
  · rw [calderbankKantorLambda_def, ← commonNeighbors_codeGraph_of_adj hG hli hproj hw hadj,
      Int.toNat_natCast]
  · have hmat := codeGraph_adjMatrix_sub_mul_sub_int hG hli hproj hw
    dsimp only at hmat
    rw [matrix_sub_smul_one_mul_sub_smul_one] at hmat
    have huv := congrArg (fun M : Matrix (κ → F) (κ → F) ℤ ↦ M u v) hmat
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply_ne hne, SimpleGraph.adjMatrix_apply, hnadj, ↓reduceIte,
      adjMatrix_sq_apply_eq_card_commonNeighbors, smul_eq_mul, mul_one, mul_zero, sub_zero,
      add_zero] at huv
    rw [calderbankKantorMu_def, ← huv, Int.toNat_natCast]

/-- **Forward Calderbank–Kantor Theorem (existential parameters with exact integer formulas)**:
when `ι` is nonempty, there exist `lam μ : ℕ` making `G.codeGraph` strongly regular and
satisfying the exact Calderbank–Kantor integer identities for `lam` and `μ`. -/
theorem exists_isSRGWith_codeGraph {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] {C : LinearCode F ι}
    {G : Matrix κ ι F} [DecidableRel G.codeGraph.Adj] (hG : C.IsGeneratorMatrix G)
    (hli : LinearIndependent F G.row) (hproj : C.IsProjective) {w₁ w₂ : ℕ}
    (hw : ∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂) :
    ∃ lam μ : ℕ,
      G.codeGraph.IsSRGWith (Fintype.card F ^ Fintype.card κ)
        (Fintype.card ι * (Fintype.card F - 1)) lam μ ∧
      (lam : ℤ) = ((Fintype.card ι * (Fintype.card F - 1) : ℕ) : ℤ) ^ 2 +
        3 * ((Fintype.card ι * (Fintype.card F - 1) : ℕ) : ℤ) -
        (Fintype.card F : ℤ) * ((w₁ : ℤ) + (w₂ : ℤ)) -
        ((Fintype.card ι * (Fintype.card F - 1) : ℕ) : ℤ) *
          (Fintype.card F : ℤ) * ((w₁ : ℤ) + (w₂ : ℤ)) +
        (Fintype.card F : ℤ) ^ 2 * (w₁ : ℤ) * (w₂ : ℤ) ∧
      (μ : ℤ) = ((Fintype.card ι * (Fintype.card F - 1) : ℕ) : ℤ) ^ 2 +
        ((Fintype.card ι * (Fintype.card F - 1) : ℕ) : ℤ) -
        ((Fintype.card ι * (Fintype.card F - 1) : ℕ) : ℤ) *
          (Fintype.card F : ℤ) * ((w₁ : ℤ) + (w₂ : ℤ)) +
        (Fintype.card F : ℤ) ^ 2 * (w₁ : ℤ) * (w₂ : ℤ) := by
  refine ⟨calderbankKantorLambda (Fintype.card F) (Fintype.card ι) w₁ w₂,
    calderbankKantorMu (Fintype.card F) (Fintype.card ι) w₁ w₂,
    isSRGWith_codeGraph hG hli hproj hw, ?_, ?_⟩
  · rw [coe_calderbankKantorLambda_of_twoWeight hG hli hproj hw, calderbankKantorLambdaInt_def,
      int_mul_sub_one_eq_natCast Fintype.card_pos]
  · rw [coe_calderbankKantorMu_of_twoWeight hG hli hproj hw, calderbankKantorMuInt_def,
      int_mul_sub_one_eq_natCast Fintype.card_pos]

/-- Empty-length guard (`IsEmpty ι`): when `G` has linearly independent rows and no columns,
`κ` is empty and `G.codeGraph` is the single-vertex edgeless strongly regular graph `(1, 0, 0, 0)`.
-/
theorem isSRGWith_codeGraph_of_isEmpty {F ι κ : Type*} [Field F] [Fintype F]
    [IsEmpty ι] [Fintype κ] [DecidableEq κ] {G : Matrix κ ι F}
    [DecidableRel G.codeGraph.Adj] (hli : LinearIndependent F G.row) :
    G.codeGraph.IsSRGWith 1 0 0 0 := by
  have hκ : IsEmpty κ := ⟨fun r ↦ hli.ne_zero r (Subsingleton.elim (G.row r) 0)⟩
  have hcard : Fintype.card (κ → F) = 1 := by simp
  have hbot : G.codeGraph = ⊥ := by
    ext u v
    simp only [codeGraph_adj_iff, mem_projectiveColCone_iff, IsEmpty.exists_iff, and_false,
      SimpleGraph.bot_adj]
  convert SimpleGraph.bot_strongly_regular (V := κ → F) (ℓ := 0) using 1
  exact hcard.symm

/-- Under the Calderbank–Kantor hypotheses, `0 < μ` holds iff both weights `w₁` and `w₂` are
strictly positive. -/
theorem calderbankKantorMu_pos_iff_of_twoWeight {F ι κ : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (hproj : C.IsProjective)
    {w₁ w₂ : ℕ} (hw : ∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂) :
    0 < calderbankKantorMu (Fintype.card F) (Fintype.card ι) w₁ w₂ ↔ 0 < w₁ ∧ 0 < w₂ := by
  have hcast := coe_calderbankKantorMu_of_twoWeight hG hli hproj hw
  have hmul := card_mul_calderbankKantorMuInt_eq hG hli hproj hw
  have hN : (0 : ℤ) < (Fintype.card F ^ Fintype.card κ : ℤ) := by
    have : 0 < Fintype.card F := Fintype.card_pos; positivity
  have hq : (0 : ℤ) < (Fintype.card F : ℤ) := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro hμ
    have hpos : (0 : ℤ) < (Fintype.card F : ℤ) ^ 2 * (w₁ : ℤ) * (w₂ : ℤ) := by
      rw [← hmul, ← hcast]; exact mul_pos hN (Int.natCast_pos.mpr hμ)
    by_contra hnot
    rw [not_and_or, Nat.not_lt, Nat.le_zero, Nat.not_lt, Nat.le_zero] at hnot
    rcases hnot with rfl | rfl <;> simp at hpos
  · rintro ⟨hw1, hw2⟩
    have hpos : (0 : ℤ) < (Fintype.card F ^ Fintype.card κ : ℤ) *
        (calderbankKantorMu (Fintype.card F) (Fintype.card ι) w₁ w₂ : ℤ) := by
      rw [hcast, hmul]
      exact mul_pos (mul_pos (pow_pos hq 2) (Int.natCast_pos.mpr hw1)) (Int.natCast_pos.mpr hw2)
    exact Int.natCast_pos.mp (pos_of_mul_pos_right hpos hN.le)

/-- **Connectedness corollary (SRG-parameter form)**: whenever `0 < μ` and `K + 1 < N`,
`G.codeGraph` is connected via `SimpleGraph.IsSRGWith.connected`. -/
theorem connected_codeGraph_of_isSRGWith {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (hproj : C.IsProjective)
    {w₁ w₂ : ℕ} (hw : ∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂)
    (hμ : 0 < calderbankKantorMu (Fintype.card F) (Fintype.card ι) w₁ w₂)
    (hKN : Fintype.card ι * (Fintype.card F - 1) + 1 < Fintype.card F ^ Fintype.card κ) :
    G.codeGraph.Connected := by
  classical
  exact (isSRGWith_codeGraph hG hli hproj hw).connected hμ hKN

/-- **Connectedness corollary (two-weight form)**: whenever `0 < w₁`, `0 < w₂`, and `K + 1 < N`,
`G.codeGraph` is connected. -/
theorem connected_codeGraph_of_twoWeight {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [Fintype κ] {C : LinearCode F ι} {G : Matrix κ ι F}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) (hproj : C.IsProjective)
    {w₁ w₂ : ℕ} (hw : ∀ c ∈ C, c ≠ 0 → hammingNorm c = w₁ ∨ hammingNorm c = w₂)
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hKN : Fintype.card ι * (Fintype.card F - 1) + 1 < Fintype.card F ^ Fintype.card κ) :
    G.codeGraph.Connected :=
  connected_codeGraph_of_isSRGWith hG hli hproj hw
    ((calderbankKantorMu_pos_iff_of_twoWeight hG hli hproj hw).mpr ⟨hw₁, hw₂⟩) hKN

end ForwardCalderbankKantor

end Matrix
