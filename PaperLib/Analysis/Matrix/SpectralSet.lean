module

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Complex.Module

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# $K$-Spectral Sets, Uniform Polynomial Approximation, and Enclosing Disks

For real and complex square matrices $A \in M_{n \times n}(\mathbb{K})$ (`[RCLike 𝕜]`), this
module develops the uniform polynomial approximation and spectral-set framework built atop
`Matrix.numericalRange` and the isometric continuous functional calculus:

1. **Uniform polynomial approximation on subsets of `ℝ` or `ℂ`**: `Polynomial.supDistOn` and
   `Polynomial.polyApproxError`, together with monotonicity in degree and compact domain,
   vanishing on low-degree polynomials, and an exact bridge to `Polynomial.bestUniformError` on
   compact real intervals `Set.Icc a b`.
2. **$K$-spectral-set predicate and Crouzeix–Palencia constant**: `Matrix.crouzeixPalenciaConst`
   ($1 + \sqrt{2} \in (2, 3)$), `Matrix.IsSpectralSetBound`, entrywise and trace approximation
   estimates, degree-$k$ polynomial vanishing entry bounds via `Polynomial.polyApproxError`, and
   the Frobenius-squared bound `Matrix.sum_sq_norm_le_card_mul_l2_opNorm_sq`.
3. **Unconditional $1$-spectral-set functional calculus and sharpness**: spectral inclusion
   `spectrum 𝕜 A ⊆ A.numericalRange`, unconditional $1$-spectral-set bounds for all complex
   normal matrices (`[IsStarNormal A]`) and all real or complex Hermitian matrices
   (`A.IsHermitian`), and the sharp $2 \times 2$ non-normal counterexample
   `Matrix.single 0 1 (1 : ℂ)` showing that $K < 2$ (in particular $K = 1$) fails on non-normal
   matrices.
4. **Cartesian decomposition, enclosing disks, and concentric Gershgorin disks**:
   `Matrix.hermitianPart` and `Matrix.skewHermitianPart` (defined via Mathlib's
   `ComplexStarModule` `realPart` `ℜ` and `imaginaryPart` `ℑ`, giving $A = H + i S$ with $H, S$
   Hermitian), real/imaginary numerical-range projections, Cartesian bounding disks for
   `A.numericalRange`, and exact concentric closed-ball characterization of
   `⋃ i, A.gershgorinRowDisk i` for constant-diagonal (e.g. Toeplitz) matrices.
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` positive and negative witnesses for
   `Matrix.IsSpectralSetBound` at $K = 1$.

## Main declarations

- `Polynomial.supDistOn`, `Polynomial.polyApproxError`,
  `Polynomial.polyApproxError_Icc_eq_bestUniformError`.
- `Matrix.crouzeixPalenciaConst`, `Matrix.IsSpectralSetBound`,
  `Matrix.IsSpectralSetBound.norm_apply_le_polyApproxError`,
  `Matrix.IsSpectralSetBound.norm_trace_sub_le`,
  `Matrix.sum_sq_norm_le_card_mul_l2_opNorm_sq`.
- `Matrix.spectrum_subset_numericalRange`, `Matrix.isSpectralSetBound_cfc_of_isStarNormal`,
  `Matrix.IsHermitian.isSpectralSetBound_cfc`, `Matrix.IsHermitian.isSpectralSetBound_cfc_complex`,
  `Matrix.IsHermitian.isSpectralSetBound_cfc_ofReal`,
  `Matrix.polyApproxError_numericalRange_single_zero_one_fin_two_zero`,
  `Matrix.not_isSpectralSetBound_single_zero_one_fin_two_of_lt_two`.
- `Matrix.hermitianPart`, `Matrix.hermitianPart_eq_realPart`, `Matrix.skewHermitianPart`,
  `Matrix.skewHermitianPart_eq_imaginaryPart`,
  `Matrix.eq_hermitianPart_add_I_smul_skewHermitianPart`,
  `Matrix.numericalRange_subset_closedBall_of_cartesian_bounds`,
  `Matrix.numericalRange_subset_closedBall_of_eigenvalues_cartesian`,
  `Matrix.iUnion_gershgorinRowDisk_eq_closedBall_of_diag_eq`,
  `Matrix.mem_closedBall_of_mulVec_eq_smul_of_diag_eq`.
- `Matrix.exists_isSpectralSetBound_one_and_not_fin_two`.

## References

- J. von Neumann, *Eine Spektraltheorie für allgemeine Operatoren eines unitären Raumes*,
  Math. Nachr. 4 (1950), 258–281, DOI: `10.1002/mana.3210040124`.
- F. F. Bonsall and J. Duncan, *Numerical Ranges of Operators on Normed Spaces and of Elements
  of Normed Algebras*, Cambridge Univ. Press, 1971, DOI: `10.1017/cbo9781107359895`.
- M. Crouzeix, *Bounds for analytical functions of matrices*, Integral Equations Operator Theory
  48 (2004), 461–477, DOI: `10.1007/s00020-002-1188-6`.
- L. N. Trefethen and M. Embree, *Spectra and Pseudospectra*, Princeton Univ. Press, 2005,
  DOI: `10.1515/9780691213101`.
- M. Crouzeix and C. Palencia, *The numerical range is a $(1 + \sqrt{2})$-spectral set*,
  SIAM J. Matrix Anal. Appl. 38 (2017), 649–655, DOI: `10.1137/17m1116672`.
* Dariusz Chruscinski, Ryohei Fujii, Gen Kimura, Hiromichi Ohno, *Constraints for the spectra of
  generators of quantum dynamical semigroups*, arXiv:2106.08016 (2021) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Set
open scoped Polynomial

/-! ### Uniform Distance and Polynomial Approximation Error -/

namespace Polynomial

section SupDistOn

variable {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]

/-- The uniform distance $\sup_{z \in S} \|f(z) - g(z)\|$ between `f` and `g` on a subset
`S : Set 𝕜` (evaluating to `0` if `S` is empty or the image is unbounded above). -/
def supDistOn (S : Set 𝕜) (f g : 𝕜 → 𝕜) : ℝ :=
  sSup ((fun z ↦ ‖f z - g z‖) '' S)

/-- Definitional expansion of `Polynomial.supDistOn`. -/
theorem supDistOn_def (S : Set 𝕜) (f g : 𝕜 → 𝕜) :
    supDistOn S f g = sSup ((fun z ↦ ‖f z - g z‖) '' S) := by rfl

/-- On the empty set, `Polynomial.supDistOn` vanishes. -/
@[simp, grind =]
theorem supDistOn_empty (f g : 𝕜 → 𝕜) : supDistOn (∅ : Set 𝕜) f g = 0 := by
  simp [supDistOn_def]

/-- `Polynomial.supDistOn` is unconditionally nonnegative. -/
theorem supDistOn_nonneg (S : Set 𝕜) (f g : 𝕜 → 𝕜) : 0 ≤ supDistOn S f g :=
  Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _

/-- The uniform distance of a function to itself is `0`. -/
@[simp, grind =]
theorem supDistOn_self (S : Set 𝕜) (f : 𝕜 → 𝕜) : supDistOn S f f = 0 := by
  refine le_antisymm ?_ (supDistOn_nonneg S f f)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact csSup_le (hne.image _) fun _ ⟨_, _, hz⟩ ↦ by simp [← hz]

/-- Symmetry of `Polynomial.supDistOn`. -/
theorem supDistOn_comm (S : Set 𝕜) (f g : 𝕜 → 𝕜) :
    supDistOn S f g = supDistOn S g f := by
  simp only [supDistOn_def, norm_sub_rev]

/-- On a compact set `S`, the norm difference of two functions continuous on `S` is bounded
above. -/
theorem bddAbove_norm_sub_image_of_isCompact {S : Set 𝕜} (hS : IsCompact S) {f g : 𝕜 → 𝕜}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    BddAbove ((fun z ↦ ‖f z - g z‖) '' S) :=
  (hS.image_of_continuousOn (hf.sub hg).norm).isBounded.bddAbove

/-- Pointwise domination by `Polynomial.supDistOn` under boundedness of the norm-difference
image. -/
theorem norm_sub_le_supDistOn {S : Set 𝕜} {f g : 𝕜 → 𝕜}
    (hbdd : BddAbove ((fun z ↦ ‖f z - g z‖) '' S)) {z : 𝕜} (hz : z ∈ S) :
    ‖f z - g z‖ ≤ supDistOn S f g :=
  le_csSup hbdd (mem_image_of_mem _ hz)

/-- Pointwise domination by `Polynomial.supDistOn` for continuous functions on a compact set. -/
theorem norm_sub_le_supDistOn_of_isCompact {S : Set 𝕜} (hS : IsCompact S) {f g : 𝕜 → 𝕜}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) {z : 𝕜} (hz : z ∈ S) :
    ‖f z - g z‖ ≤ supDistOn S f g :=
  norm_sub_le_supDistOn (bddAbove_norm_sub_image_of_isCompact hS hf hg) hz

/-- For `0 ≤ r` and bounded norm differences on `S`, `supDistOn S f g ≤ r` iff every `z ∈ S`
satisfies `‖f z - g z‖ ≤ r`. -/
theorem supDistOn_le_iff {S : Set 𝕜} {f g : 𝕜 → 𝕜}
    (hbdd : BddAbove ((fun z ↦ ‖f z - g z‖) '' S)) {r : ℝ} (hr : 0 ≤ r) :
    supDistOn S f g ≤ r ↔ ∀ z ∈ S, ‖f z - g z‖ ≤ r := by
  refine ⟨fun h z hz ↦ (norm_sub_le_supDistOn hbdd hz).trans h, fun h ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hr
  · exact csSup_le (hne.image _) fun _ ⟨z, hz, hw⟩ ↦ hw ▸ h z hz

/-- Monotonicity of `Polynomial.supDistOn` in the subset `S₁ ⊆ S₂` when bounded on `S₂`. -/
theorem supDistOn_mono {S₁ S₂ : Set 𝕜} (hS : S₁ ⊆ S₂) {f g : 𝕜 → 𝕜}
    (hbdd : BddAbove ((fun z ↦ ‖f z - g z‖) '' S₂)) :
    supDistOn S₁ f g ≤ supDistOn S₂ f g := by
  rcases S₁.eq_empty_or_nonempty with rfl | hne
  · simpa using supDistOn_nonneg S₂ f g
  · exact csSup_le_csSup hbdd (hne.image _) (image_mono hS)

/-- Monotonicity of `Polynomial.supDistOn` for continuous functions on a compact superset. -/
theorem supDistOn_mono_of_isCompact {S₁ S₂ : Set 𝕜} (hS : S₁ ⊆ S₂)
    (hK : IsCompact S₂) {f g : 𝕜 → 𝕜} (hf : ContinuousOn f S₂)
    (hg : ContinuousOn g S₂) :
    supDistOn S₁ f g ≤ supDistOn S₂ f g :=
  supDistOn_mono hS (bddAbove_norm_sub_image_of_isCompact hK hf hg)

end SupDistOn

section PolyApproxError

variable {𝕜 : Type*} [SeminormedRing 𝕜]

/-- The best uniform polynomial approximation error of degree at most `k` for `f : 𝕜 → 𝕜` on
`S : Set 𝕜`, defined as the infimum of `supDistOn S f (fun z ↦ p.eval z)` over all
polynomials `p : 𝕜[X]` with `p.natDegree ≤ k`. -/
def polyApproxError (S : Set 𝕜) (f : 𝕜 → 𝕜) (k : ℕ) : ℝ :=
  sInf ((fun p : 𝕜[X] ↦ supDistOn S f (fun z ↦ p.eval z)) ''
    {p : 𝕜[X] | p.natDegree ≤ k})

/-- Definitional expansion of `Polynomial.polyApproxError`. -/
theorem polyApproxError_def (S : Set 𝕜) (f : 𝕜 → 𝕜) (k : ℕ) :
    polyApproxError S f k =
      sInf ((fun p : 𝕜[X] ↦ supDistOn S f (fun z ↦ p.eval z)) ''
        {p : 𝕜[X] | p.natDegree ≤ k}) := by rfl

private lemma polyApproxError_image_nonempty (S : Set 𝕜) (f : 𝕜 → 𝕜) (k : ℕ) :
    ((fun p : 𝕜[X] ↦ supDistOn S f (fun z ↦ p.eval z)) ''
      {p : 𝕜[X] | p.natDegree ≤ k}).Nonempty :=
  ⟨supDistOn S f (fun z ↦ (0 : 𝕜[X]).eval z), 0, by simp, rfl⟩

private lemma polyApproxError_image_bddBelow (S : Set 𝕜) (f : 𝕜 → 𝕜) (k : ℕ) :
    BddBelow ((fun p : 𝕜[X] ↦ supDistOn S f (fun z ↦ p.eval z)) ''
      {p : 𝕜[X] | p.natDegree ≤ k}) :=
  ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ supDistOn_nonneg S f _⟩

/-- `Polynomial.polyApproxError` is unconditionally nonnegative. -/
theorem polyApproxError_nonneg (S : Set 𝕜) (f : 𝕜 → 𝕜) (k : ℕ) :
    0 ≤ polyApproxError S f k :=
  le_csInf (polyApproxError_image_nonempty S f k)
    fun _ ⟨_, _, hr⟩ ↦ hr ▸ supDistOn_nonneg S f _

/-- Every polynomial `p` with `p.natDegree ≤ k` bounds `polyApproxError S f k` above. -/
theorem polyApproxError_le_supDistOn (S : Set 𝕜) (f : 𝕜 → 𝕜) {k : ℕ} {p : 𝕜[X]}
    (hp : p.natDegree ≤ k) :
    polyApproxError S f k ≤ supDistOn S f (fun z ↦ p.eval z) :=
  csInf_le (polyApproxError_image_bddBelow S f k) ⟨p, hp, rfl⟩

/-- On the empty set, `Polynomial.polyApproxError` vanishes. -/
@[simp, grind =]
theorem polyApproxError_empty (f : 𝕜 → 𝕜) (k : ℕ) :
    polyApproxError (∅ : Set 𝕜) f k = 0 :=
  le_antisymm (by simpa using polyApproxError_le_supDistOn (∅ : Set 𝕜) f (p := 0) (by simp))
    (polyApproxError_nonneg ∅ f k)

/-- Lower-bound characterization for `Polynomial.polyApproxError`. -/
theorem le_polyApproxError_iff {S : Set 𝕜} {f : 𝕜 → 𝕜} {k : ℕ} {r : ℝ} :
    r ≤ polyApproxError S f k ↔
      ∀ p : 𝕜[X], p.natDegree ≤ k → r ≤ supDistOn S f (fun z ↦ p.eval z) := by
  refine ⟨fun hr p hp ↦ hr.trans (polyApproxError_le_supDistOn S f hp), fun h ↦ ?_⟩
  exact le_csInf (polyApproxError_image_nonempty S f k) fun _ ⟨p, hp, hr⟩ ↦ hr ▸ h p hp

/-- `Polynomial.polyApproxError` is antitone in the degree bound `k`. -/
theorem polyApproxError_antitone (S : Set 𝕜) (f : 𝕜 → 𝕜) :
    Antitone (polyApproxError S f) := fun _ _ hmn ↦
  le_polyApproxError_iff.mpr fun _ hp ↦ polyApproxError_le_supDistOn S f (hp.trans hmn)

/-- Monotonicity of `Polynomial.polyApproxError` in the domain `S₁ ⊆ S₂` for a function
continuous on a compact superset `S₂`. -/
theorem polyApproxError_mono_set {S₁ S₂ : Set 𝕜} (hS : S₁ ⊆ S₂) (hK : IsCompact S₂)
    {f : 𝕜 → 𝕜} (hf : ContinuousOn f S₂) (k : ℕ) :
    polyApproxError S₁ f k ≤ polyApproxError S₂ f k :=
  le_polyApproxError_iff.mpr fun p hp ↦
    (polyApproxError_le_supDistOn S₁ f hp).trans
      (supDistOn_mono_of_isCompact hS hK hf p.continuous.continuousOn)

/-- The degree-`k` approximation error of any polynomial of degree at most `k` is `0`. -/
theorem polyApproxError_eq_zero_of_natDegree_le (S : Set 𝕜) {p : 𝕜[X]} {k : ℕ}
    (hp : p.natDegree ≤ k) :
    polyApproxError S (fun z ↦ p.eval z) k = 0 :=
  le_antisymm (by simpa using polyApproxError_le_supDistOn S (fun z ↦ p.eval z) hp)
    (polyApproxError_nonneg S _ k)

end PolyApproxError

section BridgeLagrange

/-- On any real interval `Set.Icc a b`, `Polynomial.supDistOn` agrees with the `C(Set.Icc a b, ℝ)`
uniform norm difference against `p.toContinuousMapOn (Set.Icc a b)`. -/
theorem supDistOn_Icc_eq_norm_sub {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (p : ℝ[X]) :
    supDistOn (Set.Icc a b) f (fun x ↦ p.eval x) =
      ‖(⟨fun t : Set.Icc a b ↦ f t.val, hf.domRestrict⟩ : C(Set.Icc a b, ℝ)) -
        p.toContinuousMapOn (Set.Icc a b)‖ := by
  let F : C(Set.Icc a b, ℝ) := ⟨fun t ↦ f t.val, hf.domRestrict⟩
  let g : C(Set.Icc a b, ℝ) := F - p.toContinuousMapOn (Set.Icc a b)
  change supDistOn (Set.Icc a b) f (fun x ↦ p.eval x) = ‖g‖
  have hg_apply (t : Set.Icc a b) : g t = f t.val - p.eval t.val := rfl
  have hbdd : BddAbove ((fun x ↦ ‖f x - p.eval x‖) '' Set.Icc a b) :=
    bddAbove_norm_sub_image_of_isCompact isCompact_Icc hf p.continuous.continuousOn
  refine le_antisymm ?_ ?_
  · rw [supDistOn_le_iff hbdd (norm_nonneg g)]
    intro x hx
    rw [← hg_apply ⟨x, hx⟩]
    exact ContinuousMap.norm_coe_le_norm g ⟨x, hx⟩
  · refine (ContinuousMap.norm_le g (supDistOn_nonneg _ _ _)).mpr fun t ↦ ?_
    rw [hg_apply t]
    exact norm_sub_le_supDistOn hbdd t.property

/-- Exact bridge between `Polynomial.polyApproxError` on `Set.Icc a b` and
`Polynomial.bestUniformError` from `PaperLib.NumericalAnalysis.Approximation.Lagrange`. -/
theorem polyApproxError_Icc_eq_bestUniformError {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (k : ℕ) :
    polyApproxError (Set.Icc a b) f k =
      bestUniformError a b k ⟨fun t : Set.Icc a b ↦ f t.val, hf.domRestrict⟩ := by
  rw [polyApproxError_def, bestUniformError_def]
  congr 1
  ext r
  simp only [mem_image, mem_ofPred_eq, mem_range, Subtype.exists, Polynomial.mem_degreeLE,
    ← Polynomial.natDegree_le_iff_degree_le]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, (supDistOn_Icc_eq_norm_sub hf p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, supDistOn_Icc_eq_norm_sub hf p⟩

end BridgeLagrange

end Polynomial

/-! ### Crouzeix–Palencia Constant and $K$-Spectral Set Bounds -/

namespace Matrix

open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexStarModule

section CrouzeixPalencia

/-- The Crouzeix–Palencia spectral-set constant $1 + \sqrt{2}$ for the numerical range. -/
def crouzeixPalenciaConst : ℝ := 1 + Real.sqrt 2

/-- Definitional expansion of `Matrix.crouzeixPalenciaConst`. -/
theorem crouzeixPalenciaConst_def : crouzeixPalenciaConst = 1 + Real.sqrt 2 := by rfl

/-- The Crouzeix–Palencia constant $1 + \sqrt{2}$ is strictly greater than `2`. -/
theorem two_lt_crouzeixPalenciaConst : 2 < crouzeixPalenciaConst := by
  rw [crouzeixPalenciaConst_def]
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  linarith

/-- The Crouzeix–Palencia constant $1 + \sqrt{2}$ is strictly positive. -/
theorem crouzeixPalenciaConst_pos : 0 < crouzeixPalenciaConst := by
  linarith [two_lt_crouzeixPalenciaConst]

/-- The Crouzeix–Palencia constant $1 + \sqrt{2}$ is strictly less than `3`. -/
theorem crouzeixPalenciaConst_lt_three : crouzeixPalenciaConst < 3 := by
  rw [crouzeixPalenciaConst_def]
  have h2 : Real.sqrt 2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

end CrouzeixPalencia

section SpectralSetPredicate

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The numerical-range $K$-spectral-set approximation predicate: `F` approximates `f(A)` with
constant `K` if for every polynomial `p : 𝕜[X]`, `‖F - Polynomial.aeval A p‖` is bounded by
`K * Polynomial.supDistOn A.numericalRange f (fun z ↦ p.eval z)` in the Euclidean spectral
operator norm. -/
def IsSpectralSetBound (A : Matrix n n 𝕜) (f : 𝕜 → 𝕜) (F : Matrix n n 𝕜)
    (K : ℝ) : Prop :=
  ∀ p : 𝕜[X], ‖F - Polynomial.aeval A p‖ ≤
    K * Polynomial.supDistOn A.numericalRange f (fun z ↦ p.eval z)

/-- Definitional expansion of `Matrix.IsSpectralSetBound`. -/
theorem isSpectralSetBound_def (A : Matrix n n 𝕜) (f : 𝕜 → 𝕜) (F : Matrix n n 𝕜)
    (K : ℝ) :
    A.IsSpectralSetBound f F K =
      ∀ p : 𝕜[X], ‖F - Polynomial.aeval A p‖ ≤
        K * Polynomial.supDistOn A.numericalRange f (fun z ↦ p.eval z) := by rfl

/-- Characterization of `Matrix.IsSpectralSetBound`. -/
@[simp, grind =]
theorem isSpectralSetBound_iff {A : Matrix n n 𝕜} {f : 𝕜 → 𝕜} {F : Matrix n n 𝕜}
    {K : ℝ} :
    A.IsSpectralSetBound f F K ↔
      ∀ p : 𝕜[X], ‖F - Polynomial.aeval A p‖ ≤
        K * Polynomial.supDistOn A.numericalRange f (fun z ↦ p.eval z) := by rfl

/-- Monotonicity of `Matrix.IsSpectralSetBound` in the constant `K ≤ K'`. -/
theorem IsSpectralSetBound.mono_const {A : Matrix n n 𝕜} {f : 𝕜 → 𝕜}
    {F : Matrix n n 𝕜} {K K' : ℝ} (h : A.IsSpectralSetBound f F K) (hK : K ≤ K') :
    A.IsSpectralSetBound f F K' := fun p ↦
  (h p).trans (mul_le_mul_of_nonneg_right hK (Polynomial.supDistOn_nonneg _ _ _))

/-- Operator-norm polynomial approximation estimate from `Matrix.IsSpectralSetBound`. -/
theorem IsSpectralSetBound.norm_sub_aeval_le {A : Matrix n n 𝕜} {f : 𝕜 → 𝕜}
    {F : Matrix n n 𝕜} {K : ℝ} (h : A.IsSpectralSetBound f F K) (p : 𝕜[X]) :
    ‖F - Polynomial.aeval A p‖ ≤
      K * Polynomial.supDistOn A.numericalRange f (fun z ↦ p.eval z) :=
  h p

/-- Entrywise polynomial approximation estimate from `Matrix.IsSpectralSetBound`. -/
theorem IsSpectralSetBound.norm_sub_aeval_apply_le {A : Matrix n n 𝕜} {f : 𝕜 → 𝕜}
    {F : Matrix n n 𝕜} {K : ℝ} (h : A.IsSpectralSetBound f F K) (p : 𝕜[X]) (i j : n) :
    ‖(F - Polynomial.aeval A p) i j‖ ≤
      K * Polynomial.supDistOn A.numericalRange f (fun z ↦ p.eval z) :=
  (norm_apply_le_l2_opNorm (F - Polynomial.aeval A p) i j).trans (h p)

/-- If every polynomial `p` of degree at most `k` satisfies `(Polynomial.aeval A p) i j = 0`, then
a $K$-spectral-set bound (`0 ≤ K`) implies
`‖F i j‖ ≤ K * Polynomial.polyApproxError A.numericalRange f k`. -/
theorem IsSpectralSetBound.norm_apply_le_polyApproxError {A : Matrix n n 𝕜} {f : 𝕜 → 𝕜}
    {F : Matrix n n 𝕜} {K : ℝ} (h : A.IsSpectralSetBound f F K) (hK : 0 ≤ K) {k : ℕ}
    {i j : n} (hzero : ∀ p : 𝕜[X], p.natDegree ≤ k → Polynomial.aeval A p i j = 0) :
    ‖F i j‖ ≤ K * Polynomial.polyApproxError A.numericalRange f k := by
  rcases hK.eq_or_lt with rfl | hKpos
  · have h0 := h.norm_sub_aeval_apply_le 0 i j
    rw [Matrix.sub_apply, hzero 0 (by simp), sub_zero, zero_mul] at h0
    simpa using h0
  · rw [← div_le_iff₀' hKpos, Polynomial.le_polyApproxError_iff]
    intro p hp
    rw [div_le_iff₀' hKpos]
    have hle := h.norm_sub_aeval_apply_le p i j
    rwa [Matrix.sub_apply, hzero p hp, sub_zero] at hle

/-- Trace approximation estimate from `Matrix.IsSpectralSetBound`. -/
theorem IsSpectralSetBound.norm_trace_sub_le {A : Matrix n n 𝕜} {f : 𝕜 → 𝕜}
    {F : Matrix n n 𝕜} {K : ℝ} (h : A.IsSpectralSetBound f F K) (p : 𝕜[X]) :
    ‖F.trace - (Polynomial.aeval A p).trace‖ ≤
      (Fintype.card n : ℝ) * K *
        Polynomial.supDistOn A.numericalRange f (fun z ↦ p.eval z) := by
  calc
    ‖F.trace - (Polynomial.aeval A p).trace‖ = ‖(F - Polynomial.aeval A p).trace‖ := by
      rw [trace_sub]
    _ ≤ (Fintype.card n : ℝ) * ‖F - Polynomial.aeval A p‖ :=
      norm_trace_le_card_mul_l2_opNorm (F - Polynomial.aeval A p)
    _ ≤ (Fintype.card n : ℝ) *
        (K * Polynomial.supDistOn A.numericalRange f (fun z ↦ p.eval z)) :=
      mul_le_mul_of_nonneg_left (h p) (Nat.cast_nonneg _)
    _ = (Fintype.card n : ℝ) * K *
        Polynomial.supDistOn A.numericalRange f (fun z ↦ p.eval z) := by ring

/-- **Frobenius-squared spectral bound**: for any matrix `M : Matrix m n 𝕜` over `[RCLike 𝕜]`,
`∑ i, ∑ j, ‖M i j‖ ^ 2 ≤ Fintype.card n * ‖M‖ ^ 2` with respect to `L2Operator`. -/
theorem sum_sq_norm_le_card_mul_l2_opNorm_sq {m : Type*} [Fintype m] (M : Matrix m n 𝕜) :
    ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 ≤ (Fintype.card n : ℝ) * ‖M‖ ^ 2 := by
  classical
  calc
    ∑ i : m, ∑ j : n, ‖M i j‖ ^ 2 = ∑ j : n, ∑ i : m, ‖Mᵀ j i‖ ^ 2 := by
      rw [Finset.sum_comm]
      rfl
    _ ≤ (Fintype.card n : ℝ) * ‖Mᵀ‖ ^ 2 := sum_sum_norm_sq_le_card_mul_l2_opNorm_sq Mᵀ
    _ = (Fintype.card n : ℝ) * ‖M‖ ^ 2 := by rw [l2_opNorm_transpose]

/-- Frobenius-squared polynomial approximation estimate from `Matrix.IsSpectralSetBound`. -/
theorem IsSpectralSetBound.sum_sq_norm_sub_aeval_le {A : Matrix n n 𝕜} {f : 𝕜 → 𝕜}
    {F : Matrix n n 𝕜} {K : ℝ} (h : A.IsSpectralSetBound f F K) (p : 𝕜[X]) :
    ∑ i : n, ∑ j : n, ‖(F - Polynomial.aeval A p) i j‖ ^ 2 ≤
      (Fintype.card n : ℝ) *
        (K * Polynomial.supDistOn A.numericalRange f (fun z ↦ p.eval z)) ^ 2 :=
  (sum_sq_norm_le_card_mul_l2_opNorm_sq (F - Polynomial.aeval A p)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h p) 2) (Nat.cast_nonneg _))

end SpectralSetPredicate

/-! ### Unconditional $1$-Spectral-Set Functional Calculus and Sharp Counterexample -/

section NormalAndHermitianSpectralSet

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Spectral inclusion**: every scalar in `spectrum 𝕜 A` lies in `A.numericalRange`. -/
theorem spectrum_subset_numericalRange (A : Matrix n n 𝕜) :
    spectrum 𝕜 A ⊆ A.numericalRange := by
  intro μ hμ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ
  have hdet : (μ • (1 : Matrix n n 𝕜) - A).det = 0 := by
    by_contra hne
    exact hμ ((μ • (1 : Matrix n n 𝕜) - A).isUnit_iff_isUnit_det.mpr (Ne.isUnit hne))
  obtain ⟨v, hv_ne, hv0⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hAv : A *ᵥ v = μ • v := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv0
    exact hv0.symm
  exact mem_numericalRange_of_mulVec_eq_smul hAv hv_ne

/-- **Unconditional $1$-spectral-set theorem for normal complex matrices**: if `A : Matrix n n ℂ`
is normal (`[IsStarNormal A]`) and `f : ℂ → ℂ` is continuous on `A.numericalRange`, then
`A.IsSpectralSetBound f (cfc f A) 1`. -/
theorem isSpectralSetBound_cfc_of_isStarNormal (A : Matrix n n ℂ) [IsStarNormal A]
    {f : ℂ → ℂ} (hf : ContinuousOn f A.numericalRange) :
    A.IsSpectralSetBound f (cfc f A) 1 := by
  intro p
  rw [one_mul, ← cfc_polynomial p A, ← cfc_sub (hf := hf.mono A.spectrum_subset_numericalRange)
    (hg := p.continuous.continuousOn)]
  refine norm_cfc_le (Polynomial.supDistOn_nonneg _ _ _) fun z hz ↦ ?_
  exact Polynomial.norm_sub_le_supDistOn_of_isCompact A.isCompact_numericalRange hf
    p.continuous.continuousOn (A.spectrum_subset_numericalRange hz)

/-- **Unconditional $1$-spectral-set theorem for real Hermitian matrices**: if `A : Matrix n n ℝ`
is Hermitian and `f : ℝ → ℝ` is continuous on `A.numericalRange`, then
`A.IsSpectralSetBound f (cfc f A) 1`. -/
theorem IsHermitian.isSpectralSetBound_cfc {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf : ContinuousOn f A.numericalRange) :
    A.IsSpectralSetBound f (cfc f A) 1 := by
  intro p
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  rw [one_mul, ← cfc_polynomial p A hsa,
    ← cfc_sub (hf := hf.mono A.spectrum_subset_numericalRange)
      (hg := p.continuous.continuousOn)]
  refine norm_cfc_le (Polynomial.supDistOn_nonneg _ _ _) fun z hz ↦ ?_
  exact Polynomial.norm_sub_le_supDistOn_of_isCompact A.isCompact_numericalRange hf
    p.continuous.continuousOn (A.spectrum_subset_numericalRange hz)

/-- **Unconditional $1$-spectral-set theorem for complex Hermitian matrices**: if
`A : Matrix n n ℂ` is Hermitian and `f : ℂ → ℂ` is continuous on `A.numericalRange`, then
`A.IsSpectralSetBound f (cfc f A) 1`. -/
theorem IsHermitian.isSpectralSetBound_cfc_complex {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {f : ℂ → ℂ} (hf : ContinuousOn f A.numericalRange) :
    A.IsSpectralSetBound f (cfc f A) 1 :=
  have := hA.isSelfAdjoint.isStarNormal
  isSpectralSetBound_cfc_of_isStarNormal A hf

/-- **Real-function $1$-spectral-set theorem for complex Hermitian matrices**: if
`A : Matrix n n ℂ` is Hermitian and `f : ℝ → ℝ` is continuous on
`Complex.re '' A.numericalRange`, then the real Hermitian functional calculus `cfc f A` satisfies
`A.IsSpectralSetBound (fun z : ℂ ↦ (f z.re : ℂ)) (cfc f A) 1`. -/
theorem IsHermitian.isSpectralSetBound_cfc_ofReal {A : Matrix n n ℂ} (hA : A.IsHermitian)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Complex.re '' A.numericalRange)) :
    A.IsSpectralSetBound (fun z : ℂ ↦ (f z.re : ℂ)) (cfc f A) 1 := by
  have := hA.isSelfAdjoint.isStarNormal
  have hcont_lift : ContinuousOn (fun z : ℂ ↦ (f z.re : ℂ)) A.numericalRange :=
    Complex.continuous_ofReal.continuousOn.comp
      (hf.comp Complex.continuous_re.continuousOn (mapsTo_image Complex.re A.numericalRange))
      (mapsTo_univ _ _)
  rw [cfc_real_eq_complex f hA.isSelfAdjoint]
  exact isSpectralSetBound_cfc_of_isStarNormal A hcont_lift

end NormalAndHermitianSpectralSet

section NonNormalCounterexample

/-- On the numerical range of the $2 \times 2$ nilpotent shift `Matrix.single 0 1 (1 : ℂ)`, the
degree-`0` best polynomial approximation error of `id` equals `1 / 2`. -/
theorem polyApproxError_numericalRange_single_zero_one_fin_two_zero :
    Polynomial.polyApproxError (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)).numericalRange
      id 0 = 1 / 2 := by
  rw [numericalRange_single_zero_one_fin_two]
  have hK : IsCompact (Metric.closedBall (0 : ℂ) (1 / 2)) := isCompact_closedBall _ _
  refine le_antisymm ?_ ?_
  · refine (Polynomial.polyApproxError_le_supDistOn _ _ (p := 0) (by simp)).trans ?_
    have hbdd := Polynomial.bddAbove_norm_sub_image_of_isCompact hK continuousOn_id
      (0 : ℂ[X]).continuous.continuousOn
    refine (Polynomial.supDistOn_le_iff hbdd (by norm_num)).mpr fun z hz ↦ ?_
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  · refine Polynomial.le_polyApproxError_iff.mpr fun p hp ↦ ?_
    have hp0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hp
    set c : ℂ := p.coeff 0
    have hpC : p = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hp0
    have hz1 : ((1 / 2 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
      simp [Metric.mem_closedBall, dist_zero_right]
    have hz2 : ((-(1 / 2 : ℝ) : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
      simp [Metric.mem_closedBall, dist_zero_right]
    rw [hpC]
    have h1 := Polynomial.norm_sub_le_supDistOn_of_isCompact hK continuousOn_id
      (Polynomial.C c).continuous.continuousOn hz1
    have h2 := Polynomial.norm_sub_le_supDistOn_of_isCompact hK continuousOn_id
      (Polynomial.C c).continuous.continuousOn hz2
    simp only [id_eq, Polynomial.eval_C] at h1 h2 ⊢
    have htri : (1 : ℝ) ≤
        ‖((1 / 2 : ℝ) : ℂ) - c‖ + ‖((-(1 / 2 : ℝ) : ℝ) : ℂ) - c‖ := by
      calc
        (1 : ℝ) = ‖(((1 / 2 : ℝ) : ℂ) - c) - (((-(1 / 2 : ℝ) : ℝ) : ℂ) - c)‖ := by
          have heq :
              (((1 / 2 : ℝ) : ℂ) - c) - (((-(1 / 2 : ℝ) : ℝ) : ℂ) - c) = (1 : ℂ) := by
            push_cast; ring
          rw [heq, norm_one]
        _ ≤ ‖((1 / 2 : ℝ) : ℂ) - c‖ + ‖((-(1 / 2 : ℝ) : ℝ) : ℂ) - c‖ :=
          norm_sub_le _ _
    linarith

/-- **Sharp non-normal counterexample**: for $A = E_{0,1} \in M_2(\mathbb{C})$ and any $K < 2$,
`A.IsSpectralSetBound id A K` fails. -/
theorem not_isSpectralSetBound_single_zero_one_fin_two_of_lt_two {K : ℝ} (hK : K < 2) :
    ¬ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)).IsSpectralSetBound id
        (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) K := by
  intro hspec
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have h0 := hspec 0
  have hnorm : ‖A - Polynomial.aeval A (0 : ℂ[X])‖ = 1 := by
    simp [A]
  have hsup :
      Polynomial.supDistOn A.numericalRange id (fun z ↦ (0 : ℂ[X]).eval z) ≤ 1 / 2 := by
    rw [show A = Matrix.single 0 1 1 from rfl, numericalRange_single_zero_one_fin_two]
    have hbdd := Polynomial.bddAbove_norm_sub_image_of_isCompact
      (isCompact_closedBall (0 : ℂ) (1 / 2)) continuousOn_id (0 : ℂ[X]).continuous.continuousOn
    refine (Polynomial.supDistOn_le_iff hbdd (by norm_num)).mpr fun z hz ↦ ?_
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hsup_nonneg :
      0 ≤ Polynomial.supDistOn A.numericalRange id (fun z ↦ (0 : ℂ[X]).eval z) :=
    Polynomial.supDistOn_nonneg _ _ _
  rw [hnorm] at h0
  rcases le_or_gt K 0 with hK0 | hKpos
  · have : K * Polynomial.supDistOn A.numericalRange id (fun z ↦ (0 : ℂ[X]).eval z) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hK0 hsup_nonneg
    linarith
  · have : K * Polynomial.supDistOn A.numericalRange id (fun z ↦ (0 : ℂ[X]).eval z) ≤
        K * (1 / 2) := mul_le_mul_of_nonneg_left hsup hKpos.le
    linarith

/-- In particular, $K = 1$ fails for the non-normal matrix `Matrix.single 0 1 (1 : ℂ)`. -/
theorem not_isSpectralSetBound_single_zero_one_fin_two_one :
    ¬ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)).IsSpectralSetBound id
        (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) 1 :=
  not_isSpectralSetBound_single_zero_one_fin_two_of_lt_two (by norm_num)

/-- Entrywise sharpness witness for $A = E_{0,1} \in M_2(\mathbb{C})$:
`polyApproxError A.numericalRange id 0 = 1 / 2 < 1 = ‖A 0 1‖`. -/
theorem polyApproxError_lt_norm_apply_single_zero_one_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    Polynomial.polyApproxError A.numericalRange id 0 = 1 / 2 ∧
      ‖A 0 1‖ = 1 ∧ Polynomial.polyApproxError A.numericalRange id 0 < ‖A 0 1‖ := by
  dsimp only
  have herr := polyApproxError_numericalRange_single_zero_one_fin_two_zero
  have hentry : ‖(Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)) 0 1‖ = 1 := by simp
  exact ⟨herr, hentry, by linarith⟩

end NonNormalCounterexample

/-! ### Cartesian Decomposition and Enclosing Disks for Numerical Ranges -/

section CartesianPartsAlgebra

variable {n : Type*}

/-- The Hermitian part `(ℜ A : Matrix n n ℂ) = (1 / 2 : ℂ) • (A + Aᴴ)` of a complex square
matrix `A`, defined via Mathlib's `realPart` (`ComplexStarModule`). -/
@[expose] def hermitianPart (A : Matrix n n ℂ) : Matrix n n ℂ := (ℜ A : Matrix n n ℂ)

/-- `Matrix.hermitianPart` is definitionally Mathlib's `realPart` (`ℜ`). -/
theorem hermitianPart_eq_realPart (A : Matrix n n ℂ) :
    A.hermitianPart = (ℜ A : Matrix n n ℂ) := rfl

/-- Explicit formula for `Matrix.hermitianPart` in terms of `A` and `Aᴴ`. -/
theorem hermitianPart_def (A : Matrix n n ℂ) :
    A.hermitianPart = (1 / 2 : ℂ) • (A + Aᴴ) := by
  rw [hermitianPart, realPart_apply_coe, star_eq_conjTranspose, ← Complex.coe_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_ofNat, one_div]

/-- Entrywise evaluation of `Matrix.hermitianPart`. -/
@[simp, grind =]
theorem hermitianPart_apply (A : Matrix n n ℂ) (i j : n) :
    A.hermitianPart i j = (1 / 2 : ℂ) * (A i j + star (A j i)) := by
  simp [hermitianPart_def]

/-- The Hermitian imaginary factor `(ℑ A : Matrix n n ℂ) = (-Complex.I / 2 : ℂ) • (A - Aᴴ)` in
the Cartesian (Toeplitz) decomposition $A = H(A) + i S(A)$ of a complex square matrix `A`,
defined via Mathlib's `imaginaryPart` (`ComplexStarModule`). -/
@[expose] def skewHermitianPart (A : Matrix n n ℂ) : Matrix n n ℂ := (ℑ A : Matrix n n ℂ)

/-- `Matrix.skewHermitianPart` is definitionally Mathlib's `imaginaryPart` (`ℑ`). -/
theorem skewHermitianPart_eq_imaginaryPart (A : Matrix n n ℂ) :
    A.skewHermitianPart = (ℑ A : Matrix n n ℂ) := rfl

/-- Explicit formula for `Matrix.skewHermitianPart` in terms of `A` and `Aᴴ`. -/
theorem skewHermitianPart_def (A : Matrix n n ℂ) :
    A.skewHermitianPart = (-Complex.I / 2 : ℂ) • (A - Aᴴ) := by
  rw [skewHermitianPart, imaginaryPart_apply_coe, star_eq_conjTranspose, ← Complex.coe_smul,
    smul_smul]
  congr 1
  simp [div_eq_mul_inv]

/-- Entrywise evaluation of `Matrix.skewHermitianPart`. -/
@[simp, grind =]
theorem skewHermitianPart_apply (A : Matrix n n ℂ) (i j : n) :
    A.skewHermitianPart i j = (-Complex.I / 2 : ℂ) * (A i j - star (A j i)) := by
  simp [skewHermitianPart_def]

/-- `A.hermitianPart` is always Hermitian. -/
theorem isHermitian_hermitianPart (A : Matrix n n ℂ) : A.hermitianPart.IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (ℜ A).prop

/-- `A.skewHermitianPart` is always Hermitian. -/
theorem isHermitian_skewHermitianPart (A : Matrix n n ℂ) : A.skewHermitianPart.IsHermitian :=
  isHermitian_iff_isSelfAdjoint.mpr (ℑ A).prop

/-- The Hermitian part of the zero matrix is `0`. -/
@[simp, grind =]
theorem hermitianPart_zero : (0 : Matrix n n ℂ).hermitianPart = 0 := by
  simp [hermitianPart]

/-- The Hermitian imaginary factor of the zero matrix is `0`. -/
@[simp, grind =]
theorem skewHermitianPart_zero : (0 : Matrix n n ℂ).skewHermitianPart = 0 := by
  simp [skewHermitianPart]

/-- Additivity of `Matrix.hermitianPart`. -/
@[simp, grind =]
theorem hermitianPart_add (A B : Matrix n n ℂ) :
    (A + B).hermitianPart = A.hermitianPart + B.hermitianPart := by
  simp [hermitianPart]

/-- Additivity of `Matrix.skewHermitianPart`. -/
@[simp, grind =]
theorem skewHermitianPart_add (A B : Matrix n n ℂ) :
    (A + B).skewHermitianPart = A.skewHermitianPart + B.skewHermitianPart := by
  simp [skewHermitianPart]

/-- Conjugate transposition fixes `Matrix.hermitianPart`. -/
@[simp, grind =]
theorem hermitianPart_conjTranspose (A : Matrix n n ℂ) :
    Aᴴ.hermitianPart = A.hermitianPart := by
  simp [hermitianPart, realPart_apply_coe, star_eq_conjTranspose, add_comm]

/-- Conjugate transposition negates `Matrix.skewHermitianPart`. -/
@[simp, grind =]
theorem skewHermitianPart_conjTranspose (A : Matrix n n ℂ) :
    Aᴴ.skewHermitianPart = -A.skewHermitianPart := by
  simp [skewHermitianPart, imaginaryPart_apply_coe, star_eq_conjTranspose, ← smul_neg, neg_sub]

/-- A Hermitian matrix equals its own `Matrix.hermitianPart`. -/
theorem IsHermitian.hermitianPart_eq {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.hermitianPart = A :=
  (isHermitian_iff_isSelfAdjoint.mp hA).coe_realPart

/-- A Hermitian matrix has zero `Matrix.skewHermitianPart`. -/
theorem IsHermitian.skewHermitianPart_eq_zero {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.skewHermitianPart = 0 := by
  simp [skewHermitianPart, imaginaryPart_eq_zero_iff.mpr (isHermitian_iff_isSelfAdjoint.mp hA)]

/-- **Cartesian (Toeplitz) decomposition**: every complex square matrix decomposes as
`A = A.hermitianPart + Complex.I • A.skewHermitianPart` with both factors Hermitian. -/
theorem eq_hermitianPart_add_I_smul_skewHermitianPart (A : Matrix n n ℂ) :
    A = A.hermitianPart + Complex.I • A.skewHermitianPart :=
  (realPart_add_I_smul_imaginaryPart A).symm

end CartesianPartsAlgebra

section CartesianDecomposition

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inner_conjTranspose_toEuclideanLin (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪x, Aᴴ.toEuclideanLin x⟫_ℂ = star ⟪x, A.toEuclideanLin x⟫_ℂ := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right, RCLike.star_def,
    inner_conj_symm]

/-- Quadratic form of `A.hermitianPart` equals the real part of the quadratic form of `A`. -/
theorem inner_hermitianPart_eq_re (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪x, A.hermitianPart.toEuclideanLin x⟫_ℂ =
      ((⟪x, A.toEuclideanLin x⟫_ℂ).re : ℂ) := by
  have hadj := inner_conjTranspose_toEuclideanLin A x
  set z : ℂ := ⟪x, A.toEuclideanLin x⟫_ℂ
  rw [hermitianPart_def, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
    inner_smul_right, inner_add_right, hadj]
  apply Complex.ext <;> simp <;> ring

/-- Quadratic form of `A.skewHermitianPart` equals the imaginary part of the quadratic form of
`A`. -/
theorem inner_skewHermitianPart_eq_im (A : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪x, A.skewHermitianPart.toEuclideanLin x⟫_ℂ =
      ((⟪x, A.toEuclideanLin x⟫_ℂ).im : ℂ) := by
  have hadj := inner_conjTranspose_toEuclideanLin A x
  set z : ℂ := ⟪x, A.toEuclideanLin x⟫_ℂ
  rw [skewHermitianPart_def, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    inner_smul_right, inner_sub_right, hadj]
  apply Complex.ext <;> simp <;> ring

/-- For every `z ∈ A.numericalRange`, `(z.re : ℂ) ∈ A.hermitianPart.numericalRange`. -/
theorem ofReal_re_mem_numericalRange_hermitianPart {A : Matrix n n ℂ} {z : ℂ}
    (hz : z ∈ A.numericalRange) : (z.re : ℂ) ∈ A.hermitianPart.numericalRange := by
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  exact mem_numericalRange_iff.mpr ⟨x, hx, A.inner_hermitianPart_eq_re x⟩

/-- For every `z ∈ A.numericalRange`, `(z.im : ℂ) ∈ A.skewHermitianPart.numericalRange`. -/
theorem ofReal_im_mem_numericalRange_skewHermitianPart {A : Matrix n n ℂ} {z : ℂ}
    (hz : z ∈ A.numericalRange) : (z.im : ℂ) ∈ A.skewHermitianPart.numericalRange := by
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
  exact mem_numericalRange_iff.mpr ⟨x, hx, A.inner_skewHermitianPart_eq_im x⟩

/-- The real projection of `A.numericalRange` coincides with that of `A.hermitianPart`. -/
theorem image_re_numericalRange_eq_hermitianPart_re (A : Matrix n n ℂ) :
    Complex.re '' A.numericalRange = Complex.re '' A.hermitianPart.numericalRange := by
  simpa [hermitianPart_def] using A.image_re_numericalRange_eq_hermitianPart

/-- The imaginary projection of `A.numericalRange` equals the real projection of
`A.skewHermitianPart.numericalRange`. -/
theorem image_im_numericalRange_eq_skewHermitianPart_re (A : Matrix n n ℂ) :
    Complex.im '' A.numericalRange = Complex.re '' A.skewHermitianPart.numericalRange := by
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(z.im : ℂ), ofReal_im_mem_numericalRange_skewHermitianPart hz, rfl⟩
  · rintro ⟨w, hw, hr⟩
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hw
    refine ⟨⟪x, A.toEuclideanLin x⟫_ℂ, mem_numericalRange_iff.mpr ⟨x, hx, rfl⟩, ?_⟩
    rw [A.inner_skewHermitianPart_eq_im x, Complex.ofReal_re] at hr
    exact hr

/-- **Hermitian numerical-range eigenvalue interval bound**: for any Hermitian matrix `H` over
`[RCLike 𝕜]`, if every eigenvalue of `H` lies in `Set.Icc a b`, then every
`w ∈ H.numericalRange` satisfies `RCLike.re w ∈ Set.Icc a b`. -/
theorem IsHermitian.re_mem_Icc_of_eigenvalues_mem_Icc {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix n n 𝕜} (hH : H.IsHermitian) {a b : ℝ}
    (heig : ∀ i : n, hH.eigenvalues i ∈ Set.Icc a b)
    {w : 𝕜} (hw : w ∈ H.numericalRange) : RCLike.re w ∈ Set.Icc a b := by
  obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hw
  let e := hH.eigenvectorBasis
  have hx_expand : x = ∑ i : n, ⟪e i, x⟫_𝕜 • e i := (e.sum_repr' x).symm
  have hHe : ∀ i : n, H.toEuclideanLin (e i) = (hH.eigenvalues i : 𝕜) • e i := fun i ↦ by
    apply WithLp.ofLp_injective 2
    change H *ᵥ (e i).ofLp = (hH.eigenvalues i : 𝕜) • (e i).ofLp
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    exact hH.mulVec_eigenvectorBasis i
  have hHx : H.toEuclideanLin x =
      ∑ i : n, ((hH.eigenvalues i : 𝕜) * ⟪e i, x⟫_𝕜) • e i := by
    conv_lhs => rw [hx_expand]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hHe i, smul_smul, mul_comm]
  have hinner : ⟪x, H.toEuclideanLin x⟫_𝕜 =
      ∑ i : n, ((hH.eigenvalues i * ‖⟪e i, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hHx, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, mul_assoc, ← inner_conj_symm x (e i), RCLike.mul_conj,
      RCLike.ofReal_mul, RCLike.ofReal_pow]
  have hsum_w : ∑ i : n, ‖⟪e i, x⟫_𝕜‖ ^ 2 = 1 := by
    have hparse := e.sum_sq_norm_inner_right x
    rwa [hx, one_pow] at hparse
  have hre : RCLike.re ⟪x, H.toEuclideanLin x⟫_𝕜 =
      ∑ i : n, hH.eigenvalues i * ‖⟪e i, x⟫_𝕜‖ ^ 2 := by
    rw [hinner, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ RCLike.ofReal_re _
  rw [hre]
  refine ⟨?_, ?_⟩
  · calc
      a = ∑ i : n, a * ‖⟪e i, x⟫_𝕜‖ ^ 2 := by rw [← Finset.mul_sum, hsum_w, mul_one]
      _ ≤ ∑ i : n, hH.eigenvalues i * ‖⟪e i, x⟫_𝕜‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig i).1 (sq_nonneg _)
  · calc
      ∑ i : n, hH.eigenvalues i * ‖⟪e i, x⟫_𝕜‖ ^ 2
        ≤ ∑ i : n, b * ‖⟪e i, x⟫_𝕜‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig i).2 (sq_nonneg _)
      _ = b := by rw [← Finset.mul_sum, hsum_w, mul_one]

/-- **Cartesian enclosing closed disk for `A.numericalRange`**: if the numerical ranges of
`A.hermitianPart` and `A.skewHermitianPart` have real parts lying in `[a, b]` and `[c, d]`,
respectively, then `A.numericalRange` is contained in the closed disk centered at
`⟨(a + b) / 2, (c + d) / 2⟩` of radius `Real.sqrt (((b - a) / 2) ^ 2 + ((d - c) / 2) ^ 2)`. -/
theorem numericalRange_subset_closedBall_of_cartesian_bounds {A : Matrix n n ℂ} {a b c d : ℝ}
    (hH : ∀ w ∈ A.hermitianPart.numericalRange, w.re ∈ Set.Icc a b)
    (hS : ∀ w ∈ A.skewHermitianPart.numericalRange, w.re ∈ Set.Icc c d) :
    A.numericalRange ⊆
      Metric.closedBall (⟨(a + b) / 2, (c + d) / 2⟩ : ℂ)
        (Real.sqrt (((b - a) / 2) ^ 2 + ((d - c) / 2) ^ 2)) := by
  intro z hz
  have hre : z.re ∈ Set.Icc a b := by
    simpa using hH (z.re : ℂ) (ofReal_re_mem_numericalRange_hermitianPart hz)
  have him : z.im ∈ Set.Icc c d := by
    simpa using hS (z.im : ℂ) (ofReal_im_mem_numericalRange_skewHermitianPart hz)
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre_sq : (z.re - (a + b) / 2) ^ 2 ≤ ((b - a) / 2) ^ 2 := by
    nlinarith [hre.1, hre.2]
  have him_sq : (z.im - (c + d) / 2) ^ 2 ≤ ((d - c) / 2) ^ 2 := by
    nlinarith [him.1, him.2]
  simp only [Complex.sub_re, Complex.sub_im]
  nlinarith

/-- **Eigenvalue-driven Cartesian enclosing disk**: if the eigenvalues of `A.hermitianPart` lie in
`Set.Icc a b` and the eigenvalues of `A.skewHermitianPart` lie in `Set.Icc c d`, then
`A.numericalRange` lies in the closed disk centered at `⟨(a + b) / 2, (c + d) / 2⟩` of radius
`Real.sqrt (((b - a) / 2) ^ 2 + ((d - c) / 2) ^ 2)`. -/
theorem numericalRange_subset_closedBall_of_eigenvalues_cartesian {A : Matrix n n ℂ}
    {a b c d : ℝ}
    (hH : ∀ i : n, A.isHermitian_hermitianPart.eigenvalues i ∈ Set.Icc a b)
    (hS : ∀ i : n, A.isHermitian_skewHermitianPart.eigenvalues i ∈ Set.Icc c d) :
    A.numericalRange ⊆
      Metric.closedBall (⟨(a + b) / 2, (c + d) / 2⟩ : ℂ)
        (Real.sqrt (((b - a) / 2) ^ 2 + ((d - c) / 2) ^ 2)) :=
  numericalRange_subset_closedBall_of_cartesian_bounds
    (fun _ hw ↦ A.isHermitian_hermitianPart.re_mem_Icc_of_eigenvalues_mem_Icc hH hw)
    (fun _ hw ↦ A.isHermitian_skewHermitianPart.re_mem_Icc_of_eigenvalues_mem_Icc hS hw)

end CartesianDecomposition

/-! ### Concentric Gershgorin Disks for Constant-Diagonal Matrices -/

section ConcentricGershgorin

variable {n K : Type*} [Fintype n] [DecidableEq n]

/-- **Concentric Gershgorin enclosing disk**: if `A` has constant diagonal `A i i = c` and uniform
off-diagonal row-sum bound `A.offDiagRowSum i ≤ R`, then `⋃ i, A.gershgorinRowDisk i` lies in
`Metric.closedBall c R`. -/
theorem iUnion_gershgorinRowDisk_subset_closedBall_of_diag_eq [SeminormedAddCommGroup K]
    {A : Matrix n n K} {c : K} {R : ℝ} (hdiag : ∀ i : n, A i i = c)
    (hR : ∀ i : n, A.offDiagRowSum i ≤ R) :
    (⋃ i : n, A.gershgorinRowDisk i) ⊆ Metric.closedBall c R := by
  refine iUnion_subset fun i z hz ↦ ?_
  rw [A.gershgorinRowDisk_eq_closedBall i, hdiag i] at hz
  exact Metric.closedBall_subset_closedBall (hR i) hz

/-- **Exact concentric Gershgorin disk identity for constant-diagonal (e.g. Toeplitz) matrices**:
on `[Nonempty n]`, if `A i i = c` for all `i : n`, then `⋃ i, A.gershgorinRowDisk i` equals the
single closed disk `Metric.closedBall c (Finset.univ.sup' Finset.univ_nonempty A.offDiagRowSum)`. -/
theorem iUnion_gershgorinRowDisk_eq_closedBall_of_diag_eq [SeminormedAddCommGroup K] [Nonempty n]
    {A : Matrix n n K} {c : K} (hdiag : ∀ i : n, A i i = c) :
    (⋃ i : n, A.gershgorinRowDisk i) =
      Metric.closedBall c (Finset.univ.sup' Finset.univ_nonempty fun i ↦ A.offDiagRowSum i) := by
  refine Subset.antisymm
    (iUnion_gershgorinRowDisk_subset_closedBall_of_diag_eq hdiag fun i ↦
      Finset.le_sup' (fun j ↦ A.offDiagRowSum j) (Finset.mem_univ i)) ?_
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ A.offDiagRowSum i)
  intro z hz
  rw [hi₀, ← hdiag i₀, ← A.gershgorinRowDisk_eq_closedBall i₀] at hz
  exact mem_iUnion.mpr ⟨i₀, hz⟩

/-- **Eigenvalue localization in the concentric Gershgorin disk**: over a normed field, every
eigenvalue of a constant-diagonal matrix `A` (`A i i = c`) lies in the closed disk centered at `c`
of radius `Finset.univ.sup' Finset.univ_nonempty A.offDiagRowSum`. -/
theorem mem_closedBall_of_mulVec_eq_smul_of_diag_eq [NormedField K] [Nonempty n]
    {A : Matrix n n K} {c : K} (hdiag : ∀ i : n, A i i = c)
    {v : n → K} {μ : K} (hAv : A *ᵥ v = μ • v) (hv : v ≠ 0) :
    μ ∈ Metric.closedBall c
      (Finset.univ.sup' Finset.univ_nonempty fun i ↦ A.offDiagRowSum i) := by
  obtain ⟨i, hi⟩ := exists_mem_gershgorinRowDisk_of_mulVec_eq_smul hAv hv
  rw [← iUnion_gershgorinRowDisk_eq_closedBall_of_diag_eq hdiag]
  exact mem_iUnion.mpr ⟨i, hi⟩

end ConcentricGershgorin

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete positive witness over `ℝ`: the real Hermitian matrix `Matrix.diagonal ![1, -1]` on
`Fin 2` satisfies `IsSpectralSetBound` for `id` with `K = 1`. -/
theorem isSpectralSetBound_one_diagonal_fin_two_real :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
    A.IsHermitian ∧ A.IsSpectralSetBound id A 1 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  have hA : A.IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro i; fin_cases i <;> simp [isSelfAdjoint_iff]
  have hspec := hA.isSpectralSetBound_cfc (f := id) continuousOn_id
  rw [cfc_id ℝ A hA.isSelfAdjoint] at hspec
  exact ⟨hA, hspec⟩

/-- Concrete positive witness over `ℂ`: the complex Hermitian matrix `Matrix.diagonal ![1, -1]` on
`Fin 2` satisfies `IsSpectralSetBound` for `id` with `K = 1`. -/
theorem isSpectralSetBound_one_diagonal_fin_two_complex :
    let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
    A.IsHermitian ∧ A.IsSpectralSetBound id A 1 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1, -1]
  have hA : A.IsHermitian := by
    rw [isHermitian_diagonal_iff]; intro i; fin_cases i <;> simp [isSelfAdjoint_iff]
  have hspec := hA.isSpectralSetBound_cfc_complex (f := id) continuousOn_id
  have := hA.isSelfAdjoint.isStarNormal
  rw [cfc_id ℂ A] at hspec
  exact ⟨hA, hspec⟩

/-- Non-vacuity and non-tautology witnesses on `Matrix (Fin 2) (Fin 2) ℂ`: there exist matrices
both satisfying and failing `IsSpectralSetBound` with `K = 1` for `f = id`. -/
theorem exists_isSpectralSetBound_one_and_not_fin_two :
    (∃ A : Matrix (Fin 2) (Fin 2) ℂ, A.IsSpectralSetBound id A 1) ∧
      (∃ B : Matrix (Fin 2) (Fin 2) ℂ, ¬ B.IsSpectralSetBound id B 1) :=
  ⟨⟨diagonal ![1, -1], isSpectralSetBound_one_diagonal_fin_two_complex.2⟩,
    ⟨Matrix.single 0 1 1, not_isSpectralSetBound_single_zero_one_fin_two_one⟩⟩

end Witnesses

end Matrix
