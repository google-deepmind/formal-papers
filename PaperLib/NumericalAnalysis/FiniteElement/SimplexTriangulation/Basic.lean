module

public import PaperLib.AlgebraicTopology.SimplicialComplex.KuhnTriangulation.Grid
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Convex.Lipschitz

/-!
# Geometric Kuhn Simplicial Triangulations and Piecewise-Affine Nodal Interpolation

Constructs finite closed-cover Lipschitz gluing on convex domains, standard and
$\varepsilon$-trimmed probability simplices with homothetic bijections, geometric Kuhn simplex
cells and cumulative coordinates on top of
`PaperLib.AlgebraicTopology.SimplicialComplex.KuhnTriangulation.Grid`, explicit barycentric
decomposition and shared-face well-definedness, and the basic algebraic API of the conforming
piecewise-affine nodal interpolant `kuhnInterp`.

## Main declarations

- **Finite closed-cover Lipschitz gluing**: `lipschitzOnWith_of_finite_closed_cover`,
  `norm_sub_le_of_finite_closed_cover`.
- **Standard and trimmed simplices & homothety**: `stdSimplexSet`, `trimmedSimplexSet`,
  `convex_stdSimplexSet`, `convex_trimmedSimplexSet`, `simplexHomothety`, `simplexHomothetyInv`,
  `simplexHomothetyInv_simplexHomothety`, `simplexHomothety_simplexHomothetyInv`,
  `mapsTo_simplexHomothety`, `mapsTo_simplexHomothetyInv`, `bijOn_simplexHomothety`,
  `norm_simplexHomothety_sub`, `norm_simplexHomothetyInv_sub`, `simplexHomothety_sum`.
- **Geometric Kuhn triangulation**: `kuhnNode`, `kuhnSimplexCell`, `cumulCoord`,
  `norm_kuhnNode_gridKuhnVertex_sub_le`, `norm_kuhnNode_gridKuhnVertex_succ_sub_castSucc`,
  `diam_kuhnSimplexCell_le`, `abs_cumulCoord_sub_le`, `kuhnSum_eq_of_eq_barycentric`,
  `exists_kuhnSimplex_barycentric`, `GridKuhnSimplex`,
  `stdSimplexSet_subset_iUnion_kuhnSimplexCell`.
- **Piecewise-affine Kuhn interpolant (basic API)**: `kuhnInterp`, `kuhnInterp_def`,
  `kuhnInterp_eq_sum_of_barycentric`, `kuhnInterp_of_notMem`, `kuhnInterp_kuhnNode`,
  `kuhnInterp_eq_base_add_sum_on_cell`, `kuhnInterp_sub_eq_sum_on_cell`, `kuhnInterp_add`,
  `kuhnInterp_smul`, `kuhnInterp_sub`, `kuhnInterp_const`, `kuhnInterp_linearMap`,
  `kuhnInterp_affine`, `kuhnInterp_continuousAffineMap`.
-/

@[expose] public section

namespace FiniteElement

open Set
open scoped NNReal

/-! ### 1. Piecewise-Lipschitz Gluing on Finite Closed Covers -/

section FiniteClosedCover

/-- If a convex set `D` in a real normed space is covered by finitely many closed sets `C i`
(`i ∈ s`) on each of which `f` is `K`-Lipschitz on `D ∩ C i`, then `f` is `K`-Lipschitz on `D`. -/
theorem lipschitzOnWith_of_finite_closed_cover {X Y ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [PseudoMetricSpace Y] {D : Set X} (hD : Convex ℝ D) (s : Finset ι)
    (C : ι → Set X) (f : X → Y) (K : ℝ≥0) (hC : ∀ i ∈ s, IsClosed (C i))
    (hcov : D ⊆ ⋃ i ∈ s, C i) (hf : ∀ i ∈ s, LipschitzOnWith K f (D ∩ C i)) :
    LipschitzOnWith K f D :=
  hD.lipschitzOnWith_of_finite_closed_cover (fun i : s ↦ C i.val) (fun i ↦ hC i.val i.property)
    (fun _ hx ↦ let ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hcov hx); mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩)
    (fun i ↦ hf i.val i.property)

/-- Real-valued norm version of `lipschitzOnWith_of_finite_closed_cover`: if `f : X → Y` satisfies
`‖f y - f x‖ ≤ K * ‖y - x‖` on each piece `D ∩ C i` of a finite closed cover of a convex set `D`
with `0 ≤ K`, then the same bound holds globally for all `x, y ∈ D`. -/
theorem norm_sub_le_of_finite_closed_cover {X Y ι : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] {D : Set X} (hD : Convex ℝ D) (s : Finset ι)
    (C : ι → Set X) (f : X → Y) {K : ℝ} (hK : 0 ≤ K) (hC : ∀ i ∈ s, IsClosed (C i))
    (hcov : D ⊆ ⋃ i ∈ s, C i)
    (hf : ∀ i ∈ s, ∀ x ∈ D ∩ C i, ∀ y ∈ D ∩ C i, ‖f y - f x‖ ≤ K * ‖y - x‖)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) : ‖f y - f x‖ ≤ K * ‖y - x‖ := by
  have hlip : LipschitzOnWith ⟨K, hK⟩ f D :=
    lipschitzOnWith_of_finite_closed_cover hD s C f ⟨K, hK⟩ hC hcov fun i hi ↦
      LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
        rw [dist_eq_norm, dist_eq_norm]; exact hf i hi b hb a ha
  have hdist := hlip.dist_le_mul y hy x hx
  rwa [dist_eq_norm, dist_eq_norm] at hdist

end FiniteClosedCover

/-! ### 2. Standard and Trimmed Simplices and Homothety -/

section SimplicesAndHomothety

/-- The standard probability simplex $\mathcal{P}_{m+1} \subset \mathbb{R}^{m+1}$ in
`EuclideanSpace ℝ (Fin (m + 1))`. -/
def stdSimplexSet (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {μ | (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1}

/-- Definitional expansion of `stdSimplexSet`. -/
theorem stdSimplexSet_def (m : ℕ) :
    stdSimplexSet m = {μ : EuclideanSpace ℝ (Fin (m + 1)) | (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1} := rfl

/-- Membership characterization for `stdSimplexSet`. -/
@[simp, grind =] theorem mem_stdSimplexSet_iff {m : ℕ} {μ : EuclideanSpace ℝ (Fin (m + 1))} :
    μ ∈ stdSimplexSet m ↔ (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 := Iff.rfl

/-- The $\varepsilon$-trimmed interior simplex $\mathcal{P}_{m+1,\varepsilon}$ of probability
vectors in `EuclideanSpace ℝ (Fin (m + 1))` with all coordinates at least $\varepsilon$. -/
def trimmedSimplexSet (m : ℕ) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {μ | (∀ i, ε ≤ μ i) ∧ ∑ i, μ i = 1}

/-- Definitional expansion of `trimmedSimplexSet`. -/
theorem trimmedSimplexSet_def (m : ℕ) (ε : ℝ) :
    trimmedSimplexSet m ε =
      {μ : EuclideanSpace ℝ (Fin (m + 1)) | (∀ i, ε ≤ μ i) ∧ ∑ i, μ i = 1} := rfl

/-- Membership characterization for `trimmedSimplexSet`. -/
@[simp, grind =] theorem mem_trimmedSimplexSet_iff {m : ℕ} {ε : ℝ}
    {μ : EuclideanSpace ℝ (Fin (m + 1))} :
    μ ∈ trimmedSimplexSet m ε ↔ (∀ i, ε ≤ μ i) ∧ ∑ i, μ i = 1 := Iff.rfl

/-- At `ε = 0`, `trimmedSimplexSet m 0` coincides with `stdSimplexSet m`. -/
@[simp] theorem trimmedSimplexSet_zero (m : ℕ) : trimmedSimplexSet m 0 = stdSimplexSet m := rfl

/-- `stdSimplexSet m` is convex. -/
theorem convex_stdSimplexSet (m : ℕ) : Convex ℝ (stdSimplexSet m) := fun _ hx _ hy a b ha hb hab ↦
  ⟨fun i ↦ by simpa using add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]⟩

/-- `trimmedSimplexSet m ε` is convex for every `ε : ℝ`. -/
theorem convex_trimmedSimplexSet (m : ℕ) (ε : ℝ) : Convex ℝ (trimmedSimplexSet m ε) :=
  fun x hx y hy a b ha hb hab ↦
  ⟨fun i ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact (by rw [← add_mul, hab, one_mul] : ε = a * ε + b * ε).le.trans
      (add_le_add (mul_le_mul_of_nonneg_left (hx.1 i) ha) (mul_le_mul_of_nonneg_left (hy.1 i) hb)),
   by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]⟩

/-- Homothety $F_\varepsilon(\mu)_i = (1 - (m + 1)\varepsilon)\mu_i + \varepsilon$ mapping
`stdSimplexSet m` onto `trimmedSimplexSet m ε`. -/
noncomputable def simplexHomothety (m : ℕ) (ε : ℝ)
    (μ : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun i ↦ (1 - ((m + 1 : ℕ) : ℝ) * ε) * μ i + ε

/-- Definitional expansion of `simplexHomothety`. -/
theorem simplexHomothety_def (m : ℕ) (ε : ℝ) (μ : EuclideanSpace ℝ (Fin (m + 1))) :
    simplexHomothety m ε μ = WithLp.toLp 2 fun i ↦ (1 - ((m + 1 : ℕ) : ℝ) * ε) * μ i + ε := rfl

/-- Coordinate evaluation of `simplexHomothety`. -/
@[simp, grind =] theorem simplexHomothety_apply (m : ℕ) (ε : ℝ)
    (μ : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    simplexHomothety m ε μ i = (1 - ((m + 1 : ℕ) : ℝ) * ε) * μ i + ε := rfl

/-- Inverse homothety $F_\varepsilon^{-1}(\rho)_i =
(\rho_i - \varepsilon) / (1 - (m + 1)\varepsilon)$. -/
noncomputable def simplexHomothetyInv (m : ℕ) (ε : ℝ)
    (ρ : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun i ↦ (ρ i - ε) / (1 - ((m + 1 : ℕ) : ℝ) * ε)

/-- Definitional expansion of `simplexHomothetyInv`. -/
theorem simplexHomothetyInv_def (m : ℕ) (ε : ℝ) (ρ : EuclideanSpace ℝ (Fin (m + 1))) :
    simplexHomothetyInv m ε ρ =
      WithLp.toLp 2 fun i ↦ (ρ i - ε) / (1 - ((m + 1 : ℕ) : ℝ) * ε) := rfl

/-- Coordinate evaluation of `simplexHomothetyInv`. -/
@[simp, grind =] theorem simplexHomothetyInv_apply (m : ℕ) (ε : ℝ)
    (ρ : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    simplexHomothetyInv m ε ρ i = (ρ i - ε) / (1 - ((m + 1 : ℕ) : ℝ) * ε) := rfl

/-- Left inverse identity `F_ε⁻¹ (F_ε μ) = μ` whenever `1 - (m + 1) * ε ≠ 0`. -/
theorem simplexHomothetyInv_simplexHomothety {m : ℕ} {ε : ℝ}
    (hε : 1 - ((m + 1 : ℕ) : ℝ) * ε ≠ 0) (μ : EuclideanSpace ℝ (Fin (m + 1))) :
    simplexHomothetyInv m ε (simplexHomothety m ε μ) = μ := by
  ext i; simp only [simplexHomothetyInv_apply, simplexHomothety_apply, add_sub_cancel_right]
  exact mul_div_cancel_left₀ (μ i) hε

/-- Right inverse identity `F_ε (F_ε⁻¹ ρ) = ρ` whenever `1 - (m + 1) * ε ≠ 0`. -/
theorem simplexHomothety_simplexHomothetyInv {m : ℕ} {ε : ℝ}
    (hε : 1 - ((m + 1 : ℕ) : ℝ) * ε ≠ 0) (ρ : EuclideanSpace ℝ (Fin (m + 1))) :
    simplexHomothety m ε (simplexHomothetyInv m ε ρ) = ρ := by
  ext i; simp only [simplexHomothety_apply, simplexHomothetyInv_apply]
  rw [mul_div_cancel₀ _ hε, sub_add_cancel]

/-- For `(m + 1) * ε < 1`, `simplexHomothety m ε` maps `stdSimplexSet m` into
`trimmedSimplexSet m ε`. -/
theorem mapsTo_simplexHomothety {m : ℕ} {ε : ℝ} (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) :
    MapsTo (simplexHomothety m ε) (stdSimplexSet m) (trimmedSimplexSet m ε) := fun _ hμ ↦
  ⟨fun i ↦ by
    simp only [simplexHomothety_apply]; linarith [mul_nonneg (sub_nonneg.mpr hε.le) (hμ.1 i)], by
    simp only [simplexHomothety_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hμ.2]; ring⟩

/-- For `(m + 1) * ε < 1`, `simplexHomothetyInv m ε` maps `trimmedSimplexSet m ε` into
`stdSimplexSet m`. -/
theorem mapsTo_simplexHomothetyInv {m : ℕ} {ε : ℝ} (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) :
    MapsTo (simplexHomothetyInv m ε) (trimmedSimplexSet m ε) (stdSimplexSet m) := fun _ hρ ↦ by
  have hc : 0 < 1 - ((m + 1 : ℕ) : ℝ) * ε := sub_pos.mpr hε
  refine ⟨fun i ↦ div_nonneg (sub_nonneg.mpr (hρ.1 i)) hc.le, ?_⟩
  simp only [simplexHomothetyInv_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hρ.2]
  exact div_self hc.ne'

/-- For `(m + 1) * ε < 1`, `simplexHomothety m ε` is a bijection onto `trimmedSimplexSet m ε`. -/
theorem bijOn_simplexHomothety {m : ℕ} {ε : ℝ} (hε : ((m + 1 : ℕ) : ℝ) * ε < 1) :
    BijOn (simplexHomothety m ε) (stdSimplexSet m) (trimmedSimplexSet m ε) := by
  have hc : 1 - ((m + 1 : ℕ) : ℝ) * ε ≠ 0 := (sub_pos.mpr hε).ne'
  refine ⟨mapsTo_simplexHomothety hε, fun _ _ _ _ h ↦ ?_, fun ρ hρ ↦
    ⟨simplexHomothetyInv m ε ρ, mapsTo_simplexHomothetyInv hε hρ,
      simplexHomothety_simplexHomothetyInv hc ρ⟩⟩
  have := congrArg (simplexHomothetyInv m ε) h
  rwa [simplexHomothetyInv_simplexHomothety hc, simplexHomothetyInv_simplexHomothety hc] at this

/-- Difference identity `F_ε(μ) - F_ε(ν) = (1 - (m + 1) * ε) • (μ - ν)`. -/
theorem simplexHomothety_sub (m : ℕ) (ε : ℝ) (μ ν : EuclideanSpace ℝ (Fin (m + 1))) :
    simplexHomothety m ε μ - simplexHomothety m ε ν = (1 - ((m + 1 : ℕ) : ℝ) * ε) • (μ - ν) := by
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, simplexHomothety_apply]; ring

/-- Difference identity `F_ε⁻¹(ρ) - F_ε⁻¹(σ) = (1 - (m + 1) * ε)⁻¹ • (ρ - σ)`. -/
theorem simplexHomothetyInv_sub (m : ℕ) (ε : ℝ) (ρ σ : EuclideanSpace ℝ (Fin (m + 1))) :
    simplexHomothetyInv m ε ρ - simplexHomothetyInv m ε σ =
      (1 - ((m + 1 : ℕ) : ℝ) * ε)⁻¹ • (ρ - σ) := by
  ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, simplexHomothetyInv_apply]; ring

/-- Exact Euclidean norm scaling of `simplexHomothety`. -/
theorem norm_simplexHomothety_sub (m : ℕ) (ε : ℝ) (μ ν : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖simplexHomothety m ε μ - simplexHomothety m ε ν‖ =
      |1 - ((m + 1 : ℕ) : ℝ) * ε| * ‖μ - ν‖ := by
  rw [simplexHomothety_sub, norm_smul, Real.norm_eq_abs]

/-- Exact Euclidean norm scaling of `simplexHomothetyInv`. -/
theorem norm_simplexHomothetyInv_sub (m : ℕ) (ε : ℝ) (ρ σ : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖simplexHomothetyInv m ε ρ - simplexHomothetyInv m ε σ‖ =
      |1 - ((m + 1 : ℕ) : ℝ) * ε|⁻¹ * ‖ρ - σ‖ := by
  rw [simplexHomothetyInv_sub, norm_smul, Real.norm_eq_abs, abs_inv]

/-- `simplexHomothety m ε` preserves finite affine (in particular convex) combinations. -/
theorem simplexHomothety_sum {ι : Type*} (s : Finset ι) (m : ℕ) (ε : ℝ) (w : ι → ℝ)
    (hw : ∑ i ∈ s, w i = 1) (x : ι → EuclideanSpace ℝ (Fin (m + 1))) :
    simplexHomothety m ε (∑ i ∈ s, w i • x i) = ∑ i ∈ s, w i • simplexHomothety m ε (x i) := by
  ext j
  simp only [simplexHomothety_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw, one_mul]
  exact congrArg (· + ε) (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Continuity of `simplexHomothety m ε`. -/
theorem continuous_simplexHomothety (m : ℕ) (ε : ℝ) : Continuous (simplexHomothety m ε) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨|1 - ((m + 1 : ℕ) : ℝ) * ε|, abs_nonneg _⟩) fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact (norm_simplexHomothety_sub m ε a b).le).continuous

/-- Continuity of `simplexHomothetyInv m ε`. -/
theorem continuous_simplexHomothetyInv (m : ℕ) (ε : ℝ) : Continuous (simplexHomothetyInv m ε) :=
  (LipschitzWith.of_dist_le_mul
    (K := ⟨|1 - ((m + 1 : ℕ) : ℝ) * ε|⁻¹, inv_nonneg.mpr (abs_nonneg _)⟩) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact (norm_simplexHomothetyInv_sub m ε a b).le).continuous

end SimplicesAndHomothety

/-! ### 3. Geometric Kuhn Triangulation and Exact Barycentric Decomposition -/

section GeometricKuhnTriangulation

/-- Geometric node in `EuclideanSpace ℝ (Fin (m + 1))` for `z : CumulativeGridPoint m J`. -/
noncomputable def kuhnNode (m J : ℕ) (z : CumulativeGridPoint m J) :
    EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (kuhnToSimplex z)

/-- Definitional expansion of `kuhnNode`. -/
theorem kuhnNode_def (m J : ℕ) (z : CumulativeGridPoint m J) :
    kuhnNode m J z = WithLp.toLp 2 (kuhnToSimplex z) := rfl

/-- Coordinate evaluation of `kuhnNode`. -/
@[simp, grind =] theorem kuhnNode_apply (m J : ℕ) (z : CumulativeGridPoint m J) (i : Fin (m + 1)) :
    kuhnNode m J z i = kuhnToSimplex z i := rfl

/-- For `1 ≤ J`, every Kuhn grid node lies in `stdSimplexSet m`. -/
theorem kuhnNode_mem_stdSimplexSet {m J : ℕ} (hJ : 1 ≤ J) (z : CumulativeGridPoint m J) :
    kuhnNode m J z ∈ stdSimplexSet m := ⟨kuhnToSimplex_nonneg z, sum_kuhnToSimplex hJ z⟩

/-- Euclidean distance bound `≤ √(m + 1) / J` between any two vertices of a grid Kuhn simplex. -/
theorem norm_kuhnNode_gridKuhnVertex_sub_le {m J : ℕ} (hJ : 1 ≤ J)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    (k ℓ : Fin (m + 1)) :
    ‖kuhnNode m J (gridKuhnVertex h k) - kuhnNode m J (gridKuhnVertex h ℓ)‖ ≤
      Real.sqrt (m + 1 : ℕ) / (J : ℝ) := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin (m + 1),
      ‖(kuhnNode m J (gridKuhnVertex h k) - kuhnNode m J (gridKuhnVertex h ℓ)) i‖ ^ 2 ≤
      ((m + 1 : ℕ) : ℝ) / (J : ℝ) ^ 2 :=
    (Finset.sum_le_sum (g := fun _ ↦ (1 / (J : ℝ)) ^ 2) fun i _ ↦ by
      rw [PiLp.sub_apply, kuhnNode_apply, kuhnNode_apply, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_kuhnToSimplex_gridKuhnVertex_sub_le hJ h k ℓ i) 2).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hJpos.le])

/-- Exact coordinate difference of consecutive vertices of a grid Kuhn simplex along `π k`. -/
theorem kuhnNode_gridKuhnVertex_succ_sub_castSucc_apply {m J : ℕ}
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    (k : Fin m) (i : Fin (m + 1)) :
    (kuhnNode m J (gridKuhnVertex h k.succ) - kuhnNode m J (gridKuhnVertex h k.castSucc)) i =
      (if i = (π k).castSucc then (1 : ℝ) / (J : ℝ) else 0) -
        (if i = (π k).succ then (1 : ℝ) / (J : ℝ) else 0) := by
  rw [PiLp.sub_apply, kuhnNode_apply, kuhnNode_apply, kuhnToSimplex_apply, kuhnToSimplex_apply,
    coe_gridKuhnVertex, coe_gridKuhnVertex, ← sub_div, ← Int.cast_sub, kuhnBarycentricWeight_def,
    kuhnBarycentricWeight_def]
  have hstep : ∀ p : Fin (m + 2),
      kuhnExtendedCoord m J (kuhnVertex b π k.succ) p -
        kuhnExtendedCoord m J (kuhnVertex b π k.castSucc) p =
      if p = (π k).castSucc.succ then 1 else 0 := fun p ↦ by
    cases p using Fin.cases with
    | zero =>
      rw [kuhnExtendedCoord_zero, kuhnExtendedCoord_zero, sub_self, eq_comm, ite_eq_right_iff]
      exact fun heq ↦ absurd heq.symm (Fin.succ_ne_zero _)
    | succ p' =>
      cases p' using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, kuhnExtendedCoord_last, kuhnExtendedCoord_last, sub_self, eq_comm,
          ite_eq_right_iff]
        intro heq; have hv := congrArg Fin.val heq
        simp only [Fin.val_last, Fin.val_succ, Fin.val_castSucc] at hv; have := (π k).isLt; omega
      | cast r =>
        rw [kuhnExtendedCoord_succ_castSucc, kuhnExtendedCoord_succ_castSucc]
        have hv := congrFun (kuhnVertex_succ_sub_castSucc b π k) r
        simp only [Pi.sub_apply] at hv; rw [hv]
        by_cases hr : r = π k
        · subst hr; simp [Pi.single_eq_same]
        · have hne : r.castSucc.succ ≠ (π k).castSucc.succ := fun heq ↦
            hr (Fin.castSucc_injective m (Fin.succ_injective _ heq))
          simp [Pi.single_eq_of_ne hr, hne]
  have h1 : kuhnExtendedCoord m J (kuhnVertex b π k.succ) i.succ -
      kuhnExtendedCoord m J (kuhnVertex b π k.castSucc) i.succ =
      if i = (π k).castSucc then 1 else 0 := by simpa [Fin.succ_inj] using hstep i.succ
  have hi2 : (i.castSucc = (π k).castSucc.succ) ↔ i = (π k).succ :=
    ⟨fun heq ↦ Fin.ext (by simpa using congrArg Fin.val heq),
      fun heq ↦ Fin.ext (by simpa using congrArg Fin.val heq)⟩
  have h2 : kuhnExtendedCoord m J (kuhnVertex b π k.succ) i.castSucc -
      kuhnExtendedCoord m J (kuhnVertex b π k.castSucc) i.castSucc =
      if i = (π k).succ then 1 else 0 := by simpa [hi2] using hstep i.castSucc
  have hnum : (kuhnExtendedCoord m J (kuhnVertex b π k.succ) i.succ -
      kuhnExtendedCoord m J (kuhnVertex b π k.succ) i.castSucc) -
      (kuhnExtendedCoord m J (kuhnVertex b π k.castSucc) i.succ -
        kuhnExtendedCoord m J (kuhnVertex b π k.castSucc) i.castSucc) =
      (if i = (π k).castSucc then (1 : ℤ) else 0) -
        (if i = (π k).succ then (1 : ℤ) else 0) := by linarith
  rw [hnum]; push_cast; rw [sub_div]; congr 1 <;> split_ifs <;> simp

/-- Exact Euclidean length `√2 / J` of every consecutive edge of a grid Kuhn simplex. -/
theorem norm_kuhnNode_gridKuhnVertex_succ_sub_castSucc {m J : ℕ} (hJ : 1 ≤ J)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π) (k : Fin m) :
    ‖kuhnNode m J (gridKuhnVertex h k.succ) - kuhnNode m J (gridKuhnVertex h k.castSucc)‖ =
      Real.sqrt 2 / (J : ℝ) := by
  have hJpos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne : (π k).castSucc ≠ (π k).succ := fun heq ↦ by
    have hv := congrArg Fin.val heq; simp at hv
  rw [EuclideanSpace.norm_eq]
  have hterm : ∀ i : Fin (m + 1),
      ‖(kuhnNode m J (gridKuhnVertex h k.succ) -
        kuhnNode m J (gridKuhnVertex h k.castSucc)) i‖ ^ 2 =
      (if i = (π k).castSucc then (1 / (J : ℝ)) ^ 2 else 0) +
        (if i = (π k).succ then (1 / (J : ℝ)) ^ 2 else 0) := fun i ↦ by
    rw [kuhnNode_gridKuhnVertex_succ_sub_castSucc_apply]
    by_cases h1 : i = (π k).castSucc
    · subst h1; simp [hne]
    · by_cases h2 : i = (π k).succ
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hsum : ∑ i : Fin (m + 1),
      ‖(kuhnNode m J (gridKuhnVertex h k.succ) -
        kuhnNode m J (gridKuhnVertex h k.castSucc)) i‖ ^ 2 = 2 / (J : ℝ) ^ 2 := by
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rw [hsum, Real.sqrt_div (by positivity), Real.sqrt_sq hJpos.le]

/-- Geometric Kuhn simplex cell associated to `h : IsGridKuhnSimplex m J b π`. -/
noncomputable def kuhnSimplexCell (m J : ℕ) {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)}
    (h : IsGridKuhnSimplex m J b π) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  convexHull ℝ (Set.range fun k : Fin (m + 1) ↦ kuhnNode m J (gridKuhnVertex h k))

/-- Definitional expansion of `kuhnSimplexCell`. -/
theorem kuhnSimplexCell_def (m J : ℕ) {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)}
    (h : IsGridKuhnSimplex m J b π) :
    kuhnSimplexCell m J h =
      convexHull ℝ (Set.range fun k : Fin (m + 1) ↦ kuhnNode m J (gridKuhnVertex h k)) := rfl

/-- Characterization of membership in `kuhnSimplexCell m J h` via barycentric coordinates. -/
theorem mem_kuhnSimplexCell_iff {m J : ℕ} {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)}
    (h : IsGridKuhnSimplex m J b π) {μ : EuclideanSpace ℝ (Fin (m + 1))} :
    μ ∈ kuhnSimplexCell m J h ↔
      ∃ w : Fin (m + 1) → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
        ∑ k, w k • kuhnNode m J (gridKuhnVertex h k) = μ := by
  rw [kuhnSimplexCell_def, convexHull_range_eq_exists_affineCombination]
  refine ⟨?_, fun ⟨w, hw0, hw1, hsum⟩ ↦ ⟨Finset.univ, w, fun k _ ↦ hw0 k, hw1,
    (Finset.affineCombination_eq_linear_combination _ _ _ hw1).trans hsum⟩⟩
  rintro ⟨t, w, hw0, hw1, hcomb⟩
  refine ⟨fun k ↦ if k ∈ t then w k else 0,
    fun k ↦ by by_cases hk : k ∈ t <;> simp [hk, hw0 k],
    by simpa [Finset.sum_ite_mem, Finset.univ_inter] using hw1, ?_⟩
  rw [← hcomb, Finset.affineCombination_eq_linear_combination _ _ _ hw1]; simp

/-- Every vertex of a grid Kuhn simplex belongs to its geometric cell. -/
theorem kuhnNode_gridKuhnVertex_mem_kuhnSimplexCell {m J : ℕ}
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π) (k : Fin (m + 1)) :
    kuhnNode m J (gridKuhnVertex h k) ∈ kuhnSimplexCell m J h := subset_convexHull ℝ _ ⟨k, rfl⟩

/-- Compactness of `kuhnSimplexCell m J h`. -/
theorem isCompact_kuhnSimplexCell {m J : ℕ} {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)}
    (h : IsGridKuhnSimplex m J b π) : IsCompact (kuhnSimplexCell m J h) :=
  (Set.finite_range _).isCompact_convexHull ℝ

/-- Closedness of `kuhnSimplexCell m J h`. -/
theorem isClosed_kuhnSimplexCell {m J : ℕ} {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)}
    (h : IsGridKuhnSimplex m J b π) : IsClosed (kuhnSimplexCell m J h) :=
  (isCompact_kuhnSimplexCell h).isClosed

/-- Convexity of `kuhnSimplexCell m J h`. -/
theorem convex_kuhnSimplexCell {m J : ℕ} {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)}
    (h : IsGridKuhnSimplex m J b π) : Convex ℝ (kuhnSimplexCell m J h) := convex_convexHull ℝ _

/-- Every geometric Kuhn simplex cell is contained in `stdSimplexSet m` for `1 ≤ J`. -/
theorem kuhnSimplexCell_subset_stdSimplexSet {m J : ℕ} (hJ : 1 ≤ J)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π) :
    kuhnSimplexCell m J h ⊆ stdSimplexSet m :=
  convexHull_min (by rintro _ ⟨k, rfl⟩; exact kuhnNode_mem_stdSimplexSet hJ _)
    (convex_stdSimplexSet m)

/-- Euclidean diameter bound `‖x - y‖ ≤ √(m + 1) / J` on `kuhnSimplexCell m J h`. -/
theorem diam_kuhnSimplexCell_le {m J : ℕ} (hJ : 1 ≤ J)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ kuhnSimplexCell m J h) (hy : y ∈ kuhnSimplexCell m J h) :
    ‖x - y‖ ≤ Real.sqrt (m + 1 : ℕ) / (J : ℝ) := by
  obtain ⟨wx, hwx0, hwx1, rfl⟩ := (mem_kuhnSimplexCell_iff h).mp hx
  obtain ⟨wy, hwy0, hwy1, rfl⟩ := (mem_kuhnSimplexCell_iff h).mp hy
  have hdiff : (∑ k, wx k • kuhnNode m J (gridKuhnVertex h k)) -
      (∑ ℓ, wy ℓ • kuhnNode m J (gridKuhnVertex h ℓ)) =
      ∑ k, wx k • ∑ ℓ, wy ℓ •
        (kuhnNode m J (gridKuhnVertex h k) - kuhnNode m J (gridKuhnVertex h ℓ)) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hwy1, one_smul, Finset.smul_sum]
    rw [Finset.sum_comm]; simp only [← Finset.sum_smul, hwx1, one_smul]
  rw [hdiff]
  refine ((norm_sum_le _ _).trans <|
    Finset.sum_le_sum (g := fun k ↦ wx k * (Real.sqrt (m + 1 : ℕ) / (J : ℝ))) fun k _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, hwx1, one_mul])
  rw [norm_smul, Real.norm_of_nonneg (hwx0 k)]
  refine mul_le_mul_of_nonneg_left (((norm_sum_le _ _).trans <|
    Finset.sum_le_sum (g := fun ℓ ↦ wy ℓ * (Real.sqrt (m + 1 : ℕ) / (J : ℝ))) fun ℓ _ ↦ ?_).trans_eq
    (by rw [← Finset.sum_mul, hwy1, one_mul])) (hwx0 k)
  rw [norm_smul, Real.norm_of_nonneg (hwy0 ℓ)]
  exact mul_le_mul_of_nonneg_left (norm_kuhnNode_gridKuhnVertex_sub_le hJ h k ℓ) (hwy0 ℓ)

/-- Scaled cumulative coordinate map `cumulCoord m J μ r = J * ∑_{i ≤ r} μ i` for `r : Fin m`. -/
noncomputable def cumulCoord (m J : ℕ) (μ : EuclideanSpace ℝ (Fin (m + 1))) (r : Fin m) : ℝ :=
  (J : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ (r : ℕ)), μ i

/-- Definitional expansion of `cumulCoord`. -/
theorem cumulCoord_def (m J : ℕ) (μ : EuclideanSpace ℝ (Fin (m + 1))) (r : Fin m) :
    cumulCoord m J μ r =
      (J : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ (r : ℕ)), μ i := rfl

/-- Coordinate evaluation of `cumulCoord`. -/
@[simp, grind =] theorem cumulCoord_apply (m J : ℕ) (μ : EuclideanSpace ℝ (Fin (m + 1)))
    (r : Fin m) : cumulCoord m J μ r =
      (J : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ (r : ℕ)), μ i := rfl

/-- Additivity of `cumulCoord m J` in `μ`. -/
theorem cumulCoord_add (m J : ℕ) (μ ν : EuclideanSpace ℝ (Fin (m + 1))) (r : Fin m) :
    cumulCoord m J (μ + ν) r = cumulCoord m J μ r + cumulCoord m J ν r := by
  simp only [cumulCoord_apply, PiLp.add_apply, Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `cumulCoord m J` in `μ`. -/
theorem cumulCoord_smul (m J : ℕ) (c : ℝ) (μ : EuclideanSpace ℝ (Fin (m + 1))) (r : Fin m) :
    cumulCoord m J (c • μ) r = c * cumulCoord m J μ r := by
  simp only [cumulCoord_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Subtraction linearity of `cumulCoord m J` in `μ`. -/
theorem cumulCoord_sub (m J : ℕ) (μ ν : EuclideanSpace ℝ (Fin (m + 1))) (r : Fin m) :
    cumulCoord m J (μ - ν) r = cumulCoord m J μ r - cumulCoord m J ν r := by
  simp only [cumulCoord_apply, PiLp.sub_apply, Finset.sum_sub_distrib, mul_sub]

/-- Finite linear-combination identity for `cumulCoord m J`. -/
theorem cumulCoord_sum {ι : Type*} (s : Finset ι) (m J : ℕ) (w : ι → ℝ)
    (x : ι → EuclideanSpace ℝ (Fin (m + 1))) (r : Fin m) :
    cumulCoord m J (∑ k ∈ s, w k • x k) r = ∑ k ∈ s, w k * cumulCoord m J (x k) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cumulCoord_apply]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cumulCoord_add, cumulCoord_smul, ih]

/-- On `stdSimplexSet m`, `cumulCoord m J μ` is monotone. -/
theorem monotone_cumulCoord {m J : ℕ} {μ : EuclideanSpace ℝ (Fin (m + 1))}
    (hμ : μ ∈ stdSimplexSet m) : Monotone (cumulCoord m J μ) := fun _ _ hrs ↦
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.trans hrs⟩)
      (fun i _ _ ↦ hμ.1 i)) (Nat.cast_nonneg J)

/-- On `stdSimplexSet m`, every cumulative coordinate lies in `[0, J]`. -/
theorem cumulCoord_mem_Icc {m J : ℕ} {μ : EuclideanSpace ℝ (Fin (m + 1))}
    (hμ : μ ∈ stdSimplexSet m) (r : Fin m) :
    0 ≤ cumulCoord m J μ r ∧ cumulCoord m J μ r ≤ (J : ℝ) :=
  ⟨mul_nonneg (Nat.cast_nonneg J) (Finset.sum_nonneg fun i _ ↦ hμ.1 i),
    (mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun i ↦ hμ.1 i)
      (Nat.cast_nonneg J)).trans_eq (by rw [hμ.2, mul_one])⟩

private lemma sum_kuhnBarycentricWeight_le {m J : ℕ} (z : Fin m → ℤ) (r : Fin m) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ (r : ℕ)),
      kuhnBarycentricWeight m J z i = z r := by
  suffices ∀ n : ℕ, (hn : n < m) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ n),
        kuhnBarycentricWeight m J z i = z ⟨n, hn⟩ from this r.val r.isLt
  intro n; induction n with
  | zero =>
    intro h0
    have hfilt : (Finset.univ.filter fun i : Fin (m + 1) ↦ (i : ℕ) ≤ 0) = {0} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_zero]; omega
    rw [hfilt, Finset.sum_singleton, kuhnBarycentricWeight_def, Fin.castSucc_zero,
      kuhnExtendedCoord_zero, sub_zero]
    rw [show (0 : Fin (m + 1)).succ = (⟨0, h0⟩ : Fin m).castSucc.succ by ext; simp,
      kuhnExtendedCoord_succ_castSucc]
  | succ n ih =>
    intro hn; have hn' : n < m := Nat.lt_of_succ_lt hn
    let i_top : Fin (m + 1) := ⟨n + 1, Nat.lt_succ_of_lt hn⟩
    have hfilt : (Finset.univ.filter fun i : Fin (m + 1) ↦ (i : ℕ) ≤ n + 1) =
        insert i_top (Finset.univ.filter fun i : Fin (m + 1) ↦ (i : ℕ) ≤ n) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i_top]; omega
    have hnot : i_top ∉ Finset.univ.filter fun i : Fin (m + 1) ↦ (i : ℕ) ≤ n := by simp [i_top]
    rw [hfilt, Finset.sum_insert hnot, ih hn', kuhnBarycentricWeight_def,
      show i_top.succ = (⟨n + 1, hn⟩ : Fin m).castSucc.succ by ext; simp [i_top],
      show i_top.castSucc = (⟨n, hn'⟩ : Fin m).castSucc.succ by ext; simp [i_top],
      kuhnExtendedCoord_succ_castSucc, kuhnExtendedCoord_succ_castSucc]
    ring

/-- On any Kuhn grid node `kuhnNode m J z` with `1 ≤ J`, `cumulCoord` recovers `(z.1 r : ℝ)`. -/
theorem cumulCoord_kuhnNode {m J : ℕ} (hJ : 1 ≤ J) (z : CumulativeGridPoint m J) (r : Fin m) :
    cumulCoord m J (kuhnNode m J z) r = (z.val r : ℝ) := by
  rw [cumulCoord_apply]; simp_rw [kuhnNode_apply, kuhnToSimplex_apply]
  rw [← Finset.sum_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact_mod_cast sum_kuhnBarycentricWeight_le (J := J) z.val r

/-- Two vectors with unit coordinate sum and equal `cumulCoord` (for `1 ≤ J`) are equal. -/
theorem eq_of_cumulCoord_eq {m J : ℕ} (hJ : 1 ≤ J)
    {μ ν : EuclideanSpace ℝ (Fin (m + 1))} (hμ : ∑ i, μ i = 1) (hν : ∑ i, ν i = 1)
    (heq : ∀ r : Fin m, cumulCoord m J μ r = cumulCoord m J ν r) : μ = ν := by
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpart : ∀ n : ℕ, n < m + 1 →
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ n), μ i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ n), ν i := fun n hn ↦ by
    by_cases hnm : n < m
    · exact mul_left_cancel₀ hJ0 (heq ⟨n, hnm⟩)
    · rw [show n = m by omega]
      rw [show (Finset.univ.filter fun i : Fin (m + 1) ↦ (i : ℕ) ≤ m) = Finset.univ by
        ext i; simp [Nat.le_of_lt_succ i.isLt], hμ, hν]
  ext i; cases hval : (i : ℕ) with
  | zero =>
    obtain rfl : i = 0 := Fin.ext hval
    have hfilt : (Finset.univ.filter fun j : Fin (m + 1) ↦ (j : ℕ) ≤ 0) = {0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, Fin.val_zero]; omega
    have h0 := hpart 0 (Nat.zero_lt_succ m)
    rwa [hfilt, Finset.sum_singleton, Finset.sum_singleton] at h0
  | succ k =>
    have hk1 : k + 1 < m + 1 := hval ▸ i.isLt
    have hfilt : (Finset.univ.filter fun j : Fin (m + 1) ↦ (j : ℕ) ≤ k + 1) =
        insert i (Finset.univ.filter fun j : Fin (m + 1) ↦ (j : ℕ) ≤ k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, hval]; omega
    have hnot : i ∉ Finset.univ.filter fun j : Fin (m + 1) ↦ (j : ℕ) ≤ k := by simp [hval]
    have h1 := hpart (k + 1) hk1
    have h0 := hpart k (Nat.lt_of_succ_lt hk1)
    rw [hfilt, Finset.sum_insert hnot, Finset.sum_insert hnot, h0] at h1; linarith

/-- Continuity / Lipschitz bound `|cumulCoord m J (μ' - μ) r| ≤ J * √(m + 1) * ‖μ' - μ‖`. -/
theorem abs_cumulCoord_sub_le (m J : ℕ) (μ μ' : EuclideanSpace ℝ (Fin (m + 1))) (r : Fin m) :
    |cumulCoord m J (μ' - μ) r| ≤ (J : ℝ) * Real.sqrt (m + 1 : ℕ) * ‖μ' - μ‖ := by
  rw [cumulCoord_apply, abs_mul, abs_of_nonneg (Nat.cast_nonneg J), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg J)
  have h1 : |∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ (r : ℕ)), (μ' - μ) i| ≤
      ∑ i : Fin (m + 1), |(μ' - μ) i| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
  have hcs : (∑ i : Fin (m + 1), |(μ' - μ) i|) ^ 2 ≤
      ((m + 1 : ℕ) : ℝ) * ∑ i : Fin (m + 1), ((μ' - μ) i) ^ 2 := by
    simpa [sq_abs, Finset.card_univ, Fintype.card_fin] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (m + 1)))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ |(μ' - μ) i|)
  have hsq : (∑ i : Fin (m + 1), |(μ' - μ) i|) ^ 2 ≤
      (Real.sqrt (m + 1 : ℕ) * ‖μ' - μ‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using hcs
  exact h1.trans (by
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin (m + 1))))
        (f := fun i ↦ |(μ' - μ) i|) fun _ _ ↦ abs_nonneg _,
      mul_nonneg (Real.sqrt_nonneg (m + 1 : ℕ)) (norm_nonneg (μ' - μ))])

private noncomputable def ceilGrid (m : ℕ) (y : Fin m → ℝ) (t : ℝ) (r : Fin m) : ℤ := ⌈y r - t⌉

private lemma cumulCoord_barycentric_eq {m J : ℕ} (hJ : 1 ≤ J)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    (w : Fin (m + 1) → ℝ) (hw1 : ∑ k, w k = 1) (r : Fin m) :
    cumulCoord m J (∑ k, w k • kuhnNode m J (gridKuhnVertex h k)) r =
      (b r : ℝ) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ (π.symm r : ℕ) < (k : ℕ)), w k := by
  rw [cumulCoord_sum]
  simp_rw [cumulCoord_kuhnNode hJ, coe_gridKuhnVertex, kuhnVertex_apply, Int.cast_add, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  congr 1; simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite, Finset.sum_const_zero, add_zero]

private lemma ceilGrid_eq_kuhnVertex {m : ℕ} {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)}
    {w : Fin (m + 1) → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) {y : Fin m → ℝ}
    (hy : ∀ r, y r = (b r : ℝ) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ (π.symm r : ℕ) < (j : ℕ)), w j)
    {k : Fin (m + 1)} {t : ℝ}
    (ht_lo : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ (k : ℕ) < (j : ℕ)), w j) < t)
    (ht_hi : t < ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ (k : ℕ) ≤ (j : ℕ)), w j) :
    ceilGrid m y t = kuhnVertex b π k := by
  ext r; simp only [ceilGrid, kuhnVertex_apply, hy r]
  set s := ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ (π.symm r : ℕ) < (j : ℕ)), w j
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ hw0 j
  have hs1 : s ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg hw0).trans_eq hw1
  have ht0 : 0 < t := lt_of_le_of_lt (Finset.sum_nonneg fun j _ ↦ hw0 j) ht_lo
  have ht1 : t < 1 := ht_hi.trans_le ((Finset.sum_le_univ_sum_of_nonneg hw0).trans_eq hw1)
  split_ifs with hr
  · have hlt_t : t < s := ht_hi.trans_le <| Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, Nat.lt_of_lt_of_le hr (Finset.mem_filter.mp hj).2⟩) (fun j _ _ ↦ hw0 j)
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  · have hs_lt_t : s < t := (Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, Nat.lt_of_le_of_lt (not_lt.mp hr) (Finset.mem_filter.mp hj).2⟩)
      (fun j _ _ ↦ hw0 j)).trans_lt ht_lo
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith

private lemma fin_tele_diff {k : ℕ} (f : Fin (k + 1) → ℝ) :
    ∑ j : Fin k, (f j.succ - f j.castSucc) = f (Fin.last k) - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ j : Fin k, (f j.castSucc.succ - f j.castSucc.castSucc) =
        ∑ j : Fin k, (f j.succ.castSucc - f j.castSucc.castSucc) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Fin.castSucc_succ]
    rw [hcongr, ih (fun j ↦ f j.castSucc), Fin.castSucc_zero, Fin.succ_last]; ring

private lemma interval_overlap_partition {n : ℕ} {q : Fin (n + 1) → ℝ}
    (hq0 : q 0 = 0) (hq1 : q (Fin.last n) = 1) (hqmono : Monotone q)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    b - a = ∑ j : Fin n, max 0 (min b (q j.succ) - max a (q j.castSucc)) := by
  have hmin_eq : ∀ j : Fin n, max 0 (min b (q j.succ) - max a (q j.castSucc)) =
      min b (max a (q j.succ)) - min b (max a (q j.castSucc)) := fun j ↦ by
    have hqj : q j.castSucc ≤ q j.succ := hqmono (Fin.castSucc_le_succ j)
    rcases le_total (q j.succ) a with h1 | h1
    · rw [max_eq_left (by linarith [min_le_right b (q j.succ), le_max_left a (q j.castSucc)]),
        max_eq_left h1, max_eq_left (hqj.trans h1), sub_self]
    · rcases le_total b (q j.castSucc) with h2 | h2
      · rw [max_eq_left (by linarith [min_le_left b (q j.succ), le_max_right a (q j.castSucc)]),
          max_eq_right (hab.trans h2), max_eq_right (hab.trans (h2.trans hqj)),
          min_eq_left h2, min_eq_left (h2.trans hqj), sub_self]
      · rw [max_eq_right (sub_nonneg.mpr (le_min (max_le hab h2) (max_le h1 hqj))),
          max_eq_right h1, min_eq_right (max_le hab h2)]
  simp_rw [hmin_eq]
  rw [fin_tele_diff (fun k ↦ min b (max a (q k))), hq1, hq0,
    max_eq_right (hab.trans hb), min_eq_left hb, max_eq_left ha, min_eq_right hab]

private lemma sum_step_eq_of_eq_on_open {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n₁ n₂ : ℕ} {p : Fin (n₁ + 1) → ℝ} {q : Fin (n₂ + 1) → ℝ}
    (hp0 : p 0 = 0) (hp1 : p (Fin.last n₁) = 1) (hpmono : Monotone p)
    (hq0 : q 0 = 0) (hq1 : q (Fin.last n₂) = 1) (hqmono : Monotone q)
    {v₁ : Fin n₁ → E} {v₂ : Fin n₂ → E}
    (hagree : ∀ (i : Fin n₁) (j : Fin n₂) (t : ℝ),
      p i.castSucc < t → t < p i.succ → q j.castSucc < t → t < q j.succ → v₁ i = v₂ j) :
    (∑ i : Fin n₁, (p i.succ - p i.castSucc) • v₁ i) =
      ∑ j : Fin n₂, (q j.succ - q j.castSucc) • v₂ j := by
  calc ∑ i : Fin n₁, (p i.succ - p i.castSucc) • v₁ i
      = ∑ i : Fin n₁, ∑ j : Fin n₂,
          max 0 (min (p i.succ) (q j.succ) - max (p i.castSucc) (q j.castSucc)) • v₁ i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [interval_overlap_partition hq0 hq1 hqmono (hp0 ▸ hpmono (Fin.zero_le _))
            (hpmono (Fin.castSucc_le_succ i)) (hp1 ▸ hpmono (Fin.le_last _)), Finset.sum_smul]
    _ = ∑ i : Fin n₁, ∑ j : Fin n₂,
          max 0 (min (p i.succ) (q j.succ) - max (p i.castSucc) (q j.castSucc)) • v₂ j :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          set a := max (p i.castSucc) (q j.castSucc); set b := min (p i.succ) (q j.succ)
          by_cases hab : a < b
          · rw [hagree i j ((a + b) / 2)
              (by linarith [le_max_left (p i.castSucc) (q j.castSucc)])
              (by linarith [min_le_left (p i.succ) (q j.succ)])
              (by linarith [le_max_right (p i.castSucc) (q j.castSucc)])
              (by linarith [min_le_right (p i.succ) (q j.succ)])]
          · rw [max_eq_left (sub_nonpos.mpr (not_lt.mp hab)), zero_smul, zero_smul]
    _ = ∑ j : Fin n₂, ∑ i : Fin n₁,
          max 0 (min (p i.succ) (q j.succ) - max (p i.castSucc) (q j.castSucc)) • v₂ j :=
        Finset.sum_comm
    _ = ∑ j : Fin n₂, (q j.succ - q j.castSucc) • v₂ j :=
        Finset.sum_congr rfl fun j _ ↦ by
          have hp := interval_overlap_partition hp0 hp1 hpmono (hq0 ▸ hqmono (Fin.zero_le _))
            (hqmono (Fin.castSucc_le_succ j)) (hq1 ▸ hqmono (Fin.le_last _))
          rw [← Finset.sum_smul]
          refine congrArg (· • v₂ j) (Eq.trans ?_ hp.symm)
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [min_comm (p _) (q j.succ), max_comm (p _) (q j.castSucc)]

/-- Exact well-definedness of piecewise-affine barycentric interpolation across shared faces:
for any real vector space `E`, any nodal map `g : CumulativeGridPoint m J → E`, and any two
grid Kuhn simplices representing the same point `μ`, the corresponding barycentric combinations
of `g` coincide. -/
theorem kuhnSum_eq_of_eq_barycentric {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (g : CumulativeGridPoint m J → E)
    {b₁ b₂ : Fin m → ℤ} {π₁ π₂ : Equiv.Perm (Fin m)}
    (h₁ : IsGridKuhnSimplex m J b₁ π₁) (h₂ : IsGridKuhnSimplex m J b₂ π₂)
    {w₁ w₂ : Fin (m + 1) → ℝ} (hw₁0 : ∀ k, 0 ≤ w₁ k) (hw₁1 : ∑ k, w₁ k = 1)
    (hw₂0 : ∀ k, 0 ≤ w₂ k) (hw₂1 : ∑ k, w₂ k = 1)
    (heq : ∑ k, w₁ k • kuhnNode m J (gridKuhnVertex h₁ k) =
      ∑ k, w₂ k • kuhnNode m J (gridKuhnVertex h₂ k)) :
    ∑ k, w₁ k • g (gridKuhnVertex h₁ k) = ∑ k, w₂ k • g (gridKuhnVertex h₂ k) := by
  let Sset : Fin (m + 2) → Finset (Fin (m + 1)) := fun idx ↦
    Finset.univ.filter fun j : Fin (m + 1) ↦ m + 1 ≤ (idx : ℕ) + (j : ℕ)
  let p : Fin (m + 2) → ℝ := fun idx ↦ ∑ j ∈ Sset idx, w₁ j
  let q : Fin (m + 2) → ℝ := fun idx ↦ ∑ j ∈ Sset idx, w₂ j
  have hS0 : Sset 0 = ∅ := by
    ext j; simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, zero_add,
      Finset.notMem_empty, iff_false]; exact not_le_of_gt j.isLt
  have hSlast : Sset (Fin.last (m + 1)) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ Nat.le_add_right (m + 1) (j : ℕ)
  have hSmono : ∀ (a b : Fin (m + 2)), a ≤ b → Sset a ⊆ Sset b := fun a b hab j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢; have hab' : (a : ℕ) ≤ (b : ℕ) := hab; exact ⟨hj.1, by omega⟩
  have hSsucc : ∀ i : Fin (m + 1), Sset i.succ = insert i.rev (Sset i.castSucc) := fun i ↦ by
    ext j; simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_rev]
    have := i.isLt; have := j.isLt; omega
  have hSnot : ∀ i : Fin (m + 1), i.rev ∉ Sset i.castSucc := fun i ↦ by
    simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_rev]
    have := i.isLt; omega
  have hp0 : p 0 = 0 := by simp only [p, hS0, Finset.sum_empty]
  have hq0 : q 0 = 0 := by simp only [q, hS0, Finset.sum_empty]
  have hp1 : p (Fin.last (m + 1)) = 1 := by simp only [p, hSlast, hw₁1]
  have hq1 : q (Fin.last (m + 1)) = 1 := by simp only [q, hSlast, hw₂1]
  let y : Fin m → ℝ := cumulCoord m J (∑ k, w₁ k • kuhnNode m J (gridKuhnVertex h₁ k))
  have hy₁ := fun r ↦ cumulCoord_barycentric_eq hJ h₁ w₁ hw₁1 r
  have hy₂ : ∀ r, y r = (b₂ r : ℝ) +
      ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) ↦ (π₂.symm r : ℕ) < (l : ℕ)), w₂ l :=
    fun r ↦ by
      change cumulCoord m J (∑ k, w₁ k • kuhnNode m J (gridKuhnVertex h₁ k)) r = _
      rw [heq]; exact cumulCoord_barycentric_eq hJ h₂ w₂ hw₂1 r
  have hstep := sum_step_eq_of_eq_on_open hp0 hp1
    (fun a b hab ↦ Finset.sum_le_sum_of_subset_of_nonneg (hSmono a b hab) (fun j _ _ ↦ hw₁0 j))
    hq0 hq1
    (fun a b hab ↦ Finset.sum_le_sum_of_subset_of_nonneg (hSmono a b hab) (fun j _ _ ↦ hw₂0 j))
    (v₁ := fun i ↦ g (gridKuhnVertex h₁ i.rev)) (v₂ := fun j ↦ g (gridKuhnVertex h₂ j.rev)) ?_
  · have hpdiff : ∀ i : Fin (m + 1), p i.succ - p i.castSucc = w₁ i.rev := fun i ↦ by
      simp only [p, hSsucc i, Finset.sum_insert (hSnot i), add_sub_cancel_right]
    have hqdiff : ∀ j : Fin (m + 1), q j.succ - q j.castSucc = w₂ j.rev := fun j ↦ by
      simp only [q, hSsucc j, Finset.sum_insert (hSnot j), add_sub_cancel_right]
    simp_rw [hpdiff, hqdiff] at hstep
    rw [← Equiv.sum_comp Fin.revPerm (fun k ↦ w₁ k • g (gridKuhnVertex h₁ k)),
      ← Equiv.sum_comp Fin.revPerm (fun k ↦ w₂ k • g (gridKuhnVertex h₂ k))]
    exact hstep
  · intro i j t hpi1 hpi2 hqj1 hqj2
    have hS_gt : ∀ k : Fin (m + 1),
        Sset k.castSucc = Finset.univ.filter fun l : Fin (m + 1) ↦ (k.rev : ℕ) < (l : ℕ) :=
      fun k ↦ by ext l; simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_castSucc, Fin.val_rev]; have := k.isLt; have := l.isLt; omega
    have hS_ge : ∀ k : Fin (m + 1),
        Sset k.succ = Finset.univ.filter fun l : Fin (m + 1) ↦ (k.rev : ℕ) ≤ (l : ℕ) :=
      fun k ↦ by ext l; simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.val_succ, Fin.val_rev]; have := k.isLt; have := l.isLt; omega
    have hv1 := ceilGrid_eq_kuhnVertex hw₁0 hw₁1 hy₁ (k := i.rev) (t := t)
      (by simpa only [p, hS_gt] using hpi1) (by simpa only [p, hS_ge] using hpi2)
    have hv2 := ceilGrid_eq_kuhnVertex hw₂0 hw₂1 hy₂ (k := j.rev) (t := t)
      (by simpa only [q, hS_gt] using hqj1) (by simpa only [q, hS_ge] using hqj2)
    rw [show gridKuhnVertex h₁ i.rev = gridKuhnVertex h₂ j.rev from
      Subtype.ext (by rw [coe_gridKuhnVertex, coe_gridKuhnVertex, ← hv1, hv2])]

/-- Explicit Kuhn simplex barycentric representation for every point `μ ∈ stdSimplexSet m`
at resolution `1 ≤ J`. -/
theorem exists_kuhnSimplex_barycentric {m J : ℕ} (hJ : 1 ≤ J)
    {μ : EuclideanSpace ℝ (Fin (m + 1))} (hμ : μ ∈ stdSimplexSet m) :
    ∃ (b : Fin m → ℤ) (π : Equiv.Perm (Fin m)) (h : IsGridKuhnSimplex m J b π)
      (w : Fin (m + 1) → ℝ), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
        ∑ k, w k • kuhnNode m J (gridKuhnVertex h k) = μ := by
  let y : Fin m → ℝ := cumulCoord m J μ
  have hymono : Monotone y := monotone_cumulCoord hμ
  have hyIcc : ∀ r, 0 ≤ y r ∧ y r ≤ (J : ℝ) := cumulCoord_mem_Icc hμ
  let b : Fin m → ℤ := fun r ↦ min ⌊y r⌋ ((J : ℤ) - 1)
  let frac : Fin m → ℝ := fun r ↦ y r - (b r : ℝ)
  have hb_mono : Monotone b := fun _ _ hrs ↦ min_le_min (Int.floor_mono (hymono hrs)) le_rfl
  have hb_Icc : ∀ r, 0 ≤ b r ∧ b r ≤ (J : ℤ) - 1 := fun r ↦
    ⟨le_min (Int.floor_nonneg.mpr (hyIcc r).1) (by omega), min_le_right _ _⟩
  have hfrac_Icc : ∀ r, 0 ≤ frac r ∧ frac r ≤ 1 := fun r ↦ by
    simp only [frac, b]; by_cases htop : ⌊y r⌋ ≤ (J : ℤ) - 1
    · rw [min_eq_left htop]
      exact ⟨sub_nonneg.mpr (Int.floor_le (y r)), by linarith [Int.lt_floor_add_one (y r)]⟩
    · rw [min_eq_right (le_of_not_ge htop)]
      have hge : (J : ℝ) ≤ y r :=
        le_trans (by exact_mod_cast (by omega : (J : ℤ) ≤ ⌊y r⌋)) (Int.floor_le (y r))
      rw [le_antisymm (hyIcc r).2 hge]; push_cast; constructor <;> linarith
  let π : Equiv.Perm (Fin m) := Tuple.sort frac * Fin.revPerm
  have hπ_anti : Antitone (frac ∘ π) := fun _ _ hab ↦ (Tuple.monotone_sort frac) (Fin.rev_anti hab)
  have hπ_tie : ∀ {r₁ r₂ : Fin m}, r₁ ≤ r₂ → frac r₁ = frac r₂ → π.symm r₂ ≤ π.symm r₁ := by
    intro r₁ r₂ hle hfeq
    have hst := (Tuple.isStable_iff frac (Tuple.sort frac)).mp (Tuple.isStable_sort frac) hfeq
    simpa [π, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Fin.revPerm_symm] using
      (Fin.rev_le_rev.mpr (hst.mp hle) :
        Fin.rev ((Tuple.sort frac)⁻¹ r₂) ≤ Fin.rev ((Tuple.sort frac)⁻¹ r₁))
  have hgrid : IsGridKuhnSimplex m J b π := fun k ↦
    ⟨fun r₁ r₂ hr ↦ by
      simp only [kuhnVertex_apply]; rcases lt_or_eq_of_le (hb_mono hr) with hlt | heq
      · split_ifs <;> omega
      · rw [heq]; have hf_le : frac r₁ ≤ frac r₂ := by simp only [frac, heq]; linarith [hymono hr]
        rcases lt_or_eq_of_le hf_le with hflt | hfeq
        · have hsymm : π.symm r₂ < π.symm r₁ := by
            by_contra hge; have hanti := hπ_anti (not_lt.mp hge)
            simp only [Function.comp_apply, Equiv.apply_symm_apply] at hanti; linarith
          split_ifs <;> omega
        · have hsymm := hπ_tie hr hfeq; split_ifs <;> omega,
     fun r ↦ by simp only [kuhnVertex_apply]; obtain ⟨hlo, hhi⟩ := hb_Icc r; split_ifs <;> omega⟩
  let s : Fin (m + 2) → ℝ := fun idx ↦
    if (idx : ℕ) = 0 then 1
    else if hm : (idx : ℕ) - 1 < m then frac (π ⟨(idx : ℕ) - 1, hm⟩) else 0
  have hs0 : s 0 = 1 := by simp [s]
  have hslast : s (Fin.last (m + 1)) = 0 := by simp [s]
  have hs_mid : ∀ r : Fin m, s ⟨(r : ℕ) + 1, by omega⟩ = frac (π r) := fun r ↦ by simp [s, r.isLt]
  let w : Fin (m + 1) → ℝ := fun k ↦ s k.castSucc - s k.succ
  have hs_step : ∀ k : Fin (m + 1), s k.succ ≤ s k.castSucc := fun k ↦ by
    by_cases hk0 : (k : ℕ) = 0
    · obtain rfl : k = 0 := Fin.ext hk0; rw [Fin.castSucc_zero, hs0]
      simp only [s, Fin.val_succ, Fin.val_zero, zero_add, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self]
      split_ifs with hm; exacts [(hfrac_Icc _).2, by norm_num]
    · have hk_pred : (k : ℕ) - 1 < m := by have := k.isLt; omega
      rw [show s k.castSucc = frac (π ⟨(k : ℕ) - 1, hk_pred⟩) by
        simp only [s, Fin.val_castSucc, hk0, ↓reduceIte, hk_pred, ↓reduceDIte]]
      by_cases hkn : (k : ℕ) < m
      · rw [show s k.succ = frac (π ⟨(k : ℕ), hkn⟩) by
          simp only [s, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
            hkn, ↓reduceDIte]]
        exact hπ_anti (Fin.mk_le_mk.mpr (Nat.sub_le (k : ℕ) 1))
      · have hk_eq : (k : ℕ) = m := by have := k.isLt; omega
        rw [show s k.succ = 0 by simp only [s, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, hk_eq, lt_irrefl, ↓reduceDIte]]
        exact (hfrac_Icc _).1
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ sub_nonneg.mpr (hs_step k)
  have hw1 : ∑ k, w k = 1 := by
    have hneg := fin_tele_diff s
    have hrev : ∑ k : Fin (m + 1), (s k.castSucc - s k.succ) =
        -∑ k : Fin (m + 1), (s k.succ - s k.castSucc) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [w, hrev, hneg, hs0, hslast]; ring
  refine ⟨b, π, hgrid, w, hw0, hw1, ?_⟩
  have hsum_mem : ∑ k, w k • kuhnNode m J (gridKuhnVertex hgrid k) ∈ stdSimplexSet m :=
    (convex_stdSimplexSet m).sum_mem (fun k _ ↦ hw0 k) hw1
      (fun k _ ↦ kuhnNode_mem_stdSimplexSet hJ _)
  refine eq_of_cumulCoord_eq hJ hsum_mem.2 hμ.2 fun r ↦ ?_
  rw [cumulCoord_barycentric_eq hJ hgrid w hw1 r]
  have hlt_sum : ∀ n : ℕ, (hn : n ≤ m + 1) →
      ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ (k : ℕ) < n), w k =
        1 - s ⟨n, Nat.lt_succ_of_le hn⟩ := by
    intro n; induction n with
    | zero => intro _; simp [hs0]
    | succ n ih =>
      intro hn; have hn' : n ≤ m + 1 := Nat.le_of_succ_le hn
      let k_top : Fin (m + 1) := ⟨n, hn⟩
      have hfilt : (Finset.univ.filter fun k : Fin (m + 1) ↦ (k : ℕ) < n + 1) =
          insert k_top (Finset.univ.filter fun k : Fin (m + 1) ↦ (k : ℕ) < n) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, k_top]; omega
      have hnot : k_top ∉ Finset.univ.filter fun k : Fin (m + 1) ↦ (k : ℕ) < n := by simp [k_top]
      rw [hfilt, Finset.sum_insert hnot, ih hn']
      have hc1 : k_top.castSucc = ⟨n, Nat.lt_succ_of_le hn'⟩ := rfl
      have hc2 : k_top.succ = ⟨n + 1, Nat.lt_succ_of_le hn⟩ := rfl
      simp only [w, hc1, hc2]; ring
  let a_idx : ℕ := (π.symm r : ℕ) + 1
  have ha_le : a_idx ≤ m + 1 := by have := (π.symm r).isLt; omega
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (m + 1)))
    (fun k : Fin (m + 1) ↦ (k : ℕ) < a_idx) w
  have hge_eq : (Finset.univ.filter fun k : Fin (m + 1) ↦ ¬(k : ℕ) < a_idx) =
      Finset.univ.filter (fun k : Fin (m + 1) ↦ (π.symm r : ℕ) < (k : ℕ)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, a_idx]; omega
  rw [hge_eq, hlt_sum a_idx ha_le, hw1] at hsplit
  rw [show ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ (π.symm r : ℕ) < (k : ℕ)), w k =
      s ⟨a_idx, Nat.lt_succ_of_le ha_le⟩ by linarith, hs_mid (π.symm r), Equiv.apply_symm_apply]
  simp only [frac, y]; ring

/-- The finite index type of all grid Kuhn simplices at resolution `J` in dimension `m`. -/
abbrev GridKuhnSimplex (m J : ℕ) : Type :=
  {p : (Fin m → ℤ) × Equiv.Perm (Fin m) // IsGridKuhnSimplex m J p.1 p.2}

/-- Fintype instance for `GridKuhnSimplex m J`. -/
instance instFintypeGridKuhnSimplex (m J : ℕ) : Fintype (GridKuhnSimplex m J) := by
  let S := (cumulativeGridFinset m J ×ˢ Finset.univ).filter fun p ↦ IsGridKuhnSimplex m J p.1 p.2
  refine ⟨S.subtype (fun p ↦ IsGridKuhnSimplex m J p.1 p.2), fun x ↦ ?_⟩
  rw [Finset.mem_subtype, Finset.mem_filter, Finset.mem_product, mem_cumulativeGridFinset_iff]
  exact ⟨⟨by simpa [kuhnVertex_zero] using x.property 0, Finset.mem_univ _⟩, x.property⟩

/-- The finite family of geometric Kuhn simplex cells covers `stdSimplexSet m` for `1 ≤ J`. -/
theorem stdSimplexSet_subset_iUnion_kuhnSimplexCell {m J : ℕ} (hJ : 1 ≤ J) :
    stdSimplexSet m ⊆ ⋃ σ : GridKuhnSimplex m J, kuhnSimplexCell m J σ.property := fun _ hμ ↦ by
  obtain ⟨b, π, h, w, hw0, hw1, hsum⟩ := exists_kuhnSimplex_barycentric hJ hμ
  exact mem_iUnion.mpr ⟨⟨(b, π), h⟩, (mem_kuhnSimplexCell_iff h).mpr ⟨w, hw0, hw1, hsum⟩⟩

end GeometricKuhnTriangulation

/-! ### 4. Piecewise-Affine Kuhn Interpolant (Basic Algebraic API) -/

section KuhnInterpolantBasic

/-- The piecewise-affine Kuhn interpolant $\mathcal{I}_J g$ on `stdSimplexSet m`
(and `0` outside `stdSimplexSet m`). -/
noncomputable def kuhnInterp (m J : ℕ) (hJ : 1 ≤ J) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : CumulativeGridPoint m J → E) (μ : EuclideanSpace ℝ (Fin (m + 1))) : E := by
  classical
  exact if hμ : μ ∈ stdSimplexSet m then
    let ex := exists_kuhnSimplex_barycentric hJ hμ
    ∑ k, ex.choose_spec.choose_spec.choose_spec.choose k •
      g (gridKuhnVertex ex.choose_spec.choose_spec.choose k)
  else 0

/-- Definitional equation for `kuhnInterp`. -/
theorem kuhnInterp_def (m J : ℕ) (hJ : 1 ≤ J) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : CumulativeGridPoint m J → E) (μ : EuclideanSpace ℝ (Fin (m + 1))) :
    kuhnInterp m J hJ g μ = by
      classical
      exact if hμ : μ ∈ stdSimplexSet m then
        let ex := exists_kuhnSimplex_barycentric hJ hμ
        ∑ k, ex.choose_spec.choose_spec.choose_spec.choose k •
          g (gridKuhnVertex ex.choose_spec.choose_spec.choose k)
      else 0 := rfl

/-- Barycentric representation identity for `kuhnInterp`. -/
theorem kuhnInterp_eq_sum_of_barycentric {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (g : CumulativeGridPoint m J → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    {w : Fin (m + 1) → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    {μ : EuclideanSpace ℝ (Fin (m + 1))}
    (hμ_eq : ∑ k, w k • kuhnNode m J (gridKuhnVertex h k) = μ) :
    kuhnInterp m J hJ g μ = ∑ k, w k • g (gridKuhnVertex h k) := by
  have hμ : μ ∈ stdSimplexSet m :=
    hμ_eq ▸ kuhnSimplexCell_subset_stdSimplexSet hJ h
      ((mem_kuhnSimplexCell_iff h).mpr ⟨w, hw0, hw1, rfl⟩)
  classical
  rw [kuhnInterp_def]; simp only [hμ, ↓reduceDIte]; generalize_proofs ex
  obtain ⟨hw₀0, hw₀1, hμ₀⟩ := ex.choose_spec.choose_spec.choose_spec.choose_spec
  exact kuhnSum_eq_of_eq_barycentric hJ g _ h hw₀0 hw₀1 hw0 hw1 (hμ₀.trans hμ_eq.symm)

/-- Outside `stdSimplexSet m`, `kuhnInterp` evaluates to `0`. -/
theorem kuhnInterp_of_notMem {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (g : CumulativeGridPoint m J → E)
    {μ : EuclideanSpace ℝ (Fin (m + 1))} (hμ : μ ∉ stdSimplexSet m) :
    kuhnInterp m J hJ g μ = 0 := by classical rw [kuhnInterp_def]; simp [hμ]

/-- Nodal exactness: `kuhnInterp m J hJ g (kuhnNode m J z) = g z` for every grid point `z`. -/
@[simp, grind =] theorem kuhnInterp_kuhnNode {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : CumulativeGridPoint m J → E) (z : CumulativeGridPoint m J) :
    kuhnInterp m J hJ g (kuhnNode m J z) = g z := by
  obtain ⟨b, π, h, w, hw0, hw1, hsum⟩ :=
    exists_kuhnSimplex_barycentric hJ (kuhnNode_mem_stdSimplexSet hJ z)
  rw [kuhnInterp_eq_sum_of_barycentric hJ g h hw0 hw1 hsum]
  have hval : ∀ k : Fin (m + 1), w k ≠ 0 → gridKuhnVertex h k = z := fun k hwk ↦ by
    have hwk_pos : 0 < w k := lt_of_le_of_ne (hw0 k) hwk.symm
    ext r
    let S_gt := Finset.univ.filter (fun j : Fin (m + 1) ↦ (π.symm r : ℕ) < (j : ℕ))
    let S_le := Finset.univ.filter (fun j : Fin (m + 1) ↦ ¬((π.symm r : ℕ) < (j : ℕ)))
    have hzr : (z.val r : ℝ) = (b r : ℝ) + ∑ j ∈ S_gt, w j := by
      have h1 := cumulCoord_barycentric_eq hJ h w hw1 r
      rwa [hsum, cumulCoord_kuhnNode hJ] at h1
    set s := ∑ j ∈ S_gt, w j
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ ↦ hw0 j
    have hs1 : s ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg hw0).trans_eq hw1
    have hdiff : ((z.val r - b r : ℤ) : ℝ) = s := by push_cast; linarith
    have hint : z.val r - b r = 0 ∨ z.val r - b r = 1 := by
      have : (0 : ℤ) ≤ z.val r - b r := by exact_mod_cast (hdiff.symm ▸ hs0)
      have : z.val r - b r ≤ 1 := by exact_mod_cast (hdiff.symm ▸ hs1)
      omega
    rcases hint with h0 | h1
    · have hs_eq : s = 0 := by rw [← hdiff, h0]; simp
      have hnot : ¬((π.symm r : ℕ) < (k : ℕ)) := fun hlt ↦ by
        linarith [Finset.single_le_sum (fun j _ ↦ hw0 j)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩ : k ∈ S_gt)]
      simp only [coe_gridKuhnVertex, kuhnVertex_apply, hnot, ↓reduceIte, add_zero]; omega
    · have hs_eq : s = 1 := by rw [← hdiff, h1]; simp
      have hlt : (π.symm r : ℕ) < (k : ℕ) := by
        by_contra hnot
        have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (m + 1)))
          (fun j : Fin (m + 1) ↦ (π.symm r : ℕ) < (j : ℕ)) w
        change s + ∑ j ∈ S_le, w j = ∑ j, w j at hpart
        linarith [Finset.single_le_sum (fun j _ ↦ hw0 j)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnot⟩ : k ∈ S_le)]
      simp only [coe_gridKuhnVertex, kuhnVertex_apply, hlt, ↓reduceIte]; omega
  calc ∑ k, w k • g (gridKuhnVertex h k)
      = ∑ k, w k • g z := Finset.sum_congr rfl fun k _ ↦ by
        by_cases hwk : w k = 0; · simp [hwk]
        · rw [hval k hwk]
    _ = g z := by rw [← Finset.sum_smul, hw1, one_smul]

private lemma fin_abel_sum {E : Type*} [AddCommGroup E] [Module ℝ E] :
    ∀ {n : ℕ} (a : Fin (n + 1) → ℝ) (v : Fin (n + 1) → E),
      ∑ j : Fin (n + 1), a j • v j =
        (∑ j : Fin (n + 1), a j) • v 0 +
          ∑ k : Fin n,
            (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ (k : ℕ) < (j : ℕ)), a j) •
              (v k.succ - v k.castSucc)
  | 0, a, v => by simp
  | n + 1, a, v => by
    rw [Fin.sum_univ_succ (f := fun j ↦ a j • v j), Fin.sum_univ_succ (f := a),
      Fin.sum_univ_succ (f := fun k : Fin (n + 1) ↦
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) ↦ (k : ℕ) < (j : ℕ)), a j) •
          (v k.succ - v k.castSucc))]
    have h0_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) ↦ ((0 : Fin (n + 1)) : ℕ) < (j : ℕ)),
        a j = ∑ j : Fin (n + 1), a j.succ := by
      have hfilt : (Finset.univ.filter fun j : Fin (n + 2) ↦ ((0 : Fin (n + 1)) : ℕ) < (j : ℕ)) =
          Finset.univ.image Fin.succ := by
        ext j; rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_univ, true_and, Fin.val_zero]
        refine ⟨fun hj ↦ ?_, fun ⟨j', hj'⟩ ↦ ?_⟩
        · have hne : j ≠ 0 := fun h0 ↦ by subst h0; simp at hj
          exact ⟨j.pred hne, Fin.succ_pred j hne⟩
        · rw [← hj', Fin.val_succ]; omega
      rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
    have hsucc_eq : ∀ k : Fin n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 2) ↦ (k.succ : ℕ) < (j : ℕ)), a j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ (k : ℕ) < (j : ℕ)), a j.succ := fun k ↦ by
      have hfilt : (Finset.univ.filter fun j : Fin (n + 2) ↦ (k.succ : ℕ) < (j : ℕ)) =
          (Finset.univ.filter fun j : Fin (n + 1) ↦ (k : ℕ) < (j : ℕ)).image Fin.succ := by
        ext j; rw [Finset.mem_filter, Finset.mem_image]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hj ↦ ?_, ?_⟩
        · have hne : j ≠ 0 := fun h0 ↦ by subst h0; simp at hj
          refine ⟨j.pred hne, ?_, Fin.succ_pred j hne⟩
          have := congrArg Fin.val (Fin.succ_pred j hne)
          simp only [Fin.val_succ] at hj this; omega
        · rintro ⟨j', hj', rfl⟩; simp only [Fin.val_succ]; omega
      rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ Fin.succ_injective _ h)]
    rw [h0_eq]; simp_rw [hsucc_eq]
    rw [fin_abel_sum (fun j ↦ a j.succ) (fun j ↦ v j.succ), Fin.castSucc_zero, add_smul, smul_sub]
    have hcongr : ∑ k : Fin n,
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ (k : ℕ) < (j : ℕ)), a j.succ) •
            (v k.succ.succ - v k.succ.castSucc) =
        ∑ k : Fin n,
          (∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ (k : ℕ) < (j : ℕ)), a j.succ) •
            (v k.succ.succ - v k.castSucc.succ) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [Fin.castSucc_succ]
    rw [hcongr]; abel

/-- Exact telescoping affine formula on any geometric Kuhn simplex cell `kuhnSimplexCell m J h`. -/
theorem kuhnInterp_eq_base_add_sum_on_cell {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (g : CumulativeGridPoint m J → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    {μ : EuclideanSpace ℝ (Fin (m + 1))} (hμ : μ ∈ kuhnSimplexCell m J h) :
    kuhnInterp m J hJ g μ = g (gridKuhnVertex h 0) +
      ∑ k : Fin m, (cumulCoord m J μ (π k) - (b (π k) : ℝ)) •
        (g (gridKuhnVertex h k.succ) - g (gridKuhnVertex h k.castSucc)) := by
  obtain ⟨w, hw0, hw1, hsum⟩ := (mem_kuhnSimplexCell_iff h).mp hμ
  rw [kuhnInterp_eq_sum_of_barycentric hJ g h hw0 hw1 hsum]
  have hcoeff : ∀ k : Fin m, cumulCoord m J μ (π k) - (b (π k) : ℝ) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ (k : ℕ) < (j : ℕ)), w j := fun k ↦ by
    rw [← hsum, cumulCoord_barycentric_eq hJ h w hw1 (π k), Equiv.symm_apply_apply]; ring
  simp_rw [hcoeff]; rw [fin_abel_sum w (fun k ↦ g (gridKuhnVertex h k)), hw1, one_smul]

/-- Exact telescoping affine difference identity on any geometric Kuhn simplex cell. -/
theorem kuhnInterp_sub_eq_sum_on_cell {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (g : CumulativeGridPoint m J → E)
    {b : Fin m → ℤ} {π : Equiv.Perm (Fin m)} (h : IsGridKuhnSimplex m J b π)
    {μ μ' : EuclideanSpace ℝ (Fin (m + 1))}
    (hμ : μ ∈ kuhnSimplexCell m J h) (hμ' : μ' ∈ kuhnSimplexCell m J h) :
    kuhnInterp m J hJ g μ' - kuhnInterp m J hJ g μ =
      ∑ k : Fin m, cumulCoord m J (μ' - μ) (π k) •
        (g (gridKuhnVertex h k.succ) - g (gridKuhnVertex h k.castSucc)) := by
  rw [kuhnInterp_eq_base_add_sum_on_cell hJ g h hμ', kuhnInterp_eq_base_add_sum_on_cell hJ g h hμ,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← sub_smul, cumulCoord_sub]; congr 1; ring

/-- Additivity of `kuhnInterp` in `g`. -/
theorem kuhnInterp_add {m J : ℕ} (hJ : 1 ≤ J) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g₁ g₂ : CumulativeGridPoint m J → E) (μ : EuclideanSpace ℝ (Fin (m + 1))) :
    kuhnInterp m J hJ (g₁ + g₂) μ = kuhnInterp m J hJ g₁ μ + kuhnInterp m J hJ g₂ μ := by
  by_cases hμ : μ ∈ stdSimplexSet m
  · obtain ⟨b, π, h, w, hw0, hw1, hsum⟩ := exists_kuhnSimplex_barycentric hJ hμ
    rw [kuhnInterp_eq_sum_of_barycentric hJ (g₁ + g₂) h hw0 hw1 hsum,
      kuhnInterp_eq_sum_of_barycentric hJ g₁ h hw0 hw1 hsum,
      kuhnInterp_eq_sum_of_barycentric hJ g₂ h hw0 hw1 hsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ smul_add (w k) _ _
  · simp [kuhnInterp_of_notMem hJ _ hμ]

/-- Homogeneity of `kuhnInterp` in `g`. -/
theorem kuhnInterp_smul {m J : ℕ} (hJ : 1 ≤ J) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (g : CumulativeGridPoint m J → E) (μ : EuclideanSpace ℝ (Fin (m + 1))) :
    kuhnInterp m J hJ (c • g) μ = c • kuhnInterp m J hJ g μ := by
  by_cases hμ : μ ∈ stdSimplexSet m
  · obtain ⟨b, π, h, w, hw0, hw1, hsum⟩ := exists_kuhnSimplex_barycentric hJ hμ
    rw [kuhnInterp_eq_sum_of_barycentric hJ (c • g) h hw0 hw1 hsum,
      kuhnInterp_eq_sum_of_barycentric hJ g h hw0 hw1 hsum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ smul_comm (w k) c _
  · rw [kuhnInterp_of_notMem hJ _ hμ, kuhnInterp_of_notMem hJ _ hμ, smul_zero]

/-- Subtraction linearity of `kuhnInterp` in `g`. -/
theorem kuhnInterp_sub {m J : ℕ} (hJ : 1 ≤ J) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g₁ g₂ : CumulativeGridPoint m J → E) (μ : EuclideanSpace ℝ (Fin (m + 1))) :
    kuhnInterp m J hJ (g₁ - g₂) μ = kuhnInterp m J hJ g₁ μ - kuhnInterp m J hJ g₂ μ := by
  by_cases hμ : μ ∈ stdSimplexSet m
  · obtain ⟨b, π, h, w, hw0, hw1, hsum⟩ := exists_kuhnSimplex_barycentric hJ hμ
    rw [kuhnInterp_eq_sum_of_barycentric hJ (g₁ - g₂) h hw0 hw1 hsum,
      kuhnInterp_eq_sum_of_barycentric hJ g₁ h hw0 hw1 hsum,
      kuhnInterp_eq_sum_of_barycentric hJ g₂ h hw0 hw1 hsum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ smul_sub (w k) _ _
  · simp [kuhnInterp_of_notMem hJ _ hμ]

/-- Constant reproduction of `kuhnInterp` on `stdSimplexSet m`. -/
theorem kuhnInterp_const {m J : ℕ} (hJ : 1 ≤ J) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : E) {μ : EuclideanSpace ℝ (Fin (m + 1))} (hμ : μ ∈ stdSimplexSet m) :
    kuhnInterp m J hJ (fun _ ↦ c) μ = c := by
  obtain ⟨b, π, h, w, hw0, hw1, hsum⟩ := exists_kuhnSimplex_barycentric hJ hμ
  rw [kuhnInterp_eq_sum_of_barycentric hJ (fun _ ↦ c) h hw0 hw1 hsum, ← Finset.sum_smul, hw1,
    one_smul]

/-- Exact reproduction of linear maps on `stdSimplexSet m`. -/
theorem kuhnInterp_linearMap {m J : ℕ} (hJ : 1 ≤ J) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] E) {μ : EuclideanSpace ℝ (Fin (m + 1))}
    (hμ : μ ∈ stdSimplexSet m) :
    kuhnInterp m J hJ (fun z ↦ L (kuhnNode m J z)) μ = L μ := by
  obtain ⟨b, π, h, w, hw0, hw1, hsum⟩ := exists_kuhnSimplex_barycentric hJ hμ
  rw [kuhnInterp_eq_sum_of_barycentric hJ (fun z ↦ L (kuhnNode m J z)) h hw0 hw1 hsum, ← hsum,
    map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (map_smul L (w k) _).symm

/-- Exact reproduction of affine functions `μ ↦ c + L μ` on `stdSimplexSet m`. -/
theorem kuhnInterp_affine {m J : ℕ} (hJ : 1 ≤ J) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : E) (L : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] E) {μ : EuclideanSpace ℝ (Fin (m + 1))}
    (hμ : μ ∈ stdSimplexSet m) :
    kuhnInterp m J hJ (fun z ↦ c + L (kuhnNode m J z)) μ = c + L μ := by
  change kuhnInterp m J hJ ((fun _ ↦ c) + fun z ↦ L (kuhnNode m J z)) μ = c + L μ
  rw [kuhnInterp_add, kuhnInterp_const hJ c hμ, kuhnInterp_linearMap hJ L hμ]

/-- Exact reproduction of continuous affine maps on `stdSimplexSet m`. -/
theorem kuhnInterp_continuousAffineMap {m J : ℕ} (hJ : 1 ≤ J)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : EuclideanSpace ℝ (Fin (m + 1)) →ᴬ[ℝ] E) {μ : EuclideanSpace ℝ (Fin (m + 1))}
    (hμ : μ ∈ stdSimplexSet m) :
    kuhnInterp m J hJ (fun z ↦ A (kuhnNode m J z)) μ = A μ := by
  obtain ⟨b, π, h, w, hw0, hw1, hsum⟩ := exists_kuhnSimplex_barycentric hJ hμ
  rw [kuhnInterp_eq_sum_of_barycentric hJ (fun z ↦ A (kuhnNode m J z)) h hw0 hw1 hsum, ← hsum,
    ← Finset.affineCombination_eq_linear_combination _ _ _ hw1,
    ← Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  exact (Finset.map_affineCombination Finset.univ
    (fun k ↦ kuhnNode m J (gridKuhnVertex h k)) w hw1 A.toAffineMap).symm

end KuhnInterpolantBasic

end FiniteElement
