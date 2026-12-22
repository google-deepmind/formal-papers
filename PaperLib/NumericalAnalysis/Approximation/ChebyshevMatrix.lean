module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace.Real

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

/-!
# Chebyshev Matrices and Discrete Best Uniform Approximation

This module develops the finite-dimensional theory of discrete best uniform ($\ell_\infty$)
approximation by Chebyshev (Haar-condition) matrices `V : Matrix m k ℝ`, following the classical
theory of Dzyadyk and Zamarashkin–Morozov–Tyrtyshnikov.

## Main declarations

* `Matrix.IsChebyshev`: a matrix `V : Matrix m k R` satisfying the Haar condition that `k ↪ m` is
  nonempty and every square row submatrix `V.submatrix s id` (`s : k ↪ m`) has nonzero determinant.
* `Matrix.isChebyshev_fin_iff`: equivalence for `Matrix (Fin n) (Fin r) R` using strictly
  increasing row selections `Fin r ↪o Fin n`.
* `Matrix.isOpen_isChebyshev`: the set of real Chebyshev matrices is open.
* `Matrix.uniformApproxError`, `Matrix.IsBestUniformApprox`, `Matrix.bestUniformApprox`:
  the minimal $\ell_\infty$ residual `inf_{u} ‖a - V *ᵥ u‖` and its minimizers.
* `Matrix.IsChebyshev.card_activeIndices_ge`: for a real Chebyshev matrix with more rows than
  columns, any best uniform approximant achieves the maximum residual magnitude at least
  `Fintype.card k + 1` times.
* `Matrix.IsChebyshev.existsUnique_isBestUniformApprox` and
  `Matrix.continuousOn_bestUniformApprox`: existence, uniqueness, and joint continuity of the best
  uniform approximant on Chebyshev matrices.
* `Matrix.isBestUniformApprox_iff_remez`: the Remez–Kolmogorov optimality criterion for discrete
  best uniform approximation.
* `Matrix.IsCharacteristicSet`, `Matrix.exists_isCharacteristicSet_card_le`, and
  `Matrix.IsChebyshev.card_ge_of_isCharacteristicSet`: characteristic sets and the de la Vallée
  Poussin–Carathéodory cardinality bounds.

## References

* Stanislav Morozov, Dmitry Zheltkov, Alexander Osinsky, *Accelerated alternating minimization
  algorithm for low-rank approximations in the Chebyshev norm*, arXiv:2410.05247 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Chebyshev Matrices -/

section ChebyshevMatrix

variable {m k R : Type*}

/-- A matrix `V : Matrix m k R` is *Chebyshev* (satisfies the discrete Haar condition) if there
exists an injection `k ↪ m` and every square row submatrix `V.submatrix s id` (`s : k ↪ m`) has
nonzero determinant. -/
def IsChebyshev [Fintype k] [DecidableEq k] [CommRing R] (V : Matrix m k R) : Prop :=
  Nonempty (k ↪ m) ∧ ∀ s : k ↪ m, (V.submatrix s id).det ≠ 0

theorem isChebyshev_def [Fintype k] [DecidableEq k] [CommRing R] (V : Matrix m k R) :
    V.IsChebyshev ↔ Nonempty (k ↪ m) ∧ ∀ s : k ↪ m, (V.submatrix s id).det ≠ 0 := by
  rfl

theorem isChebyshev_iff [Fintype k] [DecidableEq k] [CommRing R] {V : Matrix m k R} :
    V.IsChebyshev ↔ Nonempty (k ↪ m) ∧ ∀ s : k ↪ m, (V.submatrix s id).det ≠ 0 := by
  rfl

/-- For `Fin n × Fin r` matrices, `Matrix.IsChebyshev` is equivalent to `r ≤ n` together with
nonvanishing determinants on all strictly increasing `r`-row submatrices. -/
theorem isChebyshev_fin_iff [CommRing R] {n r : ℕ} {V : Matrix (Fin n) (Fin r) R} :
    V.IsChebyshev ↔ r ≤ n ∧ ∀ s : Fin r ↪o Fin n, (V.submatrix s id).det ≠ 0 := by
  classical
  constructor
  · rintro ⟨⟨e⟩, hdet⟩
    refine ⟨?_, fun s ↦ hdet s.toEmbedding⟩
    have hcard := Fintype.card_le_of_injective e e.injective
    simpa using hcard
  · rintro ⟨hrn, hdet⟩
    refine ⟨⟨Fin.castLEEmb hrn⟩, fun s ↦ ?_⟩
    let S : Finset (Fin n) := Finset.univ.image s
    have hScard : S.card = r := by
      rw [Finset.card_image_of_injective _ s.injective, Finset.card_fin]
    let emb : Fin r ↪o Fin n := S.orderEmbOfFin hScard
    let f : Fin r → Fin r :=
      fun i ↦ (S.orderIsoOfFin hScard).symm ⟨s i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h1 := congrArg (fun x ↦ (S.orderIsoOfFin hScard x).val) hij
      simp only [f, OrderIso.apply_symm_apply] at h1
      exact s.injective h1
    let e : Fin r ≃ Fin r :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    have hs : (s : Fin r → Fin n) = (emb : Fin r → Fin n) ∘ e := by
      funext i
      have h1 : emb (e i) = (S.orderIsoOfFin hScard (f i)).val := rfl
      rw [Function.comp_apply, h1]
      simp [f]
    have hsub : V.submatrix s id = (V.submatrix emb id).submatrix e id := by
      ext i j
      simp [hs]
    rw [hsub, Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h, hdet emb]

/-- Restricting a Chebyshev matrix to a row subset of size at least `k` preserves the Chebyshev
property. -/
theorem IsChebyshev.submatrix_rows [Fintype k] [DecidableEq k] [CommRing R]
    {m' : Type*} {V : Matrix m k R} (hV : V.IsChebyshev) (f : m' ↪ m) (hne : Nonempty (k ↪ m')) :
    (V.submatrix f id).IsChebyshev := by
  refine ⟨hne, fun s ↦ ?_⟩
  simpa [Matrix.submatrix_submatrix] using hV.2 (s.trans f)

/-- Scaling a Chebyshev matrix over an integral domain by a nonzero scalar preserves the Chebyshev
property. -/
theorem IsChebyshev.smul [Fintype k] [DecidableEq k] [CommRing R] [IsDomain R]
    {V : Matrix m k R} (hV : V.IsChebyshev) {c : R} (hc : c ≠ 0) :
    (c • V).IsChebyshev := by
  refine ⟨hV.1, fun s ↦ ?_⟩
  have hsub : (c • V).submatrix s id = c • (V.submatrix s id) := rfl
  rw [hsub, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hc) (hV.2 s)

/-- If a linear combination of the columns of a Chebyshev matrix vanishes on `k` distinct rows,
then the coefficient vector is zero. -/
theorem IsChebyshev.eq_zero_of_mulVec_eq_zero_on [Fintype k] [DecidableEq k] {K : Type*} [Field K]
    {V : Matrix m k K} (hV : V.IsChebyshev) (s : k ↪ m) {u : k → K}
    (hu : ∀ i : k, (V *ᵥ u) (s i) = 0) : u = 0 := by
  have hsub : (V.submatrix s id) *ᵥ u = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct] using hu i
  have hunit : IsUnit (V.submatrix s id).det := isUnit_iff_ne_zero.mpr (hV.2 s)
  have hlin : (V.submatrix s id)⁻¹ *ᵥ ((V.submatrix s id) *ᵥ u) = 0 := by
    rw [hsub, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at hlin
  exact hlin

/-- A Chebyshev matrix over a field has injective column-space map `V.mulVec`. -/
theorem IsChebyshev.mulVec_injective [Fintype k] [DecidableEq k] {K : Type*} [Field K]
    {V : Matrix m k K} (hV : V.IsChebyshev) : Function.Injective V.mulVec := by
  intro u v huv
  obtain ⟨s⟩ := hV.1
  have hdiff : u - v = 0 := hV.eq_zero_of_mulVec_eq_zero_on s fun i ↦ by
    rw [Matrix.mulVec_sub, Pi.sub_apply, huv, sub_self]
  exact sub_eq_zero.mp hdiff

/-- For a Chebyshev matrix `V : Matrix m k K` over a field and any subset `J : Finset m` of size
at most `Fintype.card k`, every target vector on `J` is realized by `V *ᵥ u`. -/
theorem IsChebyshev.exists_mulVec_eq_on [Finite m] [Fintype k] [DecidableEq k] {K : Type*}
    [Field K] {V : Matrix m k K} (hV : V.IsChebyshev) (J : Finset m)
    (hJ : J.card ≤ Fintype.card k) (b : J → K) :
    ∃ u : k → K, ∀ i : J, (V *ᵥ u) i = b i := by
  classical
  have := Fintype.ofFinite m
  have hcard_km : Fintype.card k ≤ Fintype.card m := by
    obtain ⟨s⟩ := hV.1
    exact Fintype.card_le_of_injective s s.injective
  have hcard_compl : Fintype.card k - J.card ≤ (Finset.univ \ J).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard_compl
  have hdisj : Disjoint J T := Finset.disjoint_sdiff.mono_right hTsub
  have hJTcard : (J ∪ T).card = Fintype.card k := by
    rw [Finset.card_union_of_disjoint hdisj, hTcard]
    omega
  let e : k ≃ (J ∪ T : Finset m) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, hJTcard])
  let s : k ↪ m := e.toEmbedding.trans (Function.Embedding.subtype _)
  let rhs : k → K := fun j ↦ if hj : s j ∈ J then b ⟨s j, hj⟩ else 0
  have hunit : IsUnit (V.submatrix s id).det := isUnit_iff_ne_zero.mpr (hV.2 s)
  refine ⟨(V.submatrix s id)⁻¹ *ᵥ rhs, fun ⟨i, hi⟩ ↦ ?_⟩
  have hiJT : i ∈ J ∪ T := Finset.mem_union_left T hi
  let j : k := e.symm ⟨i, hiJT⟩
  have hsj : s j = i := by
    change (e (e.symm ⟨i, hiJT⟩) : m) = i
    simp
  have hmul : ((V.submatrix s id) *ᵥ ((V.submatrix s id)⁻¹ *ᵥ rhs)) j = rhs j := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hrow : (V *ᵥ ((V.submatrix s id)⁻¹ *ᵥ rhs)) (s j) = rhs j := by
    simpa [Matrix.mulVec, dotProduct] using hmul
  have hrow' : (V *ᵥ ((V.submatrix s id)⁻¹ *ᵥ rhs)) i = rhs j := hsj ▸ hrow
  change (V *ᵥ ((V.submatrix s id)⁻¹ *ᵥ rhs)) i = b ⟨i, hi⟩
  rw [hrow']
  simp only [rhs, hsj, hi, dite_true]

/-- The set of real Chebyshev matrices is open in `Matrix m k ℝ`. -/
theorem isOpen_isChebyshev [Finite m] [Fintype k] [DecidableEq k] :
    IsOpen {V : Matrix m k ℝ | V.IsChebyshev} := by
  classical
  have := Fintype.ofFinite m
  by_cases hne : Nonempty (k ↪ m)
  · have hEq : {V : Matrix m k ℝ | V.IsChebyshev} =
        ⋂ s : k ↪ m, {V : Matrix m k ℝ | (V.submatrix s id).det ≠ 0} := by
      ext V
      simp [IsChebyshev, hne]
    rw [hEq]
    refine isOpen_iInter_of_finite fun s ↦ ?_
    have hcont : Continuous (fun V : Matrix m k ℝ ↦ (V.submatrix s id).det) := by
      have hsub : Continuous (fun V : Matrix m k ℝ ↦ V.submatrix s id) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦
          (continuous_apply j).comp (continuous_apply (s i))
      exact continuous_id.matrix_det.comp hsub
    exact isOpen_ne.preimage hcont
  · have hEq : {V : Matrix m k ℝ | V.IsChebyshev} = ∅ := by
      ext V
      simp [IsChebyshev, hne]
    rw [hEq]
    exact isOpen_empty

end ChebyshevMatrix

/-! ### Discrete Best Uniform Approximation -/

section UniformApprox

variable {m k : Type*} [Fintype m] [Fintype k]

/-- The minimal $\ell_\infty$ residual error `inf_{u ∈ ℝ^k} ‖a - V *ᵥ u‖` of approximating
`a : m → ℝ` by columns of `V : Matrix m k ℝ`. -/
noncomputable def uniformApproxError (V : Matrix m k ℝ) (a : m → ℝ) : ℝ :=
  sInf (Set.range fun u : k → ℝ ↦ ‖a - V *ᵥ u‖)

theorem uniformApproxError_def (V : Matrix m k ℝ) (a : m → ℝ) :
    uniformApproxError V a = sInf (Set.range fun u : k → ℝ ↦ ‖a - V *ᵥ u‖) := by
  rfl

private lemma uniformApproxError_bddBelow (V : Matrix m k ℝ) (a : m → ℝ) :
    BddBelow (Set.range fun u : k → ℝ ↦ ‖a - V *ᵥ u‖) :=
  ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩

theorem uniformApproxError_nonneg (V : Matrix m k ℝ) (a : m → ℝ) :
    0 ≤ uniformApproxError V a :=
  Real.sInf_nonneg fun _ ⟨_, hu⟩ ↦ hu ▸ norm_nonneg _

theorem uniformApproxError_le (V : Matrix m k ℝ) (a : m → ℝ) (u : k → ℝ) :
    uniformApproxError V a ≤ ‖a - V *ᵥ u‖ :=
  csInf_le (uniformApproxError_bddBelow V a) ⟨u, rfl⟩

theorem le_uniformApproxError_iff {V : Matrix m k ℝ} {a : m → ℝ} {t : ℝ} :
    t ≤ uniformApproxError V a ↔ ∀ u : k → ℝ, t ≤ ‖a - V *ᵥ u‖ := by
  rw [uniformApproxError_def, le_csInf_iff (uniformApproxError_bddBelow V a) (Set.range_nonempty _)]
  simp

/-- Predicate stating that `u : k → ℝ` is a best uniform ($\ell_\infty$) approximant to `a` in
the column space of `V`. -/
def IsBestUniformApprox (V : Matrix m k ℝ) (a : m → ℝ) (u : k → ℝ) : Prop :=
  ∀ v : k → ℝ, ‖a - V *ᵥ u‖ ≤ ‖a - V *ᵥ v‖

theorem isBestUniformApprox_def (V : Matrix m k ℝ) (a : m → ℝ) (u : k → ℝ) :
    IsBestUniformApprox V a u ↔ ∀ v : k → ℝ, ‖a - V *ᵥ u‖ ≤ ‖a - V *ᵥ v‖ := by
  rfl

theorem isBestUniformApprox_iff {V : Matrix m k ℝ} {a : m → ℝ} {u : k → ℝ} :
    IsBestUniformApprox V a u ↔ ∀ v : k → ℝ, ‖a - V *ᵥ u‖ ≤ ‖a - V *ᵥ v‖ := by
  rfl

theorem isBestUniformApprox_iff_norm_eq {V : Matrix m k ℝ} {a : m → ℝ} {u : k → ℝ} :
    IsBestUniformApprox V a u ↔ ‖a - V *ᵥ u‖ = uniformApproxError V a := by
  constructor
  · intro h
    exact le_antisymm (le_uniformApproxError_iff.mpr h) (uniformApproxError_le V a u)
  · intro h v
    rw [h]
    exact uniformApproxError_le V a v

/-- Every discrete uniform approximation problem `‖a - V *ᵥ u‖ → min` admits a minimizer. -/
theorem exists_isBestUniformApprox (V : Matrix m k ℝ) (a : m → ℝ) :
    ∃ u : k → ℝ, IsBestUniformApprox V a u := by
  let S : Submodule ℝ (m → ℝ) := LinearMap.range V.mulVecLin
  have hclosed : IsClosed (S : Set (m → ℝ)) := Submodule.isClosed_of_finiteDimensional S
  have hne : (S : Set (m → ℝ)).Nonempty := ⟨0, S.zero_mem⟩
  obtain ⟨y, hyS, hymin⟩ := hclosed.exists_infDist_eq_dist hne a
  obtain ⟨u, rfl⟩ := hyS
  refine ⟨u, fun v ↦ ?_⟩
  have hle : dist a (V.mulVecLin u) ≤ dist a (V.mulVecLin v) := by
    rw [← hymin]
    exact Metric.infDist_le_dist_of_mem ⟨v, rfl⟩
  simpa [dist_eq_norm, Matrix.mulVecLin_apply] using hle

/-- A canonical best uniform approximant to `a` in the column space of `V`. When `V` is Chebyshev,
this is the unique minimizer. -/
noncomputable def bestUniformApprox (V : Matrix m k ℝ) (a : m → ℝ) : k → ℝ :=
  Classical.choose (exists_isBestUniformApprox V a)

theorem isBestUniformApprox_bestUniformApprox (V : Matrix m k ℝ) (a : m → ℝ) :
    IsBestUniformApprox V a (bestUniformApprox V a) :=
  Classical.choose_spec (exists_isBestUniformApprox V a)

@[simp]
theorem norm_sub_mulVec_bestUniformApprox (V : Matrix m k ℝ) (a : m → ℝ) :
    ‖a - V *ᵥ bestUniformApprox V a‖ = uniformApproxError V a :=
  isBestUniformApprox_iff_norm_eq.mp (isBestUniformApprox_bestUniformApprox V a)

theorem uniformApproxError_pos_iff {V : Matrix m k ℝ} {a : m → ℝ} :
    0 < uniformApproxError V a ↔ a ∉ Set.range V.mulVec := by
  constructor
  · rintro hpos ⟨u, rfl⟩
    have hle := uniformApproxError_le V (V *ᵥ u) u
    simp at hle
    linarith
  · intro hnot
    have hne : a - V *ᵥ bestUniformApprox V a ≠ 0 := by
      intro h0
      exact hnot ⟨bestUniformApprox V a, (sub_eq_zero.mp h0).symm⟩
    rw [← norm_sub_mulVec_bestUniformApprox]
    exact norm_pos_iff.mpr hne

/-- The finset of row indices where the residual `a - V *ᵥ u` attains its maximum magnitude
`‖a - V *ᵥ u‖`. -/
noncomputable def activeIndices (V : Matrix m k ℝ) (a : m → ℝ) (u : k → ℝ) : Finset m := by
  classical
  exact Finset.univ.filter fun j ↦ |a j - (V *ᵥ u) j| = ‖a - V *ᵥ u‖

@[simp, grind =]
theorem mem_activeIndices_iff {V : Matrix m k ℝ} {a : m → ℝ} {u : k → ℝ} {j : m} :
    j ∈ activeIndices V a u ↔ |a j - (V *ᵥ u) j| = ‖a - V *ᵥ u‖ := by
  classical
  simp [activeIndices]

theorem activeIndices_nonempty [Nonempty m] (V : Matrix m k ℝ) (a : m → ℝ) (u : k → ℝ) :
    (activeIndices V a u).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : m ↦ ‖(a - V *ᵥ u) j‖₊)
  refine ⟨j, mem_activeIndices_iff.mpr ?_⟩
  rw [Pi.norm_def, hj]
  simp [Real.norm_eq_abs]

private lemma norm_sub_mulVec_lt_of_sign_agree {V : Matrix m k ℝ} {a : m → ℝ} {u d : k → ℝ}
    (hw : 0 < ‖a - V *ᵥ u‖)
    (hd : ∀ j ∈ activeIndices V a u, 0 < Real.sign (a j - (V *ᵥ u) j) * (V *ᵥ d) j) :
    ∃ ε : ℝ, 0 < ε ∧ ‖a - V *ᵥ (u + ε • d)‖ < ‖a - V *ᵥ u‖ := by
  classical
  set w : m → ℝ := a - V *ᵥ u
  set J : Finset m := activeIndices V a u
  have hgap : ∀ j ∉ J, |w j| < ‖w‖ := fun j hj ↦ by
    have hle : |w j| ≤ ‖w‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm w j
    exact lt_of_le_of_ne hle fun hEq ↦ hj (mem_activeIndices_iff.mpr hEq)
  have hε_each : ∀ j : m, ∃ ε > 0, ∀ t ∈ Set.Ioo (0 : ℝ) ε, |w j - t * (V *ᵥ d) j| < ‖w‖ := by
    intro j
    by_cases hj : j ∈ J
    · have hpos : 0 < Real.sign (w j) * (V *ᵥ d) j := hd j hj
      have hwj : |w j| = ‖w‖ := mem_activeIndices_iff.mp hj
      have hwj_ne : w j ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hwj
        linarith
      by_cases hsign : 0 < w j
      · have hs : Real.sign (w j) = 1 := Real.sign_of_pos hsign
        rw [hs, one_mul] at hpos
        refine ⟨w j / (V *ᵥ d) j, div_pos hsign hpos, fun t ht ↦ ?_⟩
        have ht1 : t * (V *ᵥ d) j < w j := (lt_div_iff₀ hpos).mp ht.2
        have ht2 : 0 < t * (V *ᵥ d) j := mul_pos ht.1 hpos
        rw [abs_of_pos (sub_pos.mpr ht1), ← hwj, abs_of_pos hsign]
        linarith
      · have hneg : w j < 0 := lt_of_le_of_ne (not_lt.mp hsign) hwj_ne
        have hs : Real.sign (w j) = -1 := Real.sign_of_neg hneg
        rw [hs, neg_one_mul, neg_pos] at hpos
        refine ⟨(-w j) / (-(V *ᵥ d) j), div_pos (neg_pos.mpr hneg) (neg_pos.mpr hpos),
          fun t ht ↦ ?_⟩
        have ht1 : t * (-(V *ᵥ d) j) < -w j := (lt_div_iff₀ (neg_pos.mpr hpos)).mp ht.2
        have ht2 : t * (V *ᵥ d) j < 0 := mul_neg_of_pos_of_neg ht.1 hpos
        rw [abs_of_neg (by linarith), ← hwj, abs_of_neg hneg]
        linarith
    · have hlt : |w j| < ‖w‖ := hgap j hj
      have hden : 0 < |(V *ᵥ d) j| + 1 := by positivity
      refine ⟨(‖w‖ - |w j|) / (|(V *ᵥ d) j| + 1), div_pos (sub_pos.mpr hlt) hden, fun t ht ↦ ?_⟩
      have h1 : |w j - t * (V *ᵥ d) j| ≤ |w j| + t * |(V *ᵥ d) j| := by
        calc |w j - t * (V *ᵥ d) j|
            ≤ |w j| + |t * (V *ᵥ d) j| := abs_sub _ _
          _ = |w j| + t * |(V *ᵥ d) j| := by rw [abs_mul, abs_of_pos ht.1]
      have h2 : t * |(V *ᵥ d) j| < ‖w‖ - |w j| := by
        have hlt' : t * (|(V *ᵥ d) j| + 1) < ‖w‖ - |w j| := (lt_div_iff₀ hden).mp ht.2
        nlinarith [ht.1]
      linarith
  choose ε hε_pos hε_lt using hε_each
  have hne_m : Nonempty m := by
    by_contra h
    have hE : IsEmpty m := not_nonempty_iff.mp h
    have hw0 : w = 0 := Subsingleton.elim _ _
    simp [hw0] at hw
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ ε Finset.univ_nonempty
  refine ⟨ε j₀ / 2, half_pos (hε_pos j₀), ?_⟩
  rw [pi_norm_lt_iff hw]
  intro j
  have ht_mem : ε j₀ / 2 ∈ Set.Ioo (0 : ℝ) (ε j) :=
    ⟨half_pos (hε_pos j₀), lt_of_lt_of_le (half_lt_self (hε_pos j₀)) (hj₀ j (Finset.mem_univ j))⟩
  have hres : (a - V *ᵥ (u + (ε j₀ / 2) • d)) j = w j - (ε j₀ / 2) * (V *ᵥ d) j := by
    simp [w, Matrix.mulVec_add, Matrix.mulVec_smul, sub_sub]
  rw [Real.norm_eq_abs, hres]
  exact hε_lt j (ε j₀ / 2) ht_mem

/-- For a Chebyshev matrix `V : Matrix m k ℝ` with `Fintype.card k < Fintype.card m`, any best
uniform approximant achieves the maximal residual magnitude at least `Fintype.card k + 1` times. -/
theorem IsChebyshev.card_activeIndices_ge [DecidableEq k] {V : Matrix m k ℝ}
    (hV : V.IsChebyshev) (hlt : Fintype.card k < Fintype.card m) {a : m → ℝ} {u : k → ℝ}
    (hu : IsBestUniformApprox V a u) :
    Fintype.card k + 1 ≤ (activeIndices V a u).card := by
  by_cases hw0 : ‖a - V *ᵥ u‖ = 0
  · have hJ : activeIndices V a u = Finset.univ := by
      ext j
      have hj0 : a j - (V *ᵥ u) j = 0 := by
        have := norm_eq_zero.mp hw0
        exact congrFun this j
      simp [hj0, hw0]
    rw [hJ, Finset.card_univ]
    omega
  · have hwpos : 0 < ‖a - V *ᵥ u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
    by_contra hlt_card
    have hle : (activeIndices V a u).card ≤ Fintype.card k := by omega
    obtain ⟨d, hd⟩ := hV.exists_mulVec_eq_on (activeIndices V a u) hle
      (fun j ↦ Real.sign (a j.val - (V *ᵥ u) j.val))
    have hagree : ∀ j ∈ activeIndices V a u,
        0 < Real.sign (a j - (V *ᵥ u) j) * (V *ᵥ d) j := by
      intro j hj
      rw [hd ⟨j, hj⟩]
      have hwj : |a j - (V *ᵥ u) j| = ‖a - V *ᵥ u‖ := mem_activeIndices_iff.mp hj
      have hwj_ne : a j - (V *ᵥ u) j ≠ 0 := by
        intro h0
        rw [h0, abs_zero] at hwj
        linarith
      rcases lt_or_gt_of_ne hwj_ne with hneg | hpos
      · simp [Real.sign_of_neg hneg]
      · simp [Real.sign_of_pos hpos]
    obtain ⟨ε, _, hlt_norm⟩ := norm_sub_mulVec_lt_of_sign_agree hwpos hagree
    exact not_lt_of_ge (hu (u + ε • d)) hlt_norm

/-- `Fin`-indexed form of `Matrix.IsChebyshev.card_activeIndices_ge`: there exist `r + 1` strictly
increasing row indices where the best uniform residual attains its maximum magnitude. -/
theorem IsChebyshev.exists_strictMono_active_fin {n r : ℕ} {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : V.IsChebyshev) (hlt : r < n) {a : Fin n → ℝ} {u : Fin r → ℝ}
    (hu : IsBestUniformApprox V a u) :
    ∃ s : Fin (r + 1) ↪o Fin n, ∀ j : Fin (r + 1), |a (s j) - (V *ᵥ u) (s j)| = ‖a - V *ᵥ u‖ := by
  have hcard : r + 1 ≤ (activeIndices V a u).card := by
    simpa using hV.card_activeIndices_ge (by simpa using hlt) hu
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨T.orderEmbOfFin hTcard, fun j ↦ ?_⟩
  exact mem_activeIndices_iff.mp (hTsub (Finset.orderEmbOfFin_mem T hTcard j))

/-- Uniqueness of the best uniform approximant for a Chebyshev matrix. -/
theorem IsChebyshev.eq_of_isBestUniformApprox [DecidableEq k] {V : Matrix m k ℝ}
    (hV : V.IsChebyshev) {a : m → ℝ} {u₁ u₂ : k → ℝ}
    (hu₁ : IsBestUniformApprox V a u₁) (hu₂ : IsBestUniformApprox V a u₂) : u₁ = u₂ := by
  have hcard_km : Fintype.card k ≤ Fintype.card m := by
    obtain ⟨s⟩ := hV.1
    exact Fintype.card_le_of_injective s s.injective
  by_cases heq_card : Fintype.card k = Fintype.card m
  · obtain ⟨s⟩ := hV.1
    have hbij : Function.Bijective s := (Fintype.bijective_iff_injective_and_card s).mpr
      ⟨s.injective, heq_card⟩
    let e : k ≃ m := Equiv.ofBijective s hbij
    have hunit : IsUnit (V.submatrix e id).det := isUnit_iff_ne_zero.mpr (hV.2 s)
    let u₀ : k → ℝ := (V.submatrix e id)⁻¹ *ᵥ (a ∘ e)
    have hVu₀ : V *ᵥ u₀ = a := by
      ext i
      have h1 := congrFun (by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec] :
          (V.submatrix e id) *ᵥ u₀ = a ∘ e) (e.symm i)
      simpa [Matrix.mulVec, dotProduct] using h1
    have h1 : ‖a - V *ᵥ u₁‖ = 0 := le_antisymm (by simpa [hVu₀] using hu₁ u₀) (norm_nonneg _)
    have h2 : ‖a - V *ᵥ u₂‖ = 0 := le_antisymm (by simpa [hVu₀] using hu₂ u₀) (norm_nonneg _)
    have hVu₁ : V *ᵥ u₁ = a := (sub_eq_zero.mp (norm_eq_zero.mp h1)).symm
    have hVu₂ : V *ᵥ u₂ = a := (sub_eq_zero.mp (norm_eq_zero.mp h2)).symm
    exact hV.mulVec_injective (hVu₁.trans hVu₂.symm)
  · have hlt : Fintype.card k < Fintype.card m := lt_of_le_of_ne hcard_km heq_card
    set μ : ℝ := uniformApproxError V a
    have hnorm₁ : ‖a - V *ᵥ u₁‖ = μ := isBestUniformApprox_iff_norm_eq.mp hu₁
    have hnorm₂ : ‖a - V *ᵥ u₂‖ = μ := isBestUniformApprox_iff_norm_eq.mp hu₂
    let um : k → ℝ := (2 : ℝ)⁻¹ • (u₁ + u₂)
    have hnorm_m : ‖a - V *ᵥ um‖ ≤ μ := by
      have hsplit : a - V *ᵥ um = (2 : ℝ)⁻¹ • (a - V *ᵥ u₁) + (2 : ℝ)⁻¹ • (a - V *ᵥ u₂) := by
        ext i
        simp only [um, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_smul,
          Matrix.mulVec_add, smul_eq_mul]
        ring
      rw [hsplit]
      calc ‖(2 : ℝ)⁻¹ • (a - V *ᵥ u₁) + (2 : ℝ)⁻¹ • (a - V *ᵥ u₂)‖
          ≤ ‖(2 : ℝ)⁻¹ • (a - V *ᵥ u₁)‖ + ‖(2 : ℝ)⁻¹ • (a - V *ᵥ u₂)‖ := norm_add_le _ _
        _ = (2 : ℝ)⁻¹ * μ + (2 : ℝ)⁻¹ * μ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), hnorm₁, hnorm₂]
        _ = μ := by ring
    have hum : IsBestUniformApprox V a um :=
      isBestUniformApprox_iff_norm_eq.mpr (le_antisymm hnorm_m (uniformApproxError_le V a um))
    have hcard : Fintype.card k + 1 ≤ (activeIndices V a um).card :=
      hV.card_activeIndices_ge hlt hum
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Nat.le_of_succ_le hcard)
    let e : k ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hTcard])
    let s : k ↪ m := e.toEmbedding.trans (Function.Embedding.subtype _)
    have hzero : ∀ i : k, (V *ᵥ (u₁ - u₂)) (s i) = 0 := by
      intro i
      have hi : s i ∈ activeIndices V a um := hTsub (e i).property
      have hact : |a (s i) - (V *ᵥ um) (s i)| = μ := by
        rw [mem_activeIndices_iff.mp hi, isBestUniformApprox_iff_norm_eq.mp hum]
      have h1 : |a (s i) - (V *ᵥ u₁) (s i)| ≤ μ := by
        rw [← hnorm₁]
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (a - V *ᵥ u₁) (s i)
      have h2 : |a (s i) - (V *ᵥ u₂) (s i)| ≤ μ := by
        rw [← hnorm₂]
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (a - V *ᵥ u₂) (s i)
      have hmid : a (s i) - (V *ᵥ um) (s i) =
          (a (s i) - (V *ᵥ u₁) (s i) + (a (s i) - (V *ᵥ u₂) (s i))) / 2 := by
        simp only [um, Matrix.mulVec_smul, Matrix.mulVec_add, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]
        ring
      rw [hmid] at hact
      have h1' : -(μ) ≤ a (s i) - (V *ᵥ u₁) (s i) ∧ a (s i) - (V *ᵥ u₁) (s i) ≤ μ := abs_le.mp h1
      have h2' : -(μ) ≤ a (s i) - (V *ᵥ u₂) (s i) ∧ a (s i) - (V *ᵥ u₂) (s i) ≤ μ := abs_le.mp h2
      have hEq : a (s i) - (V *ᵥ u₁) (s i) = a (s i) - (V *ᵥ u₂) (s i) := by
        rcases eq_or_eq_neg_of_abs_eq hact with hpos | hneg <;> linarith
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      linarith
    exact sub_eq_zero.mp (hV.eq_zero_of_mulVec_eq_zero_on s hzero)

/-- Existence and uniqueness of the best uniform approximant for a Chebyshev matrix. -/
theorem IsChebyshev.existsUnique_isBestUniformApprox [DecidableEq k] {V : Matrix m k ℝ}
    (hV : V.IsChebyshev) (a : m → ℝ) :
    ∃! u : k → ℝ, IsBestUniformApprox V a u :=
  ⟨bestUniformApprox V a, isBestUniformApprox_bestUniformApprox V a,
    fun _ hu ↦ hV.eq_of_isBestUniformApprox hu (isBestUniformApprox_bestUniformApprox V a)⟩

theorem IsChebyshev.bestUniformApprox_eq [DecidableEq k] {V : Matrix m k ℝ}
    (hV : V.IsChebyshev) {a : m → ℝ} {u : k → ℝ} (hu : IsBestUniformApprox V a u) :
    bestUniformApprox V a = u :=
  hV.eq_of_isBestUniformApprox (isBestUniformApprox_bestUniformApprox V a) hu

theorem IsChebyshev.bestUniformApprox_smul [DecidableEq k] {V : Matrix m k ℝ}
    (hV : V.IsChebyshev) (a : m → ℝ) {c : ℝ} (hc : c ≠ 0) :
    bestUniformApprox (c • V) a = c⁻¹ • bestUniformApprox V a := by
  refine (hV.smul hc).bestUniformApprox_eq fun v ↦ ?_
  have h1 : (c • V) *ᵥ (c⁻¹ • bestUniformApprox V a) = V *ᵥ bestUniformApprox V a := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h2 : (c • V) *ᵥ v = V *ᵥ (c • v) := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
  rw [h1, h2]
  exact isBestUniformApprox_bestUniformApprox V a (c • v)

/-- Joint continuity of `bestUniformApprox` in `(V, a)` at any Chebyshev matrix `V`. -/
theorem continuousAt_bestUniformApprox [DecidableEq k] {V : Matrix m k ℝ}
    (hV : V.IsChebyshev) (a : m → ℝ) :
    ContinuousAt (fun p : Matrix m k ℝ × (m → ℝ) ↦ bestUniformApprox p.1 p.2) (V, a) := by
  by_cases hk : IsEmpty k
  · have : Subsingleton (k → ℝ) := inferInstance
    have hconst : (fun p : Matrix m k ℝ × (m → ℝ) ↦ bestUniformApprox p.1 p.2) = fun _ ↦ 0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hconst]
    exact continuousAt_const
  · rw [not_isEmpty_iff] at hk
    let f : Matrix m k ℝ × (m → ℝ) → (k → ℝ) := fun p ↦ bestUniformApprox p.1 p.2
    have hsphere_cpt : IsCompact (Metric.sphere (0 : k → ℝ) 1) := isCompact_sphere 0 1
    have hsphere_ne : (Metric.sphere (0 : k → ℝ) 1).Nonempty := by
      obtain ⟨i₀⟩ := hk
      refine ⟨Pi.single i₀ (1 : ℝ), ?_⟩
      simp [Pi.norm_single]
    have hcont_V : Continuous (fun u : k → ℝ ↦ ‖V *ᵥ u‖) :=
      continuous_norm.comp V.mulVecLin.continuous_of_finiteDimensional
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hsphere_cpt.exists_isMinOn hsphere_ne hcont_V.continuousOn
    have hγ_pos : 0 < ‖V *ᵥ u₀‖ := by
      have hu₀_ne : u₀ ≠ 0 := by
        intro h0
        simp [h0] at hu₀_mem
      exact norm_pos_iff.mpr fun h0 ↦ hu₀_ne (hV.mulVec_injective (by simpa using h0))
    set γ : ℝ := ‖V *ᵥ u₀‖
    have hV_coercive : ∀ u : k → ℝ, γ * ‖u‖ ≤ ‖V *ᵥ u‖ := by
      intro u
      by_cases hu : u = 0
      · simp [hu]
      · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hmem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : k → ℝ) 1 := by
          simp [norm_smul, inv_mul_cancel₀ hnu.ne']
        have hmin : γ ≤ ‖V *ᵥ (‖u‖⁻¹ • u)‖ := hu₀_min hmem
        rw [Matrix.mulVec_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le)] at hmin
        have hmul := mul_le_mul_of_nonneg_right hmin hnu.le
        calc γ * ‖u‖ ≤ ‖u‖⁻¹ * ‖V *ᵥ u‖ * ‖u‖ := hmul
          _ = ‖V *ᵥ u‖ := by field_simp [hnu.ne']
    let δ : ℝ := γ / (2 * (Fintype.card k + 1 : ℝ))
    have hδ_pos : 0 < δ := div_pos hγ_pos (by positivity)
    let U : Set (Matrix m k ℝ) := ⋂ i : m, ⋂ j : k, {W : Matrix m k ℝ | |W i j - V i j| < δ}
    have hUopen : IsOpen U := by
      refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦ ?_
      have hcont : Continuous (fun W : Matrix m k ℝ ↦ |W i j - V i j|) := by fun_prop
      exact isOpen_lt hcont continuous_const
    have hVU : V ∈ U := by
      simp [U, hδ_pos]
    have hW_coercive : ∀ W ∈ U, ∀ u : k → ℝ, (γ / 2) * ‖u‖ ≤ ‖W *ᵥ u‖ := by
      intro W hW u
      have hdiff_le : ‖(W - V) *ᵥ u‖ ≤ (γ / 2) * ‖u‖ := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg (half_pos hγ_pos).le (norm_nonneg u))]
        intro i
        rw [Real.norm_eq_abs]
        have hsum : |((W - V) *ᵥ u) i| ≤ ∑ j : k, |W i j - V i j| * |u j| := by
          simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
          exact le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun j _ ↦ by rw [abs_mul])
        have hterm : ∑ j : k, |W i j - V i j| * |u j| ≤ ∑ _j : k, δ * ‖u‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hWij : |W i j - V i j| < δ := by
            have := Set.mem_iInter.mp (Set.mem_iInter.mp hW i) j
            simpa using this
          have huj : |u j| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm u j
          exact mul_le_mul hWij.le huj (abs_nonneg _) hδ_pos.le
        have hcard_le : (Fintype.card k : ℝ) * (δ * ‖u‖) ≤ (γ / 2) * ‖u‖ := by
          have h1 : (Fintype.card k : ℝ) * δ ≤ γ / 2 := by
            simp only [δ]
            have hpos : (0 : ℝ) < (Fintype.card k : ℝ) + 1 := by positivity
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (norm_nonneg u)
        calc |((W - V) *ᵥ u) i| ≤ ∑ j : k, |W i j - V i j| * |u j| := hsum
          _ ≤ ∑ _j : k, δ * ‖u‖ := hterm
          _ = (Fintype.card k : ℝ) * (δ * ‖u‖) := by simp [nsmul_eq_mul]
          _ ≤ (γ / 2) * ‖u‖ := hcard_le
      have htri : ‖V *ᵥ u‖ ≤ ‖W *ᵥ u‖ + ‖(W - V) *ᵥ u‖ := by
        have : V *ᵥ u = W *ᵥ u - (W - V) *ᵥ u := by
          ext i
          simp [Matrix.sub_mulVec]
        rw [this]
        exact norm_sub_le _ _
      linarith [hV_coercive u]
    let R : ℝ := 4 * (‖a‖ + 1) / γ
    let K : Set (k → ℝ) := Metric.closedBall 0 R
    have hK : IsCompact K := isCompact_closedBall 0 R
    have hmemK : ∀ᶠ p in nhds (V, a), f p ∈ K := by
      have hN : U ×ˢ Metric.ball a 1 ∈ nhds (V, a) :=
        prod_mem_nhds (hUopen.mem_nhds hVU) (Metric.ball_mem_nhds a zero_lt_one)
      refine Filter.mem_of_superset hN ?_
      rintro ⟨W, b⟩ ⟨hWU, hba⟩
      have hb_le : ‖b‖ ≤ ‖a‖ + 1 := by
        have hdist : ‖b - a‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hba
        have htri : ‖b‖ ≤ ‖a‖ + ‖b - a‖ := by
          calc ‖b‖ = ‖a + (b - a)‖ := by abel_nf
            _ ≤ ‖a‖ + ‖b - a‖ := norm_add_le _ _
        linarith
      have hmin0 : ‖b - W *ᵥ f (W, b)‖ ≤ ‖b‖ := by
        have h0 := isBestUniformApprox_bestUniformApprox W b 0
        rw [Matrix.mulVec_zero, sub_zero] at h0
        exact h0
      have hWu : ‖W *ᵥ f (W, b)‖ ≤ 2 * ‖b‖ := by
        have htri : ‖W *ᵥ f (W, b)‖ ≤ ‖b‖ + ‖b - W *ᵥ f (W, b)‖ := by
          calc ‖W *ᵥ f (W, b)‖ = ‖b - (b - W *ᵥ f (W, b))‖ := by abel_nf
            _ ≤ ‖b‖ + ‖b - W *ᵥ f (W, b)‖ := norm_sub_le _ _
        linarith
      have hcoer := hW_coercive W hWU (f (W, b))
      change ‖f (W, b) - 0‖ ≤ R
      rw [sub_zero]
      simp only [R]
      rw [le_div_iff₀ hγ_pos]
      linarith
    have hcont_res : Continuous (fun q : (Matrix m k ℝ × (m → ℝ)) × (k → ℝ) ↦
        ‖q.1.2 - q.1.1 *ᵥ q.2‖) := by
      refine continuous_norm.comp
        ((continuous_snd.comp continuous_fst).sub (continuous_pi fun i ↦ ?_))
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    refine hK.tendsto_nhds_of_unique_mapClusterPt hmemK fun u _ hu ↦ ?_
    have hu_best : IsBestUniformApprox V a u := by
      intro v
      by_contra hlt
      push Not at hlt
      set mid : ℝ := (‖a - V *ᵥ v‖ + ‖a - V *ᵥ u‖) / 2
      have hlt₁ : ‖a - V *ᵥ v‖ < mid := by dsimp only [mid]; linarith
      have hlt₂ : mid < ‖a - V *ᵥ u‖ := by dsimp only [mid]; linarith
      have hnbhd₁ : {q : (Matrix m k ℝ × (m → ℝ)) × (k → ℝ) | mid < ‖q.1.2 - q.1.1 *ᵥ q.2‖} ∈
          nhds ((V, a), u) :=
        (isOpen_lt continuous_const hcont_res).mem_nhds hlt₂
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnbhd₁
      obtain ⟨t₁, ht₁, s, hs, hts⟩ := hnbhd₁
      have hcont_v : Continuous (fun p : Matrix m k ℝ × (m → ℝ) ↦ ‖p.2 - p.1 *ᵥ v‖) :=
        hcont_res.comp (continuous_id.prodMk continuous_const)
      have ht₂ : {p : Matrix m k ℝ × (m → ℝ) | ‖p.2 - p.1 *ᵥ v‖ < mid} ∈ nhds (V, a) :=
        (isOpen_lt hcont_v continuous_const).mem_nhds hlt₁
      have hfreq : ∃ᶠ p in nhds (V, a), f p ∈ s :=
        (mapClusterPt_iff_frequently.mp hu) s hs
      have hboth : ∃ p, p ∈ t₁ ∩ {p | ‖p.2 - p.1 *ᵥ v‖ < mid} ∧ f p ∈ s := by
        have hmem := Filter.inter_mem ht₁ ht₂
        exact (hfreq.and_eventually hmem).exists.imp fun p ⟨hf, hp⟩ ↦ ⟨hp, hf⟩
      obtain ⟨p, ⟨hp₁, hp₂⟩, hfp⟩ := hboth
      have hsmall : ‖p.2 - p.1 *ᵥ v‖ < mid := hp₂
      have hbig : mid < ‖p.2 - p.1 *ᵥ f p‖ := hts (Set.mk_mem_prod hp₁ hfp)
      have hopt : ‖p.2 - p.1 *ᵥ f p‖ ≤ ‖p.2 - p.1 *ᵥ v‖ :=
        isBestUniformApprox_bestUniformApprox p.1 p.2 v
      linarith
    exact (hV.bestUniformApprox_eq hu_best).symm

/-- Joint continuity of `bestUniformApprox` on the open domain of Chebyshev matrices paired with
arbitrary right-hand sides. -/
theorem continuousOn_bestUniformApprox [DecidableEq k] :
    ContinuousOn (fun p : Matrix m k ℝ × (m → ℝ) ↦ bestUniformApprox p.1 p.2)
      ({V : Matrix m k ℝ | V.IsChebyshev} ×ˢ Set.univ) :=
  fun p hp ↦ (continuousAt_bestUniformApprox hp.1 p.2).continuousWithinAt

/-! ### Remez–Kolmogorov Optimality Criterion -/

/-- **Remez–Kolmogorov optimality criterion** (vector-sum form): `u` is a best uniform approximant
to `a` in the column space of `V` if and only if there is a nonzero nonnegative weight vector `δ`
supported on the active index set `J = activeIndices V a u` such that
`∑ j : J, (Real.sign (w j) * δ j) • V j = 0`, where `w = a - V *ᵥ u`. -/
theorem isBestUniformApprox_iff_remez_sum [Nonempty m] (V : Matrix m k ℝ) (a : m → ℝ)
    (u : k → ℝ) :
    IsBestUniformApprox V a u ↔
      ∃ δ : activeIndices V a u → ℝ, (∀ j, 0 ≤ δ j) ∧ (∃ j, δ j ≠ 0) ∧
        ∑ j : activeIndices V a u, (Real.sign (a j.val - (V *ᵥ u) j.val) * δ j) • V j.val = 0 := by
  classical
  set w : m → ℝ := a - V *ᵥ u
  set J : Finset m := activeIndices V a u
  have hJne : J.Nonempty := activeIndices_nonempty V a u
  constructor
  · intro hu
    by_cases hw0 : ‖w‖ = 0
    · have hw_zero : ∀ j : m, w j = 0 := fun j ↦ congrFun (norm_eq_zero.mp hw0) j
      obtain ⟨j₀, hj₀⟩ := hJne
      refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ⟨⟨j₀, hj₀⟩, one_ne_zero⟩, ?_⟩
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : a j.val - (V *ᵥ u) j.val = 0 := hw_zero j.val
      simp [h0]
    · have hwpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      let g : m → (k → ℝ) := fun j ↦ Real.sign (w j) • V j
      let S : Set (k → ℝ) := g '' (J : Set m)
      have hS_fin : S.Finite := J.finite_toSet.image g
      have hK_cpt : IsCompact (convexHull ℝ S) := hS_fin.isCompact_convexHull (𝕜 := ℝ)
      have hzero_mem : (0 : k → ℝ) ∈ convexHull ℝ S := by
        by_contra hnot
        obtain ⟨L, t, hL0, hLS⟩ :=
          geometric_hahn_banach_point_closed (convex_convexHull ℝ S) hK_cpt.isClosed hnot
        let d : k → ℝ := fun c ↦ L (Pi.single c 1)
        have hL_eq : ∀ x : k → ℝ, L x = ∑ c : k, x c * d c := by
          intro x
          have hx : x = ∑ c : k, x c • Pi.single c (1 : ℝ) := by
            ext c'
            simp [Pi.single_apply]
          conv_lhs => rw [hx]
          simp [map_sum, map_smul, smul_eq_mul, d]
        have hagree : ∀ j ∈ J, 0 < Real.sign (w j) * (V *ᵥ d) j := by
          intro j hj
          have hmem : g j ∈ convexHull ℝ S := subset_convexHull ℝ S ⟨j, hj, rfl⟩
          have hpos_L : 0 < L (g j) := lt_trans (by simpa using hL0) (hLS _ hmem)
          have hcalc : L (g j) = Real.sign (w j) * (V *ᵥ d) j := by
            rw [hL_eq]
            simp only [g, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
          rwa [← hcalc]
        obtain ⟨ε, _, hlt⟩ := norm_sub_mulVec_lt_of_sign_agree hwpos hagree
        exact not_lt_of_ge (hu (u + ε • d)) hlt
      have hS_eq : S = ↑(J.image g) := by simp [S]
      rw [hS_eq, Finset.convexHull_eq] at hzero_mem
      obtain ⟨wt, hwt_nonneg, hwt_sum, hwt_comb⟩ := hzero_mem
      have hexists_pre : ∀ x ∈ J.image g, ∃ j ∈ J, g j = x := fun x hx ↦
        Finset.mem_image.mp hx
      choose pre hpre_mem hpre_eq using hexists_pre
      let δ : J → ℝ := fun j ↦
        ∑ x ∈ (J.image g).attach, if pre x.val x.property = j.val then wt x.val else 0
      refine ⟨δ, fun j ↦ Finset.sum_nonneg fun x _ ↦ ?_, ?_, ?_⟩
      · split_ifs
        · exact hwt_nonneg x.val x.property
        · exact le_rfl
      · have hsum_δ : ∑ j : J, δ j = 1 := by
          calc ∑ j : J, δ j
              = ∑ x ∈ (J.image g).attach, ∑ j : J,
                  if pre x.val x.property = j.val then wt x.val else 0 := Finset.sum_comm
            _ = ∑ x ∈ (J.image g).attach, wt x.val := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                have hmem : (⟨pre x.val x.property, hpre_mem x.val x.property⟩ : J) ∈ Finset.univ :=
                  Finset.mem_univ _
                rw [Finset.sum_eq_single ⟨pre x.val x.property, hpre_mem x.val x.property⟩]
                · simp
                · intro b _ hb
                  have hne : pre x.val x.property ≠ b.val := fun h ↦ hb (Subtype.ext h.symm)
                  simp [hne]
                · intro h; exact (h hmem).elim
            _ = ∑ x ∈ J.image g, wt x := Finset.sum_attach _ wt
            _ = 1 := hwt_sum
        by_contra hall
        push Not at hall
        have h0 : ∑ j : J, δ j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j
        linarith
      · calc ∑ j : J, (Real.sign (a j.val - (V *ᵥ u) j.val) * δ j) • V j.val
            = ∑ j : J, δ j • g j.val := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mul_comm, mul_smul]
              rfl
          _ = ∑ j : J, ∑ x ∈ (J.image g).attach,
                (if pre x.val x.property = j.val then wt x.val else 0) • g j.val := by
              refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_smul]
          _ = ∑ x ∈ (J.image g).attach, ∑ j : J,
                (if pre x.val x.property = j.val then wt x.val else 0) • g j.val := Finset.sum_comm
          _ = ∑ x ∈ (J.image g).attach, wt x.val • x.val := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_eq_single ⟨pre x.val x.property, hpre_mem x.val x.property⟩]
              · simp [hpre_eq x.val x.property]
              · intro b _ hb
                have hne : pre x.val x.property ≠ b.val := fun h ↦ hb (Subtype.ext h.symm)
                simp [hne]
              · intro h; exact (h (Finset.mem_univ _)).elim
          _ = ∑ x ∈ J.image g, wt x • x := Finset.sum_attach _ (fun x ↦ wt x • x)
          _ = 0 := by simpa [Finset.centerMass, hwt_sum] using hwt_comb
  · rintro ⟨δ, hδ_nonneg, ⟨j₀, hj₀_ne⟩, hsum⟩ v
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; exact norm_nonneg _
    · have hSpos : 0 < ∑ j : J, δ j := by
        have hj₀_pos : 0 < δ j₀ := lt_of_le_of_ne (hδ_nonneg j₀) (Ne.symm hj₀_ne)
        exact lt_of_lt_of_le hj₀_pos
          (Finset.single_le_sum (fun j _ ↦ hδ_nonneg j) (Finset.mem_univ j₀))
      set d : k → ℝ := v - u
      have horth : ∑ j : J, δ j * Real.sign (w j.val) * (V *ᵥ d) j.val = 0 := by
        have hdot : (∑ j : J, (Real.sign (w j.val) * δ j) • V j.val) ⬝ᵥ d = 0 := by
          have hsum' : ∑ j : J, (Real.sign (w j.val) * δ j) • V j.val = 0 := hsum
          rw [hsum', zero_dotProduct]
        rw [← hdot]
        simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
          Matrix.mulVec, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      have hsign_mul : ∀ x : ℝ, Real.sign x * x = |x| := fun x ↦ by
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
        · simp
        · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring
      have hbound : (∑ j : J, δ j) * ‖w‖ ≤ (∑ j : J, δ j) * ‖a - V *ᵥ v‖ := by
        calc (∑ j : J, δ j) * ‖w‖
            = ∑ j : J, δ j * ‖w‖ := Finset.sum_mul _ _ _
          _ = ∑ j : J, δ j * (Real.sign (w j.val) * w j.val) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hact : |w j.val| = ‖w‖ := mem_activeIndices_iff.mp j.property
              rw [hsign_mul, hact]
          _ = ∑ j : J, δ j * Real.sign (w j.val) * (w j.val - (V *ᵥ d) j.val) := by
              have : ∑ j : J, δ j * Real.sign (w j.val) * (w j.val - (V *ᵥ d) j.val) =
                  (∑ j : J, δ j * (Real.sign (w j.val) * w j.val)) -
                  (∑ j : J, δ j * Real.sign (w j.val) * (V *ᵥ d) j.val) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
              rw [this, horth, sub_zero]
          _ ≤ ∑ j : J, δ j * |(a - V *ᵥ v) j.val| := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hres : w j.val - (V *ᵥ d) j.val = (a - V *ᵥ v) j.val := by
                simp only [w, d, Pi.sub_apply, Matrix.mulVec_sub]
                ring
              rw [hres, mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (hδ_nonneg j)
              calc Real.sign (w j.val) * (a - V *ᵥ v) j.val
                  ≤ |Real.sign (w j.val) * (a - V *ᵥ v) j.val| := le_abs_self _
                _ = |Real.sign (w j.val)| * |(a - V *ᵥ v) j.val| := abs_mul _ _
                _ ≤ 1 * |(a - V *ᵥ v) j.val| := by
                    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                    rcases lt_trichotomy (w j.val) 0 with h | h | h
                    · simp [Real.sign_of_neg h]
                    · rw [h]; simp
                    · simp [Real.sign_of_pos h]
                _ = |(a - V *ᵥ v) j.val| := one_mul _
          _ ≤ ∑ j : J, δ j * ‖a - V *ᵥ v‖ := by
              refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hδ_nonneg j)
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (a - V *ᵥ v) j.val
          _ = (∑ j : J, δ j) * ‖a - V *ᵥ v‖ := (Finset.sum_mul _ _ _).symm
      exact le_of_mul_le_mul_left hbound hSpos

/-- **Remez–Kolmogorov optimality criterion** (matrix form): `u` minimizes `‖a - V *ᵥ u‖` if and
only if there is a nonzero nonnegative vector `δ : J → ℝ` on `J = activeIndices V a u` such that
`(V(J))ᵀ *ᵥ (diagonal (sign ∘ w(J)) *ᵥ δ) = 0`. -/
theorem isBestUniformApprox_iff_remez [Nonempty m] [DecidableEq m] (V : Matrix m k ℝ)
    (a : m → ℝ) (u : k → ℝ) :
    IsBestUniformApprox V a u ↔
      ∃ δ : activeIndices V a u → ℝ, (∀ j, 0 ≤ δ j) ∧ (∃ j, δ j ≠ 0) ∧
        (V.submatrix (Subtype.val : activeIndices V a u → m) id)ᵀ *ᵥ
          (Matrix.diagonal (fun j : activeIndices V a u ↦
            Real.sign (a j.val - (V *ᵥ u) j.val)) *ᵥ δ) = 0 := by
  rw [isBestUniformApprox_iff_remez_sum]
  refine exists_congr fun δ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hEq :
      (V.submatrix (Subtype.val : activeIndices V a u → m) id)ᵀ *ᵥ
        (Matrix.diagonal (fun j : activeIndices V a u ↦
          Real.sign (a j.val - (V *ᵥ u) j.val)) *ᵥ δ) =
      ∑ j : activeIndices V a u, (Real.sign (a j.val - (V *ᵥ u) j.val) * δ j) • V j.val := by
    ext c
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hEq]

/-! ### Characteristic Sets -/

/-- The minimal $\ell_\infty$ residual error restricted to a subset `J' : Finset m` of rows. -/
noncomputable def subUniformApproxError {m : Type*} (V : Matrix m k ℝ) (a : m → ℝ)
    (J' : Finset m) : ℝ :=
  uniformApproxError (V.submatrix (Subtype.val : J' → m) id) (fun j : J' ↦ a j.val)

theorem subUniformApproxError_def {m : Type*} (V : Matrix m k ℝ) (a : m → ℝ) (J' : Finset m) :
    subUniformApproxError V a J' =
      uniformApproxError (V.submatrix (Subtype.val : J' → m) id) (fun j : J' ↦ a j.val) := by
  rfl

theorem subUniformApproxError_mono {m : Type*} (V : Matrix m k ℝ) (a : m → ℝ) {J₁ J₂ : Finset m}
    (hsub : J₁ ⊆ J₂) :
    subUniformApproxError V a J₁ ≤ subUniformApproxError V a J₂ := by
  rw [subUniformApproxError_def, subUniformApproxError_def, le_uniformApproxError_iff]
  intro u
  refine le_trans (uniformApproxError_le _ _ u) ?_
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro ⟨j, hj⟩
  have hj₂ : j ∈ J₂ := hsub hj
  have hnorm := norm_le_pi_norm
    ((fun i : J₂ ↦ a i.val) - (V.submatrix (Subtype.val : J₂ → m) id) *ᵥ u) ⟨j, hj₂⟩
  simpa [Matrix.mulVec, dotProduct] using hnorm

theorem subUniformApproxError_univ (V : Matrix m k ℝ) (a : m → ℝ) :
    subUniformApproxError V a Finset.univ = uniformApproxError V a := by
  refine le_antisymm ?_ ?_
  · rw [le_uniformApproxError_iff]
    intro u
    rw [subUniformApproxError_def]
    refine le_trans (uniformApproxError_le _ _ u) ?_
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro ⟨j, _⟩
    simpa [Matrix.mulVec, dotProduct] using norm_le_pi_norm (a - V *ᵥ u) j
  · rw [subUniformApproxError_def, le_uniformApproxError_iff]
    intro u
    refine le_trans (uniformApproxError_le _ _ u) ?_
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro j
    let U : Finset m := Finset.univ
    have hnorm := norm_le_pi_norm
      ((fun i : U ↦ a i.val) - (V.submatrix (Subtype.val : U → m) id) *ᵥ u)
      ⟨j, Finset.mem_univ j⟩
    simpa [Matrix.mulVec, dotProduct] using hnorm

theorem subUniformApproxError_le (V : Matrix m k ℝ) (a : m → ℝ) (J' : Finset m) :
    subUniformApproxError V a J' ≤ uniformApproxError V a := by
  rw [← subUniformApproxError_univ]
  exact subUniformApproxError_mono V a (Finset.subset_univ J')

/-- A row subset `J' : Finset m` is a *characteristic set* for `(V, a)` if restricting the uniform
approximation problem to `J'` achieves the full error `uniformApproxError V a`, whereas every
strict subset `J'' ⊂ J'` has strictly smaller error. -/
def IsCharacteristicSet (V : Matrix m k ℝ) (a : m → ℝ) (J' : Finset m) : Prop :=
  subUniformApproxError V a J' = uniformApproxError V a ∧
    ∀ J'' : Finset m, J'' ⊂ J' → subUniformApproxError V a J'' < uniformApproxError V a

theorem isCharacteristicSet_def (V : Matrix m k ℝ) (a : m → ℝ) (J' : Finset m) :
    IsCharacteristicSet V a J' ↔
      subUniformApproxError V a J' = uniformApproxError V a ∧
        ∀ J'' : Finset m, J'' ⊂ J' → subUniformApproxError V a J'' < uniformApproxError V a := by
  rfl

theorem isCharacteristicSet_iff {V : Matrix m k ℝ} {a : m → ℝ} {J' : Finset m} :
    IsCharacteristicSet V a J' ↔
      subUniformApproxError V a J' = uniformApproxError V a ∧
        ∀ J'' : Finset m, J'' ⊂ J' → subUniformApproxError V a J'' < uniformApproxError V a := by
  rfl

/-- If `a` does not lie in the column space of `V : Matrix m k ℝ`, then there exists a
characteristic set of cardinality at most `Fintype.card k + 1`. -/
theorem exists_isCharacteristicSet_card_le (V : Matrix m k ℝ) (a : m → ℝ)
    (ha : a ∉ Set.range V.mulVec) :
    ∃ J' : Finset m, IsCharacteristicSet V a J' ∧ J'.card ≤ Fintype.card k + 1 := by
  classical
  have hμpos : 0 < uniformApproxError V a := uniformApproxError_pos_iff.mpr ha
  have : Nonempty m := by
    by_contra h
    have : IsEmpty m := not_nonempty_iff.mp h
    exact ha ⟨0, Subsingleton.elim _ _⟩
  set u : k → ℝ := bestUniformApprox V a
  set w : m → ℝ := a - V *ᵥ u
  set J : Finset m := activeIndices V a u
  have hu : IsBestUniformApprox V a u := isBestUniformApprox_bestUniformApprox V a
  have hnorm_w : ‖w‖ = uniformApproxError V a := norm_sub_mulVec_bestUniformApprox V a
  obtain ⟨δ, hδ_nonneg, ⟨j₀, hj₀_ne⟩, hδ_sum⟩ := (isBestUniformApprox_iff_remez_sum V a u).mp hu
  have hSpos : 0 < ∑ j : J, δ j := by
    have hj₀_pos : 0 < δ j₀ := lt_of_le_of_ne (hδ_nonneg j₀) (Ne.symm hj₀_ne)
    exact lt_of_lt_of_le hj₀_pos
      (Finset.single_le_sum (fun j _ ↦ hδ_nonneg j) (Finset.mem_univ j₀))
  let g : m → (k → ℝ) := fun j ↦ Real.sign (w j) • V j
  have hzero_hull : (0 : k → ℝ) ∈ convexHull ℝ (g '' (J : Set m)) := by
    rw [← Finset.coe_image, Finset.convexHull_eq]
    let wt : (k → ℝ) → ℝ := fun x ↦ (∑ j : J, if g j.val = x then δ j else 0) / (∑ j : J, δ j)
    refine ⟨wt, fun x _ ↦ div_nonneg (Finset.sum_nonneg fun j _ ↦ by
      split_ifs
      · exact hδ_nonneg j
      · exact le_rfl) hSpos.le, ?_, ?_⟩
    · simp only [wt, ← Finset.sum_div]
      have htot : ∑ x ∈ J.image g, ∑ j : J, (if g j.val = x then δ j else 0) = ∑ j : J, δ j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single (g j.val)]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro h; exact (h (Finset.mem_image_of_mem g j.property)).elim
      rw [htot, div_self hSpos.ne']
    · have hsum1 : ∑ x ∈ J.image g, wt x = 1 := by
        simp only [wt, ← Finset.sum_div]
        have htot : ∑ x ∈ J.image g, ∑ j : J, (if g j.val = x then δ j else 0) = ∑ j : J, δ j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_eq_single (g j.val)]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · intro h; exact (h (Finset.mem_image_of_mem g j.property)).elim
        rw [htot, div_self hSpos.ne']
      rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
      calc ∑ x ∈ J.image g, wt x • x
          = (∑ j : J, δ j)⁻¹ • ∑ x ∈ J.image g,
              (∑ j : J, if g j.val = x then δ j else 0) • x := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by simp [wt, div_eq_inv_mul, mul_smul]
        _ = (∑ j : J, δ j)⁻¹ • ∑ j : J, δ j • g j.val := by
            congr 1
            calc ∑ x ∈ J.image g, (∑ j : J, if g j.val = x then δ j else 0) • x
                = ∑ x ∈ J.image g, ∑ j : J, (if g j.val = x then δ j else 0) • x := by
                  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_smul
              _ = ∑ j : J, ∑ x ∈ J.image g, (if g j.val = x then δ j else 0) • x := Finset.sum_comm
              _ = ∑ j : J, δ j • g j.val := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [Finset.sum_eq_single (g j.val)]
                  · simp
                  · intro b _ hb; simp [Ne.symm hb]
                  · intro h; exact (h (Finset.mem_image_of_mem g j.property)).elim
        _ = (∑ j : J, δ j)⁻¹ • 0 := by
            congr 1
            rw [← hδ_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by simp [g, w, mul_comm, mul_smul]
        _ = 0 := smul_zero _
  obtain ⟨ι, _, z, α, hz_sub, hz_aff, hα_pos, hα_sum, hα_comb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hzero_hull
  have hcard_ι : Fintype.card ι ≤ Fintype.card k + 1 := by
    have h1 := AffineIndependent.card_le_finrank_succ hz_aff
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ (k → ℝ) :=
      Submodule.finrank_le _
    rw [Module.finrank_pi] at h2
    omega
  have hpre : ∀ i : ι, ∃ j ∈ J, g j = z i := fun i ↦ hz_sub (Set.mem_range_self i)
  choose idx hidx_mem hidx_eq using hpre
  let J₀ : Finset m := Finset.univ.image idx
  have hJ₀_sub : J₀ ⊆ J := Finset.image_subset_iff.mpr fun i _ ↦ hidx_mem i
  have hJ₀_card : J₀.card ≤ Fintype.card k + 1 :=
    le_trans Finset.card_image_le (by simpa using hcard_ι)
  have hJ₀_ne : J₀.Nonempty := by
    have : Nonempty ι := by
      by_contra h
      have : IsEmpty ι := not_nonempty_iff.mp h
      simp at hα_sum
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact ⟨idx i₀, Finset.mem_image_of_mem idx (Finset.mem_univ i₀)⟩
  have : Nonempty J₀ := hJ₀_ne.to_subtype
  have hJ₀_err : subUniformApproxError V a J₀ = uniformApproxError V a := by
    refine le_antisymm (subUniformApproxError_le V a J₀) ?_
    set V₀ : Matrix J₀ k ℝ := V.submatrix Subtype.val id
    set a₀ : J₀ → ℝ := fun j ↦ a j.val
    have hnorm₀ : ‖a₀ - V₀ *ᵥ u‖ = uniformApproxError V a := by
      have hres_eq : ∀ j : J₀, |(a₀ - V₀ *ᵥ u) j| = uniformApproxError V a := by
        intro j
        have hj : j.val ∈ J := hJ₀_sub j.property
        have hact : |a j.val - (V *ᵥ u) j.val| = uniformApproxError V a := by
          rw [mem_activeIndices_iff.mp hj, ← hnorm_w]
        simpa [a₀, V₀, Matrix.mulVec, dotProduct] using hact
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg hμpos.le]
        intro j
        rw [Real.norm_eq_abs, hres_eq j]
      · obtain ⟨j₁⟩ := ‹Nonempty J₀›
        calc uniformApproxError V a = |(a₀ - V₀ *ᵥ u) j₁| := (hres_eq j₁).symm
          _ = ‖(a₀ - V₀ *ᵥ u) j₁‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖a₀ - V₀ *ᵥ u‖ := norm_le_pi_norm _ j₁
    have hact₀ : activeIndices V₀ a₀ u = Finset.univ := by
      ext j
      simp only [mem_activeIndices_iff, Finset.mem_univ, iff_true, hnorm₀]
      have hj : j.val ∈ J := hJ₀_sub j.property
      have hact : |a j.val - (V *ᵥ u) j.val| = uniformApproxError V a := by
        rw [mem_activeIndices_iff.mp hj, ← hnorm_w]
      simpa [a₀, V₀, Matrix.mulVec, dotProduct] using hact
    have hu₀ : IsBestUniformApprox V₀ a₀ u := by
      rw [isBestUniformApprox_iff_remez_sum]
      let δ₀ : activeIndices V₀ a₀ u → ℝ := fun j ↦
        ∑ i : ι, if idx i = j.val.val then α i else 0
      refine ⟨δ₀, fun j ↦ Finset.sum_nonneg fun i _ ↦ by
        split_ifs
        · exact (hα_pos i).le
        · exact le_rfl, ?_, ?_⟩
      · have hsum_δ₀ : ∑ j : activeIndices V₀ a₀ u, δ₀ j = 1 := by
          calc ∑ j : activeIndices V₀ a₀ u, δ₀ j
              = ∑ i : ι, ∑ j : activeIndices V₀ a₀ u,
                  if idx i = j.val.val then α i else 0 := Finset.sum_comm
            _ = ∑ i : ι, α i := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                let j₁ : J₀ := ⟨idx i, Finset.mem_image_of_mem idx (Finset.mem_univ i)⟩
                let j₁' : activeIndices V₀ a₀ u := ⟨j₁, by rw [hact₀]; exact Finset.mem_univ j₁⟩
                rw [Finset.sum_eq_single j₁']
                · simp [j₁', j₁]
                · intro b _ hb
                  have hne : idx i ≠ b.val.val := fun h ↦ hb (Subtype.ext (Subtype.ext h.symm))
                  simp [hne]
                · intro h; exact (h (Finset.mem_univ j₁')).elim
            _ = 1 := hα_sum
        by_contra hall
        push Not at hall
        have h0 : ∑ j : activeIndices V₀ a₀ u, δ₀ j = 0 := Finset.sum_eq_zero fun j _ ↦ hall j
        linarith
      · calc ∑ j : activeIndices V₀ a₀ u,
              (Real.sign (a₀ j.val - (V₀ *ᵥ u) j.val) * δ₀ j) • V₀ j.val
            = ∑ j : activeIndices V₀ a₀ u, δ₀ j • g j.val.val := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hres : a₀ j.val - (V₀ *ᵥ u) j.val = w j.val.val := by
                simp [a₀, V₀, w, Matrix.mulVec, dotProduct]
              have hrow : V₀ j.val = V j.val.val := rfl
              rw [hres, hrow]
              simp [g, mul_comm, mul_smul]
          _ = ∑ j : activeIndices V₀ a₀ u, ∑ i : ι,
                (if idx i = j.val.val then α i else 0) • g j.val.val := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul
          _ = ∑ i : ι, ∑ j : activeIndices V₀ a₀ u,
                (if idx i = j.val.val then α i else 0) • g j.val.val := Finset.sum_comm
          _ = ∑ i : ι, α i • z i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              let j₁ : J₀ := ⟨idx i, Finset.mem_image_of_mem idx (Finset.mem_univ i)⟩
              let j₁' : activeIndices V₀ a₀ u := ⟨j₁, by rw [hact₀]; exact Finset.mem_univ j₁⟩
              rw [Finset.sum_eq_single j₁']
              · simp [j₁', j₁, hidx_eq i]
              · intro b _ hb
                have hne : idx i ≠ b.val.val := fun h ↦ hb (Subtype.ext (Subtype.ext h.symm))
                simp [hne]
              · intro h; exact (h (Finset.mem_univ j₁')).elim
          _ = 0 := hα_comb
    rw [subUniformApproxError_def, ← isBestUniformApprox_iff_norm_eq.mp hu₀, hnorm₀]
  let P : ℕ → Prop := fun c ↦ ∃ J' : Finset m, J' ⊆ J₀ ∧ J'.card = c ∧
    subUniformApproxError V a J' = uniformApproxError V a
  have hPex : ∃ c, P c := ⟨J₀.card, J₀, Finset.Subset.refl _, rfl, hJ₀_err⟩
  let cmin : ℕ := Nat.find hPex
  obtain ⟨J', hJ'sub, hJ'card, hJ'err⟩ := Nat.find_spec hPex
  refine ⟨J', ⟨hJ'err, fun J'' hJ''ss ↦ ?_⟩, ?_⟩
  · have hle := subUniformApproxError_le V a J''
    refine lt_of_le_of_ne hle fun hEq ↦ ?_
    have hlt_card : J''.card < Nat.find hPex := by
      rw [← hJ'card]
      exact Finset.card_lt_card hJ''ss
    exact Nat.find_min hPex hlt_card ⟨J'', hJ''ss.subset.trans hJ'sub, rfl, hEq⟩
  · exact le_trans (Finset.card_le_card hJ'sub) hJ₀_card

/-- If `V : Matrix m k ℝ` is Chebyshev and `a ∉ Set.range V.mulVec`, then every characteristic set
for `(V, a)` has cardinality at least `Fintype.card k + 1`. -/
theorem IsChebyshev.card_ge_of_isCharacteristicSet [DecidableEq k] {V : Matrix m k ℝ}
    (hV : V.IsChebyshev) {a : m → ℝ} (ha : a ∉ Set.range V.mulVec) {J' : Finset m}
    (hJ' : IsCharacteristicSet V a J') :
    Fintype.card k + 1 ≤ J'.card := by
  by_contra hlt
  have hle : J'.card ≤ Fintype.card k := by omega
  obtain ⟨u, hu⟩ := hV.exists_mulVec_eq_on J' hle (fun j : J' ↦ a j.val)
  have hzero : subUniformApproxError V a J' = 0 := by
    refine le_antisymm ?_ (uniformApproxError_nonneg _ _)
    rw [subUniformApproxError_def]
    refine le_trans (uniformApproxError_le _ _ u) ?_
    have hres : (fun j : J' ↦ a j.val) - (V.submatrix Subtype.val id) *ᵥ u = 0 := by
      ext j
      simpa [Matrix.mulVec, dotProduct, sub_eq_zero] using (hu j).symm
    simp [hres]
  have hpos : 0 < uniformApproxError V a := uniformApproxError_pos_iff.mpr ha
  linarith [hJ'.1]

/-- For a Chebyshev matrix `V` and `a ∉ Set.range V.mulVec`, there exists a characteristic set of
cardinality exactly `Fintype.card k + 1`. -/
theorem IsChebyshev.exists_isCharacteristicSet_card_eq [DecidableEq k] {V : Matrix m k ℝ}
    (hV : V.IsChebyshev) {a : m → ℝ} (ha : a ∉ Set.range V.mulVec) :
    ∃ J' : Finset m, IsCharacteristicSet V a J' ∧ J'.card = Fintype.card k + 1 := by
  obtain ⟨J', hJ', hle⟩ := exists_isCharacteristicSet_card_le V a ha
  exact ⟨J', hJ', le_antisymm hle (hV.card_ge_of_isCharacteristicSet ha hJ')⟩

/-! ### Non-Degenerate Sanity Witnesses -/

/-- A concrete `3 × 2` real Chebyshev matrix witnessing `Matrix.IsChebyshev`. -/
theorem exists_isChebyshev_fin_three_two :
    ∃ V : Matrix (Fin 3) (Fin 2) ℝ, V.IsChebyshev := by
  refine ⟨Matrix.of fun i j ↦ if j = 0 then 1 else (i : ℝ), ?_⟩
  rw [isChebyshev_fin_iff]
  refine ⟨by decide, fun s ↦ ?_⟩
  have hlt : (s 0 : ℕ) < (s 1 : ℕ) := s.strictMono (by decide : (0 : Fin 2) < 1)
  have hdet : ((Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
      if j = 0 then (1 : ℝ) else (i : ℝ)).submatrix s id).det = (s 1 : ℝ) - (s 0 : ℝ) := by
    rw [Matrix.det_fin_two]
    simp
  rw [hdet]
  have hreal : ((s 0 : ℕ) : ℝ) < ((s 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
  linarith

/-- A concrete `3 × 2` matrix with two equal rows fails `Matrix.IsChebyshev`. -/
theorem exists_not_isChebyshev_fin_three_two :
    ∃ V : Matrix (Fin 3) (Fin 2) ℝ, ¬ V.IsChebyshev := by
  refine ⟨Matrix.of fun _ _ ↦ (1 : ℝ), fun hV ↦ ?_⟩
  have hdet := hV.2 (Fin.castLEEmb (by decide : 2 ≤ 3))
  rw [Matrix.det_fin_two] at hdet
  simp at hdet

end UniformApprox

end Matrix
