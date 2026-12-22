module

public import PaperLib.Probability.SpikedSampleCovariance.PopulationCovariance
public import Mathlib.Topology.MetricSpace.Cover
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

import TauCeti.Analysis.InnerProductSpace.BilinearNet

/-!
# Symmetric Quadratic-Form Sphere Nets and Borel-Measurable Top Unit Eigenvectors

This module develops two general-purpose matrix-analysis primitives needed for non-asymptotic
spectral and covariance estimation:

1. **Symmetric quadratic-form sphere net**: for a real Hermitian matrix `A`, the Euclidean operator
   norm `‖A‖` is attained by `|⟪v, A.toEuclideanLin v⟫_ℝ|` at a unit eigenvector `v`
   (`Matrix.IsHermitian.exists_norm_eq_one_abs_inner_toEuclideanLin_eq`), so a single $\eta$-net
   `N` (`η < 1 / 2`) of the unit sphere suffices to discretize `‖A‖` via quadratic forms
   (`Matrix.IsHermitian.l2_opNorm_le_of_isCover_sphere`).
2. **Borel-measurable canonical top unit eigenvector**: deterministic coordinate-by-coordinate
   dyadic bisection of `[-1, 1]^d` intersecting the top eigenspace of the symmetrization
   `(1 / 2 : ℝ) • (A + Aᵀ)` defines `Matrix.topUnitEigenvector d hd A` (`1 ≤ d`) with unit norm
   (`Matrix.norm_topUnitEigenvector`), exact top-eigenvector equation when `A.IsHermitian`
   (`Matrix.IsHermitian.mulVec_topUnitEigenvector`), and Borel measurability
   (`Matrix.measurable_topUnitEigenvector`), plus a concrete `Fin 2` witness.

## Main declarations

- `Matrix.IsHermitian.exists_norm_eq_one_abs_inner_toEuclideanLin_eq`,
  `Matrix.IsHermitian.l2_opNorm_le_of_isCover_sphere`.
- `Matrix.topUnitEigenvector`, `Matrix.norm_topUnitEigenvector`,
  `Matrix.IsHermitian.mulVec_topUnitEigenvector`, `Matrix.measurable_topUnitEigenvector`.
- `Matrix.exists_isCover_sphere_l2_opNorm_topUnitEigenvector_fin_two`.

## References

* Abhinav Chakraborty, Subha Maity, *The Statistical Cost of Adaptation in Multi-Source Transfer
  Learning*, arXiv:2605.09471 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set
open scoped InnerProductSpace Matrix NNReal Topology

namespace Matrix

/-! ### 1. Symmetric Quadratic-Form Sphere Net -/

section SymmetricSphereNet

open scoped Matrix.Norms.L2Operator

/-- A real Hermitian matrix on a nonempty finite index type attains its Euclidean operator norm
`‖A‖` as `|⟪v, A.toEuclideanLin v⟫_ℝ|` on a unit eigenvector `v`. -/
theorem IsHermitian.exists_norm_eq_one_abs_inner_toEuclideanLin_eq {p : Type*}
    [Fintype p] [DecidableEq p] [Nonempty p] {A : Matrix p p ℝ} (hA : A.IsHermitian) :
    ∃ v : EuclideanSpace ℝ p, ‖v‖ = 1 ∧ |⟪v, A.toEuclideanLin v⟫_ℝ| = ‖A‖ := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ‖hA.eigenvalues j‖₊)
  have hnorm_eig : ‖hA.eigenvalues‖ = |hA.eigenvalues i| := by
    rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hi]; simp [Real.norm_eq_abs]
  let v : EuclideanSpace ℝ p := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  have hv_eig : A.toEuclideanLin v = hA.eigenvalues i • v := by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_smul, v] using hA.mulVec_eigenvectorBasis i
  refine ⟨v, hv_norm, ?_⟩
  rw [hv_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
    ← hnorm_eig, hA.l2_opNorm_eq_norm_eigenvalues]

/-- Symmetric quadratic-form $\eta$-net discretization of the Euclidean operator norm: if `A` is a
real Hermitian matrix and `N` is an $\eta$-cover ($\eta < 1 / 2$) of the unit sphere contained in
the closed unit ball on which `|⟪u, A.toEuclideanLin u⟫_ℝ| ≤ M` (`0 ≤ M`), then
`‖A‖ ≤ (1 - 2 * η)⁻¹ * M`. -/
theorem IsHermitian.l2_opNorm_le_of_isCover_sphere {p : Type*} [Fintype p] [DecidableEq p]
    {A : Matrix p p ℝ} (hA : A.IsHermitian) {η : ℝ≥0} (hη : η < (1 / 2 : ℝ≥0))
    {N : Finset (EuclideanSpace ℝ p)} {M : ℝ} (hM0 : 0 ≤ M)
    (hN : (N : Set (EuclideanSpace ℝ p)) ⊆ Metric.closedBall 0 1)
    (hcover : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ p) 1) N)
    (hM : ∀ u ∈ N, |⟪u, A.toEuclideanLin u⟫_ℝ| ≤ M) :
    ‖A‖ ≤ (1 - 2 * (η : ℝ))⁻¹ * M := by
  have hη_lt : (η : ℝ) < 1 / 2 := by exact_mod_cast hη
  have hden : 0 < 1 - 2 * (η : ℝ) := by linarith
  rcases isEmpty_or_nonempty p with _ | _
  · rw [Subsingleton.elim A 0, norm_zero]; exact mul_nonneg (inv_nonneg.mpr hden.le) hM0
  · obtain ⟨v, hv_norm, hv_eq⟩ := hA.exists_norm_eq_one_abs_inner_toEuclideanLin_eq
    obtain ⟨u, hu_mem, hvu⟩ := hcover.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hv_norm)
    let T := LinearMap.toContinuousLinearMap A.toEuclideanLin
    have hT_norm : ‖T‖ = ‖A‖ := by rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
    have herr := T.abs_real_inner_sub_le hv_norm.le (mem_closedBall_zero_iff.mp (hN hu_mem)) hvu hvu
    change |⟪v, A.toEuclideanLin v⟫_ℝ - ⟪u, A.toEuclideanLin u⟫_ℝ| ≤ 2 * (η : ℝ) * ‖T‖ at herr
    rw [hT_norm] at herr
    have htri := (abs_sub_abs_le_abs_sub _ _).trans herr; rw [hv_eq] at htri
    have hsolve : (1 - 2 * (η : ℝ)) * ‖A‖ ≤ M := by linarith [hM u (Finset.mem_coe.mp hu_mem)]
    calc ‖A‖ = (1 - 2 * (η : ℝ))⁻¹ * ((1 - 2 * (η : ℝ)) * ‖A‖) := by field_simp [hden.ne']
      _ ≤ (1 - 2 * (η : ℝ))⁻¹ * M := mul_le_mul_of_nonneg_left hsolve (inv_nonneg.mpr hden.le)

end SymmetricSphereNet

/-! ### 2. Borel-Measurable Canonical Top Unit Eigenvector -/

section MeasurableTopEigenvector

private def symMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

private lemma symMat_isHermitian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (symMat A).IsHermitian := by ext i j; simp [symMat]; ring

private lemma symMat_eq_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    symMat A = A := by
  ext i j; have hij := congrFun (congrFun hA.eq j) i
  simp only [Matrix.conjTranspose_apply, star_trivial] at hij; simp [symMat, hij]; ring

private lemma continuous_symMat (d : ℕ) :
    Continuous (symMat : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
  (continuous_id.add
    (continuous_id (X := Matrix (Fin d) (Fin d) ℝ)).matrix_transpose).const_smul (1 / 2 : ℝ)

private def eigSpace {d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ‖v‖ = 1 ∧ symMat A *ᵥ v.ofLp =
    (symMat_isHermitian A).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ • v.ofLp}

private lemma eigSpace_nonempty {d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) :
    (eigSpace hd A).Nonempty := by
  let hS := symMat_isHermitian A
  let k₀ : Fin (Fintype.card (Fin d)) := ⟨0, by rw [Fintype.card_fin]; exact hd⟩
  let i₀ : Fin d := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))) k₀
  refine ⟨hS.eigenvectorBasis i₀, hS.eigenvectorBasis.norm_eq_one i₀, ?_⟩
  simpa only [i₀, hS.eigenvalues_apply_equivOfCardEq k₀] using hS.mulVec_eigenvectorBasis i₀

private lemma isClosed_eigSpace_graph {d : ℕ} (hd : 1 ≤ d) :
    IsClosed {p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) | p.2 ∈ eigSpace hd p.1} := by
  let k₀ : Fin (Fintype.card (Fin d)) := ⟨0, by rw [Fintype.card_fin]; exact hd⟩
  have hlam : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦
      (symMat_isHermitian A).eigenvalues₀ k₀) :=
    (continuous_apply k₀).comp (Matrix.continuous_eigenvalues₀.comp
      ((continuous_symMat d).subtype_mk symMat_isHermitian))
  have hof : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      p.2.ofLp) := (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).comp continuous_snd
  have hmul : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      symMat p.1 *ᵥ p.2.ofLp) := continuous_pi fun i ↦ continuous_finsetSum Finset.univ fun j _ ↦
    (((continuous_symMat d).comp continuous_fst).matrix_elem i j).mul
      ((continuous_apply j).comp hof)
  exact (isClosed_eq continuous_snd.norm continuous_const).inter
    (isClosed_eq hmul ((hlam.comp continuous_fst).smul hof))

private lemma isClosed_eigSpace_inter_nonempty_of_isCompact {d : ℕ} (hd : 1 ≤ d)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC : IsCompact C) :
    IsClosed {A : Matrix (Fin d) (Fin d) ℝ | (eigSpace hd A ∩ C).Nonempty} := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let g : Matrix (Fin d) (Fin d) ℝ × C →
      Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ (p.1, (p.2 : EuclideanSpace ℝ (Fin d)))
  have himg : Prod.fst '' (g ⁻¹' {p | p.2 ∈ eigSpace hd p.1}) =
      {A : Matrix (Fin d) (Fin d) ℝ | (eigSpace hd A ∩ C).Nonempty} := by
    ext A; simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq, Set.Nonempty,
      Set.mem_inter_iff, Prod.exists, Subtype.exists, exists_and_right, exists_eq_right, g]
    exact ⟨fun ⟨v, hc, he⟩ ↦ ⟨v, he, hc⟩, fun ⟨v, he, hc⟩ ↦ ⟨v, hc, he⟩⟩
  rw [← himg]
  exact isClosedMap_fst_of_compactSpace _ ((isClosed_eigSpace_graph hd).preimage
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))

private def splitHalf {d : ℕ} (left : Bool) (b : Fin d → ℝ × ℝ) (j : Fin d) :
    Fin d → ℝ × ℝ :=
  Function.update b j
    (if left then ((b j).1, ((b j).1 + (b j).2) / 2) else (((b j).1 + (b j).2) / 2, (b j).2))

private def dyadicBox (d : ℕ) (hd : 1 ≤ d) : (s : ℕ) → (Fin s → Bool) → Fin d → ℝ × ℝ
  | 0, _ => fun _ ↦ (-1, 1)
  | s + 1, σ =>
    splitHalf (σ (Fin.last s)) (dyadicBox d hd s (fun i ↦ σ i.castSucc)) ⟨s % d, Nat.mod_lt s hd⟩

private def boxSet {d : ℕ} (b : Fin d → ℝ × ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ i : Fin d, v.ofLp i ∈ Set.Icc (b i).1 (b i).2}

private lemma isCompact_boxSet {d : ℕ} (b : Fin d → ℝ × ℝ) : IsCompact (boxSet b) := by
  have heq : boxSet b = WithLp.toLp 2 '' Set.pi Set.univ (fun i ↦ Set.Icc (b i).1 (b i).2) := by
    ext v; simp only [boxSet, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun h ↦ ⟨v.ofLp, h, rfl⟩, fun ⟨x, hx, hxv⟩ ↦ by subst hxv; exact hx⟩
  rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

private lemma boxSet_splitHalf_subset {d : ℕ} {left : Bool} {b : Fin d → ℝ × ℝ} {j : Fin d}
    (hb : (b j).1 ≤ (b j).2) : boxSet (splitHalf left b j) ⊆ boxSet b := fun v hv i ↦ by
  by_cases hij : i = j
  · subst hij; have hi := hv i
    cases left <;> simp only [splitHalf, Function.update_self, ↓reduceIte, Bool.false_eq_true,
      Set.mem_Icc] at hi ⊢
    · exact ⟨(by linarith : (b i).1 ≤ ((b i).1 + (b i).2) / 2).trans hi.1, hi.2⟩
    · exact ⟨hi.1, hi.2.trans (by linarith)⟩
  · simpa [splitHalf, Function.update_of_ne hij] using hv i

private lemma mem_boxSet_split_of_mem {d : ℕ} {b : Fin d → ℝ × ℝ} {j : Fin d}
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ boxSet b) :
    v ∈ boxSet (splitHalf true b j) ∨ v ∈ boxSet (splitHalf false b j) := by
  by_cases hmid : v.ofLp j ≤ ((b j).1 + (b j).2) / 2
  · left; intro i; by_cases hij : i = j
    · subst hij; simpa [splitHalf, Function.update_self] using ⟨(hv i).1, hmid⟩
    · simpa [splitHalf, Function.update_of_ne hij] using hv i
  · right; push Not at hmid; intro i; by_cases hij : i = j
    · subst hij; simpa [splitHalf, Function.update_self] using ⟨hmid.le, (hv i).2⟩
    · simpa [splitHalf, Function.update_of_ne hij] using hv i

private def chooseLeft (d : ℕ) (hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) (s : ℕ)
    (p : Fin s → Bool) : Bool :=
  let := Classical.propDecidable
  if (eigSpace hd A ∩ boxSet (splitHalf true (dyadicBox d hd s p)
      ⟨s % d, Nat.mod_lt s hd⟩)).Nonempty
  then true else false

private lemma chooseLeft_eq_true_iff {d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) (s : ℕ)
    (p : Fin s → Bool) :
    chooseLeft d hd A s p = true ↔
      (eigSpace hd A ∩ boxSet (splitHalf true (dyadicBox d hd s p)
        ⟨s % d, Nat.mod_lt s hd⟩)).Nonempty := by
  dsimp only [chooseLeft]; split_ifs with h <;> simp [h]

private def dyadicPath (d : ℕ) (hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) :
    (s : ℕ) → Fin s → Bool
  | 0 => Fin.elim0
  | s + 1 => Fin.snoc (dyadicPath d hd A s) (chooseLeft d hd A s (dyadicPath d hd A s))

private def splitCount (d : ℕ) (i : Fin d) (s : ℕ) : ℕ :=
  s / d + if (i : ℕ) < s % d then 1 else 0

private lemma splitCount_succ {d : ℕ} (hd : 1 ≤ d) (i : Fin d) (s : ℕ) :
    splitCount d i (s + 1) = splitCount d i s + if s % d = (i : ℕ) then 1 else 0 := by
  dsimp only [splitCount]
  have hde : d * (s / d) + s % d = s := Nat.div_add_mod s d
  by_cases hm : s % d + 1 < d
  · have hdiv : (s + 1) / d = s / d := by
      rw [show s + 1 = d * (s / d) + (s % d + 1) by omega, Nat.mul_add_div hd,
        Nat.div_eq_of_lt hm, add_zero]
    have hmod : (s + 1) % d = s % d + 1 := by
      rw [show s + 1 = d * (s / d) + (s % d + 1) by omega, Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt hm]
    rw [hdiv, hmod]; split_ifs <;> omega
  · have hm_eq : s % d + 1 = d := by have := Nat.mod_lt s hd; omega
    have hdiv : (s + 1) / d = s / d + 1 := by
      have hs1 : s + 1 = d * (s / d + 1) := by linarith
      rw [hs1, Nat.mul_div_right _ hd]
    have hmod : (s + 1) % d = 0 := by
      have hs1 : s + 1 = d * (s / d + 1) := by linarith
      rw [hs1, Nat.mul_mod_right]
    rw [hdiv, hmod]; have hi := i.isLt; split_ifs <;> omega

private lemma dyadicBox_bounds {d : ℕ} (hd : 1 ≤ d) :
    ∀ (s : ℕ) (σ : Fin s → Bool) (i : Fin d),
      (dyadicBox d hd s σ i).1 ≤ (dyadicBox d hd s σ i).2 ∧
      (dyadicBox d hd s σ i).2 - (dyadicBox d hd s σ i).1 =
        2 * (1 / 2 : ℝ) ^ splitCount d i s
  | 0, _, _ => by simp [dyadicBox, splitCount, Nat.zero_div]; norm_num
  | s + 1, σ, i => by
    let σ' : Fin s → Bool := fun k ↦ σ k.castSucc
    let b := dyadicBox d hd s σ'; let j : Fin d := ⟨s % d, Nat.mod_lt s hd⟩
    obtain ⟨h1, h2⟩ := dyadicBox_bounds hd s σ' i
    change (splitHalf (σ (Fin.last s)) b j i).1 ≤ (splitHalf (σ (Fin.last s)) b j i).2 ∧
      (splitHalf (σ (Fin.last s)) b j i).2 - (splitHalf (σ (Fin.last s)) b j i).1 =
        2 * (1 / 2 : ℝ) ^ splitCount d i (s + 1)
    rw [splitCount_succ hd i s]
    by_cases hij : i = j
    · subst hij; have hmod : s % d = (j : ℕ) := rfl
      cases σ (Fin.last s) <;>
        simp only [splitHalf, Function.update_self, ↓reduceIte, Bool.false_eq_true, hmod, pow_add,
          pow_one]
      · exact ⟨by linarith, by rw [show (b j).2 - ((b j).1 + (b j).2) / 2 =
          ((b j).2 - (b j).1) / 2 by ring, h2]; ring⟩
      · exact ⟨by linarith, by rw [show ((b j).1 + (b j).2) / 2 - (b j).1 =
          ((b j).2 - (b j).1) / 2 by ring, h2]; ring⟩
    · have hmod : s % d ≠ (i : ℕ) := fun h ↦ hij (Fin.ext h.symm)
      simp only [splitHalf, Function.update_of_ne hij, hmod, ↓reduceIte, add_zero]
      exact ⟨h1, h2⟩

private lemma dyadicPath_nonempty {d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) :
    ∀ s : ℕ, (eigSpace hd A ∩ boxSet (dyadicBox d hd s (dyadicPath d hd A s))).Nonempty
  | 0 => let ⟨v, hv⟩ := eigSpace_nonempty hd A
    ⟨v, hv, fun i ↦ by
      have hle := PiLp.norm_apply_le v i; rw [Real.norm_eq_abs, hv.1] at hle
      simpa [dyadicBox, boxSet, Set.mem_Icc] using abs_le.mp hle⟩
  | s + 1 => by
    obtain ⟨v, hvE, hvB⟩ := dyadicPath_nonempty hd A s
    let p := dyadicPath d hd A s; let b := dyadicBox d hd s p
    let j : Fin d := ⟨s % d, Nat.mod_lt s hd⟩
    have hcast : (fun i : Fin s ↦ dyadicPath d hd A (s + 1) i.castSucc) = p := by
      ext i; simp [dyadicPath, p]
    change (eigSpace hd A ∩ boxSet (splitHalf (dyadicPath d hd A (s + 1) (Fin.last s))
      (dyadicBox d hd s (fun i ↦ dyadicPath d hd A (s + 1) i.castSucc)) j)).Nonempty
    rw [hcast]; simp only [dyadicPath, Fin.snoc_last]
    by_cases hL : chooseLeft d hd A s p = true
    · rw [hL]; exact (chooseLeft_eq_true_iff hd A s p).mp hL
    · rw [Bool.eq_false_iff.mpr hL]
      rcases mem_boxSet_split_of_mem (j := j) hvB with hmem | hmem
      · exact ((chooseLeft_eq_true_iff hd A s p).mpr ⟨v, hvE, hmem⟩ |> hL).elim
      · exact ⟨v, hvE, hmem⟩

private lemma dyadicBox_dyadicPath_subset_of_le {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    boxSet (dyadicBox d hd s₂ (dyadicPath d hd A s₂)) ⊆
      boxSet (dyadicBox d hd s₁ (dyadicPath d hd A s₁)) := by
  induction hs with
  | refl => exact Subset.rfl
  | @step s _ ih =>
    refine Subset.trans (fun v hv ↦ ?_) ih
    have hcast : (fun i : Fin s ↦ dyadicPath d hd A (s + 1) i.castSucc) = dyadicPath d hd A s := by
      ext i; simp [dyadicPath]
    change v ∈ boxSet (splitHalf (dyadicPath d hd A (s + 1) (Fin.last s))
      (dyadicBox d hd s (fun i ↦ dyadicPath d hd A (s + 1) i.castSucc)) _) at hv
    rw [hcast] at hv
    exact boxSet_splitHalf_subset (dyadicBox_bounds hd s (dyadicPath d hd A s) _).1 hv

private lemma measurableSet_dyadicPath_eq {d : ℕ} (hd : 1 ≤ d) :
    ∀ (s : ℕ) (σ : Fin s → Bool),
      MeasurableSet {A : Matrix (Fin d) (Fin d) ℝ | dyadicPath d hd A s = σ}
  | 0, σ => by
    have : {A : Matrix (Fin d) (Fin d) ℝ | dyadicPath d hd A 0 = σ} = Set.univ := by
      ext A; simp [Subsingleton.elim (dyadicPath d hd A 0) σ]
    rw [this]; exact MeasurableSet.univ
  | s + 1, σ => by
    let σ' : Fin s → Bool := fun i ↦ σ i.castSucc; let j : Fin d := ⟨s % d, Nat.mod_lt s hd⟩
    let S := {A : Matrix (Fin d) (Fin d) ℝ |
      (eigSpace hd A ∩ boxSet (splitHalf true (dyadicBox d hd s σ') j)).Nonempty}
    have hclosed : IsClosed S :=
      isClosed_eigSpace_inter_nonempty_of_isCompact hd (isCompact_boxSet _)
    have heq : {A : Matrix (Fin d) (Fin d) ℝ | dyadicPath d hd A (s + 1) = σ} =
        {A | dyadicPath d hd A s = σ'} ∩ (if σ (Fin.last s) then S else Sᶜ) := by
      ext A; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, S]
      constructor
      · intro hA
        have hprev : dyadicPath d hd A s = σ' := by
          ext i; simpa [dyadicPath] using congrFun hA i.castSucc
        have hlast := congrFun hA (Fin.last s)
        simp only [dyadicPath, Fin.snoc_last, hprev] at hlast
        refine ⟨hprev, ?_⟩
        cases hb : σ (Fin.last s)
        · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff]
          rw [hb] at hlast; exact fun h ↦ Bool.noConfusion
            (((chooseLeft_eq_true_iff hd A s σ').mpr h).symm.trans hlast)
        · simp only [↓reduceIte]
          rw [hb] at hlast; exact (chooseLeft_eq_true_iff hd A s σ').mp hlast
      · rintro ⟨hprev, hcond⟩; ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · simp only [dyadicPath, Fin.snoc_last, hprev]
          cases hb : σ (Fin.last s)
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at hcond
            exact Bool.eq_false_iff.mpr fun h ↦ hcond ((chooseLeft_eq_true_iff hd A s σ').mp h)
          · simp only [hb, ↓reduceIte] at hcond
            exact (chooseLeft_eq_true_iff hd A s σ').mpr hcond
        · simpa [dyadicPath, σ'] using congrFun hprev k
    rw [heq]; refine (measurableSet_dyadicPath_eq hd s σ').inter ?_
    cases σ (Fin.last s)
    · exact hclosed.measurableSet.compl
    · exact hclosed.measurableSet

private def dyadicCenter {d : ℕ} (b : Fin d → ℝ × ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ ((b i).1 + (b i).2) / 2

private lemma dyadicCenter_mem_boxSet {d : ℕ} {b : Fin d → ℝ × ℝ}
    (hb : ∀ i, (b i).1 ≤ (b i).2) : dyadicCenter b ∈ boxSet b := fun i ↦ by
  have hi := hb i; simp only [dyadicCenter, Set.mem_Icc]; constructor <;> linarith

private lemma dist_le_of_mem_dyadicBox {d : ℕ} (hd : 1 ≤ d) {s : ℕ} {σ : Fin s → Bool}
    {v w : EuclideanSpace ℝ (Fin d)}
    (hv : v ∈ boxSet (dyadicBox d hd s σ)) (hw : w ∈ boxSet (dyadicBox d hd s σ)) :
    dist v w ≤ 2 * √d * (1 / 2 : ℝ) ^ (s / d) := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).mp ?_; rw [EuclideanSpace.dist_sq_eq]
  have hcoord : ∀ i : Fin d, dist (v.ofLp i) (w.ofLp i) ^ 2 ≤
      (2 * (1 / 2 : ℝ) ^ (s / d)) ^ 2 := fun i ↦ by
    obtain ⟨_, h2⟩ := dyadicBox_bounds hd s σ i
    have hdiff : |v.ofLp i - w.ofLp i| ≤ (dyadicBox d hd s σ i).2 - (dyadicBox d hd s σ i).1 :=
      abs_sub_le_iff.mpr ⟨by linarith [(hv i).2, (hw i).1], by linarith [(hw i).2, (hv i).1]⟩
    have hpow : (1 / 2 : ℝ) ^ splitCount d i s ≤ (1 / 2 : ℝ) ^ (s / d) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right (s / d) _)
    rw [Real.dist_eq]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
      (hdiff.trans (h2 ▸ mul_le_mul_of_nonneg_left hpow zero_le_two))
  calc ∑ i : Fin d, dist (v.ofLp i) (w.ofLp i) ^ 2
      ≤ ∑ _i : Fin d, (2 * (1 / 2 : ℝ) ^ (s / d)) ^ 2 := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = d * (2 * (1 / 2 : ℝ) ^ (s / d)) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = (2 * √d * (1 / 2 : ℝ) ^ (s / d)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring

private def dyadicApprox (d : ℕ) (hd : 1 ≤ d) (s : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  dyadicCenter (dyadicBox d hd s (dyadicPath d hd A s))

private lemma measurable_dyadicApprox (d : ℕ) (hd : 1 ≤ d) (s : ℕ) :
    Measurable (dyadicApprox d hd s) := by
  classical
  intro U _
  have heq : dyadicApprox d hd s ⁻¹' U =
      ⋃ σ ∈ Finset.univ.filter (fun σ : Fin s → Bool ↦ dyadicCenter (dyadicBox d hd s σ) ∈ U),
        {A : Matrix (Fin d) (Fin d) ℝ | dyadicPath d hd A s = σ} := by
    ext A; simp [dyadicApprox]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun σ _ ↦ measurableSet_dyadicPath_eq hd s σ

private lemma tendsto_inv_two_pow_div (d : ℕ) (hd : 1 ≤ d) :
    Tendsto (fun s : ℕ ↦ 2 * √d * (1 / 2 : ℝ) ^ (s / d)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun s : ℕ ↦ s / d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * d, fun _ hs ↦ (Nat.le_div_iff_mul_le hd).mpr hs⟩
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).comp hdiv).const_mul (2 * √d)

/-- Canonical Borel-measurable unit top eigenvector of `A : Matrix (Fin d) (Fin d) ℝ` (`1 ≤ d`),
selected by deterministic coordinate-by-coordinate dyadic bisection of `[-1, 1]^d` intersecting
the top eigenspace of the symmetrization `(1 / 2 : ℝ) • (A + Aᵀ)`. -/
def topUnitEigenvector (d : ℕ) (hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  limUnder atTop (fun s ↦ dyadicApprox d hd s A)

private lemma tendsto_dyadicApprox {d : ℕ} (hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) :
    Tendsto (fun s ↦ dyadicApprox d hd s A) atTop (𝓝 (topUnitEigenvector d hd A)) := by
  have hcauchy : CauchySeq (fun s ↦ dyadicApprox d hd s A) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_inv_two_pow_div d hd).eventually (gt_mem_nhds hε))
    refine ⟨N, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
    wlog hs : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [dist_comm]; exact this s₂ hs₂ s₁ hs₁ (le_of_not_ge hs)
    have hm₁ : dyadicApprox d hd s₁ A ∈ boxSet (dyadicBox d hd s₁ (dyadicPath d hd A s₁)) :=
      dyadicCenter_mem_boxSet fun i ↦ (dyadicBox_bounds hd s₁ (dyadicPath d hd A s₁) i).1
    have hm₂ : dyadicApprox d hd s₂ A ∈ boxSet (dyadicBox d hd s₁ (dyadicPath d hd A s₁)) :=
      dyadicBox_dyadicPath_subset_of_le hd A hs
        (dyadicCenter_mem_boxSet fun i ↦ (dyadicBox_bounds hd s₂ (dyadicPath d hd A s₂) i).1)
    exact (dist_le_of_mem_dyadicBox hd hm₁ hm₂).trans_lt (hN s₁ hs₁)
  rw [topUnitEigenvector]; exact hcauchy.tendsto_limUnder

private lemma topUnitEigenvector_mem_eigSpace {d : ℕ} (hd : 1 ≤ d)
    (A : Matrix (Fin d) (Fin d) ℝ) : topUnitEigenvector d hd A ∈ eigSpace hd A := by
  let v : ℕ → EuclideanSpace ℝ (Fin d) := fun s ↦ (dyadicPath_nonempty hd A s).choose
  have hv_lim : Tendsto v atTop (𝓝 (topUnitEigenvector d hd A)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (tendsto_dyadicApprox hd A) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      ((tendsto_inv_two_pow_div d hd).eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨max N₁ N₂, fun s hs ↦ ?_⟩
    have hdist : dist (v s) (dyadicApprox d hd s A) ≤ 2 * √d * (1 / 2 : ℝ) ^ (s / d) :=
      dist_le_of_mem_dyadicBox hd (dyadicPath_nonempty hd A s).choose_spec.2
        (dyadicCenter_mem_boxSet fun i ↦ (dyadicBox_bounds hd s (dyadicPath d hd A s) i).1)
    exact (dist_triangle _ (dyadicApprox d hd s A) _).trans_lt (by
      linarith [hdist, hN₂ s ((le_max_right _ _).trans hs), hN₁ s ((le_max_left _ _).trans hs)])
  exact ((isClosed_eigSpace_graph hd).preimage
    (continuous_const.prodMk continuous_id)).mem_of_tendsto
    hv_lim (Eventually.of_forall fun s ↦ (dyadicPath_nonempty hd A s).choose_spec.1)

/-- `Matrix.topUnitEigenvector d hd A` always has Euclidean norm `1`. -/
@[simp]
theorem norm_topUnitEigenvector (d : ℕ) (hd : 1 ≤ d) (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖topUnitEigenvector d hd A‖ = 1 :=
  (topUnitEigenvector_mem_eigSpace hd A).1

private lemma eigSpace_eq_of_isHermitian {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ eigSpace hd A ↔
      ‖v‖ = 1 ∧ A *ᵥ v.ofLp = hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ • v.ofLp := by
  have hsym : symMat A = A := symMat_eq_self hA
  have hsub : (⟨symMat A, symMat_isHermitian A⟩ :
      {B : Matrix (Fin d) (Fin d) ℝ // B.IsHermitian}) = ⟨A, hA⟩ := Subtype.ext hsym
  have heig : (symMat_isHermitian A).eigenvalues₀ = hA.eigenvalues₀ :=
    congrArg (fun p : {B : Matrix (Fin d)
        (Fin d) ℝ // B.IsHermitian} ↦ p.property.eigenvalues₀) hsub
  simp only [eigSpace, Set.mem_ofPred_eq, hsym]

/-- When `A : Matrix (Fin d) (Fin d) ℝ` is Hermitian, `Matrix.topUnitEigenvector d hd A` is an
eigenvector for `hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩`. -/
theorem IsHermitian.mulVec_topUnitEigenvector {d : ℕ} (hd : 1 ≤ d)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    A *ᵥ (topUnitEigenvector d hd A).ofLp =
      hA.eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; exact hd⟩ •
        (topUnitEigenvector d hd A).ofLp :=
  ((eigSpace_eq_of_isHermitian hd hA).mp (topUnitEigenvector_mem_eigSpace hd A)).2

/-- `Matrix.topUnitEigenvector d hd` is Borel-measurable on `Matrix (Fin d) (Fin d) ℝ`. -/
@[fun_prop]
theorem measurable_topUnitEigenvector (d : ℕ) (hd : 1 ≤ d) :
    Measurable (topUnitEigenvector d hd) :=
  measurable_of_tendsto_metrizable (measurable_dyadicApprox d hd)
    (tendsto_pi_nhds.mpr fun A ↦ tendsto_dyadicApprox hd A)

end MeasurableTopEigenvector

/-! ### 3. Concrete `Fin 2` Witness for Sphere Net and Top Unit Eigenvector -/

section Witness

open scoped Matrix.Norms.L2Operator

private lemma isCover_eight_sphere_fin_two :
    let s : ℝ := (Real.sqrt 2)⁻¹
    let N : Finset (EuclideanSpace ℝ (Fin 2)) :=
      [WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
       WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1],
       WithLp.toLp 2 ![s, s], WithLp.toLp 2 ![-s, -s],
       WithLp.toLp 2 ![s, -s], WithLp.toLp 2 ![-s, s]].toFinset
    (N : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 1 ∧
      Metric.IsCover (2 / 5 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) N := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by dsimp only [s]; rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let p2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let p3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  let p4 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, s]
  let p5 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-s, -s]
  let p6 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, -s]
  let p7 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-s, s]
  let N : Finset (EuclideanSpace ℝ (Fin 2)) := [p0, p1, p2, p3, p4, p5, p6, p7].toFinset
  have hnorm_eq : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ‖WithLp.toLp 2 ![a, b]‖ = 1 := fun a b hab ↦
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simpa [sq] using hab)
  refine ⟨fun p hp ↦ mem_closedBall_zero_iff.mpr (le_of_eq ?_), ?_⟩
  · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnorm_eq 1 0 (by norm_num)
    · exact hnorm_eq (-1) 0 (by norm_num)
    · exact hnorm_eq 0 1 (by norm_num)
    · exact hnorm_eq 0 (-1) (by norm_num)
    · exact hnorm_eq s s (by linarith)
    · exact hnorm_eq (-s) (-s) (by linarith)
    · exact hnorm_eq s (-s) (by linarith)
    · exact hnorm_eq (-s) s (by linarith)
  · rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro v hv
    have hv_sq : v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp hv)
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs] at this
    have hdist_sq : ∀ a b c d : ℝ, a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 →
        dist (WithLp.toLp 2 ![a, b]) (WithLp.toLp 2 ![c, d]) ^ 2 = 2 - 2 * (a * c + b * d) :=
      fun a b c d hab hcd ↦ by
        rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
        simp only [Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have hordered : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → 0 ≤ b → b ≤ a →
        dist (WithLp.toLp 2 ![a, b]) p0 ≤ (2 / 5 : ℝ) ∨
        dist (WithLp.toLp 2 ![a, b]) p4 ≤ (2 / 5 : ℝ) := fun a b hab hb hba ↦ by
      by_cases ha_cut : 92 / 100 ≤ a
      · left; rw [← sq_le_sq₀ dist_nonneg (by norm_num)]
        have := hdist_sq a b 1 0 hab (by norm_num); dsimp only [p0]; linarith
      · push Not at ha_cut; right; rw [← sq_le_sq₀ dist_nonneg (by norm_num)]
        have ha_nn : 0 ≤ a := hb.trans hba
        have ha2_ge : 1 / 2 ≤ a ^ 2 := by nlinarith [sq_nonneg (a - b)]
        have hid : (2 * a * b) ^ 2 = 1 - (2 * a ^ 2 - 1) ^ 2 := by
          have hb2 : b ^ 2 = 1 - a ^ 2 := by linarith
          calc (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
            _ = 4 * a ^ 2 * (1 - a ^ 2) := by rw [hb2]
            _ = 1 - (2 * a ^ 2 - 1) ^ 2 := by ring
        have h2a : 2 * a ^ 2 - 1 ≤ 2 * (92 / 100 : ℝ) ^ 2 - 1 := by
          nlinarith [sq_nonneg (a - 92 / 100)]
        have h2ab : 72 / 100 ≤ 2 * a * b := (sq_le_sq₀ (by norm_num) (by positivity)).mp
          (by rw [hid]; nlinarith [sq_nonneg (2 * a ^ 2 - 1)])
        have hsum_sq : (184 / 100 : ℝ) ^ 2 ≤ (2 * (a + b) * s) ^ 2 := by
          rw [show (2 * (a + b) * s) ^ 2 = 4 * (a ^ 2 + b ^ 2 + 2 * a * b) * s ^ 2 by ring,
            hab, hs2]; linarith
        have h2abs : 184 / 100 ≤ 2 * (a + b) * s :=
          (sq_le_sq₀ (by norm_num) (by positivity)).mp hsum_sq
        have := hdist_sq a b s s hab (by linarith); dsimp only [p4]
        nlinarith [show a * s + b * s = (a + b) * s by ring]
    let sx : ℝ := if 0 ≤ v.ofLp 0 then 1 else -1
    let sy : ℝ := if 0 ≤ v.ofLp 1 then 1 else -1
    have hsx2 : sx ^ 2 = 1 := by dsimp only [sx]; split_ifs <;> norm_num
    have hsy2 : sy ^ 2 = 1 := by dsimp only [sy]; split_ifs <;> norm_num
    have hx_nn : 0 ≤ sx * v.ofLp 0 := by dsimp only [sx]; split_ifs with h <;> linarith
    have hy_nn : 0 ≤ sy * v.ofLp 1 := by dsimp only [sy]; split_ifs with h <;> linarith
    have hxy_sq : (sx * v.ofLp 0) ^ 2 + (sy * v.ofLp 1) ^ 2 = 1 := by
      rw [mul_pow, mul_pow, hsx2, hsy2, one_mul, one_mul, hv_sq]
    have hv_eq : v = WithLp.toLp 2 ![v.ofLp 0, v.ofLp 1] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> rfl
    have hdist_flip : ∀ c d : ℝ, c ^ 2 + d ^ 2 = 1 →
        dist (WithLp.toLp 2 ![sx * v.ofLp 0, sy * v.ofLp 1]) (WithLp.toLp 2 ![c, d]) =
        dist v (WithLp.toLp 2 ![sx * c, sy * d]) := fun c d hcd ↦ by
      refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      have hcd' : (sx * c) ^ 2 + (sy * d) ^ 2 = 1 := by
        rw [mul_pow, mul_pow, hsx2, hsy2, one_mul, one_mul, hcd]
      conv_rhs => rw [hv_eq]
      rw [hdist_sq _ _ _ _ hxy_sq hcd, hdist_sq _ _ _ _ hv_sq hcd']
      ring_nf
    simp only [Set.mem_iUnion, mem_closedBall, exists_prop]
    have hmem_flip : ∀ p ∈ N, WithLp.toLp 2 ![sx * p.ofLp 0, sy * p.ofLp 1] ∈ N := fun p hp ↦ by
      simp only [N, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      dsimp only [sx, sy]
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        split_ifs <;> simp [p0, p1, p2, p3, p4, p5, p6, p7]
    rcases le_or_gt (sy * v.ofLp 1) (sx * v.ofLp 0) with hba | hab_lt
    · rcases hordered _ _ hxy_sq hy_nn hba with h | h
      · refine ⟨WithLp.toLp 2 ![sx * 1, sy * 0], hmem_flip p0 (by simp [N, p0]), ?_⟩
        rwa [← hdist_flip 1 0 (by norm_num)]
      · refine ⟨WithLp.toLp 2 ![sx * s, sy * s], hmem_flip p4 (by simp [N, p4]), ?_⟩
        rwa [← hdist_flip s s (by linarith)]
    · rcases hordered _ _ (by linarith) hx_nn hab_lt.le with h | h
      · have h' : dist (WithLp.toLp 2 ![sx * v.ofLp 0, sy * v.ofLp 1]) p2 ≤ (2 / 5 : ℝ) := by
          refine h.trans_eq' (sq_eq_sq₀ dist_nonneg dist_nonneg |>.mp ?_)
          rw [hdist_sq _ _ _ _ hxy_sq (by norm_num), hdist_sq _ _ _ _ (by linarith) (by norm_num)]
          ring
        refine ⟨WithLp.toLp 2 ![sx * 0, sy * 1], hmem_flip p2 (by simp [N, p2]), ?_⟩
        rwa [← hdist_flip 0 1 (by norm_num)]
      · have h' : dist (WithLp.toLp 2 ![sx * v.ofLp 0, sy * v.ofLp 1]) p4 ≤ (2 / 5 : ℝ) := by
          refine h.trans_eq' (sq_eq_sq₀ dist_nonneg dist_nonneg |>.mp ?_)
          rw [hdist_sq _ _ _ _ hxy_sq (by linarith), hdist_sq _ _ _ _ (by linarith) (by linarith)]
          ring_nf
        refine ⟨WithLp.toLp 2 ![sx * s, sy * s], hmem_flip p4 (by simp [N, p4]), ?_⟩
        rwa [← hdist_flip s s (by linarith)]

/-- Concrete `Fin 2` witness on `A = [[2, 1], [1, 2]]` verifying
`Matrix.IsHermitian.l2_opNorm_le_of_isCover_sphere` via an explicit 8-point `(2 / 5)`-net on the
unit circle and identifying `Matrix.topUnitEigenvector 2 _ A = (-1 / √2, -1 / √2)`. -/
theorem exists_isCover_sphere_l2_opNorm_topUnitEigenvector_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    ∃ (hA : A.IsHermitian) (N : Finset (EuclideanSpace ℝ (Fin 2))),
      (N : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 1 ∧
      Metric.IsCover (2 / 5 : ℝ≥0) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) N ∧
      (∀ u ∈ N, |⟪u, A.toEuclideanLin u⟫_ℝ| ≤ 3) ∧
      ‖A‖ ≤ (1 - 2 * ((2 / 5 : ℝ≥0) : ℝ))⁻¹ * 3 ∧
      ‖A‖ = 3 ∧
      hA.eigenvalues₀ ⟨0, by norm_num⟩ = 3 ∧
      topUnitEigenvector 2 (by norm_num) A =
        WithLp.toLp 2 (fun _ : Fin 2 ↦ -(Real.sqrt 2)⁻¹) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hA : A.IsHermitian := by ext i j; simp [A, eq_comm]
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs2 : s ^ 2 = 1 / 2 := by dsimp only [s]; rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
  let v₀ : Fin 2 → ℝ := fun _ ↦ s
  have hv₀_sq : ∑ i : Fin 2, ‖v₀ i‖ ^ 2 = 1 := by
    simp only [Fin.sum_univ_two, v₀, Real.norm_eq_abs, sq_abs]; linarith
  have hA_spiked : A = spikedCovariance 1 2 v₀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, spikedCovariance_apply, v₀, show s * s = s ^ 2 by ring, hs2] <;> norm_num
  have heig0 : hA.eigenvalues₀ ⟨0, by norm_num⟩ = 3 := by
    have h := eigenvalues₀_spikedCovariance_zero (p := Fin 2) (𝕜 := ℝ) 1 hv₀_sq zero_le_two
    have hsub : (⟨A, hA⟩ : {B : Matrix (Fin 2) (Fin 2) ℝ // B.IsHermitian}) =
        ⟨spikedCovariance 1 2 v₀, isHermitian_spikedCovariance 1 2 v₀⟩ := Subtype.ext hA_spiked
    have h' := congrArg (fun p : {B : Matrix (Fin 2) (Fin 2) ℝ // B.IsHermitian} ↦
      p.property.eigenvalues₀ ⟨0, by norm_num⟩) hsub
    exact h'.trans (h.trans (by norm_num))
  have hnormA : ‖A‖ = 3 := by
    rw [hA_spiked, l2_opNorm_spikedCovariance zero_le_one zero_le_two hv₀_sq]; norm_num
  let N : Finset (EuclideanSpace ℝ (Fin 2)) :=
    [WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
     WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1],
     WithLp.toLp 2 ![s, s], WithLp.toLp 2 ![-s, -s],
     WithLp.toLp 2 ![s, -s], WithLp.toLp 2 ![-s, s]].toFinset
  obtain ⟨hN_sub, hN_cov⟩ := isCover_eight_sphere_fin_two
  have hM : ∀ u ∈ N, |⟪u, A.toEuclideanLin u⟫_ℝ| ≤ 3 := fun u hu ↦ by
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp (hN_sub (Finset.mem_coe.mpr hu))
    have hsq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (norm_nonneg u) hu1 2
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs] at this
    have hquad : ⟪u, A.toEuclideanLin u⟫_ℝ = 2 * u.ofLp 0 ^ 2 + 2 * u.ofLp 0 * u.ofLp 1 +
        2 * u.ofLp 1 ^ 2 := by
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, A, Matrix.of_apply]
      norm_num; ring
    rw [hquad, abs_le]; constructor <;> nlinarith [sq_nonneg (u.ofLp 0 + u.ofLp 1),
      sq_nonneg (u.ofLp 0 - u.ofLp 1)]
  have hbound := hA.l2_opNorm_le_of_isCover_sphere (by norm_num : (2 / 5 : ℝ≥0) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 3) hN_sub hN_cov hM
  let uHat := topUnitEigenvector 2 (by norm_num) A
  have huHat_eig := hA.mulVec_topUnitEigenvector (by norm_num)
  rw [heig0] at huHat_eig
  have huHat_eq_coords : uHat.ofLp 0 = uHat.ofLp 1 := by
    have h0 := congrFun huHat_eig 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul] at h0; norm_num at h0; linarith
  have huHat_sq : uHat.ofLp 0 ^ 2 = 1 / 2 := by
    have h1 := congrArg (· ^ 2) (norm_topUnitEigenvector 2 (by norm_num) A)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, ← huHat_eq_coords] at h1; linarith
  have huHat_nonpos : uHat.ofLp 0 ≤ 0 := by
    let v_neg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ -s)
    have hs0 : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
    have hv_neg_eig : v_neg ∈ eigSpace (by norm_num : 1 ≤ 2) A := by
      rw [eigSpace_eq_of_isHermitian (by norm_num) hA]
      refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v_neg, hs2]; norm_num), ?_⟩
      rw [heig0]
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A, v_neg] <;> ring
    have hv_neg_left : v_neg ∈ boxSet (splitHalf true (dyadicBox 2 (by norm_num) 0
        (dyadicPath 2 (by norm_num) A 0)) ⟨0, by norm_num⟩) := fun i ↦ by
      fin_cases i
      · change -s ∈ Set.Icc ((-1 : ℝ)) ((-1 + 1) / 2); constructor <;> linarith
      · change -s ∈ Set.Icc ((-1 : ℝ)) (1 : ℝ); constructor <;> linarith
    have hpath1 : dyadicPath 2 (by norm_num) A 1 = fun _ ↦ true := by
      ext i; fin_cases i; simp only [dyadicPath]
      exact (chooseLeft_eq_true_iff (by norm_num) A 0 _).mpr ⟨v_neg, hv_neg_eig, hv_neg_left⟩
    have hmem1 : uHat ∈ boxSet (dyadicBox 2 (by norm_num) 1 (dyadicPath 2 (by norm_num) A 1)) :=
      (isCompact_boxSet _).isClosed.mem_of_tendsto (tendsto_dyadicApprox (by norm_num) A)
        (eventually_atTop.mpr ⟨1, fun k hk ↦ dyadicBox_dyadicPath_subset_of_le (by norm_num) A hk
          (dyadicCenter_mem_boxSet fun i ↦ (dyadicBox_bounds (by norm_num) k _ i).1)⟩)
    have h0 := hmem1 0; rw [hpath1] at h0
    simp only [dyadicBox, splitHalf, ↓reduceIte, Set.mem_Icc] at h0
    have hupd : (Function.update (fun _ : Fin 2 ↦ ((-1 : ℝ), (1 : ℝ))) ⟨0, by norm_num⟩
        ((-1 : ℝ), (-1 + 1) / 2)) 0 = (-1, 0) := by
      change Function.update _ (0 : Fin 2) _ 0 = _; rw [Function.update_self]; norm_num
    rw [hupd] at h0; linarith [h0.2]
  have huHat_val : uHat = WithLp.toLp 2 (fun _ : Fin 2 ↦ -s) := by
    have h0_eq : uHat.ofLp 0 = -s := by
      have hsq_eq : uHat.ofLp 0 ^ 2 = (-s) ^ 2 := by rw [huHat_sq, neg_sq, hs2]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with h | h
      · exact h
      · exfalso; linarith [inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    · exact h0_eq
    · simpa [← huHat_eq_coords] using h0_eq
  exact ⟨hA, N, hN_sub, hN_cov, hM, hbound, hnormA, heig0, huHat_val⟩

end Witness

end Matrix

end
