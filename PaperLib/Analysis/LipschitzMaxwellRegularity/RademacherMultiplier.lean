module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.InterfaceGeometry

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Rademacher $W^{1,\infty}$ Weak Derivatives, Piecewise-$C^{0,1}$ Multipliers, and Gradient Jets

This module develops the (under standard Lean axioms) weak-derivative multiplier and gradient-jet
estimates needed for
three-dimensional Lipschitz Maxwell regularity:

* **Bridge to `TauCeti.HasWeakLineDerivOn`**: on any open set $S \subseteq \mathbb{R}^3$,
  first-order multi-index weak derivatives `HasMultiIndexWeakDeriv S (unitMultiIndex i) u w`
  coincide with `TauCeti.HasWeakLineDerivOn volume ⟨S, hS⟩ u w (EuclideanSpace.single i 1)`.
* **Rademacher $W^{1,\infty}$ weak partial derivatives**: every $L$-Lipschitz real function on an
  open set $S \subseteq \mathbb{R}^3$ has weak partial derivatives `partialDerivReal i b` bounded
  pointwise on $S$ by $L$ and belonging to $L^\infty(S)$ (and to $L^2(S)$ when $S$ is bounded),
  proved via `LocallyLipschitzOn.hasWeakFDerivOn_fderiv` and `norm_fderiv_le_of_lipschitzOn`.
* **Weak Lipschitz Leibniz rule and piecewise-$C^{0,1}$ matrix multiplier bounds**: every real
  symmetric uniformly elliptic piecewise-$C^{0,1}$ matrix field on a local interface partition is
  automatically bounded piecewise-$C^{0,1}$; multiplying an $\mathbf{H}^1$ vector 1-jet by a bounded
  $L$-Lipschitz matrix field produces an $\mathbf{H}^1$ vector 1-jet bounded by
  $6 (M_0 + L) \|V\|_{H^1(S)} \le 24 (M_0 + L) \|V\|_{H^1(S)}$ on each open subdomain.
* **Gradient of scalar 2-jets**: on any open set $S \subseteq \mathbb{R}^3$, the weak gradient $Du$
  of a scalar field admitting a 2-jet $\Phi$ admits a vector 1-jet $V_g$ satisfying
  $\|V_g\|_{H^1(S)} \le 2 \|\Phi\|_{H^2(S)}$.

## Main declarations

* `MeasureTheory.hasMultiIndexWeakDeriv_unitMultiIndex_iff_hasWeakLineDerivOn`: equivalence between
  unit multi-index weak derivatives and `TauCeti.HasWeakLineDerivOn`.
* `MeasureTheory.hasMultiIndexWeakDeriv_partialDerivReal_of_lipschitzOn`,
  `MeasureTheory.exists_weakPartialDeriv_of_bounded_lipschitzOn`: Rademacher $W^{1,\infty}$ weak
  partial derivatives on open and bounded open sets.
* `MeasureTheory.hasMultiIndexWeakDeriv_mul_of_lipschitzOn`: real weak Lipschitz Leibniz rule.
* `MeasureTheory.IsLocalInterfacePartition.sub1_subset_ambientDomain`,
  `MeasureTheory.IsLocalInterfacePartition.sub2_subset_ambientDomain`,
  `MeasureTheory.IsLocalInterfacePartition.isOpen_sub1`,
  `MeasureTheory.IsLocalInterfacePartition.isOpen_sub2`,
  `MeasureTheory.IsPiecewiseLipschitzEllipticMatrix.isBoundedPiecewiseLipschitzMatrix`: elliptic
  matrix entry bounds and openness of local interface subdomains.
* `MeasureTheory.norm_realMatrixActVec3C_le_of_entry_bound`,
  `MeasureTheory.exists_hasComplexSobolevJetVecOn_realMatrixActVec3C`,
  `MeasureTheory.piecewiseLipschitzMatrix_mul_vec_h1_bound`: single-domain and two-subdomain
  piecewise-$C^{0,1}$ matrix multiplier $\mathbf{H}^1$ estimates.
* `MeasureTheory.exists_hasComplexSobolevJetVecOn_of_hasComplexSobolevJetScalarOn_two`,
  `MeasureTheory.exists_hasWeakGradScalarOn_and_vec_one_jet_of_scalar_two_jet`: vector 1-jet
  construction and $2 \|\Phi\|_{H^2(S)}$ bound for weak gradients of scalar 2-jets.
-/

@[expose] public section

namespace MeasureTheory

open Filter Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

section RademacherWeakDeriv

/-- On an open set $S \subseteq \mathbb{R}^3$, a unit multi-index weak derivative
`HasMultiIndexWeakDeriv S (unitMultiIndex i) u w` is equivalent to `TauCeti.HasWeakLineDerivOn`
along the $i$-th coordinate basis vector. -/
theorem hasMultiIndexWeakDeriv_unitMultiIndex_iff_hasWeakLineDerivOn {S : Set Euclid3}
    (hS : IsOpen S) (i : Fin 3) {u w : Euclid3 → ℝ} :
    HasMultiIndexWeakDeriv S (unitMultiIndex i) u w ↔
      TauCeti.HasWeakLineDerivOn volume ⟨S, hS⟩ u w (EuclideanSpace.single i 1) := by
  rw [hasMultiIndexWeakDeriv_iff, TauCeti.hasWeakLineDerivOn_iff_testFunction]
  have heq_int (φ : Euclid3 → ℝ) (hφ_cd : ContDiff ℝ ∞ φ) (hφ_sub : tsupport φ ⊆ S) :
      (∫ x in S, u x * multiIndexPartialDeriv (unitMultiIndex i) φ x) =
        ∫ x, lineDeriv ℝ φ x (EuclideanSpace.single i 1) • u x ∧
      (-1 : ℝ) ^ multiIndexAbs (unitMultiIndex i) * (∫ x in S, w x * φ x) =
        -∫ x, φ x • w x := by
    have hline : ∀ x, lineDeriv ℝ φ x (EuclideanSpace.single i 1) =
        multiIndexPartialDeriv (unitMultiIndex i) φ x := fun x ↦ by
      rw [multiIndexPartialDeriv_unitMultiIndex, partialDerivReal_apply]
      exact (hφ_cd.differentiable (by simp) x).lineDeriv_eq_fderiv
    have hl : (∫ x in S, u x * multiIndexPartialDeriv (unitMultiIndex i) φ x) =
        ∫ x, u x * multiIndexPartialDeriv (unitMultiIndex i) φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [multiIndexPartialDeriv_unitMultiIndex]
        have h0 : partialDerivReal i φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (hφ_sub (tsupport_partialDerivReal_subset i φ hm))
        rw [h0, mul_zero]
    have hr : (∫ x in S, w x * φ x) = ∫ x, w x * φ x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (f := φ) fun hm ↦ hx (hφ_sub hm)]
    refine ⟨?_, ?_⟩
    · rw [hl]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [hline x, smul_eq_mul, mul_comm])
    · rw [multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul, hr]
      exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [smul_eq_mul, mul_comm]))
  constructor
  · rintro ⟨hu, hw, hid⟩
    refine ⟨inferInstance, hu, hw, fun φ ↦ ?_⟩
    have ⟨hl, hr⟩ := heq_int φ φ.contDiff φ.tsupport_subset
    rw [← hl, ← hr]
    exact hid φ ⟨φ.hasCompactSupport, φ.contDiff, φ.tsupport_subset⟩
  · rintro ⟨_, hu, hw, hid⟩
    refine ⟨hu, hw, fun φ hφ ↦ ?_⟩
    have ⟨hl, hr⟩ := heq_int φ hφ.2.1 hφ.2.2
    rw [hl, hr]
    exact hid ⟨φ, hφ.2.1, hφ.1, hφ.2.2⟩

private lemma lipschitzOnWith_of_abs_sub_le {S : Set Euclid3} {b : Euclid3 → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hlip : ∀ x ∈ S, ∀ y ∈ S, |b x - b y| ≤ L * ‖x - y‖) :
    LipschitzOnWith L.toNNReal b S := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal L hL] using
    hlip x hx y hy

private lemma locallyLipschitzOn_of_lipschitzOnWith {S : Set Euclid3} (hS : IsOpen S)
    {b : Euclid3 → ℝ} {K : ℝ≥0} (hb : LipschitzOnWith K b S) : LocallyLipschitzOn S b :=
  fun _ hx ↦ ⟨K, S, nhdsWithin_le_nhds (hS.mem_nhds hx), hb⟩

/-- **Rademacher $W^{1,\infty}$ weak partial derivatives on open sets**: every $L$-Lipschitz real
function $b$ on an open set $S \subseteq \mathbb{R}^3$ ($L \ge 0$) has weak partial derivative
`partialDerivReal i b` on $S$ satisfying $|(\partial_i b)(x)| \le L$ for all $x \in S$ and
$\partial_i b \in L^\infty(S)$. -/
theorem hasMultiIndexWeakDeriv_partialDerivReal_of_lipschitzOn {S : Set Euclid3} (hS : IsOpen S)
    {b : Euclid3 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |b x - b y| ≤ L * ‖x - y‖) (i : Fin 3) :
    HasMultiIndexWeakDeriv S (unitMultiIndex i) b (partialDerivReal i b) ∧
      MemLp (partialDerivReal i b) ⊤ (volume.restrict S) ∧
      ∀ x ∈ S, |partialDerivReal i b x| ≤ L := by
  have hlip' : LipschitzOnWith L.toNNReal b S := lipschitzOnWith_of_abs_sub_le hL hlip
  have hwf : TauCeti.HasWeakFDerivOn volume ⟨S, hS⟩ b (fderiv ℝ b) :=
    (locallyLipschitzOn_of_lipschitzOnWith hS hlip').hasWeakFDerivOn_fderiv
  have hwd : HasMultiIndexWeakDeriv S (unitMultiIndex i) b (partialDerivReal i b) :=
    (hasMultiIndexWeakDeriv_unitMultiIndex_iff_hasWeakLineDerivOn hS i).mpr
      (hwf.hasWeakLineDerivOn (EuclideanSpace.single i 1))
  have hbound : ∀ x ∈ S, |partialDerivReal i b x| ≤ L := fun x hx ↦ by
    have hf_le : ‖fderiv ℝ b x‖ ≤ L := by
      simpa only [Real.coe_toNNReal L hL] using
        norm_fderiv_le_of_lipschitzOn ℝ (hS.mem_nhds hx) hlip'
    have he : ‖(EuclideanSpace.single i (1 : ℝ) : Euclid3)‖ = 1 := by
      rw [PiLp.norm_single 2 (fun _ : Fin 3 ↦ ℝ), norm_one]
    calc |partialDerivReal i b x|
      _ = ‖fderiv ℝ b x (EuclideanSpace.single i 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ b x‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Euclid3)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ L * 1 := by rw [he]; exact mul_le_mul_of_nonneg_right hf_le zero_le_one
      _ = L := mul_one L
  have hmeas : AEStronglyMeasurable (partialDerivReal i b) (volume.restrict S) :=
    (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).continuous.measurable.comp
      (measurable_fderiv ℝ b)).aestronglyMeasurable)
  have hmem : MemLp (partialDerivReal i b) ⊤ (volume.restrict S) :=
    memLp_top_of_bound hmeas L ((ae_restrict_mem hS.measurableSet).mono fun x hx ↦ by
      simpa only [Real.norm_eq_abs] using hbound x hx)
  exact ⟨hwd, hmem, hbound⟩

/-- **Rademacher $W^{1,\infty} \cap H^1$ weak partial derivatives on bounded open sets**: every
bounded $L$-Lipschitz real function $b$ on a bounded open set $S \subseteq \mathbb{R}^3$ ($L \ge 0$)
belongs to $L^\infty(S) \cap L^2(S)$ and admits weak partial derivatives $db_i \in L^\infty(S) \cap
L^2(S)$ satisfying $|db_i(x)| \le L$ almost everywhere on $S$. -/
theorem exists_weakPartialDeriv_of_bounded_lipschitzOn {S : Set Euclid3} (hS : IsOpen S)
    (hS_bdd : Bornology.IsBounded S) {b : Euclid3 → ℝ} {M₀ L : ℝ} (hL : 0 ≤ L)
    (hbdd : ∀ x ∈ S, |b x| ≤ M₀)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |b x - b y| ≤ L * ‖x - y‖) :
    MemLp b ⊤ (volume.restrict S) ∧ MemLp b 2 (volume.restrict S) ∧
      ∃ db : Fin 3 → Euclid3 → ℝ, ∀ i : Fin 3,
        HasMultiIndexWeakDeriv S (unitMultiIndex i) b (db i) ∧
        MemLp (db i) ⊤ (volume.restrict S) ∧
        MemLp (db i) 2 (volume.restrict S) ∧
        ∀ᵐ x ∂(volume.restrict S), |db i x| ≤ L := by
  have : IsFiniteMeasure (volume.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS_bdd.measure_lt_top⟩
  have hlip' : LipschitzOnWith L.toNNReal b S := lipschitzOnWith_of_abs_sub_le hL hlip
  have hb_top : MemLp b ⊤ (volume.restrict S) :=
    memLp_top_of_bound (hlip'.continuousOn.aestronglyMeasurable hS.measurableSet) M₀
      ((ae_restrict_mem hS.measurableSet).mono fun x hx ↦ by
        simpa only [Real.norm_eq_abs] using hbdd x hx)
  refine ⟨hb_top, hb_top.mono_exponent le_top, fun i ↦ partialDerivReal i b, fun i ↦ ?_⟩
  obtain ⟨hwd, htop, hpt⟩ := hasMultiIndexWeakDeriv_partialDerivReal_of_lipschitzOn hS hL hlip i
  exact ⟨hwd, htop, htop.mono_exponent le_top, (ae_restrict_mem hS.measurableSet).mono hpt⟩

/-- **Real weak Lipschitz Leibniz rule**: on any open set $S \subseteq \mathbb{R}^3$, if $u$ has
first-order weak derivative $w$ along coordinate $k$ and $b$ is $L$-Lipschitz on $S$ ($L \ge 0$),
then $b u$ has weak derivative $(\partial_k b) u + b w$ along coordinate $k$. -/
theorem hasMultiIndexWeakDeriv_mul_of_lipschitzOn {S : Set Euclid3} (hS : IsOpen S) (k : Fin 3)
    {b u w : Euclid3 → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ S, ∀ y ∈ S, |b x - b y| ≤ L * ‖x - y‖)
    (hwd : HasMultiIndexWeakDeriv S (unitMultiIndex k) u w) :
    HasMultiIndexWeakDeriv S (unitMultiIndex k) (fun x ↦ b x * u x)
      (fun x ↦ partialDerivReal k b x * u x + b x * w x) := by
  have hlip' : LipschitzOnWith L.toNNReal b S := lipschitzOnWith_of_abs_sub_le hL hlip
  have hline : TauCeti.HasWeakLineDerivOn volume ⟨S, hS⟩ u w (EuclideanSpace.single k 1) :=
    (hasMultiIndexWeakDeriv_unitMultiIndex_iff_hasWeakLineDerivOn hS k).mp hwd
  have hprod := hline.lipschitzOnWith_smul hlip'
  have hdiff_ae : ∀ᵐ x ∂(volume.restrict S), DifferentiableAt ℝ b x :=
    (ae_restrict_iff' hS.measurableSet).mpr
      ((locallyLipschitzOn_of_lipschitzOnWith hS hlip').ae_differentiableAt_of_mem hS)
  have hderiv_ae : (fun x ↦ b x • w x +
      lineDeriv ℝ b x (EuclideanSpace.single k 1) • u x) =ᵐ[volume.restrict S]
      fun x ↦ partialDerivReal k b x * u x + b x * w x :=
    hdiff_ae.mono fun x hx ↦ by
      simp only [smul_eq_mul, hx.lineDeriv_eq_fderiv, partialDerivReal_apply, add_comm]
  exact (hasMultiIndexWeakDeriv_unitMultiIndex_iff_hasWeakLineDerivOn hS k).mpr
    (hprod.congr_ae_deriv hderiv_ae)

end RademacherWeakDeriv

section MatrixMultiplierBounds

/-- Subdomain inclusion $D_1 \subseteq D$ for any `IsLocalInterfacePartition`. -/
theorem IsLocalInterfacePartition.sub1_subset_ambientDomain {P_loc : LocalInterfacePartition}
    (hP : IsLocalInterfacePartition P_loc) : P_loc.sub1 ⊆ P_loc.ambientDomain := by
  rw [hP.2.2.2.2.1]; exact inter_subset_left

/-- Subdomain inclusion $D_2 \subseteq D$ for any `IsLocalInterfacePartition`. -/
theorem IsLocalInterfacePartition.sub2_subset_ambientDomain {P_loc : LocalInterfacePartition}
    (hP : IsLocalInterfacePartition P_loc) : P_loc.sub2 ⊆ P_loc.ambientDomain := by
  rw [hP.2.2.2.2.2.1]; exact sdiff_subset

/-- Openness of the first subdomain $D_1 = D \cap U_1$ of any `IsLocalInterfacePartition`. -/
theorem IsLocalInterfacePartition.isOpen_sub1 {P_loc : LocalInterfacePartition}
    (hP : IsLocalInterfacePartition P_loc) : IsOpen P_loc.sub1 := by
  rw [hP.2.2.2.2.1]
  have hU1 : IsOpen P_loc.referenceSide := by
    rcases hP.2.2.2.2.2.2.2.1 with ⟨_, _, h11 | h20⟩
    · exact h11.isOpen
    · exact h20.isOpen
  exact hP.1.isOpen.inter hU1

/-- Openness of the second subdomain $D_2 = D \setminus \overline{U_1}$ of any
`IsLocalInterfacePartition`. -/
theorem IsLocalInterfacePartition.isOpen_sub2 {P_loc : LocalInterfacePartition}
    (hP : IsLocalInterfacePartition P_loc) : IsOpen P_loc.sub2 := by
  rw [hP.2.2.2.2.2.1]
  exact hP.1.isOpen.sdiff isClosed_closure

private lemma abs_entry_le_of_isSymm_quadForm {A : Matrix (Fin 3) (Fin 3) ℝ}
    {a_min a_max : ℝ} (ha_pos : 0 < a_min) (hA_symm : A.IsSymm)
    (hquad : ∀ ξ : Euclid3,
      a_min * ‖ξ‖ ^ 2 ≤ (∑ i : Fin 3, ∑ j : Fin 3, A i j * ξ i * ξ j) ∧
      (∑ i : Fin 3, ∑ j : Fin 3, A i j * ξ i * ξ j) ≤ a_max * ‖ξ‖ ^ 2)
    (i j : Fin 3) : |A i j| ≤ a_max := by
  have hsymm : ∀ r s : Fin 3, A r s = A s r := fun r s ↦ by
    have h := congrFun (congrFun hA_symm s) r
    simpa [Matrix.transpose_apply] using h
  by_cases hij : i = j
  · subst hij
    let e : Euclid3 := EuclideanSpace.single i 1
    have he_norm : ‖e‖ ^ 2 = 1 := by
      rw [PiLp.norm_single 2 (fun _ : Fin 3 ↦ ℝ), norm_one, one_pow]
    have he_sum : (∑ r : Fin 3, ∑ s : Fin 3, A r s * e r * e s) = A i i := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp [e]
        · intro s _ hsi; simp [e, hsi]
        · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
      · intro r _ hri
        exact Finset.sum_eq_zero fun s _ ↦ by simp [e, PiLp.single_apply, hri]
      · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
    have hq := hquad e
    simp only [he_norm, mul_one, he_sum] at hq
    exact abs_le.mpr ⟨by linarith, hq.2⟩
  · have hnorm_pm (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
        ‖(EuclideanSpace.single i (1 : ℝ) + sgn • EuclideanSpace.single j 1 :
          Euclid3)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm (r : Fin 3) :
          ‖(EuclideanSpace.single i (1 : ℝ) + sgn • EuclideanSpace.single j 1 : Euclid3) r‖ ^ 2 =
            (if r = i then 1 else 0) + (if r = j then 1 else 0) := by
        by_cases hri : r = i
        · subst hri; simp [hij]
        · by_cases hrj : r = j
          · subst hrj; simp [hri, Real.norm_eq_abs, sq_abs, hsgn]
          · simp [hri, hrj]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
    have hsum_pm (sgn : ℝ) (hsgn : sgn ^ 2 = 1) :
        (∑ r : Fin 3, ∑ s : Fin 3,
          A r s * (EuclideanSpace.single i (1 : ℝ) + sgn • EuclideanSpace.single j 1 : Euclid3) r *
            (EuclideanSpace.single i (1 : ℝ) + sgn • EuclideanSpace.single j 1 : Euclid3) s) =
          A i i + A j j + 2 * sgn * A i j := by
      let v : Euclid3 := EuclideanSpace.single i (1 : ℝ) + sgn • EuclideanSpace.single j 1
      have hv (r : Fin 3) : v r = (if r = i then 1 else 0) + (if r = j then sgn else 0) := by
        simp [v, PiLp.single_apply]
      have hlin (f : Fin 3 → ℝ) : ∑ t : Fin 3, f t * v t = f i + sgn * f j := by
        have heq : (fun t : Fin 3 ↦ f t * v t) =
            fun t ↦ (if t = i then f t else 0) + (if t = j then sgn * f t else 0) := by
          ext t; rw [hv t]
          by_cases hti : t = i <;> by_cases htj : t = j <;>
            simp [hti, htj, hij, Ne.symm hij, mul_comm]
        rw [heq, Finset.sum_add_distrib]; simp
      change (∑ r : Fin 3, ∑ s : Fin 3, A r s * v r * v s) = A i i + A j j + 2 * sgn * A i j
      simp_rw [hlin (fun s ↦ A _ s * v _), Finset.sum_add_distrib]
      have h1 : (∑ r : Fin 3, A r i * v r) = A i i + sgn * A j i := hlin (fun r ↦ A r i)
      have h2 : (∑ r : Fin 3, sgn * (A r j * v r)) = sgn * (A i j + sgn * A j j) := by
        rw [← Finset.mul_sum, hlin (fun r ↦ A r j)]
      rw [h1, h2, hsymm j i]
      calc A i i + sgn * A i j + sgn * (A i j + sgn * A j j)
        _ = A i i + sgn ^ 2 * A j j + 2 * sgn * A i j := by ring
        _ = A i i + A j j + 2 * sgn * A i j := by rw [hsgn, one_mul]
    have hqp := hquad (EuclideanSpace.single i 1 + (1 : ℝ) • EuclideanSpace.single j 1)
    have hqm := hquad (EuclideanSpace.single i 1 + (-1 : ℝ) • EuclideanSpace.single j 1)
    rw [hnorm_pm 1 (by norm_num), hsum_pm 1 (by norm_num)] at hqp
    rw [hnorm_pm (-1) (by norm_num), hsum_pm (-1) (by norm_num)] at hqm
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Elliptic-to-bounded bridge**: every real symmetric uniformly elliptic piecewise-$C^{0,1}$
matrix field on a valid `IsLocalInterfacePartition` is automatically bounded piecewise-$C^{0,1}$
on `P_loc`. -/
theorem IsPiecewiseLipschitzEllipticMatrix.isBoundedPiecewiseLipschitzMatrix
    {P_loc : LocalInterfacePartition} {B : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hB : IsPiecewiseLipschitzEllipticMatrix P_loc B) (hP : IsLocalInterfacePartition P_loc) :
    ∃ M₀ L : ℝ, IsBoundedPiecewiseLipschitzMatrix P_loc M₀ L B := by
  rcases hB with ⟨hmeas, a_min, a_max, L, ha_pos, ha_le, hL, hell, hlip⟩
  refine ⟨a_max, L, hmeas, by linarith, hL, fun i j ↦ ⟨?_, ?_, (hlip i j).1, (hlip i j).2⟩⟩
  · intro x hx
    have hxe := hell x (hP.sub1_subset_ambientDomain hx)
    exact abs_entry_le_of_isSymm_quadForm ha_pos hxe.1 hxe.2 i j
  · intro x hx
    have hxe := hell x (hP.sub2_subset_ambientDomain hx)
    exact abs_entry_le_of_isSymm_quadForm ha_pos hxe.1 hxe.2 i j

/-- Pointwise Frobenius operator bound for `realMatrixActVec3C`: if $|A_{ij}| \le K$ ($K \ge 0$),
then $\|A w\| \le 3 K \|w\|$ for all $w \in \mathbb{C}^3$. -/
theorem norm_realMatrixActVec3C_le_of_entry_bound {A : Matrix (Fin 3) (Fin 3) ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hA : ∀ i j : Fin 3, |A i j| ≤ K) (w : Vec3C) :
    ‖realMatrixActVec3C A w‖ ≤ 3 * K * ‖w‖ := by
  have hsum_sq : (∑ j : Fin 3, ‖w j‖) ^ 2 ≤ 3 * ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    nlinarith [sq_nonneg (‖w 0‖ - ‖w 1‖), sq_nonneg (‖w 0‖ - ‖w 2‖), sq_nonneg (‖w 1‖ - ‖w 2‖)]
  have hrow (i : Fin 3) : ‖realMatrixActVec3C A w i‖ ≤ K * ∑ j : Fin 3, ‖w j‖ := by
    rw [realMatrixActVec3C_apply, Finset.mul_sum]
    refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
  have hKsum_nn : 0 ≤ K * ∑ j : Fin 3, ‖w j‖ :=
    mul_nonneg hK (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  calc (∑ i : Fin 3, ‖realMatrixActVec3C A w i‖ ^ 2)
    _ ≤ ∑ _i : Fin 3, (K * ∑ j : Fin 3, ‖w j‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) hKsum_nn).mpr (hrow i)
    _ = 3 * (K ^ 2 * (∑ j : Fin 3, ‖w j‖) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]; norm_num
    _ ≤ 3 * (K ^ 2 * (3 * ‖w‖ ^ 2)) := by
        gcongr
    _ = (3 * K * ‖w‖) ^ 2 := by ring

private lemma multiIndicesLe_three_one_cases (α : multiIndicesLe 3 1) :
    α.val = 0 ∨ ∃ k : Fin 3, α.val = unitMultiIndex k := by
  by_cases hα0 : α.val = 0
  · exact Or.inl hα0
  · right
    have hsum_le : multiIndexAbs α.val ≤ 1 := mem_multiIndicesLe.mp α.property
    obtain ⟨k₀, hk₀_pos⟩ : ∃ k₀ : Fin 3, 0 < α.val k₀ := by
      by_contra hall; push Not at hall
      exact hα0 (funext fun k ↦ Nat.le_zero.mp (hall k))
    refine ⟨k₀, funext fun k ↦ ?_⟩
    by_cases hk : k = k₀
    · subst hk
      have hle1 : α.val k ≤ 1 := (Finset.single_le_sum (f := α.val) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ k)).trans hsum_le
      rw [unitMultiIndex_self]; omega
    · have h2 : α.val k₀ + α.val k ≤ multiIndexAbs α.val := by
        rw [multiIndexAbs_apply]
        exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀)
          (Finset.mem_univ k) (Ne.symm hk)
      rw [unitMultiIndex_of_ne hk]; omega

private lemma card_multiIndicesLe_three_one : (multiIndicesLe 3 1).card = 4 := by
  have heq : multiIndicesLe 3 1 =
      {0, unitMultiIndex 0, unitMultiIndex 1, unitMultiIndex 2} := by
    ext α
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hα
      rcases multiIndicesLe_three_one_cases ⟨α, hα⟩ with h0 | ⟨k, hk⟩
      · exact Or.inl h0
      · fin_cases k
        · exact Or.inr (Or.inl hk)
        · exact Or.inr (Or.inr (Or.inl hk))
        · exact Or.inr (Or.inr (Or.inr hk))
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hne0 (k : Fin 3) : (0 : Fin 3 → ℕ) ≠ unitMultiIndex k := fun h ↦ by
    have := congrFun h k; simp at this
  have hne_u {i j : Fin 3} (hij : i ≠ j) : unitMultiIndex i ≠ unitMultiIndex j := fun h ↦ by
    have := congrFun h i; simp [hij] at this
  rw [heq, Finset.card_insert_of_notMem (by simp [hne0]),
    Finset.card_insert_of_notMem (by simp [hne_u (by decide : (0 : Fin 3) ≠ 1),
      hne_u (by decide : (0 : Fin 3) ≠ 2)]),
    Finset.card_insert_of_notMem (by simp [hne_u (by decide : (1 : Fin 3) ≠ 2)]),
    Finset.card_singleton]

private lemma lpNorm_le_sobolevHmNormOn {V : Type*} [NormedAddCommGroup V] {S : Set Euclid3}
    {m : ℕ} (U : multiIndicesLe 3 m → Euclid3 → V) (α : multiIndicesLe 3 m) :
    lpNorm (U α) 2 (volume.restrict S) ≤ sobolevHmNormOn S m U := by
  rw [sobolevHmNormOn_apply]
  have hsq : lpNorm (U α) 2 (volume.restrict S) ^ 2 ≤ sobolevHmNormSqOn S m U := by
    rw [sobolevHmNormSqOn_apply]
    exact Finset.single_le_sum (f := fun β : multiIndicesLe 3 m ↦
      lpNorm (U β) 2 (volume.restrict S) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)
  calc lpNorm (U α) 2 (volume.restrict S)
    _ = Real.sqrt (lpNorm (U α) 2 (volume.restrict S) ^ 2) := (Real.sqrt_sq lpNorm_nonneg).symm
    _ ≤ Real.sqrt (sobolevHmNormSqOn S m U) := Real.sqrt_le_sqrt hsq

private lemma aestronglyMeasurable_toLp_vec3C {μ : Measure Euclid3} {f : Fin 3 → Euclid3 → ℂ}
    (hf : ∀ i : Fin 3, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x ↦ (WithLp.toLp 2 fun i : Fin 3 ↦ f i x : Vec3C)) μ := by
  have heq : (fun x ↦ (WithLp.toLp 2 fun i : Fin 3 ↦ f i x : Vec3C)) =
      fun x ↦ ∑ i : Fin 3, (f i x) • (EuclideanSpace.single i 1 : Vec3C) := by
    ext x j; rw [Fin.sum_univ_three]; fin_cases j <;> simp
  rw [heq]
  exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
    (hf i).smul_const (EuclideanSpace.single i (1 : ℂ) : Vec3C)

private lemma lpNorm_realMatrixActVec3C_le {S : Set Euclid3}
    {A : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hA_meas : ∀ i j : Fin 3, AEStronglyMeasurable (fun x ↦ A x i j) (volume.restrict S))
    (hA_bdd : ∀ᵐ x ∂(volume.restrict S), ∀ i j : Fin 3, |A x i j| ≤ K)
    {u : Euclid3 → Vec3C} (hu : MemLp u 2 (volume.restrict S)) :
    MemLp (fun x ↦ realMatrixActVec3C (A x) (u x)) 2 (volume.restrict S) ∧
      lpNorm (fun x ↦ realMatrixActVec3C (A x) (u x)) 2 (volume.restrict S) ≤
        3 * K * lpNorm u 2 (volume.restrict S) := by
  have hm : AEStronglyMeasurable (fun x ↦ realMatrixActVec3C (A x) (u x)) (volume.restrict S) :=
    aestronglyMeasurable_toLp_vec3C fun i ↦ Finset.aestronglyMeasurable_sum Finset.univ fun j _ ↦
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hA_meas i j)).mul
        ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
          hu.aestronglyMeasurable)
  have hpt : ∀ᵐ x ∂(volume.restrict S), ‖realMatrixActVec3C (A x) (u x)‖ ≤ 3 * K * ‖u x‖ :=
    hA_bdd.mono fun x hx ↦ norm_realMatrixActVec3C_le_of_entry_bound hK hx (u x)
  have hmem : MemLp (fun x ↦ realMatrixActVec3C (A x) (u x)) 2 (volume.restrict S) :=
    (hu.norm.const_mul (3 * K)).mono' hm (hpt.mono fun x hx ↦ by
      have hnn : 0 ≤ 3 * K * ‖u x‖ := mul_nonneg (by positivity) (norm_nonneg _)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using hx)
  have hle : lpNorm (fun x ↦ realMatrixActVec3C (A x) (u x)) 2 (volume.restrict S) ≤
      3 * K * lpNorm u 2 (volume.restrict S) := by
    have he := eLpNorm_mono_ae (p := 2) (μ := volume.restrict S)
      (f := fun x ↦ realMatrixActVec3C (A x) (u x)) (g := (3 * K) • u) hm
      (hpt.mono fun x hx ↦ by
        simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * K)]
        exact hx)
    have h1 : lpNorm (fun x ↦ realMatrixActVec3C (A x) (u x)) 2 (volume.restrict S) ≤
        lpNorm ((3 * K) • u) 2 (volume.restrict S) := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono (hu.const_smul (3 * K)).eLpNorm_ne_top he
    exact h1.trans_eq (by
      simpa only [Real.nnNorm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * K), NNReal.coe_mk] using
        lpNorm_const_smul (3 * K) u (volume.restrict S) (p := 2))
  exact ⟨hmem, hle⟩

private lemma hasComplexMultiIndexWeakDeriv_sum {S : Set Euclid3} {α : Fin 3 → ℕ}
    {ι : Type*} (s : Finset ι) {u w : ι → Euclid3 → ℂ}
    (h : ∀ j ∈ s, HasComplexMultiIndexWeakDeriv S α (u j) (w j)) :
    HasComplexMultiIndexWeakDeriv S α (fun x ↦ ∑ j ∈ s, u j x) (fun x ↦ ∑ j ∈ s, w j x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, hasComplexMultiIndexWeakDeriv_iff]
      exact ⟨hasMultiIndexWeakDeriv_zero_fun S α, hasMultiIndexWeakDeriv_zero_fun S α⟩
  | @insert a s ha ih =>
      have h1 := h a (Finset.mem_insert_self a s)
      have h2 := ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
      exact (h1.add h2).congr_ae
        (EventuallyEq.of_eq (funext fun x ↦ by simp [Finset.sum_insert ha]))
        (EventuallyEq.of_eq (funext fun x ↦ by simp [Finset.sum_insert ha]))

/-- **Single-domain bounded-$C^{0,1}$ matrix multiplier bound on $\mathbf{H}^1$**: on any open set
$S \subseteq \mathbb{R}^3$, if $M : \mathbb{R}^3 \to \mathbb{R}^{3 \times 3}$ satisfies
$|M_{ij}(x)| \le M_0$ and $|M_{ij}(x) - M_{ij}(y)| \le L \|x - y\|$ on $S$ ($M_0, L \ge 0$), then
for every vector field $v$ admitting a 1-jet $V$ on $S$, the product $x \mapsto M(x) v(x)$ admits a
1-jet $Q$ on $S$ with $\|Q\|_{H^1(S)} \le 6 (M_0 + L) \|V\|_{H^1(S)}$. -/
theorem exists_hasComplexSobolevJetVecOn_realMatrixActVec3C {S : Set Euclid3} (hS : IsOpen S)
    {M : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {M₀ L : ℝ} (hM₀ : 0 ≤ M₀) (hL : 0 ≤ L)
    (hM_bdd : ∀ i j : Fin 3, ∀ x ∈ S, |M x i j| ≤ M₀)
    (hM_lip : ∀ i j : Fin 3, ∀ x ∈ S, ∀ y ∈ S, |M x i j - M y i j| ≤ L * ‖x - y‖)
    {v : Euclid3 → Vec3C} {V : multiIndicesLe 3 1 → Euclid3 → Vec3C}
    (hV : HasComplexSobolevJetVecOn S 1 v V) :
    ∃ Q : multiIndicesLe 3 1 → Euclid3 → Vec3C,
      HasComplexSobolevJetVecOn S 1 (fun x ↦ realMatrixActVec3C (M x) (v x)) Q ∧
      sobolevHmNormOn S 1 Q ≤ 6 * (M₀ + L) * sobolevHmNormOn S 1 V := by
  let dM : Fin 3 → Euclid3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun k x ↦ Matrix.of fun i j ↦ partialDerivReal k (fun y ↦ M y i j) x
  let q : Euclid3 → Vec3C := fun x ↦ realMatrixActVec3C (M x) (v x)
  let Q : multiIndicesLe 3 1 → Euclid3 → Vec3C := fun α x ↦
    if α.val = 0 then q x
    else if 0 < α.val 0 then realMatrixActVec3C (dM 0 x) (v x) + realMatrixActVec3C (M x) (V α x)
    else if 0 < α.val 1 then realMatrixActVec3C (dM 1 x) (v x) + realMatrixActVec3C (M x) (V α x)
    else realMatrixActVec3C (dM 2 x) (v x) + realMatrixActVec3C (M x) (V α x)
  have hQ0 : Q ⟨0, by simp⟩ = q := funext fun x ↦ by simp [Q]
  have hQk (k : Fin 3) (α : multiIndicesLe 3 1) (hα : α.val = unitMultiIndex k) :
      Q α = fun x ↦ realMatrixActVec3C (dM k x) (v x) + realMatrixActVec3C (M x) (V α x) := by
    have hne0 : unitMultiIndex k ≠ (0 : Fin 3 → ℕ) := fun h0 ↦ by
      have := congrFun h0 k; simp at this
    ext x i; dsimp only [Q]; rw [hα]; simp only [hne0, ↓reduceIte]; fin_cases k <;> simp
  have hv_mem : MemLp v 2 (volume.restrict S) := (hV.2.1 ⟨0, by simp⟩).ae_eq hV.2.2
  have hv_lp : lpNorm v 2 (volume.restrict S) = lpNorm (V ⟨0, by simp⟩) 2 (volume.restrict S) := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae hV.2.2.symm]
  have hM_meas (i j : Fin 3) : AEStronglyMeasurable (fun x ↦ M x i j) (volume.restrict S) :=
    (lipschitzOnWith_of_abs_sub_le hL (hM_lip i j)).continuousOn.aestronglyMeasurable
      hS.measurableSet
  have hM_ae : ∀ᵐ x ∂(volume.restrict S), ∀ i j : Fin 3, |M x i j| ≤ M₀ :=
    (ae_restrict_mem hS.measurableSet).mono fun x hx i j ↦ hM_bdd i j x hx
  have hdM_meas (k i j : Fin 3) :
      AEStronglyMeasurable (fun x ↦ dM k x i j) (volume.restrict S) :=
    (hasMultiIndexWeakDeriv_partialDerivReal_of_lipschitzOn hS hL (hM_lip i j) k
      ).2.1.aestronglyMeasurable
  have hdM_ae (k : Fin 3) : ∀ᵐ x ∂(volume.restrict S), ∀ i j : Fin 3, |dM k x i j| ≤ L :=
    (ae_restrict_mem hS.measurableSet).mono fun x hx i j ↦
      (hasMultiIndexWeakDeriv_partialDerivReal_of_lipschitzOn hS hL (hM_lip i j) k).2.2 x hx
  have hq_lp := lpNorm_realMatrixActVec3C_le hM₀ hM_meas hM_ae hv_mem
  have hQ_mem_and_le (α : multiIndicesLe 3 1) :
      MemLp (Q α) 2 (volume.restrict S) ∧
        lpNorm (Q α) 2 (volume.restrict S) ≤ 3 * (M₀ + L) * sobolevHmNormOn S 1 V := by
    rcases multiIndicesLe_three_one_cases α with h0 | ⟨k, hk⟩
    · have hα_eq : α = ⟨0, by simp⟩ := Subtype.ext h0
      rw [hα_eq, hQ0]
      refine ⟨hq_lp.1, hq_lp.2.trans ?_⟩
      rw [hv_lp]
      calc 3 * M₀ * lpNorm (V ⟨0, by simp⟩) 2 (volume.restrict S)
        _ ≤ 3 * (M₀ + L) * sobolevHmNormOn S 1 V := by
            have h1 : 3 * M₀ ≤ 3 * (M₀ + L) := by linarith
            exact mul_le_mul h1 (lpNorm_le_sobolevHmNormOn V ⟨0, by simp⟩) lpNorm_nonneg
              (by positivity)
    · rw [hQk k α hk]
      have h1 := lpNorm_realMatrixActVec3C_le hL (hdM_meas k) (hdM_ae k) hv_mem
      have h2 := lpNorm_realMatrixActVec3C_le hM₀ hM_meas hM_ae (hV.2.1 α)
      refine ⟨h1.1.add h2.1, ?_⟩
      calc lpNorm (fun x ↦ realMatrixActVec3C (dM k x) (v x) + realMatrixActVec3C (M x) (V α x))
            2 (volume.restrict S)
        _ ≤ lpNorm (fun x ↦ realMatrixActVec3C (dM k x) (v x)) 2 (volume.restrict S) +
              lpNorm (fun x ↦ realMatrixActVec3C (M x) (V α x)) 2 (volume.restrict S) :=
            lpNorm_add_le h1.1 one_le_two
        _ ≤ 3 * L * lpNorm v 2 (volume.restrict S) +
              3 * M₀ * lpNorm (V α) 2 (volume.restrict S) := add_le_add h1.2 h2.2
        _ ≤ 3 * L * sobolevHmNormOn S 1 V + 3 * M₀ * sobolevHmNormOn S 1 V := by
            rw [hv_lp]
            exact add_le_add
              (mul_le_mul_of_nonneg_left (lpNorm_le_sobolevHmNormOn V ⟨0, by simp⟩) (by positivity))
              (mul_le_mul_of_nonneg_left (lpNorm_le_sobolevHmNormOn V α) (by positivity))
        _ = 3 * (M₀ + L) * sobolevHmNormOn S 1 V := by ring
  have hQ_wd : ∀ (α : multiIndicesLe 3 1) (i : Fin 3),
      HasComplexMultiIndexWeakDeriv S α.val (fun x ↦ q x i) (fun x ↦ Q α x i) := by
    intro α i
    rcases multiIndicesLe_three_one_cases α with h0 | ⟨k, hk⟩
    · have hα_eq : α = ⟨0, by simp⟩ := Subtype.ext h0
      rw [hα_eq, hQ0, hasComplexMultiIndexWeakDeriv_iff]
      have hqi_mem : MemLp (fun x ↦ q x i) 2 (volume.restrict S) :=
        (EuclideanSpace.proj i : Vec3C →L[ℂ] ℂ).comp_memLp' hq_lp.1
      have hloc_re : LocallyIntegrableOn (fun x ↦ (q x i).re) S volume :=
        have hm := Complex.reCLM.comp_memLp' hqi_mem
        (Lp.locallyIntegrableOn (hm.toLp _) one_le_two).congr hm.coeFn_toLp
      have hloc_im : LocallyIntegrableOn (fun x ↦ (q x i).im) S volume :=
        have hm := Complex.imCLM.comp_memLp' hqi_mem
        (Lp.locallyIntegrableOn (hm.toLp _) one_le_two).congr hm.coeFn_toLp
      exact ⟨hasMultiIndexWeakDeriv_zero_index hloc_re, hasMultiIndexWeakDeriv_zero_index hloc_im⟩
    · rw [hQk k α hk, hk]
      have hsum := hasComplexMultiIndexWeakDeriv_sum (S := S) (α := unitMultiIndex k) Finset.univ
        (u := fun j x ↦ (M x i j : ℂ) * v x j)
        (w := fun j x ↦ (dM k x i j : ℂ) * v x j + (M x i j : ℂ) * V α x j) fun j _ ↦ by
          have hvj := hV.1 α j
          rw [hk, hasComplexMultiIndexWeakDeriv_iff] at hvj
          have hre := hasMultiIndexWeakDeriv_mul_of_lipschitzOn hS k hL (hM_lip i j) hvj.1
          have him := hasMultiIndexWeakDeriv_mul_of_lipschitzOn hS k hL (hM_lip i j) hvj.2
          rw [hasComplexMultiIndexWeakDeriv_iff]
          exact ⟨hre.congr_ae (EventuallyEq.of_eq (funext fun x ↦ by simp))
              (EventuallyEq.of_eq (funext fun x ↦ by simp [dM])),
            him.congr_ae (EventuallyEq.of_eq (funext fun x ↦ by simp))
              (EventuallyEq.of_eq (funext fun x ↦ by simp [dM]))⟩
      refine hsum.congr_ae (EventuallyEq.of_eq (funext fun x ↦ by simp [q]))
        (EventuallyEq.of_eq (funext fun x ↦ ?_))
      simp only [PiLp.add_apply, realMatrixActVec3C_apply, Finset.sum_add_distrib]
  refine ⟨Q, ⟨hQ_wd, fun α ↦ (hQ_mem_and_le α).1, by rw [hQ0]⟩, ?_⟩
  have hC_nn : 0 ≤ 3 * (M₀ + L) * sobolevHmNormOn S 1 V :=
    mul_nonneg (by positivity) (sobolevHmNormOn_nonneg S 1 V)
  have hsq : sobolevHmNormSqOn S 1 Q ≤ (6 * (M₀ + L) * sobolevHmNormOn S 1 V) ^ 2 := by
    rw [sobolevHmNormSqOn_apply]
    calc (∑ α : multiIndicesLe 3 1, lpNorm (Q α) 2 (volume.restrict S) ^ 2)
      _ ≤ ∑ _α : multiIndicesLe 3 1, (3 * (M₀ + L) * sobolevHmNormOn S 1 V) ^ 2 :=
          Finset.sum_le_sum fun α _ ↦ (sq_le_sq₀ lpNorm_nonneg hC_nn).mpr (hQ_mem_and_le α).2
      _ = ((multiIndicesLe 3 1).card : ℝ) * (3 * (M₀ + L) * sobolevHmNormOn S 1 V) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = (6 * (M₀ + L) * sobolevHmNormOn S 1 V) ^ 2 := by
          rw [card_multiIndicesLe_three_one]; norm_num; ring
  rw [sobolevHmNormOn_apply]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))

/-- **Two-subdomain piecewise-$C^{0,1}$ matrix multiplier bound on $\mathbf{H}^1$**: given a bounded
piecewise-$C^{0,1}$ matrix field $M$ on `P_loc` with bounds $M_0, L \ge 0$ whose subdomains
$D_1, D_2$ are open, every vector field $v$ admitting 1-jets $V_1$ on $D_1$ and $V_2$ on $D_2$
yields 1-jets $Q_1, Q_2$ of $x \mapsto M(x) v(x)$ on $D_1, D_2$ satisfying the per-subdomain and
combined $24 (M_0 + L)$ Sobolev $\mathbf{H}^1$ bounds. -/
theorem piecewiseLipschitzMatrix_mul_vec_h1_bound {P_loc : LocalInterfacePartition}
    (hsub1 : IsOpen P_loc.sub1) (hsub2 : IsOpen P_loc.sub2)
    {M : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {M₀ L : ℝ}
    (hM : IsBoundedPiecewiseLipschitzMatrix P_loc M₀ L M)
    {v : Euclid3 → Vec3C} {V₁ V₂ : multiIndicesLe 3 1 → Euclid3 → Vec3C}
    (hV₁ : HasComplexSobolevJetVecOn P_loc.sub1 1 v V₁)
    (hV₂ : HasComplexSobolevJetVecOn P_loc.sub2 1 v V₂) :
    ∃ Q₁ Q₂ : multiIndicesLe 3 1 → Euclid3 → Vec3C,
      HasComplexSobolevJetVecOn P_loc.sub1 1 (fun x ↦ realMatrixActVec3C (M x) (v x)) Q₁ ∧
      HasComplexSobolevJetVecOn P_loc.sub2 1 (fun x ↦ realMatrixActVec3C (M x) (v x)) Q₂ ∧
      sobolevHmNormOn P_loc.sub1 1 Q₁ ≤ 24 * (M₀ + L) * sobolevHmNormOn P_loc.sub1 1 V₁ ∧
      sobolevHmNormOn P_loc.sub2 1 Q₂ ≤ 24 * (M₀ + L) * sobolevHmNormOn P_loc.sub2 1 V₂ ∧
      sobolevHmNormOn P_loc.sub1 1 Q₁ + sobolevHmNormOn P_loc.sub2 1 Q₂ ≤
        24 * (M₀ + L) * (sobolevHmNormOn P_loc.sub1 1 V₁ + sobolevHmNormOn P_loc.sub2 1 V₂) := by
  rcases hM with ⟨_, hM₀, hL, hent⟩
  obtain ⟨Q₁, hQ₁, hle₁⟩ := exists_hasComplexSobolevJetVecOn_realMatrixActVec3C hsub1 hM₀ hL
    (fun i j ↦ (hent i j).1) (fun i j ↦ (hent i j).2.2.1) hV₁
  obtain ⟨Q₂, hQ₂, hle₂⟩ := exists_hasComplexSobolevJetVecOn_realMatrixActVec3C hsub2 hM₀ hL
    (fun i j ↦ (hent i j).2.1) (fun i j ↦ (hent i j).2.2.2) hV₂
  have hV₁_nn : 0 ≤ sobolevHmNormOn P_loc.sub1 1 V₁ := sobolevHmNormOn_nonneg _ _ _
  have hV₂_nn : 0 ≤ sobolevHmNormOn P_loc.sub2 1 V₂ := sobolevHmNormOn_nonneg _ _ _
  have h24₁ : sobolevHmNormOn P_loc.sub1 1 Q₁ ≤
      24 * (M₀ + L) * sobolevHmNormOn P_loc.sub1 1 V₁ := by nlinarith
  have h24₂ : sobolevHmNormOn P_loc.sub2 1 Q₂ ≤
      24 * (M₀ + L) * sobolevHmNormOn P_loc.sub2 1 V₂ := by nlinarith
  exact ⟨Q₁, Q₂, hQ₁, hQ₂, h24₁, h24₂, by linarith⟩

end MatrixMultiplierBounds

section GradientOfScalarTwoJet

private lemma lpNorm_two_sq_eq_integral {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {f : Euclid3 → E} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hnn : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

private lemma memLp_toLp_vec3C {μ : Measure Euclid3} {f : Fin 3 → Euclid3 → ℂ}
    (hf : ∀ j : Fin 3, MemLp (f j) 2 μ) :
    MemLp (fun x ↦ (WithLp.toLp 2 fun j : Fin 3 ↦ f j x : Vec3C)) 2 μ ∧
      lpNorm (fun x ↦ (WithLp.toLp 2 fun j : Fin 3 ↦ f j x : Vec3C)) 2 μ ^ 2 =
        ∑ j : Fin 3, lpNorm (f j) 2 μ ^ 2 := by
  let g : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ f j x
  have hm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_toLp_vec3C fun j ↦ (hf j).aestronglyMeasurable
  have hpt (x : Euclid3) : ‖g x‖ ≤ ∑ j : Fin 3, ‖f j x‖ := by
    have hnn : 0 ≤ ∑ j : Fin 3, ‖f j x‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [← sq_le_sq₀ (norm_nonneg _) hnn, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _
  have hsum_mem : MemLp (fun x ↦ ∑ j : Fin 3, ‖f j x‖) 2 μ := by
    have heq : (fun x ↦ ∑ j : Fin 3, ‖f j x‖) =
        fun x ↦ ‖f 0 x‖ + ‖f 1 x‖ + ‖f 2 x‖ := funext fun x ↦ Fin.sum_univ_three _
    rw [heq]
    exact ((hf 0).norm.add (hf 1).norm).add (hf 2).norm
  have hg_mem : MemLp g 2 μ :=
    hsum_mem.mono' hm (Eventually.of_forall fun x ↦ by
      have hnn : 0 ≤ ∑ j : Fin 3, ‖f j x‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnn] using hpt x)
  refine ⟨hg_mem, ?_⟩
  rw [lpNorm_two_sq_eq_integral hg_mem]
  have hsq_eq : (fun x ↦ ‖g x‖ ^ 2) = fun x ↦ ∑ j : Fin 3, ‖f j x‖ ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]
  have hint_j (j : Fin 3) : Integrable (fun x ↦ ‖f j x‖ ^ 2) μ := (hf j).norm.integrable_sq
  rw [hsq_eq, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  exact Finset.sum_congr rfl fun j _ ↦ (lpNorm_two_sq_eq_integral (hf j)).symm

private lemma hasMultiIndexWeakDeriv_unit_of_second {S : Set Euclid3} (k j : Fin 3)
    {u g h : Euclid3 → ℝ}
    (hg : HasMultiIndexWeakDeriv S (unitMultiIndex j) u g)
    (hh : HasMultiIndexWeakDeriv S (unitMultiIndex k + unitMultiIndex j) u h) :
    HasMultiIndexWeakDeriv S (unitMultiIndex k) g h := by
  refine ⟨hg.2.1, hh.2.1, fun φ hφ ↦ ?_⟩
  have h1 := hg.2.2 (partialDerivReal k φ) (hφ.partialDerivReal k)
  have h2 := hh.2.2 φ hφ
  have hcomm : multiIndexPartialDeriv (unitMultiIndex j) (partialDerivReal k φ) =
      multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex j) φ := by
    rw [← multiIndexPartialDeriv_unitMultiIndex k φ,
      ← multiIndexPartialDeriv_add (unitMultiIndex j) (unitMultiIndex k) hφ.2.1, add_comm]
  rw [multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul] at h1
  rw [multiIndexAbs_add, multiIndexAbs_unitMultiIndex, multiIndexAbs_unitMultiIndex] at h2
  rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex, pow_one, neg_one_mul]
  rw [hcomm] at h1
  have h2' : (∫ x in S, u x * multiIndexPartialDeriv (unitMultiIndex k + unitMultiIndex j) φ x) =
      ∫ x in S, h x * φ x := by simpa using h2
  linarith

/-- **Gradient of a scalar 2-jet**: on any open set $S \subseteq \mathbb{R}^3$, if $u : \mathbb{R}^3
\to \mathbb{C}$ admits a scalar 2-jet $\Phi$ on $S$ and a weak gradient $Du$ on $S$, then $Du$
admits a vector 1-jet $V_g$ on $S$ satisfying $\|V_g\|_{H^1(S)} \le 2 \|\Phi\|_{H^2(S)}$. -/
theorem exists_hasComplexSobolevJetVecOn_of_hasComplexSobolevJetScalarOn_two {S : Set Euclid3}
    (hS : IsOpen S) {u : Euclid3 → ℂ} {Φ : multiIndicesLe 3 2 → Euclid3 → ℂ}
    {Du : Euclid3 → Vec3C} (hΦ : HasComplexSobolevJetScalarOn S 2 u Φ)
    (hDu : HasWeakGradScalarOn S u Du) :
    ∃ V_g : multiIndicesLe 3 1 → Euclid3 → Vec3C,
      HasComplexSobolevJetVecOn S 1 Du V_g ∧
      sobolevHmNormOn S 1 V_g ≤ 2 * sobolevHmNormOn S 2 Φ := by
  let shift (α : multiIndicesLe 3 1) (j : Fin 3) : multiIndicesLe 3 2 :=
    ⟨α.val + unitMultiIndex j, by
      rw [mem_multiIndicesLe, multiIndexAbs_add, multiIndexAbs_unitMultiIndex]
      exact Nat.add_le_add_right (mem_multiIndicesLe.mp α.property) 1⟩
  let V_g : multiIndicesLe 3 1 → Euclid3 → Vec3C :=
    fun α x ↦ WithLp.toLp 2 fun j : Fin 3 ↦ Φ (shift α j) x
  have hshift_inj (α : multiIndicesLe 3 1) : Function.Injective (shift α) := by
    intro j₁ j₂ h
    have hfun : α.val + unitMultiIndex j₁ = α.val + unitMultiIndex j₂ := congrArg Subtype.val h
    have hu : unitMultiIndex j₁ = unitMultiIndex j₂ := add_left_cancel hfun
    by_contra hne
    have := congrFun hu j₁
    simp [hne] at this
  have h0_ae (j : Fin 3) :
      Φ (shift ⟨0, by simp⟩ j) =ᵐ[volume.restrict S] fun x ↦ Du x j := by
    have h1 := (hΦ.1 (shift ⟨0, by simp⟩ j)).1
    have h2 := hDu j
    have hshift0 : (shift ⟨0, by simp⟩ j).val = unitMultiIndex j := zero_add (unitMultiIndex j)
    rw [hshift0] at h1
    exact h1.ae_eq hS h2
  have hVg0_ae : V_g ⟨0, by simp⟩ =ᵐ[volume.restrict S] Du := by
    have hall : ∀ᵐ x ∂(volume.restrict S), ∀ j : Fin 3, Φ (shift ⟨0, by simp⟩ j) x = Du x j :=
      ae_all_iff.mpr h0_ae
    exact hall.mono fun x hx ↦ by ext j; exact hx j
  have hVg_wd : ∀ (α : multiIndicesLe 3 1) (j : Fin 3),
      HasComplexMultiIndexWeakDeriv S α.val (fun x ↦ Du x j) (fun x ↦ V_g α x j) := by
    intro α j
    rcases multiIndicesLe_three_one_cases α with h0 | ⟨k, hk⟩
    · have hα_eq : α = ⟨0, by simp⟩ := Subtype.ext h0
      rw [hα_eq, hasComplexMultiIndexWeakDeriv_iff]
      have hre := hasMultiIndexWeakDeriv_zero_index (hDu j).1.2.1
      have him := hasMultiIndexWeakDeriv_zero_index (hDu j).2.2.1
      exact ⟨hre.congr_ae EventuallyEq.rfl ((h0_ae j).symm.mono fun _ hx ↦ congrArg Complex.re hx),
        him.congr_ae EventuallyEq.rfl ((h0_ae j).symm.mono fun _ hx ↦ congrArg Complex.im hx)⟩
    · have hβ : (shift α j).val = unitMultiIndex k + unitMultiIndex j := by
        change α.val + unitMultiIndex j = unitMultiIndex k + unitMultiIndex j; rw [hk]
      have h2 := (hΦ.1 (shift α j)).1
      rw [hβ, hasComplexMultiIndexWeakDeriv_iff] at h2
      rw [hk, hasComplexMultiIndexWeakDeriv_iff]
      exact ⟨hasMultiIndexWeakDeriv_unit_of_second k j (hDu j).1 h2.1,
        hasMultiIndexWeakDeriv_unit_of_second k j (hDu j).2 h2.2⟩
  have hVg_mem_and_sq (α : multiIndicesLe 3 1) :
      MemLp (V_g α) 2 (volume.restrict S) ∧
        lpNorm (V_g α) 2 (volume.restrict S) ^ 2 ≤ sobolevHmNormSqOn S 2 Φ := by
    obtain ⟨hmem, hsq⟩ := memLp_toLp_vec3C (μ := volume.restrict S)
      (f := fun j ↦ Φ (shift α j)) fun j ↦ (hΦ.1 (shift α j)).2
    refine ⟨hmem, ?_⟩
    rw [hsq, sobolevHmNormSqOn_apply,
      (Finset.sum_image (f := fun γ : multiIndicesLe 3 2 ↦
        lpNorm (Φ γ) 2 (volume.restrict S) ^ 2) fun _ _ _ _ h ↦ hshift_inj α h).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  refine ⟨V_g, ⟨hVg_wd, fun α ↦ (hVg_mem_and_sq α).1, hVg0_ae⟩, ?_⟩
  have hsq_le : sobolevHmNormSqOn S 1 V_g ≤ 4 * sobolevHmNormSqOn S 2 Φ := by
    rw [sobolevHmNormSqOn_apply]
    calc (∑ α : multiIndicesLe 3 1, lpNorm (V_g α) 2 (volume.restrict S) ^ 2)
      _ ≤ ∑ _α : multiIndicesLe 3 1, sobolevHmNormSqOn S 2 Φ :=
          Finset.sum_le_sum fun α _ ↦ (hVg_mem_and_sq α).2
      _ = ((multiIndicesLe 3 1).card : ℝ) * sobolevHmNormSqOn S 2 Φ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ = 4 * sobolevHmNormSqOn S 2 Φ := by rw [card_multiIndicesLe_three_one]; norm_num
  rw [sobolevHmNormOn_apply, sobolevHmNormOn_apply]
  refine (Real.sqrt_le_sqrt hsq_le).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)]

/-- Every scalar field $u$ admitting a 2-jet $\Phi$ on an open set $S \subseteq \mathbb{R}^3$
canonically admits a weak gradient $Du$ and a vector 1-jet $V_g$ of $Du$ satisfying
$\|V_g\|_{H^1(S)} \le 2 \|\Phi\|_{H^2(S)}$. -/
theorem exists_hasWeakGradScalarOn_and_vec_one_jet_of_scalar_two_jet {S : Set Euclid3}
    (hS : IsOpen S) {u : Euclid3 → ℂ} {Φ : multiIndicesLe 3 2 → Euclid3 → ℂ}
    (hΦ : HasComplexSobolevJetScalarOn S 2 u Φ) :
    ∃ (Du : Euclid3 → Vec3C) (V_g : multiIndicesLe 3 1 → Euclid3 → Vec3C),
      HasWeakGradScalarOn S u Du ∧ HasComplexSobolevJetVecOn S 1 Du V_g ∧
      sobolevHmNormOn S 1 V_g ≤ 2 * sobolevHmNormOn S 2 Φ := by
  let Du : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun j : Fin 3 ↦
    Φ ⟨unitMultiIndex j, by rw [mem_multiIndicesLe, multiIndexAbs_unitMultiIndex]; decide⟩ x
  have hDu : HasWeakGradScalarOn S u Du := fun j ↦
    (hΦ.1 ⟨unitMultiIndex j, by rw [mem_multiIndicesLe, multiIndexAbs_unitMultiIndex]; decide⟩).1
  obtain ⟨V_g, hVg, hle⟩ :=
    exists_hasComplexSobolevJetVecOn_of_hasComplexSobolevJetScalarOn_two hS hΦ hDu
  exact ⟨Du, V_g, hDu, hVg, hle⟩

end GradientOfScalarTwoJet

end MeasureTheory
