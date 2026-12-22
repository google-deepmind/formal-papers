module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import PaperLib.Analysis.SeveralComplexVariables.DbarNeumannCompactness.PropertyPqWeight
public import PaperLib.Analysis.SeveralComplexVariables.DbarNeumannCompactness.WeightedDbarSolvability
public import PaperLib.Analysis.SeveralComplexVariables.DbarNeumannCompactness.InteriorRellich
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Proof of the Catlin–Fu–Straube Compactness Theorem

This module completes the proof of the Catlin–Fu–Straube compactness theorem for the
$\overline{\partial}$-Neumann operator $N_q$ on a bounded smooth pseudoconvex domain
$\Omega \subset \mathbb{C}^n$ whose boundary satisfies Catlin's Property $(P_q)$.

## Main result

* `PaperLib.Complex.isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_frontier_proof`: on a
  bounded pseudoconvex domain with $C^\infty$-smooth boundary satisfying Property $(P_q)$
  ($1 \le q \le n$), the $\overline{\partial}$-Neumann operator $N_q$ is a compact operator on
  `Complex.L2DolbeaultForm n q Ω`.

## Proof outline

1. **Cutoff commutators**: for a real smooth compactly supported cutoff
   $\chi \in C_c^\infty(\Omega)$ and a form
   $u \in \mathrm{Dom}(\overline{\partial}) \cap \mathrm{Dom}(\overline{\partial}^*)$,
   the product $\chi u$ satisfies
   $\overline{\partial}(\chi u) = \chi\,\overline{\partial} u + \overline{\partial}\chi \wedge u$
   and $\overline{\partial}^*(\chi u) = \chi\,\overline{\partial}^* u -
   \iota_{\overline{\partial}\chi} u$.
   If $\chi_3 \in C_c^\infty(\Omega)$ equals $1$ on $\mathrm{supp}(\chi)$, both commutators
   are bounded in $L^2$ by $C\|\chi_3 u\|$.
2. **Hodge-type splitting and two-region estimates**: given $\varepsilon > 0$, choose $M > 0$ large
   and apply `PaperLib.Complex.exists_propertyPq_global_weight` to obtain a compact
   $K \Subset \Omega$, $\delta_0 > 0$, and a $C^2$ weight $\rho$ with $0 \le \rho \le B$ and
   compound curvature $\ge \delta_0$ on $\Omega$ and $\ge M$ on $\Omega \setminus K$. Pick cutoffs
   $\chi_1 = 1$ near $K$ and $\chi_3 = 1$ near $\mathrm{supp}(\chi_1)$.
3. **Total boundedness of $N_q(\overline{B}(0, 1))$**: for $u \in S := N_q(\overline{B}(0, 1))$,
   the three cutoff maps $u \mapsto \chi_1 u$, $u \mapsto \chi_3 u$, and
   $u \mapsto \chi_1 P_Z(u - \chi_1 u)$ (where $P_Z$ is the orthogonal projection onto
   $\ker \overline{\partial}$) map $S$ into totally bounded sets by
   `PaperLib.Complex.totallyBounded_cutoff_of_bounded_dbarNeumann`. For any $u, u_i \in S$ close
   under all three maps, applying `PaperLib.Complex.exists_l2WeakDbar_of_two_region_weight` to the
   $\overline{\partial}$-closed and $(\ker\overline{\partial})^\perp$ pieces of
   $(1 - \chi_1)(u - u_i)$ yields $\|u - u_i\| < \varepsilon$.

## References

* D. W. Catlin, *Global regularity of the $\overline{\partial}$-Neumann problem*,
  Proc. Sympos. Pure Math. 41 (1984), 39–49.
* S. Fu and E. J. Straube, *Compactness in the $\overline{\partial}$-Neumann problem*,
  Ohio State Univ. Math. Res. Inst. Publ. 9 (2001), 141–160.
* E. J. Straube, *Lectures on the $L^2$-Sobolev Theory of the $\overline{\partial}$-Neumann
  Problem*, ESI Lectures in Mathematics and Physics, European Mathematical Society, 2010,
  Chapter 4, §4.8.
* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).
-/

public section

open Complex ComplexConjugate ContinuousLinearMap Filter Finset InnerProductSpace MeasureTheory
  Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace PaperLib.Complex

/-! ### Cutoff Commutators for $\overline{\partial}$ and $\overline{\partial}^*$ -/

section CutoffCommutators

private lemma memLp_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun z ↦ ∑ i ∈ s, f i z) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ z, (∑ i ∈ s, f i z) ∂μ = ∑ i ∈ s, ∫ z, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (fun z ↦ ∑ i ∈ insert a s, f i z) = fun z ↦ f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [h1, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma lp_coeFn_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → Lp ℂ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℂ 2 μ) : α → ℂ) =ᵐ[μ]
      fun z ↦ ∑ i ∈ s, (f i : α → ℂ) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with z hz
    rw [Finset.sum_empty]
    simpa using hz
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with z hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

private lemma continuous_dbarCoord_of_contDiff {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (hf : ContDiff ℝ ∞ f) (j : Fin n) :
    Continuous (dbarCoord f j) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hfd : Continuous (fderiv ℝ f) := hf1.continuous_fderiv one_ne_zero
  have h1 : Continuous fun z ↦ fderiv ℝ f z (EuclideanSpace.single j 1) :=
    hfd.clm_apply continuous_const
  have h2 : Continuous fun z ↦ fderiv ℝ f z (Complex.I • EuclideanSpace.single j 1) :=
    hfd.clm_apply continuous_const
  have heq : dbarCoord f j = fun z ↦
      (2 : ℂ)⁻¹ * (fderiv ℝ f z (EuclideanSpace.single j 1) +
        Complex.I * fderiv ℝ f z (Complex.I • EuclideanSpace.single j 1)) := by
    ext z
    simp [dbarCoord_def, TauCeti.conjWirtingerDeriv_apply]
  rw [heq]
  exact continuous_const.mul (h1.add (continuous_const.mul h2))

private lemma tsupport_dbarCoord_subset {n : ℕ}
    {f : EuclideanSpace ℂ (Fin n) → ℂ} (j : Fin n) :
    tsupport (dbarCoord f j) ⊆ tsupport f :=
  closure_minimal (fun z hz ↦ by_contra fun hnot ↦ hz <| by
    simp only [dbarCoord_def]
    rw [TauCeti.conjWirtingerDeriv_of_notMem_tsupport hnot]
    simp) (isClosed_tsupport f)

private lemma exists_bound_dbarCoord {n : ℕ}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (j : Fin n) (z : EuclideanSpace ℂ (Fin n)),
      ‖dbarCoord (fun w ↦ (χ w : ℂ)) j z‖ ≤ M := by
  let χC : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ (χ w : ℂ)
  have hχC_sm : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp hχ_sm
  have hχC_ts : tsupport χC ⊆ tsupport χ :=
    closure_minimal (fun z hz ↦ subset_tsupport χ (by
      simpa only [Function.mem_support, χC, ne_eq, Complex.ofReal_eq_zero] using hz))
      (isClosed_tsupport χ)
  have hbd_j : ∀ j : Fin n, ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖dbarCoord χC j z‖ ≤ M := by
    intro j
    have hcont : Continuous fun z ↦ ‖dbarCoord χC j z‖ :=
      (continuous_dbarCoord_of_contDiff hχC_sm j).norm
    have hcpt : HasCompactSupport fun z ↦ ‖dbarCoord χC j z‖ :=
      HasCompactSupport.of_support_subset_isCompact hχ_cpt
        (fun z hz ↦ hχC_ts (tsupport_dbarCoord_subset j (subset_tsupport _ (by
          simpa [Function.mem_support] using hz))))
    obtain ⟨M, hM⟩ := hcont.bddAbove_range_of_hasCompactSupport hcpt
    exact ⟨max M 0, le_max_right _ _, fun z ↦ (hM ⟨z, rfl⟩).trans (le_max_left _ _)⟩
  choose M hM0 hM using hbd_j
  refine ⟨∑ j : Fin n, M j, Finset.sum_nonneg fun j _ ↦ hM0 j, fun j z ↦ ?_⟩
  exact (hM j z).trans (Finset.single_le_sum (fun i _ ↦ hM0 i) (Finset.mem_univ j))

private lemma dbarWedge_memLp {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ)
    (u : L2DolbeaultForm n q Ω) (I : Fin (q + 1) ↪o Fin n) :
    MemLp (fun z ↦ ∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) *
      dbarCoord (fun w ↦ (χ w : ℂ)) (I r) z *
      (u (removeOrderEmb I r) : EuclideanSpace ℂ (Fin n) → ℂ) z) 2 (volume.restrict Ω) := by
  let χC : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ (χ w : ℂ)
  have hχC_sm : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp hχ_sm
  obtain ⟨M, hM0, hM⟩ := exists_bound_dbarCoord hχ_sm hχ_cpt
  refine memLp_sum_finset Finset.univ fun r _ ↦ ?_
  have hcont : Continuous fun z ↦ (-1 : ℂ) ^ (r : ℕ) * dbarCoord χC (I r) z :=
    continuous_const.mul (continuous_dbarCoord_of_contDiff hχC_sm (I r))
  refine MemLp.of_le_mul (c := M) (Lp.memLp (u (removeOrderEmb I r)))
    (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (u (removeOrderEmb I r))))
    (.of_forall fun z ↦ ?_)
  change ‖(-1 : ℂ) ^ (r : ℕ) * dbarCoord χC (I r) z *
      (u (removeOrderEmb I r) : _ → ℂ) z‖ ≤
    M * ‖(u (removeOrderEmb I r) : _ → ℂ) z‖
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact mul_le_mul_of_nonneg_right (hM (I r) z) (norm_nonneg _)

/-- Commutator `∂̄χ ∧ u` as an `L2DolbeaultForm n (q + 1) Ω`. -/
private noncomputable def dbarWedge {n q : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (χ : EuclideanSpace ℂ (Fin n) → ℝ) (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ)
    (u : L2DolbeaultForm n q Ω) : L2DolbeaultForm n (q + 1) Ω :=
  WithLp.toLp 2 fun I ↦ (dbarWedge_memLp hχ_sm hχ_cpt u I).toLp _

private lemma dbarWedge_apply_ae {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ)
    (u : L2DolbeaultForm n q Ω) (I : Fin (q + 1) ↪o Fin n) :
    (dbarWedge Ω χ hχ_sm hχ_cpt u I : _ → ℂ) =ᵐ[volume.restrict Ω]
      fun z ↦ ∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) *
        dbarCoord (fun w ↦ (χ w : ℂ)) (I r) z *
        (u (removeOrderEmb I r) : EuclideanSpace ℂ (Fin n) → ℂ) z :=
  (dbarWedge_memLp hχ_sm hχ_cpt u I).coeFn_toLp

private lemma dbarContract_memLp {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ)
    (u : L2DolbeaultForm n (k + 1) Ω) (J : Fin k ↪o Fin n) :
    MemLp (fun z ↦ ∑ I : Fin (k + 1) ↪o Fin n, ∑ r : Fin (k + 1),
      if removeOrderEmb I r = J then
        (-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord (fun w ↦ (χ w : ℂ)) (I r) z) *
          (u I : EuclideanSpace ℂ (Fin n) → ℂ) z
      else 0) 2 (volume.restrict Ω) := by
  let χC : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ (χ w : ℂ)
  have hχC_sm : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp hχ_sm
  obtain ⟨M, _, hM⟩ := exists_bound_dbarCoord hχ_sm hχ_cpt
  refine memLp_sum_finset Finset.univ fun I _ ↦ memLp_sum_finset Finset.univ fun r _ ↦ ?_
  by_cases h : removeOrderEmb I r = J
  · simp only [h, ↓reduceIte]
    have hcont : Continuous fun z ↦ (-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord χC (I r) z) :=
      continuous_const.mul
        (Complex.continuous_conj.comp (continuous_dbarCoord_of_contDiff hχC_sm (I r)))
    refine MemLp.of_le_mul (c := M) (Lp.memLp (u I))
      (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (u I))) (.of_forall fun z ↦ ?_)
    change ‖(-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord χC (I r) z) * (u I : _ → ℂ) z‖ ≤
      M * ‖(u I : _ → ℂ) z‖
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (hM (I r) z) (norm_nonneg _)
  · simp only [h, ↓reduceIte]
    exact MemLp.zero

/-- Adjoint commutator `ι_{∂̄χ} u` as an `L2DolbeaultForm n k Ω`. -/
private noncomputable def dbarContract {n k : ℕ} (Ω : Set (EuclideanSpace ℂ (Fin n)))
    (χ : EuclideanSpace ℂ (Fin n) → ℝ) (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ)
    (u : L2DolbeaultForm n (k + 1) Ω) : L2DolbeaultForm n k Ω :=
  WithLp.toLp 2 fun J ↦ (dbarContract_memLp hχ_sm hχ_cpt u J).toLp _

private lemma dbarContract_apply_ae {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ)
    (u : L2DolbeaultForm n (k + 1) Ω) (J : Fin k ↪o Fin n) :
    (dbarContract Ω χ hχ_sm hχ_cpt u J : _ → ℂ) =ᵐ[volume.restrict Ω]
      fun z ↦ ∑ I : Fin (k + 1) ↪o Fin n, ∑ r : Fin (k + 1),
        if removeOrderEmb I r = J then
          (-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord (fun w ↦ (χ w : ℂ)) (I r) z) *
            (u I : EuclideanSpace ℂ (Fin n) → ℂ) z
        else 0 :=
  (dbarContract_memLp hχ_sm hχ_cpt u J).coeFn_toLp

private lemma inner_cutoffL2Form_selfAdjoint {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ : Continuous χ)
    (hχ_bd : ∃ C : ℝ, ∀ z, ‖χ z‖ ≤ C) (u v : L2DolbeaultForm n q Ω) :
    ⟪cutoffL2Form Ω χ hχ hχ_bd u, v⟫_ℂ =
      ⟪u, cutoffL2Form Ω χ hχ hχ_bd v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cutoffL2Form_apply_ae hχ hχ_bd u I,
    cutoffL2Form_apply_ae hχ hχ_bd v I] with z hu hv
  rw [hu, hv, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private lemma inner_dbarWedge_eq_inner_dbarContract {n k : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ)
    (g : L2DolbeaultForm n k Ω) (u : L2DolbeaultForm n (k + 1) Ω) :
    ⟪dbarWedge Ω χ hχ_sm hχ_cpt g, u⟫_ℂ =
      ⟪g, dbarContract Ω χ hχ_sm hχ_cpt u⟫_ℂ := by
  let χC : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ (χ w : ℂ)
  have hχC_sm : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp hχ_sm
  obtain ⟨M, _, hM⟩ := exists_bound_dbarCoord hχ_sm hχ_cpt
  have hterm_int (I : Fin (k + 1) ↪o Fin n) (r : Fin (k + 1)) :
      Integrable (fun z ↦ (u I : _ → ℂ) z *
        ((-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord χC (I r) z) *
          conj ((g (removeOrderEmb I r) : _ → ℂ) z))) (volume.restrict Ω) := by
    have hcont : Continuous fun z ↦ (-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord χC (I r) z) :=
      continuous_const.mul
        (Complex.continuous_conj.comp (continuous_dbarCoord_of_contDiff hχC_sm (I r)))
    have hg_mul : MemLp (fun z ↦ (-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord χC (I r) z) *
        conj ((g (removeOrderEmb I r) : _ → ℂ) z)) 2 (volume.restrict Ω) := by
      have hg_conj : MemLp (fun z ↦ conj ((g (removeOrderEmb I r) : _ → ℂ) z)) 2
          (volume.restrict Ω) := by
        refine MemLp.of_le_mul (c := 1) (Lp.memLp (g (removeOrderEmb I r)))
          (Complex.continuous_conj.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable (g (removeOrderEmb I r))))
          (.of_forall fun z ↦ by simp)
      refine MemLp.of_le_mul (c := M) hg_conj
        (hcont.aestronglyMeasurable.mul hg_conj.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
      change ‖(-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord χC (I r) z) *
          conj ((g (removeOrderEmb I r) : _ → ℂ) z)‖ ≤
        M * ‖conj ((g (removeOrderEmb I r) : _ → ℂ) z)‖
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_right (hM (I r) z) (norm_nonneg _)
    exact (Lp.memLp (u I)).integrable_mul hg_mul
  have hlhs : ⟪dbarWedge Ω χ hχ_sm hχ_cpt g, u⟫_ℂ =
      ∑ I : Fin (k + 1) ↪o Fin n, ∑ r : Fin (k + 1),
        ∫ z in Ω, (u I : _ → ℂ) z *
          ((-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord χC (I r) z) *
            conj ((g (removeOrderEmb I r) : _ → ℂ) z)) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [L2.inner_def]
    have hae : (fun z ↦ ⟪(dbarWedge Ω χ hχ_sm hχ_cpt g I : _ → ℂ) z,
        (u I : _ → ℂ) z⟫_ℂ) =ᵐ[volume.restrict Ω]
        fun z ↦ ∑ r : Fin (k + 1), (u I : _ → ℂ) z *
          ((-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord χC (I r) z) *
            conj ((g (removeOrderEmb I r) : _ → ℂ) z)) := by
      filter_upwards [dbarWedge_apply_ae hχ_sm hχ_cpt g I] with z hz
      rw [hz, RCLike.inner_apply, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, map_mul, map_pow, map_neg, map_one]
    rw [integral_congr_ae hae, integral_sum_finset Finset.univ fun r _ ↦ hterm_int I r]
  have hrhs : ⟪g, dbarContract Ω χ hχ_sm hχ_cpt u⟫_ℂ =
      ∑ J : Fin k ↪o Fin n, ∑ I : Fin (k + 1) ↪o Fin n, ∑ r : Fin (k + 1),
        if removeOrderEmb I r = J then
          ∫ z in Ω, (u I : _ → ℂ) z *
            ((-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord χC (I r) z) *
              conj ((g (removeOrderEmb I r) : _ → ℂ) z))
        else 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [L2.inner_def]
    have hae : (fun z ↦ ⟪(g J : _ → ℂ) z,
        (dbarContract Ω χ hχ_sm hχ_cpt u J : _ → ℂ) z⟫_ℂ) =ᵐ[volume.restrict Ω]
        fun z ↦ ∑ I : Fin (k + 1) ↪o Fin n, ∑ r : Fin (k + 1),
          if removeOrderEmb I r = J then
            (u I : _ → ℂ) z * ((-1 : ℂ) ^ (r : ℕ) * conj (dbarCoord χC (I r) z) *
              conj ((g (removeOrderEmb I r) : _ → ℂ) z))
          else 0 := by
      filter_upwards [dbarContract_apply_ae hχ_sm hχ_cpt u J] with z hz
      rw [hz, RCLike.inner_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases h : removeOrderEmb I r = J
      · simp only [h, ↓reduceIte]; ring
      · simp [h]
    rw [integral_congr_ae hae]
    rw [integral_sum_finset Finset.univ fun I _ ↦
      integrable_sum_finset Finset.univ fun r _ ↦ by
        by_cases h : removeOrderEmb I r = J
        · simpa [h] using hterm_int I r
        · simp [h]]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_sum_finset Finset.univ fun r _ ↦ by
      by_cases h : removeOrderEmb I r = J
      · simpa [h] using hterm_int I r
      · simp [h]]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h : removeOrderEmb I r = J <;> simp [h]
  rw [hlhs, hrhs]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp

private lemma hasL2WeakDbar_cutoff {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ)
    (hχ_bd : ∃ C : ℝ, ∀ z, ‖χ z‖ ≤ C)
    {u : L2DolbeaultForm n q Ω} {w : L2DolbeaultForm n (q + 1) Ω}
    (hw : HasL2WeakDbar Ω u w) :
    HasL2WeakDbar Ω (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u)
      (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd w + dbarWedge Ω χ hχ_sm hχ_cpt u) := by
  let χC : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ (χ w : ℂ)
  have hχC_sm : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp hχ_sm
  rw [hasL2WeakDbar_iff]
  intro η hη_sm hη_cpt hη_sub I
  have hχη_sm : ContDiff ℝ ∞ (fun z ↦ χC z * η z) := hχC_sm.mul hη_sm
  have hχη_cpt : HasCompactSupport (fun z ↦ χC z * η z) := hη_cpt.mul_left
  have hχη_sub : tsupport (fun z ↦ χC z * η z) ⊆ Ω :=
    (tsupport_mul_subset_right (f := χC) (g := η)).trans hη_sub
  have htest := (hasL2WeakDbar_iff.1 hw) (fun z ↦ χC z * η z) hχη_sm hχη_cpt hχη_sub I
  have hdbar_mul (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
      dbarCoord (fun y ↦ χC y * η y) j z =
        χC z * dbarCoord η j z + η z * dbarCoord χC j z := by
    simp only [dbarCoord_def]
    rw [TauCeti.conjWirtingerDeriv_fun_mul
      ((hχC_sm.differentiable (by simp)).differentiableAt)
      ((hη_sm.differentiable (by simp)).differentiableAt)]
    simp [add_apply, smul_apply, smul_eq_mul]
  have hη_mem : MemLp η 2 (volume.restrict Ω) :=
    (hη_sm.continuous.memLp_of_hasCompactSupport hη_cpt).restrict Ω
  have hdbar_η_mem (j : Fin n) : MemLp (dbarCoord η j) 2 (volume.restrict Ω) :=
    ((continuous_dbarCoord_of_contDiff hη_sm j).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hη_cpt
        (fun z hz ↦ tsupport_dbarCoord_subset j (subset_tsupport _ hz)))).restrict Ω
  have hη_dbar_χ_mem (j : Fin n) :
      MemLp (fun z ↦ η z * dbarCoord χC j z) 2 (volume.restrict Ω) := by
    obtain ⟨M, _, hM⟩ := exists_bound_dbarCoord hχ_sm hχ_cpt
    refine MemLp.of_le_mul (c := M) hη_mem
      (hη_mem.aestronglyMeasurable.mul
        (continuous_dbarCoord_of_contDiff hχC_sm j).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    change ‖η z * dbarCoord χC j z‖ ≤ M * ‖η z‖
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM j z) (norm_nonneg _)
  have hχ_dbar_η_mem (j : Fin n) :
      MemLp (fun z ↦ χC z * dbarCoord η j z) 2 (volume.restrict Ω) := by
    refine MemLp.of_le_mul (c := max hχ_bd.choose (0 : ℝ)) (hdbar_η_mem j)
      (hχC_sm.continuous.aestronglyMeasurable.mul (hdbar_η_mem j).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    change ‖χC z * dbarCoord η j z‖ ≤ max hχ_bd.choose (0 : ℝ) * ‖dbarCoord η j z‖
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right
      ((hχ_bd.choose_spec z).trans (le_max_left _ _)) (norm_nonneg _)
  have hterm_split (r : Fin (q + 1)) :
      ∫ z in Ω, (u (removeOrderEmb I r) : _ → ℂ) z *
          dbarCoord (fun y ↦ χC y * η y) (I r) z =
        (∫ z in Ω, (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u (removeOrderEmb I r) :
            _ → ℂ) z * dbarCoord η (I r) z) +
        (∫ z in Ω, (u (removeOrderEmb I r) : _ → ℂ) z *
          (η z * dbarCoord χC (I r) z)) := by
    have hae1 : (fun z ↦ (u (removeOrderEmb I r) : _ → ℂ) z *
          dbarCoord (fun y ↦ χC y * η y) (I r) z) =
        fun z ↦ (u (removeOrderEmb I r) : _ → ℂ) z * (χC z * dbarCoord η (I r) z) +
          (u (removeOrderEmb I r) : _ → ℂ) z * (η z * dbarCoord χC (I r) z) := by
      ext z; rw [hdbar_mul (I r) z, mul_add]
    rw [hae1]
    rw [integral_add
      (f := fun z ↦ (u (removeOrderEmb I r) : _ → ℂ) z * (χC z * dbarCoord η (I r) z))
      (g := fun z ↦ (u (removeOrderEmb I r) : _ → ℂ) z * (η z * dbarCoord χC (I r) z))
      ((Lp.memLp _).integrable_mul (hχ_dbar_η_mem (I r)))
      ((Lp.memLp _).integrable_mul (hη_dbar_χ_mem (I r)))]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [cutoffL2Form_apply_ae hχ_sm.continuous hχ_bd u (removeOrderEmb I r)] with z hz
    rw [hz]; ring
  have hlhs_eq :
      ∫ z in Ω, ((cutoffL2Form Ω χ hχ_sm.continuous hχ_bd w +
          dbarWedge Ω χ hχ_sm hχ_cpt u) I : _ → ℂ) z * η z =
        (∫ z in Ω, (w I : _ → ℂ) z * (χC z * η z)) +
        ∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) *
          ∫ z in Ω, (u (removeOrderEmb I r) : _ → ℂ) z * (η z * dbarCoord χC (I r) z) := by
    have hae_add : (fun z ↦ ((cutoffL2Form Ω χ hχ_sm.continuous hχ_bd w +
          dbarWedge Ω χ hχ_sm hχ_cpt u) I : _ → ℂ) z * η z) =ᵐ[volume.restrict Ω]
        fun z ↦ (w I : _ → ℂ) z * (χC z * η z) +
          ∑ r : Fin (q + 1), (-1 : ℂ) ^ (r : ℕ) *
            ((u (removeOrderEmb I r) : _ → ℂ) z * (η z * dbarCoord χC (I r) z)) := by
      filter_upwards [Lp.coeFn_add (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd w I)
        (dbarWedge Ω χ hχ_sm hχ_cpt u I),
        cutoffL2Form_apply_ae hχ_sm.continuous hχ_bd w I,
        dbarWedge_apply_ae hχ_sm hχ_cpt u I] with z hadd hw_cut hdw
      have hadd' : ((cutoffL2Form Ω χ hχ_sm.continuous hχ_bd w +
          dbarWedge Ω χ hχ_sm hχ_cpt u) I : _ → ℂ) z =
        (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd w I : _ → ℂ) z +
        (dbarWedge Ω χ hχ_sm hχ_cpt u I : _ → ℂ) z := hadd
      rw [hadd', hw_cut, hdw, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hint1 : Integrable (fun z ↦ (w I : _ → ℂ) z * (χC z * η z)) (volume.restrict Ω) :=
      (Lp.memLp (w I)).integrable_mul
        ((hχη_sm.continuous.memLp_of_hasCompactSupport (p := 2) hχη_cpt).restrict Ω)
    have hint2 (r : Fin (q + 1)) :
        Integrable (fun z ↦ (-1 : ℂ) ^ (r : ℕ) *
          ((u (removeOrderEmb I r) : _ → ℂ) z * (η z * dbarCoord χC (I r) z)))
          (volume.restrict Ω) :=
      ((Lp.memLp _).integrable_mul (hη_dbar_χ_mem (I r))).const_mul _
    rw [integral_congr_ae hae_add, integral_add hint1 (integrable_sum_finset _ fun r _ ↦ hint2 r),
      integral_sum_finset _ fun r _ ↦ hint2 r]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
  rw [hlhs_eq, htest]
  simp_rw [hterm_split, mul_add, Finset.sum_add_distrib]
  ring

private lemma hasL2DbarAdjointPrev_cutoff {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ)
    (hχ_bd : ∃ C : ℝ, ∀ z, ‖χ z‖ ≤ C)
    {u : L2DolbeaultForm n (k + 1) Ω} {v : L2DolbeaultForm n k Ω}
    (hv : HasL2DbarAdjointPrev Ω u v) :
    HasL2DbarAdjointPrev Ω (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd u)
      (cutoffL2Form Ω χ hχ_sm.continuous hχ_bd v - dbarContract Ω χ hχ_sm hχ_cpt u) := by
  rw [hasL2DbarAdjointPrev_iff]
  intro g dg hdg
  have hcut := hasL2WeakDbar_cutoff hχ_sm hχ_cpt hχ_bd hdg
  have h1 := (hasL2DbarAdjointPrev_iff.1 hv) _ _ hcut
  rw [inner_add_left, inner_cutoffL2Form_selfAdjoint hχ_sm.continuous hχ_bd dg u,
    inner_cutoffL2Form_selfAdjoint hχ_sm.continuous hχ_bd g v,
    inner_dbarWedge_eq_inner_dbarContract hχ_sm hχ_cpt g u] at h1
  rw [inner_sub_right]
  linear_combination h1

private lemma dbarWedge_eq_of_cutoff_one {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ χ₃ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ₃_cont : Continuous χ₃) (hχ₃_bd : ∃ C : ℝ, ∀ z, ‖χ₃ z‖ ≤ C)
    (h1 : ∀ z ∈ tsupport χ, χ₃ z = 1) (u : L2DolbeaultForm n q Ω) :
    dbarWedge Ω χ hχ_sm hχ_cpt u =
      dbarWedge Ω χ hχ_sm hχ_cpt (cutoffL2Form Ω χ₃ hχ₃_cont hχ₃_bd u) := by
  let χC : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ (χ w : ℂ)
  have hχC_ts : tsupport χC ⊆ tsupport χ :=
    closure_minimal (fun z hz ↦ subset_tsupport χ (by
      simpa only [Function.mem_support, χC, ne_eq, Complex.ofReal_eq_zero] using hz))
      (isClosed_tsupport χ)
  ext1 I
  apply Lp.ext
  have hae_all : ∀ᵐ z ∂(volume.restrict Ω), ∀ r : Fin (q + 1),
      (cutoffL2Form Ω χ₃ hχ₃_cont hχ₃_bd u (removeOrderEmb I r) : _ → ℂ) z =
        (χ₃ z : ℂ) * (u (removeOrderEmb I r) : _ → ℂ) z :=
    ae_all_iff.2 fun r ↦ cutoffL2Form_apply_ae hχ₃_cont hχ₃_bd u (removeOrderEmb I r)
  filter_upwards [dbarWedge_apply_ae hχ_sm hχ_cpt u I,
    dbarWedge_apply_ae hχ_sm hχ_cpt (cutoffL2Form Ω χ₃ hχ₃_cont hχ₃_bd u) I,
    hae_all] with z hz1 hz2 hcut
  rw [hz1, hz2]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hcut r]
  by_cases hmem : z ∈ tsupport χ
  · rw [h1 z hmem, Complex.ofReal_one, one_mul]
  · have hzero : dbarCoord χC (I r) z = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hmem (hχC_ts (tsupport_dbarCoord_subset (I r) hm))
    simp [χC, hzero]

private lemma dbarContract_eq_of_cutoff_one {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ χ₃ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hχ_sm : ContDiff ℝ ∞ χ) (hχ_cpt : HasCompactSupport χ)
    (hχ₃_cont : Continuous χ₃) (hχ₃_bd : ∃ C : ℝ, ∀ z, ‖χ₃ z‖ ≤ C)
    (h1 : ∀ z ∈ tsupport χ, χ₃ z = 1) (u : L2DolbeaultForm n (k + 1) Ω) :
    dbarContract Ω χ hχ_sm hχ_cpt u =
      dbarContract Ω χ hχ_sm hχ_cpt (cutoffL2Form Ω χ₃ hχ₃_cont hχ₃_bd u) := by
  let χC : EuclideanSpace ℂ (Fin n) → ℂ := fun w ↦ (χ w : ℂ)
  have hχC_ts : tsupport χC ⊆ tsupport χ :=
    closure_minimal (fun z hz ↦ subset_tsupport χ (by
      simpa only [Function.mem_support, χC, ne_eq, Complex.ofReal_eq_zero] using hz))
      (isClosed_tsupport χ)
  ext1 J
  apply Lp.ext
  have hae_all : ∀ᵐ z ∂(volume.restrict Ω), ∀ I : Fin (k + 1) ↪o Fin n,
      (cutoffL2Form Ω χ₃ hχ₃_cont hχ₃_bd u I : _ → ℂ) z =
        (χ₃ z : ℂ) * (u I : _ → ℂ) z :=
    ae_all_iff.2 fun I ↦ cutoffL2Form_apply_ae hχ₃_cont hχ₃_bd u I
  filter_upwards [dbarContract_apply_ae hχ_sm hχ_cpt u J,
    dbarContract_apply_ae hχ_sm hχ_cpt (cutoffL2Form Ω χ₃ hχ₃_cont hχ₃_bd u) J,
    hae_all] with z hz1 hz2 hcut
  rw [hz1, hz2]
  refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases h : removeOrderEmb I r = J
  · simp only [h, ↓reduceIte, hcut I]
    by_cases hmem : z ∈ tsupport χ
    · rw [h1 z hmem, Complex.ofReal_one, one_mul]
    · have hzero : dbarCoord χC (I r) z = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦
          hmem (hχC_ts (tsupport_dbarCoord_subset (I r) hm))
      simp [χC, hzero]
  · simp [h]

private lemma norm_dbarWedge_le {n q : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : L2DolbeaultForm n q Ω, ‖dbarWedge Ω χ hχ_sm hχ_cpt u‖ ≤ C * ‖u‖ := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_dbarCoord hχ_sm hχ_cpt
  let N₁ : ℕ := Fintype.card (Fin (q + 1) ↪o Fin n)
  let C : ℝ := Real.sqrt (N₁ : ℝ) * ((q + 1 : ℕ) : ℝ) * M
  refine ⟨C, by positivity, fun u ↦ ?_⟩
  have hcomp (I : Fin (q + 1) ↪o Fin n) :
      ‖dbarWedge Ω χ hχ_sm hχ_cpt u I‖ ≤ ((q + 1 : ℕ) : ℝ) * M * ‖u‖ := by
    have hmem_r (r : Fin (q + 1)) :
        MemLp (fun z ↦ (-1 : ℂ) ^ (r : ℕ) * dbarCoord (fun w ↦ (χ w : ℂ)) (I r) z *
          (u (removeOrderEmb I r) : _ → ℂ) z) 2 (volume.restrict Ω) := by
      have hχC_sm : ContDiff ℝ ∞ (fun w ↦ (χ w : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp hχ_sm
      have hcont : Continuous fun z ↦ (-1 : ℂ) ^ (r : ℕ) *
          dbarCoord (fun w ↦ (χ w : ℂ)) (I r) z :=
        continuous_const.mul (continuous_dbarCoord_of_contDiff hχC_sm (I r))
      refine MemLp.of_le_mul (c := M) (Lp.memLp (u (removeOrderEmb I r)))
        (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (u (removeOrderEmb I r))))
        (.of_forall fun z ↦ ?_)
      change ‖(-1 : ℂ) ^ (r : ℕ) * dbarCoord (fun w ↦ (χ w : ℂ)) (I r) z *
          (u (removeOrderEmb I r) : _ → ℂ) z‖ ≤
        M * ‖(u (removeOrderEmb I r) : _ → ℂ) z‖
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_right (hM (I r) z) (norm_nonneg _)
    have heq : dbarWedge Ω χ hχ_sm hχ_cpt u I =
        ∑ r : Fin (q + 1), (hmem_r r).toLp _ := by
      apply Lp.ext
      have hae_sum : ((∑ r : Fin (q + 1), (hmem_r r).toLp _ : Lp ℂ 2 (volume.restrict Ω)) :
          _ → ℂ) =ᵐ[volume.restrict Ω] fun z ↦ ∑ r : Fin (q + 1),
            (-1 : ℂ) ^ (r : ℕ) * dbarCoord (fun w ↦ (χ w : ℂ)) (I r) z *
              (u (removeOrderEmb I r) : _ → ℂ) z := by
        have h1 := lp_coeFn_sum_finset Finset.univ (fun r : Fin (q + 1) ↦ (hmem_r r).toLp _)
        have h2 : ∀ᵐ z ∂(volume.restrict Ω), ∀ r : Fin (q + 1),
            ((hmem_r r).toLp _ : _ → ℂ) z =
              (-1 : ℂ) ^ (r : ℕ) * dbarCoord (fun w ↦ (χ w : ℂ)) (I r) z *
                (u (removeOrderEmb I r) : _ → ℂ) z :=
          ae_all_iff.2 fun r ↦ (hmem_r r).coeFn_toLp
        filter_upwards [h1, h2] with z hz1 hz2
        rw [hz1]
        exact Finset.sum_congr rfl fun r _ ↦ hz2 r
      exact (dbarWedge_apply_ae hχ_sm hχ_cpt u I).trans hae_sum.symm
    rw [heq]
    calc ‖∑ r : Fin (q + 1), (hmem_r r).toLp _‖
        ≤ ∑ r : Fin (q + 1), ‖(hmem_r r).toLp _‖ := norm_sum_le _ _
      _ ≤ ∑ _r : Fin (q + 1), M * ‖u‖ := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hnorm_le : ‖(hmem_r r).toLp _‖ ≤ M * ‖u (removeOrderEmb I r)‖ := by
            rw [Lp.norm_def, Lp.norm_def]
            have he : eLpNorm ((hmem_r r).toLp _ : _ → ℂ) 2 (volume.restrict Ω) ≤
                ENNReal.ofReal M *
                  eLpNorm (u (removeOrderEmb I r) : _ → ℂ) 2 (volume.restrict Ω) := by
              calc eLpNorm ((hmem_r r).toLp _ : _ → ℂ) 2 (volume.restrict Ω)
                  = eLpNorm (fun z ↦ (-1 : ℂ) ^ (r : ℕ) *
                      dbarCoord (fun w ↦ (χ w : ℂ)) (I r) z *
                      (u (removeOrderEmb I r) : _ → ℂ) z) 2 (volume.restrict Ω) :=
                    eLpNorm_congr_ae (hmem_r r).coeFn_toLp
                _ ≤ eLpNorm (M • (u (removeOrderEmb I r) : _ → ℂ)) 2
                      (volume.restrict Ω) := by
                    refine eLpNorm_mono (hmem_r r).aestronglyMeasurable fun z ↦ ?_
                    change ‖(-1 : ℂ) ^ (r : ℕ) * dbarCoord (fun w ↦ (χ w : ℂ)) (I r) z *
                        (u (removeOrderEmb I r) : _ → ℂ) z‖ ≤
                      ‖M • (u (removeOrderEmb I r) : _ → ℂ) z‖
                    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
                      norm_smul, Real.norm_of_nonneg hM0]
                    exact mul_le_mul_of_nonneg_right (hM (I r) z) (norm_nonneg _)
                _ = ENNReal.ofReal M *
                      eLpNorm (u (removeOrderEmb I r) : _ → ℂ) 2 (volume.restrict Ω) := by
                    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hM0]
            have hfin : ENNReal.ofReal M *
                eLpNorm (u (removeOrderEmb I r) : _ → ℂ) 2 (volume.restrict Ω) ≠ ⊤ :=
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)
            calc (eLpNorm ((hmem_r r).toLp _ : _ → ℂ) 2 (volume.restrict Ω)).toReal
                ≤ (ENNReal.ofReal M *
                    eLpNorm (u (removeOrderEmb I r) : _ → ℂ) 2 (volume.restrict Ω)).toReal :=
                  ENNReal.toReal_mono hfin he
              _ = M * (eLpNorm (u (removeOrderEmb I r) : _ → ℂ) 2
                    (volume.restrict Ω)).toReal := by
                  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0]
          exact hnorm_le.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u _) hM0)
      _ = ((q + 1 : ℕ) : ℝ) * M * ‖u‖ := by
          simp [Finset.sum_const, Finset.card_univ, mul_assoc]
  have hsq : ‖dbarWedge Ω χ hχ_sm hχ_cpt u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ I : Fin (q + 1) ↪o Fin n, ‖dbarWedge Ω χ hχ_sm hχ_cpt u I‖ ^ 2
        ≤ ∑ _I : Fin (q + 1) ↪o Fin n, (((q + 1 : ℕ) : ℝ) * M * ‖u‖) ^ 2 :=
          Finset.sum_le_sum fun I _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp I) 2
      _ = (N₁ : ℝ) * (((q + 1 : ℕ) : ℝ) * M * ‖u‖) ^ 2 := by
          simp [N₁, Finset.sum_const, Finset.card_univ]
      _ = (C * ‖u‖) ^ 2 := by
          simp only [C, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N₁)]
          ring
  nlinarith [norm_nonneg (dbarWedge Ω χ hχ_sm hχ_cpt u), mul_nonneg (show 0 ≤ C by positivity)
    (norm_nonneg u)]

private lemma norm_dbarContract_le {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    {χ : EuclideanSpace ℂ (Fin n) → ℝ} (hχ_sm : ContDiff ℝ ∞ χ)
    (hχ_cpt : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ u : L2DolbeaultForm n (k + 1) Ω,
        ‖dbarContract Ω χ hχ_sm hχ_cpt u‖ ≤ C * ‖u‖ := by
  obtain ⟨C, hC0, hC⟩ := norm_dbarWedge_le (q := k) (Ω := Ω) hχ_sm hχ_cpt
  refine ⟨C, hC0, fun u ↦ ?_⟩
  by_cases h0 : dbarContract Ω χ hχ_sm hχ_cpt u = 0
  · rw [h0, norm_zero]; positivity
  · have hpos : 0 < ‖dbarContract Ω χ hχ_sm hχ_cpt u‖ := norm_pos_iff.2 h0
    have h1 : ‖dbarContract Ω χ hχ_sm hχ_cpt u‖ ^ 2 ≤
        (C * ‖u‖) * ‖dbarContract Ω χ hχ_sm hχ_cpt u‖ := by
      have hinn := inner_dbarWedge_eq_inner_dbarContract hχ_sm hχ_cpt
        (dbarContract Ω χ hχ_sm hχ_cpt u) u
      calc ‖dbarContract Ω χ hχ_sm hχ_cpt u‖ ^ 2
          = (⟪dbarContract Ω χ hχ_sm hχ_cpt u,
              dbarContract Ω χ hχ_sm hχ_cpt u⟫_ℂ).re := by
            rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]
        _ = (⟪dbarWedge Ω χ hχ_sm hχ_cpt
              (dbarContract Ω χ hχ_sm hχ_cpt u), u⟫_ℂ).re := by
            rw [← hinn]
        _ ≤ ‖dbarWedge Ω χ hχ_sm hχ_cpt
              (dbarContract Ω χ hχ_sm hχ_cpt u)‖ * ‖u‖ :=
            (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ (C * ‖dbarContract Ω χ hχ_sm hχ_cpt u‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
        _ = (C * ‖u‖) * ‖dbarContract Ω χ hχ_sm hχ_cpt u‖ := by ring
    nlinarith

end CutoffCommutators

/-! ### Main Proof of Catlin–Fu–Straube Compactness -/

section MainProof

private lemma dbarNeumann_M_est {E_B R₀ ε M : ℝ}
    (hEB : 0 < E_B) (hR₀ : 0 < R₀) (hε : 0 < ε)
    (hM : M = 4 * E_B * (3 * R₀) ^ 2 / ((ε / 3) ^ 2 / 2) + 1) :
    0 < M ∧ 2 * E_B * M⁻¹ * (3 * R₀) ^ 2 < (ε / 3) ^ 2 / 2 := by
  have hden : 0 < (ε / 3) ^ 2 / 2 := by positivity
  have hM_pos : 0 < M := by rw [hM]; positivity
  refine ⟨hM_pos, ?_⟩
  have h1 : 4 * E_B * (3 * R₀) ^ 2 / ((ε / 3) ^ 2 / 2) < M := by
    rw [hM]; exact lt_add_one _
  have h1' : 4 * E_B * (3 * R₀) ^ 2 < M * ((ε / 3) ^ 2 / 2) := (div_lt_iff₀ hden).1 h1
  have hpos_num : 0 < 2 * E_B * (3 * R₀) ^ 2 := by positivity
  have h2 : 2 * E_B * (3 * R₀) ^ 2 < ((ε / 3) ^ 2 / 2) * M := by linarith only [h1', hpos_num]
  calc 2 * E_B * M⁻¹ * (3 * R₀) ^ 2
      = (2 * E_B * (3 * R₀) ^ 2) / M := by ring
    _ < (ε / 3) ^ 2 / 2 := (div_lt_iff₀ hM_pos).2 h2

private lemma dbarNeumann_eta_sq_est {E_B δ₀ R₀ ε η : ℝ}
    (hEB : 0 < E_B) (hδ₀ : 0 < δ₀) (hR₀ : 0 < R₀) (hε : 0 < ε) (hη : 0 < η)
    (hη_le : η ≤ Real.sqrt ((ε / 3) ^ 4 / (8 * E_B * δ₀⁻¹ * (3 * R₀) ^ 2 + 1))) :
    2 * (2 * E_B * δ₀⁻¹) * η ^ 2 * (3 * R₀) ^ 2 < (ε / 3) ^ 4 / 2 := by
  have hden : 0 < 8 * E_B * δ₀⁻¹ * (3 * R₀) ^ 2 + 1 := by positivity
  have hsq : η ^ 2 ≤ (ε / 3) ^ 4 / (8 * E_B * δ₀⁻¹ * (3 * R₀) ^ 2 + 1) := by
    calc η ^ 2
        ≤ (Real.sqrt ((ε / 3) ^ 4 / (8 * E_B * δ₀⁻¹ * (3 * R₀) ^ 2 + 1))) ^ 2 :=
          pow_le_pow_left₀ hη.le hη_le 2
      _ = (ε / 3) ^ 4 / (8 * E_B * δ₀⁻¹ * (3 * R₀) ^ 2 + 1) :=
          Real.sq_sqrt (by positivity)
  have h1 : (8 * E_B * δ₀⁻¹ * (3 * R₀) ^ 2 + 1) * η ^ 2 ≤ (ε / 3) ^ 4 :=
    (le_div_iff₀' hden).1 hsq
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have h2 : 8 * E_B * δ₀⁻¹ * (3 * R₀) ^ 2 * η ^ 2 < (ε / 3) ^ 4 := by
    linarith only [h1, hη2]
  linarith only [h2]

private lemma dbarNeumann_d1_algebra {x g v t E_B M δ₀ R₀ ε η : ℝ}
    (hx0 : 0 ≤ x) (hv0 : 0 ≤ v) (ht0 : 0 ≤ t)
    (hEB : 0 < E_B) (hM : 0 < M) (hδ₀ : 0 < δ₀) (hε : 0 < ε)
    (hg_sq : g ^ 2 ≤ (2 * E_B * M⁻¹) * x ^ 2 + (2 * E_B * δ₀⁻¹) * t ^ 2)
    (hx_le : x ^ 2 ≤ g * v)
    (hv_le : v ≤ 3 * R₀) (ht_le : t ≤ η)
    (hM_est : 2 * E_B * M⁻¹ * (3 * R₀) ^ 2 < (ε / 3) ^ 2 / 2)
    (hη_est : 2 * (2 * E_B * δ₀⁻¹) * η ^ 2 * (3 * R₀) ^ 2 < (ε / 3) ^ 4 / 2) :
    x < ε / 3 := by
  have h4 : (x ^ 2) ^ 2 ≤
      ((2 * E_B * M⁻¹) * v ^ 2) * (x ^ 2) + ((2 * E_B * δ₀⁻¹) * t ^ 2 * v ^ 2) := by
    calc (x ^ 2) ^ 2
        ≤ (g * v) ^ 2 := pow_le_pow_left₀ (sq_nonneg x) hx_le 2
      _ = g ^ 2 * v ^ 2 := mul_pow g v 2
      _ ≤ ((2 * E_B * M⁻¹) * x ^ 2 + (2 * E_B * δ₀⁻¹) * t ^ 2) * v ^ 2 :=
          mul_le_mul_of_nonneg_right hg_sq (sq_nonneg v)
      _ = ((2 * E_B * M⁻¹) * v ^ 2) * (x ^ 2) +
          ((2 * E_B * δ₀⁻¹) * t ^ 2 * v ^ 2) := by ring
  have hX4 : (x ^ 2) ^ 2 ≤
      ((2 * E_B * M⁻¹) * v ^ 2) ^ 2 + 2 * ((2 * E_B * δ₀⁻¹) * t ^ 2 * v ^ 2) := by
    nlinarith only [h4, sq_nonneg (x ^ 2 - (2 * E_B * M⁻¹) * v ^ 2)]
  have hv_sq : v ^ 2 ≤ (3 * R₀) ^ 2 := pow_le_pow_left₀ hv0 hv_le 2
  have hterm1 : ((2 * E_B * M⁻¹) * v ^ 2) ^ 2 < (ε / 3) ^ 4 / 4 := by
    have h1 : (2 * E_B * M⁻¹) * v ^ 2 < (ε / 3) ^ 2 / 2 :=
      (mul_le_mul_of_nonneg_left hv_sq (by positivity)).trans_lt hM_est
    have h2 : ((2 * E_B * M⁻¹) * v ^ 2) ^ 2 < ((ε / 3) ^ 2 / 2) ^ 2 :=
      pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    have heq : ((ε / 3) ^ 2 / 2) ^ 2 = (ε / 3) ^ 4 / 4 := by ring
    linarith only [h2, heq]
  have hterm2 : 2 * ((2 * E_B * δ₀⁻¹) * t ^ 2 * v ^ 2) < (ε / 3) ^ 4 / 2 := by
    have ht_sq : t ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ ht0 ht_le 2
    have ha : t ^ 2 * v ^ 2 ≤ η ^ 2 * (3 * R₀) ^ 2 :=
      mul_le_mul ht_sq hv_sq (sq_nonneg v) (sq_nonneg η)
    have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * (2 * E_B * δ₀⁻¹) by positivity)
    have h1 : 2 * ((2 * E_B * δ₀⁻¹) * t ^ 2 * v ^ 2) ≤
        2 * (2 * E_B * δ₀⁻¹) * η ^ 2 * (3 * R₀) ^ 2 := by
      linarith only [hb]
    exact h1.trans_lt hη_est
  have h4eq : ((ε / 3) ^ 2) ^ 2 = (ε / 3) ^ 4 := by ring
  have hpos4 : 0 < (ε / 3) ^ 4 := by positivity
  have hx4 : (x ^ 2) ^ 2 < ((ε / 3) ^ 2) ^ 2 := by
    linarith only [hX4, hterm1, hterm2, h4eq, hpos4]
  have hx2 : x ^ 2 < (ε / 3) ^ 2 := by nlinarith only [hx4, sq_nonneg x, hε]
  nlinarith only [hx2, hx0, hε]

private lemma totallyBounded_prod_set {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {s : Set α} {t : Set β} (hs : TotallyBounded s) (ht : TotallyBounded t) :
    TotallyBounded (s ×ˢ t) := by
  rw [Metric.totallyBounded_iff] at hs ht ⊢
  intro δ hδ
  obtain ⟨F₁, hF₁, hc₁⟩ := hs δ hδ
  obtain ⟨F₂, hF₂, hc₂⟩ := ht δ hδ
  refine ⟨F₁ ×ˢ F₂, hF₁.prod hF₂, fun p hp ↦ ?_⟩
  have h1 := hc₁ hp.1
  have h2 := hc₂ hp.2
  rw [Set.mem_iUnion₂] at h1 h2 ⊢
  obtain ⟨x, hxF, hx⟩ := h1
  obtain ⟨y, hyF, hy⟩ := h2
  exact ⟨(x, y), ⟨hxF, hyF⟩, Metric.mem_ball.2 (max_lt hx hy)⟩

private lemma dbarNeumann_d2_lt {n k : ℕ} {Ω K : Set (EuclideanSpace ℂ (Fin n))}
    {B δ₀ M R₀ ε : ℝ} {ρ χ₁ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hΩ : IsPseudoconvex Ω) (hK_cpt : IsCompact K) (hK_sub : K ⊆ Ω)
    (hδ₀ : 0 < δ₀) (hM_pos : 0 < M) (hε : 0 < ε)
    (hρ_c2 : ContDiffOn ℝ 2 ρ Ω) (hρ_bd : ∀ z ∈ Ω, 0 ≤ ρ z ∧ ρ z ≤ B)
    (hcurv_all : ∀ m : ℕ, k + 1 ≤ m → m ≤ n →
      ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ), ∀ z ∈ (piEquiv n) '' Ω,
        δ₀ * ∑ I ∈ Finset.powersetCard m Finset.univ, ‖g I z‖ ^ 2 ≤
          ∑ K' ∈ Finset.powersetCard (m - 1) Finset.univ,
            ((leviForm (ρ ∘ (piEquiv n).symm) z (signedFormSlice g K' z))
              (signedFormSlice g K' z)).re)
    (hcurv_out : ∀ m : ℕ, k + 1 ≤ m → m ≤ n →
      ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ), ∀ z ∈ (piEquiv n) '' (Ω \ K),
        M * ∑ I ∈ Finset.powersetCard m Finset.univ, ‖g I z‖ ^ 2 ≤
          ∑ K' ∈ Finset.powersetCard (m - 1) Finset.univ,
            ((leviForm (ρ ∘ (piEquiv n).symm) z (signedFormSlice g K' z))
              (signedFormSlice g K' z)).re)
    (hχ₁_sm : ContDiff ℝ ∞ χ₁) (hχ₁_cpt : HasCompactSupport χ₁)
    (hχ₁_bd : ∃ C : ℝ, ∀ z, ‖χ₁ z‖ ≤ C)
    (hχ₁_one_nhds : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, χ₁ y = 1)
    {Z : Submodule ℂ (L2DolbeaultForm n (k + 1) Ω)}
    (hZ_iff : ∀ u, u ∈ Z ↔ HasL2WeakDbar Ω u 0)
    {d d' d₁ : L2DolbeaultForm n (k + 1) Ω} {w_d : L2DolbeaultForm n (k + 2) Ω}
    (hd₁_Z : d₁ ∈ Z) (hd₂_orth : d' - d₁ ∈ Zᗮ)
    (hw' : HasL2WeakDbar Ω d'
      (w_d - cutoffL2Form Ω χ₁ hχ₁_sm.continuous hχ₁_bd w_d -
        dbarWedge Ω χ₁ hχ₁_sm hχ₁_cpt d))
    (hw'_le : ‖w_d - cutoffL2Form Ω χ₁ hχ₁_sm.continuous hχ₁_bd w_d -
      dbarWedge Ω χ₁ hχ₁_sm hχ₁_cpt d‖ ≤ 3 * R₀)
    (hM_est : 2 * Real.exp B * M⁻¹ * (3 * R₀) ^ 2 < (ε / 3) ^ 2 / 2) :
    ‖d' - d₁‖ < ε / 3 := by
  let d₂ := d' - d₁
  let cw_d := cutoffL2Form Ω χ₁ hχ₁_sm.continuous hχ₁_bd w_d
  let w' := w_d - cw_d - dbarWedge Ω χ₁ hχ₁_sm hχ₁_cpt d
  by_cases hkn : k + 2 ≤ n
  · have hw'_cl : HasL2WeakDbar Ω w' 0 := hasL2WeakDbar_zero_of_hasL2WeakDbar hw'
    obtain ⟨h, hh_dbar, hh_norm⟩ := exists_l2WeakDbar_of_two_region_weight
      (q := k + 1) hΩ hK_cpt hK_sub hδ₀ hM_pos hρ_c2 hρ_bd
      (hcurv_all (k + 2) (by omega) hkn) (hcurv_out (k + 2) (by omega) hkn) hw'_cl
    have hw'_K_zero (I : Fin (k + 2) ↪o Fin n) :
        ∫ z in K, ‖(w' I : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ^ 2 = 0 := by
      have hae_K : (fun z ↦ ‖(w' I : EuclideanSpace ℂ (Fin n) → ℂ) z‖ ^ 2) =ᵐ[
          volume.restrict K] fun _ ↦ (0 : ℝ) := by
        have hae_Ω : (fun z ↦ (w' I : _ → ℂ) z) =ᵐ[volume.restrict Ω]
            fun z ↦ (w_d I : _ → ℂ) z - (χ₁ z : ℂ) * (w_d I : _ → ℂ) z -
              ∑ r : Fin (k + 2), (-1 : ℂ) ^ (r : ℕ) *
                dbarCoord (fun y ↦ (χ₁ y : ℂ)) (I r) z *
                (d (removeOrderEmb I r) : _ → ℂ) z := by
          filter_upwards [
            Lp.coeFn_sub (w_d I - cw_d I) (dbarWedge Ω χ₁ hχ₁_sm hχ₁_cpt d I),
            Lp.coeFn_sub (w_d I) (cw_d I),
            cutoffL2Form_apply_ae hχ₁_sm.continuous hχ₁_bd w_d I,
            dbarWedge_apply_ae hχ₁_sm hχ₁_cpt d I] with z hs1 hs2 hcut hdw
          have h1 : (w' I : _ → ℂ) z =
              ((w_d I - cw_d I : Lp ℂ 2 _) : _ → ℂ) z -
                (dbarWedge Ω χ₁ hχ₁_sm hχ₁_cpt d I : _ → ℂ) z := hs1
          have h2 : ((w_d I - cw_d I : Lp ℂ 2 _) : _ → ℂ) z =
              (w_d I : _ → ℂ) z - (cw_d I : _ → ℂ) z := hs2
          rw [h1, h2, hcut, hdw]
        have hae_K' := ae_restrict_of_ae_restrict_of_subset hK_sub hae_Ω
        filter_upwards [hae_K', ae_restrict_mem hK_cpt.measurableSet] with z hz hzK
        rw [hz]
        have h1_nhds := hχ₁_one_nhds z hzK
        have h1_z : χ₁ z = 1 := h1_nhds.self_of_nhds
        have hdbar0 (r : Fin (k + 2)) : dbarCoord (fun y ↦ (χ₁ y : ℂ)) (I r) z = 0 := by
          have hC_eq : (fun y ↦ (χ₁ y : ℂ)) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) :=
            h1_nhds.mono fun y hy ↦ by simp [hy]
          have hfd0 : fderiv ℝ (fun y ↦ (χ₁ y : ℂ)) z = 0 := by
            rw [hC_eq.fderiv_eq]; exact fderiv_const_apply (1 : ℂ)
          simp [dbarCoord_def, TauCeti.conjWirtingerDeriv_apply, hfd0]
        simp [h1_z, hdbar0]
      rw [integral_congr_ae hae_K, integral_zero]
    have hh_sq : ‖h‖ ^ 2 ≤ 2 * Real.exp B * M⁻¹ * (3 * R₀) ^ 2 := by
      simp_rw [hw'_K_zero, Finset.sum_const_zero, mul_zero, add_zero] at hh_norm
      have hw'_sq : ‖w'‖ ^ 2 ≤ (3 * R₀) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hw'_le 2
      calc ‖h‖ ^ 2 ≤ 2 * Real.exp B * (M⁻¹ * ‖w'‖ ^ 2) := hh_norm
        _ = 2 * Real.exp B * M⁻¹ * ‖w'‖ ^ 2 := by ring
        _ ≤ 2 * Real.exp B * M⁻¹ * (3 * R₀) ^ 2 :=
            mul_le_mul_of_nonneg_left hw'_sq (by positivity)
    have hd₂_le_h : ‖d₂‖ ≤ ‖h‖ := by
      have hsub_Z : d₂ - h ∈ Z := by
        rw [hZ_iff]
        have h1 : HasL2WeakDbar Ω (d' - d₁) w' := by
          simpa [w', cw_d] using hw'.sub ((hZ_iff d₁).1 hd₁_Z)
        simpa [d₂] using h1.sub hh_dbar
      have h0 : ⟪d₂ - h, d₂⟫_ℂ = 0 :=
        (Z.mem_orthogonal d₂).1 hd₂_orth (d₂ - h) hsub_Z
      have hle : ‖d₂‖ ^ 2 ≤ ‖h‖ * ‖d₂‖ := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ) d₂, RCLike.re_to_complex,
          show ⟪d₂, d₂⟫_ℂ = ⟪h, d₂⟫_ℂ by rwa [inner_sub_left, sub_eq_zero] at h0]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm h d₂)
      by_cases hd₂0 : ‖d₂‖ = 0
      · rw [hd₂0]; exact norm_nonneg h
      · have hpos : 0 < ‖d₂‖ := lt_of_le_of_ne (norm_nonneg d₂) (Ne.symm hd₂0)
        nlinarith only [hle, hpos]
    have hd₂_sq : ‖d₂‖ ^ 2 < (ε / 3) ^ 2 := by
      have h1 : ‖d₂‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd₂_le_h 2
      have hpos : 0 < (ε / 3) ^ 2 := by positivity
      linarith only [h1, hh_sq, hM_est, hpos]
    nlinarith only [hd₂_sq, norm_nonneg d₂, hε]
  · have hempty : IsEmpty (Fin (k + 2) ↪o Fin n) :=
      ⟨fun I ↦ hkn (by
        have hle := Fintype.card_le_of_injective I I.injective
        simpa using hle)⟩
    have hw'_zero : w' = 0 := by ext1 I; exact (hempty.false I).elim
    have hd'_Z : d' ∈ Z := by rw [hZ_iff, ← hw'_zero]; exact hw'
    have hd₂_zero : d₂ = 0 := by
      have h0 : ⟪d', d₂⟫_ℂ = 0 := (Z.mem_orthogonal d₂).1 hd₂_orth d' hd'_Z
      have h1 : ⟪d₁, d₂⟫_ℂ = 0 := (Z.mem_orthogonal d₂).1 hd₂_orth d₁ hd₁_Z
      have h2 : ⟪d₂, d₂⟫_ℂ = 0 := by
        change ⟪d' - d₁, d₂⟫_ℂ = 0
        rw [inner_sub_left, h0, h1, sub_self]
      exact inner_self_eq_zero.1 h2
    rw [show d' - d₁ = d₂ from rfl, hd₂_zero, norm_zero]; positivity

private lemma dbarNeumann_d1_lt {n k : ℕ} {Ω K : Set (EuclideanSpace ℂ (Fin n))}
    {B δ₀ M R₀ ε η : ℝ} {ρ χ₁ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hΩ : IsPseudoconvex Ω) (hK_cpt : IsCompact K) (hK_sub : K ⊆ Ω)
    (hδ₀ : 0 < δ₀) (hM_pos : 0 < M) (hε : 0 < ε)
    (hρ_c2 : ContDiffOn ℝ 2 ρ Ω) (hρ_bd : ∀ z ∈ Ω, 0 ≤ ρ z ∧ ρ z ≤ B)
    (hcurv_all : ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ), ∀ z ∈ (piEquiv n) '' Ω,
      δ₀ * ∑ I ∈ Finset.powersetCard (k + 1) Finset.univ, ‖g I z‖ ^ 2 ≤
        ∑ K' ∈ Finset.powersetCard k Finset.univ,
          ((leviForm (ρ ∘ (piEquiv n).symm) z (signedFormSlice g K' z))
            (signedFormSlice g K' z)).re)
    (hcurv_out : ∀ (g : Finset (Fin n) → (Fin n → ℂ) → ℂ),
      ∀ z ∈ (piEquiv n) '' (Ω \ K),
      M * ∑ I ∈ Finset.powersetCard (k + 1) Finset.univ, ‖g I z‖ ^ 2 ≤
        ∑ K' ∈ Finset.powersetCard k Finset.univ,
          ((leviForm (ρ ∘ (piEquiv n).symm) z (signedFormSlice g K' z))
            (signedFormSlice g K' z)).re)
    (hχ₁_cont : Continuous χ₁) (hχ₁_bd : ∃ C : ℝ, ∀ z, ‖χ₁ z‖ ≤ C)
    (hχ₁_one_nhds : ∀ z ∈ K, ∀ᶠ y in 𝓝 z, χ₁ y = 1)
    {d₁ : L2DolbeaultForm n (k + 1) Ω} {v' : L2DolbeaultForm n k Ω}
    (hd₁_cl : HasL2WeakDbar Ω d₁ 0) (hd₁_adj : HasL2DbarAdjointPrev Ω d₁ v')
    (hv'_le : ‖v'‖ ≤ 3 * R₀)
    (hcd₁_le : ‖cutoffL2Form Ω χ₁ hχ₁_cont hχ₁_bd d₁‖ ≤ η)
    (hM_est : 2 * Real.exp B * M⁻¹ * (3 * R₀) ^ 2 < (ε / 3) ^ 2 / 2)
    (hη_est : 2 * (2 * Real.exp B * δ₀⁻¹) * η ^ 2 * (3 * R₀) ^ 2 < (ε / 3) ^ 4 / 2) :
    ‖d₁‖ < ε / 3 := by
  let cd₁ := cutoffL2Form Ω χ₁ hχ₁_cont hχ₁_bd d₁
  obtain ⟨g, hg_dbar, hg_norm⟩ := exists_l2WeakDbar_of_two_region_weight
    (q := k) hΩ hK_cpt hK_sub hδ₀ hM_pos hρ_c2 hρ_bd hcurv_all hcurv_out hd₁_cl
  have hK_le : ∑ I : Fin (k + 1) ↪o Fin n,
      ∫ z in K, ‖(d₁ I : _ → ℂ) z‖ ^ 2 ≤ ‖cd₁‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun I _ ↦ ?_
    have hcomp_sq : ‖cd₁ I‖ ^ 2 = ∫ z in Ω, ‖(cd₁ I : _ → ℂ) z‖ ^ 2 := by
      have h1 : RCLike.re (∫ z in Ω, ⟪(cd₁ I : _ → ℂ) z, (cd₁ I : _ → ℂ) z⟫_ℂ) =
          ∫ z in Ω, RCLike.re ⟪(cd₁ I : _ → ℂ) z, (cd₁ I : _ → ℂ) z⟫_ℂ :=
        (integral_re (L2.integrable_inner (𝕜 := ℂ) (cd₁ I) (cd₁ I))).symm
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, h1]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      exact inner_self_eq_norm_sq _
    rw [hcomp_sq]
    have hae_K : (fun z ↦ ‖(d₁ I : _ → ℂ) z‖ ^ 2) =ᵐ[volume.restrict K]
        fun z ↦ ‖(cd₁ I : _ → ℂ) z‖ ^ 2 := by
      have hae_Ω := cutoffL2Form_apply_ae hχ₁_cont hχ₁_bd d₁ I
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hK_sub hae_Ω,
        ae_restrict_mem hK_cpt.measurableSet] with z hz hzK
      rw [hz, (hχ₁_one_nhds z hzK).self_of_nhds, Complex.ofReal_one, one_mul]
    rw [integral_congr_ae hae_K]
    exact setIntegral_mono_set (Lp.memLp (cd₁ I)).norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _) (ae_of_all _ fun _ hz ↦ hK_sub hz)
  have hg_sq : ‖g‖ ^ 2 ≤
      (2 * Real.exp B * M⁻¹) * ‖d₁‖ ^ 2 +
      (2 * Real.exp B * δ₀⁻¹) * ‖cd₁‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hK_le (inv_nonneg.2 hδ₀.le)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_left h1 (M⁻¹ * ‖d₁‖ ^ 2))
      (show 0 ≤ 2 * Real.exp B by positivity)
    linarith only [hg_norm, h2]
  have hd₁_sq_le : ‖d₁‖ ^ 2 ≤ ‖g‖ * ‖v'‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) d₁, RCLike.re_to_complex,
      (hasL2DbarAdjointPrev_iff.1 hd₁_adj) g d₁ hg_dbar]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm g v')
  exact dbarNeumann_d1_algebra (norm_nonneg d₁) (norm_nonneg v') (norm_nonneg cd₁)
    (Real.exp_pos B) hM_pos hδ₀ hε hg_sq hd₁_sq_le hv'_le hcd₁_le hM_est hη_est

private lemma totallyBounded_T2_image {n k : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_open : IsOpen Ω) {χ₁ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hχ₁_sm : ContDiff ℝ ∞ χ₁) (hχ₁_cpt : HasCompactSupport χ₁)
    (hχ₁_sub : tsupport χ₁ ⊆ Ω) (hχ₁_01 : ∀ z, 0 ≤ χ₁ z ∧ χ₁ z ≤ 1)
    (hχ₁_bd : ∃ C : ℝ, ∀ z, ‖χ₁ z‖ ≤ C)
    {C₀ C₂ : ℝ} (hC₂_nn : 0 ≤ C₂)
    (hC₂ : ∀ u : L2DolbeaultForm n (k + 1) Ω,
      ‖dbarContract Ω χ₁ hχ₁_sm hχ₁_cpt u‖ ≤ C₂ * ‖u‖)
    {S : Set (L2DolbeaultForm n (k + 1) Ω)}
    (hS_bd : ∀ u ∈ S, u ∈ dbarNeumannFormDomain Ω (k + 1) ∧
      ‖u‖ ^ 2 + dbarNeumannQuadForm Ω u ≤ C₀)
    (P_Z : L2DolbeaultForm n (k + 1) Ω →L[ℂ] L2DolbeaultForm n (k + 1) Ω)
    (hPZ_mem : ∀ u, HasL2WeakDbar Ω (P_Z u) 0)
    (hPZ_norm : ∀ u, ‖P_Z u‖ ≤ ‖u‖)
    (hPZ_adj : ∀ {u : L2DolbeaultForm n (k + 1) Ω} {v : L2DolbeaultForm n k Ω},
      HasL2DbarAdjointPrev Ω u v → HasL2DbarAdjointPrev Ω (P_Z u) v) :
    TotallyBounded
      ((fun u ↦ cutoffL2Form Ω χ₁ hχ₁_sm.continuous hχ₁_bd
        (P_Z (u - cutoffL2Form Ω χ₁ hχ₁_sm.continuous hχ₁_bd u))) '' S) := by
  let T₁ (u : L2DolbeaultForm n (k + 1) Ω) :=
    cutoffL2Form Ω χ₁ hχ₁_sm.continuous hχ₁_bd u
  let S' : Set (L2DolbeaultForm n (k + 1) Ω) := (fun u ↦ P_Z (u - T₁ u)) '' S
  let C' : ℝ := 4 * C₀ + (2 * Real.sqrt C₀ + C₂ * Real.sqrt C₀) ^ 2
  have hS'_bd : ∀ a ∈ S', a ∈ dbarNeumannFormDomain Ω (k + 1) ∧
      ‖a‖ ^ 2 + dbarNeumannQuadForm Ω a ≤ C' := by
    rintro a ⟨u, huS, rfl⟩
    obtain ⟨hu_dom, hu_en⟩ := hS_bd u huS
    obtain ⟨⟨w_u, hw_u⟩, ⟨v_u, hv_u⟩⟩ := mem_dbarNeumannFormDomain_succ_iff.1 hu_dom
    have hQ_u : dbarNeumannQuadForm Ω u = ‖w_u‖ ^ 2 + ‖v_u‖ ^ 2 :=
      dbarNeumannQuadForm_succ_eq hΩ_open hw_u hv_u
    have hu2 : ‖u‖ ^ 2 ≤ C₀ := by
      linarith only [hu_en, dbarNeumannQuadForm_nonneg Ω u]
    have hu_le : ‖u‖ ≤ Real.sqrt C₀ :=
      (Real.sqrt_sq (norm_nonneg u)).symm.le.trans (Real.sqrt_le_sqrt hu2)
    have hv_le : ‖v_u‖ ≤ Real.sqrt C₀ := by
      have h1 : ‖v_u‖ ^ 2 ≤ C₀ := by
        linarith only [hu_en, hQ_u, sq_nonneg ‖u‖, sq_nonneg ‖w_u‖]
      exact (Real.sqrt_sq (norm_nonneg v_u)).symm.le.trans (Real.sqrt_le_sqrt h1)
    let cv := cutoffL2Form Ω χ₁ hχ₁_sm.continuous hχ₁_bd v_u
    have hv_sub : HasL2DbarAdjointPrev Ω (u - T₁ u)
        (v_u - cv + dbarContract Ω χ₁ hχ₁_sm hχ₁_cpt u) := by
      have hcut_v := hasL2DbarAdjointPrev_cutoff hχ₁_sm hχ₁_cpt hχ₁_bd hv_u
      have heq : v_u - (cv - dbarContract Ω χ₁ hχ₁_sm hχ₁_cpt u) =
          v_u - cv + dbarContract Ω χ₁ hχ₁_sm hχ₁_cpt u :=
        (sub_sub_eq_add_sub v_u cv _).trans (add_sub_right_comm _ _ _)
      rw [← heq]
      exact hv_u.sub hcut_v
    have ha_dbar : HasL2WeakDbar Ω (P_Z (u - T₁ u)) 0 := hPZ_mem (u - T₁ u)
    have ha_adj : HasL2DbarAdjointPrev Ω (P_Z (u - T₁ u))
        (v_u - cv + dbarContract Ω χ₁ hχ₁_sm hχ₁_cpt u) := hPZ_adj hv_sub
    refine ⟨mem_dbarNeumannFormDomain_succ_iff.2 ⟨⟨0, ha_dbar⟩, ⟨_, ha_adj⟩⟩, ?_⟩
    rw [dbarNeumannQuadForm_succ_eq hΩ_open ha_dbar ha_adj, norm_zero, zero_pow two_ne_zero,
      zero_add]
    have hT₁_u : ‖T₁ u‖ ≤ ‖u‖ := by
      simpa using norm_cutoffL2Form_le hχ₁_sm.continuous hχ₁_bd zero_le_one
        (fun z ↦ by rw [Real.norm_of_nonneg (hχ₁_01 z).1]; exact (hχ₁_01 z).2) u
    have ha_norm : ‖P_Z (u - T₁ u)‖ ≤ 2 * ‖u‖ :=
      (hPZ_norm _).trans ((norm_sub_le u (T₁ u)).trans (by linarith only [hT₁_u]))
    have ha_sq : ‖P_Z (u - T₁ u)‖ ^ 2 ≤ 4 * C₀ := by
      have h1 : ‖P_Z (u - T₁ u)‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ha_norm 2
      nlinarith only [h1, hu2]
    have hcut_v_norm : ‖cv‖ ≤ ‖v_u‖ := by
      simpa [cv] using norm_cutoffL2Form_le hχ₁_sm.continuous hχ₁_bd zero_le_one
        (fun z ↦ by rw [Real.norm_of_nonneg (hχ₁_01 z).1]; exact (hχ₁_01 z).2) v_u
    have hv'_norm : ‖v_u - cv + dbarContract Ω χ₁ hχ₁_sm hχ₁_cpt u‖ ≤
        2 * Real.sqrt C₀ + C₂ * Real.sqrt C₀ := by
      calc ‖v_u - cv + dbarContract Ω χ₁ hχ₁_sm hχ₁_cpt u‖
          ≤ ‖v_u - cv‖ + ‖dbarContract Ω χ₁ hχ₁_sm hχ₁_cpt u‖ := norm_add_le _ _
        _ ≤ (‖v_u‖ + ‖cv‖) + C₂ * ‖u‖ := add_le_add (norm_sub_le _ _) (hC₂ u)
        _ ≤ 2 * Real.sqrt C₀ + C₂ * Real.sqrt C₀ := by
            have hmul := mul_le_mul_of_nonneg_left hu_le hC₂_nn
            linarith only [hv_le, hcut_v_norm, hmul]
    have hv'_sq : ‖v_u - cv + dbarContract Ω χ₁ hχ₁_sm hχ₁_cpt u‖ ^ 2 ≤
        (2 * Real.sqrt C₀ + C₂ * Real.sqrt C₀) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv'_norm 2
    exact add_le_add ha_sq hv'_sq
  have himg : (fun u ↦ cutoffL2Form Ω χ₁ hχ₁_sm.continuous hχ₁_bd
      (P_Z (u - T₁ u))) '' S =
      (cutoffL2Form Ω χ₁ hχ₁_sm.continuous hχ₁_bd) '' S' := by
    ext y; simp [S']
  rw [himg]
  exact totallyBounded_cutoff_of_bounded_dbarNeumann hΩ_open hχ₁_sm hχ₁_cpt hχ₁_sub
    hχ₁_bd hS'_bd

/-- **Catlin–Fu–Straube compactness theorem** (proof implementation): on a bounded pseudoconvex
domain `Ω ⊆ ℂⁿ` with `C^∞`-smooth boundary satisfying Catlin's Property `(P_q)`
(`1 ≤ q ≤ n`), the `∂̄`-Neumann operator `N_q` is a compact operator on
`L2DolbeaultForm n q Ω`. -/
theorem isCompactOperator_dbarNeumannOperator_of_hasPropertyPq_frontier_proof
    {n q : ℕ} (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω)
    (hΩ : IsPseudoconvex Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    (hPq : HasPropertyPq q (frontier Ω)) :
    IsCompactOperator ⇑(dbarNeumannOperator Ω q) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  -- Coercivity and uniform energy bound on `S := N_{k+1}(closedBall 0 1)`
  have hc : HasDbarNeumannCoercivity Ω (k + 1) :=
    hasDbarNeumannCoercivity_of_isBounded_of_isPseudoconvex hbdd hΩ hq1
  obtain ⟨_, c_coer, hc_pos, hcoer⟩ := hasDbarNeumannCoercivity_iff.1 hc
  have hN_norm : ‖dbarNeumannOperator Ω (k + 1)‖ ≤ c_coer⁻¹ :=
    norm_dbarNeumannOperator_le hc hc_pos hcoer
  let S : Set (L2DolbeaultForm n (k + 1) Ω) :=
    (dbarNeumannOperator Ω (k + 1)) '' Metric.closedBall 0 1
  let C₀ : ℝ := c_coer⁻¹ ^ 2 + c_coer⁻¹
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have hS_bd : ∀ u ∈ S, u ∈ dbarNeumannFormDomain Ω (k + 1) ∧
      ‖u‖ ^ 2 + dbarNeumannQuadForm Ω u ≤ C₀ := by
    rintro u ⟨f, hf, rfl⟩
    have hf_le : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
    have hmem : dbarNeumannOperator Ω (k + 1) f ∈ dbarNeumannFormDomain Ω (k + 1) :=
      dbarNeumannOperator_mem_formDomain hc f
    have hu_le : ‖dbarNeumannOperator Ω (k + 1) f‖ ≤ c_coer⁻¹ := by
      calc ‖dbarNeumannOperator Ω (k + 1) f‖
          ≤ ‖dbarNeumannOperator Ω (k + 1)‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ f
        _ ≤ c_coer⁻¹ * 1 := mul_le_mul hN_norm hf_le (norm_nonneg f) (inv_nonneg.2 hc_pos.le)
        _ = c_coer⁻¹ := mul_one _
    have hQ_le : dbarNeumannQuadForm Ω (dbarNeumannOperator Ω (k + 1) f) ≤ c_coer⁻¹ := by
      rw [dbarNeumannQuadForm_apply, dbarNeumannSesqForm_dbarNeumannOperator hc f hmem]
      calc (⟪dbarNeumannOperator Ω (k + 1) f, f⟫_ℂ).re
          ≤ ‖dbarNeumannOperator Ω (k + 1) f‖ * ‖f‖ :=
            (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
        _ ≤ c_coer⁻¹ * 1 := mul_le_mul hu_le hf_le (norm_nonneg f) (inv_nonneg.2 hc_pos.le)
        _ = c_coer⁻¹ := mul_one _
    refine ⟨hmem, ?_⟩
    have hu_sq : ‖dbarNeumannOperator Ω (k + 1) f‖ ^ 2 ≤ c_coer⁻¹ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu_le 2
    exact add_le_add hu_sq hQ_le
  -- Closed kernel `Z = ker ∂̄` and its orthogonal projection `P_Z`
  let Z : Submodule ℂ (L2DolbeaultForm n (k + 1) Ω) :=
    { carrier := {w | HasL2WeakDbar Ω w 0}
      zero_mem' := hasL2WeakDbar_zero Ω
      add_mem' := fun {a b} ha hb ↦ by simpa using ha.add hb
      smul_mem' := fun c {a} ha ↦ by simpa using ha.smul c }
  have hZ_complete : CompleteSpace Z :=
    ((isClosed_graph_hasL2WeakDbar Ω).preimage
      (continuous_id.prodMk continuous_const)).completeSpace_coe
  let P_Z : L2DolbeaultForm n (k + 1) Ω →L[ℂ] L2DolbeaultForm n (k + 1) Ω :=
    Z.starProjection
  have hPZ_mem (u : L2DolbeaultForm n (k + 1) Ω) : P_Z u ∈ Z :=
    Submodule.starProjection_apply_mem Z u
  have hPZ_orth (u : L2DolbeaultForm n (k + 1) Ω) : u - P_Z u ∈ Zᗮ :=
    Submodule.sub_starProjection_mem_orthogonal u
  have hPZ_norm (u : L2DolbeaultForm n (k + 1) Ω) : ‖P_Z u‖ ≤ ‖u‖ :=
    Submodule.norm_starProjection_apply_le Z u
  have hPZ_adj {u : L2DolbeaultForm n (k + 1) Ω} {v : L2DolbeaultForm n k Ω}
      (hv : HasL2DbarAdjointPrev Ω u v) : HasL2DbarAdjointPrev Ω (P_Z u) v := by
    rw [hasL2DbarAdjointPrev_iff]
    intro g dg hdg
    have hdg_Z : dg ∈ Z := hasL2WeakDbar_zero_of_hasL2WeakDbar hdg
    have h0 : ⟪dg, u - P_Z u⟫_ℂ = 0 :=
      (Z.mem_orthogonal (u - P_Z u)).1 (hPZ_orth u) dg hdg_Z
    rw [inner_sub_right, sub_eq_zero] at h0
    rw [← h0]
    exact (hasL2DbarAdjointPrev_iff.1 hv) g dg hdg
  -- Uniform weight bound `B` from Property `(P_q)`
  obtain ⟨B, hB0, hPq_wt⟩ := exists_propertyPq_global_weight hq1 hqn hbdd hΩ hsm hPq
  let E_B : ℝ := Real.exp B
  have hEB_pos : 0 < E_B := Real.exp_pos B
  let R₀ : ℝ := 2 * Real.sqrt C₀ + 1
  have hR₀_pos : 0 < R₀ := by positivity
  -- Show `TotallyBounded S`
  have hS_tb : TotallyBounded S := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    -- Choose `M > 0` large enough that `(2 * E_B / M) * (3 * R₀)^2 < (ε / 3)^2 / 2`
    let M : ℝ := 4 * E_B * (3 * R₀) ^ 2 / ((ε / 3) ^ 2 / 2) + 1
    obtain ⟨hM_pos, hM_est⟩ := dbarNeumann_M_est hEB_pos hR₀_pos hε (rfl : M = _)
    -- Obtain two-region weight `(K, δ₀, ρ)` for `M`
    obtain ⟨K, δ₀, ρ, hK_cpt, hK_sub, hδ₀, hρ_c2, hρ_bd, hcurv_all, hcurv_out⟩ :=
      hPq_wt M hM_pos
    -- Choose smooth cutoff `χ₁ = 1` near `K` and `χ₃ = 1` near `tsupport χ₁`
    obtain ⟨χ₁, hχ₁_sm, hχ₁_rng, hχ₁_one_nhds, hχ₁_cpt, hχ₁_sub⟩ :=
      hK_cpt.exists_contDiff_cutoff_eventuallyEq_one hΩ_open hK_sub
    have hχ₁_01 : ∀ z, 0 ≤ χ₁ z ∧ χ₁ z ≤ 1 := fun z ↦ hχ₁_rng ⟨z, rfl⟩
    have hχ₁_bd : ∃ C : ℝ, ∀ z, ‖χ₁ z‖ ≤ C :=
      ⟨1, fun z ↦ by rw [Real.norm_of_nonneg (hχ₁_01 z).1]; exact (hχ₁_01 z).2⟩
    have hχ₁_ts_cpt : IsCompact (tsupport χ₁) := hχ₁_cpt
    obtain ⟨χ₃, hχ₃_sm, hχ₃_rng, hχ₃_one_nhds, hχ₃_cpt, hχ₃_sub⟩ :=
      hχ₁_ts_cpt.exists_contDiff_cutoff_eventuallyEq_one hΩ_open hχ₁_sub
    have hχ₃_01 : ∀ z, 0 ≤ χ₃ z ∧ χ₃ z ≤ 1 := fun z ↦ hχ₃_rng ⟨z, rfl⟩
    have hχ₃_bd : ∃ C : ℝ, ∀ z, ‖χ₃ z‖ ≤ C :=
      ⟨1, fun z ↦ by rw [Real.norm_of_nonneg (hχ₃_01 z).1]; exact (hχ₃_01 z).2⟩
    have hχ₃_one : ∀ z ∈ tsupport χ₁, χ₃ z = 1 :=
      fun z hz ↦ (hχ₃_one_nhds z hz).self_of_nhds
    -- Commutator norm constants for `χ₁`
    obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
      norm_dbarWedge_le (q := k + 1) (Ω := Ω) hχ₁_sm hχ₁_cpt
    obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
      norm_dbarContract_le (k := k) (Ω := Ω) hχ₁_sm hχ₁_cpt
    -- Three cutoff maps `T₁, T₃, T₂`
    let T₁ (u : L2DolbeaultForm n (k + 1) Ω) : L2DolbeaultForm n (k + 1) Ω :=
      cutoffL2Form Ω χ₁ hχ₁_sm.continuous hχ₁_bd u
    let T₃ (u : L2DolbeaultForm n (k + 1) Ω) : L2DolbeaultForm n (k + 1) Ω :=
      cutoffL2Form Ω χ₃ hχ₃_sm.continuous hχ₃_bd u
    let T₂ (u : L2DolbeaultForm n (k + 1) Ω) : L2DolbeaultForm n (k + 1) Ω :=
      cutoffL2Form Ω χ₁ hχ₁_sm.continuous hχ₁_bd (P_Z (u - T₁ u))
    have hT₁_tb : TotallyBounded (T₁ '' S) :=
      totallyBounded_cutoff_of_bounded_dbarNeumann hΩ_open hχ₁_sm hχ₁_cpt hχ₁_sub
        hχ₁_bd hS_bd
    have hT₃_tb : TotallyBounded (T₃ '' S) :=
      totallyBounded_cutoff_of_bounded_dbarNeumann hΩ_open hχ₃_sm hχ₃_cpt hχ₃_sub
        hχ₃_bd hS_bd
    have hT₂_tb : TotallyBounded (T₂ '' S) :=
      totallyBounded_T2_image hΩ_open hχ₁_sm hχ₁_cpt hχ₁_sub hχ₁_01 hχ₁_bd
        hC₂_nn hC₂ hS_bd P_Z hPZ_mem hPZ_norm hPZ_adj
    -- Product total boundedness of `Φ u := ((T₁ u, T₃ u), T₂ u)`
    let Φ (u : L2DolbeaultForm n (k + 1) Ω) := ((T₁ u, T₃ u), T₂ u)
    have hΦ_tb : TotallyBounded (Φ '' S) := by
      refine (totallyBounded_prod_set
        (totallyBounded_prod_set hT₁_tb hT₃_tb) hT₂_tb).subset ?_
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨⟨u, hu, rfl⟩, ⟨u, hu, rfl⟩⟩, ⟨u, hu, rfl⟩⟩
    -- Choose `η > 0` small enough for all commutator and interior error terms
    let η₁ : ℝ := min (ε / 3) (min (R₀ / (C₁ + 1)) (R₀ / (C₂ + 1)))
    let η₂ : ℝ := Real.sqrt ((ε / 3) ^ 4 / (8 * E_B * δ₀⁻¹ * (3 * R₀) ^ 2 + 1))
    let η : ℝ := min η₁ η₂
    have hη₁_pos : 0 < η₁ := by
      refine lt_min (by positivity) (lt_min ?_ ?_) <;> positivity
    have hη₂_pos : 0 < η₂ := Real.sqrt_pos.2 (by positivity)
    have hη_pos : 0 < η := lt_min hη₁_pos hη₂_pos
    have hη_le_eps : η ≤ ε / 3 := (min_le_left _ _).trans (min_le_left _ _)
    have hC₁_η : C₁ * η ≤ R₀ := by
      have h1 : η ≤ R₀ / (C₁ + 1) :=
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 : (C₁ + 1) * η ≤ R₀ := (le_div_iff₀' (by positivity)).1 h1
      linarith only [h2, hη_pos]
    have hC₂_η : C₂ * η ≤ R₀ := by
      have h1 : η ≤ R₀ / (C₂ + 1) :=
        (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : (C₂ + 1) * η ≤ R₀ := (le_div_iff₀' (by positivity)).1 h1
      linarith only [h2, hη_pos]
    have hη_sq_est : 2 * (2 * E_B * δ₀⁻¹) * η ^ 2 * (3 * R₀) ^ 2 < (ε / 3) ^ 4 / 2 :=
      dbarNeumann_eta_sq_est hEB_pos hδ₀ hR₀_pos hε hη_pos (min_le_right _ _)
    -- Finite cover of `Φ '' S` by `η / 2`-balls, and representative `u_p ∈ S` in each cell
    obtain ⟨F₀, hF₀_fin, hF₀_cov⟩ :=
      (Metric.totallyBounded_iff.1 hΦ_tb) (η / 2) (half_pos hη_pos)
    let F_ne := {p ∈ F₀ | ∃ u ∈ S, Φ u ∈ Metric.ball p (η / 2)}
    have hF_ne_fin : F_ne.Finite := hF₀_fin.subset fun _ hp ↦ hp.1
    let pick (p : (L2DolbeaultForm n (k + 1) Ω × L2DolbeaultForm n (k + 1) Ω) ×
        L2DolbeaultForm n (k + 1) Ω) : L2DolbeaultForm n (k + 1) Ω :=
      if h : ∃ u ∈ S, Φ u ∈ Metric.ball p (η / 2) then h.choose else 0
    refine ⟨pick '' F_ne, hF_ne_fin.image pick, fun u huS ↦ ?_⟩
    have hΦu_mem : Φ u ∈ ⋃ p ∈ F₀, Metric.ball p (η / 2) := hF₀_cov ⟨u, huS, rfl⟩
    rw [Set.mem_iUnion₂] at hΦu_mem
    obtain ⟨p, hpF₀, hup_ball⟩ := hΦu_mem
    have hex : ∃ u' ∈ S, Φ u' ∈ Metric.ball p (η / 2) := ⟨u, huS, hup_ball⟩
    have hp_ne : p ∈ F_ne := ⟨hpF₀, hex⟩
    let u₀ : L2DolbeaultForm n (k + 1) Ω := pick p
    have hu₀_eq : u₀ = hex.choose := by simp only [u₀, pick, hex, ↓reduceDIte]
    have hu₀_S : u₀ ∈ S := hu₀_eq ▸ hex.choose_spec.1
    have hu₀_ball : Φ u₀ ∈ Metric.ball p (η / 2) := hu₀_eq ▸ hex.choose_spec.2
    rw [Set.mem_iUnion₂]
    refine ⟨u₀, ⟨p, hp_ne, rfl⟩, ?_⟩
    -- Prove `dist u u₀ < ε`, i.e., `‖u - u₀‖ < ε`
    rw [Metric.mem_ball, dist_eq_norm]
    let d : L2DolbeaultForm n (k + 1) Ω := u - u₀
    have hΦ_dist : dist (Φ u) (Φ u₀) < η := by
      calc dist (Φ u) (Φ u₀) ≤ dist (Φ u) p + dist p (Φ u₀) := dist_triangle _ _ _
        _ < η / 2 + η / 2 := add_lt_add hup_ball (by rwa [dist_comm])
        _ = η := add_halves η
    have hT₁_d : ‖T₁ d‖ < η := by
      have h1 : dist (T₁ u) (T₁ u₀) < η :=
        (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hΦ_dist)
      rwa [dist_eq_norm, ← cutoffL2Form_sub] at h1
    have hT₃_d : ‖T₃ d‖ < η := by
      have h1 : dist (T₃ u) (T₃ u₀) < η :=
        (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hΦ_dist)
      rwa [dist_eq_norm, ← cutoffL2Form_sub] at h1
    have hT₂_d : ‖T₂ d‖ < η := by
      have h1 : dist (T₂ u) (T₂ u₀) < η := (le_max_right _ _).trans_lt hΦ_dist
      have hlin : T₂ u - T₂ u₀ = T₂ d := by
        dsimp only [T₂, T₁, d]
        rw [← cutoffL2Form_sub, ← map_sub, cutoffL2Form_sub, sub_sub_sub_comm]
      rwa [dist_eq_norm, hlin] at h1
    -- Form-domain data for `u` and `u₀`, hence for `d = u - u₀`
    obtain ⟨hu_dom, hu_en⟩ := hS_bd u huS
    obtain ⟨hu₀_dom, hu₀_en⟩ := hS_bd u₀ hu₀_S
    obtain ⟨⟨w_u, hw_u⟩, ⟨v_u, hv_u⟩⟩ := mem_dbarNeumannFormDomain_succ_iff.1 hu_dom
    obtain ⟨⟨w₀, hw₀⟩, ⟨v₀, hv₀⟩⟩ :=
      mem_dbarNeumannFormDomain_succ_iff.1 hu₀_dom
    have hQu := dbarNeumannQuadForm_succ_eq hΩ_open hw_u hv_u
    have hQ₀ := dbarNeumannQuadForm_succ_eq hΩ_open hw₀ hv₀
    let w_d : L2DolbeaultForm n (k + 2) Ω := w_u - w₀
    let v_d : L2DolbeaultForm n k Ω := v_u - v₀
    have hw_d : HasL2WeakDbar Ω d w_d := hw_u.sub hw₀
    have hv_d : HasL2DbarAdjointPrev Ω d v_d := hv_u.sub hv₀
    have hw_d_le : ‖w_d‖ ≤ R₀ := by
      have hwu_sq : ‖w_u‖ ^ 2 ≤ C₀ := by
        linarith only [hu_en, hQu, sq_nonneg ‖u‖, sq_nonneg ‖v_u‖]
      have hw₀_sq : ‖w₀‖ ^ 2 ≤ C₀ := by
        linarith only [hu₀_en, hQ₀, sq_nonneg ‖u₀‖, sq_nonneg ‖v₀‖]
      have h1 : ‖w_u‖ ≤ Real.sqrt C₀ :=
        (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hwu_sq)
      have h2 : ‖w₀‖ ≤ Real.sqrt C₀ :=
        (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hw₀_sq)
      have h3 := norm_sub_le w_u w₀
      dsimp only [w_d, R₀]; linarith only [h1, h2, h3]
    have hv_d_le : ‖v_d‖ ≤ R₀ := by
      have hvu_sq : ‖v_u‖ ^ 2 ≤ C₀ := by
        linarith only [hu_en, hQu, sq_nonneg ‖u‖, sq_nonneg ‖w_u‖]
      have hv₀_sq : ‖v₀‖ ^ 2 ≤ C₀ := by
        linarith only [hu₀_en, hQ₀, sq_nonneg ‖u₀‖, sq_nonneg ‖w₀‖]
      have h1 : ‖v_u‖ ≤ Real.sqrt C₀ :=
        (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hvu_sq)
      have h2 : ‖v₀‖ ≤ Real.sqrt C₀ :=
        (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_sqrt hv₀_sq)
      have h3 := norm_sub_le v_u v₀
      dsimp only [v_d, R₀]; linarith only [h1, h2, h3]
    -- Split `d = T₁ d + d₁ + d₂` via `d' := d - T₁ d`, `d₁ := P_Z d'`
    let d' : L2DolbeaultForm n (k + 1) Ω := d - T₁ d
    let d₁ : L2DolbeaultForm n (k + 1) Ω := P_Z d'
    let d₂ : L2DolbeaultForm n (k + 1) Ω := d' - d₁
    let cw_d := cutoffL2Form Ω χ₁ hχ₁_sm.continuous hχ₁_bd w_d
    let cv_d := cutoffL2Form Ω χ₁ hχ₁_sm.continuous hχ₁_bd v_d
    let w' : L2DolbeaultForm n (k + 2) Ω := w_d - cw_d - dbarWedge Ω χ₁ hχ₁_sm hχ₁_cpt d
    let v' : L2DolbeaultForm n k Ω := v_d - cv_d + dbarContract Ω χ₁ hχ₁_sm hχ₁_cpt d
    have hw' : HasL2WeakDbar Ω d' w' := by
      have hcut := hasL2WeakDbar_cutoff hχ₁_sm hχ₁_cpt hχ₁_bd hw_d
      simpa [d', w', T₁, cw_d, sub_sub] using hw_d.sub hcut
    have hv' : HasL2DbarAdjointPrev Ω d' v' := by
      have hcut := hasL2DbarAdjointPrev_cutoff hχ₁_sm hχ₁_cpt hχ₁_bd hv_d
      have heq : v_d - (cv_d - dbarContract Ω χ₁ hχ₁_sm hχ₁_cpt d) = v' :=
        sub_sub_eq_add_sub v_d cv_d _ |>.trans (add_sub_right_comm _ _ _)
      rw [← heq]
      exact hv_d.sub hcut
    -- Bound `‖w'‖ ≤ 3 * R₀` and `‖v'‖ ≤ 3 * R₀` using localization to `T₃ d`
    have hw'_le : ‖w'‖ ≤ 3 * R₀ := by
      have hcut_w : ‖cw_d‖ ≤ ‖w_d‖ := by
        simpa [cw_d] using norm_cutoffL2Form_le hχ₁_sm.continuous hχ₁_bd zero_le_one
          (fun z ↦ by rw [Real.norm_of_nonneg (hχ₁_01 z).1]; exact (hχ₁_01 z).2) w_d
      have hdw_le : ‖dbarWedge Ω χ₁ hχ₁_sm hχ₁_cpt d‖ ≤ C₁ * ‖T₃ d‖ := by
        rw [dbarWedge_eq_of_cutoff_one hχ₁_sm hχ₁_cpt hχ₃_sm.continuous hχ₃_bd
          hχ₃_one d]
        exact hC₁ (T₃ d)
      calc ‖w'‖
          ≤ ‖w_d - cw_d‖ + ‖dbarWedge Ω χ₁ hχ₁_sm hχ₁_cpt d‖ := norm_sub_le _ _
        _ ≤ (‖w_d‖ + ‖cw_d‖) + C₁ * ‖T₃ d‖ :=
            add_le_add (norm_sub_le _ _) hdw_le
        _ ≤ 2 * R₀ + C₁ * η := by
            have hmul := mul_le_mul_of_nonneg_left hT₃_d.le hC₁_nn
            linarith only [hw_d_le, hcut_w, hmul]
        _ ≤ 3 * R₀ := by linarith only [hC₁_η]
    have hv'_le : ‖v'‖ ≤ 3 * R₀ := by
      have hcut_v : ‖cv_d‖ ≤ ‖v_d‖ := by
        simpa [cv_d] using norm_cutoffL2Form_le hχ₁_sm.continuous hχ₁_bd zero_le_one
          (fun z ↦ by rw [Real.norm_of_nonneg (hχ₁_01 z).1]; exact (hχ₁_01 z).2) v_d
      have hdc_le : ‖dbarContract Ω χ₁ hχ₁_sm hχ₁_cpt d‖ ≤ C₂ * ‖T₃ d‖ := by
        rw [dbarContract_eq_of_cutoff_one hχ₁_sm hχ₁_cpt hχ₃_sm.continuous hχ₃_bd
          hχ₃_one d]
        exact hC₂ (T₃ d)
      calc ‖v'‖
          ≤ ‖v_d - cv_d‖ + ‖dbarContract Ω χ₁ hχ₁_sm hχ₁_cpt d‖ :=
            norm_add_le _ _
        _ ≤ (‖v_d‖ + ‖cv_d‖) + C₂ * ‖T₃ d‖ :=
            add_le_add (norm_sub_le _ _) hdc_le
        _ ≤ 2 * R₀ + C₂ * η := by
            have hmul := mul_le_mul_of_nonneg_left hT₃_d.le hC₂_nn
            linarith only [hv_d_le, hcut_v, hmul]
        _ ≤ 3 * R₀ := by linarith only [hC₂_η]
    -- Estimate `‖d₂‖ < ε / 3` and `‖d₁‖ < ε / 3`
    have hd₂_lt : ‖d₂‖ < ε / 3 :=
      dbarNeumann_d2_lt hΩ hK_cpt hK_sub hδ₀ hM_pos hε hρ_c2 hρ_bd hcurv_all hcurv_out
        hχ₁_sm hχ₁_cpt hχ₁_bd hχ₁_one_nhds (fun _ ↦ Iff.rfl) (hPZ_mem d')
        (hPZ_orth d') hw' hw'_le hM_est
    have hd₁_lt : ‖d₁‖ < ε / 3 :=
      dbarNeumann_d1_lt hΩ hK_cpt hK_sub hδ₀ hM_pos hε hρ_c2 hρ_bd
        (hcurv_all (k + 1) le_rfl hqn) (hcurv_out (k + 1) le_rfl hqn)
        hχ₁_sm.continuous hχ₁_bd hχ₁_one_nhds (hPZ_mem d') (hPZ_adj hv')
        hv'_le hT₂_d.le hM_est hη_sq_est
    -- Combine `d = T₁ d + d₁ + d₂`
    have hd_eq : u - u₀ = T₁ d + d₁ + d₂ := by
      change d = T₁ d + d₁ + (d' - d₁)
      rw [add_assoc, add_sub_cancel, add_sub_cancel]
    have htri1 : ‖T₁ d + d₁ + d₂‖ ≤ ‖T₁ d + d₁‖ + ‖d₂‖ := norm_add_le (T₁ d + d₁) d₂
    have htri2 : ‖T₁ d + d₁‖ ≤ ‖T₁ d‖ + ‖d₁‖ := norm_add_le (T₁ d) d₁
    have hT₁_lt : ‖T₁ d‖ < ε / 3 := hT₁_d.trans_le hη_le_eps
    rw [hd_eq]
    linarith only [htri1, htri2, hT₁_lt, hd₁_lt, hd₂_lt]
  -- Conclude `IsCompactOperator` from total boundedness of `N_{k+1}(closedBall 0 1)`
  exact (isCompactOperator_iff_isCompact_closure_image_closedBall
    (dbarNeumannOperator Ω (k + 1)).toLinearMap zero_lt_one).2
    (isCompact_iff_totallyBounded_isComplete.2 ⟨hS_tb.closure, isClosed_closure.isComplete⟩)

end MainProof

end PaperLib.Complex
