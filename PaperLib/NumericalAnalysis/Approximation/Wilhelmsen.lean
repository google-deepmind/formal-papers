module

public import PaperLib.NumericalAnalysis.Approximation.PositiveQuadrature

import PaperLib.Optimization.Conic.SparseNNLS

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wilhelmsen's Theorem on Tchakaloff Sets and Carathéodory–Tchakaloff Compression

Reusable theory of discrete Tchakaloff sets, Carathéodory–Tchakaloff discrete measure
compression via Non-Negative Least Squares, and Wilhelmsen's theorem (1976) on the existence of
finite positive quadrature subsets within any dense sequence on a topological space:

1. **Tchakaloff sets (`Quadrature.IsTchakaloffSet`)**: a pointset $S \subseteq X$ is a
   Tchakaloff set for a finite-dimensional real subspace $V \subseteq C(X, \mathbb{R})$ and
   linear functional $L : V \to_{\mathbb{R}} \mathbb{R}$ if $L$ is represented on $V$ by a
   quadrature rule with nodes in $S$, strictly positive weights, and cardinality
   $\nu \le \dim_{\mathbb{R}} V$ (with $1 \le \nu$ whenever $L \ne 0$).
2. **Carathéodory–Tchakaloff compression (`Quadrature.exists_tchakaloffSet_of_nonneg_rule`)**:
   any nonnegative finite rule representing $L$ on $V$ compresses via
   `NNLS.exists_conicCaratheodory` to a sub-rule on at most $\dim_{\mathbb{R}} V$ nodes with
   strictly positive weights.
3. **Wilhelmsen's theorem (`Quadrature.exists_tchakaloffSet_of_dense`,
   `Quadrature.exists_tchakaloffSet_of_krein`, `Quadrature.exists_tchakaloffSet_integral`)**: if
   $L(f) > 0$ for every nonzero $f \in V$ with $f \ge 0$ on $X$ and $\{P_\ell\}_{\ell \in
   \mathbb{N}}$ is dense in $X$, then for sufficiently large $K$, $\{P_0, \dots, P_{K-1}\}$ is a
   Tchakaloff set for $(V, L)$ (with $1 \le \nu \le \dim_{\mathbb{R}} V$ under the strict Krein
   condition or for full-support finite measures on nonempty compact spaces).
4. **Witnesses and sharpness**: positive $[0, 1]$ witness, Krein-sign sharpness on $\{0, 1\}$, and
   non-density barrier on $[0, 1]$.

## Main declarations

* `Quadrature.IsTchakaloffSet`, `Quadrature.isTchakaloffSet_def`, `Quadrature.isTchakaloffSet_iff`,
  `Quadrature.IsTchakaloffSet.mono`, `Quadrature.IsTchakaloffSet.exists_pos_card_le_of_ne_zero`,
  `Quadrature.IsTchakaloffSet.isExactQuadrature_of_integral`.
* `Quadrature.exists_tchakaloffSet_of_nonneg_rule`.
* `Quadrature.exists_tchakaloffSet_of_dense`, `Quadrature.exists_tchakaloffSet_of_krein`,
  `Quadrature.exists_tchakaloffSet_integral`.
* Witnesses: `Quadrature.isTchakaloffSet_endpoints_Icc`,
  `Quadrature.not_exists_pos_rule_two_points_nonkrein`,
  `Quadrature.not_isTchakaloffSet_midpoint_quadratic_Icc`.

## References

* Alvise Sommariva, Marco Vianello, *TetraFreeQ: tetrahedra-free quadrature on polyhedral
  elements*, arXiv:2211.16620 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix RealInnerProductSpace

namespace Quadrature

/-! ### Tchakaloff sets and basic API -/

section TchakaloffSet

variable {X : Type*} [TopologicalSpace X]

/-- A subset `S : Set X` is a **Tchakaloff set** for `(V, L)` if `L` is represented on `V` by a
quadrature rule with `ν ≤ Module.finrank ℝ V` nodes in `S` and strictly positive weights. -/
def IsTchakaloffSet (V : Submodule ℝ C(X, ℝ)) (L : V →ₗ[ℝ] ℝ) (S : Set X) : Prop :=
  ∃ (ν : ℕ) (Q : Fin ν → X) (w : Fin ν → ℝ),
    ν ≤ Module.finrank ℝ V ∧ (∀ j, Q j ∈ S) ∧ (∀ j, 0 < w j) ∧
      ∀ f : V, L f = ∑ j, w j * f.val (Q j)

theorem isTchakaloffSet_def (V : Submodule ℝ C(X, ℝ)) (L : V →ₗ[ℝ] ℝ) (S : Set X) :
    IsTchakaloffSet V L S =
      (∃ (ν : ℕ) (Q : Fin ν → X) (w : Fin ν → ℝ),
        ν ≤ Module.finrank ℝ V ∧ (∀ j, Q j ∈ S) ∧ (∀ j, 0 < w j) ∧
          ∀ f : V, L f = ∑ j, w j * f.val (Q j)) := rfl

@[simp, grind =]
theorem isTchakaloffSet_iff {V : Submodule ℝ C(X, ℝ)} {L : V →ₗ[ℝ] ℝ} {S : Set X} :
    IsTchakaloffSet V L S ↔
      ∃ (ν : ℕ) (Q : Fin ν → X) (w : Fin ν → ℝ),
        ν ≤ Module.finrank ℝ V ∧ (∀ j, Q j ∈ S) ∧ (∀ j, 0 < w j) ∧
          ∀ f : V, L f = ∑ j, w j * f.val (Q j) := Iff.rfl

/-- Monotonicity of `Quadrature.IsTchakaloffSet` under enlargement of the candidate set `S`. -/
theorem IsTchakaloffSet.mono {V : Submodule ℝ C(X, ℝ)} {L : V →ₗ[ℝ] ℝ} {S T : Set X}
    (hS : IsTchakaloffSet V L S) (hST : S ⊆ T) : IsTchakaloffSet V L T := by
  rcases hS with ⟨ν, Q, w, hle, hQ, hw, hrep⟩
  exact ⟨ν, Q, w, hle, fun j ↦ hST (hQ j), hw, hrep⟩

/-- Whenever `L ≠ 0`, any Tchakaloff set representation has at least one node (`1 ≤ ν`). -/
theorem IsTchakaloffSet.exists_pos_card_le_of_ne_zero {V : Submodule ℝ C(X, ℝ)} {L : V →ₗ[ℝ] ℝ}
    {S : Set X} (hS : IsTchakaloffSet V L S) (hL : ∃ f : V, L f ≠ 0) :
    ∃ (ν : ℕ) (Q : Fin ν → X) (w : Fin ν → ℝ),
      1 ≤ ν ∧ ν ≤ Module.finrank ℝ V ∧ (∀ j, Q j ∈ S) ∧ (∀ j, 0 < w j) ∧
        ∀ f : V, L f = ∑ j, w j * f.val (Q j) := by
  rcases hS with ⟨ν, Q, w, hle, hQ, hw, hrep⟩
  refine ⟨ν, Q, w, ?_, hle, hQ, hw, hrep⟩
  by_contra h0
  have hν0 : ν = 0 := by omega
  subst hν0
  obtain ⟨f, hf⟩ := hL
  exact hf (by simpa using hrep f)

/-- A Tchakaloff set for the integral functional `f ↦ ∫ x, f x ∂μ` yields a positive
`Quadrature.IsExactQuadrature` supported on `S` with `ν ≤ Module.finrank ℝ V` nodes. -/
theorem IsTchakaloffSet.isExactQuadrature_of_integral [MeasurableSpace X]
    {μ : Measure X} {V : Submodule ℝ C(X, ℝ)} {L : V →ₗ[ℝ] ℝ}
    (hL : ∀ f : V, L f = ∫ x, f.val x ∂μ) {S : Set X} (hS : IsTchakaloffSet V L S) :
    ∃ (ν : ℕ) (Q : Fin ν → X) (w : Fin ν → ℝ),
      ν ≤ Module.finrank ℝ V ∧ (∀ j, Q j ∈ S) ∧ (∀ j, 0 < w j) ∧
        IsExactQuadrature μ V Q w := by
  rcases hS with ⟨ν, Q, w, hle, hQ, hw, hrep⟩
  refine ⟨ν, Q, w, hle, hQ, hw, fun f hf ↦ ?_⟩
  have h1 := (hrep ⟨f, hf⟩).symm.trans (hL ⟨f, hf⟩)
  simpa using h1

end TchakaloffSet

/-! ### Carathéodory–Tchakaloff discrete compression via NNLS -/

section Compression

variable {X : Type*} [TopologicalSpace X]

private lemma coe_finset_sum_apply {V : Submodule ℝ C(X, ℝ)} {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (g : ι → V) (x : X) :
    (∑ i ∈ s, c i • g i : V).val x = ∑ i ∈ s, c i * (g i : C(X, ℝ)) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    simp only [Submodule.coe_add, Submodule.coe_smul, add_apply,
      smul_apply, smul_eq_mul, ih]

/-- **Carathéodory–Tchakaloff discrete compression**: any nonnegative finite quadrature rule
`(P, u)` representing `L` on a finite-dimensional subspace `V ⊆ C(X, ℝ)` compresses to a
Tchakaloff set rule supported on `Set.range P` with at most `Module.finrank ℝ V` nodes and
strictly positive weights. -/
theorem exists_tchakaloffSet_of_nonneg_rule {V : Submodule ℝ C(X, ℝ)} [FiniteDimensional ℝ V]
    {L : V →ₗ[ℝ] ℝ} {K : ℕ} (P : Fin K → X) (u : Fin K → ℝ) (hu : ∀ l, 0 ≤ u l)
    (hrep : ∀ f : V, L f = ∑ l, u l * f.val (P l)) :
    IsTchakaloffSet V L (Set.range P) := by
  classical
  set d := Module.finrank ℝ V
  let b := Module.finBasis ℝ V
  let A : Matrix (Fin d) (Fin K) ℝ := Matrix.of fun j l ↦ (b j : C(X, ℝ)) (P l)
  let x : EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 u
  have hx : x ∈ ProperCone.nonnegOrthant (Fin K) := fun l ↦ hu l
  obtain ⟨T, w, _, hcard, hw_pos, hAx⟩ := NNLS.exists_conicCaratheodory A x hx
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun j ↦ P (e j).val, fun j ↦ w (e j),
    by simpa [d, Fintype.card_coe] using hcard,
    fun j ↦ Set.mem_range_self (e j).val, fun j ↦ hw_pos (e j), fun f ↦ ?_⟩
  have hbasis : ∀ i : Fin d,
      L (b i) = ∑ j : Fin (Fintype.card T), w (e j) * (b i : C(X, ℝ)) (P (e j).val) :=
    fun i ↦ by
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hAx
      simp only [Matrix.mulVec, dotProduct, NNLS.reducedMatrix_apply, A, Matrix.of_apply] at hi
      rw [hrep (b i)]
      change ∑ l : Fin K, u l * (b i : C(X, ℝ)) (P l) =
        ∑ j : Fin (Fintype.card T), w (e j) * (b i : C(X, ℝ)) (P (e j).val)
      have hsum_T : ∑ j : Fin (Fintype.card T), w (e j) * (b i : C(X, ℝ)) (P (e j).val) =
          ∑ t : T, (b i : C(X, ℝ)) (P t.val) * w t := by
        rw [Fintype.sum_equiv e _ (fun t : T ↦ w t * (b i : C(X, ℝ)) (P t.val)) (fun _ ↦ rfl)]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hsum_T, hi]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hf_eq : f = ∑ i : Fin d, b.repr f i • b i := (b.sum_repr f).symm
  conv_lhs => rw [hf_eq, map_sum]
  simp_rw [map_smul, smul_eq_mul, hbasis, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hval : f.val (P (e j).val) = ∑ i : Fin d, b.repr f i * (b i : C(X, ℝ)) (P (e j).val) := by
    have hv := congrArg (fun g : V ↦ g.val (P (e j).val)) hf_eq
    exact hv.trans (coe_finset_sum_apply Finset.univ (b.repr f) b (P (e j).val))
  rw [hval, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Compression

/-! ### Wilhelmsen's theorem on Tchakaloff sets -/

section Wilhelmsen

private lemma euclidean_finset_sum_apply {d ι : Type*}
    (s : Finset ι) (w : ι → EuclideanSpace ℝ d) (j : d) :
    (∑ x ∈ s, w x).ofLp j = ∑ x ∈ s, (w x).ofLp j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; simp [ih]

private lemma isClosed_conicHull_fin {d K : ℕ} (v : Fin K → EuclideanSpace ℝ (Fin d)) :
    IsClosed {y : EuclideanSpace ℝ (Fin d) |
      ∃ c : Fin K → ℝ, (∀ l, 0 ≤ c l) ∧ y = ∑ l, c l • v l} := by
  classical
  let A : Matrix (Fin d) (Fin K) ℝ := Matrix.of fun j l ↦ v l j
  let L : Finset (Finset (Fin K)) :=
    Finset.univ.filter fun T ↦ Function.Injective (NNLS.reducedMatrix A T).toEuclideanLin
  have heq : {y : EuclideanSpace ℝ (Fin d) |
        ∃ c : Fin K → ℝ, (∀ l, 0 ≤ c l) ∧ y = ∑ l, c l • v l} =
      ⋃ T ∈ L, (NNLS.reducedMatrix A T).toEuclideanLin ''
        (ProperCone.nonnegOrthant T : Set (EuclideanSpace ℝ T)) := by
    ext y
    constructor
    · rintro ⟨c, hc, rfl⟩
      have hAx : WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 c).ofLp) = ∑ l, c l • v l := by
        ext j
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
        change ∑ x, (v x).ofLp j * c x = (∑ l, c l • v l).ofLp j
        rw [euclidean_finset_sum_apply]
        exact Finset.sum_congr rfl fun l _ ↦ by simp [mul_comm]
      obtain ⟨T, u, hT_inj, _, hu_pos, hTu⟩ :=
        NNLS.exists_conicCaratheodory A (WithLp.toLp 2 c) (fun l ↦ hc l)
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT_inj⟩)
        ⟨u, fun j ↦ (hu_pos j).le, ?_⟩
      exact hTu.trans hAx
    · intro hy
      rw [Set.mem_iUnion₂] at hy
      rcases hy with ⟨T, _, u, hu, rfl⟩
      refine ⟨fun l ↦ if hl : l ∈ T then u ⟨l, hl⟩ else 0, fun l ↦ by
        dsimp only; split_ifs with hl
        · exact hu ⟨l, hl⟩
        · exact le_rfl, ?_⟩
      ext j
      change ((NNLS.reducedMatrix A T) *ᵥ u.ofLp) j =
        (∑ l, (if hl : l ∈ T then u ⟨l, hl⟩ else 0) • v l).ofLp j
      rw [euclidean_finset_sum_apply]
      simp only [Matrix.mulVec, dotProduct, NNLS.reducedMatrix_apply, A, Matrix.of_apply,
        PiLp.smul_apply, smul_eq_mul]
      rw [← Finset.sum_subset (Finset.subset_univ T) (fun l _ hl ↦ by simp [hl])]
      rw [← Finset.sum_coe_sort T
        (fun l ↦ (if hl : l ∈ T then u.ofLp ⟨l, hl⟩ else 0) * (v l).ofLp j)]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [t.property, mul_comm]
  rw [heq]
  refine isClosed_biUnion_finset fun T hT ↦ ?_
  have hT_inj : Function.Injective (NNLS.reducedMatrix A T).toEuclideanLin :=
    (Finset.mem_filter.mp hT).2
  have hclosed_emb : IsClosedEmbedding (NNLS.reducedMatrix A T).toEuclideanLin :=
    (NNLS.reducedMatrix A T).toEuclideanLin.toContinuousLinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr hT_inj)
  exact hclosed_emb.isClosed_iff_image_isClosed.mp (ProperCone.nonnegOrthant T).isClosed

variable {X : Type*} [TopologicalSpace X]

/-- **Wilhelmsen's Theorem (1976) on Tchakaloff Sets**: let `V ⊆ C(X, ℝ)` be a finite-dimensional
subspace, `L : V →ₗ[ℝ] ℝ` a linear functional strictly positive on nonzero nonnegative functions in
`V` (`∀ f : V, (∀ x, 0 ≤ f.1 x) → f ≠ 0 → 0 < L f`), and `P : ℕ → X` a sequence with dense range
in `X`. Then for some `K : ℕ`, the finite prefix `P '' Set.Iio K` (`{P 0, ..., P (K - 1)}`) is a
Tchakaloff set for `(V, L)`. -/
theorem exists_tchakaloffSet_of_dense (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V]
    (L : V →ₗ[ℝ] ℝ) (hL_pos : ∀ f : V, (∀ x : X, 0 ≤ f.val x) → f ≠ 0 → 0 < L f)
    {P : ℕ → X} (hP : DenseRange P) :
    ∃ K : ℕ, IsTchakaloffSet V L (P '' Set.Iio K) := by
  classical
  set d := Module.finrank ℝ V
  by_cases hd : d = 0
  · refine ⟨0, 0, Fin.elim0, Fin.elim0, by simp, fun j ↦ j.elim0, fun j ↦ j.elim0, fun f ↦ ?_⟩
    have hf0 : f = 0 := by
      have : Subsingleton V := Module.finrank_zero_iff.mp hd
      exact Subsingleton.elim f 0
    subst hf0; simp
  let b := Module.finBasis ℝ V
  let φ : X → EuclideanSpace ℝ (Fin d) := fun x ↦
    WithLp.toLp 2 fun j ↦ (b j : C(X, ℝ)) x
  let m : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ L (b j)
  have hm_cone : ∃ K : ℕ, ∃ c : Fin K → ℝ, (∀ l, 0 ≤ c l) ∧
      m = ∑ l : Fin K, c l • φ (P l) := by
    by_contra hnot
    push Not at hnot
    let C : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun K ↦
      {y | ∃ c : Fin K → ℝ, (∀ l, 0 ≤ c l) ∧ y = ∑ l : Fin K, c l • φ (P l)}
    have hC_closed : ∀ K, IsClosed (C K) := fun K ↦ isClosed_conicHull_fin (fun l : Fin K ↦ φ (P l))
    have hC_convex : ∀ K, Convex ℝ (C K) := fun K ↦ by
      rintro x ⟨cx, hcx, rfl⟩ y ⟨cy, hcy, rfl⟩ a b ha hb _
      refine ⟨fun l ↦ a * cx l + b * cy l, fun l ↦ add_nonneg (mul_nonneg ha (hcx l))
        (mul_nonneg hb (hcy l)), ?_⟩
      simp_rw [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum]
    have hsep : ∀ K : ℕ, ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
        (∀ l : Fin K, 0 ≤ ⟪u, φ (P l)⟫) ∧ ⟪u, m⟫ < 0 := fun K ↦ by
      have hm_not : m ∉ C K := by rintro ⟨c, hc, hmc⟩; exact hnot K c hc hmc
      obtain ⟨g, t, hgt, hmt⟩ := geometric_hahn_banach_closed_point (hC_convex K) (hC_closed K)
        hm_not
      have h0C : (0 : EuclideanSpace ℝ (Fin d)) ∈ C K := ⟨0, fun _ ↦ le_rfl, by simp⟩
      have ht_pos : 0 < t := by simpa using hgt 0 h0C
      have hg_nonpos : ∀ l : Fin K, g (φ (P l)) ≤ 0 := fun l ↦ by
        by_contra hpos; push Not at hpos
        let s : ℝ := (t + 1) / g (φ (P l))
        have hs_pos : 0 < s := div_pos (by linarith) hpos
        have hsC : s • φ (P l) ∈ C K :=
          ⟨Pi.single l s, fun j ↦ by by_cases hj : j = l <;> simp [hj, hs_pos.le], by simp⟩
        have hlt := hgt (s • φ (P l)) hsC
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt
        linarith
      let v : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun j ↦ -g (EuclideanSpace.single j 1)
      have hv_eq : ∀ y : EuclideanSpace ℝ (Fin d), ⟪v, y⟫ = -g y := fun y ↦ by
        have hy : y = ∑ j : Fin d, y j • EuclideanSpace.single j (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hy, map_sum]
        simp only [map_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, v]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hvm : ⟪v, m⟫ < 0 := by rw [hv_eq]; linarith
      have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hvm
      refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, hv_ne], fun l ↦ ?_, ?_⟩
      · rw [real_inner_smul_left, hv_eq]
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (neg_nonneg.mpr (hg_nonpos l))
      · rw [real_inner_smul_left]
        exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hv_ne)) hvm
    choose u hu_norm hu_pos hu_m using hsep
    obtain ⟨uStar, huStar_mem, ψ, hψ_mono, hψ_tend⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).tendsto_subseq
        (fun K ↦ mem_sphere_zero_iff_norm.mpr (hu_norm K))
    have huStar_ne : uStar ≠ 0 := by
      have hnorm1 : ‖uStar‖ = 1 := mem_sphere_zero_iff_norm.mp huStar_mem
      intro h0; simp [h0] at hnorm1
    let f : V := ∑ j : Fin d, uStar j • b j
    have hf_ne : f ≠ 0 := fun hf0 ↦ huStar_ne <| by
      ext j
      have hrepr := congrArg (fun g : V ↦ (b.repr g) j) hf0
      simpa [f, map_sum, map_smul, Finsupp.single_apply] using hrepr
    have hf_nonneg_dense : ∀ l : ℕ, 0 ≤ f.val (P l) := fun l ↦ by
      have hinner : f.val (P l) = ⟪uStar, φ (P l)⟫ := by
        rw [coe_finset_sum_apply Finset.univ uStar b (P l)]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, φ]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hinner]
      have hcont : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, φ (P l)⟫ :=
        continuous_id.inner continuous_const
      refine ge_of_tendsto (hcont.continuousAt.tendsto.comp hψ_tend) ?_
      filter_upwards [Filter.eventually_ge_atTop (l + 1)] with r hr
      have hlK : l < ψ r := Nat.lt_of_lt_of_le (Nat.lt_succ_self l) (hr.trans (hψ_mono.id_le r))
      exact hu_pos (ψ r) ⟨l, hlK⟩
    have hf_nonneg : ∀ x : X, 0 ≤ f.val x := fun x ↦ by
      have hsub : Set.range P ⊆ {y : X | 0 ≤ f.val y} := by
        rintro _ ⟨l, rfl⟩; exact hf_nonneg_dense l
      have hcl := closure_minimal hsub (isClosed_le continuous_const f.val.continuous)
      rw [hP.closure_eq] at hcl
      exact hcl (Set.mem_univ x)
    have hf_L_le : L f ≤ 0 := by
      have hinner : L f = ⟪uStar, m⟫ := by
        simp only [f, map_sum, map_smul, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
          conj_trivial, m]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hinner]
      have hcont : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w, m⟫ :=
        continuous_id.inner continuous_const
      exact le_of_tendsto (hcont.continuousAt.tendsto.comp hψ_tend)
        (Filter.Eventually.of_forall fun r ↦ (hu_m (ψ r)).le)
    exact (hL_pos f hf_nonneg hf_ne).not_ge hf_L_le
  obtain ⟨K, c, hc, hmc⟩ := hm_cone
  have hrep : ∀ f : V, L f = ∑ l : Fin K, c l * f.val (P l) := fun f ↦ by
    have hbasis : ∀ j : Fin d, L (b j) = ∑ l : Fin K, c l * (b j : C(X, ℝ)) (P l) := fun j ↦ by
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) hmc
      simpa [m, φ, Finset.sum_apply, smul_eq_mul] using hj
    have hf_eq : f = ∑ j : Fin d, b.repr f j • b j := (b.sum_repr f).symm
    conv_lhs => rw [hf_eq, map_sum]
    simp_rw [map_smul, smul_eq_mul, hbasis, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hval : f.val (P l) = ∑ j : Fin d, b.repr f j * (b j : C(X, ℝ)) (P l) := by
      have hv := congrArg (fun g : V ↦ g.val (P l)) hf_eq
      exact hv.trans (coe_finset_sum_apply Finset.univ (b.repr f) b (P l))
    rw [hval, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hTch := exists_tchakaloffSet_of_nonneg_rule (fun l : Fin K ↦ P l) c hc hrep
  refine ⟨K, hTch.mono ?_⟩
  rintro _ ⟨l, rfl⟩
  exact ⟨l.val, l.isLt, rfl⟩

/-- **Wilhelmsen's Theorem with Strict Krein Condition**: under the hypotheses of
`Quadrature.exists_tchakaloffSet_of_dense` together with the Krein condition
`∃ g : V, ∀ x, 0 < g.1 x`, some finite prefix `P '' Set.Iio K` admits a strictly positive exact
rule of cardinality `1 ≤ ν ≤ Module.finrank ℝ V`. -/
theorem exists_tchakaloffSet_of_krein (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V]
    (L : V →ₗ[ℝ] ℝ) (hL_pos : ∀ f : V, (∀ x : X, 0 ≤ f.val x) → f ≠ 0 → 0 < L f)
    (hkrein : ∃ g : V, ∀ x : X, 0 < g.val x) [Nonempty X]
    {P : ℕ → X} (hP : DenseRange P) :
    ∃ (K ν : ℕ) (Q : Fin ν → X) (w : Fin ν → ℝ),
      1 ≤ ν ∧ ν ≤ Module.finrank ℝ V ∧
      (∀ j, Q j ∈ P '' Set.Iio K) ∧ (∀ j, 0 < w j) ∧
      ∀ f : V, L f = ∑ j, w j * f.val (Q j) := by
  obtain ⟨K, hK⟩ := exists_tchakaloffSet_of_dense V L hL_pos hP
  obtain ⟨g, hg⟩ := hkrein
  have hg_ne : g ≠ 0 := fun h0 ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have := hg x₀; simp [h0] at this
  have hLg : L g ≠ 0 := (hL_pos g (fun x ↦ (hg x).le) hg_ne).ne'
  obtain ⟨ν, Q, w, h1, hle, hQ, hw, hrep⟩ := hK.exists_pos_card_le_of_ne_zero ⟨g, hLg⟩
  exact ⟨K, ν, Q, w, h1, hle, hQ, hw, hrep⟩

private lemma integrable_of_continuous_compact_space [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] (f : C(X, ℝ)) :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image f.continuous.norm).isBounded.subset_closedBall 0
  exact Integrable.of_bound f.continuous.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hC ⟨x, Set.mem_univ x, rfl⟩)

/-- **Wilhelmsen's Theorem for Full-Support Measures on Compact Spaces**: on a nonempty compact
`OpensMeasurableSpace` `X` with finite open-positive measure `μ`, any finite-dimensional subspace
`V ⊆ C(X, ℝ)` containing `1` and any dense sequence `P : ℕ → X` yield a finite prefix
`P '' Set.Iio K` supporting an exact positive quadrature rule of cardinality
`1 ≤ ν ≤ Module.finrank ℝ V`. -/
theorem exists_tchakaloffSet_integral [CompactSpace X] [Nonempty X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V] (h1 : (1 : C(X, ℝ)) ∈ V)
    {P : ℕ → X} (hP : DenseRange P) :
    ∃ (K ν : ℕ) (Q : Fin ν → X) (w : Fin ν → ℝ),
      1 ≤ ν ∧ ν ≤ Module.finrank ℝ V ∧
      (∀ j, Q j ∈ P '' Set.Iio K) ∧ (∀ j, 0 < w j) ∧
      IsExactQuadrature μ V Q w := by
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, f.val x ∂μ
      map_add' := fun f g ↦
        integral_add (integrable_of_continuous_compact_space f.val)
          (integrable_of_continuous_compact_space g.val)
      map_smul' := fun c f ↦ by
        simpa using integral_const_mul (μ := μ) c (fun x ↦ f.val x) }
  have hL_pos : ∀ f : V, (∀ x : X, 0 ≤ f.val x) → f ≠ 0 → 0 < L f := fun f hf_nn hf_ne ↦ by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : X, 0 < f.val x₀ := by
      by_contra hall; push Not at hall
      exact hf_ne (Subtype.ext (by ext x; exact le_antisymm (hall x) (hf_nn x)))
    let c := f.val x₀ / 2
    have hc : 0 < c := half_pos hx₀
    let U : Set X := {x | c < f.val x}
    have hU_open : IsOpen U := isOpen_lt continuous_const f.val.continuous
    have hU_ne : U.Nonempty := ⟨x₀, by dsimp [U, c]; linarith⟩
    have hμU : 0 < μ.real U := ENNReal.toReal_pos (hU_open.measure_pos μ hU_ne).ne'
      (measure_ne_top μ U)
    have hf_int : Integrable f.val μ := integrable_of_continuous_compact_space f.val
    have hminor : Integrable (U.indicator (fun _ ↦ c)) μ :=
      (integrable_const c).indicator hU_open.measurableSet
    have hle_fn : ∀ x : X, U.indicator (fun _ ↦ c) x ≤ f.val x := fun x ↦ by
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]; exact (hx : c < f.val x).le
      · rw [Set.indicator_of_notMem hx]; exact hf_nn x
    have hint_le : ∫ x, U.indicator (fun _ ↦ c) x ∂μ ≤ ∫ x, f.val x ∂μ :=
      integral_mono hminor hf_int hle_fn
    have hind_eq : ∫ x, U.indicator (fun _ ↦ c) x ∂μ = μ.real U * c := by
      rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul]
    have hpos : 0 < μ.real U * c := mul_pos hμU hc
    change 0 < ∫ x, f.val x ∂μ
    linarith
  obtain ⟨K, ν, Q, w, h1_le, hle, hQ, hw, hrep⟩ := exists_tchakaloffSet_of_krein V L hL_pos
    ⟨⟨1, h1⟩, fun _ ↦ by simp⟩ hP
  refine ⟨K, ν, Q, w, h1_le, hle, hQ, hw, fun f hf ↦ ?_⟩
  have hEq := (hrep ⟨f, hf⟩).symm
  simpa [L] using hEq

end Wilhelmsen

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private noncomputable abbrev unitIccMeasure : Measure (Set.Icc (0 : ℝ) 1) :=
  Measure.comap Subtype.val volume

private abbrev unitIccCoord : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩

private lemma integral_unitIcc_eq (f : C(Set.Icc (0 : ℝ) 1, ℝ)) (g : ℝ → ℝ)
    (hfg : ∀ x : Set.Icc (0 : ℝ) 1, f x = g x) :
    ∫ x, f x ∂unitIccMeasure = ∫ t in (0 : ℝ)..1, g t := by
  have h1 : ∫ x, f x ∂unitIccMeasure = ∫ t in Set.Icc (0 : ℝ) 1, g t := by
    simpa [unitIccMeasure, hfg] using
      integral_subtype_comap (μ := (volume : Measure ℝ)) (s := Set.Icc (0 : ℝ) 1)
        measurableSet_Icc g
  rw [h1, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

private lemma isFiniteMeasure_unitIcc : IsFiniteMeasure unitIccMeasure := ⟨by
  rw [unitIccMeasure,
    MeasurableEmbedding.comap_apply (MeasurableEmbedding.subtypeVal measurableSet_Icc)]
  simp only [Set.image_univ, Subtype.range_coe_subtype]
  change volume (Set.Icc (0 : ℝ) 1) < ⊤
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_lt_top⟩

/-- **Positive Tchakaloff set witness**: `{0, 1} ⊂ [0, 1]` is a Tchakaloff set for the
2-dimensional space `span {1, x}` on `[0, 1]` under Lebesgue measure, represented by the
trapezoidal weights `(1/2, 1/2)`. -/
theorem isTchakaloffSet_endpoints_Icc :
    let μ : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
    let coord : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
    let V : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
      Submodule.span ℝ {(1 : C(Set.Icc (0 : ℝ) 1, ℝ)), coord}
    let L : V →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ ∫ x, f.val x ∂μ
        map_add' := fun f g ↦ by
          have := isFiniteMeasure_unitIcc
          exact integral_add (integrable_of_continuous_compact_space f.val)
            (integrable_of_continuous_compact_space g.val)
        map_smul' := fun c f ↦ by
          simpa using integral_const_mul (μ := μ) c (fun x ↦ f.val x) }
    IsTchakaloffSet V L
      {(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1), ⟨1, by norm_num⟩} := by
  classical
  intro μ coord V L
  have hli : LinearIndependent ℝ ![(1 : C(Set.Icc (0 : ℝ) 1, ℝ)), coord] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g ⟨0, by norm_num⟩) hc
    have h1 := congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g ⟨1, by norm_num⟩) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_apply,
      zero_apply] at h0 h1
    dsimp [coord] at h0 h1
    fin_cases i <;> dsimp <;> linarith
  have hdim : 2 ≤ Module.finrank ℝ V := by
    have hcard : 2 ≤ Module.finrank ℝ (Submodule.span ℝ
        (Set.range ![(1 : C(Set.Icc (0 : ℝ) 1, ℝ)), coord])) := by
      rw [finrank_span_eq_card hli]; norm_num
    have hr : Set.range ![(1 : C(Set.Icc (0 : ℝ) 1, ℝ)), coord] =
        {(1 : C(Set.Icc (0 : ℝ) 1, ℝ)), coord} := by
      ext g; simp; tauto
    rwa [hr] at hcard
  refine ⟨2, ![(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1), ⟨1, by norm_num⟩],
    ![(1 / 2 : ℝ), 1 / 2], hdim, fun j ↦ by fin_cases j <;> simp,
    fun j ↦ by fin_cases j <;> norm_num, fun f ↦ ?_⟩
  have hspan := f.property
  change L f = ∑ j : Fin 2, (![(1 / 2 : ℝ), 1 / 2] j) *
    f.val (![(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1), ⟨1, by norm_num⟩] j)
  have hq : IsExactQuadrature μ V
      ![(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1), ⟨1, by norm_num⟩] ![(1 / 2 : ℝ), 1 / 2] := by
    have := isFiniteMeasure_unitIcc
    dsimp only [V]
    rw [isExactQuadrature_span_iff (μ := μ)
      (fun g _ ↦ integrable_of_continuous_compact_space g)]
    rintro g (rfl | rfl)
    · rw [integral_unitIcc_eq 1 (fun _ ↦ 1) (fun _ ↦ rfl)]; simp [Fin.sum_univ_two]; norm_num
    · rw [integral_unitIcc_eq unitIccCoord (fun t ↦ t) (fun _ ↦ rfl), integral_id]
      simp [Fin.sum_univ_two]; dsimp [coord]; norm_num
  exact (hq f.val hspan).symm

/-- **Krein-sign sharpness witness**: on the 2-point space `Bool`,
`V = span {fun b ↦ if b then 1 else -1}` has dimension `1` and contains a nowhere-vanishing
function yet no strictly positive function; the zero functional `L = 0` vacuously satisfies
`L f > 0` for all nonzero nonnegative `f ∈ V`, and while `ν = 0` represents `L`, no positive
quadrature rule with `1 ≤ ν ≤ Module.finrank ℝ V` can represent `L`. -/
theorem not_exists_pos_rule_two_points_nonkrein :
    let φ : C(Bool, ℝ) := ⟨fun b ↦ if b then 1 else -1, continuous_of_discreteTopology⟩
    let V : Submodule ℝ C(Bool, ℝ) := Submodule.span ℝ {φ}
    let L : V →ₗ[ℝ] ℝ := 0
    (∀ f : V, (∀ x : Bool, 0 ≤ f.val x) → f ≠ 0 → 0 < L f) ∧
    (¬ ∃ (ν : ℕ) (Q : Fin ν → Bool) (w : Fin ν → ℝ),
      1 ≤ ν ∧ ν ≤ Module.finrank ℝ V ∧ (∀ j, 0 < w j) ∧
        ∀ f : V, L f = ∑ j, w j * f.val (Q j)) := by
  intro φ V L
  refine ⟨fun f hf_nn hf_ne ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp f.property
    have h0 := hf_nn false
    have h1 := hf_nn true
    have hc0 : c = 0 := by
      have hf_false : f.val false = -c := by
        simpa [φ] using congrArg (fun g : C(Bool, ℝ) ↦ g false) hc.symm
      have hf_true : f.val true = c := by
        simpa [φ] using congrArg (fun g : C(Bool, ℝ) ↦ g true) hc.symm
      linarith
    exfalso; apply hf_ne; ext x
    have := congrArg (fun g : C(Bool, ℝ) ↦ g x) hc
    simpa [hc0] using this.symm, ?_⟩
  rintro ⟨ν, Q, w, hν, hle, hw, hrep⟩
  have hdim : Module.finrank ℝ V ≤ 1 := by
    simpa using finrank_span_le_card ({φ} : Set C(Bool, ℝ))
  have hν1 : ν = 1 := by omega
  subst hν1
  have h0 := hrep ⟨φ, Submodule.subset_span (Set.mem_singleton φ)⟩
  simp only [L, LinearMap.zero_apply, Fin.sum_univ_one] at h0
  have hw0 := hw 0
  cases hQ : Q 0 <;> simp [φ, hQ] at h0 <;> linarith

/-- **Non-density barrier witness**: `{1/2} ⊂ [0, 1]` is not a Tchakaloff set for
`span {1, x, x^2}` under Lebesgue measure on `[0, 1]`. -/
theorem not_isTchakaloffSet_midpoint_quadratic_Icc :
    let μ : Measure (Set.Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
    let coord : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
    let unitSq : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ (x : ℝ) ^ 2, continuous_subtypeVal.pow 2⟩
    let V : Submodule ℝ C(Set.Icc (0 : ℝ) 1, ℝ) :=
      Submodule.span ℝ {(1 : C(Set.Icc (0 : ℝ) 1, ℝ)), coord, unitSq}
    let L : V →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ ∫ x, f.val x ∂μ
        map_add' := fun f g ↦ by
          have := isFiniteMeasure_unitIcc
          exact integral_add (integrable_of_continuous_compact_space f.val)
            (integrable_of_continuous_compact_space g.val)
        map_smul' := fun c f ↦ by
          simpa using integral_const_mul (μ := μ) c (fun x ↦ f.val x) }
    ¬ IsTchakaloffSet V L {(⟨1 / 2, by norm_num⟩ : Set.Icc (0 : ℝ) 1)} := by
  intro μ coord unitSq V L ⟨ν, Q, w, _, hQ, _, hrep⟩
  have h1 := hrep ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩
  have hsq := hrep ⟨unitSq, Submodule.subset_span
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
  have hQ_eq : ∀ j : Fin ν, Q j = ⟨1 / 2, by norm_num⟩ := fun j ↦
    Set.mem_singleton_iff.mp (hQ j)
  have hint1 : L ⟨1, Submodule.subset_span (Set.mem_insert _ _)⟩ = 1 := by
    change ∫ x, (1 : C(Set.Icc (0 : ℝ) 1, ℝ)) x ∂μ = 1
    rw [integral_unitIcc_eq 1 (fun _ ↦ 1) (fun _ ↦ rfl)]; simp
  have hintSq : L ⟨unitSq, Submodule.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩ = 1 / 3 := by
    change ∫ x, unitSq x ∂μ = 1 / 3
    rw [integral_unitIcc_eq unitSq (fun t ↦ t ^ 2) (fun _ ↦ rfl), integral_pow]; norm_num
  rw [hint1] at h1
  rw [hintSq] at hsq
  have hsum1 : ∑ j : Fin ν, w j = 1 := by simpa [hQ_eq] using h1.symm
  have hsumSq : (∑ j : Fin ν, w j) * (1 / 4 : ℝ) = 1 / 3 := by
    have hterm : ∑ j : Fin ν, w j * unitSq (Q j) = (∑ j : Fin ν, w j) * (1 / 4 : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hQ_eq j]; simp [unitSq]; norm_num
    linarith [hterm, hsq]
  rw [hsum1] at hsumSq
  norm_num at hsumSq

end Witnesses

end Quadrature

end
