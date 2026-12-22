module

public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Khmaladze Unitary Transformations and Orthonormal Frame Alignment

Hilbert-space geometry of Householder vector swaps, iterated orthonormal frame alignment,
orthogonal residual intertwining, and the Khmaladze-2 unitary transformation between $L^2$ spaces
of mutually absolutely continuous probability laws, following E. Khmaladze (2016), *Unitary
transformations, empirical processes and distribution free testing*, Bernoulli 22(1), 563–588.

## Main declarations

- `Statistics.unitarySwap`, `Statistics.unitarySwap_apply_left`,
  `Statistics.unitarySwap_apply_eq_sub_of_norm_one`: self-adjoint involutive reflection across
  $(\mathbb{R}(u - v))^\perp$ swapping equal-norm vectors with explicit Householder formula.
- `Statistics.frameAlign`, `Statistics.alignedSourceVec`, `Statistics.frameAlign_apply_source`,
  `Statistics.frameAlign_apply_of_orthogonal`: iterated Householder orthonormal frame alignment.
- `Statistics.orthResidual`, `Statistics.frameAlign_orthResidual`,
  `Statistics.exists_orthonormal_naive_swap_failure`: orthogonal residual operator, unitary
  intertwining, and $\mathbb{R}^2$ naive-composition counterexample.
- `MeasureTheory.constOneL2`, `MeasureTheory.rnSqrtIso`,
  `MeasureTheory.coeFn_rnSqrtIso_withDensity_ofReal`: constant-one $L^2$ element and Radon–Nikodym
  square-root isometry $L^2(F) \simeq_{\ell_i} L^2(G)$.
- `MeasureTheory.likelihoodRootLp`, `MeasureTheory.khmaladzeCenterOp`,
  `MeasureTheory.khmaladzeMeanZeroIso`: root-likelihood element and mean-centering Khmaladze
  reflection transporting $L^2_0(F)$ onto $L^2_0(G)$.
- `MeasureTheory.khmaladze2Iso`, `MeasureTheory.khmaladze2ZeroMeanIso`,
  `MeasureTheory.khmaladze2BasisLp`, `MeasureTheory.khmaladze2BasisZeroMean`,
  `MeasureTheory.zeroMeanBasisAugmentConstOne`, `MeasureTheory.khmaladze2AugmentedBasis`:
  score-aligning Khmaladze-2 unitary equivalence and Hilbert basis transport.

## References

* Xiangyu Zhang, Sara Algeri, *A New Class of Asymptotically Distribution-Free Smooth Tests*,
  arXiv:2508.01973 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace Statistics

/-! ### Unitary Vector Swaps and Householder Reflections -/

section UnitarySwap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Orthogonal reflection across the hyperplane $(\mathbb{R}(u - v))^\perp$ in a real inner product
space $H$, interchanging equal-norm vectors while fixing vectors orthogonal to $u - v$. -/
noncomputable def unitarySwap (u v : H) : H ≃ₗᵢ[ℝ] H :=
  (Submodule.span ℝ {u - v})ᗮ.reflection

lemma unitarySwap_def (u v : H) : unitarySwap u v = (Submodule.span ℝ {u - v})ᗮ.reflection := rfl

/-- At $u = v$, `Statistics.unitarySwap u u` reduces to the identity isometric equivalence. -/
@[simp, grind =]
theorem unitarySwap_self (u : H) : unitarySwap u u = LinearIsometryEquiv.refl ℝ H := by
  ext x
  exact Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by rw [sub_self, inner_zero_right]))

/-- The inverse of `Statistics.unitarySwap u v` is `Statistics.unitarySwap u v` itself. -/
@[simp, grind =]
theorem unitarySwap_symm (u v : H) : (unitarySwap u v).symm = unitarySwap u v :=
  Submodule.reflection_symm

/-- Applying `Statistics.unitarySwap u v` twice returns the original vector. -/
@[simp, grind =]
theorem unitarySwap_involutive (u v x : H) : unitarySwap u v (unitarySwap u v x) = x :=
  (Submodule.span ℝ {u - v})ᗮ.reflection_reflection x

/-- Self-composition of `Statistics.unitarySwap u v` is the identity isometric equivalence. -/
@[simp, grind =]
theorem unitarySwap_trans_self (u v : H) :
    (unitarySwap u v).trans (unitarySwap u v) = LinearIsometryEquiv.refl ℝ H :=
  Submodule.reflection_trans_reflection _

private lemma reflection_congr {K₁ K₂ : Submodule ℝ H}
    [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection] (h : K₁ = K₂) :
    K₁.reflection = K₂.reflection := by
  subst h; rfl

/-- Symmetry of `Statistics.unitarySwap` in its two defining vectors: $R_{u, v} = R_{v, u}$. -/
theorem unitarySwap_comm (u v : H) : unitarySwap u v = unitarySwap v u := by
  refine reflection_congr (congrArg Submodule.orthogonal (le_antisymm ?_ ?_))
  · rw [Submodule.span_singleton_le_iff_mem]
    simpa using Submodule.smul_mem (Submodule.span ℝ {v - u}) (-1 : ℝ)
      (Submodule.mem_span_singleton_self (v - u))
  · rw [Submodule.span_singleton_le_iff_mem]
    simpa using Submodule.smul_mem (Submodule.span ℝ {u - v}) (-1 : ℝ)
      (Submodule.mem_span_singleton_self (u - v))

/-- Self-adjointness of `Statistics.unitarySwap u v` with respect to the real inner product. -/
theorem inner_unitarySwap_left (u v x y : H) :
    ⟪unitarySwap u v x, y⟫_ℝ = ⟪x, unitarySwap u v y⟫_ℝ := by
  conv_lhs => rw [← unitarySwap_involutive u v y]
  exact (unitarySwap u v).inner_map_map x (unitarySwap u v y)

/-- `Statistics.unitarySwap u v` negates the difference vector $u - v$. -/
theorem unitarySwap_apply_sub (u v : H) : unitarySwap u v (u - v) = -(u - v) :=
  Submodule.reflection_orthogonalComplement_singleton_eq_neg (u - v)

/-- Whenever $\|u\| = \|v\|$, `Statistics.unitarySwap u v` maps $u$ to $v$. -/
theorem unitarySwap_apply_left {u v : H} (h : ‖u‖ = ‖v‖) : unitarySwap u v u = v :=
  Submodule.reflection_sub h

/-- Whenever $\|u\| = \|v\|$, `Statistics.unitarySwap u v` maps $v$ to $u$. -/
theorem unitarySwap_apply_right {u v : H} (h : ‖u‖ = ‖v‖) : unitarySwap u v v = u := by
  rw [unitarySwap_comm]; exact unitarySwap_apply_left h.symm

/-- Any vector orthogonal to $u - v$ is fixed by `Statistics.unitarySwap u v`. -/
theorem unitarySwap_apply_of_orthogonal_sub {u v x : H} (h : ⟪u - v, x⟫_ℝ = 0) :
    unitarySwap u v x = x :=
  Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h)

/-- Any vector orthogonal to both $u$ and $v$ is fixed by `Statistics.unitarySwap u v`. -/
theorem unitarySwap_apply_of_orthogonal {u v x : H} (hu : ⟪u, x⟫_ℝ = 0) (hv : ⟪v, x⟫_ℝ = 0) :
    unitarySwap u v x = x :=
  unitarySwap_apply_of_orthogonal_sub (by rw [inner_sub_left, hu, hv, sub_zero])

/-- Householder rank-one perturbation formula for `Statistics.unitarySwap u v` when $u \ne v$:
$R_{u, v} x = x - \frac{2\langle u - v, x\rangle}{\|u - v\|^2}(u - v)$. -/
theorem unitarySwap_apply_eq_sub_two_div_norm_sq {u v : H} (hne : u ≠ v) (x : H) :
    unitarySwap u v x = x - (2 * ⟪u - v, x⟫_ℝ / ‖u - v‖ ^ 2) • (u - v) := by
  have hnorm_pos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  set α : ℝ := ⟪u - v, x⟫_ℝ / ‖u - v‖ ^ 2
  set w : H := x - α • (u - v)
  have hw_orth : ⟪u - v, w⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hnorm_pos.ne', sub_self]
  calc
    unitarySwap u v x = unitarySwap u v (w + α • (u - v)) := by rw [sub_add_cancel]
    _ = unitarySwap u v w + α • unitarySwap u v (u - v) := by rw [map_add, map_smul]
    _ = w - α • (u - v) := by
      rw [unitarySwap_apply_of_orthogonal_sub hw_orth, unitarySwap_apply_sub, smul_neg]; abel
    _ = x - (2 * ⟪u - v, x⟫_ℝ / ‖u - v‖ ^ 2) • (u - v) := by
      dsimp only [w, α]; rw [sub_sub, ← add_smul]; congr 2; ring

/-- Squared distance identity $\|u - v\|^2 = 2(1 - \langle u, v\rangle)$ for unit vectors. -/
theorem norm_sub_sq_of_norm_one {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u - v‖ ^ 2 = 2 * (1 - ⟪u, v⟫_ℝ) := by
  rw [norm_sub_sq_real, hu, hv]; ring

/-- For distinct unit vectors $\|u\| = \|v\| = 1$ with $u \ne v$, $1 - \langle u, v\rangle > 0$. -/
theorem one_sub_inner_pos_of_norm_one_of_ne {u v : H}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) : 0 < 1 - ⟪u, v⟫_ℝ := by
  have hsq : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  rw [norm_sub_sq_of_norm_one hu hv] at hsq; linarith

/-- Explicit Khmaladze Householder formula for distinct unit vectors ($\|u\| = \|v\| = 1$,
$u \ne v$): $R_{u, v} x = x - \frac{\langle u - v, x\rangle}{1 - \langle u, v\rangle}(u - v)$. -/
theorem unitarySwap_apply_eq_sub_of_norm_one {u v : H}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v) (x : H) :
    unitarySwap u v x = x - (⟪u - v, x⟫_ℝ / (1 - ⟪u, v⟫_ℝ)) • (u - v) := by
  have hpos : 0 < 1 - ⟪u, v⟫_ℝ := one_sub_inner_pos_of_norm_one_of_ne hu hv hne
  rw [unitarySwap_apply_eq_sub_two_div_norm_sq hne x, norm_sub_sq_of_norm_one hu hv]
  congr 2
  rw [div_eq_div_iff (mul_ne_zero two_ne_zero hpos.ne') hpos.ne']; ring

end UnitarySwap

/-! ### Iterated Householder Frame Alignment and Orthogonal Residuals -/

section FrameAlign

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Iterated Householder unitary alignment operator $W_{b, c}^{(p)} : H \simeq_{\ell_i} H$ defined
recursively on $p \in \mathbb{N}$: for $p = 0$ it is the identity, and for $p + 1$ it composes the
prefix alignment $U = W_{b', c'}^{(p)}$ with `unitarySwap (U (c (Fin.last p))) (b (Fin.last p))`. -/
noncomputable def frameAlign : ∀ {p : ℕ}, (Fin p → H) → (Fin p → H) → (H ≃ₗᵢ[ℝ] H)
  | 0, _, _ => LinearIsometryEquiv.refl ℝ H
  | p + 1, b, c =>
    let U := frameAlign (b ∘ Fin.castSucc) (c ∘ Fin.castSucc)
    U.trans (unitarySwap (U (c (Fin.last p))) (b (Fin.last p)))

@[simp, grind =]
theorem frameAlign_zero (b c : Fin 0 → H) : frameAlign b c = LinearIsometryEquiv.refl ℝ H := rfl

/-- Recursive step $p + 1$ of `Statistics.frameAlign`. -/
theorem frameAlign_succ {p : ℕ} (b c : Fin (p + 1) → H) :
    frameAlign b c = (frameAlign (b ∘ Fin.castSucc) (c ∘ Fin.castSucc)).trans
      (unitarySwap (frameAlign (b ∘ Fin.castSucc) (c ∘ Fin.castSucc) (c (Fin.last p)))
        (b (Fin.last p))) := rfl

/-- Intermediate aligned source vector $\widetilde{c}_k = W_{(b_0,\dots,b_{k-1}),
(c_0,\dots,c_{k-1})}^{(k)}(c_k)$ obtained after applying the first $k$ Householder reflections. -/
noncomputable def alignedSourceVec {p : ℕ} (b c : Fin p → H) (k : Fin p) : H :=
  frameAlign (p := k.val)
    (fun i ↦ b ⟨i.val, i.isLt.trans k.isLt⟩) (fun i ↦ c ⟨i.val, i.isLt.trans k.isLt⟩) (c k)

lemma alignedSourceVec_def {p : ℕ} (b c : Fin p → H) (k : Fin p) :
    alignedSourceVec b c k = frameAlign (p := k.val)
      (fun i ↦ b ⟨i.val, i.isLt.trans k.isLt⟩) (fun i ↦ c ⟨i.val, i.isLt.trans k.isLt⟩) (c k) :=
  rfl

@[simp, grind =]
theorem alignedSourceVec_zero {p : ℕ} (b c : Fin (p + 1) → H) : alignedSourceVec b c 0 = c 0 := rfl

@[simp]
theorem alignedSourceVec_last {p : ℕ} (b c : Fin (p + 1) → H) :
    alignedSourceVec b c (Fin.last p) =
      frameAlign (b ∘ Fin.castSucc) (c ∘ Fin.castSucc) (c (Fin.last p)) := rfl

@[simp]
theorem alignedSourceVec_castSucc {p : ℕ} (b c : Fin (p + 1) → H) (j : Fin p) :
    alignedSourceVec b c j.castSucc = alignedSourceVec (b ∘ Fin.castSucc) (c ∘ Fin.castSucc) j :=
  rfl

/-- Each intermediate aligned vector $\widetilde{c}_k$ has the same norm as $c_k$. -/
@[simp, grind =]
theorem norm_alignedSourceVec {p : ℕ} (b c : Fin p → H) (k : Fin p) :
    ‖alignedSourceVec b c k‖ = ‖c k‖ :=
  LinearIsometryEquiv.norm_map _ (c k)

/-- Any vector $z \in H$ orthogonal to every $b_k$ and every $c_k$ is fixed by
`Statistics.frameAlign b c`. -/
theorem frameAlign_apply_of_orthogonal {p : ℕ} {b c : Fin p → H} {z : H}
    (hbz : ∀ k, ⟪b k, z⟫_ℝ = 0) (hcz : ∀ k, ⟪c k, z⟫_ℝ = 0) : frameAlign b c z = z := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [frameAlign_succ, LinearIsometryEquiv.trans_apply]
    set U := frameAlign (b ∘ Fin.castSucc) (c ∘ Fin.castSucc)
    have hUz : U z = z := ih (fun j ↦ hbz j.castSucc) (fun j ↦ hcz j.castSucc)
    rw [hUz]
    exact unitarySwap_apply_of_orthogonal
      (by rw [← hUz, U.inner_map_map]; exact hcz (Fin.last p)) (hbz (Fin.last p))

/-- If $z \in H$ is orthogonal to every $b_k$ and every $c_k$, then every intermediate aligned
vector $\widetilde{c}_k$ remains orthogonal to $z$. -/
theorem inner_alignedSourceVec_of_orthogonal {p : ℕ} {b c : Fin p → H} {z : H}
    (hbz : ∀ k, ⟪b k, z⟫_ℝ = 0) (hcz : ∀ k, ⟪c k, z⟫_ℝ = 0) (k : Fin p) :
    ⟪alignedSourceVec b c k, z⟫_ℝ = 0 := by
  rw [alignedSourceVec_def]
  set U := frameAlign (p := k.val)
    (fun i ↦ b ⟨i.val, i.isLt.trans k.isLt⟩) (fun i ↦ c ⟨i.val, i.isLt.trans k.isLt⟩)
  have hUz : U z = z := frameAlign_apply_of_orthogonal
    (fun i ↦ hbz ⟨i.val, i.isLt.trans k.isLt⟩) (fun i ↦ hcz ⟨i.val, i.isLt.trans k.isLt⟩)
  rw [← hUz, U.inner_map_map]; exact hcz k

private theorem frameAlign_orthonormal_aux :
    ∀ (p : ℕ) {b c : Fin p → H}, Orthonormal ℝ b → Orthonormal ℝ c →
      (∀ k : Fin p, frameAlign b c (c k) = b k) ∧
      (∀ j k : Fin p, j < k → ⟪alignedSourceVec b c k, b j⟫_ℝ = 0)
  | 0, _, _, _, _ => ⟨fun k ↦ Fin.elim0 k, fun j ↦ Fin.elim0 j⟩
  | p + 1, b, c, hb, hc => by
    have hb' : Orthonormal ℝ (b ∘ Fin.castSucc) := hb.comp Fin.castSucc (Fin.castSucc_injective p)
    have hc' : Orthonormal ℝ (c ∘ Fin.castSucc) := hc.comp Fin.castSucc (Fin.castSucc_injective p)
    obtain ⟨ih_align, ih_orth⟩ := frameAlign_orthonormal_aux p hb' hc'
    set U := frameAlign (b ∘ Fin.castSucc) (c ∘ Fin.castSucc)
    have h_orth_last : ∀ i : Fin p, ⟪alignedSourceVec b c (Fin.last p), b i.castSucc⟫_ℝ = 0 := by
      intro i
      rw [alignedSourceVec_last, show b i.castSucc = U (c i.castSucc) from (ih_align i).symm,
        U.inner_map_map]
      exact hc.inner_eq_zero (Fin.castSucc_lt_last i).ne'
    have h_orth_all : ∀ j k : Fin (p + 1), j < k → ⟪alignedSourceVec b c k, b j⟫_ℝ = 0 := by
      intro j k
      refine Fin.lastCases ?_ ?_ k
      · intro hjl
        exact h_orth_last ⟨j.val, hjl⟩
      · intro k₀ hjk₀
        have hjlt : j.val < p := Nat.lt_trans (Fin.lt_def.mp hjk₀) k₀.isLt
        exact ih_orth ⟨j.val, hjlt⟩ k₀ (Fin.lt_def.mp hjk₀)
    refine ⟨fun k ↦ ?_, h_orth_all⟩
    rw [frameAlign_succ, LinearIsometryEquiv.trans_apply]
    refine Fin.lastCases ?_ ?_ k
    · exact unitarySwap_apply_left (by rw [U.norm_map, hc.norm_eq_one, hb.norm_eq_one])
    · intro j
      rw [show U (c j.castSucc) = b j.castSucc from ih_align j]
      exact unitarySwap_apply_of_orthogonal (h_orth_last j)
        (hb.inner_eq_zero (Fin.castSucc_lt_last j).ne')

/-- For orthonormal $p$-tuples $b$ and $c$, each intermediate vector $\widetilde{c}_k$ is orthogonal
to every previously aligned target vector $b_j$ with $j < k$. -/
theorem inner_alignedSourceVec_target_of_lt {p : ℕ} {b c : Fin p → H}
    (hb : Orthonormal ℝ b) (hc : Orthonormal ℝ c) {j k : Fin p} (hjk : j < k) :
    ⟪alignedSourceVec b c k, b j⟫_ℝ = 0 :=
  (frameAlign_orthonormal_aux p hb hc).2 j k hjk

/-- Exact Householder frame alignment: if $b$ and $c$ are orthonormal $p$-tuples in $H$, then
`frameAlign b c` maps $c_k$ to $b_k$ for every $k \in \{0, \dots, p - 1\}$. -/
theorem frameAlign_apply_source {p : ℕ} {b c : Fin p → H}
    (hb : Orthonormal ℝ b) (hc : Orthonormal ℝ c) (k : Fin p) : frameAlign b c (c k) = b k :=
  (frameAlign_orthonormal_aux p hb hc).1 k

section OrthResidual

variable {ι : Type*} [Fintype ι]

/-- Orthogonal residual operator $\Pi_b^\perp x = x - \sum_{k \in \iota} \langle b_k, x\rangle b_k$
associated with a finite family $b : \iota \to H$. -/
noncomputable def orthResidual (b : ι → H) (x : H) : H := x - ∑ k : ι, ⟪b k, x⟫_ℝ • b k

lemma orthResidual_def (b : ι → H) (x : H) : orthResidual b x = x - ∑ k : ι, ⟪b k, x⟫_ℝ • b k := rfl

@[simp, grind =]
theorem orthResidual_zero (b : ι → H) : orthResidual b 0 = 0 := by simp [orthResidual_def]

/-- Additivity of `Statistics.orthResidual b`. -/
theorem orthResidual_add (b : ι → H) (x y : H) :
    orthResidual b (x + y) = orthResidual b x + orthResidual b y := by
  simp only [orthResidual_def, inner_add_right, add_smul, Finset.sum_add_distrib]; abel

/-- Scalar homogeneity of `Statistics.orthResidual b`. -/
theorem orthResidual_smul (b : ι → H) (r : ℝ) (x : H) :
    orthResidual b (r • x) = r • orthResidual b x := by
  simp only [orthResidual_def, inner_smul_right, smul_sub, Finset.smul_sum, mul_smul]

/-- Any vector orthogonal to all $b_k$ is fixed by `Statistics.orthResidual b`. -/
theorem orthResidual_eq_self_of_orthogonal {b : ι → H} {z : H} (hbz : ∀ k, ⟪b k, z⟫_ℝ = 0) :
    orthResidual b z = z := by
  simp [orthResidual_def, hbz]

/-- Pairing `orthResidual b x` against any $z \perp b_k$ equals $\langle x, z\rangle$. -/
theorem inner_orthResidual_of_orthogonal {b : ι → H} {z : H} (hbz : ∀ k, ⟪b k, z⟫_ℝ = 0) (x : H) :
    ⟪orthResidual b x, z⟫_ℝ = ⟪x, z⟫_ℝ := by
  rw [orthResidual_def, inner_sub_left, sum_inner]; simp [inner_smul_left, hbz]

/-- When $b$ is orthonormal, `orthResidual b x` is orthogonal to every $b_k$. -/
theorem inner_orthResidual_self {b : ι → H} (hb : Orthonormal ℝ b) (k : ι) (x : H) :
    ⟪b k, orthResidual b x⟫_ℝ = 0 := by
  rw [orthResidual_def, inner_sub_right, hb.inner_right_fintype (fun j ↦ ⟪b j, x⟫_ℝ) k, sub_self]

/-- Idempotence of `Statistics.orthResidual b` when $b$ is an orthonormal family. -/
theorem orthResidual_idem {b : ι → H} (hb : Orthonormal ℝ b) (x : H) :
    orthResidual b (orthResidual b x) = orthResidual b x :=
  orthResidual_eq_self_of_orthogonal fun k ↦ inner_orthResidual_self hb k x

/-- Residual inner-product decomposition under an orthonormal family $b$. -/
theorem inner_orthResidual_orthResidual {b : ι → H} (hb : Orthonormal ℝ b) (x y : H) :
    ⟪orthResidual b x, orthResidual b y⟫_ℝ = ⟪x, y⟫_ℝ - ∑ k : ι, ⟪b k, x⟫_ℝ * ⟪b k, y⟫_ℝ := by
  rw [inner_orthResidual_of_orthogonal (fun k ↦ inner_orthResidual_self hb k y) x,
    orthResidual_def, inner_sub_right, inner_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_smul_right, real_inner_comm x (b k), mul_comm]

end OrthResidual

/-- Coordinate intertwining under `Statistics.frameAlign` for orthonormal $p$-tuples $b$ and $c$. -/
theorem inner_target_frameAlign {p : ℕ} {b c : Fin p → H}
    (hb : Orthonormal ℝ b) (hc : Orthonormal ℝ c) (k : Fin p) (x : H) :
    ⟪b k, frameAlign b c x⟫_ℝ = ⟪c k, x⟫_ℝ := by
  rw [← frameAlign_apply_source hb hc k, (frameAlign b c).inner_map_map]

/-- Residual projection intertwining under `Statistics.frameAlign` for orthonormal $b$ and $c$. -/
theorem frameAlign_orthResidual {p : ℕ} {b c : Fin p → H}
    (hb : Orthonormal ℝ b) (hc : Orthonormal ℝ c) (x : H) :
    frameAlign b c (orthResidual c x) = orthResidual b (frameAlign b c x) := by
  rw [orthResidual_def, orthResidual_def, map_sub, map_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, frameAlign_apply_source hb hc k, inner_target_frameAlign hb hc k]

end FrameAlign

/-- On `EuclideanSpace ℝ (Fin 2)`, there exist orthonormal pairs $b, c$ with
$\langle c_1, b_0\rangle \ne 0$ for which the naive composition `unitarySwap (c 0) (b 0)` followed
by `unitarySwap (c 1) (b 1)` fails to send $c_0$ to $b_0$, whereas `frameAlign b c` aligns both
$c_0 \mapsto b_0$ and $c_1 \mapsto b_1$. -/
theorem exists_orthonormal_naive_swap_failure :
    ∃ b c : Fin 2 → EuclideanSpace ℝ (Fin 2),
      Orthonormal ℝ b ∧ Orthonormal ℝ c ∧ ⟪c 1, b 0⟫_ℝ ≠ 0 ∧
        (unitarySwap (c 0) (b 0)).trans (unitarySwap (c 1) (b 1)) (c 0) ≠ b 0 ∧
        frameAlign b c (c 0) = b 0 ∧ frameAlign b c (c 1) = b 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := e
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e 1, -e 0]
  have hb : Orthonormal ℝ b := e.orthonormal
  have hc : Orthonormal ℝ c := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [c, e.orthonormal.norm_eq_one, inner_self_eq_norm_sq_to_K,
        e.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
        e.orthonormal.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)]
  have hc1b0 : ⟪c 1, b 0⟫_ℝ = -1 := by simp [b, c, e.orthonormal.norm_eq_one]
  have hc1b1 : ⟪c 1, b 1⟫_ℝ = 0 := by
    simp [b, c, e.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)]
  have hc1_ne_b1 : c 1 ≠ b 1 := by
    intro h_eq
    have h_in : ⟪c 1, b 1⟫_ℝ = 1 := by
      rw [h_eq, real_inner_self_eq_norm_sq, hb.norm_eq_one, one_pow]
    linarith
  refine ⟨b, c, hb, hc, by linarith, ?_, frameAlign_apply_source hb hc 0,
    frameAlign_apply_source hb hc 1⟩
  rw [LinearIsometryEquiv.trans_apply,
    unitarySwap_apply_left (by rw [hc.norm_eq_one, hb.norm_eq_one]),
    unitarySwap_apply_eq_sub_of_norm_one (hc.norm_eq_one 1) (hb.norm_eq_one 1) hc1_ne_b1 (b 0)]
  have hsub_in : ⟪c 1 - b 1, b 0⟫_ℝ = -1 := by
    rw [inner_sub_left, hc1b0, hb.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), sub_zero]
  rw [hsub_in, hc1b1, sub_zero, div_one, neg_one_smul, sub_neg_eq_add]
  exact fun h_eq ↦ hc1_ne_b1 (sub_eq_zero.mp (add_eq_left.mp h_eq))

end Statistics

namespace MeasureTheory

/-! ### Constant-One Element and Radon–Nikodym Square-Root $L^2$ Isometry -/

section ConstOne

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The constant-one function $\mathbf{1}_\mu$ in the real Hilbert space $L^2(\mu)$ of a finite
measure $\mu$. -/
noncomputable def constOneL2 (μ : Measure 𝒳) [IsFiniteMeasure μ] : Lp ℝ 2 μ :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ)

lemma constOneL2_def (μ : Measure 𝒳) [IsFiniteMeasure μ] :
    constOneL2 μ = indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ Set.univ) (1 : ℝ) := rfl

/-- Almost-everywhere evaluation of `MeasureTheory.constOneL2 μ` as the constant function $1$. -/
theorem coeFn_constOneL2 (μ : Measure 𝒳) [IsFiniteMeasure μ] :
    (constOneL2 μ : 𝒳 → ℝ) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
  rw [constOneL2_def]
  filter_upwards [indicatorConstLp_coeFn (E := ℝ) (p := 2) (hs := MeasurableSet.univ)
    (hμs := measure_ne_top μ Set.univ) (c := (1 : ℝ))] with x hx
  rw [hx, Set.indicator_univ]

/-- Under a probability measure $\mu$, `constOneL2 μ` has unit $L^2(\mu)$ norm. -/
@[simp, grind =]
theorem norm_constOneL2_of_isProbabilityMeasure (μ : Measure 𝒳) [IsProbabilityMeasure μ] :
    ‖constOneL2 μ‖ = 1 := by
  have hsq : ‖constOneL2 μ‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, constOneL2_def,
      L2.real_inner_indicatorConstLp_one_indicatorConstLp_one MeasurableSet.univ MeasurableSet.univ,
      Set.univ_inter, probReal_univ, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Pairing `constOneL2 μ` on the left with $f \in L^2(\mu)$ computes $\int f\,\mathrm{d}\mu$. -/
@[simp, grind =]
theorem inner_constOneL2_left {μ : Measure 𝒳} [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    ⟪constOneL2 μ, f⟫_ℝ = ∫ x, f x ∂μ := by
  rw [constOneL2_def, L2.inner_indicatorConstLp_one, setIntegral_univ]

/-- Pairing $f \in L^2(\mu)$ on the left with `constOneL2 μ` computes $\int f\,\mathrm{d}\mu$. -/
@[simp, grind =]
theorem inner_constOneL2_right {μ : Measure 𝒳} [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) :
    ⟪f, constOneL2 μ⟫_ℝ = ∫ x, f x ∂μ := by
  rw [real_inner_comm, inner_constOneL2_left]

/-- Membership in `zeroMeanL2 μ` via orthogonality to `constOneL2 μ`. -/
theorem mem_zeroMeanL2_iff_inner_constOneL2 {μ : Measure 𝒳} [IsFiniteMeasure μ] {f : Lp ℝ 2 μ} :
    f ∈ zeroMeanL2 μ ↔ ⟪f, constOneL2 μ⟫_ℝ = 0 := by
  rw [mem_zeroMeanL2_iff, inner_constOneL2_right]

/-- Identification of `zeroMeanL2 μ` as the orthogonal complement of `constOneL2 μ`. -/
theorem zeroMeanL2_eq_orthogonal_span_constOneL2 (μ : Measure 𝒳) [IsFiniteMeasure μ] :
    zeroMeanL2 μ = (Submodule.span ℝ {constOneL2 μ})ᗮ :=
  zeroMeanL2_eq_orthogonal_span_one μ

end ConstOne

section RNSqrt

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {F G : Measure 𝒳} [SigmaFinite F] [SigmaFinite G]

/-- Multiplication by $\sqrt{\mathrm{d}F / \mathrm{d}G}$ maps any $\varphi \in L^2(F)$ into
`MemLp · 2 G` when $F$ and $G$ are mutually absolutely continuous $\sigma$-finite measures. -/
theorem memLp_rnSqrt_mul (hFG : F ≪ G) (hGF : G ≪ F) (φ : Lp ℝ 2 F) :
    MemLp (fun x ↦ √((F.rnDeriv G x).toReal) * φ x) 2 G := by
  have hmeas_rn : Measurable fun x ↦ √((F.rnDeriv G x).toReal) :=
    Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv F G).ennreal_toReal
  have haesm : AEStronglyMeasurable (fun x ↦ √((F.rnDeriv G x).toReal) * φ x) G :=
    hmeas_rn.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable φ).mono_ac hGF)
  rw [memLp_two_iff_integrable_sq haesm]
  have hsq_eq : (fun x ↦ (√((F.rnDeriv G x).toReal) * φ x) ^ 2) =
      fun x ↦ (F.rnDeriv G x).toReal * φ x ^ 2 := by
    ext x; rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [hsq_eq]
  exact (integrable_toReal_rnDeriv_mul_iff hFG).mpr (Lp.memLp φ).integrable_sq

/-- Composing the $\sqrt{\mathrm{d}F / \mathrm{d}G}$ and $\sqrt{\mathrm{d}G / \mathrm{d}F}$ `toLp`
maps recovers the original element of $L^2(F)$. -/
theorem rnSqrt_toLp_left_inv (hFG : F ≪ G) (hGF : G ≪ F) (φ : Lp ℝ 2 F) :
    (memLp_rnSqrt_mul hGF hFG ((memLp_rnSqrt_mul hFG hGF φ).toLp _)).toLp _ = φ := by
  rw [Lp.ext_iff]
  set ψ : Lp ℝ 2 G := (memLp_rnSqrt_mul hFG hGF φ).toLp _
  have h1 : (ψ : 𝒳 → ℝ) =ᵐ[F] fun x ↦ √((F.rnDeriv G x).toReal) * φ x :=
    hFG.ae_eq (MemLp.coeFn_toLp (memLp_rnSqrt_mul hFG hGF φ))
  have h2 : ((memLp_rnSqrt_mul hGF hFG ψ).toLp _ : 𝒳 → ℝ) =ᵐ[F]
      fun x ↦ √((G.rnDeriv F x).toReal) * ψ x :=
    MemLp.coeFn_toLp (memLp_rnSqrt_mul hGF hFG ψ)
  filter_upwards [h1, h2, Measure.rnDeriv_mul_rnDeriv hFG, Measure.rnDeriv_self F,
    hFG.ae_le (Measure.rnDeriv_lt_top F G), Measure.rnDeriv_lt_top G F] with
    x hx1 hx2 hcx hself _ _
  rw [hx2, hx1, ← mul_assoc]
  have hprod : (G.rnDeriv F x).toReal * (F.rnDeriv G x).toReal = 1 := by
    rw [mul_comm, ← ENNReal.toReal_mul]
    simp only [Pi.mul_apply] at hcx
    simp [hcx, hself]
  rw [← Real.sqrt_mul ENNReal.toReal_nonneg, hprod, Real.sqrt_one, one_mul]

/-- The Radon–Nikodym square-root linear isometric equivalence
$M_{F, G} : L^2(F) \simeq_{\ell_i} L^2(G)$ between mutually absolutely continuous $\sigma$-finite
measures $F \ll G$ and $G \ll F$, sending $\varphi \mapsto \sqrt{\mathrm{d}F/\mathrm{d}G}\,\varphi$
with inverse $M_{G, F}$. -/
noncomputable def rnSqrtIso (hFG : F ≪ G) (hGF : G ≪ F) : Lp ℝ 2 F ≃ₗᵢ[ℝ] Lp ℝ 2 G where
  toFun φ := (memLp_rnSqrt_mul hFG hGF φ).toLp (fun x ↦ √((F.rnDeriv G x).toReal) * φ x)
  invFun ψ := (memLp_rnSqrt_mul hGF hFG ψ).toLp (fun x ↦ √((G.rnDeriv F x).toReal) * ψ x)
  left_inv φ := rnSqrt_toLp_left_inv hFG hGF φ
  right_inv ψ := rnSqrt_toLp_left_inv hGF hFG ψ
  map_add' φ ψ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [hGF.ae_eq (Lp.coeFn_add φ ψ)] with x hx
    simp only [Pi.add_apply] at hx ⊢; rw [hx, mul_add]
  map_smul' c φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [hGF.ae_eq (Lp.coeFn_smul c φ)] with x hx
    simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢; rw [hx]; ring
  norm_map' φ := by
    have hsq : ‖(memLp_rnSqrt_mul hFG hGF φ).toLp _‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      have hae : (fun x ↦ ⟪((memLp_rnSqrt_mul hFG hGF φ).toLp _ : Lp ℝ 2 G) x,
          ((memLp_rnSqrt_mul hFG hGF φ).toLp _ : Lp ℝ 2 G) x⟫_ℝ) =ᵐ[G]
          fun x ↦ (F.rnDeriv G x).toReal * ⟪φ x, φ x⟫_ℝ := by
        filter_upwards [MemLp.coeFn_toLp (memLp_rnSqrt_mul hFG hGF φ)] with x hx
        rw [hx, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      rw [integral_congr_ae hae, integral_toReal_rnDeriv_mul hFG]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Almost-everywhere evaluation of `MeasureTheory.rnSqrtIso hFG hGF`. -/
theorem coeFn_rnSqrtIso (hFG : F ≪ G) (hGF : G ≪ F) (φ : Lp ℝ 2 F) :
    (rnSqrtIso hFG hGF φ : 𝒳 → ℝ) =ᵐ[G] fun x ↦ √((F.rnDeriv G x).toReal) * φ x :=
  MemLp.coeFn_toLp (memLp_rnSqrt_mul hFG hGF φ)

/-- The inverse of `rnSqrtIso hFG hGF` is `rnSqrtIso hGF hFG`. -/
@[simp, grind =]
theorem rnSqrtIso_symm (hFG : F ≪ G) (hGF : G ≪ F) :
    (rnSqrtIso hFG hGF).symm = rnSqrtIso hGF hFG := by
  ext ψ; rfl

/-- Inner-product preservation under `MeasureTheory.rnSqrtIso`. -/
theorem inner_rnSqrtIso (hFG : F ≪ G) (hGF : G ≪ F) (φ ψ : Lp ℝ 2 F) :
    ⟪rnSqrtIso hFG hGF φ, rnSqrtIso hFG hGF ψ⟫_ℝ = ⟪φ, ψ⟫_ℝ :=
  (rnSqrtIso hFG hGF).inner_map_map φ ψ

end RNSqrt

section RNSqrtWithDensity

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Mutual absolute continuity for measures defined via measurable almost-everywhere positive
densities with respect to a reference measure $\nu$. -/
theorem withDensity_ofReal_absolutelyContinuous {ν : Measure 𝒳} {f g : 𝒳 → ℝ}
    (hg : Measurable g) (hg_pos : ∀ᵐ x ∂ν, 0 < g x) :
    ν.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≪
      ν.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
  (withDensity_absolutelyContinuous ν _).trans
    (absolutelyContinuous_withDensity_ofReal hg.aemeasurable hg_pos)

/-- Dominated density-ratio specialization of `MeasureTheory.rnSqrtIso`: if $F = f\,\nu$ and
$G = g\,\nu$ for measurable $\nu$-almost-everywhere positive densities $f, g > 0$ under a
$\sigma$-finite measure $\nu$, then $M_{F, G}\varphi = \sqrt{f / g}\,\varphi$ $G$-almost
everywhere. -/
theorem coeFn_rnSqrtIso_withDensity_ofReal {ν : Measure 𝒳} [SigmaFinite ν] {f g : 𝒳 → ℝ}
    (hf : Measurable f) (hg : Measurable g)
    (hf_pos : ∀ᵐ x ∂ν, 0 < f x) (hg_pos : ∀ᵐ x ∂ν, 0 < g x)
    {hFG : ν.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≪
      ν.withDensity (fun x ↦ ENNReal.ofReal (g x))}
    {hGF : ν.withDensity (fun x ↦ ENNReal.ofReal (g x)) ≪
      ν.withDensity (fun x ↦ ENNReal.ofReal (f x))}
    (φ : Lp ℝ 2 (ν.withDensity (fun x ↦ ENNReal.ofReal (f x)))) :
    (rnSqrtIso hFG hGF φ : 𝒳 → ℝ) =ᵐ[ν.withDensity (fun x ↦ ENNReal.ofReal (g x))]
      fun x ↦ √(f x / g x) * φ x := by
  have hFν : ν.withDensity (fun x ↦ ENNReal.ofReal (f x)) ≪ ν :=
    withDensity_absolutelyContinuous ν _
  have hGν : ν.withDensity (fun x ↦ ENNReal.ofReal (g x)) ≪ ν :=
    withDensity_absolutelyContinuous ν _
  filter_upwards [coeFn_rnSqrtIso hFG hGF φ, Measure.rnDeriv_eq_div hFν hGν,
    hGν.ae_eq (Measure.rnDeriv_withDensity ν hf.ennreal_ofReal),
    hGν.ae_eq (Measure.rnDeriv_withDensity ν hg.ennreal_ofReal),
    hGν.ae_le hf_pos, hGν.ae_le hg_pos] with x hcoe hdiv hfx hgx hfp hgp
  rw [hcoe, hdiv, hfx, hgx, ← ENNReal.ofReal_div_of_pos hgp,
    ENNReal.toReal_ofReal (div_nonneg hfp.le hgp.le)]

end RNSqrtWithDensity

/-! ### Mean-Centering Khmaladze Reflection and Full Khmaladze-2 Unitary Operator -/

section KhmaladzeCenter

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {F G : Measure 𝒳}
  [IsProbabilityMeasure F] [IsProbabilityMeasure G]

/-- Root-likelihood element $l_{F, G} = M_{F, G}\mathbf{1}_F = \sqrt{\mathrm{d}F / \mathrm{d}G}
\in L^2(G)$ for mutually absolutely continuous probability measures $F$ and $G$. -/
noncomputable def likelihoodRootLp (hFG : F ≪ G) (hGF : G ≪ F) : Lp ℝ 2 G :=
  rnSqrtIso hFG hGF (constOneL2 F)

lemma likelihoodRootLp_def (hFG : F ≪ G) (hGF : G ≪ F) :
    likelihoodRootLp hFG hGF = rnSqrtIso hFG hGF (constOneL2 F) := rfl

/-- Almost-everywhere evaluation of `likelihoodRootLp hFG hGF` as $\sqrt{\mathrm{d}F/\mathrm{d}G}$.
-/
theorem coeFn_likelihoodRootLp (hFG : F ≪ G) (hGF : G ≪ F) :
    (likelihoodRootLp hFG hGF : 𝒳 → ℝ) =ᵐ[G] fun x ↦ √((F.rnDeriv G x).toReal) := by
  rw [likelihoodRootLp_def]
  filter_upwards [coeFn_rnSqrtIso hFG hGF (constOneL2 F),
    hGF.ae_eq (coeFn_constOneL2 F)] with x hx h1
  rw [hx, h1, mul_one]

/-- The root-likelihood element `likelihoodRootLp hFG hGF` has unit norm in $L^2(G)$. -/
@[simp, grind =]
theorem norm_likelihoodRootLp (hFG : F ≪ G) (hGF : G ≪ F) : ‖likelihoodRootLp hFG hGF‖ = 1 := by
  rw [likelihoodRootLp_def, LinearIsometryEquiv.norm_map, norm_constOneL2_of_isProbabilityMeasure]

/-- The root-likelihood element $l_{F, G}$ equals $\mathbf{1}_G$ in $L^2(G)$ iff $F = G$. -/
theorem likelihoodRootLp_eq_constOneL2_iff (hFG : F ≪ G) (hGF : G ≪ F) :
    likelihoodRootLp hFG hGF = constOneL2 G ↔ F = G := by
  rw [Lp.ext_iff, ← Measure.rnDeriv_eq_one_iff_eq hFG]
  constructor
  · intro hae
    filter_upwards [coeFn_likelihoodRootLp hFG hGF, hae, coeFn_constOneL2 G,
      Measure.rnDeriv_lt_top F G] with x hl h_eq h1 _
    have hsqrt : √((F.rnDeriv G x).toReal) = 1 := hl.symm.trans (h_eq.trans h1)
    have htoReal : (F.rnDeriv G x).toReal = 1 := by
      rw [← Real.sq_sqrt ENNReal.toReal_nonneg, hsqrt, one_pow]
    exact (ENNReal.toReal_eq_one_iff (F.rnDeriv G x)).mp htoReal
  · intro hrn
    filter_upwards [coeFn_likelihoodRootLp hFG hGF, coeFn_constOneL2 G, hrn] with x hl h1 hx
    simp [hl, h1, hx]

/-- Mean-centering Khmaladze Householder reflection $K_{F, G} = R_{l_{F, G}, \mathbf{1}_G} :
L^2(G) \simeq_{\ell_i} L^2(G)$ interchanging $l_{F, G}$ and $\mathbf{1}_G$. -/
noncomputable def khmaladzeCenterOp (hFG : F ≪ G) (hGF : G ≪ F) : Lp ℝ 2 G ≃ₗᵢ[ℝ] Lp ℝ 2 G :=
  Statistics.unitarySwap (likelihoodRootLp hFG hGF) (constOneL2 G)

lemma khmaladzeCenterOp_def (hFG : F ≪ G) (hGF : G ≪ F) :
    khmaladzeCenterOp hFG hGF = Statistics.unitarySwap (likelihoodRootLp hFG hGF) (constOneL2 G) :=
  rfl

/-- $K_{F, G}$ maps the root-likelihood element $l_{F, G}$ to $\mathbf{1}_G$. -/
@[simp, grind =]
theorem khmaladzeCenterOp_likelihoodRootLp (hFG : F ≪ G) (hGF : G ≪ F) :
    khmaladzeCenterOp hFG hGF (likelihoodRootLp hFG hGF) = constOneL2 G :=
  Statistics.unitarySwap_apply_left (by simp)

/-- $K_{F, G}$ maps the constant-one element $\mathbf{1}_G$ to $l_{F, G}$. -/
@[simp, grind =]
theorem khmaladzeCenterOp_constOneL2 (hFG : F ≪ G) (hGF : G ≪ F) :
    khmaladzeCenterOp hFG hGF (constOneL2 G) = likelihoodRootLp hFG hGF :=
  Statistics.unitarySwap_apply_right (by simp)

@[simp, grind =]
theorem khmaladzeCenterOp_symm (hFG : F ≪ G) (hGF : G ≪ F) :
    (khmaladzeCenterOp hFG hGF).symm = khmaladzeCenterOp hFG hGF :=
  Statistics.unitarySwap_symm _ _

/-- Involutivity ($K_{F, G}^2 = I$) of `MeasureTheory.khmaladzeCenterOp`. -/
@[simp, grind =]
theorem khmaladzeCenterOp_involutive (hFG : F ≪ G) (hGF : G ≪ F) (ζ : Lp ℝ 2 G) :
    khmaladzeCenterOp hFG hGF (khmaladzeCenterOp hFG hGF ζ) = ζ :=
  Statistics.unitarySwap_involutive _ _ ζ

/-- Self-adjointness of `MeasureTheory.khmaladzeCenterOp` on $L^2(G)$. -/
theorem inner_khmaladzeCenterOp_left (hFG : F ≪ G) (hGF : G ≪ F) (ζ η : Lp ℝ 2 G) :
    ⟪khmaladzeCenterOp hFG hGF ζ, η⟫_ℝ = ⟪ζ, khmaladzeCenterOp hFG hGF η⟫_ℝ :=
  Statistics.inner_unitarySwap_left _ _ ζ η

/-- `khmaladzeCenterOp` fixes every $\zeta \in L^2(G)$ orthogonal to $l_{F, G}$ and $\mathbf{1}_G$.
-/
theorem khmaladzeCenterOp_apply_of_orthogonal (hFG : F ≪ G) (hGF : G ≪ F) {ζ : Lp ℝ 2 G}
    (hl : ⟪likelihoodRootLp hFG hGF, ζ⟫_ℝ = 0) (h1 : ⟪constOneL2 G, ζ⟫_ℝ = 0) :
    khmaladzeCenterOp hFG hGF ζ = ζ :=
  Statistics.unitarySwap_apply_of_orthogonal hl h1

/-- Explicit Khmaladze formula for $K_{F, G}$ when $F \ne G$. -/
theorem khmaladzeCenterOp_apply_eq_sub_of_ne (hFG : F ≪ G) (hGF : G ≪ F)
    (hne : F ≠ G) (ζ : Lp ℝ 2 G) :
    khmaladzeCenterOp hFG hGF ζ =
      ζ - (⟪likelihoodRootLp hFG hGF - constOneL2 G, ζ⟫_ℝ /
        (1 - ⟪likelihoodRootLp hFG hGF, constOneL2 G⟫_ℝ)) •
        (likelihoodRootLp hFG hGF - constOneL2 G) :=
  Statistics.unitarySwap_apply_eq_sub_of_norm_one
    (norm_likelihoodRootLp hFG hGF) (norm_constOneL2_of_isProbabilityMeasure G)
    (mt (likelihoodRootLp_eq_constOneL2_iff hFG hGF).mp hne) ζ

/-- Mean-preserving Khmaladze unitary equivalence $U_{F, G}^{(0)} = K_{F, G} \circ M_{F, G} :
L^2(F) \simeq_{\ell_i} L^2(G)$ mapping $\mathbf{1}_F \mapsto \mathbf{1}_G$ and $L^2_0(F)$ onto
$L^2_0(G)$. -/
noncomputable def khmaladzeMeanZeroIso (hFG : F ≪ G) (hGF : G ≪ F) : Lp ℝ 2 F ≃ₗᵢ[ℝ] Lp ℝ 2 G :=
  (rnSqrtIso hFG hGF).trans (khmaladzeCenterOp hFG hGF)

lemma khmaladzeMeanZeroIso_def (hFG : F ≪ G) (hGF : G ≪ F) :
    khmaladzeMeanZeroIso hFG hGF = (rnSqrtIso hFG hGF).trans (khmaladzeCenterOp hFG hGF) := rfl

/-- `khmaladzeMeanZeroIso` maps $\mathbf{1}_F$ to $\mathbf{1}_G$. -/
@[simp, grind =]
theorem khmaladzeMeanZeroIso_constOneL2 (hFG : F ≪ G) (hGF : G ≪ F) :
    khmaladzeMeanZeroIso hFG hGF (constOneL2 F) = constOneL2 G := by
  rw [khmaladzeMeanZeroIso_def, LinearIsometryEquiv.trans_apply, ← likelihoodRootLp_def,
    khmaladzeCenterOp_likelihoodRootLp]

/-- `khmaladzeMeanZeroIso` preserves expectations: $\int (U_{F, G}^{(0)}\varphi)\,\mathrm{d}G =
\int \varphi\,\mathrm{d}F$. -/
@[simp, grind =]
theorem integral_khmaladzeMeanZeroIso (hFG : F ≪ G) (hGF : G ≪ F) (φ : Lp ℝ 2 F) :
    ∫ x, khmaladzeMeanZeroIso hFG hGF φ x ∂G = ∫ x, φ x ∂F := by
  rw [← inner_constOneL2_right, ← khmaladzeMeanZeroIso_constOneL2 hFG hGF,
    (khmaladzeMeanZeroIso hFG hGF).inner_map_map, inner_constOneL2_right]

/-- `khmaladzeMeanZeroIso` maps `zeroMeanL2 F` onto `zeroMeanL2 G`. -/
@[grind =]
theorem mem_zeroMeanL2_khmaladzeMeanZeroIso_iff (hFG : F ≪ G) (hGF : G ≪ F) (φ : Lp ℝ 2 F) :
    khmaladzeMeanZeroIso hFG hGF φ ∈ zeroMeanL2 G ↔ φ ∈ zeroMeanL2 F := by
  rw [mem_zeroMeanL2_iff, mem_zeroMeanL2_iff, integral_khmaladzeMeanZeroIso]

end KhmaladzeCenter

/-! ### Full Khmaladze-2 Unitary Operator, Zero-Mean Restriction, and Hilbert Basis Transport -/

section AugmentConstOne

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {ι : Type*} {G : Measure 𝒳} [IsProbabilityMeasure G]

/-- Adjoining `constOneL2 G` at `none` to any `HilbertBasis ι ℝ (zeroMeanL2 G)` produces an
orthonormal family on `Option ι` in $L^2(G)$. -/
theorem orthonormal_option_constOneL2 (v : HilbertBasis ι ℝ (zeroMeanL2 G)) :
    Orthonormal ℝ (fun o : Option ι ↦ Option.elim o (constOneL2 G) fun i ↦ (v i : Lp ℝ 2 G)) := by
  refine ⟨?_, ?_⟩
  · rintro (_ | i)
    · exact norm_constOneL2_of_isProbabilityMeasure G
    · exact v.orthonormal.norm_eq_one i
  · rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · dsimp only [Option.elim_none, Option.elim_some]
      rw [real_inner_comm]; exact mem_zeroMeanL2_iff_inner_constOneL2.mp (v j).property
    · dsimp only [Option.elim_some, Option.elim_none]
      exact mem_zeroMeanL2_iff_inner_constOneL2.mp (v i).property
    · dsimp only [Option.elim_some]
      exact v.orthonormal.inner_eq_zero fun h ↦ hij (congrArg some h)

/-- The span of `constOneL2 G` together with a `HilbertBasis ι ℝ (zeroMeanL2 G)` has trivial
orthogonal complement in $L^2(G)$. -/
theorem orthogonal_span_option_constOneL2_eq_bot (v : HilbertBasis ι ℝ (zeroMeanL2 G)) :
    (Submodule.span ℝ
      (Set.range (fun o : Option ι ↦
        Option.elim o (constOneL2 G) fun i ↦ (v i : Lp ℝ 2 G))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  have h_orth : ∀ o : Option ι,
      ⟪Option.elim o (constOneL2 G) (fun i ↦ (v i : Lp ℝ 2 G)), f⟫_ℝ = 0 := fun o ↦
    (Submodule.mem_orthogonal _ f).mp hf _ (Submodule.subset_span ⟨o, rfl⟩)
  have hf0 : f ∈ zeroMeanL2 G := by
    rw [mem_zeroMeanL2_iff_inner_constOneL2, real_inner_comm]; exact h_orth none
  let f_sub : zeroMeanL2 G := ⟨f, hf0⟩
  have hrepr : v.repr f_sub = 0 := by
    ext i; rw [FunLike.coe_zero, Pi.zero_apply, v.repr_apply_apply]; exact h_orth (some i)
  exact congrArg Subtype.val (v.repr.injective (hrepr.trans (map_zero v.repr).symm))

/-- Adjoining `constOneL2 G` at `none` to any `HilbertBasis ι ℝ (zeroMeanL2 G)` produces a
complete orthonormal `HilbertBasis (Option ι) ℝ (Lp ℝ 2 G)` of the ambient space $L^2(G)$. -/
noncomputable def zeroMeanBasisAugmentConstOne (v : HilbertBasis ι ℝ (zeroMeanL2 G)) :
    HilbertBasis (Option ι) ℝ (Lp ℝ 2 G) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_option_constOneL2 v) (orthogonal_span_option_constOneL2_eq_bot v)

@[simp, grind =]
theorem zeroMeanBasisAugmentConstOne_none (v : HilbertBasis ι ℝ (zeroMeanL2 G)) :
    zeroMeanBasisAugmentConstOne v none = constOneL2 G := by
  rw [zeroMeanBasisAugmentConstOne, HilbertBasis.coe_mkOfOrthogonalEqBot, Option.elim_none]

@[simp, grind =]
theorem zeroMeanBasisAugmentConstOne_some (v : HilbertBasis ι ℝ (zeroMeanL2 G)) (i : ι) :
    zeroMeanBasisAugmentConstOne v (some i) = (v i : Lp ℝ 2 G) := by
  rw [zeroMeanBasisAugmentConstOne, HilbertBasis.coe_mkOfOrthogonalEqBot, Option.elim_some]

end AugmentConstOne

section Khmaladze2

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {F G : Measure 𝒳}
  [IsProbabilityMeasure F] [IsProbabilityMeasure G]

/-- Full score-aligning Khmaladze-2 unitary equivalence
$U_{F, G; a, b} = W_{b, U_{F, G}^{(0)} \circ a}^{(p)} \circ U_{F, G}^{(0)} :
L^2(F) \simeq_{\ell_i} L^2(G)$ aligning $p$ tangent score functions $a_k \in L^2(F)$ with $p$
reference score functions $b_k \in L^2(G)$. -/
noncomputable def khmaladze2Iso {p : ℕ} (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin p → Lp ℝ 2 F) (b : Fin p → Lp ℝ 2 G) : Lp ℝ 2 F ≃ₗᵢ[ℝ] Lp ℝ 2 G :=
  (khmaladzeMeanZeroIso hFG hGF).trans
    (Statistics.frameAlign b (fun k ↦ khmaladzeMeanZeroIso hFG hGF (a k)))

lemma khmaladze2Iso_def {p : ℕ} (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin p → Lp ℝ 2 F) (b : Fin p → Lp ℝ 2 G) :
    khmaladze2Iso hFG hGF a b = (khmaladzeMeanZeroIso hFG hGF).trans
      (Statistics.frameAlign b (fun k ↦ khmaladzeMeanZeroIso hFG hGF (a k))) := rfl

@[simp] theorem khmaladze2Iso_zero (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin 0 → Lp ℝ 2 F) (b : Fin 0 → Lp ℝ 2 G) :
    khmaladze2Iso hFG hGF a b = khmaladzeMeanZeroIso hFG hGF := by ext φ; rfl

section Khmaladze2FixedDim
variable {p : ℕ}

/-- Transport any `HilbertBasis ι ℝ (Lp ℝ 2 F)` across `khmaladze2Iso hFG hGF a b` to a
`HilbertBasis ι ℝ (Lp ℝ 2 G)`. -/
noncomputable def khmaladze2BasisLp {ι : Type*} (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin p → Lp ℝ 2 F) (b : Fin p → Lp ℝ 2 G)
    (v : HilbertBasis ι ℝ (Lp ℝ 2 F)) : HilbertBasis ι ℝ (Lp ℝ 2 G) :=
  v.mapₗᵢ (khmaladze2Iso hFG hGF a b)

lemma khmaladze2BasisLp_def {ι : Type*} (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin p → Lp ℝ 2 F) (b : Fin p → Lp ℝ 2 G) (v : HilbertBasis ι ℝ (Lp ℝ 2 F)) :
    khmaladze2BasisLp hFG hGF a b v = v.mapₗᵢ (khmaladze2Iso hFG hGF a b) := rfl

@[simp, grind =] theorem khmaladze2BasisLp_apply {ι : Type*} (hFG : F ≪ G) (hGF : G ≪ F)
    (a : Fin p → Lp ℝ 2 F) (b : Fin p → Lp ℝ 2 G) (v : HilbertBasis ι ℝ (Lp ℝ 2 F)) (i : ι) :
    khmaladze2BasisLp hFG hGF a b v i = khmaladze2Iso hFG hGF a b (v i) := v.mapₗᵢ_apply _ i

section Khmaladze2Scores
variable {a : Fin p → Lp ℝ 2 F} {b : Fin p → Lp ℝ 2 G}

/-- When all score functions $a_k \in L^2_0(F)$ and $b_k \in L^2_0(G)$ have zero mean,
`khmaladze2Iso hFG hGF a b` maps $\mathbf{1}_F$ to $\mathbf{1}_G$. -/
theorem khmaladze2Iso_constOneL2 (hFG : F ≪ G) (hGF : G ≪ F)
    (ha0 : ∀ k, a k ∈ zeroMeanL2 F) (hb0 : ∀ k, b k ∈ zeroMeanL2 G) :
    khmaladze2Iso hFG hGF a b (constOneL2 F) = constOneL2 G := by
  rw [khmaladze2Iso_def, LinearIsometryEquiv.trans_apply, khmaladzeMeanZeroIso_constOneL2]
  refine Statistics.frameAlign_apply_of_orthogonal
    (fun k ↦ mem_zeroMeanL2_iff_inner_constOneL2.mp (hb0 k)) fun k ↦ ?_
  rw [← khmaladzeMeanZeroIso_constOneL2 hFG hGF, (khmaladzeMeanZeroIso hFG hGF).inner_map_map]
  exact mem_zeroMeanL2_iff_inner_constOneL2.mp (ha0 k)

/-- When all score functions have zero mean, `khmaladze2Iso` preserves expectations. -/
theorem integral_khmaladze2Iso (hFG : F ≪ G) (hGF : G ≪ F)
    (ha0 : ∀ k, a k ∈ zeroMeanL2 F) (hb0 : ∀ k, b k ∈ zeroMeanL2 G) (φ : Lp ℝ 2 F) :
    ∫ x, khmaladze2Iso hFG hGF a b φ x ∂G = ∫ x, φ x ∂F := by
  rw [← inner_constOneL2_right, ← khmaladze2Iso_constOneL2 hFG hGF ha0 hb0,
    (khmaladze2Iso hFG hGF a b).inner_map_map, inner_constOneL2_right]

/-- When all score functions have zero mean, `khmaladze2Iso` maps `zeroMeanL2 F` onto
`zeroMeanL2 G`. -/
theorem mem_zeroMeanL2_khmaladze2Iso_iff (hFG : F ≪ G) (hGF : G ≪ F)
    (ha0 : ∀ k, a k ∈ zeroMeanL2 F) (hb0 : ∀ k, b k ∈ zeroMeanL2 G) (φ : Lp ℝ 2 F) :
    khmaladze2Iso hFG hGF a b φ ∈ zeroMeanL2 G ↔ φ ∈ zeroMeanL2 F := by
  rw [mem_zeroMeanL2_iff, mem_zeroMeanL2_iff, integral_khmaladze2Iso hFG hGF ha0 hb0]

/-- When $a$ is orthonormal in $L^2(F)$ and $b$ is orthonormal in $L^2(G)$, `khmaladze2Iso` aligns
every score vector $a_k \mapsto b_k$. -/
theorem khmaladze2Iso_apply_score (hFG : F ≪ G) (hGF : G ≪ F)
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (k : Fin p) :
    khmaladze2Iso hFG hGF a b (a k) = b k := by
  rw [khmaladze2Iso_def, LinearIsometryEquiv.trans_apply]
  exact Statistics.frameAlign_apply_source hb
    ((khmaladzeMeanZeroIso hFG hGF).toLinearIsometry.orthonormal_comp_iff.mpr ha) k

/-- Score coordinate preservation under `khmaladze2Iso` for orthonormal tuples $a$ and $b$. -/
theorem inner_score_khmaladze2Iso (hFG : F ≪ G) (hGF : G ≪ F)
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (k : Fin p) (φ : Lp ℝ 2 F) :
    ⟪b k, khmaladze2Iso hFG hGF a b φ⟫_ℝ = ⟪a k, φ⟫_ℝ := by
  rw [← khmaladze2Iso_apply_score hFG hGF ha hb k, (khmaladze2Iso hFG hGF a b).inner_map_map]

/-- Parametric orthogonal residual intertwining under `khmaladze2Iso`. -/
theorem khmaladze2Iso_orthResidual (hFG : F ≪ G) (hGF : G ≪ F)
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (φ : Lp ℝ 2 F) :
    khmaladze2Iso hFG hGF a b (Statistics.orthResidual a φ) =
      Statistics.orthResidual b (khmaladze2Iso hFG hGF a b φ) := by
  rw [Statistics.orthResidual_def, Statistics.orthResidual_def, map_sub, map_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, khmaladze2Iso_apply_score hFG hGF ha hb k,
    inner_score_khmaladze2Iso hFG hGF ha hb k φ]

/-- Preservation of parametric residual inner products under `khmaladze2Iso`. -/
theorem inner_orthResidual_khmaladze2Iso (hFG : F ≪ G) (hGF : G ≪ F)
    (ha : Orthonormal ℝ a) (hb : Orthonormal ℝ b) (φ ψ : Lp ℝ 2 F) :
    ⟪Statistics.orthResidual b (khmaladze2Iso hFG hGF a b φ),
        Statistics.orthResidual b (khmaladze2Iso hFG hGF a b ψ)⟫_ℝ =
      ⟪Statistics.orthResidual a φ, Statistics.orthResidual a ψ⟫_ℝ := by
  rw [← khmaladze2Iso_orthResidual hFG hGF ha hb φ, ← khmaladze2Iso_orthResidual hFG hGF ha hb ψ,
    (khmaladze2Iso hFG hGF a b).inner_map_map]

/-- Induced Khmaladze-2 linear isometric equivalence $U_{F, G; a, b}^{(0)} :
L^2_0(F) \simeq_{\ell_i} L^2_0(G)$ between zero-mean subspaces when all score functions belong to
their respective zero-mean subspaces. -/
noncomputable def khmaladze2ZeroMeanIso (hFG : F ≪ G) (hGF : G ≪ F)
    (ha0 : ∀ k, a k ∈ zeroMeanL2 F) (hb0 : ∀ k, b k ∈ zeroMeanL2 G) :
    zeroMeanL2 F ≃ₗᵢ[ℝ] zeroMeanL2 G where
  toFun φ := ⟨khmaladze2Iso hFG hGF a b φ.val,
    (mem_zeroMeanL2_khmaladze2Iso_iff hFG hGF ha0 hb0 φ.val).mpr φ.property⟩
  invFun ψ := ⟨(khmaladze2Iso hFG hGF a b).symm ψ.val, by
    rw [← mem_zeroMeanL2_khmaladze2Iso_iff hFG hGF ha0 hb0,
      LinearIsometryEquiv.apply_symm_apply]; exact ψ.property⟩
  left_inv φ := Subtype.ext ((khmaladze2Iso hFG hGF a b).symm_apply_apply φ.val)
  right_inv ψ := Subtype.ext ((khmaladze2Iso hFG hGF a b).apply_symm_apply ψ.val)
  map_add' φ ψ := Subtype.ext (map_add (khmaladze2Iso hFG hGF a b) φ.val ψ.val)
  map_smul' c φ := Subtype.ext (map_smul (khmaladze2Iso hFG hGF a b) c φ.val)
  norm_map' φ := (khmaladze2Iso hFG hGF a b).norm_map φ.val

@[simp, grind =] theorem coe_khmaladze2ZeroMeanIso_apply (hFG : F ≪ G) (hGF : G ≪ F)
    (ha0 : ∀ k, a k ∈ zeroMeanL2 F) (hb0 : ∀ k, b k ∈ zeroMeanL2 G) (φ : zeroMeanL2 F) :
    (khmaladze2ZeroMeanIso hFG hGF ha0 hb0 φ : Lp ℝ 2 G) = khmaladze2Iso hFG hGF a b φ.val := rfl

/-- In `zeroMeanL2`, `khmaladze2ZeroMeanIso` aligns the zero-mean orthonormal score tuple. -/
theorem khmaladze2ZeroMeanIso_apply_score (hFG : F ≪ G) (hGF : G ≪ F)
    (ha : Orthonormal ℝ a) (ha0 : ∀ k, a k ∈ zeroMeanL2 F)
    (hb : Orthonormal ℝ b) (hb0 : ∀ k, b k ∈ zeroMeanL2 G) (k : Fin p) :
    khmaladze2ZeroMeanIso hFG hGF ha0 hb0 ⟨a k, ha0 k⟩ = ⟨b k, hb0 k⟩ :=
  Subtype.ext (khmaladze2Iso_apply_score hFG hGF ha hb k)

/-- Transport any `HilbertBasis ι ℝ (zeroMeanL2 F)` across `khmaladze2ZeroMeanIso` to a
`HilbertBasis ι ℝ (zeroMeanL2 G)`. -/
noncomputable def khmaladze2BasisZeroMean {ι : Type*} (hFG : F ≪ G) (hGF : G ≪ F)
    (ha0 : ∀ k, a k ∈ zeroMeanL2 F) (hb0 : ∀ k, b k ∈ zeroMeanL2 G)
    (v : HilbertBasis ι ℝ (zeroMeanL2 F)) : HilbertBasis ι ℝ (zeroMeanL2 G) :=
  v.mapₗᵢ (khmaladze2ZeroMeanIso hFG hGF ha0 hb0)

lemma khmaladze2BasisZeroMean_def {ι : Type*} (hFG : F ≪ G) (hGF : G ≪ F)
    (ha0 : ∀ k, a k ∈ zeroMeanL2 F) (hb0 : ∀ k, b k ∈ zeroMeanL2 G)
    (v : HilbertBasis ι ℝ (zeroMeanL2 F)) :
    khmaladze2BasisZeroMean hFG hGF ha0 hb0 v =
      v.mapₗᵢ (khmaladze2ZeroMeanIso hFG hGF ha0 hb0) := rfl

@[simp, grind =] theorem khmaladze2BasisZeroMean_apply {ι : Type*} (hFG : F ≪ G) (hGF : G ≪ F)
    (ha0 : ∀ k, a k ∈ zeroMeanL2 F) (hb0 : ∀ k, b k ∈ zeroMeanL2 G)
    (v : HilbertBasis ι ℝ (zeroMeanL2 F)) (i : ι) :
    khmaladze2BasisZeroMean hFG hGF ha0 hb0 v i = khmaladze2ZeroMeanIso hFG hGF ha0 hb0 (v i) :=
  v.mapₗᵢ_apply _ i

/-- Transporting a zero-mean Hilbert basis `v : HilbertBasis ι ℝ (zeroMeanL2 F)` via
`khmaladze2ZeroMeanIso` and adjoining `constOneL2 G` at `none` yields a complete orthonormal
`HilbertBasis (Option ι) ℝ (Lp ℝ 2 G)` of $L^2(G)$. -/
noncomputable def khmaladze2AugmentedBasis {ι : Type*} (hFG : F ≪ G) (hGF : G ≪ F)
    (ha0 : ∀ k, a k ∈ zeroMeanL2 F) (hb0 : ∀ k, b k ∈ zeroMeanL2 G)
    (v : HilbertBasis ι ℝ (zeroMeanL2 F)) : HilbertBasis (Option ι) ℝ (Lp ℝ 2 G) :=
  zeroMeanBasisAugmentConstOne (khmaladze2BasisZeroMean hFG hGF ha0 hb0 v)

lemma khmaladze2AugmentedBasis_def {ι : Type*} (hFG : F ≪ G) (hGF : G ≪ F)
    (ha0 : ∀ k, a k ∈ zeroMeanL2 F) (hb0 : ∀ k, b k ∈ zeroMeanL2 G)
    (v : HilbertBasis ι ℝ (zeroMeanL2 F)) :
    khmaladze2AugmentedBasis hFG hGF ha0 hb0 v =
      zeroMeanBasisAugmentConstOne (khmaladze2BasisZeroMean hFG hGF ha0 hb0 v) := rfl

@[simp, grind =] theorem khmaladze2AugmentedBasis_none {ι : Type*} (hFG : F ≪ G) (hGF : G ≪ F)
    (ha0 : ∀ k, a k ∈ zeroMeanL2 F) (hb0 : ∀ k, b k ∈ zeroMeanL2 G)
    (v : HilbertBasis ι ℝ (zeroMeanL2 F)) :
    khmaladze2AugmentedBasis hFG hGF ha0 hb0 v none = constOneL2 G :=
  zeroMeanBasisAugmentConstOne_none _

@[simp, grind =] theorem khmaladze2AugmentedBasis_some {ι : Type*} (hFG : F ≪ G) (hGF : G ≪ F)
    (ha0 : ∀ k, a k ∈ zeroMeanL2 F) (hb0 : ∀ k, b k ∈ zeroMeanL2 G)
    (v : HilbertBasis ι ℝ (zeroMeanL2 F)) (i : ι) :
    khmaladze2AugmentedBasis hFG hGF ha0 hb0 v (some i) = khmaladze2Iso hFG hGF a b (v i).val := by
  rw [khmaladze2AugmentedBasis_def, zeroMeanBasisAugmentConstOne_some,
    khmaladze2BasisZeroMean_apply, coe_khmaladze2ZeroMeanIso_apply]

end Khmaladze2Scores
end Khmaladze2FixedDim
end Khmaladze2
end MeasureTheory
