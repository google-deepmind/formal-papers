module

public import PaperLib.Analysis.OperatorSpace.HaagerupTensor.DiscreteSchur

import PaperLib.Analysis.Matrix.GrothendieckFactorization
import PaperLib.Analysis.OperatorSpace.HaagerupTensor.DiscreteSchurStability
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Pisier's Factorization Theorem for Discrete Schur Multipliers

For arbitrary index types `ι : Type u` and `κ : Type v`, this module proves Pisier's Hilbert-space
inner-product factorization characterization of discrete Schur multipliers
`Φ : ι → κ → ℂ` (G. Pisier, *Similarity Problems and Completely Bounded Maps*, LNM 1618, 2001):

1. **Converse bound via Grothendieck's identity**: any kernel represented as
   `Φ i j = ⟪u i, v j⟫_ℂ` for norm-bounded families `u : ι → E` (`‖u i‖ ≤ r`) and `v : κ → E`
   (`‖v j‖ ≤ c`) in an inner product space `E` is a discrete Schur multiplier with
   `discreteSchurNorm Φ ≤ r * c`.
2. **Finite-to-infinite positive-semidefinite block extension**: if `Φ` is a discrete Schur
   multiplier with `discreteSchurNorm Φ ≤ C`, combining the finite-submatrix equivalence with the
   semidefinite programming characterization on every finite rectangle `(s, t)` and extracting a
   pointwise cluster point via Tychonoff compactness produces a global positive-semidefinite block
   kernel `K : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ` extending `Φ` with real diagonals bounded by `C`.
3. **Kolmogorov / GNS Hilbert realization**: equipping finitely supported formal combinations on
   `α` with the sesquilinear form of a positive-semidefinite kernel `K` (on a private wrapper
   type) and completing yields a complete Hilbert space `H : Type (max u v)` and bounded families
   `u : ι → H`, `v : κ → H` with `Φ i j = ⟪u i, v j⟫_ℂ`, `‖u i‖ ^ 2 ≤ C`, and `‖v j‖ ^ 2 ≤ C`.
4. **Witnesses and sharpness**: rank-one outer products, the infinite Kronecker-delta multiplier
   requiring an infinite-dimensional Hilbert realization, and the `{0, 1}`-valued Livshits
   block-diagonal kernel admitting no norm-bounded inner-product factorization.

## Main declarations

- **Converse bounds (`SchurMultiplier`)**:
  `SchurMultiplier.isDiscreteSchurMultiplier_of_inner_eq`,
  `SchurMultiplier.discreteSchurNorm_le_of_inner_eq`,
  `SchurMultiplier.discreteSchurNorm_le_of_inner_eq_sq`.
- **Positive-semidefinite block extension and GNS realization (`SchurMultiplier`)**:
  `SchurMultiplier.exists_posSemidef_of_discreteSchurNorm_le`,
  `SchurMultiplier.exists_hilbert_inner_eq_of_posSemidef`.
- **Pisier's factorization theorem and equivalences (`SchurMultiplier`)**:
  `SchurMultiplier.exists_hilbert_inner_eq_of_discreteSchurNorm_le`,
  `SchurMultiplier.exists_hilbert_inner_eq_norm_le_of_discreteSchurNorm_le`,
  `SchurMultiplier.exists_hilbert_inner_eq`,
  `SchurMultiplier.exists_hilbert_inner_eq_norm_le`,
  `SchurMultiplier.exists_hilbert_inner_eq_one`,
  `SchurMultiplier.isDiscreteSchurMultiplier_iff_exists_hilbert_inner_eq`,
 `SchurMultiplier.isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff_exists_hilbert_inner_eq`.
- **Positive and negative separation witnesses (`SchurMultiplier`)**:
  `SchurMultiplier.isDiscreteSchurMultiplier_mul_outer`,
  `SchurMultiplier.discreteSchurNorm_mul_outer_le`,
  `SchurMultiplier.isDiscreteSchurMultiplier_kroneckerDelta`,
  `SchurMultiplier.discreteSchurNorm_kroneckerDelta`,
  `SchurMultiplier.not_exists_finiteDimensional_inner_eq_kroneckerDelta`,
  `SchurMultiplier.exists_bounded_entries_not_hilbert_factorizable_nat`.

## References

* Aleksei Aleksandrov, Vladimir Peller, *Analytic Schur multipliers*, arXiv:2506.15173 (2025)
  (source licensed under CC0 1.0).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Topology

namespace SchurMultiplier

universe u v w

/-! ### 1. Converse Direction: Inner-Product Factorizations Induce Discrete Schur Multipliers -/

section Converse

private lemma isDiscreteSchurMultiplier_and_norm_le_of_inner_eq
    {ι : Type u} {κ : Type v} {E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Φ : ι → κ → ℂ} {u : ι → E} {v : κ → E} {r c : ℝ}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hΦ : ∀ i j, Φ i j = ⟪u i, v j⟫_ℂ)
    (hu : ∀ i, ‖u i‖ ≤ r) (hv : ∀ j, ‖v j‖ ≤ c) :
    IsDiscreteSchurMultiplier Φ ∧ discreteSchurNorm Φ ≤ r * c := by
  classical
  refine (isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff Φ
    (mul_nonneg hr hc)).mpr fun s t ↦ ?_
  rw [Matrix.schurMultiplierNorm_eq_gammaTwoNorm]
  exact Matrix.gammaTwoNorm_le_of_inner_eq hr hc
    (u := fun i : s ↦ u i.val) (v := fun j : t ↦ v j.val)
    (fun i j ↦ hΦ i.val j.val) (fun i ↦ hu i.val) (fun j ↦ hv j.val)

/-- Any kernel `Φ : ι → κ → ℂ` represented as `Φ i j = ⟪u i, v j⟫_ℂ` for norm-bounded families
`u : ι → E` and `v : κ → E` in an inner product space `E` over `ℂ` is a discrete Schur
multiplier. -/
theorem isDiscreteSchurMultiplier_of_inner_eq
    {ι : Type u} {κ : Type v} {E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Φ : ι → κ → ℂ} {u : ι → E} {v : κ → E} {r c : ℝ}
    (hΦ : ∀ i j, Φ i j = ⟪u i, v j⟫_ℂ)
    (hu : ∀ i, ‖u i‖ ≤ r) (hv : ∀ j, ‖v j‖ ≤ c) :
    IsDiscreteSchurMultiplier Φ :=
  (isDiscreteSchurMultiplier_and_norm_le_of_inner_eq
    (le_max_left 0 r) (le_max_left 0 c) hΦ
    (fun i ↦ (hu i).trans (le_max_right 0 r))
    (fun j ↦ (hv j).trans (le_max_right 0 c))).1

/-- **Inner-product upper bound for `discreteSchurNorm`**: if `Φ i j = ⟪u i, v j⟫_ℂ` with
`‖u i‖ ≤ r` and `‖v j‖ ≤ c` (`0 ≤ r`, `0 ≤ c`), then `discreteSchurNorm Φ ≤ r * c`. -/
theorem discreteSchurNorm_le_of_inner_eq
    {ι : Type u} {κ : Type v} {E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Φ : ι → κ → ℂ} {u : ι → E} {v : κ → E} {r c : ℝ}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hΦ : ∀ i j, Φ i j = ⟪u i, v j⟫_ℂ)
    (hu : ∀ i, ‖u i‖ ≤ r) (hv : ∀ j, ‖v j‖ ≤ c) :
    discreteSchurNorm Φ ≤ r * c :=
  (isDiscreteSchurMultiplier_and_norm_le_of_inner_eq hr hc hΦ hu hv).2

/-- **Quadratic inner-product upper bound for `discreteSchurNorm`**: if `0 ≤ C` and
`Φ i j = ⟪u i, v j⟫_ℂ` with `‖u i‖ ^ 2 ≤ C` and `‖v j‖ ^ 2 ≤ C`, then
`discreteSchurNorm Φ ≤ C`. -/
theorem discreteSchurNorm_le_of_inner_eq_sq
    {ι : Type u} {κ : Type v} {E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Φ : ι → κ → ℂ} {u : ι → E} {v : κ → E} {C : ℝ}
    (hC : 0 ≤ C) (hΦ : ∀ i j, Φ i j = ⟪u i, v j⟫_ℂ)
    (hu : ∀ i, ‖u i‖ ^ 2 ≤ C) (hv : ∀ j, ‖v j‖ ^ 2 ≤ C) :
    discreteSchurNorm Φ ≤ C := by
  have hle := discreteSchurNorm_le_of_inner_eq (Real.sqrt_nonneg C) (Real.sqrt_nonneg C) hΦ
    (fun i ↦ Real.le_sqrt_of_sq_le (hu i)) (fun j ↦ Real.le_sqrt_of_sq_le (hv j))
  rwa [Real.mul_self_sqrt hC] at hle

end Converse

/-! ### 2. Finite-to-Infinite Positive-Semidefinite Block Extension -/

section PosSemidefExtension

private lemma continuous_finset_sum_fun {X α β : Type*} [TopologicalSpace X] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset α) (f : α → X → β)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous fun x ↦ ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have heq : (fun x ↦ ∑ b ∈ insert a t, f b x) = fun x ↦ f a x + ∑ b ∈ t, f b x := by
      funext x; exact Finset.sum_insert hat
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma clusterPt_mem_of_isClosed {α X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {l : Filter α} {f : α → X} {x : X} (hcl : ClusterPt x (Filter.map f l))
    {g : X → Y} (hg : Continuous g) {S : Set Y} (hS : IsClosed S)
    (hev : ∀ᶠ a in l, g (f a) ∈ S) : g x ∈ S := by
  have hcl_g : ClusterPt (g x) (Filter.map (g ∘ f) l) := by
    simpa only [Filter.map_map] using hcl.map hg.continuousAt Filter.tendsto_map
  have hmem : g x ∈ closure S :=
    mem_closure_iff_clusterPt.mpr (hcl_g.mono (Filter.le_principal_iff.mpr
      (Filter.eventually_map.mpr hev)))
  rwa [hS.closure_eq] at hmem

private def memRect {ι : Type u} {κ : Type v} (p : Finset ι × Finset κ) : (ι ⊕ κ) → Prop
  | Sum.inl i => i ∈ p.1
  | Sum.inr j => j ∈ p.2

private def toRect {ι : Type u} {κ : Type v} (p : Finset ι × Finset κ) :
    ∀ a : ι ⊕ κ, memRect p a → p.1 ⊕ p.2
  | Sum.inl i, hi => Sum.inl ⟨i, hi⟩
  | Sum.inr j, hj => Sum.inr ⟨j, hj⟩

/-- **Finite-to-infinite positive-semidefinite block extension**: if `Φ : ι → κ → ℂ` is a discrete
Schur multiplier with `discreteSchurNorm Φ ≤ C`, then there exists a positive-semidefinite block
kernel `K : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ` such that `K (Sum.inl i) (Sum.inr j) = Φ i j` for all `i, j`
and every real diagonal entry on `ι` and `κ` is at most `C`. -/
theorem exists_posSemidef_of_discreteSchurNorm_le
    {ι : Type u} {κ : Type v} {Φ : ι → κ → ℂ} {C : ℝ}
    (hΦ : IsDiscreteSchurMultiplier Φ) (hle : discreteSchurNorm Φ ≤ C) :
    ∃ K : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ,
      K.PosSemidef ∧
        (∀ i j, K (Sum.inl i) (Sum.inr j) = Φ i j) ∧
        (∀ i, (K (Sum.inl i) (Sum.inl i)).re ≤ C) ∧
        (∀ j, (K (Sum.inr j) (Sum.inr j)).re ≤ C) := by
  classical
  have hC : 0 ≤ C := (discreteSchurNorm_nonneg Φ).trans hle
  have hfin (p : Finset ι × Finset κ) :
      ∃ (D₁ : Matrix p.1 p.1 ℂ) (D₂ : Matrix p.2 p.2 ℂ),
        (Matrix.fromBlocks D₁ (Matrix.of fun (i : p.1) (j : p.2) ↦ Φ i.val j.val)
          (Matrix.of fun (i : p.1) (j : p.2) ↦ Φ i.val j.val)ᴴ D₂).PosSemidef ∧
        (∀ i : p.1, (D₁ i i).re ≤ C) ∧ (∀ j : p.2, (D₂ j j).re ≤ C) := by
    have hsub := ((isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff Φ hC).mp
      ⟨hΦ, hle⟩) p.1 p.2
    simpa only [RCLike.re_eq_complex_re] using
      (Matrix.schurMultiplierNorm_le_iff_exists_posSemidef_fromBlocks _ hC).mp hsub
  choose D₁ D₂ hpsd hD₁ hD₂ using hfin
  let M (p : Finset ι × Finset κ) : Matrix (p.1 ⊕ p.2) (p.1 ⊕ p.2) ℂ :=
    Matrix.fromBlocks (D₁ p) (Matrix.of fun (i : p.1) (j : p.2) ↦ Φ i.val j.val)
      (Matrix.of fun (i : p.1) (j : p.2) ↦ Φ i.val j.val)ᴴ (D₂ p)
  let Knet (p : Finset ι × Finset κ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
    Matrix.of fun a b ↦
      if ha : memRect p a then
        if hb : memRect p b then M p (toRect p a ha) (toRect p b hb) else 0
      else 0
  have hM_norm (p : Finset ι × Finset κ) (q₁ q₂ : p.1 ⊕ p.2) : ‖M p q₁ q₂‖ ≤ C := by
    have hdiag (q : p.1 ⊕ p.2) : ‖M p q q‖ ≤ C := by
      have hre_nn : 0 ≤ (M p q q).re :=
        (Complex.nonneg_iff.mp (by simpa using (hpsd p).diag_nonneg (i := q))).1
      have hself : ((M p q q).re : ℂ) = M p q q :=
        Complex.conj_eq_iff_re.mp (by simpa using (hpsd p).isHermitian.apply q q)
      have hnorm : ‖M p q q‖ = (M p q q).re := by
        conv_lhs => rw [← hself]
        rw [Complex.norm_real, Real.norm_of_nonneg hre_nn]
      rw [hnorm]
      rcases q with i | j
      · exact hD₁ p i
      · exact hD₂ p j
    exact (hpsd p).norm_le_of_norm_apply_self_le hdiag q₁ q₂
  let B : Set (Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Metric.closedBall (0 : ℂ) C
  have hB_compact : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) C
  have hKnet_mem (p : Finset ι × Finset κ) : Knet p ∈ B := by
    intro a _ b _
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [Knet, Matrix.of_apply]
    split_ifs with ha hb
    · exact hM_norm p _ _
    · simp [hC]
    · simp [hC]
  have hle_B : Filter.map Knet Filter.atTop ≤ Filter.principal B :=
    Filter.le_principal_iff.mpr
      (Filter.eventually_map.mpr (Filter.Eventually.of_forall hKnet_mem))
  obtain ⟨K, -, hcl⟩ := hB_compact.exists_clusterPt hle_B
  have hcont_entry (a b : ι ⊕ κ) :
      Continuous (fun L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ ↦ L a b) :=
    (continuous_apply b).comp (continuous_apply a)
  have hK_herm : K.IsHermitian := by
    ext a b
    change star (K b a) = K a b
    have hclosed : IsClosed {L : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ | star (L b a) = L a b} :=
      isClosed_eq (continuous_star.comp (hcont_entry b a)) (hcont_entry a b)
    refine clusterPt_mem_of_isClosed hcl continuous_id hclosed (Filter.Eventually.of_forall ?_)
    intro p
    change star (Knet p b a) = Knet p a b
    dsimp only [Knet, Matrix.of_apply]
    split_ifs with hb ha ha
    · exact (hpsd p).isHermitian.apply (toRect p a ha) (toRect p b hb)
    · simp
    · simp
    · simp
  have hK_quad (x : (ι ⊕ κ) →₀ ℂ) :
      0 ≤ x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * K a b * xb := by
    let Q : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ → ℂ :=
      fun L ↦ x.sum fun a xa ↦ x.sum fun b xb ↦ star xa * L a b * xb
    have hQ_cont : Continuous Q :=
      continuous_finset_sum_fun x.support _ fun a _ ↦
        continuous_finset_sum_fun x.support _ fun b _ ↦
          (continuous_const.mul (hcont_entry a b)).mul continuous_const
    have hS_closed : IsClosed {z : ℂ | 0 ≤ z} := by
      have heq : {z : ℂ | 0 ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | 0 = z.im} := by
        ext z; exact Complex.nonneg_iff
      rw [heq]
      exact (isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_eq continuous_const Complex.continuous_im)
    let s₀ : Finset ι := x.support.biUnion (Sum.elim singleton fun _ ↦ ∅)
    let t₀ : Finset κ := x.support.biUnion (Sum.elim (fun _ ↦ ∅) singleton)
    refine clusterPt_mem_of_isClosed hcl hQ_cont hS_closed
      (Filter.eventually_atTop.mpr ⟨(s₀, t₀), fun p hp ↦ ?_⟩)
    have hmem_x (a : x.support) : memRect p a.val := by
      rcases a with ⟨i | j, ha⟩
      · exact hp.1 (Finset.mem_biUnion.mpr ⟨Sum.inl i, ha, Finset.mem_singleton_self i⟩)
      · exact hp.2 (Finset.mem_biUnion.mpr ⟨Sum.inr j, ha, Finset.mem_singleton_self j⟩)
    let e : x.support → p.1 ⊕ p.2 := fun a ↦ toRect p a.val (hmem_x a)
    let y : x.support → ℂ := fun a ↦ x a.val
    have hnonneg := ((hpsd p).submatrix e).dotProduct_mulVec_nonneg y
    have hsum_eq : star y ⬝ᵥ ((M p).submatrix e e *ᵥ y) = Q (Knet p) := by
      dsimp only [Q, Finsupp.sum]
      rw [← Finset.sum_coe_sort x.support]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_coe_sort x.support]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.submatrix_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hK_ab : Knet p a.val b.val = M p (e a) (e b) := by
        dsimp only [Knet, Matrix.of_apply, e]
        simp [hmem_x a, hmem_x b]
      rw [hK_ab, mul_assoc]
    exact hsum_eq ▸ hnonneg
  have hK_off (i : ι) (j : κ) : K (Sum.inl i) (Sum.inr j) = Φ i j := by
    change K (Sum.inl i) (Sum.inr j) ∈ ({Φ i j} : Set ℂ)
    refine clusterPt_mem_of_isClosed hcl (hcont_entry (Sum.inl i) (Sum.inr j))
      isClosed_singleton (Filter.eventually_atTop.mpr ⟨({i}, {j}), fun p hp ↦ ?_⟩)
    have hi : memRect p (Sum.inl i) := hp.1 (Finset.mem_singleton_self i)
    have hj : memRect p (Sum.inr j) := hp.2 (Finset.mem_singleton_self j)
    simp [Knet, hi, hj, toRect, M]
  have hK_diag_left (i : ι) : (K (Sum.inl i) (Sum.inl i)).re ≤ C := by
    change (K (Sum.inl i) (Sum.inl i)).re ∈ Set.Iic C
    refine clusterPt_mem_of_isClosed hcl
      (Complex.continuous_re.comp (hcont_entry (Sum.inl i) (Sum.inl i)))
      isClosed_Iic (Filter.Eventually.of_forall fun p ↦ ?_)
    change (Knet p (Sum.inl i) (Sum.inl i)).re ≤ C
    dsimp only [Knet, Matrix.of_apply]
    by_cases hi : memRect p (Sum.inl i)
    · simpa [hi, toRect, M] using hD₁ p ⟨i, hi⟩
    · simp [hi, hC]
  have hK_diag_right (j : κ) : (K (Sum.inr j) (Sum.inr j)).re ≤ C := by
    change (K (Sum.inr j) (Sum.inr j)).re ∈ Set.Iic C
    refine clusterPt_mem_of_isClosed hcl
      (Complex.continuous_re.comp (hcont_entry (Sum.inr j) (Sum.inr j)))
      isClosed_Iic (Filter.Eventually.of_forall fun p ↦ ?_)
    change (Knet p (Sum.inr j) (Sum.inr j)).re ≤ C
    dsimp only [Knet, Matrix.of_apply]
    by_cases hj : memRect p (Sum.inr j)
    · simpa [hj, toRect, M] using hD₂ p ⟨j, hj⟩
    · simp [hj, hC]
  exact ⟨K, ⟨hK_herm, hK_quad⟩, hK_off, hK_diag_left, hK_diag_right⟩

end PosSemidefExtension

/-! ### 3. GNS / RKHS Hilbert Realization of Positive-Semidefinite Kernels -/

section GNSRealization

private structure KernelPreHilbert {α : Type w} {K : Matrix α α ℂ} (_hK : K.PosSemidef) :
    Type w where
  ofFinsupp ::
  toFinsupp : α →₀ ℂ

private noncomputable instance instAddCommGroupKernelPreHilbert {α : Type w} {K : Matrix α α ℂ}
    (hK : K.PosSemidef) : AddCommGroup (KernelPreHilbert hK) where
  zero := ⟨0⟩
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul n x := ⟨n • x.toFinsupp⟩
  add_assoc _ _ _ := congrArg KernelPreHilbert.ofFinsupp (add_assoc _ _ _)
  zero_add _ := congrArg KernelPreHilbert.ofFinsupp (zero_add _)
  add_zero _ := congrArg KernelPreHilbert.ofFinsupp (add_zero _)
  neg_add_cancel _ := congrArg KernelPreHilbert.ofFinsupp (neg_add_cancel _)
  add_comm _ _ := congrArg KernelPreHilbert.ofFinsupp (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg KernelPreHilbert.ofFinsupp (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg KernelPreHilbert.ofFinsupp (zero_smul ℕ _)
  nsmul_succ n x := congrArg KernelPreHilbert.ofFinsupp (succ_nsmul x.toFinsupp n)
  zsmul_zero' _ := congrArg KernelPreHilbert.ofFinsupp (zero_smul ℤ _)
  zsmul_succ' n x := congrArg KernelPreHilbert.ofFinsupp (SubNegMonoid.zsmul_succ' n x.toFinsupp)
  zsmul_neg' n x := congrArg KernelPreHilbert.ofFinsupp (SubNegMonoid.zsmul_neg' n x.toFinsupp)

private noncomputable instance instModuleKernelPreHilbert {α : Type w} {K : Matrix α α ℂ}
    (hK : K.PosSemidef) : Module ℂ (KernelPreHilbert hK) where
  smul c x := ⟨c • x.toFinsupp⟩
  one_smul _ := congrArg KernelPreHilbert.ofFinsupp (one_smul ℂ _)
  mul_smul _ _ _ := congrArg KernelPreHilbert.ofFinsupp (mul_smul _ _ _)
  smul_zero _ := congrArg KernelPreHilbert.ofFinsupp (smul_zero _)
  smul_add _ _ _ := congrArg KernelPreHilbert.ofFinsupp (smul_add _ _ _)
  add_smul _ _ _ := congrArg KernelPreHilbert.ofFinsupp (add_smul _ _ _)
  zero_smul _ := congrArg KernelPreHilbert.ofFinsupp (zero_smul ℂ _)

private noncomputable def kernelSesqForm {α : Type w} (K : Matrix α α ℂ)
    (x y : α →₀ ℂ) : ℂ :=
  x.sum fun a xa ↦ y.sum fun b yb ↦ star xa * K a b * yb

private noncomputable instance instPreInnerCoreKernelPreHilbert {α : Type w} {K : Matrix α α ℂ}
    (hK : K.PosSemidef) : PreInnerProductSpace.Core ℂ (KernelPreHilbert hK) where
  inner x y := kernelSesqForm K x.toFinsupp y.toFinsupp
  conj_inner_symm x y := by
    dsimp only [kernelSesqForm, Finsupp.sum]
    rw [map_sum]
    simp only [map_sum, ← RCLike.star_def, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hba : star (K b a) = K a b := hK.isHermitian.apply a b
    rw [hba]
    ring
  re_inner_nonneg x := (RCLike.nonneg_iff.mp (hK.2 x.toFinsupp)).1
  add_left x y z := by
    change kernelSesqForm K (x.toFinsupp + y.toFinsupp) z.toFinsupp =
      kernelSesqForm K x.toFinsupp z.toFinsupp + kernelSesqForm K y.toFinsupp z.toFinsupp
    dsimp only [kernelSesqForm]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun a xa₁ xa₂ ↦ by
      simp only [star_add, add_mul, Finsupp.sum_add]
  smul_left x y r := by
    change kernelSesqForm K (r • x.toFinsupp) y.toFinsupp =
      starRingEnd ℂ r * kernelSesqForm K x.toFinsupp y.toFinsupp
    dsimp only [kernelSesqForm]
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only
    rw [Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_eq_mul, star_mul, RCLike.star_def]
    ring

@[instance_reducible]
private noncomputable def instSeminormedAddCommGroupKernelPreHilbert {α : Type w}
    {K : Matrix α α ℂ} (hK : K.PosSemidef) :
    SeminormedAddCommGroup (KernelPreHilbert hK) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (KernelPreHilbert hK) _ _ _
    (instPreInnerCoreKernelPreHilbert hK)

attribute [local instance] instSeminormedAddCommGroupKernelPreHilbert

private noncomputable instance instInnerProductSpaceKernelPreHilbert {α : Type w}
    {K : Matrix α α ℂ} (hK : K.PosSemidef) :
    InnerProductSpace ℂ (KernelPreHilbert hK) :=
  InnerProductSpace.ofCore (instPreInnerCoreKernelPreHilbert hK)

/-- **Kolmogorov / Moore--Aronszajn Hilbert-space realization**: for any index type `α : Type w`
and any positive-semidefinite kernel `K : Matrix α α ℂ`, there exist a complete Hilbert space
`H : Type w` over `ℂ` and a map `w : α → H` such that `K a b = ⟪w a, w b⟫_ℂ` for all `a, b : α`
and `‖w a‖ ^ 2 = (K a a).re` for all `a : α`. -/
theorem exists_hilbert_inner_eq_of_posSemidef {α : Type w} {K : Matrix α α ℂ}
    (hK : K.PosSemidef) :
    ∃ (H : Type w) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (w : α → H),
      (∀ a b, K a b = ⟪w a, w b⟫_ℂ) ∧ (∀ a, ‖w a‖ ^ 2 = (K a a).re) := by
  let H : Type w := UniformSpace.Completion (KernelPreHilbert hK)
  let e : α → KernelPreHilbert hK := fun a ↦ ⟨Finsupp.single a 1⟩
  let w : α → H := fun a ↦ (e a : H)
  have hinner (a b : α) : K a b = ⟪w a, w b⟫_ℂ := by
    rw [show ⟪w a, w b⟫_ℂ = ⟪e a, e b⟫_ℂ from UniformSpace.Completion.inner_coe (e a) (e b)]
    change K a b = kernelSesqForm K (Finsupp.single a 1) (Finsupp.single b 1)
    dsimp only [kernelSesqForm]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp
  refine ⟨H, inferInstance, inferInstance, inferInstance, w, hinner, fun a ↦ ?_⟩
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) (w a), ← hinner a a, RCLike.re_eq_complex_re]

end GNSRealization

/-! ### 4. Pisier's Factorization Theorem and Equivalence -/

section PisierTheorem

/-- **Pisier's factorization theorem (norm bound `C`, quadratic form)**: if `Φ : ι → κ → ℂ` is a
discrete Schur multiplier with `discreteSchurNorm Φ ≤ C`, then there exist a complete Hilbert
space `H : Type (max u v)` over `ℂ` and maps `u : ι → H`, `v : κ → H` such that
`Φ i j = ⟪u i, v j⟫_ℂ`, `‖u i‖ ^ 2 ≤ C`, and `‖v j‖ ^ 2 ≤ C`. -/
theorem exists_hilbert_inner_eq_of_discreteSchurNorm_le
    {ι : Type u} {κ : Type v} {Φ : ι → κ → ℂ} {C : ℝ}
    (hΦ : IsDiscreteSchurMultiplier Φ) (hle : discreteSchurNorm Φ ≤ C) :
    ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (u : ι → H) (v : κ → H),
      (∀ i j, Φ i j = ⟪u i, v j⟫_ℂ) ∧
        (∀ i, ‖u i‖ ^ 2 ≤ C) ∧ (∀ j, ‖v j‖ ^ 2 ≤ C) := by
  obtain ⟨K, hK_psd, hK_off, hK_left, hK_right⟩ :=
    exists_posSemidef_of_discreteSchurNorm_le hΦ hle
  obtain ⟨H, instN, instI, instC, w, hw_inner, hw_sq⟩ :=
    exists_hilbert_inner_eq_of_posSemidef hK_psd
  exact ⟨H, instN, instI, instC, fun i ↦ w (Sum.inl i), fun j ↦ w (Sum.inr j),
    fun i j ↦ (hK_off i j).symm.trans (hw_inner (Sum.inl i) (Sum.inr j)),
    fun i ↦ (hw_sq (Sum.inl i)).trans_le (hK_left i),
    fun j ↦ (hw_sq (Sum.inr j)).trans_le (hK_right j)⟩

/-- **Pisier's factorization theorem (norm bound `√C`)**: if `Φ : ι → κ → ℂ` is a discrete Schur
multiplier with `discreteSchurNorm Φ ≤ C`, then there exist a complete Hilbert space
`H : Type (max u v)` over `ℂ` and maps `u : ι → H`, `v : κ → H` such that
`Φ i j = ⟪u i, v j⟫_ℂ`, `‖u i‖ ≤ √C`, and `‖v j‖ ≤ √C`. -/
theorem exists_hilbert_inner_eq_norm_le_of_discreteSchurNorm_le
    {ι : Type u} {κ : Type v} {Φ : ι → κ → ℂ} {C : ℝ}
    (hΦ : IsDiscreteSchurMultiplier Φ) (hle : discreteSchurNorm Φ ≤ C) :
    ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (u : ι → H) (v : κ → H),
      (∀ i j, Φ i j = ⟪u i, v j⟫_ℂ) ∧
        (∀ i, ‖u i‖ ≤ √C) ∧ (∀ j, ‖v j‖ ≤ √C) := by
  obtain ⟨H, instN, instI, instC, u, v, h_eq, hu, hv⟩ :=
    exists_hilbert_inner_eq_of_discreteSchurNorm_le hΦ hle
  exact ⟨H, instN, instI, instC, u, v, h_eq,
    fun i ↦ Real.le_sqrt_of_sq_le (hu i), fun j ↦ Real.le_sqrt_of_sq_le (hv j)⟩

/-- **Pisier's factorization theorem (sharp quadratic norm attainment)**: every discrete Schur
multiplier `Φ : ι → κ → ℂ` admits a complete Hilbert space `H : Type (max u v)` and families
`u : ι → H`, `v : κ → H` with `Φ i j = ⟪u i, v j⟫_ℂ`, `‖u i‖ ^ 2 ≤ discreteSchurNorm Φ`, and
`‖v j‖ ^ 2 ≤ discreteSchurNorm Φ`. -/
theorem exists_hilbert_inner_eq
    {ι : Type u} {κ : Type v} {Φ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) :
    ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (u : ι → H) (v : κ → H),
      (∀ i j, Φ i j = ⟪u i, v j⟫_ℂ) ∧
        (∀ i, ‖u i‖ ^ 2 ≤ discreteSchurNorm Φ) ∧
        (∀ j, ‖v j‖ ^ 2 ≤ discreteSchurNorm Φ) :=
  exists_hilbert_inner_eq_of_discreteSchurNorm_le hΦ le_rfl

/-- **Pisier's factorization theorem (balanced square-root norm attainment)**: every discrete
Schur multiplier `Φ : ι → κ → ℂ` admits a complete Hilbert space `H : Type (max u v)` and families
`u : ι → H`, `v : κ → H` with `Φ i j = ⟪u i, v j⟫_ℂ`, `‖u i‖ ≤ √(discreteSchurNorm Φ)`, and
`‖v j‖ ≤ √(discreteSchurNorm Φ)`. -/
theorem exists_hilbert_inner_eq_norm_le
    {ι : Type u} {κ : Type v} {Φ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) :
    ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (u : ι → H) (v : κ → H),
      (∀ i j, Φ i j = ⟪u i, v j⟫_ℂ) ∧
        (∀ i, ‖u i‖ ≤ √(discreteSchurNorm Φ)) ∧
        (∀ j, ‖v j‖ ≤ √(discreteSchurNorm Φ)) :=
  exists_hilbert_inner_eq_norm_le_of_discreteSchurNorm_le hΦ le_rfl

/-- **Pisier's factorization theorem (asymmetric unit-row normalization)**: every discrete Schur
multiplier `Φ : ι → κ → ℂ` admits a complete Hilbert space `H : Type (max u v)` and families
`u : ι → H`, `v : κ → H` with `Φ i j = ⟪u i, v j⟫_ℂ`, `‖u i‖ ≤ 1`, and
`‖v j‖ ≤ discreteSchurNorm Φ`. -/
theorem exists_hilbert_inner_eq_one
    {ι : Type u} {κ : Type v} {Φ : ι → κ → ℂ}
    (hΦ : IsDiscreteSchurMultiplier Φ) :
    ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : CompleteSpace H) (u : ι → H) (v : κ → H),
      (∀ i j, Φ i j = ⟪u i, v j⟫_ℂ) ∧
        (∀ i, ‖u i‖ ≤ 1) ∧ (∀ j, ‖v j‖ ≤ discreteSchurNorm Φ) := by
  obtain ⟨H, instN, instI, instC, u, v, h_eq, hu, hv⟩ := exists_hilbert_inner_eq_norm_le hΦ
  rcases eq_or_lt_of_le (discreteSchurNorm_nonneg Φ) with h0 | hpos
  · refine ⟨H, instN, instI, instC, u, v, h_eq, fun i ↦ ?_, fun j ↦ ?_⟩
    · have hui := hu i
      rw [← h0, Real.sqrt_zero] at hui
      exact hui.trans zero_le_one
    · have hvj := hv j
      rw [← h0, Real.sqrt_zero] at hvj
      exact hvj.trans h0.le
  · let s : ℝ := √(discreteSchurNorm Φ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    refine ⟨H, instN, instI, instC, fun i ↦ ((s⁻¹ : ℝ) : ℂ) • u i,
      fun j ↦ (s : ℂ) • v j, fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hs_pos.ne', Complex.ofReal_one, one_mul, h_eq i j]
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hs_pos).le]
      calc s⁻¹ * ‖u i‖ ≤ s⁻¹ * s := mul_le_mul_of_nonneg_left (hu i) (inv_pos.mpr hs_pos).le
        _ = 1 := inv_mul_cancel₀ hs_pos.ne'
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      calc s * ‖v j‖ ≤ s * s := mul_le_mul_of_nonneg_left (hv j) hs_pos.le
        _ = discreteSchurNorm Φ := Real.mul_self_sqrt hpos.le

/-- **Quantitative Pisier characterization of discrete Schur multipliers**: for `0 ≤ C`,
`Φ : ι → κ → ℂ` is a discrete Schur multiplier with `discreteSchurNorm Φ ≤ C` if and only if there
exist a complete Hilbert space `H : Type (max u v)` over `ℂ` and families `u : ι → H`, `v : κ → H`
such that `Φ i j = ⟪u i, v j⟫_ℂ`, `‖u i‖ ^ 2 ≤ C`, and `‖v j‖ ^ 2 ≤ C`. -/
theorem isDiscreteSchurMultiplier_and_discreteSchurNorm_le_iff_exists_hilbert_inner_eq
    {ι : Type u} {κ : Type v} (Φ : ι → κ → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    (IsDiscreteSchurMultiplier Φ ∧ discreteSchurNorm Φ ≤ C) ↔
      ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (_ : CompleteSpace H) (u : ι → H) (v : κ → H),
        (∀ i j, Φ i j = ⟪u i, v j⟫_ℂ) ∧
          (∀ i, ‖u i‖ ^ 2 ≤ C) ∧ (∀ j, ‖v j‖ ^ 2 ≤ C) := by
  refine ⟨fun ⟨hΦ, hle⟩ ↦ exists_hilbert_inner_eq_of_discreteSchurNorm_le hΦ hle, ?_⟩
  rintro ⟨H, instN, instI, _, u, v, h_eq, hu, hv⟩
  exact ⟨isDiscreteSchurMultiplier_of_inner_eq h_eq
    (fun i ↦ Real.le_sqrt_of_sq_le (hu i)) (fun j ↦ Real.le_sqrt_of_sq_le (hv j)),
    discreteSchurNorm_le_of_inner_eq_sq hC h_eq hu hv⟩

/-- **Qualitative Pisier characterization**: a kernel `Φ : ι → κ → ℂ` is a discrete Schur
multiplier if and only if it admits a uniformly norm-bounded inner-product representation in a
complete Hilbert space `H : Type (max u v)`. -/
theorem isDiscreteSchurMultiplier_iff_exists_hilbert_inner_eq
    {ι : Type u} {κ : Type v} (Φ : ι → κ → ℂ) :
    IsDiscreteSchurMultiplier Φ ↔
      ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
          (_ : CompleteSpace H) (u : ι → H) (v : κ → H) (C : ℝ),
        (∀ i j, Φ i j = ⟪u i, v j⟫_ℂ) ∧
          (∀ i, ‖u i‖ ≤ C) ∧ (∀ j, ‖v j‖ ≤ C) := by
  refine ⟨fun hΦ ↦ ?_, ?_⟩
  · obtain ⟨H, instN, instI, instC, u, v, h_eq, hu, hv⟩ := exists_hilbert_inner_eq_norm_le hΦ
    exact ⟨H, instN, instI, instC, u, v, √(discreteSchurNorm Φ), h_eq, hu, hv⟩
  · rintro ⟨H, instN, instI, _, u, v, C, h_eq, hu, hv⟩
    exact isDiscreteSchurMultiplier_of_inner_eq h_eq hu hv

end PisierTheorem

/-! ### 5. Positive and Negative Separation Witnesses -/

section Witnesses

/-- **Rank-one outer-product multiplier**: for bounded scalar functions `a : ι → ℂ` (`‖a i‖ ≤ r`)
and `b : κ → ℂ` (`‖b j‖ ≤ c`), the outer-product kernel `fun i j ↦ a i * b j` is a discrete Schur
multiplier (realized in the 1-dimensional Hilbert space `ℂ`). -/
theorem isDiscreteSchurMultiplier_mul_outer
    {ι : Type u} {κ : Type v} {a : ι → ℂ} {b : κ → ℂ} {r c : ℝ}
    (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ j, ‖b j‖ ≤ c) :
    IsDiscreteSchurMultiplier (fun i j ↦ a i * b j) :=
  isDiscreteSchurMultiplier_of_inner_eq (E := ℂ)
    (u := fun i ↦ star (a i)) (v := b)
    (fun i j ↦ by simp [mul_comm])
    (fun i ↦ by simpa only [norm_star] using ha i) hb

/-- **Norm bound for rank-one outer-product multipliers**: if `0 ≤ r`, `0 ≤ c`, `‖a i‖ ≤ r`, and
`‖b j‖ ≤ c`, then `discreteSchurNorm (fun i j ↦ a i * b j) ≤ r * c`. -/
theorem discreteSchurNorm_mul_outer_le
    {ι : Type u} {κ : Type v} {a : ι → ℂ} {b : κ → ℂ} {r c : ℝ}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ j, ‖b j‖ ≤ c) :
    discreteSchurNorm (fun i j ↦ a i * b j) ≤ r * c :=
  discreteSchurNorm_le_of_inner_eq (E := ℂ) hr hc
    (u := fun i ↦ star (a i)) (v := b)
    (fun i j ↦ by simp [mul_comm])
    (fun i ↦ by simpa only [norm_star] using ha i) hb

/-- **Kronecker-delta diagonal multiplier**: on any index type `ι` with decidable equality, the
diagonal identity kernel `fun i j ↦ if i = j then 1 else 0` is a discrete Schur multiplier,
realized by the canonical orthonormal basis `lp.single 2 i 1` in `ℓ²(ι, ℂ)`. -/
theorem isDiscreteSchurMultiplier_kroneckerDelta {ι : Type u} [DecidableEq ι] :
    IsDiscreteSchurMultiplier (fun i j : ι ↦ if i = j then (1 : ℂ) else 0) :=
  isDiscreteSchurMultiplier_of_inner_eq (E := lp (fun _ : ι ↦ ℂ) 2)
    (Φ := fun i j : ι ↦ if i = j then (1 : ℂ) else 0)
    (u := fun i ↦ lp.single 2 i (1 : ℂ)) (v := fun j ↦ lp.single 2 j (1 : ℂ))
    (r := 1) (c := 1)
    (fun i j ↦ by
      rw [lp.inner_single_left]
      by_cases hij : i = j <;> simp [lp.single_apply, hij])
    (fun i ↦ by rw [lp.norm_single (by norm_num), norm_one])
    (fun j ↦ by rw [lp.norm_single (by norm_num), norm_one])

/-- On any nonempty index type `ι` with decidable equality, the Kronecker-delta diagonal
multiplier has `discreteSchurNorm` equal to `1`. -/
theorem discreteSchurNorm_kroneckerDelta {ι : Type u} [DecidableEq ι] [Nonempty ι] :
    discreteSchurNorm (fun i j : ι ↦ if i = j then (1 : ℂ) else 0) = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine le_antisymm ?_ ?_
  · have hle := discreteSchurNorm_le_of_inner_eq (E := lp (fun _ : ι ↦ ℂ) 2)
      (Φ := fun i j : ι ↦ if i = j then (1 : ℂ) else 0)
      zero_le_one zero_le_one
      (u := fun i : ι ↦ lp.single 2 i (1 : ℂ)) (v := fun j : ι ↦ lp.single 2 j (1 : ℂ))
      (fun i j ↦ by
        rw [lp.inner_single_left]
        by_cases hij : i = j <;> simp [lp.single_apply, hij])
      (fun i ↦ by rw [lp.norm_single (by norm_num), norm_one])
      (fun j ↦ by rw [lp.norm_single (by norm_num), norm_one])
    rwa [mul_one] at hle
  · have h := norm_entry_le_discreteSchurNorm isDiscreteSchurMultiplier_kroneckerDelta i₀ i₀
    simpa using h

/-- **Infinite-dimensional sharpness of Pisier's Hilbert space**: on an infinite index type `ι`
(such as `ℕ`), the Kronecker-delta discrete Schur multiplier cannot be factored through any
finite-dimensional inner product space `E`. -/
theorem not_exists_finiteDimensional_inner_eq_kroneckerDelta
    {ι : Type u} [DecidableEq ι] [Infinite ι]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] :
    ¬ ∃ (u v : ι → E), ∀ i j : ι, (if i = j then (1 : ℂ) else 0) = ⟪u i, v j⟫_ℂ := by
  rintro ⟨u, v, h_eq⟩
  have hlin : LinearIndependent ℂ u := by
    rw [linearIndependent_iff']
    intro s c hc j hj
    have h0 : ⟪∑ i ∈ s, c i • u i, v j⟫_ℂ = 0 := by rw [hc, inner_zero_left]
    rw [sum_inner] at h0
    have hsum : (∑ i ∈ s, ⟪c i • u i, v j⟫_ℂ) = starRingEnd ℂ (c j) := by
      rw [Finset.sum_eq_single j]
      · rw [inner_smul_left, ← h_eq j j]; simp
      · intro i _ hij
        rw [inner_smul_left, ← h_eq i j]; simp [hij]
      · intro hj'; exact absurd hj hj'
    exact starRingEnd_self_apply (c j) ▸ by simpa [hsum] using congrArg (starRingEnd ℂ) h0
  let n : ℕ := Module.finrank ℂ E + 1
  let emb : Fin n ↪ ι := (Fin.valEmbedding).trans (Infinite.natEmbedding ι)
  have hlin_fin : LinearIndependent ℂ (u ∘ emb) := hlin.comp emb emb.injective
  have hcard := hlin_fin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- **Negative separation witness on `ℕ`**: there exists a `{0, 1}`-valued kernel
`Φ : ℕ → ℕ → ℂ` (entrywise bounded in modulus by `1`) that is not a discrete Schur multiplier and
admits no norm-bounded inner-product representation in any complex inner product space `E`. -/
theorem exists_bounded_entries_not_hilbert_factorizable_nat :
    ∃ Φ : ℕ → ℕ → ℂ,
      (∀ i j, Φ i j = 0 ∨ Φ i j = 1) ∧ (∀ i j, ‖Φ i j‖ ≤ 1) ∧
        ¬ IsDiscreteSchurMultiplier Φ ∧
        ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
          (u v : ℕ → E) (r c : ℝ),
          (∀ i j, Φ i j = ⟪u i, v j⟫_ℂ) → (∀ i, ‖u i‖ ≤ r) → (∀ j, ‖v j‖ ≤ c) → False :=
  ⟨livshitsBlockKernel, livshitsBlockKernel_zero_or_one, norm_livshitsBlockKernel_le_one,
    not_isDiscreteSchurMultiplier_livshitsBlockKernel,
    fun _ _ _ _ h_eq hu hv ↦ not_isDiscreteSchurMultiplier_livshitsBlockKernel
      (isDiscreteSchurMultiplier_of_inner_eq h_eq hu hv)⟩

end Witnesses

end SchurMultiplier
