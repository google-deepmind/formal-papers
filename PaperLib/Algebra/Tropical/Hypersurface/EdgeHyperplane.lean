module

public import PaperLib.Algebra.Tropical.Hypersurface.Configuration

/-!
# Direction Spans, Edge Hyperplanes, and Planar Tropical Line Witnesses

This module develops Euclidean direction spans, orthogonal subspaces, codimension-$1$ edge
hyperplanes, and concrete planar tropical line witnesses on $\mathbb{R}^n$:

1. **Direction Spans and Edge Hyperplanes**:
   `configDirectionSpan`, `configOrthogonalSubspace`, inclusion
   `configOrthogonalSubspace_subset_zeroTropConfigHypersurface`, `edgeHyperplane`, and the
   codimension-$1$ dimension identity `finrank_edgeHyperplane_add_one`.
2. **Standard Tropical Line Witnesses**:
   `twoPointConfig1D`, `standardTropLineConfig2D`, `standardTropicalLine`, the explicit three-ray
   characterization `mem_zeroTropConfigHypersurface_standardTropLineConfig2D_iff`, and positive
   and negative non-vacuity witnesses for `IsTropMaximizer` and `IsHypersurfacePoint`.

## Main declarations

- `TropicalPolynomial.configDirectionSpan`, `TropicalPolynomial.configOrthogonalSubspace`,
  `TropicalPolynomial.configOrthogonalSubspace_subset_zeroTropConfigHypersurface`,
  `TropicalPolynomial.edgeHyperplane`, `TropicalPolynomial.finrank_edgeHyperplane_add_one`
- `TropicalPolynomial.twoPointConfig1D`, `TropicalPolynomial.standardTropLineConfig2D`,
  `TropicalPolynomial.standardTropicalLine`,
  `TropicalPolynomial.mem_zeroTropConfigHypersurface_standardTropLineConfig2D_iff`

## References

* Shelby Cox, Mark Curiel, *The tropical polytope is the set of all weighted tropical
  Fermat-Weber points*, arXiv:2310.07732 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section DirectionSpanAndEdgeHyperplanes

open Set

namespace TropicalPolynomial

variable {n m k : ℕ}

/-- Configuration direction span $L_A = \mathrm{span}_{\mathbb{R}}\{A_{j_1} - A_{j_2}\} \le
\mathbb{R}^n$. -/
def configDirectionSpan (A : Fin m → Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {v : Fin n → ℝ | ∃ j₁ j₂ : Fin m, v = A j₁ - A j₂}

/-- Defining formula for `configDirectionSpan`. -/
lemma configDirectionSpan_def (A : Fin m → Fin n → ℝ) :
    configDirectionSpan A =
      Submodule.span ℝ {v : Fin n → ℝ | ∃ j₁ j₂ : Fin m, v = A j₁ - A j₂} := rfl

/-- Every difference $A_{j_1} - A_{j_2}$ belongs to `configDirectionSpan A`. -/
lemma sub_mem_configDirectionSpan (A : Fin m → Fin n → ℝ) (j₁ j₂ : Fin m) :
    A j₁ - A j₂ ∈ configDirectionSpan A := Submodule.subset_span ⟨j₁, j₂, rfl⟩

/-- Dot-product orthogonal complement $L_A^\perp \le \mathbb{R}^n$ of `configDirectionSpan A`. -/
def configOrthogonalSubspace (A : Fin m → Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) :=
  (configDirectionSpan A).dotOrthogonal

/-- Defining formula for `configOrthogonalSubspace`. -/
lemma configOrthogonalSubspace_eq_dotOrthogonal (A : Fin m → Fin n → ℝ) :
    configOrthogonalSubspace A = (configDirectionSpan A).dotOrthogonal := rfl

/-- Membership in `configOrthogonalSubspace A` holds iff $x$ is dot-orthogonal to every
difference $A_{j_1} - A_{j_2}$. -/
@[simp, grind =] lemma mem_configOrthogonalSubspace_iff {A : Fin m → Fin n → ℝ} {x : Fin n → ℝ} :
    x ∈ configOrthogonalSubspace A ↔ ∀ j₁ j₂ : Fin m, dotProduct (A j₁ - A j₂) x = 0 := by
  rw [configOrthogonalSubspace_eq_dotOrthogonal, Submodule.mem_dotOrthogonal_iff]
  refine ⟨fun hx j₁ j₂ ↦ hx _ (sub_mem_configDirectionSpan A j₁ j₂), fun hx v hv ↦ ?_⟩
  refine Submodule.span_induction (fun _ ⟨j₁, j₂, h⟩ ↦ h ▸ hx j₁ j₂) (zero_dotProduct x)
    (fun u w _ _ hu hw ↦ by rw [add_dotProduct, hu, hw, add_zero])
    (fun c u _ hu ↦ by rw [smul_dotProduct, hu, smul_zero]) hv

/-- Every $x \in L_A^\perp$ is a zero-coefficient tropical maximizer for every index $j$. -/
lemma isTropMaximizer_zero_of_mem_configOrthogonalSubspace {A : Fin m → Fin n → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ configOrthogonalSubspace A) (j : Fin m) :
    IsTropMaximizer A 0 x j := by
  intro r; have hrj := mem_configOrthogonalSubspace_iff.mp hx r j
  rw [sub_dotProduct] at hrj; simp only [Pi.zero_apply, zero_add]; linarith

/-- Whenever $2 \le m$, $L_A^\perp \subseteq T(A, 0)$. -/
theorem configOrthogonalSubspace_subset_zeroTropConfigHypersurface (A : Fin m → Fin n → ℝ)
    (hm : 2 ≤ m) :
    (configOrthogonalSubspace A : Set (Fin n → ℝ)) ⊆ zeroTropConfigHypersurface A :=
  fun _ hx ↦ ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne (by norm_num),
    isTropMaximizer_zero_of_mem_configOrthogonalSubspace hx _,
    isTropMaximizer_zero_of_mem_configOrthogonalSubspace hx _⟩

/-- Family intersection form of $L_{A_i}^\perp \subseteq T(A_i, 0)$ when $2 \le m_i$. -/
theorem iInter_configOrthogonalSubspace_subset_iInter_zeroTropConfigHypersurface
    {m : Fin k → ℕ} (A : ∀ i : Fin k, Fin (m i) → Fin n → ℝ) (I : Set (Fin k))
    (hm : ∀ i ∈ I, 2 ≤ m i) :
    (⋂ i ∈ I, (configOrthogonalSubspace (A i) : Set (Fin n → ℝ))) ⊆
      ⋂ i ∈ I, zeroTropConfigHypersurface (A i) :=
  fun _ hx ↦ mem_iInter₂.mpr fun i hi ↦
    configOrthogonalSubspace_subset_zeroTropConfigHypersurface (A i) (hm i hi)
      (mem_iInter₂.mp hx i hi)

/-- Contrapositive edge-hyperplane witness when $V \not\subseteq T(A, 0)$ and $2 \le m$. -/
theorem exists_pair_not_subset_ker_of_not_subset_zeroTropConfigHypersurface
    {A : Fin m → Fin n → ℝ} (hm : 2 ≤ m) {V : Submodule ℝ (Fin n → ℝ)}
    (hnot : ¬ ((V : Set (Fin n → ℝ)) ⊆ zeroTropConfigHypersurface A)) :
    ∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧ ∃ x ∈ V, dotProduct (A j₁ - A j₂) x ≠ 0 := by
  by_contra! h
  refine hnot fun x hx ↦ configOrthogonalSubspace_subset_zeroTropConfigHypersurface A hm ?_
  rw [SetLike.mem_coe, mem_configOrthogonalSubspace_iff]
  intro j₁ j₂; rcases eq_or_ne j₁ j₂ with rfl | hne <;> [simp; exact h j₁ j₂ hne x hx]

/-- Edge hyperplane $H_{j_1, j_2}(A) = (\mathrm{span}_{\mathbb{R}}\{A_{j_1} - A_{j_2}\})^\perp \le
\mathbb{R}^n$. -/
def edgeHyperplane (A : Fin m → Fin n → ℝ) (j₁ j₂ : Fin m) : Submodule ℝ (Fin n → ℝ) :=
  (Submodule.span ℝ ({A j₁ - A j₂} : Set (Fin n → ℝ))).dotOrthogonal

/-- Defining formula for `edgeHyperplane`. -/
lemma edgeHyperplane_def (A : Fin m → Fin n → ℝ) (j₁ j₂ : Fin m) :
    edgeHyperplane A j₁ j₂ =
      (Submodule.span ℝ ({A j₁ - A j₂} : Set (Fin n → ℝ))).dotOrthogonal := rfl

/-- Membership in `edgeHyperplane A j₁ j₂` is equivalent to $\langle A_{j_1} - A_{j_2}, x \rangle
= 0$. -/
@[simp, grind =] lemma mem_edgeHyperplane_iff {A : Fin m → Fin n → ℝ} {j₁ j₂ : Fin m}
    {x : Fin n → ℝ} : x ∈ edgeHyperplane A j₁ j₂ ↔ dotProduct (A j₁ - A j₂) x = 0 := by
  rw [edgeHyperplane_def, Submodule.mem_dotOrthogonal_iff]
  refine ⟨fun h ↦ h _ (Submodule.subset_span (Set.mem_singleton _)), fun h v hv ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩; rw [smul_dotProduct, h, smul_zero]

/-- Whenever $A_{j_1} \ne A_{j_2}$, $\dim_{\mathbb{R}}(H_{j_1, j_2}(A)) + 1 = n$. -/
theorem finrank_edgeHyperplane_add_one {A : Fin m → Fin n → ℝ} {j₁ j₂ : Fin m}
    (h : A j₁ ≠ A j₂) : Module.finrank ℝ (edgeHyperplane A j₁ j₂) + 1 = n := by
  have h1 := Submodule.finrank_add_finrank_dotOrthogonal
    (Submodule.span ℝ ({A j₁ - A j₂} : Set (Fin n → ℝ)))
  rw [finrank_span_singleton (sub_ne_zero.mpr h), ← edgeHyperplane_def, Fintype.card_fin] at h1
  omega

end TropicalPolynomial

end DirectionSpanAndEdgeHyperplanes

section StandardTropicalLineWitnesses

namespace TropicalPolynomial

/-- Two-point exponent configuration $0 \mapsto (0)$, $1 \mapsto (1)$ in $\mathbb{R}^1$. -/
def twoPointConfig1D : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then 0 else 1

/-- Index $0$ of `twoPointConfig1D` is the zero vector. -/
@[simp] lemma twoPointConfig1D_zero : twoPointConfig1D 0 = 0 := rfl

/-- Index $1$ of `twoPointConfig1D` is the constant-$1$ vector. -/
@[simp] lemma twoPointConfig1D_one : twoPointConfig1D 1 = fun _ ↦ 1 := rfl

/-- At $x = 0 \in \mathbb{R}^1$ with $\omega = 0$, index $0$ maximizes `twoPointConfig1D`. -/
theorem isTropMaximizer_twoPointConfig1D_zero_zero :
    IsTropMaximizer twoPointConfig1D 0 0 0 := fun _ ↦ by simp

/-- At $x = (1) \in \mathbb{R}^1$ with $\omega = 0$, index $0$ fails `IsTropMaximizer`. -/
theorem not_isTropMaximizer_twoPointConfig1D_one_zero :
    ¬ IsTropMaximizer twoPointConfig1D 0 (fun _ ↦ 1) 0 := by
  intro h; have h1 := h 1; simp [twoPointConfig1D, dotProduct] at h1; linarith

/-- Standard planar tropical line configuration $L_0 = (0, 0)$, $L_1 = (1, 0)$, $L_2 = (0, 1)$ in
$\mathbb{R}^2$. -/
def standardTropLineConfig2D : Fin 3 → Fin 2 → ℝ
  | 0, _ => 0
  | 1, 0 => 1
  | 1, 1 => 0
  | 2, 0 => 0
  | 2, 1 => 1

/-- `standardTropLineConfig2D` is injective. -/
theorem standardTropLineConfig2D_injective : Function.Injective standardTropLineConfig2D := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · have h0 := congrFun h 0; norm_num [standardTropLineConfig2D] at h0
  · have h1 := congrFun h 1; norm_num [standardTropLineConfig2D] at h1
  · have h0 := congrFun h 0; norm_num [standardTropLineConfig2D] at h0
  · rfl
  · have h0 := congrFun h 0; norm_num [standardTropLineConfig2D] at h0
  · have h1 := congrFun h 1; norm_num [standardTropLineConfig2D] at h1
  · have h0 := congrFun h 0; norm_num [standardTropLineConfig2D] at h0
  · rfl

private lemma dotProduct_standardTropLineConfig2D_zero (x : Fin 2 → ℝ) :
    dotProduct (standardTropLineConfig2D 0) x = 0 := by simp [dotProduct, standardTropLineConfig2D]

private lemma dotProduct_standardTropLineConfig2D_one (x : Fin 2 → ℝ) :
    dotProduct (standardTropLineConfig2D 1) x = x 0 := by
  simp [dotProduct, standardTropLineConfig2D]

private lemma dotProduct_standardTropLineConfig2D_two (x : Fin 2 → ℝ) :
    dotProduct (standardTropLineConfig2D 2) x = x 1 := by
  simp [dotProduct, standardTropLineConfig2D]

private lemma isTropMaximizer_standardTropLineConfig2D_zero_iff (x : Fin 2 → ℝ) (j : Fin 3) :
    IsTropMaximizer standardTropLineConfig2D 0 x j ↔
      0 ≤ dotProduct (standardTropLineConfig2D j) x ∧
      x 0 ≤ dotProduct (standardTropLineConfig2D j) x ∧
      x 1 ≤ dotProduct (standardTropLineConfig2D j) x := by
  simp only [isTropMaximizer_iff, Pi.zero_apply, zero_add, Fin.forall_fin_succ, Fin.isValue,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true,
    dotProduct_standardTropLineConfig2D_zero, dotProduct_standardTropLineConfig2D_one,
    dotProduct_standardTropLineConfig2D_two]

private lemma ray_of_lt_isTropMaximizer_standardTropLineConfig2D {x : Fin 2 → ℝ} {j₁ j₂ : Fin 3}
    (hlt : j₁ < j₂) (hj₁ : IsTropMaximizer standardTropLineConfig2D 0 x j₁)
    (hj₂ : IsTropMaximizer standardTropLineConfig2D 0 x j₂) :
    (x 0 = 0 ∧ x 1 ≤ 0) ∨ (x 1 = 0 ∧ x 0 ≤ 0) ∨ (x 0 = x 1 ∧ 0 ≤ x 0) := by
  rcases Fin.exists_fin_succ.mp ⟨j₁, rfl⟩ with rfl | ⟨j₁', rfl⟩
  · rcases Fin.exists_fin_succ.mp ⟨j₂, rfl⟩ with rfl | ⟨j₂', rfl⟩
    · exact absurd hlt (lt_irrefl _)
    · rw [isTropMaximizer_standardTropLineConfig2D_zero_iff,
        dotProduct_standardTropLineConfig2D_zero] at hj₁
      rcases Fin.exists_fin_succ.mp ⟨j₂', rfl⟩ with rfl | ⟨j₂'', rfl⟩
      · have h2 : IsTropMaximizer standardTropLineConfig2D 0 x 1 := hj₂
        rw [isTropMaximizer_standardTropLineConfig2D_zero_iff,
          dotProduct_standardTropLineConfig2D_one] at h2
        exact Or.inl ⟨by linarith, hj₁.2.2⟩
      · fin_cases j₂''
        have h2 : IsTropMaximizer standardTropLineConfig2D 0 x 2 := hj₂
        rw [isTropMaximizer_standardTropLineConfig2D_zero_iff,
          dotProduct_standardTropLineConfig2D_two] at h2
        exact Or.inr (Or.inl ⟨by linarith, hj₁.2.1⟩)
  · rcases Fin.exists_fin_succ.mp ⟨j₁', rfl⟩ with rfl | ⟨j₁'', rfl⟩
    · rcases Fin.exists_fin_succ.mp ⟨j₂, rfl⟩ with rfl | ⟨j₂', rfl⟩
      · exact absurd hlt (by decide)
      · rcases Fin.exists_fin_succ.mp ⟨j₂', rfl⟩ with rfl | ⟨j₂'', rfl⟩
        · exact absurd hlt (lt_irrefl _)
        · fin_cases j₂''
          have h1 : IsTropMaximizer standardTropLineConfig2D 0 x 1 := hj₁
          have h2 : IsTropMaximizer standardTropLineConfig2D 0 x 2 := hj₂
          rw [isTropMaximizer_standardTropLineConfig2D_zero_iff,
            dotProduct_standardTropLineConfig2D_one] at h1
          rw [isTropMaximizer_standardTropLineConfig2D_zero_iff,
            dotProduct_standardTropLineConfig2D_two] at h2
          exact Or.inr (Or.inr ⟨by linarith, h1.1⟩)
    · fin_cases j₁''; fin_cases j₂ <;> exact absurd hlt (by decide)

/-- The zero-coefficient tropical hypersurface of `standardTropLineConfig2D` in $\mathbb{R}^2$ is
the union of the three closed half-rays $\mathbb{R}_{\ge 0}(0, -1)$, $\mathbb{R}_{\ge 0}(-1, 0)$,
and $\mathbb{R}_{\ge 0}(1, 1)$. -/
theorem mem_zeroTropConfigHypersurface_standardTropLineConfig2D_iff (x : Fin 2 → ℝ) :
    x ∈ zeroTropConfigHypersurface standardTropLineConfig2D ↔
      (x 0 = 0 ∧ x 1 ≤ 0) ∨ (x 1 = 0 ∧ x 0 ≤ 0) ∨ (x 0 = x 1 ∧ 0 ≤ x 0) := by
  rw [mem_zeroTropConfigHypersurface_iff, mem_tropConfigHypersurface_iff]
  refine ⟨fun ⟨j₁, j₂, hne, hj₁, hj₂⟩ ↦ ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ray_of_lt_isTropMaximizer_standardTropLineConfig2D hlt hj₁ hj₂
    · exact ray_of_lt_isTropMaximizer_standardTropLineConfig2D hgt hj₂ hj₁
  · rintro (⟨hx0, hx1⟩ | ⟨hx1, hx0⟩ | ⟨hx01, hx0⟩)
    · refine ⟨0, 1, by decide, ?_, ?_⟩
      · rw [isTropMaximizer_standardTropLineConfig2D_zero_iff,
          dotProduct_standardTropLineConfig2D_zero]; exact ⟨le_rfl, hx0.le, hx1⟩
      · rw [isTropMaximizer_standardTropLineConfig2D_zero_iff,
          dotProduct_standardTropLineConfig2D_one, hx0]; exact ⟨le_rfl, le_rfl, hx1⟩
    · refine ⟨0, 2, by decide, ?_, ?_⟩
      · rw [isTropMaximizer_standardTropLineConfig2D_zero_iff,
          dotProduct_standardTropLineConfig2D_zero]; exact ⟨le_rfl, hx0, hx1.le⟩
      · rw [isTropMaximizer_standardTropLineConfig2D_zero_iff,
          dotProduct_standardTropLineConfig2D_two, hx1]; exact ⟨le_rfl, hx0, le_rfl⟩
    · refine ⟨1, 2, by decide, ?_, ?_⟩
      · rw [isTropMaximizer_standardTropLineConfig2D_zero_iff,
          dotProduct_standardTropLineConfig2D_one]; exact ⟨hx0, le_rfl, hx01.symm.le⟩
      · rw [isTropMaximizer_standardTropLineConfig2D_zero_iff,
          dotProduct_standardTropLineConfig2D_two, ← hx01]; exact ⟨hx0, le_rfl, le_rfl⟩

/-- Non-vacuity witness: $(1, 1) \in \mathbb{R}^2$ lies on `standardTropLineConfig2D`. -/
theorem diagOne_mem_zeroTropConfigHypersurface_standardTropLineConfig2D :
    (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ zeroTropConfigHypersurface standardTropLineConfig2D := by
  rw [mem_zeroTropConfigHypersurface_standardTropLineConfig2D_iff]
  exact Or.inr (Or.inr ⟨rfl, zero_le_one⟩)

/-- Non-tautology witness: $(1, 2) \in \mathbb{R}^2$ lies outside `standardTropLineConfig2D`. -/
theorem offRayPoint2D_notMem_zeroTropConfigHypersurface_standardTropLineConfig2D :
    (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2) ∉
      zeroTropConfigHypersurface standardTropLineConfig2D := by
  rw [mem_zeroTropConfigHypersurface_standardTropLineConfig2D_iff]; norm_num

/-- Support-indexed standard planar tropical line on $\mathbb{R}^2$. -/
noncomputable def standardTropicalLine : TropicalPolynomial 2 :=
  ofConfig standardTropLineConfig2D 0

/-- `standardTropicalLine.hypersurface = zeroTropConfigHypersurface standardTropLineConfig2D`. -/
theorem hypersurface_standardTropicalLine :
    standardTropicalLine.hypersurface = zeroTropConfigHypersurface standardTropLineConfig2D :=
  hypersurface_ofConfig standardTropLineConfig2D_injective 0

/-- Positive witness for `IsHypersurfacePoint` on `Fin 2 → ℝ`. -/
theorem isHypersurfacePoint_standardTropicalLine_diagOne :
    standardTropicalLine.IsHypersurfacePoint (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  rw [← mem_hypersurface_iff_isHypersurfacePoint, hypersurface_standardTropicalLine]
  exact diagOne_mem_zeroTropConfigHypersurface_standardTropLineConfig2D

/-- Negative witness for `IsHypersurfacePoint` on `Fin 2 → ℝ`. -/
theorem not_isHypersurfacePoint_standardTropicalLine_offRay :
    ¬ standardTropicalLine.IsHypersurfacePoint (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2) := by
  rw [← mem_hypersurface_iff_isHypersurfacePoint, hypersurface_standardTropicalLine]
  exact offRayPoint2D_notMem_zeroTropConfigHypersurface_standardTropLineConfig2D

/-- Non-vacuity witness on nontrivial $\mathbb{R}^2$ for `IsTropMaximizer`. -/
theorem exists_isTropMaximizer_fin_three_2d :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (A : Fin 3 → Fin 2 → ℝ) (_ : Function.Injective A)
      (ω : Fin 3 → ℝ) (x : Fin 2 → ℝ) (_ : x ≠ 0) (j : Fin 3),
      IsTropMaximizer A ω x j :=
  ⟨inferInstance, standardTropLineConfig2D, standardTropLineConfig2D_injective, 0, fun _ ↦ 1,
    fun h ↦ one_ne_zero (congrFun h 0), 1, by
      rw [isTropMaximizer_standardTropLineConfig2D_zero_iff,
        dotProduct_standardTropLineConfig2D_one]; exact ⟨zero_le_one, le_rfl, le_rfl⟩⟩

/-- Non-tautology witness on nontrivial $\mathbb{R}^2$ for `IsTropMaximizer`. -/
theorem exists_not_isTropMaximizer_fin_three_2d :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (A : Fin 3 → Fin 2 → ℝ) (_ : Function.Injective A)
      (ω : Fin 3 → ℝ) (x : Fin 2 → ℝ) (j : Fin 3),
      ¬ IsTropMaximizer A ω x j :=
  ⟨inferInstance, standardTropLineConfig2D, standardTropLineConfig2D_injective, 0,
    fun i ↦ if i = 0 then 1 else 2, 1, by
      rw [isTropMaximizer_standardTropLineConfig2D_zero_iff,
        dotProduct_standardTropLineConfig2D_one]; norm_num⟩

/-- Non-vacuity witness on nontrivial $\mathbb{R}^2$ for `IsHypersurfacePoint`. -/
theorem exists_isHypersurfacePoint_nontrivial :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (f : TropicalPolynomial 2) (x : Fin 2 → ℝ),
      f.support.Nonempty ∧ f.IsHypersurfacePoint x :=
  ⟨inferInstance, standardTropicalLine, fun _ ↦ 1,
    ⟨standardTropLineConfig2D 0, mem_support_ofConfig.mpr ⟨0, rfl⟩⟩,
    isHypersurfacePoint_standardTropicalLine_diagOne⟩

/-- Non-tautology witness on nontrivial $\mathbb{R}^2$ for `IsHypersurfacePoint`. -/
theorem exists_not_isHypersurfacePoint_nontrivial :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (f : TropicalPolynomial 2) (x : Fin 2 → ℝ),
      f.support.Nonempty ∧ ¬ f.IsHypersurfacePoint x :=
  ⟨inferInstance, standardTropicalLine, fun i ↦ if i = 0 then 1 else 2,
    ⟨standardTropLineConfig2D 0, mem_support_ofConfig.mpr ⟨0, rfl⟩⟩,
    not_isHypersurfacePoint_standardTropicalLine_offRay⟩

end TropicalPolynomial

end StandardTropicalLineWitnesses
