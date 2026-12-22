module

public import PaperLib.Analysis.Spectral.EssentialMinimax.Minimax
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.KatoRellich
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Resolvent
public import TauCeti.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Abstract Birman--Schwinger Operator Pencils: Resolvents and Essential Spectrum

Foundational operator-pencil definitions, Kato--Rellich self-adjointness, shifted-resolvent
compactness, and essential-spectrum invariance for `LinearPMap.birmanSchwingerPencil`
(`L_γ = A - γ⁻¹ S²`) and `LinearPMap.birmanSchwingerOp` (`Q = S A⁻¹ S`) on real Hilbert spaces.

## Main declarations

* `LinearPMap.birmanSchwingerPencil`, `LinearPMap.birmanSchwingerOp`
* `LinearPMap.isSelfAdjoint_of_left_right_inv`, `LinearPMap.inner_nonneg_of_left_right_inv`,
  `LinearPMap.opNorm_le_inv_of_gap`, `LinearPMap.isSelfAdjoint_birmanSchwingerPencil`,
  `LinearPMap.isSelfAdjoint_birmanSchwingerOp`, `LinearPMap.inner_birmanSchwingerOp_nonneg`,
  `LinearPMap.isCompactOperator_birmanSchwingerOp`,
  `LinearPMap.isCompactOperator_sub_neg_resolvent_pencil`
* `LinearPMap.pencilEssentialSpectrum`, `LinearPMap.pencilEssentialInf`,
  `LinearPMap.mem_pencilEssentialSpectrum_iff_of_mem_resolventSet`,
  `LinearPMap.pencilEssentialSpectrum_birmanSchwingerPencil`,
  `LinearPMap.pencilEssentialInf_birmanSchwingerPencil`,
  `LinearPMap.le_of_mem_pencilEssentialSpectrum_of_gap`,
  `LinearPMap.le_pencilEssentialInf_of_gap`,
  `LinearPMap.pencilEssentialSpectrum_nonempty_iff_essentialSup_pos`
-/

@[expose] public section

noncomputable section

open Filter Set Submodule Function TauCeti WithLp
open scoped Topology ENNReal NNReal InnerProductSpace

namespace LinearPMap

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **Birman--Schwinger operator pencil** `L_γ = A - γ⁻¹ S²` on `A.domain`. -/
def birmanSchwingerPencil (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (γ : ℝ) : H →ₗ.[ℝ] H :=
  ((-(γ⁻¹ • S.comp S) : H →L[ℝ] H).toLinearMap) +ᵥ A

/-- Definitional unfolding of `LinearPMap.birmanSchwingerPencil`. -/
theorem birmanSchwingerPencil_def (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (γ : ℝ) :
    birmanSchwingerPencil A S γ = ((-(γ⁻¹ • S.comp S) : H →L[ℝ] H).toLinearMap) +ᵥ A := (rfl)

@[simp]
theorem birmanSchwingerPencil_domain (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (γ : ℝ) :
    (birmanSchwingerPencil A S γ).domain = A.domain := (rfl)

@[simp]
theorem birmanSchwingerPencil_apply (A : H →ₗ.[ℝ] H) (S : H →L[ℝ] H) (γ : ℝ)
    (x : (birmanSchwingerPencil A S γ).domain) :
    birmanSchwingerPencil A S γ x = A x - γ⁻¹ • S (S (x : H)) := by
  change (-(γ⁻¹ • S.comp S) : H →L[ℝ] H) (x : H) + A x = A x - γ⁻¹ • S (S (x : H))
  simp only [_root_.neg_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply]
  abel

/-- The symmetric **Birman--Schwinger operator** `Q = S A⁻¹ S` on `H`. -/
def birmanSchwingerOp (Ainv S : H →L[ℝ] H) : H →L[ℝ] H :=
  S.comp (Ainv.comp S)

/-- Definitional unfolding of `LinearPMap.birmanSchwingerOp`. -/
theorem birmanSchwingerOp_def (Ainv S : H →L[ℝ] H) :
    birmanSchwingerOp Ainv S = S.comp (Ainv.comp S) := (rfl)

@[simp]
theorem birmanSchwingerOp_apply (Ainv S : H →L[ℝ] H) (x : H) :
    birmanSchwingerOp Ainv S x = S (Ainv (S x)) := (rfl)

/-- A bounded right inverse `Ainv` of a formally self-adjoint partial linear map `A` on a complete
real Hilbert space is self-adjoint. -/
theorem isSelfAdjoint_of_left_right_inv [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    (hA : A.IsFormalAdjoint A) {Ainv : H →L[ℝ] H}
    (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y) :
    IsSelfAdjoint Ainv := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  let xu : A.domain := ⟨Ainv u, hAinv_mem u⟩
  let xv : A.domain := ⟨Ainv v, hAinv_mem v⟩
  calc ⟪Ainv u, v⟫_ℝ = ⟪(xu : H), A xv⟫_ℝ := by dsimp [xu, xv]; rw [hAinv_right v]
    _ = ⟪A xu, (xv : H)⟫_ℝ := (hA xu xv).symm
    _ = ⟪u, Ainv v⟫_ℝ := by dsimp [xu, xv]; rw [hAinv_right u]

/-- A bounded right inverse `Ainv` of a nonnegative partial linear map `A` has nonnegative
quadratic form. -/
theorem inner_nonneg_of_left_right_inv {A : H →ₗ.[ℝ] H}
    (hA_nonneg : ∀ x : A.domain, 0 ≤ ⟪(x : H), A x⟫_ℝ) {Ainv : H →L[ℝ] H}
    (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y) (y : H) :
    0 ≤ ⟪y, Ainv y⟫_ℝ := by
  have h := hA_nonneg ⟨Ainv y, hAinv_mem y⟩
  change 0 ≤ ⟪Ainv y, A ⟨Ainv y, hAinv_mem y⟩⟫_ℝ at h
  rwa [hAinv_right y, real_inner_comm] at h

/-- If `ε * ‖x‖ ^ 2 ≤ ⟪x, A x⟫_ℝ` on `A.domain` with `0 < ε`, any bounded right inverse `Ainv` of
`A` satisfies `‖Ainv‖ ≤ ε⁻¹`. -/
theorem opNorm_le_inv_of_gap {A : H →ₗ.[ℝ] H} {ε : ℝ} (hε : 0 < ε)
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ) {Ainv : H →L[ℝ] H}
    (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y) :
    ‖Ainv‖ ≤ ε⁻¹ := by
  refine Ainv.opNorm_le_bound (inv_nonneg.mpr hε.le) fun y ↦ ?_
  by_cases hy : Ainv y = 0
  · rw [hy, norm_zero]
    positivity
  · have hpos : 0 < ‖Ainv y‖ := norm_pos_iff.mpr hy
    have hgap := hA_gap ⟨Ainv y, hAinv_mem y⟩
    change ε * ‖Ainv y‖ ^ 2 ≤ ⟪Ainv y, A ⟨Ainv y, hAinv_mem y⟩⟫_ℝ at hgap
    rw [hAinv_right y] at hgap
    have hcs : ⟪Ainv y, y⟫_ℝ ≤ ‖Ainv y‖ * ‖y‖ := real_inner_le_norm (Ainv y) y
    have hle : ε * ‖Ainv y‖ ≤ ‖y‖ := by nlinarith [hgap, hcs]
    rwa [le_inv_mul_iff₀ hε]

/-- **Kato--Rellich self-adjointness of `birmanSchwingerPencil`**: for self-adjoint `A` and bounded
self-adjoint `S` on a complete real Hilbert space, `birmanSchwingerPencil A S γ` is self-adjoint
for every `γ : ℝ`. -/
theorem isSelfAdjoint_birmanSchwingerPencil [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {S : H →L[ℝ] H} (hS : IsSelfAdjoint S) (γ : ℝ) :
    IsSelfAdjoint (birmanSchwingerPencil A S γ) := by
  let V : H →L[ℝ] H := -(γ⁻¹ • S.comp S)
  have hS_sym : ∀ u v : H, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ := fun u v ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS) u v
  have hV_sym : (V.toLinearMap.toPMap ⊤).IsFormalAdjoint (V.toLinearMap.toPMap ⊤) := by
    intro x y
    change ⟪V (x : H), (y : H)⟫_ℝ = ⟪(x : H), V (y : H)⟫_ℝ
    simp only [V, _root_.neg_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right]
    rw [hS_sym (S x) y, hS_sym x (S y)]
  have hdom : (birmanSchwingerPencil A S γ).domain = (A + V.toLinearMap.toPMap ⊤).domain := by
    rw [birmanSchwingerPencil_domain, (V.isRelativelyBounded_toPMap (A := A) le_top).domain_add]
  have heq : birmanSchwingerPencil A S γ = A + V.toLinearMap.toPMap ⊤ := by
    refine LinearPMap.ext hdom fun x hx hy ↦ ?_
    rw [birmanSchwingerPencil_apply, add_apply]
    change A ⟨x, hx⟩ - γ⁻¹ • S (S x) = A ⟨x, hy.1⟩ + V x
    simp only [V, _root_.neg_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply]
    abel
  rw [heq]
  exact hA.add_of_isRelativelyBounded hV_sym (V.isRelativelyBounded_toPMap le_top) zero_lt_one

/-- Symmetry and self-adjointness of the Birman--Schwinger operator `Q = S A⁻¹ S`. -/
theorem isSelfAdjoint_birmanSchwingerOp [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {Ainv S : H →L[ℝ] H}
    (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hS : IsSelfAdjoint S) :
    IsSelfAdjoint (birmanSchwingerOp Ainv S) := by
  have hAinv_sa := isSelfAdjoint_of_left_right_inv hA.isFormalAdjoint hAinv_mem hAinv_right
  have hS_sym : ∀ u v : H, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ := fun u v ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS) u v
  have hAinv_sym : ∀ u v : H, ⟪Ainv u, v⟫_ℝ = ⟪u, Ainv v⟫_ℝ := fun u v ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hAinv_sa) u v
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪S (Ainv (S u)), v⟫_ℝ = ⟪u, S (Ainv (S v))⟫_ℝ
  rw [hS_sym (Ainv (S u)) v, hAinv_sym (S u) (S v), ← hS_sym u (Ainv (S v))]

/-- Quadratic-form nonnegativity of `birmanSchwingerOp Ainv S` when `A` is nonnegative and `S` is
self-adjoint. -/
theorem inner_birmanSchwingerOp_nonneg [CompleteSpace H] {A : H →ₗ.[ℝ] H}
    (hA_nonneg : ∀ x : A.domain, 0 ≤ ⟪(x : H), A x⟫_ℝ) {Ainv S : H →L[ℝ] H}
    (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hS : IsSelfAdjoint S) (y : H) :
    0 ≤ ⟪y, birmanSchwingerOp Ainv S y⟫_ℝ := by
  have hS_sym : ∀ u v : H, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ := fun u v ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hS) u v
  change 0 ≤ ⟪y, S (Ainv (S y))⟫_ℝ
  rw [← hS_sym y (Ainv (S y))]
  exact inner_nonneg_of_left_right_inv hA_nonneg hAinv_mem hAinv_right (S y)

/-- Compactness of `birmanSchwingerOp Ainv S = (S ∘ Ainv) ∘ S` when `S.comp Ainv` is compact. -/
theorem isCompactOperator_birmanSchwingerOp {Ainv S : H →L[ℝ] H}
    (hcomp : IsCompactOperator (S.comp Ainv)) :
    IsCompactOperator (birmanSchwingerOp Ainv S) := by
  have heq : birmanSchwingerOp Ainv S = (S.comp Ainv).comp S := by ext x; rfl
  rw [heq]
  exact hcomp.comp_clm S

/-! ### Complexification helpers and shifted resolvents -/

/-- Complexification of a compact bounded real operator on `H` is compact on the `L²`
complexification `WithLp 2 (Complexification H)`. -/
lemma isCompactOperator_complexifyL2 {K : H →L[ℝ] H} (hK : IsCompactOperator K) :
    IsCompactOperator K.complexifyL2 := by
  let e := (complexificationEquivProd H).toContinuousLinearEquiv
  let q := prodContinuousLinearEquiv (p := 2) (𝕜 := ℝ) (α := H) (β := H)
  let p₁ : WithLp 2 (H × H) →L[ℝ] H := ContinuousLinearMap.fst ℝ H H ∘L q.toContinuousLinearMap
  let p₂ : WithLp 2 (H × H) →L[ℝ] H := ContinuousLinearMap.snd ℝ H H ∘L q.toContinuousLinearMap
  let i₁ : H →L[ℝ] WithLp 2 (H × H) :=
    q.symm.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℝ H H
  let i₂ : H →L[ℝ] WithLp 2 (H × H) :=
    q.symm.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℝ H H
  let T : WithLp 2 (Complexification H) →L[ℝ] WithLp 2 (Complexification H) :=
    e.symm.toContinuousLinearMap ∘L (i₁ ∘L K ∘L p₁ + i₂ ∘L K ∘L p₂) ∘L e.toContinuousLinearMap
  have hT_eq : (K.complexifyL2 : WithLp 2 (Complexification H) → WithLp 2 (Complexification H)) =
      T := by
    funext z
    apply ofLp_injective 2
    ext <;> simp [T, e, q, p₁, p₂, i₁, i₂]
  rw [hT_eq]
  have h1 : IsCompactOperator (i₁ ∘L K ∘L p₁) := (hK.comp_clm p₁).clm_comp i₁
  have h2 : IsCompactOperator (i₂ ∘L K ∘L p₂) := (hK.comp_clm p₂).clm_comp i₂
  exact ((h1.add h2).comp_clm e.toContinuousLinearMap).clm_comp e.symm.toContinuousLinearMap

private lemma toLp_ofReal_linearMap :
    ∃ φ : H →ₗ[ℝ] WithLp 2 (Complexification H),
      ∀ x : H, φ x = toLp 2 (Complexification.ofReal x) :=
  ⟨{ toFun := fun x ↦ toLp 2 (Complexification.ofReal x)
     map_add' := fun x y ↦ by apply ofLp_injective 2; ext <;> simp
     map_smul' := fun r x ↦ by apply ofLp_injective 2; ext <;> simp }, fun _ ↦ rfl⟩

/-- `WithLp 2 (Complexification H)` is finite-dimensional over `ℂ` if and only if `H` is
finite-dimensional over `ℝ`. -/
lemma finiteDimensional_complexifyL2_iff :
    FiniteDimensional ℂ (WithLp 2 (Complexification H)) ↔ FiniteDimensional ℝ H := by
  constructor
  · intro hfd
    have h1 : FiniteDimensional ℝ (WithLp 2 (Complexification H)) :=
      FiniteDimensional.trans ℝ ℂ (WithLp 2 (Complexification H))
    let projRe : WithLp 2 (Complexification H) →ₗ[ℝ] H :=
      { toFun := fun z ↦ z.ofLp.re
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ by simp }
    refine LinearMap.finiteDimensional_of_surjective projRe (LinearMap.range_eq_top.mpr fun x ↦ ?_)
    refine ⟨toLp 2 (Complexification.ofReal x), ?_⟩
    change (toLp 2 (Complexification.ofReal x)).ofLp.re = x
    simp
  · intro hfd
    obtain ⟨φ, hφ⟩ := toLp_ofReal_linearMap (H := H)
    let b := Module.finBasis ℝ H
    let c : Fin (Module.finrank ℝ H) → WithLp 2 (Complexification H) := fun i ↦ φ (b i)
    have hspan_real (x : H) : φ x ∈ Submodule.span ℂ (Set.range c) := by
      have hx : φ x = ∑ i, b.repr x i • c i := by
        conv_lhs => rw [← b.sum_repr x, _root_.map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ φ.map_smul _ _
      rw [hx]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [← Complex.coe_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have htop : Submodule.span ℂ (Set.range c) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz_eq : z = φ z.ofLp.re + Complex.I • φ z.ofLp.im := by
        rw [hφ, hφ]; apply ofLp_injective 2; ext <;> simp
      rw [hz_eq]
      exact Submodule.add_mem _ (hspan_real z.ofLp.re)
        (Submodule.smul_mem _ _ (hspan_real z.ofLp.im))
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range c)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range c)
    exact Module.Finite.equiv ((LinearEquiv.ofEq _ _ htop).trans
      (Submodule.topEquiv (R := ℂ) (M := WithLp 2 (Complexification H))))

end Basic

/-! ### Shifted resolvents and essential spectrum of unbounded operators -/

section ResolventAndEssentialSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `δ * ‖x‖ ^ 2 ≤ c * ‖x‖ ^ 2 + ⟪x, P x⟫_ℝ` on `P.domain` (`0 < δ`) for self-adjoint `P`,
then `-c ∈ P.continuousResolventSet`, `-P.resolvent (-c)` is self-adjoint and nonnegative, and
`‖-P.resolvent (-c)‖ ≤ δ⁻¹`. -/
lemma mem_resolventSet_neg_of_shifted_gap {P : H →ₗ.[ℝ] H} (hP : IsSelfAdjoint P)
    {c δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ x : P.domain, δ * ‖(x : H)‖ ^ 2 ≤ c * ‖(x : H)‖ ^ 2 + ⟪(x : H), P x⟫_ℝ) :
    -c ∈ P.continuousResolventSet ∧ IsSelfAdjoint (-P.resolvent (-c)) ∧
      (∀ y : H, 0 ≤ ⟪y, (-P.resolvent (-c)) y⟫_ℝ) ∧ ‖-P.resolvent (-c)‖ ≤ δ⁻¹ := by
  have hnorm : ∀ x : P.domain, δ * ‖(x : H)‖ ≤ ‖(-c) • (x : H) - P x‖ := fun x ↦ by
    by_cases hx : (x : H) = 0
    · rw [hx, norm_zero, mul_zero]; exact norm_nonneg _
    · have hpos : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx
      have hinner : ⟪(x : H), -( (-c) • (x : H) - P x)⟫_ℝ =
          c * ‖(x : H)‖ ^ 2 + ⟪(x : H), P x⟫_ℝ := by
        rw [neg_sub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      have hcs : c * ‖(x : H)‖ ^ 2 + ⟪(x : H), P x⟫_ℝ ≤
          ‖(x : H)‖ * ‖(-c) • (x : H) - P x‖ := by
        rw [← hinner]
        exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
      nlinarith [hgap x, hcs]
  have hmem : -c ∈ P.continuousResolventSet := hP.mem_continuousResolventSet_of_norm_le hδ hnorm
  have hsa : IsSelfAdjoint (-P.resolvent (-c)) :=
    (hP.isSelfAdjoint_resolvent hmem rfl).neg
  have hpos : ∀ y : H, 0 ≤ ⟪y, (-P.resolvent (-c)) y⟫_ℝ := fun y ↦ by
    let u : P.domain := ⟨P.resolvent (-c) y, resolvent_mem_domain hmem y⟩
    have hy : (-c) • (u : H) - P u = y := smul_sub_apply_resolvent hmem y
    have hgu := hgap u
    have heq : ⟪y, (-P.resolvent (-c)) y⟫_ℝ = c * ‖(u : H)‖ ^ 2 + ⟪(u : H), P u⟫_ℝ := by
      change ⟪y, -(u : H)⟫_ℝ = c * ‖(u : H)‖ ^ 2 + ⟪(u : H), P u⟫_ℝ
      rw [← hy, inner_neg_right, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_comm (P u) (u : H)]
      ring
    rw [heq]
    exact (mul_nonneg hδ.le (sq_nonneg _)).trans hgu
  have hop : ‖-P.resolvent (-c)‖ ≤ δ⁻¹ := by
    rw [norm_neg]
    exact hP.norm_resolvent_le_of_norm_le hδ hnorm
  exact ⟨hmem, hsa, hpos, hop⟩

omit [CompleteSpace H] in
/-- At `0`, a strictly positive self-adjoint operator `A` with bounded inverse `Ainv` satisfies
`-A.resolvent 0 = Ainv`. -/
lemma neg_resolvent_zero_eq_inv {A : H →ₗ.[ℝ] H} {Ainv : H →L[ℝ] H}
    (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H)) :
    0 ∈ A.continuousResolventSet ∧ -A.resolvent 0 = Ainv := by
  have hres : IsResolventAt A 0 (-Ainv) :=
    { mem_domain := fun y ↦ by simpa only [_root_.neg_apply] using A.domain.neg_mem (hAinv_mem y)
      smul_sub_apply := fun y ↦ by
        have hsub : (⟨(-Ainv) y, A.domain.neg_mem (hAinv_mem y)⟩ : A.domain) =
            -⟨Ainv y, hAinv_mem y⟩ := rfl
        rw [zero_smul, zero_sub, hsub, A.map_neg, hAinv_right y, neg_neg]
      apply_smul_sub := fun x ↦ by
        rw [zero_smul, zero_sub, _root_.neg_apply, ContinuousLinearMap.map_neg, neg_neg,
          hAinv_left x] }
  exact ⟨hres.mem_continuousResolventSet, by rw [resolvent_eq_of_isResolventAt hres, neg_neg]⟩

omit [CompleteSpace H] in
/-- Independence of resolvent shift for Fredholmness of `((λ + c)⁻¹ • 1 - (-P.resolvent (-c)))_ℂ`.
-/
private lemma mem_realEssentialSpectrum_neg_resolvent_iff {P : H →ₗ.[ℝ] H} {c d lam : ℝ}
    (hc : -c ∈ P.continuousResolventSet) (hd : -d ∈ P.continuousResolventSet)
    (hlc : lam + c ≠ 0) (hld : lam + d ≠ 0) :
    (lam + c)⁻¹ ∈ ContinuousLinearMap.realEssentialSpectrum ((-P.resolvent (-c)).complexifyL2) ↔
      (lam + d)⁻¹ ∈ ContinuousLinearMap.realEssentialSpectrum ((-P.resolvent (-d)).complexifyL2) :=
  by
  let Wc : H →L[ℝ] H := -P.resolvent (-c)
  let Wd : H →L[ℝ] H := -P.resolvent (-d)
  have hsub (y : H) : Wc y - Wd y = (d - c) • Wc (Wd y) := by
    have h := resolvent_sub_resolvent_apply hc hd y
    dsimp only [Wc, Wd]
    simp only [_root_.neg_apply, ContinuousLinearMap.map_neg, neg_neg]
    calc -P.resolvent (-c) y - -P.resolvent (-d) y
        = -(P.resolvent (-c) y - P.resolvent (-d) y) := by abel
      _ = -((-d - -c) • P.resolvent (-c) (P.resolvent (-d) y)) := by rw [h]
      _ = (d - c) • P.resolvent (-c) (P.resolvent (-d) y) := by
        rw [← _root_.neg_smul]; congr 1; ring
  have hsub' (y : H) : Wd y - Wc y = (c - d) • Wd (Wc y) := by
    have h := resolvent_sub_resolvent_apply hd hc y
    dsimp only [Wc, Wd]
    simp only [_root_.neg_apply, ContinuousLinearMap.map_neg, neg_neg]
    calc -P.resolvent (-d) y - -P.resolvent (-c) y
        = -(P.resolvent (-d) y - P.resolvent (-c) y) := by abel
      _ = -((-c - -d) • P.resolvent (-d) (P.resolvent (-c) y)) := by rw [h]
      _ = (c - d) • P.resolvent (-d) (P.resolvent (-c) y) := by
        rw [← _root_.neg_smul]; congr 1; ring
  let U_R : H →L[ℝ] H := ContinuousLinearMap.id ℝ H + (c - d) • Wd
  let V_R : H →L[ℝ] H := ContinuousLinearMap.id ℝ H + (d - c) • Wc
  have hUV : U_R.comp V_R = ContinuousLinearMap.id ℝ H := by
    ext y
    simp only [U_R, V_R, ContinuousLinearMap.comp_apply, _root_.add_apply,
      ContinuousLinearMap.id_apply, _root_.smul_apply, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_smul]
    have hcomm := congrArg (fun T : H →L[ℝ] H ↦ T y) (resolvent_comm hd hc)
    have hWcWd : Wd (Wc y) = Wc (Wd y) := by
      dsimp only [Wc, Wd]
      simp only [_root_.neg_apply, ContinuousLinearMap.map_neg, neg_neg]
      exact hcomm
    rw [hWcWd, smul_add, ← hsub y]
    module
  have hVU : V_R.comp U_R = ContinuousLinearMap.id ℝ H := by
    ext y
    simp only [U_R, V_R, ContinuousLinearMap.comp_apply, _root_.add_apply,
      ContinuousLinearMap.id_apply, _root_.smul_apply, ContinuousLinearMap.map_add,
      ContinuousLinearMap.map_smul]
    have hcomm := congrArg (fun T : H →L[ℝ] H ↦ T y) (resolvent_comm hc hd)
    have hWcWd : Wc (Wd y) = Wd (Wc y) := by
      dsimp only [Wc, Wd]
      simp only [_root_.neg_apply, ContinuousLinearMap.map_neg, neg_neg]
      exact hcomm
    rw [hWcWd, smul_add, ← hsub' y]
    module
  have hVU_C : V_R.complexifyL2.comp U_R.complexifyL2 = ContinuousLinearMap.id ℂ _ := by
    rw [← ContinuousLinearMap.complexifyL2_comp, hVU, ContinuousLinearMap.complexifyL2_id]
  have hUV_C : U_R.complexifyL2.comp V_R.complexifyL2 = ContinuousLinearMap.id ℂ _ := by
    rw [← ContinuousLinearMap.complexifyL2_comp, hUV, ContinuousLinearMap.complexifyL2_id]
  let eC : WithLp 2 (Complexification H) ≃L[ℂ] WithLp 2 (Complexification H) :=
    ContinuousLinearEquiv.ofContinuousLinearMap U_R.complexifyL2 V_R.complexifyL2 hUV_C hVU_C
  have hfac_R : (Wc - (lam + c)⁻¹ • ContinuousLinearMap.id ℝ H).comp U_R =
      ((lam + c)⁻¹ * (lam + d)) • (Wd - (lam + d)⁻¹ • ContinuousLinearMap.id ℝ H) := by
    ext y
    simp only [U_R, ContinuousLinearMap.comp_apply, _root_.sub_apply,
      _root_.add_apply, ContinuousLinearMap.id_apply, _root_.smul_apply,
      ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
    have hWcWd : Wc y + (c - d) • Wc (Wd y) = Wd y := by
      have hs := hsub y
      have hcd : (c - d) • Wc (Wd y) = -((d - c) • Wc (Wd y)) := by
        rw [← _root_.neg_smul]; congr 1; ring
      rw [hcd, ← hs]; abel
    have hscal : 1 - (lam + c)⁻¹ * (c - d) = (lam + c)⁻¹ * (lam + d) := by
      field_simp [hlc]; ring
    have hscal2 : -((lam + c)⁻¹ : ℝ) = ((lam + c)⁻¹ * (lam + d)) * (-(lam + d)⁻¹) := by
      field_simp [hlc, hld]
    calc Wc y + (c - d) • Wc (Wd y) - (lam + c)⁻¹ • (y + (c - d) • Wd y)
        = Wd y - (lam + c)⁻¹ • y - ((lam + c)⁻¹ * (c - d)) • Wd y := by
          rw [hWcWd, smul_add, smul_smul]; abel
      _ = (1 - (lam + c)⁻¹ * (c - d)) • Wd y + (-(lam + c)⁻¹) • y := by module
      _ = ((lam + c)⁻¹ * (lam + d)) • Wd y +
            (((lam + c)⁻¹ * (lam + d)) * (-(lam + d)⁻¹)) • y := by
          rw [hscal, hscal2]
      _ = ((lam + c)⁻¹ * (lam + d)) • (Wd y - (lam + d)⁻¹ • y) := by
          module
  have hfac_C : (Wc.complexifyL2 - (((lam + c)⁻¹ : ℝ) : ℂ) • 1).comp
      (eC : WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H)) =
      (((lam + c)⁻¹ * (lam + d) : ℝ) : ℂ) •
        (Wd.complexifyL2 - (((lam + d)⁻¹ : ℝ) : ℂ) • 1) := by
    have h1 := congrArg ContinuousLinearMap.complexifyL2 hfac_R
    rw [ContinuousLinearMap.complexifyL2_comp, ContinuousLinearMap.complexifyL2_smul] at h1
    have hsub_c (W : H →L[ℝ] H) (r : ℝ) :
        (W - r • ContinuousLinearMap.id ℝ H).complexifyL2 = W.complexifyL2 - (r : ℂ) • 1 := by
      ext1 z; apply ofLp_injective 2; ext <;> simp
    rw [hsub_c, hsub_c] at h1
    change (Wc.complexifyL2 - (((lam + c)⁻¹ : ℝ) : ℂ) • 1).comp U_R.complexifyL2 = _
    rw [h1]
    exact (Complex.coe_smul ((lam + c)⁻¹ * (lam + d))
      (Wd.complexifyL2 - (((lam + d)⁻¹ : ℝ) : ℂ) • 1)).symm
  have hne : (((lam + c)⁻¹ * (lam + d) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero (inv_ne_zero hlc) hld)
  simp only [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
    ContinuousLinearMap.mem_essentialSpectrum_iff, not_iff_not]
  change (Wc.complexifyL2 - (((lam + c)⁻¹ : ℝ) : ℂ) • 1).IsFredholm ↔
    (Wd.complexifyL2 - (((lam + d)⁻¹ : ℝ) : ℂ) • 1).IsFredholm
  refine ⟨fun hFc ↦ ?_, fun hFd ↦ ?_⟩
  · have hcomp := hFc.comp_equiv eC
    rw [hfac_C] at hcomp
    have hinv := hcomp.smul (inv_ne_zero hne)
    rwa [← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hne, one_smul] at hinv
  · have hsmul := hFd.smul hne
    rw [← hfac_C] at hsmul
    have hcomp := hsmul.comp_equiv eC.symm
    have hid : ((Wc.complexifyL2 - (((lam + c)⁻¹ : ℝ) : ℂ) • 1).comp
        (eC : WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H))).comp
        (eC.symm : WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H)) =
        Wc.complexifyL2 - (((lam + c)⁻¹ : ℝ) : ℂ) • 1 := by
      ext z; simp
    rwa [hid] at hcomp

/-- **Shifted-resolvent compactness identity**: if `S.comp Ainv` is compact and `0 < γ`, then for
any shift `c` with `γ⁻¹ * ‖S.comp S‖ - ε < c`, `-c` belongs to the resolvent set of both `A` and
`birmanSchwingerPencil A S γ`, and `(-L_γ.resolvent (-c)) - (-A.resolvent (-c))` is compact. -/
theorem isCompactOperator_sub_neg_resolvent_pencil {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv)) {γ c : ℝ} (hγ : 0 < γ)
    (hc : γ⁻¹ * ‖S.comp S‖ - ε < c) :
    -c ∈ A.continuousResolventSet ∧ -c ∈ (birmanSchwingerPencil A S γ).continuousResolventSet ∧
      IsCompactOperator ((- (birmanSchwingerPencil A S γ).resolvent (-c)) - (-A.resolvent (-c))) :=
  by
  have hδA : 0 < ε + c := by
    have : 0 ≤ γ⁻¹ * ‖S.comp S‖ := mul_nonneg (inv_nonneg.mpr hγ.le) (norm_nonneg _)
    linarith
  have hδL : 0 < ε + c - γ⁻¹ * ‖S.comp S‖ := by linarith
  have hgapA : ∀ x : A.domain, (ε + c) * ‖(x : H)‖ ^ 2 ≤ c * ‖(x : H)‖ ^ 2 + ⟪(x : H), A x⟫_ℝ :=
    fun x ↦ by linarith [hA_gap x]
  have hgapL : ∀ x : (birmanSchwingerPencil A S γ).domain,
      (ε + c - γ⁻¹ * ‖S.comp S‖) * ‖(x : H)‖ ^ 2 ≤
        c * ‖(x : H)‖ ^ 2 + ⟪(x : H), birmanSchwingerPencil A S γ x⟫_ℝ := fun x ↦ by
    let xA : A.domain := ⟨x, x.property⟩
    have hSS : ⟪(x : H), S (S x)⟫_ℝ ≤ ‖S.comp S‖ * ‖(x : H)‖ ^ 2 :=
      (real_inner_le_norm (x : H) ((S.comp S) x)).trans (by
        calc ‖(x : H)‖ * ‖(S.comp S) x‖ ≤ ‖(x : H)‖ * (‖S.comp S‖ * ‖(x : H)‖) := by
              gcongr; exact (S.comp S).le_opNorm x
          _ = ‖S.comp S‖ * ‖(x : H)‖ ^ 2 := by ring)
    rw [birmanSchwingerPencil_apply, inner_sub_right, real_inner_smul_right]
    have hgA : ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A xA⟫_ℝ := hA_gap xA
    have hmul : γ⁻¹ * ⟪(x : H), S (S x)⟫_ℝ ≤ γ⁻¹ * (‖S.comp S‖ * ‖(x : H)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hSS (inv_nonneg.mpr hγ.le)
    change _ ≤ c * ‖(x : H)‖ ^ 2 + (⟪(x : H), A xA⟫_ℝ - γ⁻¹ * ⟪(x : H), S (S x)⟫_ℝ)
    linarith
  have hresA := (mem_resolventSet_neg_of_shifted_gap hA hδA hgapA).1
  have hresL := (mem_resolventSet_neg_of_shifted_gap
    (isSelfAdjoint_birmanSchwingerPencil hA hS γ) hδL hgapL).1
  let W_inf : H →L[ℝ] H := -A.resolvent (-c)
  let W_gam : H →L[ℝ] H := -(birmanSchwingerPencil A S γ).resolvent (-c)
  have hdiff_eq : W_gam - W_inf =
      γ⁻¹ • (W_gam.comp S).comp ((S.comp Ainv).comp (ContinuousLinearMap.id ℝ H - c • W_inf)) := by
    ext y
    let uA : A.domain := ⟨W_inf y, A.domain.neg_mem (resolvent_mem_domain hresA y)⟩
    have huA_eq : A uA = y - c • W_inf y := by
      have h1 := smul_sub_apply_resolvent hresA y
      have hsub : (⟨A.resolvent (-c) y, resolvent_mem_domain hresA y⟩ : A.domain) = -uA := by
        ext; simp [uA, W_inf]
      rw [hsub, A.map_neg, sub_neg_eq_add] at h1
      calc A uA = y - (-c) • A.resolvent (-c) y := eq_sub_of_add_eq' h1
        _ = y - c • W_inf y := by simp [W_inf, _root_.neg_smul]
    have hSW : S (W_inf y) = S (Ainv (y - c • W_inf y)) := by
      have h := hAinv_left uA
      change Ainv (A uA) = W_inf y at h
      rw [huA_eq] at h
      rw [h]
    let uL : (birmanSchwingerPencil A S γ).domain := ⟨W_inf y, uA.property⟩
    have hLu : (-c) • (uL : H) - birmanSchwingerPencil A S γ uL =
        -(y - γ⁻¹ • S (S (W_inf y))) := by
      rw [birmanSchwingerPencil_apply]
      change (-c) • W_inf y - (A uA - γ⁻¹ • S (S (W_inf y))) = -(y - γ⁻¹ • S (S (W_inf y)))
      rw [huA_eq, _root_.neg_smul]; abel
    have hleft := resolvent_smul_sub_apply hresL uL
    rw [hLu, ContinuousLinearMap.map_neg] at hleft
    have hWgam : W_gam (y - γ⁻¹ • S (S (W_inf y))) = W_inf y := by
      dsimp only [W_gam]; rwa [_root_.neg_apply]
    rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_smul] at hWgam
    simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply]
    rw [← hSW]
    calc W_gam y - W_inf y = W_gam y - (W_gam y - γ⁻¹ • W_gam (S (S (W_inf y)))) := by rw [hWgam]
      _ = γ⁻¹ • W_gam (S (S (W_inf y))) := by abel
  refine ⟨hresA, hresL, ?_⟩
  change IsCompactOperator (W_gam - W_inf)
  rw [hdiff_eq]
  exact ((hcomp.comp_clm (ContinuousLinearMap.id ℝ H - c • W_inf)).clm_comp
    (W_gam.comp S)).smul γ⁻¹

/-- The **essential spectrum** of a partial linear operator `P : H →ₗ.[ℝ] H`, defined via the
shifted-resolvent correspondence `λ ↔ (λ + c)⁻¹` on the `L²` complexification: `λ ∈ ℝ` belongs to
`pencilEssentialSpectrum P` if at some real resolvent point `-c ∈ P.continuousResolventSet` with
`λ + c ≠ 0`, `(λ + c)⁻¹` belongs to `realEssentialSpectrum ((-P.resolvent (-c)).complexifyL2)`. -/
def pencilEssentialSpectrum (P : H →ₗ.[ℝ] H) : Set ℝ :=
  {lam : ℝ | ∃ c : ℝ, -c ∈ P.continuousResolventSet ∧ lam + c ≠ 0 ∧
    (lam + c)⁻¹ ∈ ContinuousLinearMap.realEssentialSpectrum ((-P.resolvent (-c)).complexifyL2)}

omit [CompleteSpace H] in
/-- Definitional unfolding of `LinearPMap.pencilEssentialSpectrum`. -/
theorem pencilEssentialSpectrum_def (P : H →ₗ.[ℝ] H) :
    pencilEssentialSpectrum P = {lam : ℝ | ∃ c : ℝ, -c ∈ P.continuousResolventSet ∧ lam + c ≠ 0 ∧
      (lam + c)⁻¹ ∈
        ContinuousLinearMap.realEssentialSpectrum ((-P.resolvent (-c)).complexifyL2)} := (rfl)

omit [CompleteSpace H] in
/-- Shift-independent characterization of membership in `pencilEssentialSpectrum P` at any real
resolvent point `-c ∈ P.continuousResolventSet` with `lam + c ≠ 0`. -/
theorem mem_pencilEssentialSpectrum_iff_of_mem_resolventSet {P : H →ₗ.[ℝ] H} {c lam : ℝ}
    (hc : -c ∈ P.continuousResolventSet) (hlc : lam + c ≠ 0) :
    lam ∈ pencilEssentialSpectrum P ↔
      (lam + c)⁻¹ ∈ ContinuousLinearMap.realEssentialSpectrum ((-P.resolvent (-c)).complexifyL2) :=
  ⟨fun ⟨_, hd, hld, hmem⟩ ↦ (mem_realEssentialSpectrum_neg_resolvent_iff hd hc hld hlc).mp hmem,
    fun hmem ↦ ⟨c, hc, hlc, hmem⟩⟩

/-- The **bottom of the essential spectrum**
`pencilEssentialInf P := sInf (pencilEssentialSpectrum P)` of `P : H →ₗ.[ℝ] H`. -/
def pencilEssentialInf (P : H →ₗ.[ℝ] H) : ℝ :=
  sInf (pencilEssentialSpectrum P)

omit [CompleteSpace H] in
/-- Definitional unfolding of `LinearPMap.pencilEssentialInf`. -/
theorem pencilEssentialInf_def (P : H →ₗ.[ℝ] H) :
    pencilEssentialInf P = sInf (pencilEssentialSpectrum P) := (rfl)

/-- **Weyl essential-spectrum invariance** for `birmanSchwingerPencil`: if `S.comp Ainv` is compact
and `0 < γ`, then `pencilEssentialSpectrum (birmanSchwingerPencil A S γ) =
pencilEssentialSpectrum A`. -/
theorem pencilEssentialSpectrum_birmanSchwingerPencil {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv)) {γ : ℝ} (hγ : 0 < γ) :
    pencilEssentialSpectrum (birmanSchwingerPencil A S γ) = pencilEssentialSpectrum A := by
  ext lam
  let c : ℝ := max (γ⁻¹ * ‖S.comp S‖ - ε + 1) (|lam| + 1)
  have hc_bound : γ⁻¹ * ‖S.comp S‖ - ε < c := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlc : lam + c ≠ 0 := by
    have : |lam| + 1 ≤ c := le_max_right _ _
    have : -c < lam := by linarith [neg_abs_le lam]
    linarith
  obtain ⟨hresA, hresL, hK⟩ :=
    isCompactOperator_sub_neg_resolvent_pencil hA hA_gap hAinv_left hS hcomp hγ hc_bound
  rw [mem_pencilEssentialSpectrum_iff_of_mem_resolventSet hresL hlc,
    mem_pencilEssentialSpectrum_iff_of_mem_resolventSet hresA hlc]
  let W_A := (-A.resolvent (-c)).complexifyL2
  let K_C := ((- (birmanSchwingerPencil A S γ).resolvent (-c)) - (-A.resolvent (-c))).complexifyL2
  have hsum : (- (birmanSchwingerPencil A S γ).resolvent (-c)).complexifyL2 = W_A + K_C := by
    dsimp only [W_A, K_C]
    rw [← ContinuousLinearMap.complexifyL2_add]
    congr 1; abel
  rw [hsum, ContinuousLinearMap.realEssentialSpectrum_add_of_isCompactOperator W_A
    (isCompactOperator_complexifyL2 hK)]

/-- **Invariance of `pencilEssentialInf`** for `birmanSchwingerPencil` (`0 < γ`). -/
theorem pencilEssentialInf_birmanSchwingerPencil {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv S : H →L[ℝ] H} (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H))
    (hS : IsSelfAdjoint S) (hcomp : IsCompactOperator (S.comp Ainv)) {γ : ℝ} (hγ : 0 < γ) :
    pencilEssentialInf (birmanSchwingerPencil A S γ) = pencilEssentialInf A := by
  rw [pencilEssentialInf_def, pencilEssentialInf_def,
    pencilEssentialSpectrum_birmanSchwingerPencil hA hA_gap hAinv_left hS hcomp hγ]

/-- Every element of `pencilEssentialSpectrum A` is bounded below by the spectral gap `ε`. -/
theorem le_of_mem_pencilEssentialSpectrum_of_gap {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {lam : ℝ} (hlam : lam ∈ pencilEssentialSpectrum A) :
    ε ≤ lam := by
  let c : ℝ := |lam| + 1
  have hδ : 0 < ε + c := by dsimp [c]; positivity
  have hgap : ∀ x : A.domain, (ε + c) * ‖(x : H)‖ ^ 2 ≤ c * ‖(x : H)‖ ^ 2 + ⟪(x : H), A x⟫_ℝ :=
    fun x ↦ by linarith [hA_gap x]
  obtain ⟨hres, hsa, _, hop⟩ := mem_resolventSet_neg_of_shifted_gap hA hδ hgap
  have hlc_pos : 0 < lam + c := by dsimp [c]; linarith [neg_abs_le lam]
  have hmem := (mem_pencilEssentialSpectrum_iff_of_mem_resolventSet hres hlc_pos.ne').mp hlam
  have hreal : (lam + c)⁻¹ ∈ ContinuousLinearMap.realSpectrum ((-A.resolvent (-c)).complexifyL2) :=
    ContinuousLinearMap.realEssentialSpectrum_subset_realSpectrum _ hmem
  have hnt : Nontrivial (WithLp 2 (Complexification H)) := by
    by_contra hsub
    have : Subsingleton (WithLp 2 (Complexification H)) := not_nontrivial_iff_subsingleton.mp hsub
    have : FiniteDimensional ℂ (WithLp 2 (Complexification H)) := inferInstance
    rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
      ContinuousLinearMap.essentialSpectrum_eq_empty_of_finiteDimensional] at hmem
    exact hmem
  have hsa_C : IsSelfAdjoint ((-A.resolvent (-c)).complexifyL2) :=
    ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.mpr hsa
  have hneg_sa : IsSelfAdjoint (-((-A.resolvent (-c)).complexifyL2)) := hsa_C.neg
  let r : ℝ := (lam + c)⁻¹
  have hneg_mem : -r ∈
      ContinuousLinearMap.realSpectrum (-((-A.resolvent (-c)).complexifyL2)) := by
    rw [ContinuousLinearMap.mem_realSpectrum_iff, _root_.spectrum.mem_iff]
    rw [ContinuousLinearMap.mem_realSpectrum_iff, _root_.spectrum.mem_iff] at hreal
    intro hu
    apply hreal
    have heq : algebraMap ℂ _ (r : ℂ) - (-A.resolvent (-c)).complexifyL2 =
        -(algebraMap ℂ _ ((-r : ℝ) : ℂ) - (-((-A.resolvent (-c)).complexifyL2))) := by
      rw [Complex.ofReal_neg, RingHom.map_neg]; abel
    rw [heq]
    exact hu.neg
  have hle_ray := (ContinuousLinearMap.isLeast_realSpectrum_rayleighInf hneg_sa).2 hneg_mem
  have hray_lo : -‖(-A.resolvent (-c)).complexifyL2‖ ≤
      ContinuousLinearMap.rayleighInf (-((-A.resolvent (-c)).complexifyL2)) := by
    refine ContinuousLinearMap.le_rayleighInf_of_forall_re_inner_le _ fun z hz ↦ ?_
    have hcs : |(⟪(-((-A.resolvent (-c)).complexifyL2)) z, z⟫_ℂ).re| ≤
        ‖(-A.resolvent (-c)).complexifyL2‖ := by
      calc |(⟪(-((-A.resolvent (-c)).complexifyL2)) z, z⟫_ℂ).re|
          ≤ ‖⟪(-((-A.resolvent (-c)).complexifyL2)) z, z⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖(-((-A.resolvent (-c)).complexifyL2)) z‖ * ‖z‖ := norm_inner_le_norm _ _
        _ ≤ (‖(-A.resolvent (-c)).complexifyL2‖ * ‖z‖) * ‖z‖ := by
            rw [_root_.neg_apply, norm_neg]
            gcongr; exact ((-A.resolvent (-c)).complexifyL2).le_opNorm z
        _ = ‖(-A.resolvent (-c)).complexifyL2‖ := by rw [hz]; ring
    linarith [(abs_le.mp hcs).1]
  have hnorm_le : (lam + c)⁻¹ ≤ ‖-A.resolvent (-c)‖ := by
    rw [ContinuousLinearMap.norm_complexifyL2] at hray_lo
    dsimp [r] at hle_ray
    linarith
  have hinv_le : (lam + c)⁻¹ ≤ (ε + c)⁻¹ := hnorm_le.trans hop
  have hle : ε + c ≤ lam + c := (inv_le_inv₀ hlc_pos hδ).mp hinv_le
  linarith

/-- When `(pencilEssentialSpectrum A).Nonempty`, `ε ≤ pencilEssentialInf A`. -/
theorem le_pencilEssentialInf_of_gap {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A)
    {ε : ℝ} (hε : 0 < ε) (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    (hne : (pencilEssentialSpectrum A).Nonempty) :
    ε ≤ pencilEssentialInf A :=
  le_csInf hne fun _ hlam ↦ le_of_mem_pencilEssentialSpectrum_of_gap hA hε hA_gap hlam

/-- Characterization of `(pencilEssentialSpectrum A).Nonempty` via `0 < essentialSup Ainv_ℂ`, and
identification `pencilEssentialInf A = (essentialSup Ainv_ℂ)⁻¹`. -/
theorem pencilEssentialSpectrum_nonempty_iff_essentialSup_pos {A : H →ₗ.[ℝ] H}
    (hA : IsSelfAdjoint A) {ε : ℝ} (hε : 0 < ε)
    (hA_gap : ∀ x : A.domain, ε * ‖(x : H)‖ ^ 2 ≤ ⟪(x : H), A x⟫_ℝ)
    {Ainv : H →L[ℝ] H} (hAinv_mem : ∀ y : H, Ainv y ∈ A.domain)
    (hAinv_right : ∀ y : H, A ⟨Ainv y, hAinv_mem y⟩ = y)
    (hAinv_left : ∀ x : A.domain, Ainv (A x) = (x : H)) :
    ((pencilEssentialSpectrum A).Nonempty ↔
      0 < ContinuousLinearMap.essentialSup Ainv.complexifyL2) ∧
      (0 < ContinuousLinearMap.essentialSup Ainv.complexifyL2 →
        pencilEssentialInf A = (ContinuousLinearMap.essentialSup Ainv.complexifyL2)⁻¹) := by
  obtain ⟨hres0, hR0⟩ := neg_resolvent_zero_eq_inv hAinv_mem hAinv_right hAinv_left
  have hres0' : (-0 : ℝ) ∈ A.continuousResolventSet := by simpa using hres0
  have hR0' : (-A.resolvent (-0 : ℝ)).complexifyL2 = Ainv.complexifyL2 := by
    rw [neg_zero, hR0]
  have hAinv_sa : IsSelfAdjoint Ainv.complexifyL2 :=
    ContinuousLinearMap.isSelfAdjoint_complexifyL2_iff.mpr
      (isSelfAdjoint_of_left_right_inv hA.isFormalAdjoint hAinv_mem hAinv_right)
  have hempty_of_fd (hfd : FiniteDimensional ℂ (WithLp 2 (Complexification H))) :
      ContinuousLinearMap.realEssentialSpectrum Ainv.complexifyL2 = ∅ := by
    ext x
    rw [ContinuousLinearMap.mem_realEssentialSpectrum_iff,
      ContinuousLinearMap.essentialSpectrum_eq_empty_of_finiteDimensional]
    simp
  have hmem_iff (lam : ℝ) :
      lam ∈ pencilEssentialSpectrum A ↔
        0 < lam ∧ lam⁻¹ ∈ ContinuousLinearMap.realEssentialSpectrum Ainv.complexifyL2 := by
    refine ⟨fun hlam ↦ ?_, fun ⟨hpos, hmem⟩ ↦ ?_⟩
    · have hpos : 0 < lam :=
        hε.trans_le (le_of_mem_pencilEssentialSpectrum_of_gap hA hε hA_gap hlam)
      have hm := (mem_pencilEssentialSpectrum_iff_of_mem_resolventSet hres0'
        (by simpa using hpos.ne')).mp hlam
      rw [hR0', add_zero] at hm
      exact ⟨hpos, hm⟩
    · refine (mem_pencilEssentialSpectrum_iff_of_mem_resolventSet hres0'
        (by simpa using hpos.ne')).mpr ?_
      rwa [hR0', add_zero]
  have hiff : (pencilEssentialSpectrum A).Nonempty ↔
      0 < ContinuousLinearMap.essentialSup Ainv.complexifyL2 := by
    constructor
    · rintro ⟨lam, hlam⟩
      obtain ⟨hpos, hmem⟩ := (hmem_iff lam).mp hlam
      rw [ContinuousLinearMap.essentialSup_def]
      exact (inv_pos.mpr hpos).trans_le
        (le_csSup (ContinuousLinearMap.bddAbove_realEssentialSpectrum _) hmem)
    · intro hsup_pos
      by_cases hfd : FiniteDimensional ℂ (WithLp 2 (Complexification H))
      · rw [ContinuousLinearMap.essentialSup_def, hempty_of_fd hfd, Real.sSup_empty] at hsup_pos
        exact (lt_irrefl 0 hsup_pos).elim
      · have hgreatest :=
          ContinuousLinearMap.isGreatest_realEssentialSpectrum_essentialSup hfd hAinv_sa
        refine ⟨(ContinuousLinearMap.essentialSup Ainv.complexifyL2)⁻¹, (hmem_iff _).mpr
          ⟨inv_pos.mpr hsup_pos, by simpa using hgreatest.1⟩⟩
  refine ⟨hiff, fun hsup_pos ↦ ?_⟩
  have hfd : ¬ FiniteDimensional ℂ (WithLp 2 (Complexification H)) := fun h ↦ by
    rw [ContinuousLinearMap.essentialSup_def, hempty_of_fd h, Real.sSup_empty] at hsup_pos
    exact lt_irrefl 0 hsup_pos
  have hgreatest := ContinuousLinearMap.isGreatest_realEssentialSpectrum_essentialSup hfd hAinv_sa
  let s := ContinuousLinearMap.essentialSup Ainv.complexifyL2
  have hs_mem : s⁻¹ ∈ pencilEssentialSpectrum A :=
    (hmem_iff s⁻¹).mpr ⟨inv_pos.mpr hsup_pos, by simpa [s] using hgreatest.1⟩
  have hbd : BddBelow (pencilEssentialSpectrum A) :=
    ⟨ε, fun _ hlam ↦ le_of_mem_pencilEssentialSpectrum_of_gap hA hε hA_gap hlam⟩
  refine le_antisymm (csInf_le hbd hs_mem) (le_csInf ⟨s⁻¹, hs_mem⟩ fun lam hlam ↦ ?_)
  obtain ⟨hpos, hmem⟩ := (hmem_iff lam).mp hlam
  exact (inv_le_comm₀ hsup_pos hpos).mpr (hgreatest.2 hmem)

end ResolventAndEssentialSpectrum

end LinearPMap
