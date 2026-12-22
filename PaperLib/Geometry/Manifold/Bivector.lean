module

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import TauCeti.Geometry.Manifold.VectorField.Derivation

import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting

/-!
# Alternating Biderivations, Differential Locality, Local Coframes, and Smooth Bivector Anchors

On a commutative `R`-algebra `A`, an alternating `R`-biderivation `Λ : A →ₗ[R] A →ₗ[R] A`
(`LinearMap.IsAlternatingBiderivation`) captures the algebraic structure of a bivector field
independently of the Jacobi identity. On a Hausdorff boundaryless `C^∞` real manifold `M` modeled
on a finite-dimensional real normed space `E`, every alternating `ℝ`-biderivation on `C^∞⟮I, M; ℝ⟯`
is automatically differentially local and induces a smooth skew-adjoint sharp bundle map
`π♯ : T^* M → T M` and a pointwise continuous bilinear bivector `π_x : T^*_x M × T^*_x M → ℝ`:

1. **Algebraic alternating biderivations, Schouten–Jacobiator, and wedge products**:
   `LinearMap.IsAlternatingBiderivation`, `IsAlternatingBiderivation.rightDerivation`,
   `IsAlternatingBiderivation.schoutenJacobiator` (bundled as an `R`-derivation in its third slot),
   `LinearMap.wedgeBiderivation`, `LinearMap.isPoissonBracket_wedgeBiderivation`, and
   `[Nontrivial A]` positive/negative separation witnesses.
2. **Smooth local coframe expansion**: `TauCeti.exists_local_coframe_expansion` expands any smooth
   cotangent section locally near `x₀` as a finite smooth combination of exact differentials `dc_i`.
3. **Differential locality and smooth sharp/bivector bundle maps**:
   `IsAlternatingBiderivation.apply_congr_mvfderiv`,
   `IsAlternatingBiderivation.schoutenJacobiator_congr_mvfderiv`,
   `IsAlternatingBiderivation.sharpAt`, `IsAlternatingBiderivation.bivectorAt`,
   `IsAlternatingBiderivation.contMDiff_sharpAt`, and `IsAlternatingBiderivation.sharpSection`.

## Main declarations

- `LinearMap.IsAlternatingBiderivation`, `LinearMap.IsAlternatingBiderivation.rightDerivation`,
  `LinearMap.isAlternatingBiderivation_zero`, `LinearMap.not_isAlternatingBiderivation_mul`,
  `LinearMap.isPoissonBracket_iff_isAlternatingBiderivation`,
  `LinearMap.IsPoissonBracket.isAlternatingBiderivation`.
- `LinearMap.IsAlternatingBiderivation.schoutenJacobiator`,
  `LinearMap.IsAlternatingBiderivation.schoutenJacobiator_cyclic`,
  `LinearMap.IsAlternatingBiderivation.schoutenJacobiator_mul_right`.
- `LinearMap.wedgeBiderivation`, `LinearMap.isAlternatingBiderivation_wedgeBiderivation`,
  `LinearMap.isPoissonBracket_wedgeBiderivation`.
- `TauCeti.exists_local_coframe_expansion`.
- `LinearMap.IsAlternatingBiderivation.apply_congr_mvfderiv`,
  `LinearMap.IsAlternatingBiderivation.schoutenJacobiator_congr_mvfderiv`,
  `LinearMap.IsAlternatingBiderivation.sharpAt`,
  `LinearMap.IsAlternatingBiderivation.bivectorAt`,
  `LinearMap.IsAlternatingBiderivation.contMDiff_sharpAt`,
  `LinearMap.IsAlternatingBiderivation.sharpSection`.

## References

* C. Sardón, X. Zhao, *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry*,
  arXiv:2510.08307 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold TauCeti
open scoped ContDiff Manifold Topology

/-! ### Algebraic alternating biderivations, Schouten–Jacobiator, and wedge products -/

namespace LinearMap

section AlgebraicBiderivation
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- An `R`-bilinear map `Λ : A →ₗ[R] A →ₗ[R] A` on a commutative `R`-algebra `A` is an alternating
`R`-biderivation if `Λ f f = 0` for all `f : A` and `g ↦ Λ f g` satisfies the Leibniz rule for
every `f : A`. -/
def IsAlternatingBiderivation (Λ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ f : A, Λ f f = 0) ∧ ∀ f g h : A, Λ f (g * h) = Λ f g * h + g * Λ f h

/-- Unfolding characterization of `LinearMap.IsAlternatingBiderivation`. -/
@[simp, grind =] theorem isAlternatingBiderivation_iff (Λ : A →ₗ[R] A →ₗ[R] A) :
    Λ.IsAlternatingBiderivation ↔
      (∀ f : A, Λ f f = 0) ∧ ∀ f g h : A, Λ f (g * h) = Λ f g * h + g * Λ f h := Iff.rfl

/-- Diagonal vanishing `Λ f f = 0` of an alternating biderivation. -/
theorem IsAlternatingBiderivation.apply_self {Λ : A →ₗ[R] A →ₗ[R] A}
    (hΛ : Λ.IsAlternatingBiderivation) (f : A) : Λ f f = 0 := hΛ.1 f

/-- Right Leibniz rule `Λ f (g * h) = Λ f g * h + g * Λ f h` of an alternating biderivation. -/
theorem IsAlternatingBiderivation.leibniz_right {Λ : A →ₗ[R] A →ₗ[R] A}
    (hΛ : Λ.IsAlternatingBiderivation) (f g h : A) : Λ f (g * h) = Λ f g * h + g * Λ f h :=
  hΛ.2 f g h

/-- Skew-symmetry `Λ f g = -Λ g f` of an alternating biderivation. -/
theorem IsAlternatingBiderivation.skew {Λ : A →ₗ[R] A →ₗ[R] A}
    (hΛ : Λ.IsAlternatingBiderivation) (f g : A) : Λ f g = -Λ g f := by
  have h := hΛ.apply_self (f + g)
  simp only [map_add, LinearMap.add_apply, hΛ.apply_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Left Leibniz rule `Λ (f * g) h = f * Λ g h + Λ f h * g` of an alternating biderivation. -/
theorem IsAlternatingBiderivation.leibniz_left {Λ : A →ₗ[R] A →ₗ[R] A}
    (hΛ : Λ.IsAlternatingBiderivation) (f g h : A) : Λ (f * g) h = f * Λ g h + Λ f h * g := by
  rw [hΛ.skew (f * g) h, hΛ.leibniz_right h f g, hΛ.skew h f, hΛ.skew h g]; ring

/-- Right vanishing on `1` for an alternating biderivation. -/
theorem IsAlternatingBiderivation.apply_one_right {Λ : A →ₗ[R] A →ₗ[R] A}
    (hΛ : Λ.IsAlternatingBiderivation) (f : A) : Λ f 1 = 0 := by
  have h := hΛ.leibniz_right f 1 1
  rw [mul_one, mul_one, one_mul] at h
  linear_combination -h

/-- Left vanishing on `1` for an alternating biderivation. -/
theorem IsAlternatingBiderivation.apply_one_left {Λ : A →ₗ[R] A →ₗ[R] A}
    (hΛ : Λ.IsAlternatingBiderivation) (g : A) : Λ 1 g = 0 := by
  rw [hΛ.skew 1 g, hΛ.apply_one_right, neg_zero]

/-- Right `R`-derivation `g ↦ Λ f g` induced by an alternating biderivation `Λ` and `f : A`. -/
def IsAlternatingBiderivation.rightDerivation {Λ : A →ₗ[R] A →ₗ[R] A}
    (hΛ : Λ.IsAlternatingBiderivation) (f : A) : Derivation R A A :=
  Derivation.mk' (Λ f) fun g h ↦ by simp only [smul_eq_mul, hΛ.leibniz_right]; ring

/-- Definitional linear map of `IsAlternatingBiderivation.rightDerivation`. -/
theorem IsAlternatingBiderivation.rightDerivation_def {Λ : A →ₗ[R] A →ₗ[R] A}
    (hΛ : Λ.IsAlternatingBiderivation) (f : A) :
    (hΛ.rightDerivation f).toLinearMap = Λ f := by rfl

/-- Evaluation of `IsAlternatingBiderivation.rightDerivation` on `g` returns `Λ f g`. -/
@[simp, grind =] theorem IsAlternatingBiderivation.rightDerivation_apply {Λ : A →ₗ[R] A →ₗ[R] A}
    (hΛ : Λ.IsAlternatingBiderivation) (f g : A) :
    hΛ.rightDerivation f g = Λ f g := by rfl

/-- The zero bilinear map is an alternating `R`-biderivation. -/
theorem isAlternatingBiderivation_zero : (0 : A →ₗ[R] A →ₗ[R] A).IsAlternatingBiderivation :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩

/-- Over any nontrivial commutative `R`-algebra `A`, multiplication `(f, g) ↦ f * g` is not an
alternating `R`-biderivation (since `1 * 1 = 1 ≠ 0`). -/
theorem not_isAlternatingBiderivation_mul [Nontrivial A] :
    ¬ (LinearMap.mul R A).IsAlternatingBiderivation := fun h ↦ by
  have h1 := h.apply_self (1 : A)
  rw [LinearMap.mul_apply', mul_one] at h1
  exact one_ne_zero h1

/-- An `R`-bilinear map is a Poisson bracket iff it is an alternating biderivation whose cyclic
Jacobiator vanishes. -/
theorem isPoissonBracket_iff_isAlternatingBiderivation (B : A →ₗ[R] A →ₗ[R] A) :
    B.IsPoissonBracket ↔
      B.IsAlternatingBiderivation ∧ ∀ f g h : A, B f (B g h) + B g (B h f) + B h (B f g) = 0 := by
  rw [isPoissonBracket_iff, isAlternatingBiderivation_iff]; tauto

/-- Every algebraic Poisson bracket is an alternating `R`-biderivation. -/
theorem IsPoissonBracket.isAlternatingBiderivation {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsPoissonBracket) : B.IsAlternatingBiderivation :=
  ((isPoissonBracket_iff_isAlternatingBiderivation B).mp hB).1

/-- The cyclic Schouten–Jacobiator `S_B(f, g, h) = B f (B g h) + B g (B h f) + B h (B f g)` of an
alternating `R`-biderivation `B`, bundled as an `R`-derivation in its third argument. -/
def IsAlternatingBiderivation.schoutenJacobiator {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsAlternatingBiderivation) (f g : A) : Derivation R A A :=
  Derivation.mk'
    { toFun := fun h ↦ B f (B g h) + B g (B h f) + B h (B f g)
      map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel
      map_smul' := fun _ _ ↦ by
        simp only [LinearMap.map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add] }
    fun h₁ h₂ ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
      rw [hB.leibniz_right g h₁ h₂, hB.leibniz_left h₁ h₂ f, hB.leibniz_left h₁ h₂ (B f g)]
      simp only [map_add, hB.leibniz_right]
      rw [hB.skew h₁ f, hB.skew h₂ f]; ring

/-- Evaluation formula for the cyclic Schouten–Jacobiator `hB.schoutenJacobiator f g h`. -/
@[simp, grind =] theorem IsAlternatingBiderivation.schoutenJacobiator_apply
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsAlternatingBiderivation) (f g h : A) :
    hB.schoutenJacobiator f g h = B f (B g h) + B g (B h f) + B h (B f g) := by rfl

/-- Cyclic symmetry `S_B(f, g, h) = S_B(g, h, f)` of the Schouten–Jacobiator. -/
theorem IsAlternatingBiderivation.schoutenJacobiator_cyclic {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsAlternatingBiderivation) (f g h : A) :
    hB.schoutenJacobiator f g h = hB.schoutenJacobiator g h f := by
  simp only [schoutenJacobiator_apply]; abel

/-- Right Leibniz rule `S_B(f, g, h₁ * h₂) = h₁ * S_B(f, g, h₂) + h₂ * S_B(f, g, h₁)` for the
Schouten–Jacobiator of any alternating biderivation `B`. -/
theorem IsAlternatingBiderivation.schoutenJacobiator_mul_right {B : A →ₗ[R] A →ₗ[R] A}
    (hB : B.IsAlternatingBiderivation) (f g h₁ h₂ : A) :
    hB.schoutenJacobiator f g (h₁ * h₂) =
      h₁ * hB.schoutenJacobiator f g h₂ + h₂ * hB.schoutenJacobiator f g h₁ := by
  simpa only [smul_eq_mul] using (hB.schoutenJacobiator f g).leibniz h₁ h₂

/-- The alternating `R`-biderivation `Λ(f, g) = D₂ f * D₁ g - D₁ f * D₂ g` spanned by two
derivations `D₁, D₂ : Derivation R A A`. -/
def wedgeBiderivation (D₁ D₂ : Derivation R A A) : A →ₗ[R] A →ₗ[R] A where
  toFun f := D₂ f • D₁.toLinearMap - D₁ f • D₂.toLinearMap
  map_add' _ _ := by
    ext g
    simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Derivation.coeFn_coe, smul_eq_mul]; ring
  map_smul' _ _ := by
    ext g
    simp only [RingHom.id_apply, LinearMap.sub_apply, LinearMap.smul_apply, Derivation.coeFn_coe,
      D₁.map_smul, D₂.map_smul, smul_eq_mul]
    simp only [Algebra.smul_def]; ring

/-- Evaluation formula for `wedgeBiderivation D₁ D₂ f g`. -/
@[simp, grind =] theorem wedgeBiderivation_apply (D₁ D₂ : Derivation R A A) (f g : A) :
    wedgeBiderivation D₁ D₂ f g = D₂ f * D₁ g - D₁ f * D₂ g := by rfl

/-- For any `D₁, D₂ : Derivation R A A`, `wedgeBiderivation D₁ D₂` is an alternating
`R`-biderivation. -/
theorem isAlternatingBiderivation_wedgeBiderivation (D₁ D₂ : Derivation R A A) :
    (wedgeBiderivation D₁ D₂).IsAlternatingBiderivation := by
  refine ⟨fun f ↦ by rw [wedgeBiderivation_apply]; ring, fun f g h ↦ ?_⟩
  simp only [wedgeBiderivation_apply, Derivation.leibniz, smul_eq_mul]; ring

/-- For commuting derivations `D₁, D₂ : Derivation R A A`, `wedgeBiderivation D₁ D₂` is an algebraic
Poisson bracket on `A`. -/
theorem isPoissonBracket_wedgeBiderivation (D₁ D₂ : Derivation R A A)
    (hcomm : Commute (D₁ : Module.End R A) D₂) :
    (wedgeBiderivation D₁ D₂).IsPoissonBracket := by
  have h12 : ∀ h : A, D₁ (D₂ h) = D₂ (D₁ h) := fun h ↦ LinearMap.congr_fun hcomm h
  rw [isPoissonBracket_iff_isAlternatingBiderivation]
  refine ⟨isAlternatingBiderivation_wedgeBiderivation D₁ D₂, fun f g h ↦ ?_⟩
  simp only [wedgeBiderivation_apply, map_sub, Derivation.leibniz, smul_eq_mul, h12]; ring

end AlgebraicBiderivation

end LinearMap

/-! ### Smooth local coframe expansion -/

namespace TauCeti

section LocalCoframe
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- Every smooth cotangent section `s` expands locally near any `x₀ : M` as a finite smooth
combination `∑ i, u i y • mvfderiv I (c i) y` of exact global differentials `dc_i`. -/
theorem exists_local_coframe_expansion (s : (x : M) → TangentSpace I x →L[ℝ] ℝ)
    (hs : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (s x)))
    (x₀ : M) : ∃ (u c : Fin (Module.finrank ℝ E) → C^∞⟮I, M; ℝ⟯),
      ∀ᶠ y in 𝓝 x₀, s y = ∑ i, u i y • mvfderiv I (c i) y := by
  obtain ⟨F, hF⟩ := exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x₀
  let b := Module.finBasis ℝ E
  let φ (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (b.coord i).toContinuousLinearMap
  let c (i : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun y ↦ φ i (F y), (φ i).contMDiff.comp F.contMDiff⟩
  let e := trivializationAt E (TangentSpace I) x₀
  obtain ⟨V, hV_smooth, hV_eq⟩ :=
    e.exists_contMDiff_eventuallyEq_localFrame (I := I) b le_rfl
      (mem_baseSet_trivializationAt _ _ x₀)
  let u (i : Fin (Module.finrank ℝ E)) : C^∞⟮I, M; ℝ⟯ := ⟨fun y ↦ s y (V i y), fun z ↦ by
      have hz := (hs z).clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) (hV_smooth i z)
      rw [contMDiffAt_section_iff] at hz
      simpa only [Trivial.eq_trivialization M ℝ, Trivial.trivialization_apply] using hz⟩
  refine ⟨u, c, ?_⟩
  filter_upwards [hF.eventuallyEq_nhds, (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀),
    e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x₀), hV_eq] with y hFy hy hye hVy
  ext w; rw [FunLike.coe_sum, Finset.sum_apply]
  have hFd : MDiffAt F y := F.contMDiff.mdifferentiable (by simp) y
  have hci (i : Fin (Module.finrank ℝ E)) (v : TangentSpace I y) :
      mvfderiv I (c i) y v = b.repr (e.continuousLinearMapAt ℝ y v) i := by
    have hci' : mvfderiv I (φ i ∘ F) y v = b.coord i (mvfderiv I (extChartAt I x₀) y v) := by
      rw [← hFy.mvfderiv_eq, (φ i).mvfderiv_comp hFd, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap']
    have ht := e.continuousLinearMapAt_apply_of_mem (R := ℝ) (b := y) hye v
    have ht' := ht; rw [TangentBundle.continuousLinearMapAt_trivializationAt hy] at ht'
    have htriv : e.continuousLinearMapAt ℝ y v = mvfderiv I (extChartAt I x₀) y v := by
      rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]
      exact ht.trans ht'.symm
    rw [show (c i : M → ℝ) = φ i ∘ F from rfl, hci', ← htriv, b.coord_apply]
  conv_lhs => rw [b.eq_sum_repr_continuousLinearMapAt_smul_localFrame hye w, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have huy : u i y = s y (e.localFrame b i y) := congrArg (s y) (hVy i)
  rw [smul_apply, map_smul, hci, huy, smul_eq_mul, smul_eq_mul, mul_comm]

end LocalCoframe

end TauCeti

/-! ### Differential locality and smooth sharp/bivector bundle maps -/

namespace LinearMap

section SmoothBivector
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {Λ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

private lemma derivation_apply_eq_of_mvfderiv_eq
    (δ : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) {f₁ f₂ : C^∞⟮I, M; ℝ⟯} {x : M}
    (hf : mvfderiv I f₁ x = mvfderiv I f₂ x) : δ f₁ x = δ f₂ x := by
  rw [← δ.mvfderiv_vectorField f₁ x, ← δ.mvfderiv_vectorField f₂ x, hf]

/-- **Differential locality** of an alternating `ℝ`-biderivation `Λ` on `C^∞⟮I, M; ℝ⟯`: `Λ f g x`
depends only on `(mvfderiv I f x, mvfderiv I g x)`. -/
theorem IsAlternatingBiderivation.apply_congr_mvfderiv (hΛ : Λ.IsAlternatingBiderivation)
    {f₁ f₂ g₁ g₂ : C^∞⟮I, M; ℝ⟯} {x : M}
    (hf : mvfderiv I f₁ x = mvfderiv I f₂ x) (hg : mvfderiv I g₁ x = mvfderiv I g₂ x) :
    Λ f₁ g₁ x = Λ f₂ g₂ x := by
  have h1 : Λ f₁ g₁ x = Λ f₁ g₂ x :=
    derivation_apply_eq_of_mvfderiv_eq (hΛ.rightDerivation f₁) hg
  have h2 : Λ g₂ f₁ x = Λ g₂ f₂ x :=
    derivation_apply_eq_of_mvfderiv_eq (hΛ.rightDerivation g₂) hf
  have hs₁ := congrArg (· x) (hΛ.skew f₁ g₂)
  have hs₂ := congrArg (· x) (hΛ.skew f₂ g₂)
  simp only [ContMDiffMap.coe_neg, Pi.neg_apply] at hs₁ hs₂
  rw [h1, hs₁, h2, ← hs₂]

/-- If `mvfderiv I g x = 0`, then `Λ f g x = 0`. -/
theorem IsAlternatingBiderivation.apply_eq_zero_of_mvfderiv_right_eq_zero
    (hΛ : Λ.IsAlternatingBiderivation) {x : M} (f : C^∞⟮I, M; ℝ⟯) {g : C^∞⟮I, M; ℝ⟯}
    (hg : mvfderiv I g x = 0) : Λ f g x = 0 :=
  (hΛ.apply_congr_mvfderiv rfl
    (hg.trans (mvfderiv_const (I := I) (x := x) (0 : ℝ)).symm)).trans (by rw [map_zero]; rfl)

/-- If `mvfderiv I f x = 0`, then `Λ f g x = 0`. -/
theorem IsAlternatingBiderivation.apply_eq_zero_of_mvfderiv_left_eq_zero
    (hΛ : Λ.IsAlternatingBiderivation) {x : M} {f : C^∞⟮I, M; ℝ⟯} (hf : mvfderiv I f x = 0)
    (g : C^∞⟮I, M; ℝ⟯) : Λ f g x = 0 :=
  (hΛ.apply_congr_mvfderiv (hf.trans (mvfderiv_const (I := I) (x := x) (0 : ℝ)).symm)
    rfl).trans (by rw [map_zero, LinearMap.zero_apply]; rfl)

/-- Differential locality of the Schouten–Jacobiator of any alternating `ℝ`-biderivation `Λ` on
`C^∞⟮I, M; ℝ⟯`. -/
theorem IsAlternatingBiderivation.schoutenJacobiator_congr_mvfderiv
    (hΛ : Λ.IsAlternatingBiderivation) {f₁ f₂ g₁ g₂ h₁ h₂ : C^∞⟮I, M; ℝ⟯} {x : M}
    (hf : mvfderiv I f₁ x = mvfderiv I f₂ x)
    (hg : mvfderiv I g₁ x = mvfderiv I g₂ x)
    (hh : mvfderiv I h₁ x = mvfderiv I h₂ x) :
    hΛ.schoutenJacobiator f₁ g₁ h₁ x = hΛ.schoutenJacobiator f₂ g₂ h₂ x := by
  calc
    hΛ.schoutenJacobiator f₁ g₁ h₁ x = hΛ.schoutenJacobiator f₁ g₁ h₂ x :=
      derivation_apply_eq_of_mvfderiv_eq (hΛ.schoutenJacobiator f₁ g₁) hh
    _ = hΛ.schoutenJacobiator g₁ h₂ f₁ x :=
      congrArg (· x) (hΛ.schoutenJacobiator_cyclic f₁ g₁ h₂)
    _ = hΛ.schoutenJacobiator g₁ h₂ f₂ x :=
      derivation_apply_eq_of_mvfderiv_eq (hΛ.schoutenJacobiator g₁ h₂) hf
    _ = hΛ.schoutenJacobiator h₂ f₂ g₁ x :=
      congrArg (· x) (hΛ.schoutenJacobiator_cyclic g₁ h₂ f₂)
    _ = hΛ.schoutenJacobiator h₂ f₂ g₂ x :=
      derivation_apply_eq_of_mvfderiv_eq (hΛ.schoutenJacobiator h₂ f₂) hg
    _ = hΛ.schoutenJacobiator f₂ g₂ h₂ x :=
      congrArg (· x) (hΛ.schoutenJacobiator_cyclic h₂ f₂ g₂)

private noncomputable def sharpOnVanishing (hΛ : Λ.IsAlternatingBiderivation) (x : M) :
    smoothVanishingIdeal I x →ₗ[ℝ] TangentSpace I x where
  toFun f := (hΛ.rightDerivation f.val).vectorField x
  map_add' f₁ f₂ := by
    have hadd : hΛ.rightDerivation (f₁.val + f₂.val) =
        hΛ.rightDerivation f₁.val + hΛ.rightDerivation f₂.val := by ext g; simp
    exact hadd ▸ Derivation.vectorField_add _ _ x
  map_smul' c f := by
    have hsmul : hΛ.rightDerivation (c • f.val) = c • hΛ.rightDerivation f.val := by ext g; simp
    exact hsmul ▸ Derivation.vectorField_const_smul c _ x

private lemma sharpOnVanishing_mul (hΛ : Λ.IsAlternatingBiderivation) (x : M)
    (f g : smoothVanishingIdeal I x) : sharpOnVanishing hΛ x (f * g) = 0 := by
  apply tangentToPointDerivation_injective (I := I) x
  ext (h : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply, map_zero]
  change mvfderiv I h x ((hΛ.rightDerivation (f.val * g.val)).vectorField x) = 0
  rw [Derivation.mvfderiv_vectorField, hΛ.rightDerivation_apply]
  have hsq : (f.val * g.val) ∈ smoothVanishingIdeal I x ^ 2 := by
    rw [sq]; exact Ideal.mul_mem_mul f.property g.property
  exact hΛ.apply_eq_zero_of_mvfderiv_left_eq_zero
    (mvfderiv_eq_zero_of_mem_smoothVanishingIdeal_sq hsq) h

/-- Pointwise cotangent-to-tangent sharp map `Λ♯_x : T^*_x M →L[ℝ] T_x M` sending `df_x` to the
tangent vector `(hΛ.rightDerivation f).vectorField x`. -/
noncomputable def IsAlternatingBiderivation.sharpAt (hΛ : Λ.IsAlternatingBiderivation) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x :=
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have : FiniteDimensional ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  ((Ideal.Cotangent.lift (sharpOnVanishing hΛ x) (sharpOnVanishing_mul hΛ x)).comp
    (smoothCotangentEquiv (x := x) BoundarylessManifold.isInteriorPoint).symm.toLinearMap
    ).toContinuousLinearMap

/-- Evaluating the sharp map `hΛ.sharpAt x` on `df_x` yields the vector field of `g ↦ Λ f g`. -/
@[simp, grind =] theorem IsAlternatingBiderivation.sharpAt_mvfderiv
    (hΛ : Λ.IsAlternatingBiderivation) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    hΛ.sharpAt x (mvfderiv I f x) = (hΛ.rightDerivation f).vectorField x := by
  let f₀ : smoothVanishingIdeal I x :=
    ⟨f - algebraMap ℝ C^∞⟮I, M; ℝ⟯ (f x), mem_smoothVanishingIdeal_iff.mpr (by simp)⟩
  have hdf : mvfderiv I (f₀.val : C^∞⟮I, M; ℝ⟯) x = mvfderiv I f x := by
    have hc : ⇑(algebraMap ℝ C^∞⟮I, M; ℝ⟯ (f x)) = fun _ ↦ f x := rfl
    rw [show ⇑f₀.val = ⇑(f - algebraMap ℝ C^∞⟮I, M; ℝ⟯ (f x)) from rfl, ContMDiffMap.coe_sub, hc,
      mvfderiv_sub (f.contMDiff.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mvfderiv_const, sub_zero]
  rw [← hdf, ← smoothCotangentEquiv_toCotangent BoundarylessManifold.isInteriorPoint f₀]
  simp only [sharpAt, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, Ideal.Cotangent.lift_toCotangent,
    sharpOnVanishing, LinearMap.coe_mk, AddHom.coe_mk]
  apply tangentToPointDerivation_injective x; ext (k : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    Derivation.mvfderiv_vectorField, Derivation.mvfderiv_vectorField, hΛ.rightDerivation_apply,
    hΛ.rightDerivation_apply]
  exact hΛ.apply_congr_mvfderiv hdf rfl

/-- Uniqueness of `hΛ.sharpAt x` from its values on differentials `mvfderiv I f x`. -/
theorem IsAlternatingBiderivation.eq_sharpAt_of_mvfderiv (hΛ : Λ.IsAlternatingBiderivation)
    (x : M) (S : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x)
    (hS : ∀ f : C^∞⟮I, M; ℝ⟯, S (mvfderiv I f x) = (hΛ.rightDerivation f).vectorField x) :
    S = hΛ.sharpAt x := by
  ext α : 1; obtain ⟨f, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) α
  rw [hS f, hΛ.sharpAt_mvfderiv]

/-- Skew-adjointness `β (Λ♯_x α) = -α (Λ♯_x β)` of the sharp map on `T^*_x M`. -/
theorem IsAlternatingBiderivation.sharpAt_skew (hΛ : Λ.IsAlternatingBiderivation) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) : β (hΛ.sharpAt x α) = -α (hΛ.sharpAt x β) := by
  obtain ⟨f, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) α
  obtain ⟨g, -, rfl⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) β
  rw [hΛ.sharpAt_mvfderiv, hΛ.sharpAt_mvfderiv, Derivation.mvfderiv_vectorField,
    Derivation.mvfderiv_vectorField, hΛ.rightDerivation_apply, hΛ.rightDerivation_apply,
    hΛ.skew f g, ContMDiffMap.coe_neg, Pi.neg_apply]

/-- Diagonal vanishing `α (Λ♯_x α) = 0` of the sharp map on `T^*_x M`. -/
@[simp] theorem IsAlternatingBiderivation.apply_sharpAt_self (hΛ : Λ.IsAlternatingBiderivation)
    (x : M) (α : TangentSpace I x →L[ℝ] ℝ) : α (hΛ.sharpAt x α) = 0 := by
  have h := hΛ.sharpAt_skew x α α; linarith

/-- Pointwise continuous bilinear bivector `Λ_x(α, β) = β(Λ♯_x(α))` on `T^*_x M`. -/
noncomputable def IsAlternatingBiderivation.bivectorAt (hΛ : Λ.IsAlternatingBiderivation) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  have : FiniteDimensional ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
  LinearMap.toContinuousBilinearMap
    { toFun := fun α ↦
        { toFun := fun β ↦ β (hΛ.sharpAt x α), map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          RingHom.id_apply] }

/-- Evaluation formula `hΛ.bivectorAt x α β = β (hΛ.sharpAt x α)` for the pointwise bivector. -/
@[simp, grind =] theorem IsAlternatingBiderivation.bivectorAt_apply
    (hΛ : Λ.IsAlternatingBiderivation) (x : M) (α β : TangentSpace I x →L[ℝ] ℝ) :
    hΛ.bivectorAt x α β = β (hΛ.sharpAt x α) := by rfl

/-- Evaluating `hΛ.bivectorAt x` on exact differentials `(df_x, dg_x)` recovers `Λ f g x`. -/
@[grind =] theorem IsAlternatingBiderivation.bivectorAt_mvfderiv (hΛ : Λ.IsAlternatingBiderivation)
    (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    hΛ.bivectorAt x (mvfderiv I f x) (mvfderiv I g x) = Λ f g x := by
  rw [bivectorAt_apply, sharpAt_mvfderiv, Derivation.mvfderiv_vectorField, rightDerivation_apply]

/-- Skew-symmetry `Λ_x(α, β) = -Λ_x(β, α)` of `hΛ.bivectorAt x`. -/
theorem IsAlternatingBiderivation.bivectorAt_skew (hΛ : Λ.IsAlternatingBiderivation) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) : hΛ.bivectorAt x α β = -hΛ.bivectorAt x β α :=
  hΛ.sharpAt_skew x α β

/-- Diagonal vanishing `Λ_x(α, α) = 0` of `hΛ.bivectorAt x`. -/
theorem IsAlternatingBiderivation.bivectorAt_self (hΛ : Λ.IsAlternatingBiderivation) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : hΛ.bivectorAt x α α = 0 := hΛ.apply_sharpAt_self x α

/-- **Smoothness of the sharp bundle map**: `x ↦ hΛ.sharpAt x` is `C^∞` in `Hom(T^* M, T M)`. -/
theorem IsAlternatingBiderivation.contMDiff_sharpAt (hΛ : Λ.IsAlternatingBiderivation) :
    ContMDiff I (I.prod 𝓘(ℝ, (E →L[ℝ] ℝ) →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
        (E := fun y : M ↦ (TangentSpace I y →L[ℝ] ℝ) →L[ℝ] TangentSpace I y) x
        (hΛ.sharpAt x)) := by
  rw [TauCeti.Manifold.contMDiff_hom_iff]; intro s hs x₀
  obtain ⟨u, c, huc⟩ := exists_local_coframe_expansion s hs x₀
  let sumSec : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ∑ i, u i • derivationEquivSmoothVectorField (hΛ.rightDerivation (c i))
  refine (sumSec.contMDiff x₀).congr_of_eventuallyEq ?_
  filter_upwards [huc] with y hy; congr 1
  have hsum : sumSec y =
      ∑ i, (u i • derivationEquivSmoothVectorField (hΛ.rightDerivation (c i))) y := by
    simpa only [ContMDiffSection.coeAddHom_apply, Finset.sum_apply] using
      congrFun (map_sum (ContMDiffSection.coeAddHom I E ∞ (TangentSpace I))
        (fun i ↦ u i • derivationEquivSmoothVectorField (hΛ.rightDerivation (c i))) Finset.univ) y
  rw [hy, map_sum, hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, hΛ.sharpAt_mvfderiv, ContMDiffSection.smul_apply,
    Derivation.derivationEquivSmoothVectorField_apply_apply]

/-- Smooth homomorphism-bundle section `Λ♯` of `Hom(T^* M, T M)` associated to an alternating
biderivation `Λ`. -/
noncomputable def IsAlternatingBiderivation.sharpSection (hΛ : Λ.IsAlternatingBiderivation) :
    Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] E,
      fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x⟯ :=
  ⟨hΛ.sharpAt, hΛ.contMDiff_sharpAt⟩

/-- Evaluating `hΛ.sharpSection` at `x : M` on `α : T^*_x M` returns `hΛ.sharpAt x α`. -/
@[simp, grind =] theorem IsAlternatingBiderivation.sharpSection_apply
    (hΛ : Λ.IsAlternatingBiderivation) (x : M) (α : TangentSpace I x →L[ℝ] ℝ) :
    hΛ.sharpSection x α = hΛ.sharpAt x α := by rfl

end SmoothBivector

end LinearMap
