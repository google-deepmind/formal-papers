module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.Grassmannian.Points

import TauCeti.AlgebraicGeometry.Grassmannian.Proper

/-!
# Basis Coordinate Rings, Relative Affine-Space Charts, Smoothness, and Integrality

Let `R` be a commutative ring, let `M` be an `R`-module, and let `k : ℕ`. Building on the glued
Grassmannian scheme `Module.Grassmannian.scheme R M k` over `Spec (.of R)` and its affine chart
open immersions `Module.Grassmannian.chartι R x`, this module establishes the coordinate-ring,
affine-space, smoothness, flatness, overlap, and integrality geometry of standard Grassmannian
charts:

1. **Degenerate chart collapse and rank-bound emptiness**:
   if `x : Fin k → M` repeats a value at two distinct indices (or fails to be injective), then
   `ChartAlgebra R x` is subsingleton and `Spec (.of (ChartAlgebra R x))` is empty; consequently,
   whenever `M` is spanned over `R` by a family `m : Fin n → M` with `n < k` (in particular, when
   `M` admits a `Fin n`-indexed `R`-basis with `n < k`), `scheme R M k` is empty and
   `G(k, A ⊗[R] M; A)` is empty over every nontrivial commutative `R`-algebra `A`.
2. **Polynomial coordinate presentation and relative affine-space chart**:
   for any index type `ι` and `R`-basis `b : Module.Basis (ι ⊕ Fin k) R M`,
   `ChartAlgebra.basisMvPolynomialAlgEquiv b` gives an explicit `R`-algebra isomorphism
   `ChartAlgebra R (b ∘ Sum.inr) ≃ₐ[R] MvPolynomial (ι × Fin k) R` compatible with
   `chartBasisEquiv b A`; on schemes (`R M ι : Type u`), `basisChartAffineSpaceIso b` identifies
   `Spec (.of (ChartAlgebra R (b ∘ Sum.inr))) ≅ 𝔸(ι × Fin k; Spec (.of R))` over `Spec (.of R)`
   and `basisAffineSpaceChartι b` embeds `𝔸(ι × Fin k; Spec (.of R))` as an open subscheme of
   `scheme R M k` classifying the graph submodule `(chartBasisEquiv b A).symm Φ` on `A`-points.
3. **Finite basis cover, smoothness, flatness, chart-overlap non-emptiness, and integrality**:
   for `b : Module.Basis (Fin n) R M` with `k ≤ n`, injective maps `σ : Fin k → Fin n` give an
   affine-space open cover of `scheme R M k`, proving `SmoothOfRelativeDimension ((n - k) * k)` and
   `Flat` for `toSpec R M k`; any two injective `σ, τ : Fin k → Fin n` admit an explicit `R`-point
   in the intersection of their charts, so over `[Nontrivial R]` their open chart images meet; and
   over `[IsDomain R]`, `scheme R M k` is an integral scheme, illustrated on concrete `ℤ`-witnesses.

## Main declarations

* `Module.Grassmannian.ChartAlgebra.subsingleton_of_eq`,
  `Module.Grassmannian.ChartAlgebra.subsingleton_of_not_injective`,
  `Module.Grassmannian.isEmpty_spec_chartAlgebra_of_eq`,
  `Module.Grassmannian.isEmpty_spec_chartAlgebra_of_not_injective`: degenerate chart collapse.
* `Module.Grassmannian.isEmpty_of_span_fin_lt`,
  `Module.Grassmannian.isEmpty_of_basis_lt`,
  `Module.Grassmannian.isEmpty_scheme_of_span_fin_lt`,
  `Module.Grassmannian.isEmpty_scheme_of_basis_lt`: point and scheme emptiness when `n < k`.
* `Module.Grassmannian.ChartAlgebra.basisMvPolynomialAlgEquiv`,
  `Module.Grassmannian.basisChartAffineSpaceIso`,
  `Module.Grassmannian.basisAffineSpaceChartι`: polynomial coordinate isomorphism and relative
  affine-space open immersion attached to a direct-sum basis `b : Module.Basis (ι ⊕ Fin k) R M`.
* `Module.Grassmannian.exists_injective_mem_range_chartι_basis`,
  `Module.Grassmannian.exists_equiv_fin_sub_sum_fin_of_injective`,
  `Module.Grassmannian.smoothOfRelativeDimension_toSpec_of_basis`,
  `Module.Grassmannian.smooth_toSpec_of_basis`,
  `Module.Grassmannian.flat_toSpec_of_basis`: injective finite-basis cover, smoothness of relative
  dimension `(n - k) * k`, and flatness of `toSpec R M k`.
* `Module.Grassmannian.exists_mem_chart_inter_of_injective`,
  `Module.Grassmannian.nonempty_range_chartι_inter_of_injective`,
  `Module.Grassmannian.isIntegral_scheme_of_basis`: pairwise chart-overlap non-emptiness over
  nontrivial rings and integrality of `scheme R M k` over integral domains, together with
  `Module.Grassmannian.isIntegral_scheme_int_fin_four_two` and
  `Module.Grassmannian.isEmpty_scheme_int_fin_two_three`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct MvPolynomial

namespace Module.Grassmannian

/-! ### 1. Degenerate chart collapse and rank-bound emptiness -/

section DegenerateAlgebra

universe u v w

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k n : ℕ}

namespace ChartAlgebra

/-- If `x : Fin k → M` takes equal values `x i = x j` at two distinct indices `i ≠ j`, then the
chart coordinate algebra `ChartAlgebra R x` collapses to the zero ring (`Subsingleton`). -/
theorem subsingleton_of_eq {x : Fin k → M} {i j : Fin k} (hne : i ≠ j) (heq : x i = x j) :
    Subsingleton (ChartAlgebra R x) := by
  refine subsingleton_of_zero_eq_one ?_
  have h1 := congrFun (universalLinearMap_apply_self R x i) i
  have h2 := congrFun (universalLinearMap_apply_self R x j) i
  rw [Pi.single_eq_same] at h1
  rw [Pi.single_eq_of_ne hne, ← heq, h1] at h2
  exact h2.symm

/-- If `x : Fin k → M` is not injective, then `ChartAlgebra R x` is subsingleton. -/
theorem subsingleton_of_not_injective {x : Fin k → M} (hx : ¬ Function.Injective x) :
    Subsingleton (ChartAlgebra R x) := by
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hx
  exact subsingleton_of_eq hne heq

end ChartAlgebra

/-- Over any nontrivial commutative `R`-algebra `A`, if `M` is spanned over `R` by the range of
`m : Fin n → M` with `n < k`, then the Grassmannian point set `G(k, A ⊗[R] M; A)` is empty. -/
theorem isEmpty_of_span_fin_lt {A : Type w} [CommRing A] [Nontrivial A] [Algebra R A]
    (m : Fin n → M) (hm : Submodule.span R (Set.range m) = ⊤) (h : n < k) :
    IsEmpty G(k, A ⊗[R] M; A) := by
  refine ⟨fun N ↦ ?_⟩
  have hspan : N.toSubmodule ⊔ Submodule.span A (Set.range fun i ↦ (1 : A) ⊗ₜ[R] m i) = ⊤ := by
    refine eq_top_iff.mpr (le_sup_of_le_right ?_)
    rw [← Submodule.baseChange_top A, ← hm, Submodule.baseChange_span, ← Set.range_comp]
    simp only [Function.comp_def, TensorProduct.mk_apply, le_refl]
  obtain ⟨p, hp⟩ := Ideal.exists_maximal A
  have hnotle : ¬ (⊤ : Ideal A) ≤ p := fun hle ↦ hp.ne_top (top_unique hle)
  rw [← iSup_chartLocus_eq_top N _ hspan, iSup_le_iff, not_forall] at hnotle
  obtain ⟨y, hy⟩ := hnotle
  obtain ⟨a, ha, hap⟩ := Set.not_subset.mp hy
  let B := Localization.Away a
  have hmem : map (IsScalarTower.toAlgHom R A B) N ∈
      chart B (fun i ↦ (1 : B) ⊗ₜ[R] (m ∘ y) i) :=
    (map_mem_chart_iff _ N _).mpr <| Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha)
      (IsLocalization.Away.algebraMap_isUnit a)
  let g : ChartAlgebra R (m ∘ y) →ₐ[R] B := (chartHomEquiv R (m ∘ y) B).symm ⟨_, hmem⟩
  have hy_inj : ¬ Function.Injective y :=
    Fintype.not_injective_of_card_lt y (by simpa using h)
  have : Subsingleton (ChartAlgebra R (m ∘ y)) :=
    ChartAlgebra.subsingleton_of_not_injective fun hmy ↦ hy_inj hmy.of_comp
  have : Subsingleton B := g.toRingHom.codomain_trivial
  have hpB : Ideal.IsPrime (Ideal.map (algebraMap A B) p) :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers a) B p hp.isPrime
      (Set.disjoint_left.mpr fun _ hz hzp ↦ by
        obtain ⟨r, rfl⟩ := hz
        exact hap (hp.isPrime.mem_of_pow_mem r hzp))
  exact hpB.ne_top (Subsingleton.elim _ _)

/-- Over any nontrivial commutative `R`-algebra `A`, if `M` admits an `R`-basis indexed by `Fin n`
with `n < k`, then `G(k, A ⊗[R] M; A)` is empty. -/
theorem isEmpty_of_basis_lt {A : Type w} [CommRing A] [Nontrivial A] [Algebra R A]
    (b : Module.Basis (Fin n) R M) (h : n < k) : IsEmpty G(k, A ⊗[R] M; A) :=
  isEmpty_of_span_fin_lt b b.span_eq h

end DegenerateAlgebra

section DegenerateScheme

universe u

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {k n : ℕ}

/-- If `x : Fin k → M` satisfies `x i = x j` for two distinct indices `i ≠ j`, then the affine
chart scheme `Spec (.of (ChartAlgebra R x))` is empty. -/
theorem isEmpty_spec_chartAlgebra_of_eq {x : Fin k → M} {i j : Fin k} (hne : i ≠ j)
    (heq : x i = x j) : IsEmpty (Spec (.of (ChartAlgebra R x))) := by
  have := ChartAlgebra.subsingleton_of_eq (R := R) hne heq
  exact inferInstanceAs (IsEmpty (PrimeSpectrum (ChartAlgebra R x)))

/-- If `x : Fin k → M` is not injective, then the affine chart scheme
`Spec (.of (ChartAlgebra R x))` is empty. -/
theorem isEmpty_spec_chartAlgebra_of_not_injective {x : Fin k → M} (hx : ¬ Function.Injective x) :
    IsEmpty (Spec (.of (ChartAlgebra R x))) := by
  have := ChartAlgebra.subsingleton_of_not_injective (R := R) hx
  exact inferInstanceAs (IsEmpty (PrimeSpectrum (ChartAlgebra R x)))

/-- If `M` is spanned over `R` by the range of `m : Fin n → M` with `n < k`, then the Grassmannian
scheme `scheme R M k` is empty. -/
theorem isEmpty_scheme_of_span_fin_lt (m : Fin n → M) (hm : Submodule.span R (Set.range m) = ⊤)
    (h : n < k) : IsEmpty (scheme R M k) := by
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨y, p, _⟩ := exists_mem_range_chartι_comp m hm z
  have hy : ¬ Function.Injective y := Fintype.not_injective_of_card_lt y (by simpa using h)
  exact (isEmpty_spec_chartAlgebra_of_not_injective (R := R) (x := m ∘ y)
    (fun hmy ↦ hy hmy.of_comp)).false p

/-- If `M` admits a finite `R`-basis indexed by `Fin n` with `n < k`, then the Grassmannian scheme
`scheme R M k` is empty. -/
theorem isEmpty_scheme_of_basis_lt (b : Module.Basis (Fin n) R M) (h : n < k) :
    IsEmpty (scheme R M k) :=
  isEmpty_scheme_of_span_fin_lt b b.span_eq h

end DegenerateScheme

/-! ### 2. Polynomial coordinate presentation and relative affine-space chart -/

section BasisMvPolynomial

universe u v w z

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}
  {ι : Type z} {A : Type w} [CommRing A] [Algebra R A]

namespace ChartAlgebra

/-- Given an `R`-basis `b : Module.Basis (ι ⊕ Fin k) R M`, the chart coordinate algebra
`ChartAlgebra R (b ∘ Sum.inr)` at the last `k` basis vectors is explicitly isomorphic as an
`R`-algebra to the polynomial ring `MvPolynomial (ι × Fin k) R`: the forward map sends
`universalLinearMap R (b ∘ Sum.inr) (b (Sum.inl l)) j` to `X (l, j)` and
`universalLinearMap R (b ∘ Sum.inr) (b (Sum.inr i)) j` to `δ_{i, j}`, while the inverse evaluates
`X (l, j)` at `universalLinearMap R (b ∘ Sum.inr) (b (Sum.inl l)) j`. -/
noncomputable def basisMvPolynomialAlgEquiv (b : Module.Basis (ι ⊕ Fin k) R M) :
    ChartAlgebra R (b ∘ Sum.inr) ≃ₐ[R] MvPolynomial (ι × Fin k) R :=
  AlgEquiv.ofAlgHom
    ((homEquiv R (b ∘ Sum.inr)).symm
      ⟨b.constr ℕ (Sum.elim (fun l j ↦ MvPolynomial.X (l, j)) fun i ↦ Pi.single i 1),
        fun i ↦ by simp⟩)
    (MvPolynomial.aeval fun p : ι × Fin k ↦
      universalLinearMap R (b ∘ Sum.inr) (b (Sum.inl p.1)) p.2)
    (MvPolynomial.algHom_ext fun p ↦ by
      simp [homEquiv_symm_apply_universalLinearMap])
    (by
      let f₁ := (MvPolynomial.aeval fun p : ι × Fin k ↦
        universalLinearMap R (b ∘ Sum.inr) (b (Sum.inl p.1)) p.2).comp
        ((homEquiv R (b ∘ Sum.inr)).symm
          ⟨b.constr ℕ (Sum.elim (fun l j ↦ MvPolynomial.X (l, j)) fun i ↦ Pi.single i 1),
            fun i ↦ by simp⟩)
      refine hom_ext R (b ∘ Sum.inr) fun m j ↦ ?_
      have hlin : f₁.toLinearMap.compLeft (Fin k) ∘ₗ universalLinearMap R (b ∘ Sum.inr) =
          universalLinearMap R (b ∘ Sum.inr) := by
        refine b.ext fun s ↦ ?_
        rcases s with l | i
        · ext j'; simp [f₁, homEquiv_symm_apply_universalLinearMap]
        · ext j'
          have hself := congrFun (universalLinearMap_apply_self R (b ∘ Sum.inr) i) j'
          simp only [Function.comp_apply, Pi.single_apply] at hself
          simp [f₁, hself]
      exact congrFun (LinearMap.congr_fun hlin m) j)

/-- Defining formula of the forward `R`-algebra map of `basisMvPolynomialAlgEquiv b`. -/
theorem basisMvPolynomialAlgEquiv_toAlgHom (b : Module.Basis (ι ⊕ Fin k) R M) :
    (basisMvPolynomialAlgEquiv b).toAlgHom =
      (homEquiv R (b ∘ Sum.inr)).symm
        ⟨b.constr ℕ (Sum.elim (fun l j ↦ MvPolynomial.X (l, j)) fun i ↦ Pi.single i 1),
          fun i ↦ by simp⟩ :=
  (rfl)

/-- Defining formula of the inverse `R`-algebra map of `basisMvPolynomialAlgEquiv b`. -/
theorem basisMvPolynomialAlgEquiv_symm_toAlgHom (b : Module.Basis (ι ⊕ Fin k) R M) :
    (basisMvPolynomialAlgEquiv b).symm.toAlgHom =
      MvPolynomial.aeval fun p : ι × Fin k ↦
        universalLinearMap R (b ∘ Sum.inr) (b (Sum.inl p.1)) p.2 :=
  (rfl)

/-- `basisMvPolynomialAlgEquiv b` sends the universal coordinate at `b (Sum.inl l)` and `j` to the
indeterminate `MvPolynomial.X (l, j)`. -/
@[simp, grind =]
theorem basisMvPolynomialAlgEquiv_universalLinearMap_inl (b : Module.Basis (ι ⊕ Fin k) R M)
    (l : ι) (j : Fin k) :
    basisMvPolynomialAlgEquiv b
      (universalLinearMap R (b ∘ Sum.inr) (b (Sum.inl l)) j) =
      MvPolynomial.X (l, j) := by
  simp [basisMvPolynomialAlgEquiv]

/-- `basisMvPolynomialAlgEquiv b` sends the universal coordinate at `b (Sum.inr i)` and `j` to the
Kronecker delta `(Pi.single i 1 : Fin k → MvPolynomial (ι × Fin k) R) j`. -/
@[simp, grind =]
theorem basisMvPolynomialAlgEquiv_universalLinearMap_inr (b : Module.Basis (ι ⊕ Fin k) R M)
    (i j : Fin k) :
    basisMvPolynomialAlgEquiv b
      (universalLinearMap R (b ∘ Sum.inr) (b (Sum.inr i)) j) =
      (Pi.single i 1 : Fin k → MvPolynomial (ι × Fin k) R) j := by
  simp [basisMvPolynomialAlgEquiv]

/-- `(basisMvPolynomialAlgEquiv b).symm` evaluates `MvPolynomial.X p` at the universal coordinate
`universalLinearMap R (b ∘ Sum.inr) (b (Sum.inl p.1)) p.2`. -/
@[simp, grind =]
theorem basisMvPolynomialAlgEquiv_symm_X (b : Module.Basis (ι ⊕ Fin k) R M) (p : ι × Fin k) :
    (basisMvPolynomialAlgEquiv b).symm (MvPolynomial.X p) =
      universalLinearMap R (b ∘ Sum.inr) (b (Sum.inl p.1)) p.2 := by
  simp [basisMvPolynomialAlgEquiv]

end ChartAlgebra

/-- Evaluating polynomial coordinates at a matrix `Φ : Matrix ι (Fin k) A` after
`ChartAlgebra.basisMvPolynomialAlgEquiv b` classifies the graph point
`(chartBasisEquiv b A).symm Φ` in `chart A (fun j ↦ 1 ⊗ₜ b (Sum.inr j))`. -/
theorem chartHomEquiv_aeval_comp_basisMvPolynomialAlgEquiv (b : Module.Basis (ι ⊕ Fin k) R M)
    (Φ : Matrix ι (Fin k) A) :
    chartHomEquiv R (b ∘ Sum.inr) A
      ((MvPolynomial.aeval fun p : ι × Fin k ↦ Φ p.1 p.2).comp
        (ChartAlgebra.basisMvPolynomialAlgEquiv b).toAlgHom) =
      (chartBasisEquiv b A).symm Φ := by
  apply (chartBasisEquiv b A).injective
  rw [Equiv.apply_symm_apply]
  ext l j
  have h1 := congrFun (chartBasisEquiv_apply b (chartHomEquiv R (b ∘ Sum.inr) A
    ((MvPolynomial.aeval fun p : ι × Fin k ↦ Φ p.1 p.2).comp
      (ChartAlgebra.basisMvPolynomialAlgEquiv b).toAlgHom)) l) j
  have h2 := chartEquiv_chartHomEquiv_apply_tmul (b ∘ Sum.inr)
    ((MvPolynomial.aeval fun p : ι × Fin k ↦ Φ p.1 p.2).comp
      (ChartAlgebra.basisMvPolynomialAlgEquiv b).toAlgHom) (b (Sum.inl l)) j
  exact (h1.trans h2).trans (by simp)

end BasisMvPolynomial

section BasisAffineSpace

universe u

variable {R M ι : Type u} [CommRing R] [AddCommGroup M] [Module R M] {k : ℕ}
  {A : Type u} [CommRing A] [Algebra R A]

/-- For an `R`-basis `b : Module.Basis (ι ⊕ Fin k) R M`, the affine chart scheme
`Spec (.of (ChartAlgebra R (b ∘ Sum.inr)))` is canonically isomorphic over `Spec (.of R)` to the
relative affine space `𝔸(ι × Fin k; Spec (.of R))`. -/
noncomputable def basisChartAffineSpaceIso (b : Module.Basis (ι ⊕ Fin k) R M) :
    Spec (.of (ChartAlgebra R (b ∘ Sum.inr))) ≅ 𝔸(ι × Fin k; Spec (.of R)) :=
  (Scheme.Spec.mapIso
    (ChartAlgebra.basisMvPolynomialAlgEquiv b).toRingEquiv.toCommRingCatIso.op).symm ≪≫
    (AffineSpace.SpecIso (ι × Fin k) (.of R)).symm

/-- Defining formula for `basisChartAffineSpaceIso b`. -/
theorem basisChartAffineSpaceIso_def (b : Module.Basis (ι ⊕ Fin k) R M) :
    basisChartAffineSpaceIso b =
      (Scheme.Spec.mapIso
        (ChartAlgebra.basisMvPolynomialAlgEquiv b).toRingEquiv.toCommRingCatIso.op).symm ≪≫
        (AffineSpace.SpecIso (ι × Fin k) (.of R)).symm :=
  (rfl)

/-- The inverse of `basisChartAffineSpaceIso b` commutes with the structure projections to
`Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem basisChartAffineSpaceIso_inv_over (b : Module.Basis (ι ⊕ Fin k) R M) :
    (basisChartAffineSpaceIso b).inv ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (ChartAlgebra R (b ∘ Sum.inr)))) =
      𝔸(ι × Fin k; Spec (.of R)) ↘ Spec (.of R) := by
  rw [← cancel_epi (AffineSpace.SpecIso (ι × Fin k) (.of R)).inv]
  simp only [basisChartAffineSpaceIso, Iso.trans_inv, Iso.symm_inv, AffineSpace.SpecIso_inv_over,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  dsimp [Scheme.Spec]
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext r
  simp

/-- The forward map of `basisChartAffineSpaceIso b` commutes with the structure projections to
`Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem basisChartAffineSpaceIso_hom_over (b : Module.Basis (ι ⊕ Fin k) R M) :
    (basisChartAffineSpaceIso b).hom ≫ 𝔸(ι × Fin k; Spec (.of R)) ↘ Spec (.of R) =
      Spec.map (CommRingCat.ofHom (algebraMap R (ChartAlgebra R (b ∘ Sum.inr)))) := by
  rw [← basisChartAffineSpaceIso_inv_over b, Iso.hom_inv_id_assoc]

/-- The relative affine-space chart open immersion
`𝔸(ι × Fin k; Spec (.of R)) ⟶ scheme R M k` attached to an `R`-basis
`b : Module.Basis (ι ⊕ Fin k) R M`, defined as `(basisChartAffineSpaceIso b).inv` followed by
`chartι R (b ∘ Sum.inr)`. -/
noncomputable def basisAffineSpaceChartι (b : Module.Basis (ι ⊕ Fin k) R M) :
    𝔸(ι × Fin k; Spec (.of R)) ⟶ scheme R M k :=
  (basisChartAffineSpaceIso b).inv ≫ chartι R (b ∘ Sum.inr)

/-- Defining formula for `basisAffineSpaceChartι b`. -/
theorem basisAffineSpaceChartι_def (b : Module.Basis (ι ⊕ Fin k) R M) :
    basisAffineSpaceChartι b = (basisChartAffineSpaceIso b).inv ≫ chartι R (b ∘ Sum.inr) :=
  (rfl)

/-- `basisAffineSpaceChartι b` is an open immersion of schemes. -/
instance instIsOpenImmersionBasisAffineSpaceChartι (b : Module.Basis (ι ⊕ Fin k) R M) :
    IsOpenImmersion (basisAffineSpaceChartι b) := by
  rw [basisAffineSpaceChartι_def]
  infer_instance

/-- `basisAffineSpaceChartι b` commutes with the structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem basisAffineSpaceChartι_toSpec (b : Module.Basis (ι ⊕ Fin k) R M) :
    basisAffineSpaceChartι b ≫ toSpec R M k = 𝔸(ι × Fin k; Spec (.of R)) ↘ Spec (.of R) := by
  rw [basisAffineSpaceChartι_def, Category.assoc, chartι_toSpec, basisChartAffineSpaceIso_inv_over]

/-- The set-theoretic image of `basisAffineSpaceChartι b` equals that of
`chartι R (b ∘ Sum.inr)`. -/
@[simp, grind =]
theorem range_basisAffineSpaceChartι (b : Module.Basis (ι ⊕ Fin k) R M) :
    Set.range (basisAffineSpaceChartι b) = Set.range (chartι R (b ∘ Sum.inr)) := by
  rw [basisAffineSpaceChartι_def, Scheme.Hom.comp_base, TopCat.coe_comp]
  exact (basisChartAffineSpaceIso b).inv.homeomorph.surjective.range_comp _

/-- Explicit `A`-point graph formula for `basisAffineSpaceChartι b`: the `Spec (.of A)`-valued point
of `𝔸(ι × Fin k; Spec (.of R))` with coordinates `p ↦ (Scheme.ΓSpecIso (.of A)).inv (Φ p.1 p.2)`
maps under `basisAffineSpaceChartι b` to `toSchemeHom ((chartBasisEquiv b A).symm Φ).1`, whose
underlying submodule is spanned by `chartGraphVector b Φ` (`toSubmodule_chartBasisEquiv_symm`). -/
@[reassoc]
theorem homOfVector_basisAffineSpaceChartι (b : Module.Basis (ι ⊕ Fin k) R M)
    (Φ : Matrix ι (Fin k) A) :
    AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (fun p : ι × Fin k ↦ (Scheme.ΓSpecIso (.of A)).inv (Φ p.1 p.2)) ≫
      basisAffineSpaceChartι b =
    toSchemeHom ((chartBasisEquiv b A).symm Φ).val := by
  rw [← chartHomEquiv_aeval_comp_basisMvPolynomialAlgEquiv b Φ, toSchemeHom_chartHomEquiv]
  let ψ : MvPolynomial (ι × Fin k) R →ₐ[R] A := MvPolynomial.aeval fun p : ι × Fin k ↦ Φ p.1 p.2
  have h1 : AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (fun p : ι × Fin k ↦ (Scheme.ΓSpecIso (.of A)).inv (Φ p.1 p.2)) ≫
      (AffineSpace.SpecIso (ι × Fin k) (.of R)).hom =
      Spec.map (CommRingCat.ofHom (ψ : MvPolynomial (ι × Fin k) R →+* A)) := by
    rw [← Iso.eq_comp_inv]
    ext1
    · simp only [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.SpecIso_inv_over,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2; ext r; simp [ψ]
    · rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
        ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
      simp [ψ]
  have h2 : Spec.map (CommRingCat.ofHom (ψ : MvPolynomial (ι × Fin k) R →+* A)) ≫
      (Scheme.Spec.mapIso
        (ChartAlgebra.basisMvPolynomialAlgEquiv b).toRingEquiv.toCommRingCatIso.op).hom =
      Spec.map (CommRingCat.ofHom
        ((ψ.comp (ChartAlgebra.basisMvPolynomialAlgEquiv b).toAlgHom :
          ChartAlgebra R (b ∘ Sum.inr) →ₐ[R] A) : ChartAlgebra R (b ∘ Sum.inr) →+* A)) := by
    dsimp [Scheme.Spec]
    rw [← Spec.map_comp]
    rfl
  calc AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap R A)))
          (fun p : ι × Fin k ↦ (Scheme.ΓSpecIso (.of A)).inv (Φ p.1 p.2)) ≫
        basisAffineSpaceChartι b
      = (AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap R A)))
          (fun p : ι × Fin k ↦ (Scheme.ΓSpecIso (.of A)).inv (Φ p.1 p.2)) ≫
          (AffineSpace.SpecIso (ι × Fin k) (.of R)).hom) ≫
          (Scheme.Spec.mapIso
            (ChartAlgebra.basisMvPolynomialAlgEquiv b).toRingEquiv.toCommRingCatIso.op).hom ≫
          chartι R (b ∘ Sum.inr) := by
        simp [basisAffineSpaceChartι, basisChartAffineSpaceIso, Category.assoc]
    _ = (Spec.map (CommRingCat.ofHom (ψ : MvPolynomial (ι × Fin k) R →+* A)) ≫
          (Scheme.Spec.mapIso
            (ChartAlgebra.basisMvPolynomialAlgEquiv b).toRingEquiv.toCommRingCatIso.op).hom) ≫
          chartι R (b ∘ Sum.inr) := by rw [h1, Category.assoc]
    _ = _ := by rw [h2]

end BasisAffineSpace

/-! ### 3. Finite basis cover, smoothness, flatness, chart overlaps, and integrality -/

section FiniteBasisCover

universe u

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {k n : ℕ}

/-- Every point `z : scheme R M k` of the Grassmannian of a module equipped with a finite basis
`b : Module.Basis (Fin n) R M` lies in the open chart `Set.range (chartι R (b ∘ σ))` for an
injective map `σ : Fin k → Fin n`. -/
theorem exists_injective_mem_range_chartι_basis (b : Module.Basis (Fin n) R M)
    (z : scheme R M k) :
    ∃ σ : Fin k → Fin n, Function.Injective σ ∧ z ∈ Set.range (chartι R (b ∘ σ)) := by
  obtain ⟨σ, p, hp⟩ := exists_mem_range_chartι_comp b b.span_eq z
  refine ⟨σ, ?_, p, hp⟩
  by_contra hσ
  exact (isEmpty_spec_chartAlgebra_of_not_injective (R := R) (x := b ∘ σ)
    (fun hbσ ↦ hσ hbσ.of_comp)).false p

/-- Every injective map `σ : Fin k → Fin n` extends to a bijection
`e : Fin (n - k) ⊕ Fin k ≃ Fin n` satisfying `e ∘ Sum.inr = σ`. Note that injectivity of `σ`
automatically implies `k ≤ n`, so `n - k` is the exact complement cardinality. -/
theorem exists_equiv_fin_sub_sum_fin_of_injective {σ : Fin k → Fin n}
    (hσ : Function.Injective σ) :
    ∃ e : Fin (n - k) ⊕ Fin k ≃ Fin n, e ∘ Sum.inr = σ := by
  classical
  have hcard : Fintype.card {x : Fin n // x ∉ Set.range σ} = n - k := by
    rw [Fintype.card_subtype_compl,
      ← Fintype.card_of_bijective (Equiv.ofInjective σ hσ).bijective,
      Fintype.card_fin, Fintype.card_fin]
  let e₀ : Fin (n - k) ≃ {x : Fin n // x ∉ Set.range σ} :=
    (Fintype.equivFinOfCardEq hcard).symm
  let e₁ : Fin k ≃ {x : Fin n // x ∈ Set.range σ} := Equiv.ofInjective σ hσ
  refine ⟨(e₀.sumCongr e₁).trans ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ Set.range σ))), ?_⟩
  ext i
  simp [e₁]

/-- Reindexing `b : Module.Basis (Fin n) R M` along a bijection `e : ι ⊕ Fin k ≃ Fin n` with
`e ∘ Sum.inr = σ` identifies `Set.range (chartι R (b ∘ σ))` with the image of the relative
affine-space chart `basisAffineSpaceChartι (b.reindex e.symm)` (in particular for
`e : Fin (n - k) ⊕ Fin k ≃ Fin n` when `R M : Type`, or `ULift.{u} (Fin (n - k)) ⊕ Fin k ≃ Fin n`
in general universe `u`). -/
theorem range_chartι_eq_range_basisAffineSpaceChartι {ι : Type u} (b : Module.Basis (Fin n) R M)
    {σ : Fin k → Fin n} (e : ι ⊕ Fin k ≃ Fin n) (he : e ∘ Sum.inr = σ) :
    Set.range (chartι R (b ∘ σ)) = Set.range (basisAffineSpaceChartι (b.reindex e.symm)) := by
  rw [range_basisAffineSpaceChartι]
  have hbσ : (b.reindex e.symm) ∘ Sum.inr = b ∘ σ := by
    ext i
    change (b.reindex e.symm) (Sum.inr i) = b (σ i)
    rw [Module.Basis.reindex_apply, Equiv.symm_symm,
      ← Function.comp_apply (f := e) (g := Sum.inr), he]
  rw [hbσ]

/-- For `R₀ M₀ : Type` and any bijection `e : Fin (n - k) ⊕ Fin k ≃ Fin n` with `e ∘ Sum.inr = σ`,
the open chart `Set.range (chartι R₀ (b ∘ σ))` equals
`Set.range (basisAffineSpaceChartι (b.reindex e.symm))`. -/
theorem range_chartι_eq_range_basisAffineSpaceChartι_fin {R₀ M₀ : Type} [CommRing R₀]
    [AddCommGroup M₀] [Module R₀ M₀] (b : Module.Basis (Fin n) R₀ M₀) {σ : Fin k → Fin n}
    (e : Fin (n - k) ⊕ Fin k ≃ Fin n) (he : e ∘ Sum.inr = σ) :
    Set.range (chartι R₀ (b ∘ σ)) = Set.range (basisAffineSpaceChartι (b.reindex e.symm)) :=
  range_chartι_eq_range_basisAffineSpaceChartι b e he

/-- When `M` admits a finite `R`-basis `b : Module.Basis (Fin n) R M` with `k ≤ n`, the structure
morphism `toSpec R M k : scheme R M k ⟶ Spec (.of R)` is smooth of relative dimension
`(n - k) * k`. -/
theorem smoothOfRelativeDimension_toSpec_of_basis (b : Module.Basis (Fin n) R M) (hk : k ≤ n) :
    SmoothOfRelativeDimension ((n - k) * k) (toSpec R M k) := by
  let I := {σ : Fin k → Fin n // Function.Injective σ}
  let 𝒰 : (scheme R M k).OpenCover := Scheme.Cover.mkOfCovers I _
    (fun σ ↦ chartι R (b ∘ σ.val)) fun z ↦ by
      obtain ⟨σ, hσ, hz⟩ := exists_injective_mem_range_chartι_basis b z
      exact ⟨⟨σ, hσ⟩, hz⟩
  have := HasRingHomProperty.instIsZariskiLocalAtSource
    (P := @SmoothOfRelativeDimension ((n - k) * k))
  refine IsZariskiLocalAtSource.of_openCover 𝒰 fun σ ↦ ?_
  change SmoothOfRelativeDimension ((n - k) * k) (chartι R (b ∘ σ.val) ≫ toSpec R M k)
  rw [chartι_toSpec,
    HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension ((n - k) * k))]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  let e₀ : Fin (n - k) ⊕ Fin k ≃ Fin n :=
    (finSumFinEquiv (m := n - k) (n := k)).trans (finCongr (Nat.sub_add_cancel hk))
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (e₀ ∘ Sum.inr) σ.val
    (e₀.injective.comp Sum.inr_injective) σ.property
  let e : Fin (n - k) ⊕ Fin k ≃ Fin n := e₀.trans π
  have he : e ∘ Sum.inr = σ.val := funext hπ
  have hbσ : (b.reindex e.symm) ∘ Sum.inr = b ∘ σ.val := by
    ext i
    change (b.reindex e.symm) (Sum.inr i) = b (σ.val i)
    rw [Module.Basis.reindex_apply, Equiv.symm_symm,
      ← Function.comp_apply (f := e) (g := Sum.inr), he]
  rw [← hbσ]
  let α := ChartAlgebra.basisMvPolynomialAlgEquiv (b.reindex e.symm)
  change RingHom.IsStandardSmoothOfRelativeDimension ((n - k) * k)
    (algebraMap R (ChartAlgebra R ((b.reindex e.symm) ∘ Sum.inr)))
  rw [← α.symm.toAlgHom.comp_algebraMap]
  refine RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _ α.symm.toRingEquiv ?_
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  have hcard : Nat.card (Fin (n - k) × Fin k) = (n - k) * k := by simp
  rw [← hcard]
  exact Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R (Fin (n - k) × Fin k)

/-- When `M` admits a finite `R`-basis `b : Module.Basis (Fin n) R M`, the structure morphism
`toSpec R M k : scheme R M k ⟶ Spec (.of R)` is smooth. -/
theorem smooth_toSpec_of_basis (b : Module.Basis (Fin n) R M) :
    Smooth (toSpec R M k) := by
  by_cases hk : k ≤ n
  · have := smoothOfRelativeDimension_toSpec_of_basis b hk
    exact SmoothOfRelativeDimension.smooth ((n - k) * k) (toSpec R M k)
  · have : IsEmpty (scheme R M k) := isEmpty_scheme_of_basis_lt b (Nat.lt_of_not_ge hk)
    refine (Smooth.iff_forall_exists_isStandardSmooth _).mpr fun z ↦ isEmptyElim z

/-- When `M` admits a finite `R`-basis `b : Module.Basis (Fin n) R M`, the structure morphism
`toSpec R M k : scheme R M k ⟶ Spec (.of R)` is flat. -/
theorem flat_toSpec_of_basis (b : Module.Basis (Fin n) R M) :
    AlgebraicGeometry.Flat (toSpec R M k) := by
  have := smooth_toSpec_of_basis (k := k) b
  infer_instance

end FiniteBasisCover

/-! ### 4. Pairwise chart-overlap non-emptiness and integrality over domains -/

section OverlapAndIntegral

universe u v

/-- Over any commutative ring `R`, for any finite `R`-basis `b : Module.Basis (Fin n) R M` and any
two injective maps `σ, τ : Fin k → Fin n`, there exists an explicit `R`-point
`N : G(k, R ⊗[R] M; R)` belonging simultaneously to `chart R (fun i ↦ (1 : R) ⊗ₜ[R] b (σ i))` and
`chart R (fun i ↦ (1 : R) ⊗ₜ[R] b (τ i))`. -/
theorem exists_mem_chart_inter_of_injective {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {k n : ℕ} (b : Module.Basis (Fin n) R M)
    {σ τ : Fin k → Fin n} (hσ : Function.Injective σ) (hτ : Function.Injective τ) :
    ∃ N : G(k, R ⊗[R] M; R),
      N ∈ chart R (fun i ↦ (1 : R) ⊗ₜ[R] b (σ i)) ∩
        chart R (fun i ↦ (1 : R) ⊗ₜ[R] b (τ i)) := by
  classical
  let I : Finset (Fin n) := Finset.univ.image σ
  let J : Finset (Fin n) := Finset.univ.image τ
  have hcardI : I.card = k := by
    rw [Finset.card_image_of_injective _ hσ, Finset.card_fin]
  have hcardJ : J.card = k := by
    rw [Finset.card_image_of_injective _ hτ, Finset.card_fin]
  have hsdiff : (J \ I).card = (I \ J).card := by
    have h1 := Finset.card_sdiff_add_card_inter J I
    have h2 := Finset.card_sdiff_add_card_inter I J
    rw [Finset.inter_comm] at h1
    omega
  let e_sdiff : {x : Fin n // x ∈ J \ I} ≃ {x : Fin n // x ∈ I \ J} :=
    Finset.equivOfCardEq hsdiff
  let toI : {x : Fin n // x ∈ J} → {x : Fin n // x ∈ I} := fun z ↦
    if hzI : z.val ∈ I then ⟨z.val, hzI⟩
    else ⟨(e_sdiff ⟨z.val, Finset.mem_sdiff.mpr ⟨z.property, hzI⟩⟩).val,
      (Finset.mem_sdiff.mp (e_sdiff ⟨z.val, Finset.mem_sdiff.mpr ⟨z.property, hzI⟩⟩).property).1⟩
  have htoI_inj : Function.Injective toI := by
    rintro ⟨x, hxJ⟩ ⟨y, hyJ⟩ hxy
    have hval : (toI ⟨x, hxJ⟩).val = (toI ⟨y, hyJ⟩).val := congrArg Subtype.val hxy
    dsimp only [toI] at hval
    split_ifs at hval with hxI hyI hyI
    · exact Subtype.ext hval
    · exfalso
      have hy_notJ : (e_sdiff ⟨y, Finset.mem_sdiff.mpr ⟨hyJ, hyI⟩⟩).val ∉ J :=
        (Finset.mem_sdiff.mp (e_sdiff ⟨y, Finset.mem_sdiff.mpr ⟨hyJ, hyI⟩⟩).property).2
      exact hy_notJ (hval ▸ hxJ)
    · exfalso
      have hx_notJ : (e_sdiff ⟨x, Finset.mem_sdiff.mpr ⟨hxJ, hxI⟩⟩).val ∉ J :=
        (Finset.mem_sdiff.mp (e_sdiff ⟨x, Finset.mem_sdiff.mpr ⟨hxJ, hxI⟩⟩).property).2
      exact hx_notJ (hval.symm ▸ hyJ)
    · have heq := e_sdiff.injective (Subtype.ext hval)
      exact Subtype.ext (congrArg (fun u : {z : Fin n // z ∈ J \ I} ↦ u.val) heq)
  let eJ : Fin k ≃ {x : Fin n // x ∈ J} :=
    Equiv.ofBijective (fun r ↦ ⟨τ r, Finset.mem_image_of_mem τ (Finset.mem_univ r)⟩)
      ⟨fun r₁ r₂ h ↦ hτ (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨r, rfl⟩⟩
  let eI : Fin k ≃ {x : Fin n // x ∈ I} :=
    Equiv.ofBijective (fun i ↦ ⟨σ i, Finset.mem_image_of_mem σ (Finset.mem_univ i)⟩)
      ⟨fun i₁ i₂ h ↦ hσ (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨i, rfl⟩⟩
  let ρf : Fin k → Fin k := fun r ↦ eI.symm (toI (eJ r))
  have hρ_bij : Function.Bijective ρf := by
    have hinj : Function.Injective ρf := eI.symm.injective.comp (htoI_inj.comp eJ.injective)
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  let ρ : Equiv.Perm (Fin k) := Equiv.ofBijective ρf hρ_bij
  let v : Fin n → (Fin k → R) := fun t ↦
    if htI : t ∈ I then Pi.single (eI.symm ⟨t, htI⟩) 1
    else if htJ : t ∈ J then Pi.single (eI.symm (toI ⟨t, htJ⟩)) 1
    else 0
  let ψ : M →ₗ[R] (Fin k → R) := b.constr ℕ v
  have hψ_σ (i : Fin k) : ψ (b (σ i)) = Pi.single i 1 := by
    rw [Module.Basis.constr_basis]
    have hmem : σ i ∈ I := Finset.mem_image_of_mem σ (Finset.mem_univ i)
    have heI : eI.symm ⟨σ i, hmem⟩ = i := eI.symm_apply_apply i
    simp [v, hmem, heI]
  have hψ_τ (r : Fin k) : ψ (b (τ r)) = Pi.single (ρ r) 1 := by
    rw [Module.Basis.constr_basis]
    have hmemJ : τ r ∈ J := Finset.mem_image_of_mem τ (Finset.mem_univ r)
    by_cases hmemI : τ r ∈ I
    · have hto : toI (eJ r) = ⟨τ r, hmemI⟩ := by
        apply Subtype.ext
        dsimp only [toI]
        split_ifs with hzI
        · rfl
        · exact (hzI hmemI).elim
      have hρ : ρ r = eI.symm ⟨τ r, hmemI⟩ := by
        change eI.symm (toI (eJ r)) = eI.symm ⟨τ r, hmemI⟩
        rw [hto]
      simp [v, hmemI, hρ]
    · have hρ : ρ r = eI.symm (toI ⟨τ r, hmemJ⟩) := rfl
      simp [v, hmemI, hmemJ, hρ]
  let N_sub := (chartBaseChangeEquiv R R (b ∘ σ)).symm ⟨ψ, hψ_σ⟩
  refine ⟨N_sub.val, N_sub.property, ?_⟩
  rw [mem_chart_iff_isUnit_det_chartMatrix N_sub]
  have hmat : chartMatrix N_sub (fun r ↦ (1 : R) ⊗ₜ[R] b (τ r)) =
      Matrix.submatrix (1 : Matrix (Fin k) (Fin k) R) id ρ := by
    ext i r
    have hval : (chartEquiv R _ N_sub).val ((1 : R) ⊗ₜ[R] b (τ r)) = ψ (b (τ r)) := by
      rw [← chartBaseChangeEquiv_apply_apply, Equiv.apply_symm_apply]
    rw [chartMatrix_apply, hval, hψ_τ]
    simp [Matrix.one_apply, Pi.single_apply]
  rw [hmat, Matrix.det_permute', Matrix.det_one, mul_one]
  exact (Units.map (Int.castRingHom R).toMonoidHom (Equiv.Perm.sign ρ)).isUnit

/-- Over a nontrivial commutative ring `R`, for any finite `R`-basis `b : Module.Basis (Fin n) R M`
and any two injective maps `σ, τ : Fin k → Fin n`, the open chart images
`Set.range (chartι R (b ∘ σ))` and `Set.range (chartι R (b ∘ τ))` in `scheme R M k` have nonempty
intersection. -/
theorem nonempty_range_chartι_inter_of_injective {R M : Type u} [CommRing R] [Nontrivial R]
    [AddCommGroup M] [Module R M] {k n : ℕ} (b : Module.Basis (Fin n) R M)
    {σ τ : Fin k → Fin n} (hσ : Function.Injective σ) (hτ : Function.Injective τ) :
    (Set.range (chartι R (b ∘ σ)) ∩ Set.range (chartι R (b ∘ τ))).Nonempty := by
  obtain ⟨N, hNσ, hNτ⟩ := exists_mem_chart_inter_of_injective b hσ hτ
  obtain ⟨p⟩ : Nonempty (Spec (.of R)) := inferInstanceAs (Nonempty (PrimeSpectrum R))
  refine ⟨toSchemeHom N p, ?_, ?_⟩
  · let gσ := (chartHomEquiv R (b ∘ σ) R).symm ⟨N, hNσ⟩
    have h1 : toSchemeHom N =
        Spec.map (CommRingCat.ofHom (gσ : ChartAlgebra R (b ∘ σ) →+* R)) ≫ chartι R (b ∘ σ) := by
      have hN_eq : (chartHomEquiv R (b ∘ σ) R gσ).val = N :=
        congrArg Subtype.val ((chartHomEquiv R (b ∘ σ) R).apply_symm_apply ⟨N, hNσ⟩)
      rw [← hN_eq, toSchemeHom_chartHomEquiv]
    exact ⟨Spec.map (CommRingCat.ofHom (gσ : ChartAlgebra R (b ∘ σ) →+* R)) p,
      (congrArg (fun f : Spec (.of R) ⟶ scheme R M k ↦ f p) h1).symm⟩
  · let gτ := (chartHomEquiv R (b ∘ τ) R).symm ⟨N, hNτ⟩
    have h2 : toSchemeHom N =
        Spec.map (CommRingCat.ofHom (gτ : ChartAlgebra R (b ∘ τ) →+* R)) ≫ chartι R (b ∘ τ) := by
      have hN_eq : (chartHomEquiv R (b ∘ τ) R gτ).val = N :=
        congrArg Subtype.val ((chartHomEquiv R (b ∘ τ) R).apply_symm_apply ⟨N, hNτ⟩)
      rw [← hN_eq, toSchemeHom_chartHomEquiv]
    exact ⟨Spec.map (CommRingCat.ofHom (gτ : ChartAlgebra R (b ∘ τ) →+* R)) p,
      (congrArg (fun f : Spec (.of R) ⟶ scheme R M k ↦ f p) h2).symm⟩

/-- Over an integral domain `R`, if `M` admits a finite `R`-basis `b : Module.Basis (Fin n) R M`
with `k ≤ n`, then the Grassmannian scheme `scheme R M k` is an integral scheme. -/
theorem isIntegral_scheme_of_basis {R M : Type u} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] {k n : ℕ} (b : Module.Basis (Fin n) R M) (hk : k ≤ n) :
    IsIntegral (scheme R M k) := by
  let I := {σ : Fin k → Fin n // Function.Injective σ}
  let σ₀ : Fin k → Fin n := Fin.castLE hk
  have hσ₀ : Function.Injective σ₀ := Fin.castLE_injective hk
  let 𝒰 : (scheme R M k).OpenCover := Scheme.Cover.mkOfCovers I _
    (fun σ ↦ chartι R (b ∘ σ.val)) fun z ↦ by
      obtain ⟨σ, hσ, hz⟩ := exists_injective_mem_range_chartι_basis b z
      exact ⟨⟨σ, hσ⟩, hz⟩
  have hIntChart (σ : I) : IsDomain (ChartAlgebra R (b ∘ σ.val)) := by
    obtain ⟨e, he⟩ := exists_equiv_fin_sub_sum_fin_of_injective σ.property
    have hbσ : (b.reindex e.symm) ∘ Sum.inr = b ∘ σ.val := by
      ext i
      change (b.reindex e.symm) (Sum.inr i) = b (σ.val i)
      rw [Module.Basis.reindex_apply, Equiv.symm_symm,
        ← Function.comp_apply (f := e) (g := Sum.inr), he]
    rw [← hbσ]
    let eR := (ChartAlgebra.basisMvPolynomialAlgEquiv (b.reindex e.symm)).toRingEquiv
    exact eR.toMulEquiv.isDomain (MvPolynomial (Fin (n - k) × Fin k) R)
  have hRedChart (i : 𝒰.I₀) : IsReduced (𝒰.X i) := by
    have := hIntChart i
    exact inferInstanceAs (IsReduced (Spec (.of (ChartAlgebra R (b ∘ i.val)))))
  have hRed : IsReduced (scheme R M k) := IsReduced.of_openCover _ 𝒰
  have hNonempty : Nonempty (scheme R M k) := by
    have := hIntChart ⟨σ₀, hσ₀⟩
    obtain ⟨p⟩ : Nonempty (Spec (.of (ChartAlgebra R (b ∘ σ₀)))) :=
      inferInstanceAs (Nonempty (PrimeSpectrum (ChartAlgebra R (b ∘ σ₀))))
    exact ⟨chartι R (b ∘ σ₀) p⟩
  have hPre : PreirreducibleSpace (scheme R M k) := by
    refine PreirreducibleSpace.of_forall_nonempty_inter fun U V hU hV ⟨zU, hzU⟩ ⟨zV, hzV⟩ ↦ ?_
    obtain ⟨σ, hσ, pU, rfl⟩ := exists_injective_mem_range_chartι_basis b zU
    obtain ⟨τ, hτ, pV, rfl⟩ := exists_injective_mem_range_chartι_basis b zV
    obtain ⟨z₀, ⟨qU, hqU⟩, hz₀τ⟩ := nonempty_range_chartι_inter_of_injective b hσ hτ
    have := hIntChart ⟨σ, hσ⟩
    have : IrreducibleSpace (Spec (.of (ChartAlgebra R (b ∘ σ)))) :=
      inferInstanceAs (IrreducibleSpace (Spec (.of (ChartAlgebra R (b ∘ σ)))))
    have hopen1 : IsOpen ((chartι R (b ∘ σ)) ⁻¹' U) := hU.preimage (chartι R (b ∘ σ)).continuous
    have hopen2 : IsOpen ((chartι R (b ∘ σ)) ⁻¹' Set.range (chartι R (b ∘ τ))) :=
      (chartι R (b ∘ τ)).isOpenEmbedding.isOpen_range.preimage (chartι R (b ∘ σ)).continuous
    obtain ⟨q₁, hq₁U, hq₁τ⟩ := nonempty_preirreducible_inter hopen1 hopen2 ⟨pU, hzU⟩
      ⟨qU, by simpa [hqU] using hz₀τ⟩
    obtain ⟨r₁, hr₁⟩ := hq₁τ
    have := hIntChart ⟨τ, hτ⟩
    have : IrreducibleSpace (Spec (.of (ChartAlgebra R (b ∘ τ)))) :=
      inferInstanceAs (IrreducibleSpace (Spec (.of (ChartAlgebra R (b ∘ τ)))))
    have hopen3 : IsOpen ((chartι R (b ∘ τ)) ⁻¹' U) := hU.preimage (chartι R (b ∘ τ)).continuous
    have hopen4 : IsOpen ((chartι R (b ∘ τ)) ⁻¹' V) := hV.preimage (chartι R (b ∘ τ)).continuous
    obtain ⟨r₂, hr₂U, hr₂V⟩ := nonempty_preirreducible_inter hopen3 hopen4
      ⟨r₁, by simpa [hr₁] using hq₁U⟩ ⟨pV, hzV⟩
    exact ⟨chartι R (b ∘ τ) r₂, hr₂U, hr₂V⟩
  have hIrr : IrreducibleSpace (scheme R M k) :=
    { toPreirreducibleSpace := hPre, toNonempty := hNonempty }
  exact isIntegral_of_irreducibleSpace_of_isReduced (scheme R M k)

/-- Concrete positive witness over `ℤ`: the Grassmannian scheme `scheme ℤ (Fin 4 → ℤ) 2` of rank-`2`
locally free quotients of `ℤ⁴` is an integral scheme. -/
theorem isIntegral_scheme_int_fin_four_two : IsIntegral (scheme ℤ (Fin 4 → ℤ) 2) :=
  isIntegral_scheme_of_basis (Pi.basisFun ℤ (Fin 4)) (by decide)

/-- Concrete rank-bound witness over `ℤ`: the Grassmannian scheme `scheme ℤ (Fin 2 → ℤ) 3` of
rank-`3` locally free quotients of `ℤ²` is empty. -/
theorem isEmpty_scheme_int_fin_two_three : IsEmpty (scheme ℤ (Fin 2 → ℤ) 3) :=
  isEmpty_scheme_of_basis_lt (Pi.basisFun ℤ (Fin 2)) (by decide)

end OverlapAndIntegral

end Module.Grassmannian
