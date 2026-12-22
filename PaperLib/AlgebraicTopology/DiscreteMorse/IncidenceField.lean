module

public import PaperLib.AlgebraicTopology.DiscreteMorse.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare

/-!
# Simplicial Incidence Numbers, Transpose Coboundaries, and Discrete Vector Fields

Simplicial incidence numbers on ordered realization cells over arbitrary unital rings, finitely
supported transpose simplicial coboundaries and concrete simplicial cohomology on finite vertex
sets, and Forman discrete vector fields (factored onto
`PreAbstractSimplicialComplex.DiscreteVectorField`) and critical simplices on abstract simplicial
complexes.

## Main declarations

- `AbstractSimplicialComplex.RealizationCell.incidence`,
  `AbstractSimplicialComplex.RealizationCell.intIncidence`,
  `AbstractSimplicialComplex.RealizationCell.intCast_intIncidence`,
  `AbstractSimplicialComplex.RealizationCell.commute_incidence`,
  `AbstractSimplicialComplex.RealizationCell.intIncidence_eq_one_or_neg_one_of_subset`,
  `AbstractSimplicialComplex.RealizationCell.incidence_mul_self_of_subset`:
  universal integral and ring-valued simplicial incidence numbers, centrality over arbitrary
  unital rings, and unit-square identities on codimension-one subfaces.
- `AbstractSimplicialComplex.finite_face`,
  `AbstractSimplicialComplex.transposeCoboundaryCell`,
  `AbstractSimplicialComplex.transposeCoboundary`,
  `AbstractSimplicialComplex.transposeInCoboundary`,
  `AbstractSimplicialComplex.transposeCoboundary_comp_transposeCoboundary`,
  `AbstractSimplicialComplex.TransposeSimplicialCohomology`,
  `AbstractSimplicialComplex.transposeSimplicialCochainComplex`,
  `AbstractSimplicialComplex.transposeSimplicialCochainComplexCohomologyEquiv`:
  finiteness of faces and cells on finite vertex sets, transpose coboundary operators,
  square-zero coboundary identity, concrete simplicial cohomology modules, and categorical
  cochain-complex cohomology isomorphism.
- `AbstractSimplicialComplex.FacePair`,
  `AbstractSimplicialComplex.IsDiscreteVectorField`,
  `AbstractSimplicialComplex.isDiscreteVectorField_iff_exists_discreteVectorField`,
  `AbstractSimplicialComplex.IsDiscreteVectorField.toDiscreteVectorField`,
  `AbstractSimplicialComplex.IsFieldCritical`,
  `AbstractSimplicialComplex.isFieldCritical_iff_discreteVectorField`,
  `AbstractSimplicialComplex.FieldCriticalCell`,
  `AbstractSimplicialComplex.criticalCellEmptyEquiv`,
  `AbstractSimplicialComplex.exists_nonempty_isDiscreteVectorField_fin_three`,
  `AbstractSimplicialComplex.exists_not_isDiscreteVectorField_fin_three`:
  Forman discrete vector fields (factored onto `PreAbstractSimplicialComplex.DiscreteVectorField`),
  hereditary and pairwise-disjointness properties, critical simplices, empty-field cell equivalence,
  and positive and negative `Fin 3` witnesses.

## References

* Anupam Mondal, Sajal Mukherjee, Pritam Chandra Pramanik, *Cancellation of a critical pair in
  discrete Morse theory and its effect on (co)boundary operators*, arXiv:2502.06520 (2025)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory

universe u v

namespace AbstractSimplicialComplex

/-! ### 1. Simplicial incidence numbers on ordered realization cells -/

namespace RealizationCell

section Incidence

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}

/-- The `R`-valued simplicial incidence number `⟨σ, τ⟩_R` between an ordered `(q + 1)`-simplex
`σ` and an ordered `q`-simplex `τ` of `K`, defined as the coefficient of `τ` in the ordered
simplicial cell boundary `∂_q(σ)`. -/
@[expose] def incidence (R : Type v) [Ring R] {q : ℕ} (σ : K.RealizationCell (q + 1))
    (τ : K.RealizationCell q) : R :=
  TauCeti.OrderedSimplicialChain.boundaryCell R σ τ

/-- Definitional equation for `AbstractSimplicialComplex.RealizationCell.incidence`. -/
theorem incidence_def (R : Type v) [Ring R] {q : ℕ} (σ : K.RealizationCell (q + 1))
    (τ : K.RealizationCell q) :
    σ.incidence R τ = TauCeti.OrderedSimplicialChain.boundaryCell R σ τ :=
  rfl

/-- The universal integral simplicial incidence number `⟨σ, τ⟩_ℤ ∈ {-1, 0, 1}` between an ordered
`(q + 1)`-simplex `σ` and an ordered `q`-simplex `τ` of `K`. -/
@[expose] def intIncidence {q : ℕ} (σ : K.RealizationCell (q + 1)) (τ : K.RealizationCell q) : ℤ :=
  σ.incidence ℤ τ

/-- Definitional equation for `AbstractSimplicialComplex.RealizationCell.intIncidence`. -/
theorem intIncidence_def {q : ℕ} (σ : K.RealizationCell (q + 1)) (τ : K.RealizationCell q) :
    σ.intIncidence τ = σ.incidence ℤ τ :=
  rfl

/-- The `R`-valued incidence number of `σ` with its `j`-th deleted-vertex face `σ.face j` is the
alternating sign `(-1)^j`. -/
@[simp, grind =]
theorem incidence_face (R : Type v) [Ring R] {q : ℕ} (σ : K.RealizationCell (q + 1))
    (j : Fin (q + 2)) :
    σ.incidence R (σ.face j) = (-1 : R) ^ (j : ℕ) :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_face R σ j

/-- The integral incidence number of `σ` with its `j`-th deleted-vertex face `σ.face j` is
`(-1)^j`. -/
@[simp, grind =]
theorem intIncidence_face {q : ℕ} (σ : K.RealizationCell (q + 1)) (j : Fin (q + 2)) :
    σ.intIncidence (σ.face j) = (-1 : ℤ) ^ (j : ℕ) :=
  σ.incidence_face ℤ j

/-- If `τ` is not a subset of `σ`, then the `R`-valued incidence number `⟨σ, τ⟩_R` vanishes. -/
theorem incidence_eq_zero_of_not_subset (R : Type v) [Ring R] {q : ℕ}
    {σ : K.RealizationCell (q + 1)} {τ : K.RealizationCell q} (h : ¬ τ.val.val ⊆ σ.val.val) :
    σ.incidence R τ = 0 :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R σ τ h

/-- If `τ` is not a subset of `σ`, then the integral incidence number `⟨σ, τ⟩_ℤ` vanishes. -/
theorem intIncidence_eq_zero_of_not_subset {q : ℕ}
    {σ : K.RealizationCell (q + 1)} {τ : K.RealizationCell q} (h : ¬ τ.val.val ⊆ σ.val.val) :
    σ.intIncidence τ = 0 :=
  σ.incidence_eq_zero_of_not_subset ℤ h

/-- Over a nontrivial ring `R`, `⟨σ, τ⟩_R ≠ 0` if and only if `τ` is a subface of `σ`. -/
@[simp]
theorem incidence_ne_zero_iff {R : Type v} [Ring R] [Nontrivial R] {q : ℕ}
    {σ : K.RealizationCell (q + 1)} {τ : K.RealizationCell q} :
    σ.incidence R τ ≠ 0 ↔ τ.val.val ⊆ σ.val.val :=
  TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff R σ τ

/-- The integral incidence number `⟨σ, τ⟩_ℤ` is nonzero if and only if `τ` is a subface of `σ`. -/
@[simp, grind =]
theorem intIncidence_ne_zero_iff {q : ℕ} {σ : K.RealizationCell (q + 1)}
    {τ : K.RealizationCell q} :
    σ.intIncidence τ ≠ 0 ↔ τ.val.val ⊆ σ.val.val :=
  σ.incidence_ne_zero_iff (R := ℤ)

/-- Every `R`-valued incidence number is the canonical integer cast of `σ.intIncidence τ`. -/
@[simp, grind =]
theorem intCast_intIncidence (R : Type v) [Ring R] {q : ℕ} (σ : K.RealizationCell (q + 1))
    (τ : K.RealizationCell q) :
    (σ.intIncidence τ : R) = σ.incidence R τ := by
  by_cases h : τ.val.val ⊆ σ.val.val
  · obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset τ).mpr h
    simp
  · rw [σ.intIncidence_eq_zero_of_not_subset h, σ.incidence_eq_zero_of_not_subset R h,
      Int.cast_zero]

/-- Simplicial incidence numbers lie in the center of every unital ring `R`: `σ.incidence R τ`
commutes with every `r : R`. -/
theorem commute_incidence (R : Type v) [Ring R] {q : ℕ} (σ : K.RealizationCell (q + 1))
    (τ : K.RealizationCell q) (r : R) :
    Commute (σ.incidence R τ) r := by
  rw [← σ.intCast_intIncidence R τ]
  exact Int.cast_commute (σ.intIncidence τ) r

/-- Whenever `τ ⊆ σ`, the integral incidence number `σ.intIncidence τ` equals `1` or `-1`. -/
theorem intIncidence_eq_one_or_neg_one_of_subset {q : ℕ} {σ : K.RealizationCell (q + 1)}
    {τ : K.RealizationCell q} (h : τ.val.val ⊆ σ.val.val) :
    σ.intIncidence τ = 1 ∨ σ.intIncidence τ = -1 := by
  obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset τ).mpr h
  rw [intIncidence_face]
  exact neg_one_pow_eq_or ℤ (j : ℕ)

/-- Whenever `τ ⊆ σ`, the incidence number `σ.incidence R τ` squares to `1` in any unital ring
`R`. -/
@[simp, grind =]
theorem incidence_mul_self_of_subset (R : Type v) [Ring R] {q : ℕ}
    {σ : K.RealizationCell (q + 1)} {τ : K.RealizationCell q} (h : τ.val.val ⊆ σ.val.val) :
    σ.incidence R τ * σ.incidence R τ = 1 := by
  rw [← σ.intCast_intIncidence R τ, ← Int.cast_mul]
  rcases σ.intIncidence_eq_one_or_neg_one_of_subset h with h1 | h1 <;> simp [h1]

/-- The `τ`-coordinate of `∂_q(1 · σ)` is `σ.incidence R τ`. -/
theorem boundary_single_one_apply (R : Type v) [Ring R] {q : ℕ}
    (σ : K.RealizationCell (q + 1)) (τ : K.RealizationCell q) :
    TauCeti.OrderedSimplicialChain.boundary R q (Finsupp.single σ 1) τ = σ.incidence R τ := by
  rw [TauCeti.OrderedSimplicialChain.boundary_single_one, incidence_def]

/-- The `τ`-coordinate of `∂_q(r · σ)` equals `r * σ.incidence R τ`. -/
theorem boundary_single_apply (R : Type v) [Ring R] {q : ℕ}
    (σ : K.RealizationCell (q + 1)) (r : R) (τ : K.RealizationCell q) :
    TauCeti.OrderedSimplicialChain.boundary R q (Finsupp.single σ r) τ =
      r * σ.incidence R τ := by
  have hsingle : Finsupp.single σ r = r • Finsupp.single σ (1 : R) := by simp
  rw [hsingle, LinearMap.map_smul, smul_apply, smul_eq_mul,
    σ.boundary_single_one_apply R τ]

/-- Right-multiplied form of `RealizationCell.boundary_single_apply` using centrality of
`σ.incidence R τ`. -/
theorem boundary_single_apply_eq_mul (R : Type v) [Ring R] {q : ℕ}
    (σ : K.RealizationCell (q + 1)) (r : R) (τ : K.RealizationCell q) :
    TauCeti.OrderedSimplicialChain.boundary R q (Finsupp.single σ r) τ =
      σ.incidence R τ * r := by
  rw [σ.boundary_single_apply R r τ, (σ.commute_incidence R τ r).eq]

end Incidence

end RealizationCell

/-! ### 2. Finitely supported ordered coboundary and concrete simplicial cohomology -/

section FiniteTheorems

variable {ι : Type u} [Finite ι]

/-- Every abstract simplicial complex on a `Finite` vertex type has finitely many bundled faces. -/
theorem finite_face (K : AbstractSimplicialComplex ι) : Finite (TauCeti.SetLike.Face K) := by
  let := Fintype.ofFinite ι
  have : Finite (Finset ι) := inferInstance
  exact Subtype.finite

end FiniteTheorems

section TransposeSimplicialCohomology

variable {ι : Type u} [LinearOrder ι]

/-- Transpose coboundary `δ_q(τ) = ∑ σ, ⟨σ, τ⟩_R · σ` of a single ordered `q`-simplex `τ` on an
abstract simplicial complex `K` over a finite vertex type. -/
@[expose] def transposeCoboundaryCell (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] {q : ℕ} (τ : K.RealizationCell q) :
    TauCeti.OrderedSimplicialChain K R (q + 1) := by
  classical
  have := K.finite_realizationCell (q + 1)
  let := Fintype.ofFinite (K.RealizationCell (q + 1))
  exact ∑ σ : K.RealizationCell (q + 1), σ.incidence R τ • Finsupp.single σ 1

/-- Definitional equation for `AbstractSimplicialComplex.transposeCoboundaryCell`. -/
theorem transposeCoboundaryCell_def (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] {q : ℕ} (τ : K.RealizationCell q) :
    K.transposeCoboundaryCell R τ =
      ∑ᶠ σ : K.RealizationCell (q + 1), σ.incidence R τ • Finsupp.single σ 1 := by
  classical
  have := K.finite_realizationCell (q + 1)
  let := Fintype.ofFinite (K.RealizationCell (q + 1))
  exact (finsum_eq_sum_of_fintype _).symm

/-- Given any `Fintype` structure on `K.RealizationCell (q + 1)`, `K.transposeCoboundaryCell R τ`
coincides with the `Finset.univ` sum of `σ.incidence R τ • Finsupp.single σ 1`. -/
theorem transposeCoboundaryCell_eq_sum (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] {q : ℕ} [Fintype (K.RealizationCell (q + 1))]
    (τ : K.RealizationCell q) :
    K.transposeCoboundaryCell R τ =
      ∑ σ : K.RealizationCell (q + 1), σ.incidence R τ • Finsupp.single σ 1 := by
  rw [transposeCoboundaryCell_def, finsum_eq_sum_of_fintype]

/-- The `σ`-coordinate of `K.transposeCoboundaryCell R τ` is the incidence number
`σ.incidence R τ`. -/
@[simp, grind =]
theorem transposeCoboundaryCell_apply (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] {q : ℕ} (τ : K.RealizationCell q)
    (σ : K.RealizationCell (q + 1)) :
    K.transposeCoboundaryCell R τ σ = σ.incidence R τ := by
  classical
  have := K.finite_realizationCell (q + 1)
  let := Fintype.ofFinite (K.RealizationCell (q + 1))
  rw [K.transposeCoboundaryCell_eq_sum R τ, sum_apply, Finset.sum_eq_single σ]
  · simp
  · intro σ' _ hne
    simp [hne]
  · simp

/-- Ordered simplicial coboundary `δ_q : C_q(K; R) →ₗ[R] C_{q + 1}(K; R)`, extended
`R`-linearly from `K.transposeCoboundaryCell R`. -/
@[expose] def transposeCoboundary (K : AbstractSimplicialComplex ι) [Finite ι] (R : Type v) [Ring R]
    (q : ℕ) :
    TauCeti.OrderedSimplicialChain K R q →ₗ[R] TauCeti.OrderedSimplicialChain K R (q + 1) :=
  Finsupp.linearCombination R (K.transposeCoboundaryCell R)

/-- Definitional equation for `AbstractSimplicialComplex.transposeCoboundary`. -/
theorem transposeCoboundary_def (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] (q : ℕ) :
    K.transposeCoboundary R q = Finsupp.linearCombination R (K.transposeCoboundaryCell R) :=
  rfl

/-- Evaluating `K.transposeCoboundary R q` on `Finsupp.single τ 1` recovers
`K.transposeCoboundaryCell R τ`. -/
@[simp]
theorem transposeCoboundary_single_one (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] {q : ℕ} (τ : K.RealizationCell q) :
    K.transposeCoboundary R q (Finsupp.single τ 1) = K.transposeCoboundaryCell R τ := by
  rw [transposeCoboundary_def, Finsupp.linearCombination_single, one_smul]

/-- The `σ`-coordinate of `δ_q(r · τ)` equals `r * σ.incidence R τ`. -/
@[simp, grind =]
theorem transposeCoboundary_single_apply (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] {q : ℕ} (τ : K.RealizationCell q) (r : R)
    (σ : K.RealizationCell (q + 1)) :
    K.transposeCoboundary R q (Finsupp.single τ r) σ = r * σ.incidence R τ := by
  rw [transposeCoboundary_def, Finsupp.linearCombination_single, smul_apply, smul_eq_mul,
    transposeCoboundaryCell_apply]

/-- Right-multiplied form of `transposeCoboundary_single_apply` using centrality of
`σ.incidence R τ`. -/
theorem transposeCoboundary_single_apply_eq_mul (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] {q : ℕ} (τ : K.RealizationCell q) (r : R)
    (σ : K.RealizationCell (q + 1)) :
    K.transposeCoboundary R q (Finsupp.single τ r) σ = σ.incidence R τ * r := by
  rw [K.transposeCoboundary_single_apply R τ r σ, (σ.commute_incidence R τ r).eq]

/-- Coordinate expansion of `K.transposeCoboundary R q c` at `σ : K.RealizationCell (q + 1)` as a
`finsum` over `q`-cells. -/
theorem transposeCoboundary_apply (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] (q : ℕ) (c : TauCeti.OrderedSimplicialChain K R q)
    (σ : K.RealizationCell (q + 1)) :
    K.transposeCoboundary R q c σ = ∑ᶠ τ : K.RealizationCell q, c τ * σ.incidence R τ := by
  classical
  have := K.finite_realizationCell q
  let := Fintype.ofFinite (K.RealizationCell q)
  rw [finsum_eq_sum_of_fintype]
  conv_lhs => rw [← c.sum_single]
  rw [Finsupp.sum, map_sum, sum_apply]
  refine (Finset.sum_subset (Finset.subset_univ c.support) ?_).trans ?_
  · intro τ _ hnot
    rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_zero, map_zero, FunLike.coe_zero,
      Pi.zero_apply]
  · exact Finset.sum_congr rfl fun τ _ ↦ K.transposeCoboundary_single_apply R τ (c τ) σ

private theorem boundary_apply_eq_finsum (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] (q : ℕ) (c : TauCeti.OrderedSimplicialChain K R (q + 1))
    (τ : K.RealizationCell q) :
    TauCeti.OrderedSimplicialChain.boundary R q c τ =
      ∑ᶠ σ : K.RealizationCell (q + 1), c σ * σ.incidence R τ := by
  classical
  have := K.finite_realizationCell (q + 1)
  let := Fintype.ofFinite (K.RealizationCell (q + 1))
  rw [finsum_eq_sum_of_fintype]
  conv_lhs => rw [← c.sum_single]
  rw [Finsupp.sum, map_sum, sum_apply]
  refine (Finset.sum_subset (Finset.subset_univ c.support) ?_).trans ?_
  · intro σ _ hnot
    rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_zero, map_zero, FunLike.coe_zero,
      Pi.zero_apply]
  · exact Finset.sum_congr rfl fun σ _ ↦ σ.boundary_single_apply R (c σ) τ

/-- Incoming ordered coboundary `δ_{\mathrm{in}, q}` in degree `q`: `0` in degree `0` and
`K.transposeCoboundary R m` in degree `m + 1`. -/
@[expose] def transposeInCoboundary (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] :
    (q : ℕ) → K.OrderedPrevChain R q →ₗ[R] TauCeti.OrderedSimplicialChain K R q
  | 0 => 0
  | m + 1 => K.transposeCoboundary R m

/-- Definitional equation for `AbstractSimplicialComplex.transposeInCoboundary`. -/
theorem transposeInCoboundary_def (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] (q : ℕ) :
    K.transposeInCoboundary R q =
      match q with
      | 0 => 0
      | m + 1 => K.transposeCoboundary R m :=
  rfl

/-- In degree `0`, the incoming ordered coboundary `K.transposeInCoboundary R 0` is zero. -/
@[simp, grind =]
theorem transposeInCoboundary_zero (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] :
    K.transposeInCoboundary R 0 = 0 :=
  rfl

/-- In degree `m + 1`, the incoming ordered coboundary equals `K.transposeCoboundary R m`. -/
@[simp, grind =]
theorem transposeInCoboundary_succ (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] (m : ℕ) :
    K.transposeInCoboundary R (m + 1) = K.transposeCoboundary R m :=
  rfl

/-- Square-zero property `δ_{q + 1} ∘ δ_q = 0` of the ordered simplicial coboundary over any
unital ring `R`. -/
@[simp, grind =]
theorem transposeCoboundary_comp_transposeCoboundary (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] (q : ℕ) :
    (K.transposeCoboundary R (q + 1)).comp (K.transposeCoboundary R q) = 0 := by
  refine Finsupp.lhom_ext' fun α ↦ LinearMap.ext_ring <| Finsupp.ext fun γ ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    LinearMap.zero_apply, FunLike.coe_zero, Pi.zero_apply, transposeCoboundary_single_one]
  rw [K.transposeCoboundary_apply R (q + 1) (K.transposeCoboundaryCell R α) γ]
  have hcomm : (∑ᶠ β : K.RealizationCell (q + 1),
        K.transposeCoboundaryCell R α β * γ.incidence R β) =
      ∑ᶠ β : K.RealizationCell (q + 1),
        TauCeti.OrderedSimplicialChain.boundary R (q + 1) (Finsupp.single γ 1) β *
          β.incidence R α := by
    refine finsum_congr fun β ↦ ?_
    rw [transposeCoboundaryCell_apply, γ.boundary_single_one_apply R β,
      (β.commute_incidence R α (γ.incidence R β)).eq]
  rw [hcomm, ← boundary_apply_eq_finsum K R q
    (TauCeti.OrderedSimplicialChain.boundary R (q + 1) (Finsupp.single γ 1)) α]
  have hbb := congrArg (fun f ↦ f (Finsupp.single γ (1 : R)) α)
    (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) R q)
  simpa using hbb

/-- The outgoing coboundary `δ_q` composed with the incoming coboundary `δ_{\mathrm{in}, q}`
vanishes in every degree `q`. -/
@[simp, grind =]
theorem transposeCoboundary_comp_transposeInCoboundary (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] :
    (q : ℕ) → (K.transposeCoboundary R q).comp (K.transposeInCoboundary R q) = 0
  | 0 => LinearMap.comp_zero _
  | q + 1 => K.transposeCoboundary_comp_transposeCoboundary R q

/-- Every `q`-coboundary of `K` lies in the kernel of `K.transposeCoboundary R q`. -/
theorem transposeInCoboundary_le_ker_transposeCoboundary (K : AbstractSimplicialComplex ι)
    [Finite ι] (R : Type v) [Ring R] (q : ℕ) :
    LinearMap.range (K.transposeInCoboundary R q) ≤ LinearMap.ker (K.transposeCoboundary R q) :=
  LinearMap.range_le_ker_iff.mpr (K.transposeCoboundary_comp_transposeInCoboundary R q)

/-- Concrete `q`-th simplicial cohomology module
`H^q(K; R) = \ker δ_q / \mathrm{im} δ_{\mathrm{in}, q}` of `K` over a unital ring `R`. -/
abbrev TransposeSimplicialCohomology (K : AbstractSimplicialComplex ι) [Finite ι] (R : Type v)
    [Ring R] (q : ℕ) : Type (max u v) :=
  LinearMap.ker (K.transposeCoboundary R q) ⧸
    (LinearMap.range (K.transposeInCoboundary R q)).comap
      (LinearMap.ker (K.transposeCoboundary R q)).subtype

/-- Ordered simplicial cochain complex `(C^•(K; R), δ^•)` in `ModuleCat.{max u v} R` associated
to an abstract simplicial complex `K` on a finite linearly ordered vertex type. -/
@[expose] def transposeSimplicialCochainComplex (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] : CochainComplex (ModuleCat.{max u v} R) ℕ :=
  CochainComplex.of
    (fun q ↦ ModuleCat.of R (TauCeti.OrderedSimplicialChain K R q))
    (fun q ↦ ModuleCat.ofHom (K.transposeCoboundary R q))
    fun q ↦ by
      rw [← ModuleCat.ofHom_comp, K.transposeCoboundary_comp_transposeCoboundary R q]
      rfl

/-- The degree-`q` object of `K.transposeSimplicialCochainComplex R` is
`ModuleCat.of R (TauCeti.OrderedSimplicialChain K R q)`. -/
@[simp, grind =]
theorem transposeSimplicialCochainComplex_X (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] (q : ℕ) :
    (K.transposeSimplicialCochainComplex R).X q =
      ModuleCat.of R (TauCeti.OrderedSimplicialChain K R q) :=
  rfl

/-- Differential identification for `K.transposeSimplicialCochainComplex R` in degree `q`. -/
@[simp, grind =]
theorem transposeSimplicialCochainComplex_d (K : AbstractSimplicialComplex ι) [Finite ι]
    (R : Type v) [Ring R] (q : ℕ) :
    (K.transposeSimplicialCochainComplex R).d q (q + 1) =
      ModuleCat.ofHom (K.transposeCoboundary R q) := by
  simp only [transposeSimplicialCochainComplex, CochainComplex.of_d]

/-- Canonical `R`-linear isomorphism between the `q`-th categorical cohomology of
`K.transposeSimplicialCochainComplex R` and the concrete quotient
    `K.TransposeSimplicialCohomology R q`. -/
@[expose] def transposeSimplicialCochainComplexCohomologyEquiv (K : AbstractSimplicialComplex ι)
    [Finite ι] (R : Type v) [Ring R] :
    (q : ℕ) →
      ((K.transposeSimplicialCochainComplex R).homology q : Type (max u v)) ≃ₗ[R]
        K.TransposeSimplicialCohomology R q
  | 0 =>
    let C := K.transposeSimplicialCochainComplex R
    let S' := C.sc' 0 0 1
    let e0 : C.homology 0 ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso
        (C.isoSc' 0 0 1 ((ComplexShape.up ℕ).prev_eq_self' 0 (by simp)) (by simp)) ≪≫
        S'.moduleCatHomologyIso
    have hker : S'.g.hom.ker = LinearMap.ker (K.transposeCoboundary R 0) := by
      ext z
      change (C.d 0 1).hom z = 0 ↔ K.transposeCoboundary R 0 z = 0
      rw [K.transposeSimplicialCochainComplex_d R 0]
      rfl
    let fK : (S'.g.hom.ker : Type (max u v)) ≃ₗ[R]
        LinearMap.ker (K.transposeCoboundary R 0) :=
      LinearEquiv.ofEq _ _ hker
    e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype, transposeInCoboundary_zero, LinearMap.zero_apply]
      have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        have hw' : (C.d 0 0).hom w = x := congrArg Subtype.val hw
        have hy' : x = y := congrArg Subtype.val hxy
        rw [hd0] at hw'
        exact ⟨0, by rw [← hy', ← hw']; rfl⟩
      · rintro ⟨_, rfl⟩
        exact ⟨0, ⟨0, rfl⟩, rfl⟩))
  | q + 1 =>
    let C := K.transposeSimplicialCochainComplex R
    let S' := C.sc' q (q + 1) (q + 2)
    let e0 : C.homology (q + 1) ≅ S'.moduleCatLeftHomologyData.H :=
      ShortComplex.homologyMapIso (C.isoSc' q (q + 1) (q + 2) (by simp) (by simp)) ≪≫
        S'.moduleCatHomologyIso
    have hker : S'.g.hom.ker = LinearMap.ker (K.transposeCoboundary R (q + 1)) := by
      ext z
      change (C.d (q + 1) (q + 2)).hom z = 0 ↔ K.transposeCoboundary R (q + 1) z = 0
      rw [K.transposeSimplicialCochainComplex_d R (q + 1)]
      rfl
    let fK : (S'.g.hom.ker : Type (max u v)) ≃ₗ[R]
        LinearMap.ker (K.transposeCoboundary R (q + 1)) :=
      LinearEquiv.ofEq _ _ hker
    e0.toLinearEquiv.trans (Submodule.Quotient.equiv _ _ fK (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
        Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨x, _⟩, ⟨w, hw⟩, hxy⟩
        let w' : K.OrderedPrevChain R (q + 1) := w
        refine ⟨w', ?_⟩
        have hw' : (C.d q (q + 1)).hom w = x := congrArg Subtype.val hw
        have hy' : x = y := congrArg Subtype.val hxy
        change K.transposeCoboundary R q w = y
        rw [← hy', ← hw', K.transposeSimplicialCochainComplex_d R q]
        rfl
      · rintro ⟨u, hu⟩
        let u' : (K.transposeSimplicialCochainComplex R).X q := u
        refine ⟨⟨y, hker ▸ hy⟩, ⟨u', Subtype.ext ?_⟩, rfl⟩
        change (C.d q (q + 1)).hom u' = y
        rw [K.transposeSimplicialCochainComplex_d R q]
        exact hu))

end TransposeSimplicialCohomology

/-! ### 3. Discrete vector fields, critical simplices, and `Fin 3` witnesses -/

section DiscreteVectorFields

variable {ι : Type u}

/-- Ordered pair `(α, β)` of nonempty bundled faces of an abstract simplicial complex `K`. -/
abbrev FacePair (K : AbstractSimplicialComplex ι) : Type u :=
  TauCeti.SetLike.Face K × TauCeti.SetLike.Face K

/-- Forman discrete vector field on an abstract simplicial complex `K`: a set `V` of face pairs
`(α, β)` whose image in `Finset ι × Finset ι` forms a `DiscreteVectorField` on
`K.toPreAbstractSimplicialComplex` (equivalently, `α ⊆ β` with `|β| = |α| + 1` for every
`(α, β) ∈ V` and every face `γ` of `K` appears in at most one pair of `V`). -/
def IsDiscreteVectorField (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) : Prop :=
  ∃ W : K.toPreAbstractSimplicialComplex.DiscreteVectorField,
    W.pairs = (fun p : K.FacePair ↦ (p.1.val, p.2.val)) '' V

/-- Characterization of `K.IsDiscreteVectorField V` as existence of a `DiscreteVectorField` on
`K.toPreAbstractSimplicialComplex` with matching pair set. -/
theorem isDiscreteVectorField_iff_exists_discreteVectorField
    (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) :
    K.IsDiscreteVectorField V ↔
      ∃ W : K.toPreAbstractSimplicialComplex.DiscreteVectorField,
        W.pairs = (fun p : K.FacePair ↦ (p.1.val, p.2.val)) '' V :=
  Iff.rfl

/-- Extract the underlying `PreAbstractSimplicialComplex.DiscreteVectorField` from a proof of
`K.IsDiscreteVectorField V`. -/
def IsDiscreteVectorField.toDiscreteVectorField {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} (hV : K.IsDiscreteVectorField V) :
    K.toPreAbstractSimplicialComplex.DiscreteVectorField :=
  hV.choose

/-- The pair set of `hV.toDiscreteVectorField` is the image of `V` under coercion to
`Finset ι × Finset ι`. -/
@[simp, grind =]
theorem IsDiscreteVectorField.toDiscreteVectorField_pairs {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} (hV : K.IsDiscreteVectorField V) :
    hV.toDiscreteVectorField.pairs = (fun p : K.FacePair ↦ (p.1.val, p.2.val)) '' V :=
  hV.choose_spec

/-- Pair membership in `hV.toDiscreteVectorField` coincides with membership in `V`. -/
theorem IsDiscreteVectorField.mem_toDiscreteVectorField_iff {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} (hV : K.IsDiscreteVectorField V) {α β : TauCeti.SetLike.Face K} :
    (α.val, β.val) ∈ hV.toDiscreteVectorField ↔ (α, β) ∈ V := by
  rw [PreAbstractSimplicialComplex.DiscreteVectorField.mem_def, hV.toDiscreteVectorField_pairs]
  refine ⟨?_, fun h ↦ ⟨(α, β), h, rfl⟩⟩
  rintro ⟨⟨p1, p2⟩, hp, hpeq⟩
  have h1 : p1 = α := Subtype.ext (congrArg Prod.fst hpeq)
  have h2 : p2 = β := Subtype.ext (congrArg Prod.snd hpeq)
  rw [← h1, ← h2]
  exact hp

/-- Characterization of `K.IsDiscreteVectorField V`: codimension-one face inclusion on every pair
and at-most-one incident pair in `V` per face of `K`. -/
@[simp, grind =]
theorem isDiscreteVectorField_iff {K : AbstractSimplicialComplex ι} {V : Set K.FacePair} :
    K.IsDiscreteVectorField V ↔
      (∀ p ∈ V, p.1.val ⊆ p.2.val ∧ p.2.val.card = p.1.val.card + 1) ∧
        ∀ γ : TauCeti.SetLike.Face K, {p ∈ V | p.1 = γ ∨ p.2 = γ}.Subsingleton := by
  constructor
  · rintro ⟨W, hW⟩
    refine ⟨fun p hp ↦ ?_, fun γ p₁ hp₁ p₂ hp₂ ↦ ?_⟩
    · have hmem : (p.1.val, p.2.val) ∈ W := by
        rw [PreAbstractSimplicialComplex.DiscreteVectorField.mem_def, hW]
        exact ⟨p, hp, rfl⟩
      exact ⟨(W.ssubset_of_mem hmem).subset, W.card_eq_succ hmem⟩
    · have hm₁ : (p₁.1.val, p₁.2.val) ∈ W := by
        rw [PreAbstractSimplicialComplex.DiscreteVectorField.mem_def, hW]
        exact ⟨p₁, hp₁.1, rfl⟩
      have hm₂ : (p₂.1.val, p₂.2.val) ∈ W := by
        rw [PreAbstractSimplicialComplex.DiscreteVectorField.mem_def, hW]
        exact ⟨p₂, hp₂.1, rfl⟩
      have hor : p₁.1.val = p₂.1.val ∨ p₁.1.val = p₂.2.val ∨ p₁.2.val = p₂.1.val ∨
          p₁.2.val = p₂.2.val := by
        rcases hp₁.2 with h₁ | h₁ <;> rcases hp₂.2 with h₂ | h₂
        · exact Or.inl (congrArg Subtype.val (h₁.trans h₂.symm))
        · exact Or.inr (Or.inl (congrArg Subtype.val (h₁.trans h₂.symm)))
        · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val (h₁.trans h₂.symm))))
        · exact Or.inr (Or.inr (Or.inr (congrArg Subtype.val (h₁.trans h₂.symm))))
      obtain ⟨h1, h2⟩ := W.unique_mem hm₁ hm₂ hor
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  · rintro ⟨hmem, huniq⟩
    refine ⟨PreAbstractSimplicialComplex.DiscreteVectorField.ofPairs
      ((fun p : K.FacePair ↦ (p.1.val, p.2.val)) '' V) ?_ ?_, rfl⟩
    · rintro q ⟨p, hp, rfl⟩
      exact ⟨p.2.property, hmem p hp⟩
    · rintro q₁ ⟨p₁, hp₁, rfl⟩ q₂ ⟨p₂, hp₂, rfl⟩ hor
      have heq : p₁ = p₂ := by
        rcases hor with h | h | h | h
        · exact huniq p₁.1 ⟨hp₁, Or.inl rfl⟩ ⟨hp₂, Or.inl (Subtype.ext h.symm)⟩
        · exact huniq p₁.1 ⟨hp₁, Or.inl rfl⟩ ⟨hp₂, Or.inr (Subtype.ext h.symm)⟩
        · exact huniq p₁.2 ⟨hp₁, Or.inr rfl⟩ ⟨hp₂, Or.inl (Subtype.ext h.symm)⟩
        · exact huniq p₁.2 ⟨hp₁, Or.inr rfl⟩ ⟨hp₂, Or.inr (Subtype.ext h.symm)⟩
      subst heq; rfl

/-- Definitional characterization of `AbstractSimplicialComplex.IsDiscreteVectorField`. -/
theorem isDiscreteVectorField_def (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) :
    K.IsDiscreteVectorField V ↔
      (∀ p ∈ V, p.1.val ⊆ p.2.val ∧ p.2.val.card = p.1.val.card + 1) ∧
        ∀ γ : TauCeti.SetLike.Face K, {p ∈ V | p.1 = γ ∨ p.2 = γ}.Subsingleton :=
  isDiscreteVectorField_iff

/-- The empty set of face pairs is a discrete vector field on `K`. -/
theorem isDiscreteVectorField_empty (K : AbstractSimplicialComplex ι) :
    K.IsDiscreteVectorField ∅ :=
  ⟨PreAbstractSimplicialComplex.DiscreteVectorField.empty K.toPreAbstractSimplicialComplex, by
    simp [PreAbstractSimplicialComplex.DiscreteVectorField.empty]⟩

/-- Every subset of a discrete vector field on `K` is a discrete vector field on `K`. -/
theorem IsDiscreteVectorField.mono {K : AbstractSimplicialComplex ι} {V V' : Set K.FacePair}
    (hV : K.IsDiscreteVectorField V) (hsub : V' ⊆ V) :
    K.IsDiscreteVectorField V' := by
  have h := isDiscreteVectorField_iff.mp hV
  exact isDiscreteVectorField_iff.mpr
    ⟨fun p hp ↦ h.1 p (hsub hp),
     fun γ _ hx _ hy ↦ h.2 γ ⟨hsub hx.1, hx.2⟩ ⟨hsub hy.1, hy.2⟩⟩

/-- For `(α, β) ∈ V` in a discrete vector field `V`, `α` is a subset of `β`. -/
theorem IsDiscreteVectorField.subset_of_mem {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} (hV : K.IsDiscreteVectorField V) {α β : TauCeti.SetLike.Face K}
    (hp : (α, β) ∈ V) :
    α.val ⊆ β.val :=
  (hV.toDiscreteVectorField.ssubset_of_mem (hV.mem_toDiscreteVectorField_iff.mpr hp)).subset

/-- For `(α, β) ∈ V` in a discrete vector field `V`, `|β| = |α| + 1`. -/
theorem IsDiscreteVectorField.card_snd_of_mem {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} (hV : K.IsDiscreteVectorField V) {α β : TauCeti.SetLike.Face K}
    (hp : (α, β) ∈ V) :
    β.val.card = α.val.card + 1 :=
  hV.toDiscreteVectorField.card_eq_succ (hV.mem_toDiscreteVectorField_iff.mpr hp)

/-- For `(α, β) ∈ V` in a discrete vector field `V`, `α` is a strict subset of `β`. -/
theorem IsDiscreteVectorField.ssubset_of_mem {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} (hV : K.IsDiscreteVectorField V) {α β : TauCeti.SetLike.Face K}
    (hp : (α, β) ∈ V) :
    α.val ⊂ β.val :=
  hV.toDiscreteVectorField.ssubset_of_mem (hV.mem_toDiscreteVectorField_iff.mpr hp)

/-- No pair `(α, β)` in a discrete vector field `V` has equal endpoints. -/
theorem IsDiscreteVectorField.fst_ne_snd_of_mem {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} (hV : K.IsDiscreteVectorField V) {α β : TauCeti.SetLike.Face K}
    (hp : (α, β) ∈ V) :
    α ≠ β :=
  fun h ↦ PreAbstractSimplicialComplex.DiscreteVectorField.ne_of_mem
    (hV.mem_toDiscreteVectorField_iff.mpr hp) (congrArg Subtype.val h)

/-- Lower-face uniqueness in a discrete vector field: `(α, β₁) ∈ V` and `(α, β₂) ∈ V` imply
`β₁ = β₂`. -/
theorem IsDiscreteVectorField.eq_of_mem_left {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} (hV : K.IsDiscreteVectorField V) {α β₁ β₂ : TauCeti.SetLike.Face K}
    (h₁ : (α, β₁) ∈ V) (h₂ : (α, β₂) ∈ V) :
    β₁ = β₂ :=
  Subtype.ext (PreAbstractSimplicialComplex.DiscreteVectorField.snd_unique
    (hV.mem_toDiscreteVectorField_iff.mpr h₁) (hV.mem_toDiscreteVectorField_iff.mpr h₂))

/-- Upper-face uniqueness in a discrete vector field: `(α₁, β) ∈ V` and `(α₂, β) ∈ V` imply
`α₁ = α₂`. -/
theorem IsDiscreteVectorField.eq_of_mem_right {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} (hV : K.IsDiscreteVectorField V) {α₁ α₂ β : TauCeti.SetLike.Face K}
    (h₁ : (α₁, β) ∈ V) (h₂ : (α₂, β) ∈ V) :
    α₁ = α₂ :=
  Subtype.ext (PreAbstractSimplicialComplex.DiscreteVectorField.fst_unique
    (hV.mem_toDiscreteVectorField_iff.mpr h₁) (hV.mem_toDiscreteVectorField_iff.mpr h₂))

/-- In a discrete vector field `V`, a face `γ` appearing as an upper face `(α, γ) ∈ V` cannot
appear as a lower face `(γ, β) ∈ V`. -/
theorem IsDiscreteVectorField.not_mem_left_of_mem_right {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} (hV : K.IsDiscreteVectorField V) {α γ β : TauCeti.SetLike.Face K}
    (hright : (α, γ) ∈ V) :
    (γ, β) ∉ V := fun hleft ↦
  PreAbstractSimplicialComplex.DiscreteVectorField.fst_ne_snd_of_mem
    (hV.mem_toDiscreteVectorField_iff.mpr hleft)
    (hV.mem_toDiscreteVectorField_iff.mpr hright) rfl

/-- In a discrete vector field `V`, a face `γ` appearing as a lower face `(γ, β) ∈ V` cannot
appear as an upper face `(α, γ) ∈ V`. -/
theorem IsDiscreteVectorField.not_mem_right_of_mem_left {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} (hV : K.IsDiscreteVectorField V) {γ β α : TauCeti.SetLike.Face K}
    (hleft : (γ, β) ∈ V) :
    (α, γ) ∉ V := fun hright ↦
  hV.not_mem_left_of_mem_right hright hleft

/-- Every pair `(α, β)` of a discrete vector field on `K` lifts to realization cells in
consecutive dimensions `k` and `k + 1`. -/
theorem IsDiscreteVectorField.exists_realizationCell_of_mem {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} (hV : K.IsDiscreteVectorField V) {α β : TauCeti.SetLike.Face K}
    (hp : (α, β) ∈ V) :
    ∃ (k : ℕ) (α' : K.RealizationCell k) (β' : K.RealizationCell (k + 1)),
      α'.val = α ∧ β'.val = β := by
  have hpos : 0 < α.val.card := Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem α.property)
  have hcard := hV.card_snd_of_mem hp
  refine ⟨α.val.card - 1, ⟨α, by omega⟩, ⟨β, by omega⟩, rfl, rfl⟩

/-- A face `γ` of `K` is `V`-critical if `γ` appears neither as the lower face nor as the upper
face of any pair in `V`. -/
@[expose] def IsFieldCritical (K : AbstractSimplicialComplex ι) (V : Set K.FacePair)
    (γ : TauCeti.SetLike.Face K) : Prop :=
  (∀ β, (γ, β) ∉ V) ∧ (∀ α, (α, γ) ∉ V)

/-- Definitional characterization of `AbstractSimplicialComplex.IsFieldCritical`. -/
theorem isFieldCritical_def (K : AbstractSimplicialComplex ι) (V : Set K.FacePair)
    (γ : TauCeti.SetLike.Face K) :
    K.IsFieldCritical V γ ↔ (∀ β, (γ, β) ∉ V) ∧ (∀ α, (α, γ) ∉ V) :=
  Iff.rfl

/-- Characterization of `K.IsFieldCritical V γ`: no pair in `V` has `γ` as first or second
component. -/
@[simp, grind =]
theorem isFieldCritical_iff {K : AbstractSimplicialComplex ι} {V : Set K.FacePair}
    {γ : TauCeti.SetLike.Face K} :
    K.IsFieldCritical V γ ↔ (∀ β, (γ, β) ∉ V) ∧ (∀ α, (α, γ) ∉ V) :=
  Iff.rfl

/-- Compatibility bridge: `K.IsFieldCritical V γ` coincides with
`PreAbstractSimplicialComplex.DiscreteVectorField.IsCritical` on `hV.toDiscreteVectorField`. -/
theorem isFieldCritical_iff_discreteVectorField {K : AbstractSimplicialComplex ι}
    {V : Set K.FacePair} (hV : K.IsDiscreteVectorField V) (γ : TauCeti.SetLike.Face K) :
    K.IsFieldCritical V γ ↔ hV.toDiscreteVectorField.IsCritical γ.val := by
  rw [isFieldCritical_iff,
    PreAbstractSimplicialComplex.DiscreteVectorField.isCritical_iff_forall_ne]
  have hγK : γ.val ∈ K.toPreAbstractSimplicialComplex := γ.property
  have hpair_iff : (∀ α β, (α, β) ∈ hV.toDiscreteVectorField → γ.val ≠ α ∧ γ.val ≠ β) ↔
      (∀ β, (γ, β) ∉ V) ∧ ∀ α, (α, γ) ∉ V := by
    constructor
    · intro h
      refine ⟨fun β hγβ ↦ ?_, fun α hαγ ↦ ?_⟩
      · exact (h γ.val β.val (hV.mem_toDiscreteVectorField_iff.mpr hγβ)).1 rfl
      · exact (h α.val γ.val (hV.mem_toDiscreteVectorField_iff.mpr hαγ)).2 rfl
    · rintro ⟨h1, h2⟩ α β hab
      rw [PreAbstractSimplicialComplex.DiscreteVectorField.mem_def,
        hV.toDiscreteVectorField_pairs] at hab
      obtain ⟨⟨p1, p2⟩, hp, hpeq⟩ := hab
      have hfst : p1.val = α := congrArg Prod.fst hpeq
      have hsnd : p2.val = β := congrArg Prod.snd hpeq
      refine ⟨fun hγα ↦ h1 p2 ?_, fun hγβ ↦ h2 p1 ?_⟩
      · have hp1 : p1 = γ := Subtype.ext (hfst.trans hγα.symm)
        rw [← hp1]; exact hp
      · have hp2 : p2 = γ := Subtype.ext (hsnd.trans hγβ.symm)
        rw [← hp2]; exact hp
  have hempty : (∅, γ.val) ∉ hV.toDiscreteVectorField := by
    intro h0
    rw [PreAbstractSimplicialComplex.DiscreteVectorField.mem_def,
      hV.toDiscreteVectorField_pairs] at h0
    obtain ⟨p, _, hpeq⟩ := h0
    have hne : p.1.val.Nonempty := K.isRelLowerSet_faces.prop_of_mem p.1.property
    exact hne.ne_empty (congrArg Prod.fst hpeq)
  refine ⟨fun h ↦ ⟨hγK, Or.inl (hpair_iff.mpr h)⟩, fun ⟨_, h⟩ ↦ ?_⟩
  exact hpair_iff.mp (h.resolve_right hempty)

/-- Every face of `K` is critical with respect to the empty discrete vector field `∅`. -/
theorem isFieldCritical_empty (K : AbstractSimplicialComplex ι) (γ : TauCeti.SetLike.Face K) :
    K.IsFieldCritical ∅ γ :=
  ⟨fun _ h ↦ h, fun _ h ↦ h⟩

/-- Antitonicity of criticality: if `γ` is `V`-critical and `V' ⊆ V`, then `γ` is
`V'`-critical. -/
theorem IsFieldCritical.anti {K : AbstractSimplicialComplex ι} {V V' : Set K.FacePair}
    {γ : TauCeti.SetLike.Face K} (h : K.IsFieldCritical V γ) (hsub : V' ⊆ V) :
    K.IsFieldCritical V' γ :=
  ⟨fun β hβ ↦ h.1 β (hsub hβ), fun α hα ↦ h.2 α (hsub hα)⟩

/-- A `V`-critical face `γ` never occurs as the lower face of a pair in `V`. -/
theorem IsFieldCritical.not_mem_left {K : AbstractSimplicialComplex ι} {V : Set K.FacePair}
    {γ β : TauCeti.SetLike.Face K} (h : K.IsFieldCritical V γ) :
    (γ, β) ∉ V :=
  h.1 β

/-- A `V`-critical face `γ` never occurs as the upper face of a pair in `V`. -/
theorem IsFieldCritical.not_mem_right {K : AbstractSimplicialComplex ι} {V : Set K.FacePair}
    {γ α : TauCeti.SetLike.Face K} (h : K.IsFieldCritical V γ) :
    (α, γ) ∉ V :=
  h.2 α

/-- The type `\mathrm{Crit}_q^V(K)` of `V`-critical `q`-dimensional realization cells of `K`. -/
abbrev FieldCriticalCell (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) (q : ℕ) : Type u :=
  {c : K.RealizationCell q // K.IsFieldCritical V c.val}

/-- Canonical bijection `\mathrm{Crit}_q^\emptyset(K) ≃ \mathcal{C}_q(K)` forgetting vacuous
`∅`-criticality. -/
@[expose] def criticalCellEmptyEquiv (K : AbstractSimplicialComplex ι) (q : ℕ) :
    K.FieldCriticalCell ∅ q ≃ K.RealizationCell q where
  toFun c := c.val
  invFun c := ⟨c, K.isFieldCritical_empty c.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `K.criticalCellEmptyEquiv q` projects a critical cell onto its underlying realization
cell. -/
@[simp, grind =]
theorem criticalCellEmptyEquiv_apply (K : AbstractSimplicialComplex ι) (q : ℕ)
    (c : K.FieldCriticalCell ∅ q) :
    K.criticalCellEmptyEquiv q c = c.val :=
  rfl

/-- Applying `(K.criticalCellEmptyEquiv q).symm` equips a realization cell with `∅`-criticality. -/
@[simp, grind =]
theorem criticalCellEmptyEquiv_symm_apply (K : AbstractSimplicialComplex ι) (q : ℕ)
    (c : K.RealizationCell q) :
    (K.criticalCellEmptyEquiv q).symm c = ⟨c, K.isFieldCritical_empty c.val⟩ :=
  rfl

end DiscreteVectorFields

section FinThreeWitnesses

/-- Positive witness on `Fin 3`: the full `2`-simplex `⊤` admits a nonempty discrete vector field
(given by the three-pair collapsing matching `{({0}, {0, 1}), ({1}, {1, 2}), ({0, 2}, {0, 1, 2})}`
with unique critical simplex `{2}`). -/
theorem exists_nonempty_isDiscreteVectorField_fin_three :
    ∃ V : Set (⊤ : AbstractSimplicialComplex (Fin 3)).FacePair,
      V.Nonempty ∧ (⊤ : AbstractSimplicialComplex (Fin 3)).IsDiscreteVectorField V := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  let f0 : TauCeti.SetLike.Face K :=
    ⟨{0}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩
  let f1 : TauCeti.SetLike.Face K :=
    ⟨{1}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩
  let f01 : TauCeti.SetLike.Face K :=
    ⟨{0, 1}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩
  let f12 : TauCeti.SetLike.Face K :=
    ⟨{1, 2}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩
  let f02 : TauCeti.SetLike.Face K :=
    ⟨{0, 2}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩
  let f012 : TauCeti.SetLike.Face K :=
    ⟨{0, 1, 2}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩
  let V : Set K.FacePair := {(f0, f01), (f1, f12), (f02, f012)}
  refine ⟨V, ⟨(f0, f01), by simp [V]⟩, isDiscreteVectorField_iff.mpr ⟨?_, ?_⟩⟩
  · rintro p (rfl | rfl | rfl) <;> refine ⟨by decide, by decide⟩
  · intro γ p₁ hp₁ p₂ hp₂
    rcases hp₁ with ⟨rfl | rfl | rfl, h₁ | h₁⟩ <;>
      rcases hp₂ with ⟨rfl | rfl | rfl, h₂ | h₂⟩ <;>
       first
      | rfl
      | (exfalso
         have hval : _ = _ := congrArg Subtype.val (h₁.trans h₂.symm)
         revert hval
         decide)

/-- Negative witness on `Fin 3`: the overlapping two-pair codimension-one family
`{({0}, {0, 1}), ({0}, {0, 2})}` on `⊤` satisfies codimension-one face inclusion on every pair
but fails `IsDiscreteVectorField` because `{0}` belongs to two distinct pairs. -/
theorem exists_not_isDiscreteVectorField_fin_three :
    ∃ V : Set (⊤ : AbstractSimplicialComplex (Fin 3)).FacePair,
      (∀ p ∈ V, p.1.val ⊆ p.2.val ∧ p.2.val.card = p.1.val.card + 1) ∧
        ¬ (⊤ : AbstractSimplicialComplex (Fin 3)).IsDiscreteVectorField V := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊤
  let f0 : TauCeti.SetLike.Face K :=
    ⟨{0}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩
  let f01 : TauCeti.SetLike.Face K :=
    ⟨{0, 1}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩
  let f02 : TauCeti.SetLike.Face K :=
    ⟨{0, 2}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (by decide)⟩
  let V : Set K.FacePair := {(f0, f01), (f0, f02)}
  refine ⟨V, ?_, fun hV ↦ ?_⟩
  · rintro p (rfl | rfl) <;> exact ⟨by decide, by decide⟩
  · have heq : f01 = f02 :=
      hV.eq_of_mem_left (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hval : ({0, 1} : Finset (Fin 3)) = {0, 2} := congrArg Subtype.val heq
    revert hval
    decide

end FinThreeWitnesses

end AbstractSimplicialComplex
