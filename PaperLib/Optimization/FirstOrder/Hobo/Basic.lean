module

public import PaperLib.Optimization.Combinatorial.ManyBodyExpansion.Mobius
public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fintype.Powerset

/-!
# Higher-Order Binary Optimization, Hammer–Rudeanu Multilinearization, and Degree Theory

Algebraic and optimization foundations for Higher-Order Binary Optimization (HOBO) over finite
variable sets, built on `PaperLib.UnitCommitment.IsBinaryVec`, Boolean-lattice Möbius inversion
(`PaperLib.Optimization.ManyBodyExpansion.clusterTerm`), `Optimization.Qubo.binaryAncillaVal`, and
`MvPolynomial`. Covers multilinear pseudo-Boolean polynomials, subset indicators, Hammer–Rudeanu
representation and uniqueness over arbitrary commutative rings, exact multilinear degree and
constant-offset splitting, binary-ancilla digit injectivity over characteristic-zero semirings,
multivariate polynomial multilinearization, and `Fin 3` cubic and degree-collapse benchmarks.

## Main declarations

- **Pseudo-Boolean polynomials and indicators** (`Optimization.Hobo`): `evalPseudoBoolean`,
  `evalPseudoBoolean_eq_sum_card`, `binaryIndicator`, `isBinaryVec_binaryIndicator`,
  `eq_binaryIndicator_filter_of_isBinaryVec`, `evalPseudoBoolean_binaryIndicator`.
- **Hammer–Rudeanu representation and uniqueness**: `mobiusCoeffs`,
  `evalPseudoBoolean_mobiusCoeffs`, `mobiusCoeffs_evalPseudoBoolean`,
  `evalPseudoBoolean_eq_on_binary_iff`.
- **Order bounds, multilinear degree, minimization, and offset splitting**: `IsOrderBounded`,
  `pseudoBooleanDeg`, `pseudoBooleanDeg_le_card_univ`, `pseudoBooleanDeg_neg`,
  `pseudoBooleanDeg_add_le`, `pseudoBooleanDeg_le_iff`, `le_pseudoBooleanDeg_of_ne_zero`,
  `pseudoBooleanDeg_eq_of_ne_zero_of_isOrderBounded`, `IsHOBOMinSol`,
  `exists_isBinaryVec_forall_evalPseudoBoolean_le`, `exists_isHOBOMinSol`, `hoboOffset`,
  `hoboZeroConst`, `evalPseudoBoolean_eq_hoboZeroConst_add_offset`,
  `evalPseudoBoolean_hoboZeroConst_eq_sum_Icc`, `pseudoBooleanDeg_hoboZeroConst`,
  `isBinaryVec_forall_evalPseudoBoolean_hoboZeroConst_le_iff`, `isHOBOMinSol_hoboZeroConst_iff`.
- **Multivariate polynomial multilinearization**: `isBinaryVec_pow_eq`,
  `prod_pow_eq_prod_support_of_isBinaryVec`, `mvPolyToPseudoBoolean`, `mvPolyToPseudoBoolean_add`,
  `mvPolyToPseudoBoolean_neg`, `mvPolyToPseudoBoolean_sub`, `mvPolyToPseudoBoolean_smul`,
  `mvPolyToPseudoBoolean_empty`, `evalPseudoBoolean_mvPolyToPseudoBoolean`,
  `eq_mvPolyToPseudoBoolean_iff`, `mvPolyToPseudoBoolean_eq_mobiusCoeffs`,
  `isOrderBounded_mvPolyToPseudoBoolean_totalDegree`,
  `isOrderBounded_mvPolyToPseudoBoolean_of_totalDegree_le`,
  `pseudoBooleanDeg_mvPolyToPseudoBoolean_le_totalDegree`.
- **Binary-ancilla uniqueness and `Fin 3` benchmarks**: `sum_two_pow_mul_eq_iff_of_isBinaryVec`,
  `exists_isBinaryVec_sum_two_pow_mul_eq_natCast_iff`,
  `existsUnique_isBinaryVec_sum_two_pow_mul_eq_natCast`, `binaryAncillaVal_eq_iff_of_isBinaryVec`,
  `existsUnique_isBinaryVec_binaryAncillaVal_eq`, `cubicFin3Coeffs`,
  `pseudoBooleanDeg_cubicFin3Coeffs`, `not_isOrderBounded_two_cubicFin3Coeffs`,
  `benchmarkCubicFin3Coeffs`, `pseudoBooleanDeg_benchmarkCubicFin3Coeffs`,
  `evalPseudoBoolean_benchmarkCubicFin3Coeffs_one`, `isHOBOMinSol_benchmarkCubicFin3Coeffs_iff`,
  `quarticFin3MvPoly`, `exampleDegFiveFin3MvPoly`, `totalDegree_exampleDegFiveFin3MvPoly`,
  `pseudoBooleanDeg_mvPolyToPseudoBoolean_exampleDegFiveFin3MvPoly`,
  `exampleCollapseZeroFin3MvPoly`, `totalDegree_exampleCollapseZeroFin3MvPoly`,
  `mvPolyToPseudoBoolean_exampleCollapseZeroFin3MvPoly`,
  `pseudoBooleanDeg_mvPolyToPseudoBoolean_exampleCollapseZeroFin3MvPoly`.
-/

@[expose] public section

namespace Optimization.Hobo

/-! ### Pseudo-Boolean multilinear polynomials and subset indicators -/

section EvalPseudoBoolean
variable {V R : Type*} [Fintype V] [CommRing R]

/-- Evaluates the pseudo-Boolean multilinear polynomial with subset-monomial coefficients
`c : Finset V → R` at `x : V → R` via `∑ S : Finset V, c S * ∏ v ∈ S, x v`. -/
def evalPseudoBoolean (c : Finset V → R) (x : V → R) : R := ∑ S : Finset V, c S * ∏ v ∈ S, x v

/-- Definitional expansion of `evalPseudoBoolean`. -/
theorem evalPseudoBoolean_def (c : Finset V → R) (x : V → R) :
    evalPseudoBoolean c x = ∑ S : Finset V, c S * ∏ v ∈ S, x v := rfl

/-- Evaluating a pseudo-Boolean multilinear polynomial at `0` recovers the empty-set coefficient
`c ∅`. -/
@[simp, grind =]
theorem evalPseudoBoolean_zero (c : Finset V → R) : evalPseudoBoolean c 0 = c ∅ := by
  rw [evalPseudoBoolean_def, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hne
    obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hne
    rw [Finset.prod_eq_zero hv rfl, mul_zero]
  · simp

/-- The zero coefficient family evaluates identically to `0`. -/
@[simp] theorem evalPseudoBoolean_zero_coeffs (x : V → R) :
    evalPseudoBoolean (0 : Finset V → R) x = 0 := by simp [evalPseudoBoolean_def]

/-- `evalPseudoBoolean` is additive in the coefficient family. -/
@[simp] theorem evalPseudoBoolean_add (c₁ c₂ : Finset V → R) (x : V → R) :
    evalPseudoBoolean (c₁ + c₂) x = evalPseudoBoolean c₁ x + evalPseudoBoolean c₂ x := by
  simp only [evalPseudoBoolean_def, Pi.add_apply, right_distrib, Finset.sum_add_distrib]

/-- `evalPseudoBoolean` commutes with negation of the coefficient family. -/
@[simp] theorem evalPseudoBoolean_neg (c : Finset V → R) (x : V → R) :
    evalPseudoBoolean (-c) x = -evalPseudoBoolean c x := by
  simp only [evalPseudoBoolean_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- `evalPseudoBoolean` commutes with subtraction of coefficient families. -/
@[simp] theorem evalPseudoBoolean_sub (c₁ c₂ : Finset V → R) (x : V → R) :
    evalPseudoBoolean (c₁ - c₂) x = evalPseudoBoolean c₁ x - evalPseudoBoolean c₂ x := by
  simp only [evalPseudoBoolean_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- `evalPseudoBoolean` commutes with scalar multiplication of the coefficient family. -/
@[simp] theorem evalPseudoBoolean_smul {M : Type*} [DistribSMul M R] [IsScalarTower M R R]
    (r : M) (c : Finset V → R) (x : V → R) :
    evalPseudoBoolean (r • c) x = r • evalPseudoBoolean c x := by
  rw [evalPseudoBoolean_def, evalPseudoBoolean_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun S _ ↦ smul_mul_assoc r (c S) _

/-- Evaluating a single subset-monomial indicator `fun S ↦ if S = S₀ then r else 0` yields
`r * ∏ v ∈ S₀, x v`. -/
@[simp] theorem evalPseudoBoolean_ite_eq [DecidableEq V] (S₀ : Finset V) (r : R) (x : V → R) :
    evalPseudoBoolean (fun S ↦ if S = S₀ then r else 0) x = r * ∏ v ∈ S₀, x v := by
  rw [evalPseudoBoolean_def, Finset.sum_eq_single S₀] <;> simp +contextual

/-- Graded `k`-body decomposition of `evalPseudoBoolean c x` by subset cardinality
`0 ≤ k ≤ Fintype.card V`. -/
theorem evalPseudoBoolean_eq_sum_card (c : Finset V → R) (x : V → R) :
    evalPseudoBoolean c x = ∑ k ∈ Finset.range (Fintype.card V + 1),
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ S.card = k), c S * ∏ v ∈ S, x v := by
  rw [evalPseudoBoolean_def, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ S)))]

end EvalPseudoBoolean

section BinaryIndicator
variable {V R : Type*}

/-- Characteristic `{0, 1}`-valued vector of a finite subset `A : Finset V`, taking value `1` on
`A` and `0` outside `A`. -/
noncomputable def binaryIndicator [Zero R] [One R] (A : Finset V) : V → R := by
  classical exact fun v ↦ if v ∈ A then 1 else 0

/-- Definitional expansion of `binaryIndicator` under explicit decidable equality on `V`. -/
theorem binaryIndicator_def [DecidableEq V] [Zero R] [One R] (A : Finset V) :
    binaryIndicator (R := R) A = fun v ↦ if v ∈ A then 1 else 0 := by
  unfold binaryIndicator; ext v; congr!

/-- The subset indicator of the empty set is the zero vector. -/
@[simp] theorem binaryIndicator_empty [Zero R] [One R] :
    binaryIndicator (∅ : Finset V) = (0 : V → R) := by ext v; simp [binaryIndicator]

/-- `binaryIndicator A` evaluates to `1` at every `v ∈ A`. -/
@[simp] theorem binaryIndicator_apply_of_mem [Zero R] [One R] {A : Finset V} {v : V}
    (hv : v ∈ A) : binaryIndicator (R := R) A v = 1 := by simp [binaryIndicator, hv]

/-- `binaryIndicator A` evaluates to `0` at every `v ∉ A`. -/
@[simp] theorem binaryIndicator_apply_of_notMem [Zero R] [One R] {A : Finset V} {v : V}
    (hv : v ∉ A) : binaryIndicator (R := R) A v = 0 := by simp [binaryIndicator, hv]

/-- Every subset indicator `binaryIndicator A` is a binary vector. -/
theorem isBinaryVec_binaryIndicator [Zero R] [One R] (A : Finset V) :
    PaperLib.UnitCommitment.IsBinaryVec (binaryIndicator (R := R) A) :=
  (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun v ↦ by
    classical
    by_cases hv : v ∈ A
    · exact Or.inr (binaryIndicator_apply_of_mem hv)
    · exact Or.inl (binaryIndicator_apply_of_notMem hv)

/-- Over any zero-one carrier, every binary vector `x : V → R` coincides with the subset indicator
of `{v | x v = 1}`. -/
theorem eq_binaryIndicator_filter_of_isBinaryVec [Fintype V] [Zero R] [One R] [DecidableEq R]
    {x : V → R} (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    x = binaryIndicator (Finset.univ.filter fun v ↦ x v = 1) := by
  ext v
  by_cases h1 : x v = 1
  · rw [h1, binaryIndicator_apply_of_mem (by simp [h1])]
  · rw [((PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx v).resolve_right h1,
      binaryIndicator_apply_of_notMem (by simp [h1])]

/-- Evaluating `evalPseudoBoolean c` at `binaryIndicator A` sums `c S` over all subsets `S ⊆ A`. -/
@[simp] theorem evalPseudoBoolean_binaryIndicator [Fintype V] [CommRing R]
    (c : Finset V → R) (A : Finset V) :
    evalPseudoBoolean c (binaryIndicator A) = ∑ S ∈ A.powerset, c S := by
  classical
  rw [evalPseudoBoolean_def]
  have hterm : ∀ S : Finset V,
      c S * (∏ v ∈ S, binaryIndicator (R := R) A v) = if S ⊆ A then c S else 0 := fun S ↦ by
    by_cases hSA : S ⊆ A
    · simp [Finset.prod_eq_one fun v hv ↦ binaryIndicator_apply_of_mem (hSA hv), hSA]
    · obtain ⟨v, hvS, hvA⟩ := Finset.not_subset.mp hSA
      simp [Finset.prod_eq_zero hvS (binaryIndicator_apply_of_notMem hvA), hSA]
  simp_rw [hterm, ← Finset.sum_filter, Finset.filter_subset_univ]

end BinaryIndicator

/-! ### Hammer–Rudeanu representation and uniqueness -/

section HammerRudeanu
variable {V R : Type*}

/-- Hammer–Rudeanu Möbius coefficients of `f : (V → R) → R`, defined at `S : Finset V` as the
Boolean-lattice cluster term of `T ↦ f (binaryIndicator T)`. -/
noncomputable def mobiusCoeffs [CommRing R] (f : (V → R) → R) (S : Finset V) : R :=
  PaperLib.Optimization.ManyBodyExpansion.clusterTerm (fun T ↦ f (binaryIndicator T)) S

/-- Definitional expansion of `mobiusCoeffs`. -/
theorem mobiusCoeffs_def [CommRing R] (f : (V → R) → R) (S : Finset V) :
    mobiusCoeffs f S =
      PaperLib.Optimization.ManyBodyExpansion.clusterTerm (fun T ↦ f (binaryIndicator T)) S := rfl

/-- At the empty set `∅`, `mobiusCoeffs f ∅` evaluates `f` at the zero vector `0`. -/
@[simp] theorem mobiusCoeffs_empty [CommRing R] (f : (V → R) → R) : mobiusCoeffs f ∅ = f 0 := by
  rw [mobiusCoeffs_def, PaperLib.Optimization.ManyBodyExpansion.clusterTerm_empty,
    binaryIndicator_empty]

/-- **Hammer–Rudeanu Multilinear Representation**: for any `f : (V → R) → R` over an arbitrary
commutative ring `R`, `evalPseudoBoolean (mobiusCoeffs f)` agrees with `f` on every binary vector
`x : V → R`. -/
theorem evalPseudoBoolean_mobiusCoeffs [Fintype V] [CommRing R] (f : (V → R) → R) {x : V → R}
    (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    evalPseudoBoolean (mobiusCoeffs f) x = f x := by
  classical
  rw [eq_binaryIndicator_filter_of_isBinaryVec hx, evalPseudoBoolean_binaryIndicator]
  simp_rw [mobiusCoeffs_def]
  exact PaperLib.Optimization.ManyBodyExpansion.sum_clusterTerm_powerset
    (fun T ↦ f (binaryIndicator T)) _

/-- **Hammer–Rudeanu Coefficient Recovery**: the Möbius coefficients of `evalPseudoBoolean c`
recover `c` identically over any commutative ring `R`. -/
@[simp] theorem mobiusCoeffs_evalPseudoBoolean [Fintype V] [CommRing R] (c : Finset V → R) :
    mobiusCoeffs (evalPseudoBoolean c) = c := by
  classical
  ext S
  have hfun : (fun T : Finset V ↦ evalPseudoBoolean c (binaryIndicator T)) =
      PaperLib.Optimization.ManyBodyExpansion.restrictedSum Finset.univ id c := by
    ext T
    rw [evalPseudoBoolean_binaryIndicator,
      PaperLib.Optimization.ManyBodyExpansion.restrictedSum_def]
    congr 1; ext U; simp
  rw [mobiusCoeffs_def, hfun, PaperLib.Optimization.ManyBodyExpansion.clusterTerm_restrictedSum]
  have hfilt : (Finset.univ : Finset (Finset V)).filter (fun U ↦ id U = S) = {S} := by ext U; simp
  rw [hfilt, Finset.sum_singleton]

/-- **Hammer–Rudeanu Uniqueness**: two pseudo-Boolean multilinear coefficient families over an
arbitrary commutative ring `R` agree on all binary vectors `x : V → R` if and only if they are
equal. -/
theorem evalPseudoBoolean_eq_on_binary_iff [Fintype V] [CommRing R] (c₁ c₂ : Finset V → R) :
    (∀ x : V → R, PaperLib.UnitCommitment.IsBinaryVec x →
      evalPseudoBoolean c₁ x = evalPseudoBoolean c₂ x) ↔ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, by rintro rfl _ _; rfl⟩
  rw [← mobiusCoeffs_evalPseudoBoolean c₁, ← mobiusCoeffs_evalPseudoBoolean c₂]
  ext S; rw [mobiusCoeffs_def, mobiusCoeffs_def]; congr 1; ext T
  exact h (binaryIndicator T) (isBinaryVec_binaryIndicator T)

end HammerRudeanu

/-! ### Order bounds, exact multilinear degree, HOBO minimization, and offset splitting -/

section OrderAndDegree
variable {V R : Type*}

/-- Predicate asserting that `c : Finset V → R` has no nonzero monomials of cardinality strictly
greater than `d`. -/
def IsOrderBounded [Zero R] (d : ℕ) (c : Finset V → R) : Prop :=
  ∀ S : Finset V, d < S.card → c S = 0

/-- Definitional expansion of `IsOrderBounded`. -/
theorem isOrderBounded_def [Zero R] (d : ℕ) (c : Finset V → R) :
    IsOrderBounded d c = (∀ S : Finset V, d < S.card → c S = 0) := rfl

@[simp, grind =] lemma isOrderBounded_iff [Zero R] (d : ℕ) (c : Finset V → R) :
    IsOrderBounded d c ↔ ∀ S : Finset V, d < S.card → c S = 0 := Iff.rfl

/-- Monotonicity of `IsOrderBounded` in the degree bound `d`. -/
theorem IsOrderBounded.mono [Zero R] {d₁ d₂ : ℕ} {c : Finset V → R}
    (h : IsOrderBounded d₁ c) (hd : d₁ ≤ d₂) : IsOrderBounded d₂ c :=
  fun S hS ↦ h S (lt_of_le_of_lt hd hS)

/-- The zero coefficient family is order-bounded at every degree `d`. -/
theorem isOrderBounded_zero_coeffs [Zero R] (d : ℕ) : IsOrderBounded d (0 : Finset V → R) :=
  fun _ _ ↦ rfl

/-- `IsOrderBounded d` is closed under addition of coefficient families. -/
theorem IsOrderBounded.add [AddZeroClass R] {d : ℕ} {c₁ c₂ : Finset V → R}
    (h₁ : IsOrderBounded d c₁) (h₂ : IsOrderBounded d c₂) : IsOrderBounded d (c₁ + c₂) :=
  fun S hS ↦ by simp [h₁ S hS, h₂ S hS]

/-- `IsOrderBounded d` is closed under negation of coefficient families. -/
theorem IsOrderBounded.neg [SubtractionMonoid R] {d : ℕ} {c : Finset V → R}
    (h : IsOrderBounded d c) : IsOrderBounded d (-c) := fun S hS ↦ by simp [h S hS]

/-- `IsOrderBounded d` is closed under subtraction of coefficient families. -/
theorem IsOrderBounded.sub [SubtractionMonoid R] {d : ℕ} {c₁ c₂ : Finset V → R}
    (h₁ : IsOrderBounded d c₁) (h₂ : IsOrderBounded d c₂) : IsOrderBounded d (c₁ - c₂) :=
  fun S hS ↦ by simp [h₁ S hS, h₂ S hS]

/-- `IsOrderBounded d` is closed under scalar multiplication. -/
theorem IsOrderBounded.smul {M : Type*} [Zero R] [SMulZeroClass M R] {d : ℕ}
    {c : Finset V → R} (r : M) (h : IsOrderBounded d c) : IsOrderBounded d (r • c) :=
  fun S hS ↦ by simp [h S hS]

/-- Every coefficient family over a finite variable set `V` is order-bounded by `Fintype.card V`. -/
theorem isOrderBounded_card_univ [Fintype V] [Zero R] (c : Finset V → R) :
    IsOrderBounded (Fintype.card V) c :=
  fun S hS ↦ absurd (Finset.card_le_univ S) (not_le_of_gt hS)

/-- Exact multilinear degree of `c : Finset V → R`, defined as the supremum of `S.card` over all
`S` with `c S ≠ 0` (taking value `0` on the zero family). -/
noncomputable def pseudoBooleanDeg [Fintype V] [Zero R] (c : Finset V → R) : ℕ := by
  classical exact (Finset.univ.filter (fun S : Finset V ↦ c S ≠ 0)).sup Finset.card

/-- Definitional expansion of `pseudoBooleanDeg` under explicit decidable equality on `R`. -/
theorem pseudoBooleanDeg_def [Fintype V] [Zero R] [DecidableEq R] (c : Finset V → R) :
    pseudoBooleanDeg c = (Finset.univ.filter (fun S : Finset V ↦ c S ≠ 0)).sup Finset.card := by
  unfold pseudoBooleanDeg; congr!

/-- The zero coefficient family has multilinear degree `0`. -/
@[simp] theorem pseudoBooleanDeg_zero [Fintype V] [Zero R] :
    pseudoBooleanDeg (0 : Finset V → R) = 0 := by classical rw [pseudoBooleanDeg_def]; simp

/-- `pseudoBooleanDeg c ≤ d` holds if and only if `c` is order-bounded by `d`. -/
theorem pseudoBooleanDeg_le_iff [Fintype V] [Zero R] {c : Finset V → R} {d : ℕ} :
    pseudoBooleanDeg c ≤ d ↔ IsOrderBounded d c := by
  classical
  rw [pseudoBooleanDeg_def, Finset.sup_le_iff, isOrderBounded_iff]
  refine ⟨fun h S hS ↦ ?_, fun h S hS ↦ ?_⟩
  · by_contra hne
    exact absurd (h S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hne⟩)) (not_le_of_gt hS)
  · by_contra hlt
    exact (Finset.mem_filter.mp hS).2 (h S (not_le.mp hlt))

/-- Any subset `S` with `c S ≠ 0` has cardinality at most `pseudoBooleanDeg c`. -/
theorem le_pseudoBooleanDeg_of_ne_zero [Fintype V] [Zero R] {c : Finset V → R} {S : Finset V}
    (hS : c S ≠ 0) : S.card ≤ pseudoBooleanDeg c := by
  classical
  rw [pseudoBooleanDeg_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- If `c` is order-bounded by `S.card` and `c S ≠ 0`, then `pseudoBooleanDeg c = S.card`. -/
theorem pseudoBooleanDeg_eq_of_ne_zero_of_isOrderBounded [Fintype V] [Zero R]
    {c : Finset V → R} {S : Finset V} (hb : IsOrderBounded S.card c) (hS : c S ≠ 0) :
    pseudoBooleanDeg c = S.card :=
  le_antisymm (pseudoBooleanDeg_le_iff.mpr hb) (le_pseudoBooleanDeg_of_ne_zero hS)

/-- The multilinear degree of any coefficient family on `V` is at most `Fintype.card V`. -/
theorem pseudoBooleanDeg_le_card_univ [Fintype V] [Zero R] (c : Finset V → R) :
    pseudoBooleanDeg c ≤ Fintype.card V :=
  pseudoBooleanDeg_le_iff.mpr (isOrderBounded_card_univ c)

/-- Negating a coefficient family preserves its exact multilinear degree. -/
@[simp] theorem pseudoBooleanDeg_neg [Fintype V] [SubtractionMonoid R] (c : Finset V → R) :
    pseudoBooleanDeg (-c) = pseudoBooleanDeg c := by classical simp [pseudoBooleanDeg_def]

/-- Multilinear degree is subadditive under addition of coefficient families:
`pseudoBooleanDeg (c₁ + c₂) ≤ max (pseudoBooleanDeg c₁) (pseudoBooleanDeg c₂)`. -/
theorem pseudoBooleanDeg_add_le [Fintype V] [AddZeroClass R] (c₁ c₂ : Finset V → R) :
    pseudoBooleanDeg (c₁ + c₂) ≤ max (pseudoBooleanDeg c₁) (pseudoBooleanDeg c₂) :=
  pseudoBooleanDeg_le_iff.mpr <|
    ((pseudoBooleanDeg_le_iff.mp (le_max_left _ _)).add
      (pseudoBooleanDeg_le_iff.mp (le_max_right _ _)))

end OrderAndDegree

section MinimizationAndOffset
variable {V R : Type*}

/-- Predicate asserting that `x : V → ℝ` is a global minimizer of `evalPseudoBoolean c` over the
binary hypercube `{0, 1}^V`. -/
def IsHOBOMinSol [Fintype V] (c : Finset V → ℝ) (x : V → ℝ) : Prop :=
  PaperLib.UnitCommitment.IsBinaryVec x ∧
    ∀ x', PaperLib.UnitCommitment.IsBinaryVec x' →
      evalPseudoBoolean c x ≤ evalPseudoBoolean c x'

/-- Definitional expansion of `IsHOBOMinSol`. -/
theorem isHOBOMinSol_def [Fintype V] (c : Finset V → ℝ) (x : V → ℝ) :
    IsHOBOMinSol c x = (PaperLib.UnitCommitment.IsBinaryVec x ∧
      ∀ x', PaperLib.UnitCommitment.IsBinaryVec x' →
        evalPseudoBoolean c x ≤ evalPseudoBoolean c x') := rfl

@[simp, grind =] lemma isHOBOMinSol_iff [Fintype V] (c : Finset V → ℝ) (x : V → ℝ) :
    IsHOBOMinSol c x ↔ PaperLib.UnitCommitment.IsBinaryVec x ∧
      ∀ x', PaperLib.UnitCommitment.IsBinaryVec x' →
        evalPseudoBoolean c x ≤ evalPseudoBoolean c x' :=
  Iff.rfl

/-- Every HOBO minimizer is a binary vector. -/
theorem IsHOBOMinSol.isBinaryVec [Fintype V] {c : Finset V → ℝ} {x : V → ℝ}
    (h : IsHOBOMinSol c x) : PaperLib.UnitCommitment.IsBinaryVec x := h.1

/-- Every HOBO minimizer achieves objective value at most that of any binary vector. -/
theorem IsHOBOMinSol.le_of_isBinaryVec [Fintype V] {c : Finset V → ℝ} {x x' : V → ℝ}
    (h : IsHOBOMinSol c x) (hx' : PaperLib.UnitCommitment.IsBinaryVec x') :
    evalPseudoBoolean c x ≤ evalPseudoBoolean c x' := h.2 x' hx'

/-- Over any commutative ring `R` equipped with a linear order, every pseudo-Boolean polynomial on
a finite variable set `V` attains a global minimum over `{0, 1}^V`. -/
theorem exists_isBinaryVec_forall_evalPseudoBoolean_le
    [Fintype V] [CommRing R] [LinearOrder R] (c : Finset V → R) :
    ∃ x : V → R, PaperLib.UnitCommitment.IsBinaryVec x ∧
      ∀ x', PaperLib.UnitCommitment.IsBinaryVec x' →
        evalPseudoBoolean c x ≤ evalPseudoBoolean c x' := by
  have hfin : {x : V → R | PaperLib.UnitCommitment.IsBinaryVec x}.Finite :=
    PaperLib.UnitCommitment.finite_isBinaryVec
  have hne : hfin.toFinset.Nonempty :=
    hfin.toFinset_nonempty.mpr ⟨0, PaperLib.UnitCommitment.isBinaryVec_zero⟩
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image hfin.toFinset (evalPseudoBoolean c) hne
  exact ⟨x, hfin.mem_toFinset.mp hx, fun x' hx' ↦ hmin x' (hfin.mem_toFinset.mpr hx')⟩

/-- Every finite-dimensional HOBO objective admits a global binary minimizer. -/
theorem exists_isHOBOMinSol [Fintype V] (c : Finset V → ℝ) : ∃ x, IsHOBOMinSol c x :=
  exists_isBinaryVec_forall_evalPseudoBoolean_le c

/-- Constant (`0`-body) offset `c ∅` of a pseudo-Boolean coefficient family `c : Finset V → R`. -/
def hoboOffset (c : Finset V → R) : R := c ∅

/-- Definitional expansion of `hoboOffset`. -/
theorem hoboOffset_def (c : Finset V → R) : hoboOffset c = c ∅ := rfl

@[simp, grind =] lemma hoboOffset_apply (c : Finset V → R) : hoboOffset c = c ∅ := rfl

/-- The constant offset `hoboOffset c` equals `evalPseudoBoolean c 0`. -/
theorem hoboOffset_eq_eval_zero [Fintype V] [CommRing R] (c : Finset V → R) :
    hoboOffset c = evalPseudoBoolean c 0 := by simp

/-- Homogeneous (constant-free) part of `c : Finset V → R`, replacing `c ∅` by `0` and preserving
all nonempty-subset coefficients. -/
noncomputable def hoboZeroConst [Zero R] (c : Finset V → R) : Finset V → R := by
  classical exact fun S ↦ if S = ∅ then 0 else c S

/-- Definitional expansion of `hoboZeroConst` under explicit decidable equality on `V`. -/
theorem hoboZeroConst_def [DecidableEq V] [Zero R] (c : Finset V → R) :
    hoboZeroConst c = fun S ↦ if S = ∅ then 0 else c S := by
  unfold hoboZeroConst; ext S; congr!

/-- At the empty set, `hoboZeroConst c` vanishes. -/
@[simp] theorem hoboZeroConst_empty [Zero R] (c : Finset V → R) : hoboZeroConst c ∅ = 0 := by
  classical rw [hoboZeroConst_def]; simp

/-- On every nonempty subset `S`, `hoboZeroConst c S` agrees with `c S`. -/
theorem hoboZeroConst_of_nonempty [Zero R] (c : Finset V → R) {S : Finset V} (hS : S.Nonempty) :
    hoboZeroConst c S = c S := by classical rw [hoboZeroConst_def]; simp [hS.ne_empty]

/-- Evaluating `hoboZeroConst c` at `0` yields `0`. -/
theorem evalPseudoBoolean_hoboZeroConst_zero [Fintype V] [CommRing R] (c : Finset V → R) :
    evalPseudoBoolean (hoboZeroConst c) 0 = 0 := by simp

/-- Constant-offset decomposition: `evalPseudoBoolean c x` splits into
`evalPseudoBoolean (hoboZeroConst c) x + hoboOffset c`. -/
theorem evalPseudoBoolean_eq_hoboZeroConst_add_offset [Fintype V] [CommRing R]
    (c : Finset V → R) (x : V → R) :
    evalPseudoBoolean c x = evalPseudoBoolean (hoboZeroConst c) x + hoboOffset c := by
  classical
  have hc := (Finset.add_sum_erase Finset.univ (fun S ↦ c S * ∏ v ∈ S, x v)
    (Finset.mem_univ (∅ : Finset V))).symm
  have hz := (Finset.add_sum_erase Finset.univ (fun S ↦ hoboZeroConst c S * ∏ v ∈ S, x v)
    (Finset.mem_univ (∅ : Finset V))).symm
  have hrest : (∑ S ∈ Finset.univ.erase ∅, c S * ∏ v ∈ S, x v) =
      ∑ S ∈ Finset.univ.erase ∅, hoboZeroConst c S * ∏ v ∈ S, x v :=
    Finset.sum_congr rfl fun S hS ↦ by
      rw [hoboZeroConst_of_nonempty c (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hS).1)]
  rw [evalPseudoBoolean_def, evalPseudoBoolean_def, hc, hz, hrest, Finset.prod_empty, mul_one,
    hoboZeroConst_empty, zero_mul, zero_add, hoboOffset_apply, add_comm]

/-- Graded `k`-body decomposition of `evalPseudoBoolean (hoboZeroConst c) x` over nonempty
interaction orders `1 ≤ k ≤ Fintype.card V`. -/
theorem evalPseudoBoolean_hoboZeroConst_eq_sum_Icc [Fintype V] [CommRing R]
    (c : Finset V → R) (x : V → R) :
    evalPseudoBoolean (hoboZeroConst c) x = ∑ k ∈ Finset.Icc 1 (Fintype.card V),
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ S.card = k), c S * ∏ v ∈ S, x v := by
  have hrange : Finset.range (Fintype.card V + 1) = insert 0 (Finset.Icc 1 (Fintype.card V)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [evalPseudoBoolean_eq_sum_card, hrange, Finset.sum_insert (by simp)]
  have h0 : (∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ S.card = 0),
      hoboZeroConst c S * ∏ v ∈ S, x v) = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by
      rw [Finset.card_eq_zero.mp (Finset.mem_filter.mp hS).2, hoboZeroConst_empty, zero_mul]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun S hS ↦ ?_
  have hk1 := (Finset.mem_Icc.mp hk).1
  have hSk := (Finset.mem_filter.mp hS).2
  exact congrArg (· * _) (hoboZeroConst_of_nonempty c (Finset.card_pos.mp (by omega)))

/-- Zeroing the constant offset preserves any order bound `IsOrderBounded d`. -/
theorem IsOrderBounded.hoboZeroConst [Zero R] {d : ℕ} {c : Finset V → R}
    (h : IsOrderBounded d c) : IsOrderBounded d (Optimization.Hobo.hoboZeroConst c) := by
  classical
  intro S hS; rw [hoboZeroConst_def]; by_cases heq : S = ∅ <;> simp [heq, h S hS]

/-- Zeroing the constant offset preserves the exact multilinear degree. -/
@[simp] theorem pseudoBooleanDeg_hoboZeroConst [Fintype V] [Zero R] (c : Finset V → R) :
    pseudoBooleanDeg (hoboZeroConst c) = pseudoBooleanDeg c := by
  refine le_antisymm
    (pseudoBooleanDeg_le_iff.mpr (pseudoBooleanDeg_le_iff.mp le_rfl).hoboZeroConst)
    (pseudoBooleanDeg_le_iff.mpr fun S hS ↦ ?_)
  rw [← hoboZeroConst_of_nonempty c (Finset.card_pos.mp (Nat.zero_lt_of_lt hS))]
  exact (pseudoBooleanDeg_le_iff.mp le_rfl) S hS

/-- Over any ordered commutative ring `R`, global binary minimizers of `hoboZeroConst c` coincide
with global binary minimizers of `c`. -/
theorem isBinaryVec_forall_evalPseudoBoolean_hoboZeroConst_le_iff
    [Fintype V] [CommRing R] [PartialOrder R] [IsOrderedRing R]
    (c : Finset V → R) (x : V → R) :
    (PaperLib.UnitCommitment.IsBinaryVec x ∧
      ∀ x', PaperLib.UnitCommitment.IsBinaryVec x' →
        evalPseudoBoolean (hoboZeroConst c) x ≤ evalPseudoBoolean (hoboZeroConst c) x') ↔
    (PaperLib.UnitCommitment.IsBinaryVec x ∧
      ∀ x', PaperLib.UnitCommitment.IsBinaryVec x' →
        evalPseudoBoolean c x ≤ evalPseudoBoolean c x') := by
  refine and_congr_right' (forall_congr' fun x' ↦ imp_congr_right fun _ ↦ ?_)
  rw [evalPseudoBoolean_eq_hoboZeroConst_add_offset c x,
    evalPseudoBoolean_eq_hoboZeroConst_add_offset c x', add_le_add_iff_right]

/-- Removing the constant offset `hoboOffset c` leaves the set of global binary minimizers
unchanged. -/
theorem isHOBOMinSol_hoboZeroConst_iff [Fintype V] (c : Finset V → ℝ) (x : V → ℝ) :
    IsHOBOMinSol (hoboZeroConst c) x ↔ IsHOBOMinSol c x :=
  isBinaryVec_forall_evalPseudoBoolean_hoboZeroConst_le_iff c x

end MinimizationAndOffset

/-! ### Multilinearization of `MvPolynomial V R` -/

section BinaryIdempotence
variable {V R : Type*}

/-- Every coordinate of a binary vector `x : V → R` over a monoid with zero satisfies
`x v ^ k = x v` for all `1 ≤ k`. -/
theorem isBinaryVec_pow_eq [MonoidWithZero R] {x : V → R}
    (hx : PaperLib.UnitCommitment.IsBinaryVec x) (v : V) {k : ℕ} (hk : 1 ≤ k) :
    x v ^ k = x v := by
  rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx v with h0 | h1
  · rw [h0, zero_pow (Nat.one_le_iff_ne_zero.mp hk)]
  · rw [h1, one_pow]

/-- On any binary vector `x : V → R` over a commutative monoid with zero, every monomial product
`∏ v ∈ α.support, x v ^ α v` collapses to the squarefree product `∏ v ∈ α.support, x v`. -/
theorem prod_pow_eq_prod_support_of_isBinaryVec [CommMonoidWithZero R] {x : V → R}
    (hx : PaperLib.UnitCommitment.IsBinaryVec x) (α : V →₀ ℕ) :
    (∏ v ∈ α.support, x v ^ α v) = ∏ v ∈ α.support, x v :=
  Finset.prod_congr rfl fun v hv ↦
    isBinaryVec_pow_eq hx v (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv))
end BinaryIdempotence

section MvPolynomialMultilinearization
variable {V R : Type*} [CommRing R]

/-- Multilinearizes a multivariate polynomial `p : MvPolynomial V R` into subset-monomial
coefficients by summing `p.coeff m` over all exponent functions `m ∈ p.support` with support `S`. -/
noncomputable def mvPolyToPseudoBoolean (p : MvPolynomial V R) (S : Finset V) : R := by
  classical exact ∑ m ∈ p.support.filter (fun m ↦ m.support = S), p.coeff m

/-- Definitional expansion of `mvPolyToPseudoBoolean` under explicit decidable equality on `V`. -/
theorem mvPolyToPseudoBoolean_def [DecidableEq V] (p : MvPolynomial V R) (S : Finset V) :
    mvPolyToPseudoBoolean p S = ∑ m ∈ p.support.filter (fun m ↦ m.support = S), p.coeff m := by
  unfold mvPolyToPseudoBoolean; congr!

private lemma mvPolyToPseudoBoolean_eq_sum_of_support_subset [DecidableEq V]
    (p : MvPolynomial V R) {U : Finset (V →₀ ℕ)} (hU : p.support ⊆ U) (S : Finset V) :
    mvPolyToPseudoBoolean p S = ∑ m ∈ U.filter (fun m ↦ m.support = S), p.coeff m := by
  rw [mvPolyToPseudoBoolean_def]
  refine Finset.sum_subset (Finset.filter_subset_filter _ hU) fun m hm hnot ↦ ?_
  obtain ⟨_, hmS⟩ := Finset.mem_filter.mp hm
  exact MvPolynomial.notMem_support_iff.mp fun hmp ↦ hnot (Finset.mem_filter.mpr ⟨hmp, hmS⟩)

/-- Multilinearization sends the zero polynomial to `0`. -/
@[simp] theorem mvPolyToPseudoBoolean_zero :
    mvPolyToPseudoBoolean (0 : MvPolynomial V R) = 0 := by
  classical
  ext S; simp [mvPolyToPseudoBoolean_def]

/-- Multilinearization is additive in `p : MvPolynomial V R`. -/
@[simp] theorem mvPolyToPseudoBoolean_add (p q : MvPolynomial V R) :
    mvPolyToPseudoBoolean (p + q) = mvPolyToPseudoBoolean p + mvPolyToPseudoBoolean q := by
  classical
  ext S
  rw [Pi.add_apply,
    mvPolyToPseudoBoolean_eq_sum_of_support_subset (p + q) MvPolynomial.support_add S,
    mvPolyToPseudoBoolean_eq_sum_of_support_subset p Finset.subset_union_left S,
    mvPolyToPseudoBoolean_eq_sum_of_support_subset q Finset.subset_union_right S,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by simp

/-- Multilinearization commutes with scalar multiplication by `r : R`. -/
@[simp] theorem mvPolyToPseudoBoolean_smul (r : R) (p : MvPolynomial V R) :
    mvPolyToPseudoBoolean (r • p) = r • mvPolyToPseudoBoolean p := by
  classical
  ext S
  rw [Pi.smul_apply, smul_eq_mul,
    mvPolyToPseudoBoolean_eq_sum_of_support_subset (r • p) MvPolynomial.support_smul S,
    mvPolyToPseudoBoolean_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul]

/-- Multilinearization commutes with negation of `p : MvPolynomial V R`. -/
@[simp] theorem mvPolyToPseudoBoolean_neg (p : MvPolynomial V R) :
    mvPolyToPseudoBoolean (-p) = -mvPolyToPseudoBoolean p := by
  rw [← neg_one_smul R p, mvPolyToPseudoBoolean_smul, neg_one_smul]

/-- Multilinearization commutes with subtraction in `MvPolynomial V R`. -/
@[simp] theorem mvPolyToPseudoBoolean_sub (p q : MvPolynomial V R) :
    mvPolyToPseudoBoolean (p - q) = mvPolyToPseudoBoolean p - mvPolyToPseudoBoolean q := by
  rw [sub_eq_add_neg, mvPolyToPseudoBoolean_add, mvPolyToPseudoBoolean_neg, sub_eq_add_neg]

/-- At the empty set `∅`, `mvPolyToPseudoBoolean p ∅` recovers `MvPolynomial.constantCoeff p`. -/
@[simp] theorem mvPolyToPseudoBoolean_empty (p : MvPolynomial V R) :
    mvPolyToPseudoBoolean p ∅ = MvPolynomial.constantCoeff p := by
  classical
  rw [mvPolyToPseudoBoolean_def, MvPolynomial.constantCoeff_eq]
  simp only [Finsupp.support_eq_empty, Finset.sum_filter, Finset.sum_ite_eq']
  split_ifs with h0
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h0).symm

/-- **Multivariate Polynomial Multilinearization**: on every binary vector `x : V → R`,
`evalPseudoBoolean (mvPolyToPseudoBoolean p) x` equals `MvPolynomial.eval x p`. -/
theorem evalPseudoBoolean_mvPolyToPseudoBoolean [Fintype V] (p : MvPolynomial V R) {x : V → R}
    (hx : PaperLib.UnitCommitment.IsBinaryVec x) :
    evalPseudoBoolean (mvPolyToPseudoBoolean p) x = MvPolynomial.eval x p := by
  classical
  rw [evalPseudoBoolean_def, MvPolynomial.eval_eq]
  simp_rw [mvPolyToPseudoBoolean_def, Finset.sum_mul]
  have hcongr : (∑ S : Finset V, ∑ m ∈ p.support.filter (fun m ↦ m.support = S),
        p.coeff m * ∏ v ∈ S, x v) =
      ∑ S : Finset V, ∑ m ∈ p.support.filter (fun m ↦ m.support = S),
        p.coeff m * ∏ v ∈ m.support, x v :=
    Finset.sum_congr rfl fun S _ ↦
      Finset.sum_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2]
  rw [hcongr, Finset.sum_fiberwise_of_maps_to (g := Finsupp.support) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun m _ ↦
    congrArg (p.coeff m * ·) (prod_pow_eq_prod_support_of_isBinaryVec hx m).symm

/-- `mvPolyToPseudoBoolean p` is the unique pseudo-Boolean coefficient family agreeing with
`MvPolynomial.eval · p` on `{0, 1}^V`. -/
theorem eq_mvPolyToPseudoBoolean_iff [Fintype V] {c : Finset V → R} {p : MvPolynomial V R} :
    (∀ x : V → R, PaperLib.UnitCommitment.IsBinaryVec x →
      evalPseudoBoolean c x = MvPolynomial.eval x p) ↔ c = mvPolyToPseudoBoolean p := by
  rw [← evalPseudoBoolean_eq_on_binary_iff]
  exact forall₂_congr fun x hx ↦ by rw [evalPseudoBoolean_mvPolyToPseudoBoolean p hx]

/-- Multilinearizing `p : MvPolynomial V R` coincides with taking the Hammer–Rudeanu Möbius
coefficients of `x ↦ MvPolynomial.eval x p`. -/
theorem mvPolyToPseudoBoolean_eq_mobiusCoeffs (p : MvPolynomial V R) :
    mvPolyToPseudoBoolean p = mobiusCoeffs (fun x ↦ MvPolynomial.eval x p) := by
  classical
  ext S
  have hfun : (fun T : Finset V ↦ MvPolynomial.eval (binaryIndicator T) p) =
      PaperLib.Optimization.ManyBodyExpansion.restrictedSum p.support Finsupp.support p.coeff := by
    ext T
    rw [MvPolynomial.eval_eq, PaperLib.Optimization.ManyBodyExpansion.restrictedSum_def,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmT : m.support ⊆ T
    · have hprod : (∏ v ∈ m.support, binaryIndicator (R := R) T v ^ m v) = 1 :=
        Finset.prod_eq_one fun v hv ↦ by rw [binaryIndicator_apply_of_mem (hmT hv), one_pow]
      simp [hprod, hmT]
    · obtain ⟨v, hvm, hvT⟩ := Finset.not_subset.mp hmT
      have hprod : (∏ w ∈ m.support, binaryIndicator (R := R) T w ^ m w) = 0 :=
        Finset.prod_eq_zero hvm (by
          rw [binaryIndicator_apply_of_notMem hvT, zero_pow (Finsupp.mem_support_iff.mp hvm)])
      simp [hprod, hmT]
  rw [mvPolyToPseudoBoolean_def, mobiusCoeffs_def, hfun,
    PaperLib.Optimization.ManyBodyExpansion.clusterTerm_restrictedSum]

/-- `mvPolyToPseudoBoolean p` is order-bounded by `p.totalDegree`. -/
theorem isOrderBounded_mvPolyToPseudoBoolean_totalDegree (p : MvPolynomial V R) :
    IsOrderBounded p.totalDegree (mvPolyToPseudoBoolean p) := by
  classical
  intro S hS; rw [mvPolyToPseudoBoolean_def]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  obtain ⟨hmp, hmS⟩ := Finset.mem_filter.mp hm
  have hcard : S.card ≤ p.totalDegree := calc
    S.card = ∑ _ ∈ m.support, 1 := by rw [← hmS]; simp
    _ ≤ ∑ v ∈ m.support, m v :=
      Finset.sum_le_sum fun v hv ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hmp
  exact absurd hcard (not_le_of_gt hS)

/-- Whenever `p.totalDegree ≤ d`, `mvPolyToPseudoBoolean p` is order-bounded by `d`. -/
theorem isOrderBounded_mvPolyToPseudoBoolean_of_totalDegree_le
    {p : MvPolynomial V R} {d : ℕ} (hd : p.totalDegree ≤ d) :
    IsOrderBounded d (mvPolyToPseudoBoolean p) :=
  (isOrderBounded_mvPolyToPseudoBoolean_totalDegree p).mono hd

/-- Multilinearizing `p : MvPolynomial V R` never increases degree:
`pseudoBooleanDeg (mvPolyToPseudoBoolean p) ≤ p.totalDegree`. -/
theorem pseudoBooleanDeg_mvPolyToPseudoBoolean_le_totalDegree [Fintype V]
    (p : MvPolynomial V R) :
    pseudoBooleanDeg (mvPolyToPseudoBoolean p) ≤ p.totalDegree :=
  pseudoBooleanDeg_le_iff.mpr (isOrderBounded_mvPolyToPseudoBoolean_totalDegree p)

end MvPolynomialMultilinearization

/-! ### Binary-ancilla digit injectivity and unique binary representation -/

section BinaryAncillaUniqueness

private lemma sum_two_pow_lt_of_isBinaryVec_nat {m : ℕ} {b : Fin m → ℕ}
    (hb : PaperLib.UnitCommitment.IsBinaryVec b) : ∑ k : Fin m, 2 ^ (k : ℕ) * b k < 2 ^ m :=
  Optimization.Qubo.exists_isBinaryVec_binaryAncillaVal_eq_iff.mp
    ⟨fun k ↦ (b k : ℝ), (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun k ↦ by
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff b).mp hb k with h | h <;> simp [h],
      by simp⟩

private lemma exists_nat_lift_of_isBinaryVec {m : ℕ} {R₀ : Type*} [Semiring R₀] {a : Fin m → R₀}
    (ha : PaperLib.UnitCommitment.IsBinaryVec a) :
    ∃ b : Fin m → ℕ, PaperLib.UnitCommitment.IsBinaryVec b ∧ ∀ k, (b k : R₀) = a k := by
  classical
  refine ⟨fun k ↦ if a k = 1 then 1 else 0,
    (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun k ↦ by
      split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl], fun k ↦ ?_⟩
  dsimp only
  split_ifs with hk
  · rw [Nat.cast_one, hk]
  · rw [Nat.cast_zero, ((PaperLib.UnitCommitment.isBinaryVec_iff a).mp ha k).resolve_right hk]

private lemma sum_two_pow_mul_eq_imp_nat {m : ℕ} {b₁ b₂ : Fin m → ℕ}
    (h₁ : PaperLib.UnitCommitment.IsBinaryVec b₁) (h₂ : PaperLib.UnitCommitment.IsBinaryVec b₂)
    (heq : ∑ k : Fin m, 2 ^ (k : ℕ) * b₁ k = ∑ k : Fin m, 2 ^ (k : ℕ) * b₂ k) : b₁ = b₂ := by
  induction m with
  | zero => ext k; exact Fin.elim0 k
  | succ m ih =>
    have h₁' : PaperLib.UnitCommitment.IsBinaryVec (fun k : Fin m ↦ b₁ k.castSucc) :=
      (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun k ↦
        (PaperLib.UnitCommitment.isBinaryVec_iff b₁).mp h₁ _
    have h₂' : PaperLib.UnitCommitment.IsBinaryVec (fun k : Fin m ↦ b₂ k.castSucc) :=
      (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr fun k ↦
        (PaperLib.UnitCommitment.isBinaryVec_iff b₂).mp h₂ _
    have hlt₁ := sum_two_pow_lt_of_isBinaryVec_nat h₁'
    have hlt₂ := sum_two_pow_lt_of_isBinaryVec_nat h₂'
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.val_last] at heq
    simp only [Fin.val_castSucc] at heq
    have hlast : b₁ (Fin.last m) = b₂ (Fin.last m) := by
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff b₁).mp h₁ (Fin.last m) with h₁0 | h₁1 <;>
        rcases (PaperLib.UnitCommitment.isBinaryVec_iff b₂).mp h₂ (Fin.last m) with h₂0 | h₂1
      · rw [h₁0, h₂0]
      · rw [h₁0, h₂1, mul_zero, mul_one] at heq; omega
      · rw [h₁1, h₂0, mul_one, mul_zero] at heq; omega
      · rw [h₁1, h₂1]
    have hinit := ih h₁' h₂' (Nat.add_right_cancel (hlast ▸ heq))
    ext k; exact Fin.lastCases (motive := fun j ↦ b₁ j = b₂ j) hlast (congrFun hinit) k

/-- **Characteristic-Zero Binary-Ancilla Digit Injectivity**: over any characteristic-zero semiring
`R₀`, two `m`-bit binary vectors `a₁, a₂ : Fin m → R₀` have equal base-`2` sums
`∑ k : Fin m, 2 ^ k * aᵢ k` if and only if `a₁ = a₂`. -/
theorem sum_two_pow_mul_eq_iff_of_isBinaryVec {m : ℕ} {R₀ : Type*} [Semiring R₀] [CharZero R₀]
    {a₁ a₂ : Fin m → R₀} (h₁ : PaperLib.UnitCommitment.IsBinaryVec a₁)
    (h₂ : PaperLib.UnitCommitment.IsBinaryVec a₂) :
    (∑ k : Fin m, (2 : R₀) ^ (k : ℕ) * a₁ k = ∑ k : Fin m, (2 : R₀) ^ (k : ℕ) * a₂ k) ↔
      a₁ = a₂ := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  obtain ⟨b₁, hb₁, hcast₁⟩ := exists_nat_lift_of_isBinaryVec h₁
  obtain ⟨b₂, hb₂, hcast₂⟩ := exists_nat_lift_of_isBinaryVec h₂
  have heqNat : ∑ k : Fin m, 2 ^ (k : ℕ) * b₁ k = ∑ k : Fin m, 2 ^ (k : ℕ) * b₂ k :=
    Nat.cast_injective (R := R₀) (by push_cast; simpa only [hcast₁, hcast₂] using heq)
  have hbeq := sum_two_pow_mul_eq_imp_nat hb₁ hb₂ heqNat
  ext k; rw [← hcast₁ k, ← hcast₂ k, hbeq]

/-- Over any characteristic-zero semiring `R₀`, a natural number `N` admits an `m`-bit binary
representation `∑ k : Fin m, 2 ^ k * a k = N` in `R₀` if and only if `N < 2 ^ m`. -/
theorem exists_isBinaryVec_sum_two_pow_mul_eq_natCast_iff {m N : ℕ} {R₀ : Type*}
    [Semiring R₀] [CharZero R₀] :
    (∃ a : Fin m → R₀, PaperLib.UnitCommitment.IsBinaryVec a ∧
      ∑ k : Fin m, (2 : R₀) ^ (k : ℕ) * a k = (N : R₀)) ↔ N < 2 ^ m := by
  constructor
  · rintro ⟨a, ha, hval⟩
    obtain ⟨b, hb, hcast⟩ := exists_nat_lift_of_isBinaryVec ha
    have hN : ∑ k : Fin m, 2 ^ (k : ℕ) * b k = N :=
      Nat.cast_injective (R := R₀) (by push_cast; simpa only [hcast] using hval)
    exact hN ▸ sum_two_pow_lt_of_isBinaryVec_nat hb
  · intro hN
    refine ⟨fun k ↦ if N.testBit k.val then 1 else 0,
      (PaperLib.UnitCommitment.isBinaryVec_iff _).mpr
        fun k ↦ by split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl], ?_⟩
    have hnat : ∑ k : Fin m, 2 ^ (k : ℕ) * (if N.testBit k.val then 1 else 0) = N := by
      apply Nat.cast_injective (R := ℝ)
      rw [← Optimization.Qubo.binaryAncillaVal_binaryAncillaOfNat hN,
        Optimization.Qubo.binaryAncillaVal_def]
      push_cast; exact Finset.sum_congr rfl fun k _ ↦ by
        by_cases h : N.testBit k.val = true <;> simp [h]
    have hcast : ((∑ k : Fin m, 2 ^ (k : ℕ) * (if N.testBit k.val then 1 else 0) : ℕ) : R₀) = N :=
      congrArg Nat.cast hnat
    rw [← hcast]; push_cast
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : N.testBit k.val = true <;> simp [h]

/-- Over any characteristic-zero semiring `R₀`, every `N < 2 ^ m` admits a unique `m`-bit binary
vector `a : Fin m → R₀` with `∑ k : Fin m, 2 ^ k * a k = N`. -/
theorem existsUnique_isBinaryVec_sum_two_pow_mul_eq_natCast {m N : ℕ} {R₀ : Type*}
    [Semiring R₀] [CharZero R₀] (hN : N < 2 ^ m) :
    ∃! a : Fin m → R₀, PaperLib.UnitCommitment.IsBinaryVec a ∧
      ∑ k : Fin m, (2 : R₀) ^ (k : ℕ) * a k = (N : R₀) := by
  obtain ⟨a, ha, hval⟩ := (exists_isBinaryVec_sum_two_pow_mul_eq_natCast_iff (R₀ := R₀)).mpr hN
  exact ⟨a, ⟨ha, hval⟩, fun a' ⟨ha', hval'⟩ ↦
    (sum_two_pow_mul_eq_iff_of_isBinaryVec ha' ha).mp (hval'.trans hval.symm)⟩

/-- **Binary-Ancilla Digit Injectivity**: two `m`-bit binary vectors decode to the same real value
under `Optimization.Qubo.binaryAncillaVal` if and only if they are equal. -/
theorem binaryAncillaVal_eq_iff_of_isBinaryVec {m : ℕ} {a₁ a₂ : Fin m → ℝ}
    (h₁ : PaperLib.UnitCommitment.IsBinaryVec a₁)
    (h₂ : PaperLib.UnitCommitment.IsBinaryVec a₂) :
    Optimization.Qubo.binaryAncillaVal a₁ = Optimization.Qubo.binaryAncillaVal a₂ ↔ a₁ = a₂ :=
  sum_two_pow_mul_eq_iff_of_isBinaryVec h₁ h₂

/-- **Unique Binary-Ancilla Representation**: every natural number `N < 2 ^ m` admits a unique
`m`-bit binary vector `a : Fin m → ℝ` with `Optimization.Qubo.binaryAncillaVal a = N`. -/
theorem existsUnique_isBinaryVec_binaryAncillaVal_eq {m N : ℕ} (hN : N < 2 ^ m) :
    ∃! a : Fin m → ℝ,
      PaperLib.UnitCommitment.IsBinaryVec a ∧ Optimization.Qubo.binaryAncillaVal a = (N : ℝ) :=
  existsUnique_isBinaryVec_sum_two_pow_mul_eq_natCast hN

end BinaryAncillaUniqueness

/-! ### Nontrivial `Fin 3` benchmark witnesses -/

section Fin3Witnesses

private lemma evalPseudoBoolean_fin3_three_terms (a b c : ℝ) (x : Fin 3 → ℝ) :
    evalPseudoBoolean (fun S : Finset (Fin 3) ↦
      if S = {0} then a else if S = {0, 1} then b else if S = Finset.univ then c else 0) x =
      a * x 0 + b * (x 0 * x 1) + c * (x 0 * x 1 * x 2) := by
  have h01 : ({0} : Finset (Fin 3)) ≠ {0, 1} := by decide
  have h0u : ({0} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have h01u : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have hdecomp : (fun S : Finset (Fin 3) ↦
      if S = {0} then a else if S = {0, 1} then b else if S = Finset.univ then c else 0) =
      (fun S ↦ if S = {0} then a else 0) + (fun S ↦ if S = {0, 1} then b else 0) +
        (fun S ↦ if S = Finset.univ then c else 0) := by
    ext S
    by_cases h1 : S = {0}
    · subst h1; simp [h01, h0u]
    · by_cases h2 : S = {0, 1}
      · subst h2; simp [h1, h01u]
      · by_cases h3 : S = Finset.univ
        · subst h3; simp [h0u.symm, h01u.symm]
        · simp [h1, h2, h3]
  rw [hdecomp, evalPseudoBoolean_add, evalPseudoBoolean_add, evalPseudoBoolean_ite_eq,
    evalPseudoBoolean_ite_eq, evalPseudoBoolean_ite_eq, Finset.prod_singleton,
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), Fin.prod_univ_three]

/-- Coefficient family on `Fin 3` representing the pure cubic monomial `x₀ x₁ x₂`. -/
def cubicFin3Coeffs : Finset (Fin 3) → ℝ := fun S ↦ if S = Finset.univ then 1 else 0

/-- Definitional expansion of `cubicFin3Coeffs`. -/
theorem cubicFin3Coeffs_def :
    cubicFin3Coeffs = fun S : Finset (Fin 3) ↦ if S = Finset.univ then (1 : ℝ) else 0 := rfl

@[simp, grind =] lemma cubicFin3Coeffs_apply (S : Finset (Fin 3)) :
    cubicFin3Coeffs S = if S = Finset.univ then 1 else 0 := rfl

/-- Evaluating `cubicFin3Coeffs` at `x : Fin 3 → ℝ` yields `x 0 * x 1 * x 2`. -/
theorem evalPseudoBoolean_cubicFin3Coeffs (x : Fin 3 → ℝ) :
    evalPseudoBoolean cubicFin3Coeffs x = x 0 * x 1 * x 2 := by
  rw [cubicFin3Coeffs_def, evalPseudoBoolean_ite_eq, one_mul, Fin.prod_univ_three]

/-- The pure cubic monomial on `Fin 3` has exact multilinear degree `3`. -/
theorem pseudoBooleanDeg_cubicFin3Coeffs : pseudoBooleanDeg cubicFin3Coeffs = 3 := by
  have hb : IsOrderBounded (Finset.univ : Finset (Fin 3)).card cubicFin3Coeffs := by
    simpa using isOrderBounded_card_univ cubicFin3Coeffs
  simpa using pseudoBooleanDeg_eq_of_ne_zero_of_isOrderBounded hb (by simp)

/-- The pure cubic monomial on `Fin 3` is strictly cubic and fails `IsOrderBounded 2`. -/
theorem not_isOrderBounded_two_cubicFin3Coeffs : ¬ IsOrderBounded 2 cubicFin3Coeffs := by
  rw [← pseudoBooleanDeg_le_iff, pseudoBooleanDeg_cubicFin3Coeffs]; omega

/-- The pure cubic monomial on `Fin 3` satisfies `IsOrderBounded 3`. -/
theorem isOrderBounded_three_cubicFin3Coeffs : IsOrderBounded 3 cubicFin3Coeffs := by
  rw [← pseudoBooleanDeg_le_iff, pseudoBooleanDeg_cubicFin3Coeffs]

/-- On `Fin 3`, the zero vector `0` is a global HOBO minimizer of `x₀ x₁ x₂`, whereas the all-ones
vector `1` is not. -/
theorem isHOBOMinSol_zero_and_not_one_cubicFin3Coeffs :
    IsHOBOMinSol cubicFin3Coeffs 0 ∧ ¬ IsHOBOMinSol cubicFin3Coeffs 1 := by
  have hempty : cubicFin3Coeffs ∅ = 0 := by simp [Finset.univ_nonempty.ne_empty.symm]
  refine ⟨⟨PaperLib.UnitCommitment.isBinaryVec_zero, fun x hx ↦ ?_⟩, fun h1 ↦ ?_⟩
  · rw [evalPseudoBoolean_zero, hempty, evalPseudoBoolean_cubicFin3Coeffs]
    exact mul_nonneg (mul_nonneg (hx.nonneg 0) (hx.nonneg 1)) (hx.nonneg 2)
  · have hle := h1.le_of_isBinaryVec PaperLib.UnitCommitment.isBinaryVec_zero
    rw [evalPseudoBoolean_cubicFin3Coeffs, evalPseudoBoolean_zero, hempty] at hle; norm_num at hle

/-- Running cubic benchmark coefficient family on `Fin 3` corresponding to
`x 0 + x 0 * x 1 - 3 * x 0 * x 1 * x 2` (`{0} ↦ 1`, `{0, 1} ↦ 1`, `Finset.univ ↦ -3`, and `0`
elsewhere). -/
def benchmarkCubicFin3Coeffs : Finset (Fin 3) → ℝ :=
  fun S ↦ if S = {0} then 1 else if S = {0, 1} then 1 else if S = Finset.univ then -3 else 0

theorem benchmarkCubicFin3Coeffs_def :
    benchmarkCubicFin3Coeffs = fun S : Finset (Fin 3) ↦
      if S = {0} then (1 : ℝ) else if S = {0, 1} then 1 else if S = Finset.univ then -3 else 0 :=
  rfl

@[simp, grind =] lemma benchmarkCubicFin3Coeffs_apply (S : Finset (Fin 3)) :
    benchmarkCubicFin3Coeffs S =
      if S = {0} then 1 else if S = {0, 1} then 1 else if S = Finset.univ then -3 else 0 := rfl

/-- Evaluating `benchmarkCubicFin3Coeffs` at `x : Fin 3 → ℝ` yields
`x 0 + x 0 * x 1 - 3 * x 0 * x 1 * x 2`. -/
theorem evalPseudoBoolean_benchmarkCubicFin3Coeffs (x : Fin 3 → ℝ) :
    evalPseudoBoolean benchmarkCubicFin3Coeffs x = x 0 + x 0 * x 1 - 3 * x 0 * x 1 * x 2 := by
  rw [benchmarkCubicFin3Coeffs_def, evalPseudoBoolean_fin3_three_terms]; ring

/-- `benchmarkCubicFin3Coeffs` has exact multilinear degree `3`. -/
theorem pseudoBooleanDeg_benchmarkCubicFin3Coeffs :
    pseudoBooleanDeg benchmarkCubicFin3Coeffs = 3 := by
  have hb : IsOrderBounded (Finset.univ : Finset (Fin 3)).card benchmarkCubicFin3Coeffs := by
    simpa using isOrderBounded_card_univ benchmarkCubicFin3Coeffs
  simpa using pseudoBooleanDeg_eq_of_ne_zero_of_isOrderBounded hb
    (by simp [show (Finset.univ : Finset (Fin 3)) ≠ {0} by decide,
      show (Finset.univ : Finset (Fin 3)) ≠ {0, 1} by decide])

/-- At the all-ones binary vector `1`, `benchmarkCubicFin3Coeffs` achieves objective value `-1`. -/
theorem evalPseudoBoolean_benchmarkCubicFin3Coeffs_one :
    evalPseudoBoolean benchmarkCubicFin3Coeffs 1 = -1 := by
  rw [evalPseudoBoolean_benchmarkCubicFin3Coeffs]; norm_num

/-- On `{0, 1}^3`, `1` is the unique global HOBO minimizer of `benchmarkCubicFin3Coeffs`. -/
theorem isHOBOMinSol_benchmarkCubicFin3Coeffs_iff (x : Fin 3 → ℝ) :
    IsHOBOMinSol benchmarkCubicFin3Coeffs x ↔ x = 1 := by
  refine ⟨fun ⟨hx, hmin⟩ ↦ ?_, ?_⟩
  · have hle : evalPseudoBoolean benchmarkCubicFin3Coeffs x ≤ -1 := by
      simpa [evalPseudoBoolean_benchmarkCubicFin3Coeffs_one] using
        hmin 1 PaperLib.UnitCommitment.isBinaryVec_one
    rw [evalPseudoBoolean_benchmarkCubicFin3Coeffs] at hle
    rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx 0 with h0 | h0 <;>
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx 1 with h1 | h1 <;>
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff x).mp hx 2 with h2 | h2 <;>
      first | (exfalso; rw [h0, h1, h2] at hle; norm_num at hle; done)
            | (ext i; fin_cases i <;> assumption)
  · rintro rfl; refine ⟨PaperLib.UnitCommitment.isBinaryVec_one, fun x' hx' ↦ ?_⟩
    rw [evalPseudoBoolean_benchmarkCubicFin3Coeffs_one, evalPseudoBoolean_benchmarkCubicFin3Coeffs]
    rcases (PaperLib.UnitCommitment.isBinaryVec_iff x').mp hx' 0 with h0 | h0 <;>
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff x').mp hx' 1 with h1 | h1 <;>
      rcases (PaperLib.UnitCommitment.isBinaryVec_iff x').mp hx' 2 with h2 | h2 <;>
      rw [h0, h1, h2] <;> norm_num

/-- Quartic polynomial `X 0 ^ 2 * X 1 * X 2` on `Fin 3` whose multilinearization collapses to the
degree-`3` monomial `cubicFin3Coeffs`. -/
noncomputable def quarticFin3MvPoly : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 2

/-- Definitional expansion of `quarticFin3MvPoly`. -/
theorem quarticFin3MvPoly_def : quarticFin3MvPoly =
    (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ) := rfl

/-- Multilinearizing `X 0 ^ 2 * X 1 * X 2` yields `cubicFin3Coeffs` of multilinear degree `3`. -/
theorem mvPolyToPseudoBoolean_quarticFin3MvPoly :
    mvPolyToPseudoBoolean quarticFin3MvPoly = cubicFin3Coeffs ∧
      pseudoBooleanDeg (mvPolyToPseudoBoolean quarticFin3MvPoly) = 3 := by
  have heq : mvPolyToPseudoBoolean quarticFin3MvPoly = cubicFin3Coeffs := by
    rw [← evalPseudoBoolean_eq_on_binary_iff]; intro x hx
    rw [evalPseudoBoolean_mvPolyToPseudoBoolean quarticFin3MvPoly hx, quarticFin3MvPoly_def,
      evalPseudoBoolean_cubicFin3Coeffs]; simp [hx.sq_eq 0]
  exact ⟨heq, heq ▸ pseudoBooleanDeg_cubicFin3Coeffs⟩

/-- Degree-`5` polynomial `X 0 ^ 4 + X 0 ^ 2 * X 1 - X 0 * X 1 ^ 3 + 2 * X 0 * X 1 ^ 2 -
3 * X 0 ^ 2 * X 1 ^ 2 * X 2` on `Fin 3` exhibiting strict multilinear degree drop from `5` to `3`
on `{0, 1}^3`. -/
noncomputable def exampleDegFiveFin3MvPoly : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 ^ 4 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
    MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 -
    3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2

theorem exampleDegFiveFin3MvPoly_def : exampleDegFiveFin3MvPoly =
    (MvPolynomial.X 0 ^ 4 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
      MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 -
      3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℝ) := rfl

/-- `exampleDegFiveFin3MvPoly` has exact total degree `5`. -/
theorem totalDegree_exampleDegFiveFin3MvPoly : exampleDegFiveFin3MvPoly.totalDegree = 5 := by
  let q : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 ^ 4 + MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 -
    MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3 + 2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2
  let m₅ : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2 + Finsupp.single 2 1
  have hq : q.totalDegree ≤ 4 := by
    have h1 : (MvPolynomial.X 0 ^ 4 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 4 := by simp
    have h2 : (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 4 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have h3 :
        (-(MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 4 := by
      rw [← neg_one_smul ℝ (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 3)]
      exact (MvPolynomial.totalDegree_smul_le _ _).trans
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
    have h4 :
        (2 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 4 := by
      rw [show (2 : MvPolynomial (Fin 3) ℝ) = _ from (map_ofNat MvPolynomial.C 2).symm]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        ((Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans
          (by simp [MvPolynomial.totalDegree_C]))
    simpa only [q, sub_eq_add_neg] using (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_add _ _).trans (max_le h1 h2)) h3)) h4)
  have hp_eq : (-(3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) :
      MvPolynomial (Fin 3) ℝ) = MvPolynomial.monomial m₅ (-3) := by
    rw [show (3 : MvPolynomial (Fin 3) ℝ) = _ from (map_ofNat MvPolynomial.C 3).symm,
      MvPolynomial.C_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, ← map_neg (MvPolynomial.monomial _)]; simp [m₅]
  have hp : (-(3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) :
      MvPolynomial (Fin 3) ℝ).totalDegree = 5 := by
    rw [hp_eq, MvPolynomial.totalDegree_monomial m₅ (by norm_num : (-3 : ℝ) ≠ 0)]
    simp [m₅, Finsupp.sum_add_index']
  have hsplit : exampleDegFiveFin3MvPoly =
      q + -(3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) := by
    simp [exampleDegFiveFin3MvPoly_def, q, sub_eq_add_neg]
  rw [hsplit, MvPolynomial.totalDegree_add_eq_right_of_totalDegree_lt (by omega), hp]

/-- Multilinearizing `exampleDegFiveFin3MvPoly` yields the cubic coefficient family `{0} ↦ 1`,
`{0, 1} ↦ 2`, `Finset.univ ↦ -3`, and `0` elsewhere. -/
theorem mvPolyToPseudoBoolean_exampleDegFiveFin3MvPoly :
    mvPolyToPseudoBoolean exampleDegFiveFin3MvPoly = fun S : Finset (Fin 3) ↦
      if S = {0} then 1 else if S = {0, 1} then 2 else if S = Finset.univ then -3 else 0 := by
  symm; rw [← eq_mvPolyToPseudoBoolean_iff]; intro x hx
  rw [evalPseudoBoolean_fin3_three_terms, exampleDegFiveFin3MvPoly_def]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
    isBinaryVec_pow_eq hx 0 (by omega : 1 ≤ 4), isBinaryVec_pow_eq hx 0 (by omega : 1 ≤ 2),
    isBinaryVec_pow_eq hx 1 (by omega : 1 ≤ 3), isBinaryVec_pow_eq hx 1 (by omega : 1 ≤ 2)]; ring

/-- Multilinearizing `exampleDegFiveFin3MvPoly` strictly drops degree from `5` to `3`. -/
theorem pseudoBooleanDeg_mvPolyToPseudoBoolean_exampleDegFiveFin3MvPoly :
    pseudoBooleanDeg (mvPolyToPseudoBoolean exampleDegFiveFin3MvPoly) = 3 := by
  have hb : IsOrderBounded (Finset.univ : Finset (Fin 3)).card
      (mvPolyToPseudoBoolean exampleDegFiveFin3MvPoly) := by
    simpa using isOrderBounded_card_univ (mvPolyToPseudoBoolean exampleDegFiveFin3MvPoly)
  simpa using pseudoBooleanDeg_eq_of_ne_zero_of_isOrderBounded hb (by
    rw [mvPolyToPseudoBoolean_exampleDegFiveFin3MvPoly]
    simp [show (Finset.univ : Finset (Fin 3)) ≠ {0} by decide,
      show (Finset.univ : Finset (Fin 3)) ≠ {0, 1} by decide])

/-- Quartic polynomial `X 0 ^ 4 - X 0` on `Fin 3` whose multilinearization vanishes identically on
`{0, 1}^3`. -/
noncomputable def exampleCollapseZeroFin3MvPoly : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.X 0 ^ 4 - MvPolynomial.X 0

theorem exampleCollapseZeroFin3MvPoly_def : exampleCollapseZeroFin3MvPoly =
    (MvPolynomial.X 0 ^ 4 - MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) := rfl

/-- `exampleCollapseZeroFin3MvPoly` has exact total degree `4`. -/
theorem totalDegree_exampleCollapseZeroFin3MvPoly :
    exampleCollapseZeroFin3MvPoly.totalDegree = 4 := by
  have hneg : (-MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
    rw [← neg_one_smul ℝ (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ)]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans (by simp)
  rw [exampleCollapseZeroFin3MvPoly_def, sub_eq_add_neg,
    MvPolynomial.totalDegree_add_eq_left_of_totalDegree_lt (by simp; omega)]; simp

/-- Multilinearizing `X 0 ^ 4 - X 0` produces the zero coefficient family `0`. -/
theorem mvPolyToPseudoBoolean_exampleCollapseZeroFin3MvPoly :
    mvPolyToPseudoBoolean exampleCollapseZeroFin3MvPoly = 0 := by
  symm; rw [← eq_mvPolyToPseudoBoolean_iff]; intro x hx
  rw [evalPseudoBoolean_zero_coeffs, exampleCollapseZeroFin3MvPoly_def]
  simp only [map_sub, map_pow, MvPolynomial.eval_X, isBinaryVec_pow_eq hx 0 (by omega : 1 ≤ 4),
    sub_self]

/-- Multilinearizing `X 0 ^ 4 - X 0` drops degree from `4` to `0`. -/
theorem pseudoBooleanDeg_mvPolyToPseudoBoolean_exampleCollapseZeroFin3MvPoly :
    pseudoBooleanDeg (mvPolyToPseudoBoolean exampleCollapseZeroFin3MvPoly) = 0 := by
  rw [mvPolyToPseudoBoolean_exampleCollapseZeroFin3MvPoly, pseudoBooleanDeg_zero]

end Fin3Witnesses
end Optimization.Hobo
