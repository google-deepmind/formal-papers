module

public import PaperLib.RingTheory.StanleyDepth.IntervalPartition

/-!
# Squarefree Monomial Factors, Degree-Slice Counts, and Degree Stanley Depth Bounds

Combinatorial and graded-module theory for squarefree monomial subquotients $I / (I \cap J)$:
degree-lower-bound generation (`MvPolynomial.IsGeneratedInDegreeGe`), squarefree monomial
difference posets `MvPolynomial.squarefreeDiffSet`, degree-slice counts
`MvPolynomial.squarefreeDiffCount` ($\rho_t(I \setminus J)$) and `MvPolynomial.squarefreeIdealCount`
($\rho_t(I)$), Herzog–Vlădoiu–Zheng interval-partition characterizations on
`MvPolynomial.idealFactor I J`, and degree-based lower and upper bounds on Stanley depth over finite
variable sets.

## Main declarations

- `MvPolynomial.idealFactor`, `MvPolynomial.idealFactorMultigradedPiece`,
  `MvPolynomial.idealFactorDecomposition`, `MvPolynomial.nontrivial_idealFactor_iff`,
  `MvPolynomial.nontrivial_idealFactor_of_not_le`: canonical $\mathbb{Z}^\sigma$-graded monomial
  factor module $I / (I \cap J)$, its direct-sum decomposition, and its nontriviality criterion.
- `MvPolynomial.squarefreeMonomial_ne_zero`, `MvPolynomial.squarefreeMonomial_notMem_bot`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.monomial_mem_congr_support`: nonvanishing and
  exponent-support invariance of squarefree monomials.
- `MvPolynomial.IsGeneratedInDegreeGe`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.isGeneratedInDegreeGe_iff`,
  `MvPolynomial.isSquarefreeMonomialIdeal_and_isGeneratedInDegreeGe_iff_exists_span`: support and
  generator-set characterizations of ideals generated in degrees $\ge d$.
- `MvPolynomial.squarefreeDiffSet`, `MvPolynomial.squarefreeDiffFinset`,
  `MvPolynomial.squarefreeDiffDegFinset`, `MvPolynomial.squarefreeDiffCount`,
  `MvPolynomial.squarefreeIdealCount`: squarefree monomial difference poset $P_{I \setminus J}$ and
  degree-slice cardinalities $\rho_t(I \setminus J)$ and $\rho_t(I)$.
- `MvPolynomial.stanleyDepth_idealFactor_eq_sSup_intervalPartition`,
  `MvPolynomial.IsIntervalPartition.le_stanleyDepth_idealFactor`,
  `MvPolynomial.stanleyDepth_idealFactor_le_of_intervalPartition`: Herzog–Vlădoiu–Zheng interval
  partition characterization of $\mathrm{sdepth}(I / (I \cap J))$.
- `MvPolynomial.le_stanleyDepth_idealFactor_of_isGeneratedInDegreeGe`,
  `MvPolynomial.stanleyDepth_idealFactor_le_of_count_eq_zero`: degree-based lower and upper bounds
  on $\mathrm{sdepth}(I / (I \cap J))$ over finite variable sets.
- `MvPolynomial.exists_isIntervalPartition_idealFactor_and_not`,
  `MvPolynomial.stanleyDepth_pathIdealFactor_fin_three`: concrete positive and negative interval
  partition witnesses and exact Stanley depth evaluation on `Fin 3` over `ℚ`.

## References

* Dorin Popescu, *Upper bounds of depth of monomial ideals*, arXiv:1206.3977 (2012) (source
  licensed under CC-PDDC).
-/

public section

namespace MvPolynomial

/-! ### 1. Canonical Monomial Factor Carrier $I / (I \cap J)$ -/

section IdealFactor

variable {K σ : Type*} [CommRing K]

/-- Canonical $S$-module carrier for the ideal factor $I / (I \cap J)$ (isomorphic to $I / J$ when
$J \le I$), realized as the quotient of $I$ by the preimage of $J$ along $I \hookrightarrow S$. -/
abbrev idealFactor (I J : Ideal (MvPolynomial σ K)) : Type _ :=
  ↥(I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ⧸
    Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
      (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))

variable (K) in
/-- Induced $\mathbb{Z}^\sigma$-multigraded pieces on `idealFactor I J`. -/
noncomputable def idealFactorMultigradedPiece (I J : Ideal (MvPolynomial σ K)) :
    (σ →₀ ℤ) → Submodule K (idealFactor I J) :=
  quotientMultigradedPiece
    (submoduleMultigradedPiece (multigradedPiece K σ)
      (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
    (Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
      (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))

variable (K) in
/-- Definitional unfolding of `MvPolynomial.idealFactorMultigradedPiece`. -/
lemma idealFactorMultigradedPiece_def (I J : Ideal (MvPolynomial σ K)) :
    idealFactorMultigradedPiece K I J =
      quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ)
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by rfl

@[simp, grind =]
theorem idealFactorMultigradedPiece_apply (I J : Ideal (MvPolynomial σ K)) (a : σ →₀ ℤ) :
    idealFactorMultigradedPiece K I J a =
      quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ)
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) a := by rfl

/-- Membership in `idealFactorMultigradedPiece K I J a` via a homogeneous representative in
`I ∩ multigradedPiece K σ a`. -/
@[grind =]
theorem mem_idealFactorMultigradedPiece_iff {I J : Ideal (MvPolynomial σ K)} {a : σ →₀ ℤ}
    {y : idealFactor I J} :
    y ∈ idealFactorMultigradedPiece K I J a ↔
      ∃ x : MvPolynomial σ K, ∃ hx : x ∈ I, x ∈ multigradedPiece K σ a ∧
        (Submodule.Quotient.mk ⟨x, hx⟩ : idealFactor I J) = y := by
  rw [idealFactorMultigradedPiece_apply, mem_quotientMultigradedPiece_iff]
  exact ⟨fun ⟨⟨x, hxI⟩, hxa, hmk⟩ ↦ ⟨x, hxI, hxa, hmk⟩,
    fun ⟨x, hxI, hxa, hmk⟩ ↦ ⟨⟨x, hxI⟩, hxa, hmk⟩⟩

/-- Induced `DirectSum.Decomposition` on `idealFactor I J` when `I` and `J` are monomial ideals.
-/
@[instance_reducible]
noncomputable def idealFactorDecomposition [DecidableEq (σ →₀ ℤ)]
    {I J : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) :
    DirectSum.Decomposition (idealFactorMultigradedPiece K I J) := by
  let _ : DirectSum.Decomposition (submoduleMultigradedPiece (multigradedPiece K σ)
      (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) :=
    submoduleDecomposition hI.isHomogeneous_multigradedPiece
  have hJhom : (Submodule.comap (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
      (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))).IsHomogeneous
      (submoduleMultigradedPiece (multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
    intro a x hx
    rw [Submodule.mem_comap, Submodule.coe_subtype]
    have hmap := DirectSum.map_decompose_shift
      (submoduleMultigradedPiece (multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
      (multigradedPiece K σ)
      ((I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype.toAddMonoidHom)
      id Function.injective_id (fun _ _ h ↦ h) a x
    change (((I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype.toAddMonoidHom)
      ((DirectSum.decompose (submoduleMultigradedPiece (multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) x a : ↥I))) = _ at hmap
    rw [LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype, id_eq] at hmap
    rw [hmap]
    exact hJ.isHomogeneous_multigradedPiece a (Submodule.mem_comap.mp hx)
  exact quotientDecomposition hJhom

/-- `idealFactor I J` is nontrivial if and only if `¬ I ≤ J`. -/
@[grind =]
theorem nontrivial_idealFactor_iff {I J : Ideal (MvPolynomial σ K)} :
    Nontrivial (idealFactor I J) ↔ ¬ I ≤ J := by
  rw [Submodule.Quotient.nontrivial_iff, ne_eq, eq_top_iff]
  refine not_congr ⟨fun h x hx ↦ ?_, fun h x _ ↦ h x.property⟩
  exact h (Submodule.mem_top : (⟨x, hx⟩ : ↥I) ∈ ⊤)

/-- Whenever `¬ I ≤ J`, the ideal factor module `idealFactor I J` is nontrivial. -/
theorem nontrivial_idealFactor_of_not_le {I J : Ideal (MvPolynomial σ K)} (hIJ : ¬ I ≤ J) :
    Nontrivial (idealFactor I J) :=
  nontrivial_idealFactor_iff.mpr hIJ

end IdealFactor

/-! ### 2. Support Characterization and `IsGeneratedInDegreeGe` -/

section SquarefreeSupportAndDegree

variable {R σ : Type*} [CommSemiring R]

/-- Over a nontrivial commutative semiring `R`, every squarefree monomial is nonzero. -/
@[simp]
theorem squarefreeMonomial_ne_zero [Nontrivial R] (A : Finset σ) :
    squarefreeMonomial R A ≠ 0 := by
  intro h0
  have hsupp := congrArg MvPolynomial.support h0
  rw [support_squarefreeMonomial, support_zero] at hsupp
  exact (Finset.singleton_nonempty _).ne_empty hsupp

/-- Over a nontrivial commutative semiring `R`, no squarefree monomial lies in `⊥`. -/
theorem squarefreeMonomial_notMem_bot [Nontrivial R] (A : Finset σ) :
    squarefreeMonomial R A ∉ (⊥ : Ideal (MvPolynomial σ R)) := by
  rw [Ideal.mem_bot]
  exact squarefreeMonomial_ne_zero A

/-- Membership of monic monomials in a squarefree monomial ideal depends only on exponent support.
-/
theorem IsSquarefreeMonomialIdeal.monomial_mem_congr_support [Nontrivial R]
    {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I) {α β : σ →₀ ℕ}
    (hsupp : α.support = β.support) :
    monomial α (1 : R) ∈ I ↔ monomial β (1 : R) ∈ I := by
  rw [hI.monomial_one_mem_iff_squarefreeMonomial_mem,
    hI.monomial_one_mem_iff_squarefreeMonomial_mem, hsupp]

/-- Predicate that every monic monomial in `I` has total degree at least `d`. -/
def IsGeneratedInDegreeGe (I : Ideal (MvPolynomial σ R)) (d : ℕ) : Prop :=
  ∀ α : σ →₀ ℕ, monomial α (1 : R) ∈ I → d ≤ α.degree

/-- Definitional unfolding of `MvPolynomial.IsGeneratedInDegreeGe`. -/
lemma isGeneratedInDegreeGe_def (I : Ideal (MvPolynomial σ R)) (d : ℕ) :
    IsGeneratedInDegreeGe I d = (∀ α : σ →₀ ℕ, monomial α (1 : R) ∈ I → d ≤ α.degree) := by
  rfl

@[grind =]
theorem isGeneratedInDegreeGe_iff {I : Ideal (MvPolynomial σ R)} {d : ℕ} :
    IsGeneratedInDegreeGe I d ↔ ∀ α : σ →₀ ℕ, monomial α (1 : R) ∈ I → d ≤ α.degree := by
  rfl

/-- Lowering the degree bound preserves `IsGeneratedInDegreeGe`. -/
theorem IsGeneratedInDegreeGe.mono {I : Ideal (MvPolynomial σ R)} {d₁ d₂ : ℕ}
    (h : IsGeneratedInDegreeGe I d₂) (hd : d₁ ≤ d₂) :
    IsGeneratedInDegreeGe I d₁ :=
  fun α hα ↦ hd.trans (h α hα)

/-- Passing to a subideal preserves `IsGeneratedInDegreeGe`. -/
theorem IsGeneratedInDegreeGe.of_le {I J : Ideal (MvPolynomial σ R)} {d : ℕ}
    (hIJ : I ≤ J) (hJ : IsGeneratedInDegreeGe J d) :
    IsGeneratedInDegreeGe I d :=
  fun α hα ↦ hJ α (hIJ hα)

/-- Every ideal satisfies `IsGeneratedInDegreeGe I 0`. -/
@[simp]
theorem isGeneratedInDegreeGe_zero (I : Ideal (MvPolynomial σ R)) :
    IsGeneratedInDegreeGe I 0 :=
  fun _ _ ↦ Nat.zero_le _

/-- Over `[Nontrivial R]`, the zero ideal `⊥` satisfies `IsGeneratedInDegreeGe ⊥ d` for all `d`. -/
@[simp]
theorem isGeneratedInDegreeGe_bot [Nontrivial R] (d : ℕ) :
    IsGeneratedInDegreeGe (⊥ : Ideal (MvPolynomial σ R)) d := by
  intro α hα
  rw [Ideal.mem_bot] at hα
  have hc := congrArg (fun p : MvPolynomial σ R ↦ p.coeff α) hα
  classical
  rw [coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
  exact absurd hc one_ne_zero

/-- Over `[Nontrivial R]`, the sum of two monomial ideals generated in degrees `≥ d` is generated
in degrees `≥ d`. -/
theorem IsGeneratedInDegreeGe.sup [Nontrivial R] {I J : Ideal (MvPolynomial σ R)} {d : ℕ}
    (hImon : IsMonomialIdeal I) (hJmon : IsMonomialIdeal J)
    (hI : IsGeneratedInDegreeGe I d) (hJ : IsGeneratedInDegreeGe J d) :
    IsGeneratedInDegreeGe (I ⊔ J) d :=
  fun α hα ↦ ((hImon.monomial_mem_sup_iff hJmon).mp hα).elim (hI α) (hJ α)

/-- Left intersection preserves `IsGeneratedInDegreeGe`. -/
theorem IsGeneratedInDegreeGe.inf_left {I J : Ideal (MvPolynomial σ R)} {d : ℕ}
    (hI : IsGeneratedInDegreeGe I d) :
    IsGeneratedInDegreeGe (I ⊓ J) d :=
  hI.of_le inf_le_left

/-- Right intersection preserves `IsGeneratedInDegreeGe`. -/
theorem IsGeneratedInDegreeGe.inf_right {I J : Ideal (MvPolynomial σ R)} {d : ℕ}
    (hJ : IsGeneratedInDegreeGe J d) :
    IsGeneratedInDegreeGe (I ⊓ J) d :=
  hJ.of_le inf_le_right

private lemma card_support_le_degree (α : σ →₀ ℕ) : α.support.card ≤ α.degree := by
  rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

private lemma degree_sum_single_one (A : Finset σ) :
    (∑ i ∈ A, Finsupp.single i (1 : ℕ)).degree = A.card := by
  rw [map_sum Finsupp.degree, Finset.sum_congr rfl fun i _ ↦ Finsupp.degree_single i 1,
    Finset.card_eq_sum_ones]

/-- Over `[Nontrivial R]`, for a squarefree monomial ideal `I`, `IsGeneratedInDegreeGe I d` holds
iff every squarefree monomial in `I` has support cardinality at least `d`. -/
theorem IsSquarefreeMonomialIdeal.isGeneratedInDegreeGe_iff [Nontrivial R]
    {I : Ideal (MvPolynomial σ R)} (hI : IsSquarefreeMonomialIdeal I) {d : ℕ} :
    IsGeneratedInDegreeGe I d ↔ ∀ A : Finset σ, squarefreeMonomial R A ∈ I → d ≤ A.card := by
  refine ⟨fun h A hA ↦ ?_, fun h α hα ↦ ?_⟩
  · rw [squarefreeMonomial_eq_monomial] at hA
    simpa [degree_sum_single_one] using h _ hA
  · rw [hI.monomial_one_mem_iff_squarefreeMonomial_mem] at hα
    exact (h α.support hα).trans (card_support_le_degree α)

/-- Over `[Nontrivial R]`, `I` is a squarefree monomial ideal generated in degrees `≥ d` if and only
if `I` is spanned by the squarefree monomials of a family `s` of finite subsets of size `≥ d`. -/
theorem isSquarefreeMonomialIdeal_and_isGeneratedInDegreeGe_iff_exists_span [Nontrivial R]
    {I : Ideal (MvPolynomial σ R)} {d : ℕ} :
    (IsSquarefreeMonomialIdeal I ∧ IsGeneratedInDegreeGe I d) ↔
      ∃ s : Set (Finset σ), (∀ A ∈ s, d ≤ A.card) ∧ I = Ideal.span (squarefreeMonomial R '' s) := by
  refine ⟨fun ⟨hI, hd⟩ ↦ ?_, fun ⟨s, hs, hspan⟩ ↦ ?_⟩
  · refine ⟨{A : Finset σ | squarefreeMonomial R A ∈ I},
      fun A hA ↦ hI.isGeneratedInDegreeGe_iff.mp hd A hA, ?_⟩
    conv_lhs => rw [← isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hI]
    rw [stanleyReisnerIdeal_def]
    congr 2
    ext A
    simp
  · subst hspan
    have hI : IsSquarefreeMonomialIdeal (Ideal.span (squarefreeMonomial R '' s)) :=
      isSquarefreeMonomialIdeal_span_image s
    refine ⟨hI, hI.isGeneratedInDegreeGe_iff.mpr fun A hA ↦ ?_⟩
    have himg : squarefreeMonomial R '' s =
        (fun m : σ →₀ ℕ ↦ monomial m (1 : R)) ''
          ((fun B : Finset σ ↦ ∑ i ∈ B, Finsupp.single i 1) '' s) := by
      ext p; simp [Set.mem_image, squarefreeMonomial_eq_monomial]
    rw [himg, squarefreeMonomial_eq_monomial, mem_ideal_span_monomial_image] at hA
    have hsupp : (∑ i ∈ A, Finsupp.single i (1 : ℕ)) ∈
        (monomial (∑ i ∈ A, Finsupp.single i (1 : ℕ)) (1 : R)).support := by
      classical
      rw [support_monomial, ite_eq_right one_ne_zero]
      exact Finset.mem_singleton_self _
    obtain ⟨_, ⟨B, hBs, rfl⟩, hle⟩ := hA _ hsupp
    rw [finset_sum_single_one_le_iff, support_finset_sum_single_one, Finset.coe_subset] at hle
    exact (hs B hBs).trans (Finset.card_le_card hle)

end SquarefreeSupportAndDegree

/-! ### 3. Squarefree Monomial Difference Poset and Degree-Slice Cardinalities -/

section SquarefreePosetCounts

variable (K : Type*) {σ : Type*} [CommSemiring K]

/-- The squarefree monomial difference poset carrier
$P_{I \setminus J} = \{A \subseteq \sigma \text{ finite} \mid x^A \in I, x^A \notin J\}$. -/
def squarefreeDiffSet (I J : Ideal (MvPolynomial σ K)) : Set (Finset σ) :=
  {A : Finset σ | squarefreeMonomial K A ∈ I ∧ squarefreeMonomial K A ∉ J}

/-- Definitional unfolding of `MvPolynomial.squarefreeDiffSet`. -/
lemma squarefreeDiffSet_def (I J : Ideal (MvPolynomial σ K)) :
    squarefreeDiffSet K I J =
      {A : Finset σ | squarefreeMonomial K A ∈ I ∧ squarefreeMonomial K A ∉ J} := by rfl

variable {K}

@[simp, grind =]
theorem mem_squarefreeDiffSet_iff {I J : Ideal (MvPolynomial σ K)} {A : Finset σ} :
    A ∈ squarefreeDiffSet K I J ↔ squarefreeMonomial K A ∈ I ∧ squarefreeMonomial K A ∉ J := by
  rfl

/-- If `I` is a squarefree monomial ideal and `¬ I ≤ J`, then `squarefreeDiffSet K I J` is
nonempty. -/
theorem squarefreeDiffSet_nonempty_of_not_le {I J : Ideal (MvPolynomial σ K)}
    (hI : IsSquarefreeMonomialIdeal I) (hIJ : ¬ I ≤ J) :
    (squarefreeDiffSet K I J).Nonempty := by
  obtain ⟨s, hspan⟩ := isSquarefreeMonomialIdeal_iff.mp hI
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  refine hIJ (hspan ▸ Ideal.span_le.mpr ?_)
  rintro _ ⟨A, hAs, rfl⟩
  by_contra hAJ
  have hmem : A ∈ squarefreeDiffSet K I J :=
    ⟨hspan ▸ Ideal.subset_span ⟨A, hAs, rfl⟩, hAJ⟩
  rw [hemp] at hmem
  exact hmem

/-- If `I` is a squarefree monomial ideal strictly containing `J`, then `squarefreeDiffSet K I J`
is nonempty. -/
theorem squarefreeDiffSet_nonempty_of_lt {I J : Ideal (MvPolynomial σ K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJI : J < I) :
    (squarefreeDiffSet K I J).Nonempty :=
  squarefreeDiffSet_nonempty_of_not_le hI (not_le_of_gt hJI)

section FintypeVars

variable [Fintype σ]

variable (K) in
/-- Finite carrier `Finset (Finset σ)` of $P_{I \setminus J}$ when `[Fintype σ]`. -/
noncomputable def squarefreeDiffFinset (I J : Ideal (MvPolynomial σ K)) : Finset (Finset σ) :=
  (Set.toFinite (squarefreeDiffSet K I J)).toFinset

variable (K) in
/-- Definitional unfolding of `MvPolynomial.squarefreeDiffFinset`. -/
lemma squarefreeDiffFinset_def (I J : Ideal (MvPolynomial σ K)) :
    squarefreeDiffFinset K I J = (Set.toFinite (squarefreeDiffSet K I J)).toFinset := by rfl

@[simp]
theorem coe_squarefreeDiffFinset (I J : Ideal (MvPolynomial σ K)) :
    (squarefreeDiffFinset K I J : Set (Finset σ)) = squarefreeDiffSet K I J :=
  Set.Finite.coe_toFinset _

@[simp, grind =]
theorem mem_squarefreeDiffFinset_iff {I J : Ideal (MvPolynomial σ K)} {A : Finset σ} :
    A ∈ squarefreeDiffFinset K I J ↔
      squarefreeMonomial K A ∈ I ∧ squarefreeMonomial K A ∉ J :=
  (Set.Finite.mem_toFinset _).trans mem_squarefreeDiffSet_iff

variable (K) in
/-- Degree-`t` slice $P_{I \setminus J, t} = \{A \in P_{I \setminus J} \mid |A| = t\}$ as a
`Finset (Finset σ)`. -/
noncomputable def squarefreeDiffDegFinset (I J : Ideal (MvPolynomial σ K)) (t : ℕ) :
    Finset (Finset σ) :=
  (squarefreeDiffFinset K I J).filter fun A ↦ A.card = t

variable (K) in
/-- Definitional unfolding of `MvPolynomial.squarefreeDiffDegFinset`. -/
lemma squarefreeDiffDegFinset_def (I J : Ideal (MvPolynomial σ K)) (t : ℕ) :
    squarefreeDiffDegFinset K I J t =
      (squarefreeDiffFinset K I J).filter fun A ↦ A.card = t := by rfl

@[simp, grind =]
theorem mem_squarefreeDiffDegFinset_iff {I J : Ideal (MvPolynomial σ K)} {t : ℕ} {A : Finset σ} :
    A ∈ squarefreeDiffDegFinset K I J t ↔
      A.card = t ∧ squarefreeMonomial K A ∈ I ∧ squarefreeMonomial K A ∉ J := by
  rw [squarefreeDiffDegFinset_def, Finset.mem_filter, and_comm, mem_squarefreeDiffFinset_iff]

variable (K) in
/-- Number $\rho_t(I \setminus J)$ of squarefree monomials of degree `t` belonging to `I \ J`. -/
noncomputable def squarefreeDiffCount (I J : Ideal (MvPolynomial σ K)) (t : ℕ) : ℕ :=
  (squarefreeDiffDegFinset K I J t).card

variable (K) in
/-- Definitional unfolding of `MvPolynomial.squarefreeDiffCount`. -/
lemma squarefreeDiffCount_def (I J : Ideal (MvPolynomial σ K)) (t : ℕ) :
    squarefreeDiffCount K I J t = (squarefreeDiffDegFinset K I J t).card := by rfl

variable (K) in
/-- Number $\rho_t(I) = \rho_t(I \setminus 0)$ of nonzero squarefree monomials of degree `t` in
`I`. -/
noncomputable def squarefreeIdealCount (I : Ideal (MvPolynomial σ K)) (t : ℕ) : ℕ :=
  squarefreeDiffCount K I ⊥ t

variable (K) in
/-- Definitional unfolding of `MvPolynomial.squarefreeIdealCount`. -/
lemma squarefreeIdealCount_def (I : Ideal (MvPolynomial σ K)) (t : ℕ) :
    squarefreeIdealCount K I t = squarefreeDiffCount K I ⊥ t := by rfl

/-- Below the generation degree lower bound `d` of `I`, `squarefreeDiffCount K I J t = 0`. -/
theorem squarefreeDiffCount_eq_zero_of_lt [Nontrivial K] {I J : Ideal (MvPolynomial σ K)}
    {d t : ℕ} (hI : IsSquarefreeMonomialIdeal I) (hd : IsGeneratedInDegreeGe I d) (ht : t < d) :
    squarefreeDiffCount K I J t = 0 := by
  rw [squarefreeDiffCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro A hA
  obtain ⟨hcard, hAI, _⟩ := mem_squarefreeDiffDegFinset_iff.mp hA
  have hle := hI.isGeneratedInDegreeGe_iff.mp hd A hAI
  omega

/-- Above `Fintype.card σ`, `squarefreeDiffCount K I J t = 0`. -/
theorem squarefreeDiffCount_eq_zero_of_gt_card {I J : Ideal (MvPolynomial σ K)} {t : ℕ}
    (ht : Fintype.card σ < t) :
    squarefreeDiffCount K I J t = 0 := by
  rw [squarefreeDiffCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro A hA
  obtain ⟨hcard, _, _⟩ := mem_squarefreeDiffDegFinset_iff.mp hA
  have hle : A.card ≤ Fintype.card σ := Finset.card_le_univ A
  omega

/-- When `J` is generated in degrees `≥ t + 1`, `squarefreeDiffCount K I J t` coincides with
`squarefreeIdealCount K I t`. -/
theorem squarefreeDiffCount_eq_squarefreeIdealCount [Nontrivial K]
    {I J : Ideal (MvPolynomial σ K)} {t : ℕ}
    (hJ : IsSquarefreeMonomialIdeal J) (hJdeg : IsGeneratedInDegreeGe J (t + 1)) :
    squarefreeDiffCount K I J t = squarefreeIdealCount K I t := by
  rw [squarefreeIdealCount_def, squarefreeDiffCount_def, squarefreeDiffCount_def]
  congr 1; ext A
  simp only [mem_squarefreeDiffDegFinset_iff]
  refine and_congr_right fun hcard ↦ and_congr_right fun _ ↦
    ⟨fun hnot hbot ↦ hnot ((bot_le : ⊥ ≤ J) hbot), fun _ hAJ ↦ ?_⟩
  have hle := hJ.isGeneratedInDegreeGe_iff.mp hJdeg A hAJ
  omega

/-- Monotonicity of `squarefreeDiffCount` in the numerator ideal `I`. -/
theorem squarefreeDiffCount_mono_left {I₁ I₂ J : Ideal (MvPolynomial σ K)} (hI : I₁ ≤ I₂)
    (t : ℕ) :
    squarefreeDiffCount K I₁ J t ≤ squarefreeDiffCount K I₂ J t := by
  refine Finset.card_le_card fun A hA ↦ ?_
  rw [mem_squarefreeDiffDegFinset_iff] at hA ⊢
  exact ⟨hA.1, hI hA.2.1, hA.2.2⟩

/-- Antitonicity of `squarefreeDiffCount` in the denominator ideal `J`. -/
theorem squarefreeDiffCount_anti_right {I J₁ J₂ : Ideal (MvPolynomial σ K)} (hJ : J₁ ≤ J₂)
    (t : ℕ) :
    squarefreeDiffCount K I J₂ t ≤ squarefreeDiffCount K I J₁ t := by
  refine Finset.card_le_card fun A hA ↦ ?_
  rw [mem_squarefreeDiffDegFinset_iff] at hA ⊢
  exact ⟨hA.1, hA.2.1, fun h ↦ hA.2.2 (hJ h)⟩

/-- If `I₁ ≤ I₂` and a degree-`t` element of `P_{I₂ \ J}` lies outside `I₁`, then
`squarefreeDiffCount K I₁ J t < squarefreeDiffCount K I₂ J t`. -/
theorem squarefreeDiffCount_lt_of_mem_sdiff {I₁ I₂ J : Ideal (MvPolynomial σ K)}
    (hI : I₁ ≤ I₂) {t : ℕ} {A : Finset σ}
    (hA : A ∈ squarefreeDiffDegFinset K I₂ J t) (hnot : squarefreeMonomial K A ∉ I₁) :
    squarefreeDiffCount K I₁ J t < squarefreeDiffCount K I₂ J t := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun B hB ↦ ?_, fun heq ↦ ?_⟩)
  · rw [mem_squarefreeDiffDegFinset_iff] at hB ⊢
    exact ⟨hB.1, hI hB.2.1, hB.2.2⟩
  · have hA1 : A ∈ squarefreeDiffDegFinset K I₁ J t := heq ▸ hA
    exact hnot (mem_squarefreeDiffDegFinset_iff.mp hA1).2.1

end FintypeVars

end SquarefreePosetCounts

/-! ### 4. Herzog–Vlădoiu–Zheng Characterization and Degree Bounds on `idealFactor` -/

section IdealFactorHVZAndDegreeBounds

variable {K σ : Type*} [Field K]

/-- **Herzog–Vlădoiu–Zheng Poset Theorem** for squarefree monomial ideal factors $I / (I \cap J)$:
the Stanley depth of `idealFactorMultigradedPiece K I J` equals the supremum of
`decompStanleyDepth v` over all finite interval partitions `(u, v)` of
`squarefreeDiffSet K I J`. -/
theorem stanleyDepth_idealFactor_eq_sSup_intervalPartition
    {I J : Ideal (MvPolynomial σ K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) :
    stanleyDepth (idealFactorMultigradedPiece K I J) =
      sSup {d : ℕ∞ | ∃ (r : ℕ) (u v : Fin r → Finset σ),
        IsIntervalPartition (squarefreeDiffSet K I J) u v ∧
        d = decompStanleyDepth v} := by
  rw [idealFactorMultigradedPiece_def,
    stanleyDepth_monomialSubquotient_eq_sSup_intervalPartition hJ hI]
  rfl

/-- Lower bound on `stanleyDepth` of $I / (I \cap J)$ from an interval partition of
`squarefreeDiffSet K I J`. -/
theorem IsIntervalPartition.le_stanleyDepth_idealFactor
    {I J : Ideal (MvPolynomial σ K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    {r : ℕ} {u v : Fin r → Finset σ}
    (hP : IsIntervalPartition (squarefreeDiffSet K I J) u v) :
    decompStanleyDepth v ≤ stanleyDepth (idealFactorMultigradedPiece K I J) := by
  rw [stanleyDepth_idealFactor_eq_sSup_intervalPartition hI hJ]
  exact le_sSup ⟨r, u, v, hP, rfl⟩

/-- Upper bound on `stanleyDepth` of $I / (I \cap J)$ by bounding every interval partition of
`squarefreeDiffSet K I J`. -/
theorem stanleyDepth_idealFactor_le_of_intervalPartition
    {I J : Ideal (MvPolynomial σ K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) {d : ℕ∞}
    (h : ∀ (r : ℕ) (u v : Fin r → Finset σ),
      IsIntervalPartition (squarefreeDiffSet K I J) u v → decompStanleyDepth v ≤ d) :
    stanleyDepth (idealFactorMultigradedPiece K I J) ≤ d := by
  rw [stanleyDepth_idealFactor_eq_sSup_intervalPartition hI hJ]
  refine sSup_le ?_
  rintro _ ⟨r, u, v, hP, rfl⟩
  exact h r u v hP

/-- **Degree lower bound on Stanley depth.** Over a finite variable set `σ`, if `I` and `J` are
squarefree monomial ideals and `I` is generated in degrees `≥ d`, then
`(d : ℕ∞) ≤ stanleyDepth (idealFactorMultigradedPiece K I J)`. -/
theorem le_stanleyDepth_idealFactor_of_isGeneratedInDegreeGe [Finite σ]
    {I J : Ideal (MvPolynomial σ K)} {d : ℕ}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hd : IsGeneratedInDegreeGe I d) :
    (d : ℕ∞) ≤ stanleyDepth (idealFactorMultigradedPiece K I J) := by
  obtain ⟨r, u, hP⟩ := exists_isIntervalPartition_singleton (Set.toFinite (squarefreeDiffSet K I J))
  refine le_trans (le_decompStanleyDepth_iff.mpr fun i ↦ ?_)
    (hP.le_stanleyDepth_idealFactor hI hJ)
  exact Nat.cast_le.mpr (hI.isGeneratedInDegreeGe_iff.mp hd (u i) (hP.left_mem i).1)

/-- **Degree-slice vanishing upper bound on Stanley depth.** Over a finite variable set `σ`, if
`I` and `J` are squarefree monomial ideals, `k ≤ m`, `0 < squarefreeDiffCount K I J k`, and
`squarefreeDiffCount K I J (m + 1) = 0`, then
`stanleyDepth (idealFactorMultigradedPiece K I J) ≤ m`. -/
theorem stanleyDepth_idealFactor_le_of_count_eq_zero [Fintype σ]
    {I J : Ideal (MvPolynomial σ K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    {k m : ℕ} (hkm : k ≤ m)
    (hk : 0 < squarefreeDiffCount K I J k)
    (hm : squarefreeDiffCount K I J (m + 1) = 0) :
    stanleyDepth (idealFactorMultigradedPiece K I J) ≤ (m : ℕ∞) := by
  refine stanleyDepth_idealFactor_le_of_intervalPartition hI hJ fun r u v hP ↦ ?_
  rw [squarefreeDiffCount_def, Finset.card_pos] at hk
  obtain ⟨W₀, hW₀⟩ := hk
  obtain ⟨hW₀_card, hW₀_I, hW₀_J⟩ := mem_squarefreeDiffDegFinset_iff.mp hW₀
  obtain ⟨i, ⟨huW₀, hW₀v⟩, _⟩ := hP.2 W₀ ⟨hW₀_I, hW₀_J⟩
  have hui_le : (u i).card ≤ m + 1 := by
    have hle : (u i).card ≤ W₀.card := Finset.card_le_card huW₀
    omega
  have hvi_le : (v i).card ≤ m := by
    by_contra! hgt
    obtain ⟨W', huW', hW'v, hW'_card⟩ := Finset.exists_subsuperset_card_eq (hP.1 i).1 hui_le hgt
    have hW'_mem : W' ∈ squarefreeDiffDegFinset K I J (m + 1) :=
      mem_squarefreeDiffDegFinset_iff.mpr ⟨hW'_card, (hP.1 i).2 W' huW' hW'v⟩
    have hpos : 0 < squarefreeDiffCount K I J (m + 1) := Finset.card_pos.mpr ⟨W', hW'_mem⟩
    omega
  exact (iInf_le _ i).trans (Nat.cast_le.mpr hvi_le)

end IdealFactorHVZAndDegreeBounds

/-! ### 5. Concrete `Fin 3` Benchmark Witnesses over `ℚ` -/

section BenchmarkWitnesses

/-- The path squarefree monomial ideal $(X_0 X_1, X_1 X_2) \subseteq \mathbb{Q}[X_0, X_1, X_2]$. -/
noncomputable def pathIdealFinThree : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span (squarefreeMonomial ℚ '' ({{0, 1}, {1, 2}} : Set (Finset (Fin 3))))

/-- Definitional unfolding of `MvPolynomial.pathIdealFinThree`. -/
lemma pathIdealFinThree_def :
    pathIdealFinThree =
      Ideal.span (squarefreeMonomial ℚ '' ({{0, 1}, {1, 2}} : Set (Finset (Fin 3)))) := by rfl

/-- The top-degree squarefree monomial ideal $(X_0 X_1 X_2) \subseteq \mathbb{Q}[X_0, X_1, X_2]$. -/
noncomputable def topMonomialIdealFinThree : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span (squarefreeMonomial ℚ '' ({{0, 1, 2}} : Set (Finset (Fin 3))))

/-- Definitional unfolding of `MvPolynomial.topMonomialIdealFinThree`. -/
lemma topMonomialIdealFinThree_def :
    topMonomialIdealFinThree =
      Ideal.span (squarefreeMonomial ℚ '' ({{0, 1, 2}} : Set (Finset (Fin 3)))) := by rfl

private lemma isSquarefree_pathIdealFinThree : IsSquarefreeMonomialIdeal pathIdealFinThree :=
  isSquarefreeMonomialIdeal_span_image _

private lemma isSquarefree_topMonomialIdealFinThree :
    IsSquarefreeMonomialIdeal topMonomialIdealFinThree :=
  isSquarefreeMonomialIdeal_span_image _

private lemma isGeneratedInDegreeGe_two_pathIdealFinThree :
    IsGeneratedInDegreeGe pathIdealFinThree 2 :=
  (isSquarefreeMonomialIdeal_and_isGeneratedInDegreeGe_iff_exists_span.mpr
    ⟨{{0, 1}, {1, 2}}, by rintro A (rfl | rfl) <;> decide, pathIdealFinThree_def⟩).2

private lemma isGeneratedInDegreeGe_three_topMonomialIdealFinThree :
    IsGeneratedInDegreeGe topMonomialIdealFinThree 3 :=
  (isSquarefreeMonomialIdeal_and_isGeneratedInDegreeGe_iff_exists_span.mpr
    ⟨{{0, 1, 2}}, by rintro A rfl; decide, topMonomialIdealFinThree_def⟩).2

private lemma pair01_mem_diff_fin_three :
    ({0, 1} : Finset (Fin 3)) ∈ squarefreeDiffSet ℚ pathIdealFinThree topMonomialIdealFinThree := by
  refine ⟨Ideal.subset_span ⟨{0, 1}, Or.inl rfl, rfl⟩, fun hmem ↦ ?_⟩
  have hle := isSquarefree_topMonomialIdealFinThree.isGeneratedInDegreeGe_iff.mp
    isGeneratedInDegreeGe_three_topMonomialIdealFinThree {0, 1} hmem
  revert hle; decide

private lemma squarefreeDiffSet_path_top_fin_three :
    squarefreeDiffSet ℚ pathIdealFinThree topMonomialIdealFinThree = {{0, 1}, {1, 2}} := by
  ext A
  simp only [mem_squarefreeDiffSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hAI, hAJ⟩ ↦ ?_, ?_⟩
  · have hge2 : 2 ≤ A.card := isSquarefree_pathIdealFinThree.isGeneratedInDegreeGe_iff.mp
      isGeneratedInDegreeGe_two_pathIdealFinThree A hAI
    have hnot_univ : A ≠ {0, 1, 2} := fun heq ↦
      hAJ (heq ▸ Ideal.subset_span ⟨{0, 1, 2}, Set.mem_singleton _, rfl⟩)
    have hnot02 : A ≠ {0, 2} := by
      rintro rfl
      let φ : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] ℚ := aeval ![1, 0, 1]
      have hker : pathIdealFinThree ≤ RingHom.ker φ.toRingHom := by
        rw [pathIdealFinThree_def, Ideal.span_le]
        rintro _ ⟨B, rfl | rfl, rfl⟩ <;> change φ (squarefreeMonomial ℚ _) = 0 <;> simp [φ]
      have h0 : φ (squarefreeMonomial ℚ {0, 2}) = 0 := hker hAI
      simp [φ] at h0
    have hcases : ∀ B : Finset (Fin 3),
        2 ≤ B.card → B ≠ {0, 1, 2} → B ≠ {0, 2} → B = {0, 1} ∨ B = {1, 2} := by decide
    exact hcases A hge2 hnot_univ hnot02
  · rintro (rfl | rfl)
    · exact pair01_mem_diff_fin_three
    · refine ⟨Ideal.subset_span ⟨{1, 2}, Or.inr rfl, rfl⟩, fun hmem ↦ ?_⟩
      have hle := isSquarefree_topMonomialIdealFinThree.isGeneratedInDegreeGe_iff.mp
        isGeneratedInDegreeGe_three_topMonomialIdealFinThree {1, 2} hmem
      revert hle; decide

/-- Positive and negative `Fin 3` witnesses for `IsIntervalPartition` on the non-degenerate
squarefree monomial poset $P_{I \setminus J}$ for $I = (X_0 X_1, X_1 X_2)$ and
$J = (X_0 X_1 X_2)$ over `ℚ`. -/
theorem exists_isIntervalPartition_idealFactor_and_not :
    Nontrivial (idealFactor pathIdealFinThree topMonomialIdealFinThree) ∧
      (∃ (u v : Fin 2 → Finset (Fin 3)),
        IsIntervalPartition
          (squarefreeDiffSet ℚ pathIdealFinThree topMonomialIdealFinThree) u v) ∧
      (∃ (u v : Fin 2 → Finset (Fin 3)),
        ¬ IsIntervalPartition
          (squarefreeDiffSet ℚ pathIdealFinThree topMonomialIdealFinThree) u v) := by
  have hnot_le : ¬ pathIdealFinThree ≤ topMonomialIdealFinThree := fun hle ↦
    pair01_mem_diff_fin_three.2 (hle pair01_mem_diff_fin_three.1)
  refine ⟨nontrivial_idealFactor_of_not_le hnot_le,
    ⟨![{0, 1}, {1, 2}], ![{0, 1}, {1, 2}], ?_⟩,
    ⟨![{0, 1}, {1, 2}], ![{0, 1, 2}, {1, 2}], fun hB ↦ ?_⟩⟩
  · rw [squarefreeDiffSet_path_top_fin_three]
    refine ⟨fun i ↦ ⟨Finset.Subset.rfl, fun w huw hwu ↦ ?_⟩, fun W hW ↦ ?_⟩
    · rw [Finset.Subset.antisymm hwu huw]; fin_cases i <;> simp
    · rcases hW with rfl | rfl
      · refine ⟨0, ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩, fun i hi ↦ ?_⟩
        fin_cases i
        · rfl
        · exfalso; have h := hi.1; revert h; decide
      · refine ⟨1, ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩, fun i hi ↦ ?_⟩
        fin_cases i
        · exfalso; have h := hi.1; revert h; decide
        · rfl
  · have hmem := hB.right_mem 0
    rw [squarefreeDiffSet_path_top_fin_three] at hmem
    rcases hmem with h | h <;> revert h <;> decide

/-- Exact evaluation `stanleyDepth (idealFactorMultigradedPiece ℚ I J) = 2` on `Fin 3` for
$I = (X_0 X_1, X_1 X_2)$ and $J = (X_0 X_1 X_2)$ via the degree lower- and upper-bound criteria. -/
theorem stanleyDepth_pathIdealFactor_fin_three :
    stanleyDepth (idealFactorMultigradedPiece ℚ pathIdealFinThree topMonomialIdealFinThree) =
      2 := by
  refine le_antisymm ?_
    (le_stanleyDepth_idealFactor_of_isGeneratedInDegreeGe
      isSquarefree_pathIdealFinThree isSquarefree_topMonomialIdealFinThree
      isGeneratedInDegreeGe_two_pathIdealFinThree)
  refine stanleyDepth_idealFactor_le_of_count_eq_zero
    isSquarefree_pathIdealFinThree isSquarefree_topMonomialIdealFinThree
    (le_rfl : 2 ≤ 2) ?_ ?_
  · rw [squarefreeDiffCount_def, Finset.card_pos]
    exact ⟨{0, 1}, mem_squarefreeDiffDegFinset_iff.mpr ⟨by decide, pair01_mem_diff_fin_three⟩⟩
  · rw [squarefreeDiffCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro A hA
    obtain ⟨hcard, hAI, hAJ⟩ := mem_squarefreeDiffDegFinset_iff.mp hA
    have hmem : A ∈ squarefreeDiffSet ℚ pathIdealFinThree topMonomialIdealFinThree := ⟨hAI, hAJ⟩
    rw [squarefreeDiffSet_path_top_fin_three] at hmem
    rcases hmem with rfl | rfl <;> revert hcard <;> decide

end BenchmarkWitnesses

end MvPolynomial
