module

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import PaperLib.RingTheory.StanleyReisner.EdgeIdealPowers
public import PaperLib.RingTheory.StanleyReisner.ReducedHomology

/-!
# Takayama's Degree Complexes and Simplicial Cone Vanishing

Defines the coordinatewise positive part `MvPolynomial.intPosPart`, the negative support
`MvPolynomial.negSupp` / `MvPolynomial.negSuppFinset`, and Takayama's degree complex
`MvPolynomial.degreeComplex` of a monomial ideal `I` in `MvPolynomial V R`, proves the
colon-radical identity `stanleyReisnerIdeal K (degreeComplex I a) = (I : x^a).radical` and the
`0`-th critical exponent equivalence `degreeComplex I a = {∅} ↔ IsZeroCriticalExponent I a`, and
establishes cone-apex vanishing for augmented simplicial homology and cohomology of lower sets
along with its application to links of degree complexes. All proofs use standard Lean axioms.

## Main declarations

- `MvPolynomial.intPosPart`, `MvPolynomial.negSupp`, `MvPolynomial.negSuppFinset`,
  `MvPolynomial.disjoint_negSupp_support_intPosPart`.
- `MvPolynomial.degreeComplex`, `MvPolynomial.degreeComplex_top`,
  `MvPolynomial.degreeComplex_anti`, `MvPolynomial.stanleyReisnerIdeal_degreeComplex`,
  `MvPolynomial.degreeComplex_eq_iic_empty_iff`.
- `MvPolynomial.finsetIndicator`, `MvPolynomial.prod_X_eq_monomial_finsetIndicator`,
  `MvPolynomial.prod_X_pow_mul_monomial`,
  `MvPolynomial.mem_degreeComplex_iff_forall_not_mem_monomial`,
  `MvPolynomial.mem_degreeComplex_of_eq_outside`.
- `LowerSet.subsingleton_augChainHomology_of_coneApex`,
  `LowerSet.subsingleton_augCochainHomology_of_coneApex`,
  `MvPolynomial.coneApex_link_degreeComplex`.

## References

* Lizhong Chu, Dancheng Lu, *The $a_0$-invariants of powers of a two-dimensional squarefree
  monomial ideal*, arXiv:2112.04844 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace MvPolynomial

section DegreeComplexAndCones

/-- Positive part `b₊ : V →₀ ℕ` of a degree vector `b : V → ℤ`, defined coordinatewise by
`max (b v) 0` (`(b v).toNat`). -/
noncomputable def intPosPart {V : Type u} [Fintype V] (b : V → ℤ) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v ↦ (b v).toNat

/-- Definitional formula for `MvPolynomial.intPosPart`. -/
theorem intPosPart_def {V : Type u} [Fintype V] (b : V → ℤ) :
    intPosPart b = Finsupp.equivFunOnFinite.symm fun v ↦ (b v).toNat := by rfl

/-- Coordinate evaluation of `MvPolynomial.intPosPart`. -/
@[simp, grind =]
theorem intPosPart_apply {V : Type u} [Fintype V] (b : V → ℤ) (v : V) :
    intPosPart b v = (b v).toNat := by rfl

/-- When `0 ≤ b v`, `(intPosPart b v : ℤ) = b v`. -/
theorem intPosPart_of_nonneg {V : Type u} [Fintype V] {b : V → ℤ} {v : V} (hv : 0 ≤ b v) :
    (intPosPart b v : ℤ) = b v := by
  simp [intPosPart_apply, Int.toNat_of_nonneg hv]

/-- When `b v < 0`, `intPosPart b v = 0`. -/
theorem intPosPart_of_neg {V : Type u} [Fintype V] {b : V → ℤ} {v : V} (hv : b v < 0) :
    intPosPart b v = 0 := by
  simp [intPosPart_apply, Int.toNat_of_nonpos hv.le]

/-- Negative coordinate set `G_b = {v ∈ V | b v < 0}` of a degree vector `b : V → ℤ`. -/
def negSupp {V : Type u} (b : V → ℤ) : Set V :=
  {v : V | b v < 0}

/-- Definitional formula for `MvPolynomial.negSupp`. -/
theorem negSupp_def {V : Type u} (b : V → ℤ) : negSupp b = {v : V | b v < 0} := by rfl

/-- Membership criterion for `MvPolynomial.negSupp`. -/
@[simp, grind =]
theorem mem_negSupp_iff {V : Type u} {b : V → ℤ} {v : V} : v ∈ negSupp b ↔ b v < 0 := by
  exact Iff.rfl

/-- `MvPolynomial.negSupp b` is disjoint from the support of `MvPolynomial.intPosPart b`. -/
theorem disjoint_negSupp_support_intPosPart {V : Type u} [Fintype V] (b : V → ℤ) :
    Disjoint (negSupp b) ((intPosPart b).support : Set V) := by
  rw [Set.disjoint_left]
  intro v hv hsupp
  rw [Finset.mem_coe, Finsupp.mem_support_iff, intPosPart_apply] at hsupp
  exact hsupp (Int.toNat_of_nonpos (mem_negSupp_iff.mp hv).le)

/-- Finset of negative coordinates `G_b = {v ∈ V | b v < 0}` when `V` is finite. -/
def negSuppFinset {V : Type u} [Fintype V] (b : V → ℤ) : Finset V :=
  Finset.univ.filter fun v ↦ b v < 0

/-- Definitional formula for `MvPolynomial.negSuppFinset`. -/
theorem negSuppFinset_def {V : Type u} [Fintype V] (b : V → ℤ) :
    negSuppFinset b = Finset.univ.filter fun v ↦ b v < 0 := by rfl

/-- Membership criterion for `MvPolynomial.negSuppFinset`. -/
@[simp, grind =]
theorem mem_negSuppFinset_iff {V : Type u} [Fintype V] {b : V → ℤ} {v : V} :
    v ∈ negSuppFinset b ↔ b v < 0 := by
  simp [negSuppFinset]

/-- Coercion of `MvPolynomial.negSuppFinset b` to `Set V` equals `MvPolynomial.negSupp b`. -/
@[simp]
theorem coe_negSuppFinset {V : Type u} [Fintype V] (b : V → ℤ) :
    (negSuppFinset b : Set V) = negSupp b := by
  ext v; simp

/-- Takayama's degree complex `\Delta_a(I)` on `V` for `a : V →₀ ℕ`, consisting of all subsets
`F ⊆ V` such that every minimal monomial generator `m` of `I` satisfies `a v < m v` for some
`v ∉ F`. -/
def degreeComplex {V : Type u} {R : Type v} [CommSemiring R] (I : Ideal (MvPolynomial V R))
    (a : V →₀ ℕ) : LowerSet (Set V) where
  carrier := {F : Set V | ∀ m ∈ minimalMonomialExponents I, ∃ v ∉ F, a v < m v}
  lower' := fun _ _ hTS hF m hm ↦
    let ⟨v, hvT, hlt⟩ := hF m hm
    ⟨v, fun hvS ↦ hvT (hTS hvS), hlt⟩

/-- Definitional expansion of `MvPolynomial.degreeComplex`. -/
theorem degreeComplex_def {V : Type u} {R : Type v} [CommSemiring R] (I : Ideal (MvPolynomial V R))
    (a : V →₀ ℕ) :
    degreeComplex I a =
      ⟨{F : Set V | ∀ m ∈ minimalMonomialExponents I, ∃ v ∉ F, a v < m v},
        fun _ _ hTS hF m hm ↦
          let ⟨v, hvT, hlt⟩ := hF m hm
          ⟨v, fun hvS ↦ hvT (hTS hvS), hlt⟩⟩ := by
  rfl

/-- Membership criterion for `MvPolynomial.degreeComplex`. -/
@[simp, grind =]
theorem mem_degreeComplex_iff {V : Type u} {R : Type v} [CommSemiring R]
    {I : Ideal (MvPolynomial V R)} {a : V →₀ ℕ} {F : Set V} :
    F ∈ degreeComplex I a ↔ ∀ m ∈ minimalMonomialExponents I, ∃ v ∉ F, a v < m v := by
  exact Iff.rfl

/-- The degree complex of the unit ideal `⊤` is the void complex `⊥`. -/
@[simp]
theorem degreeComplex_top {V : Type u} {R : Type v} [CommSemiring R] (a : V →₀ ℕ) :
    degreeComplex (⊤ : Ideal (MvPolynomial V R)) a = ⊥ := by
  refine SetLike.ext fun F ↦ ?_
  change F ∈ (degreeComplex (⊤ : Ideal (MvPolynomial V R)) a : Set (Set V)) ↔
    F ∈ ((⊥ : LowerSet (Set V)) : Set (Set V))
  rw [LowerSet.coe_bot, Set.mem_empty_iff_false, iff_false]
  intro hF
  have h0 : (0 : V →₀ ℕ) ∈ minimalMonomialExponents (⊤ : Ideal (MvPolynomial V R)) := by
    refine ⟨?_, fun _ _ _ ↦ bot_le⟩
    change (0 : V →₀ ℕ) ∈ monomialUpperSet (⊤ : Ideal (MvPolynomial V R))
    rw [mem_monomialUpperSet_iff]
    exact Submodule.mem_top
  obtain ⟨v, _, hlt⟩ := hF 0 h0
  exact Nat.not_lt_zero _ hlt

/-- `MvPolynomial.degreeComplex I` is antitone in the exponent vector `a`. -/
theorem degreeComplex_anti {V : Type u} {R : Type v} [CommSemiring R] (I : Ideal (MvPolynomial V R))
    {a b : V →₀ ℕ} (hab : a ≤ b) :
    degreeComplex I b ≤ degreeComplex I a := fun _ hF m hm ↦
  let ⟨v, hv, hlt⟩ := hF m hm
  ⟨v, hv, lt_of_le_of_lt (hab v) hlt⟩

/-- Indicator exponent vector `1_F : V →₀ ℕ` of a finite subset `F : Finset V`. -/
noncomputable def finsetIndicator {V : Type u} (F : Finset V) : V →₀ ℕ :=
  F.sum fun v ↦ Finsupp.single v 1

/-- Definitional formula for `MvPolynomial.finsetIndicator`. -/
theorem finsetIndicator_def {V : Type u} (F : Finset V) :
    finsetIndicator F = F.sum fun v ↦ Finsupp.single v 1 := by rfl

/-- Coordinate evaluation of `MvPolynomial.finsetIndicator`. -/
@[simp, grind =]
theorem finsetIndicator_apply {V : Type u} [DecidableEq V] (F : Finset V) (v : V) :
    finsetIndicator F v = if v ∈ F then 1 else 0 := by
  simp [finsetIndicator, Finsupp.single_apply]

/-- `MvPolynomial.finsetIndicator ∅ = 0`. -/
@[simp]
theorem finsetIndicator_empty {V : Type u} :
    finsetIndicator (∅ : Finset V) = 0 := by
  classical
  ext v; simp

/-- Squarefree product `∏ v ∈ F, X v` equals `monomial (finsetIndicator F) 1`. -/
theorem prod_X_eq_monomial_finsetIndicator {V : Type u} {R : Type v} [CommSemiring R]
    (F : Finset V) :
    (∏ v ∈ F, (X v : MvPolynomial V R)) = monomial (finsetIndicator F) 1 := by
  classical
  rw [finsetIndicator, ← squarefreeMonomial_eq_monomial, squarefreeMonomial_def]

/-- Product of a power of `∏ v ∈ F, X v` with a monomial `monomial a c`. -/
theorem prod_X_pow_mul_monomial {V : Type u} {R : Type v} [CommSemiring R]
    (F : Finset V) (r : ℕ) (a : V →₀ ℕ) (c : R) :
    (∏ v ∈ F, (X v : MvPolynomial V R)) ^ r * monomial a c =
      monomial (a + r • finsetIndicator F) c := by
  rw [prod_X_eq_monomial_finsetIndicator, monomial_pow, one_pow, monomial_mul_monomial,
    one_mul, add_comm]

/-- Face membership `(F : Set V) ∈ degreeComplex I a` holds if and only if no monomial
`x^a x_F^k` lies in `I`. -/
theorem mem_degreeComplex_iff_forall_not_mem_monomial {V : Type u} {K : Type v}
    [CommRing K] (I : Ideal (MvPolynomial V K)) (F : Finset V) (a : V →₀ ℕ) :
    (F : Set V) ∈ degreeComplex I a ↔
      ∀ k : ℕ, monomial (a + k • finsetIndicator F) (1 : K) ∉ I := by
  classical
  constructor
  · intro hF k hk
    rw [← mem_monomialUpperSet_iff] at hk
    obtain ⟨m, hm, hmle⟩ := exists_minimalMonomialExponents_le hk
    obtain ⟨v, hvF, hlt⟩ := hF m hm
    have hvF' : v ∉ F := by simpa using hvF
    have hmv := hmle v
    simp only [add_apply, smul_apply, smul_eq_mul, finsetIndicator_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hvF'), mul_zero, add_zero] at hmv
    exact absurd hmv (not_le_of_gt hlt)
  · intro hnot m hm
    by_contra! hle
    let k : ℕ := F.sup m
    have hmle : m ≤ a + k • finsetIndicator F := fun v ↦ by
      by_cases hv : v ∈ F
      · have hmk : m v ≤ k := Finset.le_sup hv
        simp only [add_apply, smul_apply, smul_eq_mul, finsetIndicator_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd hv h), mul_one]
        omega
      · have hv' : v ∉ (F : Set V) := by simpa using hv
        simp only [add_apply, smul_apply, smul_eq_mul, finsetIndicator_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hv), mul_zero, add_zero]
        exact hle v hv'
    exact hnot k (monomial_one_mem_of_le hmle hm.prop)

/-- The empty set lies in `degreeComplex I a` if and only if `monomial a 1 ∉ I`. -/
theorem empty_mem_degreeComplex_iff {V : Type u} {K : Type v} [CommRing K]
    (I : Ideal (MvPolynomial V K)) (a : V →₀ ℕ) :
    (∅ : Set V) ∈ degreeComplex I a ↔ monomial a (1 : K) ∉ I := by
  classical
  simpa using mem_degreeComplex_iff_forall_not_mem_monomial I (∅ : Finset V) a

/-- Membership `F ∈ degreeComplex I a` depends only on the coordinates of `a` outside `F`. -/
theorem mem_degreeComplex_of_eq_outside {V : Type u} {R : Type v} [CommSemiring R]
    (I : Ideal (MvPolynomial V R)) (F : Set V) {a₁ a₂ : V →₀ ℕ}
    (h : ∀ v ∉ F, a₁ v = a₂ v) :
    F ∈ degreeComplex I a₁ ↔ F ∈ degreeComplex I a₂ := by
  simp only [mem_degreeComplex_iff]
  constructor
  · intro h1 m hm; obtain ⟨v, hv, hlt⟩ := h1 m hm; exact ⟨v, hv, h v hv ▸ hlt⟩
  · intro h2 m hm; obtain ⟨v, hv, hlt⟩ := h2 m hm; exact ⟨v, hv, (h v hv).symm ▸ hlt⟩

/-- **Colon-radical formula**: for any monomial ideal `I`,
`stanleyReisnerIdeal K (degreeComplex I a) = (I.colon {monomial a 1}).radical`. -/
theorem stanleyReisnerIdeal_degreeComplex {V : Type u} {K : Type v} [CommRing K]
    [IsReduced K] [Nontrivial K] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (a : V →₀ ℕ) :
    stanleyReisnerIdeal K (degreeComplex I a) =
      (I.colon ({monomial a (1 : K)} : Set (MvPolynomial V K))).radical := by
  classical
  have hcol : IsMonomialIdeal (I.colon ({monomial a (1 : K)} : Set (MvPolynomial V K))) :=
    hI.isMonomialIdeal_colon_singleton_monomial a
  have hrad_sq :
      IsSquarefreeMonomialIdeal
        (I.colon ({monomial a (1 : K)} : Set (MvPolynomial V K))).radical :=
    hcol.isSquarefreeMonomialIdeal_radical
  have hsr_sq : IsSquarefreeMonomialIdeal (stanleyReisnerIdeal K (degreeComplex I a)) :=
    isSquarefreeMonomialIdeal_stanleyReisnerIdeal K _
  refine (hsr_sq.isMonomialIdeal.monomialUpperSet_subset_iff.mp ?_).antisymm
    (hrad_sq.isMonomialIdeal.monomialUpperSet_subset_iff.mp ?_)
  · intro β hβ
    simp only [SetLike.mem_coe, mem_monomialUpperSet_iff, mem_stanleyReisnerIdeal_iff] at hβ ⊢
    have hnot : (β.support : Set V) ∉ degreeComplex I a := by
      intro hmem
      exact hβ β (mem_support_iff.mpr (by simp)) (by simpa using hmem)
    rw [mem_degreeComplex_iff] at hnot
    push Not at hnot
    obtain ⟨m, hm, hmle⟩ := hnot
    let k : ℕ := β.support.sup m
    have hle : m ≤ a + k • β := fun v ↦ by
      by_cases hv : v ∈ β.support
      · have hβv : 1 ≤ β v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
        have hmkv : m v ≤ k := Finset.le_sup hv
        have hkmul : m v ≤ k * β v := hmkv.trans (Nat.le_mul_of_pos_right k hβv)
        simp only [add_apply, smul_apply, smul_eq_mul]
        omega
      · have hβ0 : β v = 0 := Finsupp.notMem_support_iff.mp hv
        have hmv : m v ≤ a v := hmle v (by simpa using hv)
        simp only [add_apply, smul_apply, smul_eq_mul, hβ0, mul_zero, add_zero]
        exact hmv
    have hmemI : monomial (k • β) (1 : K) * monomial a (1 : K) ∈ I := by
      rw [monomial_mul_monomial, mul_one, add_comm]
      exact monomial_one_mem_of_le hle hm.prop
    have hpow_mem : (monomial β (1 : K)) ^ (k + 1) ∈
        I.colon ({monomial a (1 : K)} : Set (MvPolynomial V K)) := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, pow_succ', mul_assoc, monomial_pow, one_pow]
      exact Ideal.mul_mem_left I _ hmemI
    exact ⟨k + 1, hpow_mem⟩
  · intro β hβ
    simp only [SetLike.mem_coe, mem_monomialUpperSet_iff] at hβ ⊢
    rw [Ideal.mem_radical_iff] at hβ
    obtain ⟨k, hk⟩ := hβ
    rw [Submodule.mem_colon_singleton, smul_eq_mul, monomial_pow, one_pow,
      monomial_mul_monomial, mul_one, add_comm, ← mem_monomialUpperSet_iff] at hk
    obtain ⟨m, hm, hmle⟩ := exists_minimalMonomialExponents_le hk
    rw [mem_stanleyReisnerIdeal_iff]
    intro γ hγ hγmem
    have hsupp : (β.support : Set V) ⊆ (γ.support : Set V) := by
      have hsub := Finset.mem_singleton.mp (support_monomial_subset hγ)
      rw [hsub]
    have hm_le_a : ∀ v : V, v ∉ (β.support : Set V) → m v ≤ a v := fun v hv ↦ by
      have hβ0 : β v = 0 := Finsupp.notMem_support_iff.mp (by simpa using hv)
      have hmv := hmle v
      simp only [add_apply, smul_apply, smul_eq_mul, hβ0, mul_zero, add_zero] at hmv
      exact hmv
    have hγmem' : (γ.support : Set V) ∈ degreeComplex I a := by simpa using hγmem
    obtain ⟨v, hvγ, hlt⟩ := hγmem' m hm
    have hvβ : v ∉ (β.support : Set V) := fun h ↦ hvγ (hsupp h)
    exact absurd (hm_le_a v hvβ) (not_le_of_gt hlt)

/-- `degreeComplex I a = {∅}` if and only if `a` is a `0`-th critical exponent of `I`. -/
theorem degreeComplex_eq_iic_empty_iff {V : Type u} {K : Type v} [CommRing K]
    [IsReduced K] [Nontrivial K] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I)
    (a : V →₀ ℕ) :
    (degreeComplex I a : Set (Set V)) = {∅} ↔ IsZeroCriticalExponent I a := by
  classical
  rw [isZeroCriticalExponent_def, ← stanleyReisnerIdeal_degreeComplex hI a,
    ← coordVarIdeal_univ]
  constructor
  · intro hΔ
    ext f
    rw [mem_coordVarIdeal_iff, mem_stanleyReisnerIdeal_iff]
    constructor
    · intro hf m hm
      have hsupp_ne : (m.support : Set V) ≠ ∅ := by
        intro hemp
        apply hf m hm
        change (m.support : Set V) ∈ (degreeComplex I a : Set (Set V))
        rw [hemp, hΔ, Set.mem_singleton_iff]
      have hm_ne : m.support.Nonempty := by
        by_contra hm_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hm_empty
        exact hsupp_ne (by rw [hm_empty, Finset.coe_empty])
      obtain ⟨v, hv⟩ := hm_ne
      exact ⟨v, Set.mem_univ v, Finsupp.mem_support_iff.mp hv⟩
    · intro hf m hm hmem
      change (m.support : Set V) ∈ (degreeComplex I a : Set (Set V)) at hmem
      rw [hΔ, Set.mem_singleton_iff] at hmem
      obtain ⟨v, _, hv⟩ := hf m hm
      have hv' : v ∈ (m.support : Set V) := Finsupp.mem_support_iff.mpr hv
      rw [hmem] at hv'
      exact hv'
  · intro hid
    ext F
    simp only [SetLike.mem_coe, mem_degreeComplex_iff, Set.mem_singleton_iff]
    constructor
    · intro hF
      by_contra hne
      obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp hne
      have hXv : (X v : MvPolynomial V K) ∈ stanleyReisnerIdeal K (degreeComplex I a) := by
        rw [hid, mem_coordVarIdeal_iff]
        intro m hm
        have hm0 : m = Finsupp.single v 1 := by
          rw [support_X, Finset.mem_singleton] at hm
          exact hm
        exact ⟨v, Set.mem_univ v, by simp [hm0]⟩
      rw [mem_stanleyReisnerIdeal_iff] at hXv
      have hnot : ({v} : Set V) ∉ degreeComplex I a := fun hmem ↦
        hXv (Finsupp.single v 1) (by simp [support_X]) (by simpa using hmem)
      exact hnot ((degreeComplex I a).lower (Set.singleton_subset_iff.mpr hv) hF)
    · rintro rfl m hm
      have h1 : (1 : MvPolynomial V K) ∉ stanleyReisnerIdeal K (degreeComplex I a) := by
        rw [hid, mem_coordVarIdeal_iff]
        push Not
        exact ⟨0, mem_support_iff.mpr (by simp), fun _ _ ↦ rfl⟩
      rw [mem_stanleyReisnerIdeal_iff] at h1
      push Not at h1
      obtain ⟨γ, hγ, hγmem⟩ := h1
      have hγ0 : γ = 0 := by
        rw [mem_support_iff, coeff_one] at hγ
        exact by_contra fun hne ↦ hγ (ite_eq_right_iff.mpr fun heq ↦ absurd heq hne)
      subst hγ0
      have hemp : (∅ : Set V) ∈ degreeComplex I a := by simpa using hγmem
      exact hemp m hm

end DegreeComplexAndCones

end MvPolynomial

namespace LowerSet

section ConeHomology

/-- A lower set `Δ` admitting a cone apex `v` (closed under `insert v`) has trivial augmented
simplicial chain homology in every degree `k : ℕ`. -/
theorem subsingleton_augChainHomology_of_coneApex {V : Type u} [LinearOrder V]
    {Δ : LowerSet (Set V)} {v : V} (hv : ∀ S : Set V, S ∈ Δ → insert v S ∈ Δ)
    (R : Type v) [CommRing R] (k : ℕ) :
    Subsingleton (Δ.AugChainHomology R k) := by
  classical
  let s : (m : ℕ) → Δ.AugChain R m →ₗ[R] Δ.AugChain R (m + 1) := fun m ↦
    Finsupp.linearCombination R fun σ : Δ.OrderedFace m ↦
      if h : v ∈ σ.val then 0
      else (insertSign σ.val v : R) •
        (Finsupp.single
          (⟨insert v σ.val, by rw [Finset.card_insert_of_notMem h, σ.property.1],
            by simpa only [Finset.coe_insert] using hv σ.val σ.property.2⟩ : Δ.OrderedFace (m + 1))
          (1 : R))
  have hs_single : ∀ (m : ℕ) (σ : Δ.OrderedFace m),
      s m (Finsupp.single σ (1 : R)) =
        if h : v ∈ σ.val then 0
        else (insertSign σ.val v : R) •
          (Finsupp.single
            (⟨insert v σ.val, by rw [Finset.card_insert_of_notMem h, σ.property.1],
              by simpa only [Finset.coe_insert] using hv σ.val σ.property.2⟩ : Δ.OrderedFace
                  (m + 1))
            (1 : R)) :=
    fun m σ ↦ by simp [s]
  have hzero_hom : ∀ (x : Δ.AugChain R 0), Δ.augBoundary R 0 (s 0 x) = x := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | single σ c =>
      have hσ_empty : σ.val = ∅ := Finset.card_eq_zero.mp σ.property.1
      have hvσ : v ∉ σ.val := by rw [hσ_empty]; simp
      have hsingle : Finsupp.single σ c = c • Finsupp.single σ (1 : R) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have hface : insert v σ.val = {v} := by rw [hσ_empty, Finset.insert_empty]
      have hv_mem : (({v} : Finset V) : Set V) ∈ Δ := by
        simpa only [Finset.coe_singleton, ← hface, Finset.coe_insert] using hv σ.val σ.property.2
      have hτ_eq : (⟨insert v σ.val, by rw [Finset.card_insert_of_notMem hvσ, σ.property.1],
          by simpa only [Finset.coe_insert] using hv σ.val σ.property.2⟩ : Δ.OrderedFace 1) =
          ⟨{v}, Finset.card_singleton v, hv_mem⟩ := Subtype.ext hface
      have hσ_eq : (⟨({v} : Finset V).erase v,
          (by rw [Finset.card_erase_of_mem (Finset.mem_singleton_self v),
            Finset.card_singleton]),
          Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset v {v})) hv_mem⟩ :
          Δ.OrderedFace 0) = σ :=
        Subtype.ext ((Finset.erase_singleton v).trans hσ_empty.symm)
      have hattach : ({v} : Finset V).attach = {⟨v, Finset.mem_singleton_self v⟩} := by
        ext ⟨w, hw⟩; simp [Finset.mem_singleton.mp hw]
      rw [hsingle, map_smul, map_smul, hs_single, dite_eq_right hvσ, hτ_eq, map_smul,
        augBoundary_single, hattach, Finset.sum_singleton, hσ_eq]
      simp only [hσ_empty, insertSign_def, Finset.filter_empty, Finset.card_empty, pow_zero,
        Int.cast_one, Finset.erase_singleton, one_smul]
  have hsucc_hom : ∀ (m : ℕ) (x : Δ.AugChain R (m + 1)),
      Δ.augBoundary R (m + 1) (s (m + 1) x) + s m (Δ.augBoundary R m x) = x := by
    intro m x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ =>
      simp only [map_add]
      calc _ = (Δ.augBoundary R (m + 1) (s (m + 1) x₁) + s m (Δ.augBoundary R m x₁)) +
            (Δ.augBoundary R (m + 1) (s (m + 1) x₂) + s m (Δ.augBoundary R m x₂)) := by abel
        _ = x₁ + x₂ := by rw [h₁, h₂]
    | single σ c =>
      have hsingle : Finsupp.single σ c = c • Finsupp.single σ (1 : R) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsingle, map_smul, map_smul, map_smul, map_smul, ← smul_add]
      congr 1
      by_cases hvσ : v ∈ σ.val
      · rw [hs_single, dite_eq_left hvσ, map_zero, zero_add, augBoundary_single, map_sum]
        have hterm : ∀ u : σ.val,
            s m ((insertSign (σ.val.erase u.val) u.val : R) •
              Finsupp.single
                (⟨σ.val.erase u.val,
                    (by rw [Finset.card_erase_of_mem u.property, σ.property.1]; simp),
                  Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset u.val σ.val)) σ.property.2⟩ :
                  Δ.OrderedFace m) (1 : R)) =
              if u.val = v then Finsupp.single σ (1 : R) else 0 := by
          rintro ⟨u, hu⟩
          dsimp only
          rw [map_smul, hs_single]
          by_cases huv : u = v
          · subst huv
            have hvn : u ∉ σ.val.erase u := Finset.notMem_erase u σ.val
            have hins : insert u (σ.val.erase u) = σ.val := Finset.insert_erase hu
            have hface : (⟨insert u (σ.val.erase u),
                by rw [Finset.card_insert_of_notMem hvn, Finset.card_erase_of_mem hu, σ.property.1]
                   simp,
                by simpa only [Finset.coe_insert] using
                  hv _ (Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset u σ.val))
                    σ.property.2)⟩ : Δ.OrderedFace (m + 1)) = σ := Subtype.ext hins
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), dite_eq_right hvn, smul_smul, hface,
              ← Int.cast_mul, insertSign_sq, Int.cast_one, one_smul]
          · have hvm : v ∈ σ.val.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, hvσ⟩
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv), dite_eq_left hvm, smul_zero]
        simp_rw [hterm]
        have hmem_v : (⟨v, hvσ⟩ : σ.val) ∈ σ.val.attach := Finset.mem_attach _ _
        rw [Finset.sum_eq_single ⟨v, hvσ⟩]
        · simp
        · intro u _ hne
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Subtype.ext h) hne)]
        · intro h; exact (h hmem_v).elim
      · have hv_ins : (insert v (σ.val : Set V)) ∈ Δ := hv σ.val σ.property.2
        have hv_ins' : ((insert v σ.val : Finset V) : Set V) ∈ Δ := by
          simpa only [Finset.coe_insert] using hv_ins
        rw [hs_single, dite_eq_right hvσ, map_smul, augBoundary_single, augBoundary_single,
          map_sum, Finset.smul_sum]
        let f₁ (u : V) : Δ.AugChain R (m + 1) :=
          if hu : u ∈ insert v σ.val then
            ((insertSign σ.val v : R) * (insertSign ((insert v σ.val).erase u) u : R)) •
              Finsupp.single
                (⟨(insert v σ.val).erase u,
                  (by rw [Finset.card_erase_of_mem hu, Finset.card_insert_of_notMem hvσ,
                      σ.property.1]
                      simp),
                  Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset u _)) hv_ins'⟩ :
                  Δ.OrderedFace (m + 1)) (1 : R)
          else 0
        have h1 :
            (∑ u ∈ (insert v σ.val).attach, (insertSign σ.val v : R) •
              ((insertSign ((insert v σ.val).erase u.val) u.val : R) • Finsupp.single
                (⟨(insert v σ.val).erase u.val,
                  (by rw [Finset.card_erase_of_mem u.property, Finset.card_insert_of_notMem hvσ,
                      σ.property.1]
                      simp),
                  Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset u.val _)) hv_ins'⟩ :
                  Δ.OrderedFace (m + 1)) (1 : R))) =
              Finsupp.single σ (1 : R) + ∑ u ∈ σ.val, f₁ u := by
          have hsub :
              (∑ u ∈ (insert v σ.val).attach, (insertSign σ.val v : R) •
                ((insertSign ((insert v σ.val).erase u.val) u.val : R) • Finsupp.single
                  (⟨(insert v σ.val).erase u.val,
                    (by rw [Finset.card_erase_of_mem u.property, Finset.card_insert_of_notMem hvσ,
                          σ.property.1]; simp),
                    Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset u.val _)) hv_ins'⟩ :
                    Δ.OrderedFace (m + 1)) (1 : R))) =
                ∑ u ∈ insert v σ.val, f₁ u := by
            rw [← Finset.sum_attach (insert v σ.val)]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            simp only [f₁, dite_eq_left u.property, smul_smul]
          rw [hsub, Finset.sum_insert hvσ]
          congr 1
          have hve : (insert v σ.val).erase v = σ.val := Finset.erase_insert hvσ
          simp only [f₁, dite_eq_left (Finset.mem_insert_self v σ.val), hve,
            ← Int.cast_mul, insertSign_sq, Int.cast_one, one_smul]
        have h2 :
            (∑ u ∈ σ.val.attach, s m ((insertSign (σ.val.erase u.val) u.val : R) • Finsupp.single
              (⟨σ.val.erase u.val,
                  (by rw [Finset.card_erase_of_mem u.property, σ.property.1]; simp),
                Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset u.val σ.val)) σ.property.2⟩ :
                Δ.OrderedFace m) (1 : R))) =
              ∑ u ∈ σ.val, -f₁ u := by
          rw [← Finset.sum_attach σ.val]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hu_ins : u.val ∈ insert v σ.val := Finset.mem_insert_of_mem u.property
          have huv : u.val ≠ v := fun h ↦ hvσ (h ▸ u.property)
          have hvn : v ∉ σ.val.erase u.val := fun h ↦ hvσ (Finset.mem_of_mem_erase h)
          rw [map_smul, hs_single, dite_eq_right hvn, smul_smul]
          have heq_set : insert v (σ.val.erase u.val) = (insert v σ.val).erase u.val :=
            (Finset.erase_insert_of_ne huv.symm).symm
          have hface : (⟨insert v (σ.val.erase u.val),
              by rw [Finset.card_insert_of_notMem hvn, Finset.card_erase_of_mem u.property,
                  σ.property.1]; simp,
              by simpa only [Finset.coe_insert] using
                hv _ (Δ.lower (Finset.coe_subset.mpr
                    (Finset.erase_subset u.val σ.val)) σ.property.2)⟩ :
              Δ.OrderedFace (m + 1)) =
              ⟨(insert v σ.val).erase u.val,
                by rw [Finset.card_erase_of_mem hu_ins, Finset.card_insert_of_notMem hvσ,
                    σ.property.1]
                   simp,
                Δ.lower (Finset.coe_subset.mpr (Finset.erase_subset u.val _)) hv_ins'⟩ :=
            Subtype.ext heq_set
          have hcomm :=
            insertSign_comm (σ.val.erase u.val) huv.symm hvn (Finset.notMem_erase u.val σ.val)
          rw [Finset.insert_erase u.property, heq_set] at hcomm
          have hsign : insertSign (σ.val.erase u.val) u.val * insertSign (σ.val.erase u.val) v =
              -(insertSign σ.val v * insertSign ((insert v σ.val).erase u.val) u.val) := by
            calc insertSign (σ.val.erase u.val) u.val * insertSign (σ.val.erase u.val) v
                = insertSign (σ.val.erase u.val) u.val * insertSign (σ.val.erase u.val) v *
                    (insertSign σ.val v * insertSign σ.val v) := by rw [insertSign_sq, mul_one]
              _ = -(insertSign (σ.val.erase u.val) v * insertSign σ.val v *
                    -(insertSign (σ.val.erase u.val) u.val * insertSign σ.val v)) := by ring
              _ = -(insertSign (σ.val.erase u.val) v * insertSign σ.val v *
                    (insertSign (σ.val.erase u.val) v *
                      insertSign ((insert v σ.val).erase u.val) u.val)) := by rw [← hcomm]
              _ = -(insertSign σ.val v * insertSign ((insert v σ.val).erase u.val) u.val *
                    (insertSign (σ.val.erase u.val) v * insertSign (σ.val.erase u.val) v)) := by
                        ring
              _ = -(insertSign σ.val v * insertSign ((insert v σ.val).erase u.val) u.val) := by
                  rw [insertSign_sq, mul_one]
          simp only [f₁, dite_eq_left hu_ins]
          rw [hface, ← Int.cast_mul, hsign, Int.cast_neg, Int.cast_mul, neg_smul]
        rw [h1, h2, add_assoc, ← Finset.sum_add_distrib,
          Finset.sum_eq_zero (fun _ _ ↦ add_neg_cancel _), add_zero]
  cases k with
  | zero =>
    have htop : LinearMap.range (Δ.augBoundary R 0) = ⊤ :=
      eq_top_iff.mpr fun x _ ↦ ⟨s 0 x, hzero_hom x⟩
    change Subsingleton (Δ.AugChain R 0 ⧸ LinearMap.range (Δ.augBoundary R 0))
    rw [htop]
    exact Submodule.Quotient.subsingleton_iff.mpr rfl
  | succ m =>
    rw [augChainHomology_succ]
    refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr ?_)
    rintro ⟨x, hx⟩ _
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    refine ⟨s (m + 1) x, ?_⟩
    have h := hsucc_hom m x
    rw [LinearMap.mem_ker.mp hx, map_zero, add_zero] at h
    exact h

/-- Over a field `K` on a finite linearly ordered vertex type, a lower set `Δ` admitting a cone
apex `v` has trivial augmented simplicial cohomology in every degree `k : ℕ`. -/
theorem subsingleton_augCochainHomology_of_coneApex {V : Type u} [LinearOrder V] [Fintype V]
    {Δ : LowerSet (Set V)} {v : V} (hv : ∀ S : Set V, S ∈ Δ → insert v S ∈ Δ)
    (K : Type v) [Field K] (k : ℕ) :
    Subsingleton (Δ.AugCochainHomology K k) := by
  rw [← not_nontrivial_iff_subsingleton,
    Δ.nontrivial_augCochainHomology_iff_nontrivial_augChainHomology K k,
    not_nontrivial_iff_subsingleton]
  exact subsingleton_augChainHomology_of_coneApex hv K k

end ConeHomology

end LowerSet

namespace MvPolynomial

/-- If `I` is a monomial ideal and `maxGeneratorDeg I v ≤ b v`, then `v` is a cone apex of
`(degreeComplex I (intPosPart b)).link (negSupp b)`. -/
theorem coneApex_link_degreeComplex {V : Type u} {R : Type v} [CommSemiring R] [Fintype V]
    (I : Ideal (MvPolynomial V R)) (b : V → ℤ) {v : V}
    (hv : (maxGeneratorDeg I v : ℤ) ≤ b v) :
    ∀ S : Set V, S ∈ (degreeComplex I (intPosPart b)).link (negSupp b) →
      insert v S ∈ (degreeComplex I (intPosPart b)).link (negSupp b) := by
  intro S hS
  rw [LowerSet.mem_link_iff] at hS ⊢
  have hv_nonneg : 0 ≤ b v := le_trans (Int.natCast_nonneg _) hv
  have hv_not : v ∉ negSupp b := by simp [hv_nonneg]
  refine ⟨Set.disjoint_insert_left.mpr ⟨hv_not, hS.1⟩, fun m hm ↦ ?_⟩
  obtain ⟨w, hw, hlt⟩ := hS.2 m hm
  have hwv : w ≠ v := by
    rintro rfl
    have hm_le : m w ≤ maxGeneratorDeg I w :=
      le_maxGeneratorDeg_of_mem_minimalMonomialExponents hm w
    have hbw : (intPosPart b w : ℤ) = b w := intPosPart_of_nonneg hv_nonneg
    omega
  refine ⟨w, fun hmem ↦ hw ?_, hlt⟩
  rw [Set.insert_union, Set.mem_insert_iff] at hmem
  exact hmem.resolve_left hwv

end MvPolynomial
