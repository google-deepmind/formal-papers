module

public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Module Monomial Orders, Leading Data, and Module S-Vectors

Foundational definitions and leading-term API for Gröbner bases on free polynomial modules
`ι →₀ MvPolynomial σ R`: module monomials, coefficients, supports, module monomial orders
(`MonomialOrder.IsModuleMonomialOrder`), canonical position-over-term (`potEquiv`) and
term-over-position (`topEquiv`) orders, `WithBot`-valued degrees, leading monomials, leading
coefficients, leading terms, and cross-multiplied module S-vectors (`moduleSVector`).

## Main declarations

- `MonomialOrder.moduleMonomial`, `MonomialOrder.moduleCoeff`, `MonomialOrder.moduleSupport`,
  `MonomialOrder.sum_moduleSupport_moduleMonomial`: module terms, coefficient extraction, finite
  module support, and canonical support expansion.
- `MonomialOrder.IsModuleMonomialOrder`, `MonomialOrder.potEquiv`,
  `MonomialOrder.isModuleMonomialOrder_potEquiv`, `MonomialOrder.topEquiv`,
  `MonomialOrder.isModuleMonomialOrder_topEquiv`: module monomial order predicate and canonical
  POT/TOP equivalences.
- `MonomialOrder.moduleWithBotDegree`, `MonomialOrder.moduleDegree`,
  `MonomialOrder.moduleLeadingCoeff`, `MonomialOrder.moduleLeadingTerm`,
  `MonomialOrder.moduleWithBotDegree_smul_eq_sup`: leading data and unit-leading-coefficient
  scalar multiplication degree formula.
- `MonomialOrder.moduleSVector`, `MonomialOrder.moduleWithBotDegree_sub_lt`,
  `MonomialOrder.moduleWithBotDegree_moduleSVector_lt`: module S-vectors and strict leading-term
  cancellation.
-/

@[expose] public section

namespace MonomialOrder

open MvPolynomial OrderDual Finsupp Submodule
open scoped MonomialOrder

local macro "Poly" s:term:arg r:term:arg : term => `(MvPolynomial $s $r)

section ModuleMonomialSemiring
variable {σ ι R : Type*} [CommSemiring R]

/-- The module term `c X^α e_u` in `ι →₀ MvPolynomial σ R` indexed by `p = (α, u)` and `c : R`. -/
noncomputable def moduleMonomial (p : (σ →₀ ℕ) × ι) (c : R) : ι →₀ MvPolynomial σ R := single p.2
    (monomial p.1 c)

/-- Definitional unfolding of `MonomialOrder.moduleMonomial`. -/
lemma moduleMonomial_def (p : (σ →₀ ℕ) × ι) (c : R) : moduleMonomial p c = single p.2 (monomial p.1
    c) := rfl

/-- A module monomial with zero coefficient is zero. -/
@[simp, grind =] lemma moduleMonomial_zero (p : (σ →₀ ℕ) × ι) : moduleMonomial p (0 : R) = 0 := by
  simp [moduleMonomial_def]

/-- A module monomial `moduleMonomial p c` vanishes if and only if its coefficient `c` is zero. -/
@[simp, grind =] lemma moduleMonomial_eq_zero_iff {p : (σ →₀ ℕ) × ι} {c : R} :
    moduleMonomial p c = 0 ↔ c = 0 := by simp [moduleMonomial_def]

/-- Scalar multiplication by `r : R` scales the coefficient of a module monomial. -/
@[simp, grind =] lemma smul_moduleMonomial (r : R) (p : (σ →₀ ℕ) × ι) (c : R) : r • moduleMonomial
    p c = moduleMonomial p (r * c) := by simp [moduleMonomial_def, smul_monomial]

/-- Multiplying a module monomial by a scalar monomial `monomial γ a` shifts its exponent by `γ`
and multiplies its coefficient by `a`. -/
@[simp, grind =] lemma monomial_smul_moduleMonomial (γ : σ →₀ ℕ) (a : R) (p : (σ →₀ ℕ) × ι) (c : R)
    : monomial γ a • moduleMonomial p c = moduleMonomial (p.1 + γ, p.2) (a * c) := by
  simp [moduleMonomial_def, smul_single, smul_eq_mul, monomial_mul_monomial, add_comm γ p.1]

/-- The coefficient of the module monomial `p = (α, u)` in `f : ι →₀ MvPolynomial σ R`. -/
def moduleCoeff (f : ι →₀ MvPolynomial σ R) (p : (σ →₀ ℕ) × ι) : R := (f p.2).coeff p.1

/-- Definitional unfolding of `MonomialOrder.moduleCoeff`. -/
lemma moduleCoeff_def (f : ι →₀ MvPolynomial σ R) (p : (σ →₀ ℕ) × ι) : moduleCoeff f p = (f
    p.2).coeff p.1 := rfl

/-- Every module coefficient of `0` is `0`. -/
@[simp, grind =] lemma moduleCoeff_zero (p : (σ →₀ ℕ) × ι) :
    moduleCoeff (0 : ι →₀ MvPolynomial σ R) p = 0 := by simp [moduleCoeff_def]

/-- `moduleCoeff` is additive in the vector argument. -/
@[simp, grind =] lemma moduleCoeff_add (f g : ι →₀ MvPolynomial σ R) (p : (σ →₀ ℕ) × ι) :
    moduleCoeff (f + g) p = moduleCoeff f p + moduleCoeff g p := by simp [moduleCoeff_def]

/-- `moduleCoeff` commutes with scalar multiplication from `R`. -/
@[simp, grind =] lemma moduleCoeff_smul_ring (r : R) (f : ι →₀ MvPolynomial σ R)
    (p : (σ →₀ ℕ) × ι) : moduleCoeff (r • f) p = r * moduleCoeff f p := by simp [moduleCoeff_def]

/-- `moduleCoeff` distributes over finite sums. -/
lemma moduleCoeff_sum {α : Type*} (s : Finset α) (f : α → ι →₀ MvPolynomial σ R)
    (p : (σ →₀ ℕ) × ι) : moduleCoeff (∑ a ∈ s, f a) p = ∑ a ∈ s, moduleCoeff (f a) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The coefficient of `moduleMonomial p c` at its own index `p` is `c`. -/
@[simp, grind =] lemma moduleCoeff_moduleMonomial_same (p : (σ →₀ ℕ) × ι) (c : R) : moduleCoeff
    (moduleMonomial p c) p = c := by
  classical
  rw [moduleCoeff_def, moduleMonomial_def, single_eq_same, coeff_monomial, ite_eq_left_iff.2 fun h
    ↦ absurd rfl h]

/-- The coefficient of `moduleMonomial p c` at any distinct index `q ≠ p` is `0`. -/
lemma moduleCoeff_moduleMonomial_of_ne {p q : (σ →₀ ℕ) × ι} (h : p ≠ q) (c : R) : moduleCoeff
    (moduleMonomial p c) q = 0 := by
  classical
  rw [moduleCoeff_def, moduleMonomial_def, single_apply]
  split_ifs with h2
  · have h1 : p.1 ≠ q.1 := fun h1 ↦ h (Prod.ext h1 h2.symm)
    rw [coeff_monomial, ite_eq_right_iff]; exact fun h1' ↦ False.elim (h1 h1'.symm)
  · simp

/-- The coefficient of `monomial γ a • f` at the shifted index `(p.1 + γ, p.2)` equals
`a * moduleCoeff f p`. -/
lemma moduleCoeff_monomial_smul_add (γ : σ →₀ ℕ) (a : R) (f : ι →₀ MvPolynomial σ R)
    (p : (σ →₀ ℕ) × ι) :
    moduleCoeff (monomial γ a • f) (p.1 + γ, p.2) = a * moduleCoeff f p := by
  rw [moduleCoeff_def, smul_apply, smul_eq_mul, add_comm p.1 γ, coeff_monomial_mul,
    moduleCoeff_def]

/-- Extensionality of elements in `ι →₀ MvPolynomial σ R` via `MonomialOrder.moduleCoeff`. -/
theorem moduleCoeff_ext {f g : ι →₀ MvPolynomial σ R} (h : ∀ p : (σ →₀ ℕ) × ι, moduleCoeff f p =
    moduleCoeff g p) : f = g := by ext u α; exact h (α, u)

/-- A vector `f : ι →₀ MvPolynomial σ R` vanishes if and only if all of its module coefficients
vanish. -/
@[simp] theorem forall_moduleCoeff_eq_zero_iff {f : ι →₀ MvPolynomial σ R} :
    (∀ (α : σ →₀ ℕ) (u : ι), moduleCoeff f (α, u) = 0) ↔ f = 0 :=
  ⟨fun h ↦ moduleCoeff_ext fun ⟨α, u⟩ ↦ (h α u).trans (moduleCoeff_zero (α, u)).symm,
    fun h α u ↦ h ▸ moduleCoeff_zero (α, u)⟩

/-- The finite set of module monomial indices `(α, u)` with nonzero coefficient in `f`. -/
noncomputable def moduleSupport (f : ι →₀ MvPolynomial σ R) : Finset ((σ →₀ ℕ) × ι) :=
    f.support.disjiUnion (fun u ↦ (f u).support.map ⟨fun α ↦ (α, u), fun _ _ h ↦ (Prod.mk.inj
    h).1⟩)
    (fun u₁ _ u₂ _ hne ↦ Finset.disjoint_left.2 fun _ hp₁ hp₂ ↦ by
      rcases Finset.mem_map.1 hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.1 hp₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).2.symm)

/-- Membership in `moduleSupport f` holds if and only if the corresponding module coefficient is
nonzero. -/
@[simp, grind =] theorem mem_moduleSupport_iff {f : ι →₀ MvPolynomial σ R} {p : (σ →₀ ℕ) × ι} : p ∈
    moduleSupport f ↔ moduleCoeff f p ≠ 0 := by
  refine Finset.mem_disjiUnion.trans ⟨fun ⟨u, _, hp⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Finset.mem_map.1 hp with ⟨α, hα, rfl⟩
    exact MvPolynomial.mem_support_iff.1 hα
  · exact ⟨p.2, Finsupp.mem_support_iff.2 fun h0 ↦ h (by simp [moduleCoeff_def, h0]),
      Finset.mem_map.2 ⟨p.1, MvPolynomial.mem_support_iff.2 h, Prod.eta p⟩⟩

/-- Non-membership in `moduleSupport f` holds if and only if the corresponding module coefficient
is zero. -/
lemma notMem_moduleSupport_iff {f : ι →₀ MvPolynomial σ R} {p : (σ →₀ ℕ) × ι} :
    p ∉ moduleSupport f ↔ moduleCoeff f p = 0 := by rw [mem_moduleSupport_iff, not_not]

/-- The module support of `0` is empty. -/
@[simp] theorem moduleSupport_zero : moduleSupport (0 : ι →₀ MvPolynomial σ R) = ∅ := by ext; simp

/-- The module support of `f` is empty if and only if `f = 0`. -/
@[simp] theorem moduleSupport_eq_empty {f : ι →₀ MvPolynomial σ R} : moduleSupport f = ∅ ↔ f = 0 :=
  ⟨fun h ↦ moduleCoeff_ext fun p ↦ notMem_moduleSupport_iff.1 (by simp [h]),
    fun h ↦ h ▸ moduleSupport_zero⟩

/-- The module support of `f` is nonempty if and only if `f ≠ 0`. -/
@[simp] theorem moduleSupport_nonempty {f : ι →₀ MvPolynomial σ R} : (moduleSupport f).Nonempty ↔ f
    ≠ 0 := Finset.ne_empty_iff_nonempty.symm.trans moduleSupport_eq_empty.not

/-- The module support of `moduleMonomial p c` is contained in `{p}`. -/
lemma moduleSupport_moduleMonomial_subset (p : (σ →₀ ℕ) × ι) (c : R) :
    moduleSupport (moduleMonomial p c) ⊆ {p} := by
  intro q hq; rw [Finset.mem_singleton]; by_contra hne
  exact mem_moduleSupport_iff.1 hq (moduleCoeff_moduleMonomial_of_ne (Ne.symm hne) c)

private lemma supp_modMon (p : (σ →₀ ℕ) × ι) {c : R} (hc : c ≠ 0) : moduleSupport (moduleMonomial p
    c) = {p} := Finset.Subset.antisymm (moduleSupport_moduleMonomial_subset p c)
    (Finset.singleton_subset_iff.2 <| by simp [hc])

/-- Every index in `moduleSupport (f + g)` belongs to `moduleSupport f` or `moduleSupport g`. -/
lemma mem_moduleSupport_add {f g : ι →₀ MvPolynomial σ R} {p : (σ →₀ ℕ) × ι} (hp : p ∈
    moduleSupport (f + g)) : p ∈ moduleSupport f ∨ p ∈ moduleSupport g := by
  rw [mem_moduleSupport_iff, moduleCoeff_add] at hp; by_contra! h
  rw [notMem_moduleSupport_iff, notMem_moduleSupport_iff] at h
  exact hp (by rw [h.1, h.2, add_zero])

/-- Canonical expansion of `f : ι →₀ MvPolynomial σ R` over its finite `moduleSupport`. -/
theorem sum_moduleSupport_moduleMonomial (f : ι →₀ MvPolynomial σ R) :
    ∑ p ∈ moduleSupport f, moduleMonomial p (moduleCoeff f p) = f := by
  classical
  refine moduleCoeff_ext fun q ↦ ?_
  rw [moduleCoeff_sum]; by_cases hq : q ∈ moduleSupport f
  · rw [Finset.sum_eq_single q (fun p _ hpq ↦ moduleCoeff_moduleMonomial_of_ne hpq _)
        (fun h ↦ absurd hq h),
      moduleCoeff_moduleMonomial_same]
  · rw [Finset.sum_eq_zero fun p hp ↦
        moduleCoeff_moduleMonomial_of_ne (ne_of_mem_of_not_mem hp hq) _,
      notMem_moduleSupport_iff.1 hq]

private lemma mem_supp_mon_smul {γ : σ →₀ ℕ} {c : R} {f : ι →₀ Poly σ R} {p : (σ →₀ ℕ) × ι} (hp : p
    ∈ moduleSupport (monomial γ c • f)) : ∃ q ∈ moduleSupport f, p = (q.1 + γ, q.2) ∧ c *
    moduleCoeff f q ≠ 0 := by
  classical
  have hsum : monomial γ c • f = ∑ q ∈ moduleSupport f, moduleMonomial (q.1 + γ, q.2) (c *
    moduleCoeff f q) := by
    conv_lhs => rw [← sum_moduleSupport_moduleMonomial f]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ monomial_smul_moduleMonomial γ c q (moduleCoeff f q)
  rw [hsum, mem_moduleSupport_iff, moduleCoeff_sum] at hp
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp; by_cases heq : (q.1 + γ, q.2) = p
  · rw [heq, moduleCoeff_moduleMonomial_same] at hne; exact ⟨q, hq, heq.symm, hne⟩
  · exact absurd (moduleCoeff_moduleMonomial_of_ne heq (c * moduleCoeff f q)) hne

private lemma smul_as_sum (q : Poly σ R) (b : ι →₀ Poly σ R) : q • b = ∑ γ ∈ q.support, monomial γ
    (q.coeff γ) • b := by conv_lhs => rw [q.as_sum]; rw [Finset.sum_smul]
end ModuleMonomialSemiring

section ModuleMonomialRing
variable {σ ι R : Type*} [CommRing R]

/-- `moduleCoeff` commutes with negation. -/
@[simp, grind =] lemma moduleCoeff_neg (f : ι →₀ MvPolynomial σ R) (p : (σ →₀ ℕ) × ι) :
    moduleCoeff (-f) p = -moduleCoeff f p := by simp [moduleCoeff_def]

/-- `moduleCoeff` commutes with subtraction. -/
@[simp, grind =] lemma moduleCoeff_sub (f g : ι →₀ MvPolynomial σ R) (p : (σ →₀ ℕ) × ι) :
    moduleCoeff (f - g) p = moduleCoeff f p - moduleCoeff g p := by simp [moduleCoeff_def]

/-- Negating a vector preserves its module support. -/
@[simp] lemma moduleSupport_neg (f : ι →₀ MvPolynomial σ R) :
    moduleSupport (-f) = moduleSupport f := by ext; simp [mem_moduleSupport_iff]

/-- Every index in `moduleSupport (f - g)` belongs to `moduleSupport f` or `moduleSupport g`. -/
lemma mem_moduleSupport_sub {f g : ι →₀ MvPolynomial σ R} {p : (σ →₀ ℕ) × ι} (hp : p ∈
    moduleSupport (f - g)) : p ∈ moduleSupport f ∨ p ∈ moduleSupport g := by
  rw [sub_eq_add_neg] at hp
  exact (mem_moduleSupport_add hp).imp_right fun h ↦ by rwa [moduleSupport_neg] at h
end ModuleMonomialRing

section ModuleMonomialOrder
variable {σ ι Λ : Type*} [LinearOrder Λ]

/-- Predicate that `μ : ((σ →₀ ℕ) × ι) ≃ Λ` is a module monomial order. -/
def IsModuleMonomialOrder (μ : ((σ →₀ ℕ) × ι) ≃ Λ) : Prop := (∀ (p : (σ →₀ ℕ) × ι) (γ : σ →₀ ℕ), μ
    p ≤ μ (p.1 + γ, p.2)) ∧ (∀ (p₁ p₂ : (σ →₀ ℕ) × ι) (γ : σ →₀ ℕ), μ p₁ ≤ μ p₂ → μ (p₁.1 + γ,
    p₁.2) ≤ μ (p₂.1 + γ, p₂.2))

/-- Definitional unfolding of `MonomialOrder.IsModuleMonomialOrder`. -/
lemma isModuleMonomialOrder_def (μ : ((σ →₀ ℕ) × ι) ≃ Λ) : IsModuleMonomialOrder μ = ((∀ (p : (σ →₀
    ℕ) × ι) (γ : σ →₀ ℕ), μ p ≤ μ (p.1 + γ, p.2)) ∧ (∀ (p₁ p₂ : (σ →₀ ℕ) × ι) (γ : σ →₀ ℕ), μ p₁ ≤
    μ p₂ → μ (p₁.1 + γ, p₁.2) ≤ μ (p₂.1 + γ, p₂.2))) := rfl

/-- Characterization of `MonomialOrder.IsModuleMonomialOrder` via divisibility monotonicity and
translation invariance under exponent shifts. -/
@[grind =] lemma isModuleMonomialOrder_iff {μ : ((σ →₀ ℕ) × ι) ≃ Λ} : IsModuleMonomialOrder μ
    ↔ (∀ (p : (σ →₀ ℕ) × ι) (γ : σ →₀ ℕ), μ p ≤ μ (p.1 + γ, p.2)) ∧ (∀ (p₁ p₂ : (σ →₀ ℕ) × ι) (γ :
    σ →₀ ℕ), μ p₁ ≤ μ p₂ → μ (p₁.1 + γ, p₁.2) ≤ μ (p₂.1 + γ, p₂.2)) := Iff.rfl

/-- Shifting the exponent of `p` by `γ` does not decrease `μ`. -/
lemma IsModuleMonomialOrder.le_add {μ : ((σ →₀ ℕ) × ι) ≃ Λ} (hμ : IsModuleMonomialOrder μ) (p : (σ
    →₀ ℕ) × ι) (γ : σ →₀ ℕ) : μ p ≤ μ (p.1 + γ, p.2) := hμ.1 p γ

/-- Shifting both exponents by `γ` preserves weak inequalities under a module monomial order. -/
lemma IsModuleMonomialOrder.add_le_add_right {μ : ((σ →₀ ℕ) × ι) ≃ Λ} (hμ : IsModuleMonomialOrder
    μ) {p₁ p₂ : (σ →₀ ℕ) × ι} (γ : σ →₀ ℕ) (h : μ p₁ ≤ μ p₂) : μ (p₁.1 + γ, p₁.2) ≤ μ (p₂.1 + γ,
    p₂.2) := hμ.2 p₁ p₂ γ h

/-- Strict monotonicity of scalar-monomial shifts under a module monomial order. -/
theorem IsModuleMonomialOrder.lt_add {μ : ((σ →₀ ℕ) × ι) ≃ Λ} (hμ : IsModuleMonomialOrder μ) {p₁ p₂
    : (σ →₀ ℕ) × ι} (γ : σ →₀ ℕ) (h : μ p₁ < μ p₂) : μ (p₁.1 + γ, p₁.2) < μ (p₂.1 + γ, p₂.2) := by
  refine lt_of_le_of_ne (hμ.add_le_add_right γ h.le) fun heq ↦ h.ne ?_
  have hinj := μ.injective heq
  exact congrArg μ (Prod.ext (add_right_cancel (Prod.mk.inj hinj).1) (Prod.mk.inj hinj).2)

/-- Divisibility monotonicity of a module monomial order along exponent inequalities. -/
theorem IsModuleMonomialOrder.le_of_le {μ : ((σ →₀ ℕ) × ι) ≃ Λ} (hμ : IsModuleMonomialOrder μ) {α β
    : σ →₀ ℕ} (u : ι) (hab : α ≤ β) : μ (α, u) ≤ μ (β, u) := by
  obtain ⟨γ, rfl⟩ := exists_add_of_le hab; exact hμ.le_add (α, u) γ

/-- Divisibility monotonicity of `μ` when basis components agree and exponents satisfy `≤`. -/
theorem IsModuleMonomialOrder.le_of_dvd {μ : ((σ →₀ ℕ) × ι) ≃ Λ} (hμ : IsModuleMonomialOrder μ) {p
    q : (σ →₀ ℕ) × ι} (hu : p.2 = q.2) (hα : p.1 ≤ q.1) : μ p ≤ μ q := by
  rcases p with ⟨α, u⟩; rcases q with ⟨β, v⟩; subst hu; exact hμ.le_of_le u hα
end ModuleMonomialOrder

section PotAndTop
variable {σ : Type*}

/-- Canonical **position-over-term** (`POT`) equivalence into `ιᵒᵈ ×ₗ m.syn`. -/
noncomputable def potEquiv (m : MonomialOrder σ) (ι : Type*) : ((σ →₀ ℕ) × ι) ≃ ιᵒᵈ ×ₗ m.syn where
  toFun p := toLex (toDual p.2, m.toSyn p.1)
  invFun q := (m.toSyn.symm (ofLex q).2, ofDual (ofLex q).1)
  left_inv p := by simp
  right_inv q := by simp

/-- Forward application formula for `MonomialOrder.potEquiv`. -/
@[simp, grind =] lemma potEquiv_apply (m : MonomialOrder σ) (ι : Type*) (p : (σ →₀ ℕ) × ι) :
    potEquiv m ι p = toLex (toDual p.2, m.toSyn p.1) := rfl

/-- Inverse application formula for `MonomialOrder.potEquiv`. -/
@[simp, grind =] lemma potEquiv_symm_apply (m : MonomialOrder σ) (ι : Type*) (q : ιᵒᵈ ×ₗ m.syn) :
    (potEquiv m ι).symm q = (m.toSyn.symm (ofLex q).2, ofDual (ofLex q).1) := rfl

/-- Strict comparison under `potEquiv m ι` compares basis positions in reverse order first and
breaks ties on exponents under `m`. -/
lemma potEquiv_lt_iff {m : MonomialOrder σ} {ι : Type*} [LinearOrder ι] {p₁ p₂ : (σ →₀ ℕ) × ι} :
    potEquiv m ι p₁ < potEquiv m ι p₂ ↔ p₂.2 < p₁.2 ∨ p₁.2 = p₂.2 ∧ p₁.1 ≺[m] p₂.1 := by
  simp [potEquiv_apply, Prod.Lex.toLex_lt_toLex, eq_comm (a := p₁.2)]

/-- Weak comparison under `potEquiv m ι` compares basis positions in reverse order first and
breaks ties on exponents under `m`. -/
lemma potEquiv_le_iff {m : MonomialOrder σ} {ι : Type*} [LinearOrder ι] {p₁ p₂ : (σ →₀ ℕ) × ι} :
    potEquiv m ι p₁ ≤ potEquiv m ι p₂ ↔ p₂.2 < p₁.2 ∨ p₁.2 = p₂.2 ∧ p₁.1 ≼[m] p₂.1 := by
  simp [potEquiv_apply, Prod.Lex.toLex_le_toLex, eq_comm (a := p₁.2)]

/-- The position-over-term equivalence `potEquiv m ι` defines a module monomial order. -/
theorem isModuleMonomialOrder_potEquiv (m : MonomialOrder σ) (ι : Type*) [LinearOrder ι] :
    IsModuleMonomialOrder (potEquiv m ι) := by
  refine ⟨fun p γ ↦ potEquiv_le_iff.2 (Or.inr ⟨rfl, m.toSyn_monotone le_self_add⟩), fun p₁ p₂ γ h ↦
    potEquiv_le_iff.2 ?_⟩
  rcases potEquiv_le_iff.1 h with hlt | ⟨heq, hle⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, by rw [map_add, map_add]; gcongr⟩

/-- Canonical **term-over-position** (`TOP`) equivalence into `m.syn ×ₗ ιᵒᵈ`. -/
noncomputable def topEquiv (m : MonomialOrder σ) (ι : Type*) : ((σ →₀ ℕ) × ι) ≃ m.syn ×ₗ ιᵒᵈ where
  toFun p := toLex (m.toSyn p.1, toDual p.2)
  invFun q := (m.toSyn.symm (ofLex q).1, ofDual (ofLex q).2)
  left_inv p := by simp
  right_inv q := by simp

/-- Forward application formula for `MonomialOrder.topEquiv`. -/
@[simp, grind =] lemma topEquiv_apply (m : MonomialOrder σ) (ι : Type*) (p : (σ →₀ ℕ) × ι) :
    topEquiv m ι p = toLex (m.toSyn p.1, toDual p.2) := rfl

/-- Inverse application formula for `MonomialOrder.topEquiv`. -/
@[simp, grind =] lemma topEquiv_symm_apply (m : MonomialOrder σ) (ι : Type*) (q : m.syn ×ₗ ιᵒᵈ) :
    (topEquiv m ι).symm q = (m.toSyn.symm (ofLex q).1, ofDual (ofLex q).2) := rfl

/-- Weak comparison under `topEquiv m ι` compares exponents under `m` first and breaks ties on
basis positions in reverse order. -/
lemma topEquiv_le_iff {m : MonomialOrder σ} {ι : Type*} [LinearOrder ι] {p₁ p₂ : (σ →₀ ℕ) × ι} :
    topEquiv m ι p₁ ≤ topEquiv m ι p₂ ↔ p₁.1 ≺[m] p₂.1 ∨ p₁.1 = p₂.1 ∧ p₂.2 ≤ p₁.2 := by
  simp [topEquiv_apply, Prod.Lex.toLex_le_toLex, m.toSyn.injective.eq_iff]

/-- The term-over-position equivalence `topEquiv m ι` defines a module monomial order. -/
theorem isModuleMonomialOrder_topEquiv (m : MonomialOrder σ) (ι : Type*) [LinearOrder ι] :
    IsModuleMonomialOrder (topEquiv m ι) := by
  refine ⟨fun p γ ↦ ?_, fun p₁ p₂ γ h ↦ topEquiv_le_iff.2 ?_⟩
  · rcases lt_or_eq_of_le (m.toSyn_monotone (le_self_add (a := p.1) (b := γ))) with hlt | heq
    · exact topEquiv_le_iff.2 (Or.inl hlt)
    · exact topEquiv_le_iff.2 (Or.inr ⟨m.toSyn.injective heq, le_rfl⟩)
  · rcases topEquiv_le_iff.1 h with hlt | ⟨heq, hle⟩
    · exact Or.inl (by rw [map_add, map_add]; gcongr)
    · exact Or.inr ⟨congrArg (· + γ) heq, hle⟩
end PotAndTop

section LeadingDataSemiring
variable {σ ι R Λ : Type*} [CommSemiring R] [LinearOrder Λ] (μ : ((σ →₀ ℕ) × ι) ≃ Λ)

/-- The `WithBot Λ`-valued degree of `f : ι →₀ MvPolynomial σ R` under `μ` (`⊥` on `0`). -/
noncomputable def moduleWithBotDegree (f : ι →₀ MvPolynomial σ R) : WithBot Λ := (moduleSupport
    f).sup fun p ↦ (μ p : WithBot Λ)

/-- Definitional unfolding of `MonomialOrder.moduleWithBotDegree`. -/
lemma moduleWithBotDegree_def (f : ι →₀ MvPolynomial σ R) : moduleWithBotDegree μ f =
    (moduleSupport f).sup fun p ↦ (μ p : WithBot Λ) := rfl

/-- The leading module monomial `(α, u)` of a nonzero vector `f : ι →₀ MvPolynomial σ R`. -/
noncomputable def moduleDegree {f : ι →₀ MvPolynomial σ R} (hf : f ≠ 0) : (σ →₀ ℕ) × ι := μ.symm
    ((moduleSupport f).sup' (moduleSupport_nonempty.2 hf) μ)

/-- Definitional unfolding of `MonomialOrder.moduleDegree`. -/
lemma moduleDegree_def {f : ι →₀ MvPolynomial σ R} (hf : f ≠ 0) : moduleDegree μ hf = μ.symm
    ((moduleSupport f).sup' (moduleSupport_nonempty.2 hf) μ) := rfl

/-- The leading coefficient of `f : ι →₀ MvPolynomial σ R` under `μ` (`0` when `f = 0`). -/
noncomputable def moduleLeadingCoeff (f : ι →₀ MvPolynomial σ R) : R := @dite _ (f = 0)
    (Classical.dec _) (fun _ ↦ 0) (fun hf ↦ moduleCoeff f (moduleDegree μ hf))

/-- Definitional unfolding of `MonomialOrder.moduleLeadingCoeff`. -/
lemma moduleLeadingCoeff_def (f : ι →₀ MvPolynomial σ R) : moduleLeadingCoeff μ f = @dite _ (f = 0)
    (Classical.dec _) (fun _ ↦ 0) (fun hf ↦ moduleCoeff f (moduleDegree μ hf)) := rfl

/-- The leading term of `f : ι →₀ MvPolynomial σ R` under `μ` (`0` when `f = 0`). -/
noncomputable def moduleLeadingTerm (f : ι →₀ MvPolynomial σ R) : ι →₀ MvPolynomial σ R := @dite _
    (f = 0) (Classical.dec _) (fun _ ↦ 0) (fun hf ↦ moduleMonomial (moduleDegree μ hf)
    (moduleLeadingCoeff μ f))

/-- Definitional unfolding of `MonomialOrder.moduleLeadingTerm`. -/
lemma moduleLeadingTerm_def (f : ι →₀ MvPolynomial σ R) : moduleLeadingTerm μ f = @dite _ (f = 0)
    (Classical.dec _) (fun _ ↦ 0) (fun hf ↦ moduleMonomial (moduleDegree μ hf) (moduleLeadingCoeff
    μ f)) := rfl

variable {μ}

/-- The `WithBot Λ`-valued degree of `0` is `⊥`. -/
@[simp] lemma moduleWithBotDegree_zero :
    moduleWithBotDegree μ (0 : ι →₀ MvPolynomial σ R) = ⊥ := by simp [moduleWithBotDegree_def]

/-- `moduleWithBotDegree μ f = ⊥` holds if and only if `f = 0`. -/
@[simp] lemma moduleWithBotDegree_eq_bot_iff {f : ι →₀ MvPolynomial σ R} : moduleWithBotDegree μ f
    = ⊥ ↔ f = 0 := by
  rw [moduleWithBotDegree_def, Finset.sup_eq_bot_iff]
  exact ⟨fun h ↦ moduleSupport_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2 fun p hp ↦
    WithBot.coe_ne_bot (h p hp)), fun h ↦ by simp [h]⟩

/-- Congruence lemma for `moduleDegree` across equal nonzero vectors. -/
lemma moduleDegree_congr {f₁ f₂ : ι →₀ MvPolynomial σ R} (h : f₁ = f₂) (hf₁ : f₁ ≠ 0)
    (hf₂ : f₂ ≠ 0) : moduleDegree μ hf₁ = moduleDegree μ hf₂ := by subst h; rfl

/-- Evaluating `μ` on `moduleDegree μ hf` recovers the supremum of `μ` over `moduleSupport f`. -/
lemma apply_moduleDegree {f : ι →₀ MvPolynomial σ R} (hf : f ≠ 0) : μ (moduleDegree μ hf) =
    (moduleSupport f).sup' (moduleSupport_nonempty.2 hf) μ := μ.apply_symm_apply _

/-- The leading module monomial of a nonzero vector belongs to its `moduleSupport`. -/
lemma moduleDegree_mem_moduleSupport {f : ι →₀ MvPolynomial σ R} (hf : f ≠ 0) : moduleDegree μ hf ∈
    moduleSupport f := by
  obtain ⟨p, hp, heq⟩ := (moduleSupport f).exists_mem_eq_sup' (moduleSupport_nonempty.2 hf) μ
  rwa [moduleDegree_def, heq, μ.symm_apply_apply]

/-- Every index in `moduleSupport f` is bounded above by `moduleDegree μ hf` under `μ`. -/
lemma le_apply_moduleDegree {f : ι →₀ MvPolynomial σ R} (hf : f ≠ 0) {p : (σ →₀ ℕ) × ι} (hp : p ∈
    moduleSupport f) : μ p ≤ μ (moduleDegree μ hf) := apply_moduleDegree (μ := μ) hf ▸
    Finset.le_sup' μ hp

/-- Characterization of `moduleDegree μ hf` as the unique `μ`-maximal element of
`moduleSupport f`. -/
lemma moduleDegree_eq_iff {f : ι →₀ MvPolynomial σ R} (hf : f ≠ 0) {p : (σ →₀ ℕ) × ι} :
    moduleDegree μ hf = p ↔ p ∈ moduleSupport f ∧ ∀ q ∈ moduleSupport f, μ q ≤ μ p := ⟨fun h ↦ ⟨h ▸
    moduleDegree_mem_moduleSupport hf, fun _ hq ↦ h ▸ le_apply_moduleDegree hf hq⟩, fun ⟨hp, hmax⟩
    ↦ μ.injective (le_antisymm (hmax _ (moduleDegree_mem_moduleSupport hf)) (le_apply_moduleDegree
    hf hp))⟩

/-- For `f ≠ 0`, coercing `μ (moduleDegree μ hf)` to `WithBot Λ` yields `moduleWithBotDegree μ f`.
-/
@[simp] lemma coe_apply_moduleDegree {f : ι →₀ MvPolynomial σ R} (hf : f ≠ 0) : (μ (moduleDegree μ
    hf) : WithBot Λ) = moduleWithBotDegree μ f := le_antisymm (Finset.le_sup (f := fun p ↦ (μ p :
    WithBot Λ)) (moduleDegree_mem_moduleSupport hf)) (Finset.sup_le fun _ hp ↦ WithBot.coe_le_coe.2
    (le_apply_moduleDegree hf hp))

/-- Every index `p ∈ moduleSupport f` satisfies `(μ p : WithBot Λ) ≤ moduleWithBotDegree μ f`. -/
lemma le_moduleWithBotDegree {f : ι →₀ MvPolynomial σ R} {p : (σ →₀ ℕ) × ι} (hp : p ∈ moduleSupport
    f) : (μ p : WithBot Λ) ≤ moduleWithBotDegree μ f := Finset.le_sup (f := fun q ↦ (μ q : WithBot
    Λ)) hp

/-- `moduleWithBotDegree μ f ≤ b` holds if and only if every `p ∈ moduleSupport f` has
`(μ p : WithBot Λ) ≤ b`. -/
lemma moduleWithBotDegree_le_iff {f : ι →₀ MvPolynomial σ R} {b : WithBot Λ} : moduleWithBotDegree
    μ f ≤ b ↔ ∀ p ∈ moduleSupport f, (μ p : WithBot Λ) ≤ b := Finset.sup_le_iff

/-- Any index `p` strictly above `moduleWithBotDegree μ f` has zero coefficient in `f`. -/
lemma moduleCoeff_eq_zero_of_lt {f : ι →₀ MvPolynomial σ R} {p : (σ →₀ ℕ) × ι} (h :
    moduleWithBotDegree μ f < (μ p : WithBot Λ)) : moduleCoeff f p = 0 :=
    notMem_moduleSupport_iff.1 fun hp ↦ not_le_of_gt h (le_moduleWithBotDegree hp)

/-- The leading coefficient of `0` is `0`. -/
@[simp] lemma moduleLeadingCoeff_zero :
    moduleLeadingCoeff μ (0 : ι →₀ MvPolynomial σ R) = 0 := by simp [moduleLeadingCoeff_def]

/-- For `f ≠ 0`, `moduleLeadingCoeff μ f` is the coefficient at `moduleDegree μ hf`. -/
lemma moduleLeadingCoeff_of_ne_zero {f : ι →₀ MvPolynomial σ R} (hf : f ≠ 0) :
    moduleLeadingCoeff μ f = moduleCoeff f (moduleDegree μ hf) := by simp [moduleLeadingCoeff_def,
      hf]

/-- `moduleLeadingCoeff μ f = 0` holds if and only if `f = 0`. -/
@[simp] lemma moduleLeadingCoeff_eq_zero_iff {f : ι →₀ MvPolynomial σ R} : moduleLeadingCoeff μ f =
    0 ↔ f = 0 := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  rw [moduleLeadingCoeff_of_ne_zero hf]
  exact ⟨fun h ↦ absurd h (mem_moduleSupport_iff.1 (moduleDegree_mem_moduleSupport hf)), fun h ↦
    absurd h hf⟩

/-- `moduleLeadingCoeff μ f ≠ 0` holds if and only if `f ≠ 0`. -/
lemma moduleLeadingCoeff_ne_zero_iff {f : ι →₀ MvPolynomial σ R} : moduleLeadingCoeff μ f ≠ 0 ↔ f ≠
    0 := moduleLeadingCoeff_eq_zero_iff.not

/-- The leading term of `0` is `0`. -/
@[simp] lemma moduleLeadingTerm_zero :
    moduleLeadingTerm μ (0 : ι →₀ MvPolynomial σ R) = 0 := by simp [moduleLeadingTerm_def]

/-- For `f ≠ 0`, `moduleLeadingTerm μ f` is the module monomial at `moduleDegree μ hf` with
coefficient `moduleLeadingCoeff μ f`. -/
lemma moduleLeadingTerm_of_ne_zero {f : ι →₀ MvPolynomial σ R} (hf : f ≠ 0) : moduleLeadingTerm μ f
    = moduleMonomial (moduleDegree μ hf) (moduleLeadingCoeff μ f) := by
  simp [moduleLeadingTerm_def, hf]

/-- `moduleLeadingTerm μ f = 0` holds if and only if `f = 0`. -/
@[simp] lemma moduleLeadingTerm_eq_zero_iff {f : ι →₀ MvPolynomial σ R} : moduleLeadingTerm μ f = 0
    ↔ f = 0 := by by_cases hf : f = 0 <;> simp [moduleLeadingTerm_of_ne_zero, hf]

/-- The degree of `moduleMonomial p c` is bounded above by `(μ p : WithBot Λ)`. -/
lemma moduleWithBotDegree_moduleMonomial_le (p : (σ →₀ ℕ) × ι) (c : R) : moduleWithBotDegree μ
    (moduleMonomial p c) ≤ (μ p : WithBot Λ) :=
  moduleWithBotDegree_le_iff.2 fun q hq ↦ by
    rw [Finset.mem_singleton.1 (moduleSupport_moduleMonomial_subset p c hq)]

/-- For `c ≠ 0`, the degree of `moduleMonomial p c` equals `(μ p : WithBot Λ)`. -/
lemma moduleWithBotDegree_moduleMonomial_of_ne_zero (p : (σ →₀ ℕ) × ι) {c : R} (hc : c ≠ 0) :
    moduleWithBotDegree μ (moduleMonomial p c) = (μ p : WithBot Λ) := by
  simp [moduleWithBotDegree_def, supp_modMon p hc]

/-- For `c ≠ 0`, the leading module monomial of `moduleMonomial p c` is `p`. -/
lemma moduleDegree_moduleMonomial (p : (σ →₀ ℕ) × ι) {c : R} (hc : c ≠ 0) : moduleDegree μ (mt
    (moduleMonomial_eq_zero_iff (p := p)).1 hc) = p := by
  rw [moduleDegree_eq_iff, supp_modMon p hc]; simp

/-- The leading coefficient of `moduleMonomial p c` is `c`. -/
@[simp] lemma moduleLeadingCoeff_moduleMonomial (p : (σ →₀ ℕ) × ι) (c : R) : moduleLeadingCoeff μ
    (moduleMonomial p c) = c := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  rw [moduleLeadingCoeff_of_ne_zero (mt (moduleMonomial_eq_zero_iff (p := p)).1 hc),
    moduleDegree_moduleMonomial p hc, moduleCoeff_moduleMonomial_same]

/-- Every module monomial is its own leading term. -/
@[simp] lemma moduleLeadingTerm_moduleMonomial (p : (σ →₀ ℕ) × ι) (c : R) : moduleLeadingTerm μ
    (moduleMonomial p c) = moduleMonomial p c := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  rw [moduleLeadingTerm_of_ne_zero (mt (moduleMonomial_eq_zero_iff (p := p)).1 hc),
    moduleDegree_moduleMonomial p hc, moduleLeadingCoeff_moduleMonomial]

/-- The leading term of `f` has the same `WithBot Λ`-valued degree as `f`. -/
@[simp] lemma moduleWithBotDegree_moduleLeadingTerm (f : ι →₀ MvPolynomial σ R) :
    moduleWithBotDegree μ (moduleLeadingTerm μ f) = moduleWithBotDegree μ f := by
  rcases eq_or_ne f 0 with rfl | hf; · simp
  rw [moduleLeadingTerm_of_ne_zero hf, moduleWithBotDegree_moduleMonomial_of_ne_zero _
    (moduleLeadingCoeff_ne_zero_iff.2 hf), coe_apply_moduleDegree]

/-- For `f ≠ 0`, the module support of `moduleLeadingTerm μ f` is the singleton
`{moduleDegree μ hf}`. -/
lemma moduleSupport_moduleLeadingTerm {f : ι →₀ MvPolynomial σ R} (hf : f ≠ 0) :
    moduleSupport (moduleLeadingTerm μ f) = {moduleDegree μ hf} := by
  rw [moduleLeadingTerm_of_ne_zero hf]; exact supp_modMon _ (moduleLeadingCoeff_ne_zero_iff.2 hf)

/-- Ultrametric inequality for `moduleWithBotDegree` under addition. -/
lemma moduleWithBotDegree_add_le (f g : ι →₀ MvPolynomial σ R) : moduleWithBotDegree μ (f + g) ≤
    moduleWithBotDegree μ f ⊔ moduleWithBotDegree μ g := moduleWithBotDegree_le_iff.2 fun _ hp ↦
    (mem_moduleSupport_add hp).elim (fun h ↦ (le_moduleWithBotDegree h).trans le_sup_left) (fun h ↦
    (le_moduleWithBotDegree h).trans le_sup_right)

/-- Ultrametric inequality for `moduleWithBotDegree` over finite sums. -/
lemma moduleWithBotDegree_sum_le {α : Type*} (s : Finset α) (f : α → ι →₀ MvPolynomial σ R) :
    moduleWithBotDegree μ (∑ a ∈ s, f a) ≤ s.sup fun a ↦ moduleWithBotDegree μ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (moduleWithBotDegree_add_le _ _).trans (sup_le_sup_left ih _)

/-- Multiplying a nonzero vector `f` by a scalar monomial `monomial γ c` shifts its degree by at
most `γ` under a module monomial order `μ`. -/
lemma moduleWithBotDegree_monomial_smul_le (hμ : IsModuleMonomialOrder μ) (γ : σ →₀ ℕ) (c : R)
    {f : ι →₀ MvPolynomial σ R} (hf : f ≠ 0) :
    moduleWithBotDegree μ (monomial γ c • f) ≤
      (μ ((moduleDegree μ hf).1 + γ, (moduleDegree μ hf).2) : WithBot Λ) := by
  refine moduleWithBotDegree_le_iff.2 fun p hp ↦ ?_
  obtain ⟨q, hq, rfl, -⟩ := mem_supp_mon_smul hp
  exact WithBot.coe_le_coe.2 (hμ.add_le_add_right γ (le_apply_moduleDegree hf hq))

/-- For `b ≠ 0` with unit leading coefficient, `deg (q • b)` is the supremum over `q.support`. -/
theorem moduleWithBotDegree_smul_eq_sup (hμ : IsModuleMonomialOrder μ) (q : MvPolynomial σ R) {b :
    ι →₀ MvPolynomial σ R} (hb : b ≠ 0) (hbu : IsUnit (moduleLeadingCoeff μ b)) :
    moduleWithBotDegree μ (q • b) = q.support.sup fun γ ↦ (μ ((moduleDegree μ hb).1 + γ,
    (moduleDegree μ hb).2) : WithBot Λ) := by
  classical
  refine le_antisymm ?_ ?_
  · rw [smul_as_sum q b]
    exact (moduleWithBotDegree_sum_le q.support _).trans (Finset.sup_mono_fun fun γ _ ↦
      moduleWithBotDegree_monomial_smul_le hμ γ (q.coeff γ) hb)
  · rcases q.support.eq_empty_or_nonempty with hemp | hne
    · simp [hemp]
    obtain ⟨γ₀, hγ₀, hmax⟩ := q.support.exists_mem_eq_sup' hne fun γ ↦ μ ((moduleDegree μ hb).1 +
      γ, (moduleDegree μ hb).2)
    have hsup : (q.support.sup fun γ ↦ (μ ((moduleDegree μ hb).1 + γ, (moduleDegree μ hb).2) :
      WithBot Λ)) = (μ ((moduleDegree μ hb).1 + γ₀, (moduleDegree μ hb).2) : WithBot Λ) :=
      le_antisymm (Finset.sup_le fun γ hγ ↦ WithBot.coe_le_coe.2 (hmax ▸ Finset.le_sup' (fun δ ↦ μ
      ((moduleDegree μ hb).1 + δ, (moduleDegree μ hb).2)) hγ)) (Finset.le_sup (f := fun γ ↦ (μ
      ((moduleDegree μ hb).1 + γ, (moduleDegree μ hb).2) : WithBot Λ)) hγ₀)
    rw [hsup]; refine le_moduleWithBotDegree (mem_moduleSupport_iff.2 ?_)
    rw [smul_as_sum q b, moduleCoeff_sum, Finset.sum_eq_single γ₀]
    · rw [moduleCoeff_monomial_smul_add, ← moduleLeadingCoeff_of_ne_zero hb]
      exact fun h0 ↦ MvPolynomial.mem_support_iff.1 hγ₀ (hbu.mul_left_eq_zero.1 h0)
    · intro γ hγ hneγ
      refine moduleCoeff_eq_zero_of_lt
        ((moduleWithBotDegree_monomial_smul_le hμ γ _ hb).trans_lt ?_)
      exact WithBot.coe_lt_coe.2 (lt_of_le_of_ne (hmax ▸ Finset.le_sup' (fun δ ↦ μ ((moduleDegree μ
        hb).1 + δ, (moduleDegree μ hb).2)) hγ) fun heq ↦ hneγ (add_left_cancel (Prod.mk.inj
        (μ.injective heq)).1))
    · exact fun h ↦ absurd hγ₀ h
end LeadingDataSemiring

section LeadingDataRing
variable {σ ι R Λ : Type*} [CommRing R] [LinearOrder Λ] (μ : ((σ →₀ ℕ) × ι) ≃ Λ)

/-- Cross-multiplied **module S-vector** of `f` and `g` under `μ`. -/
noncomputable def moduleSVector (f g : ι →₀ MvPolynomial σ R) : ι →₀ MvPolynomial σ R := @dite _ (f
    = 0) (Classical.dec _) (fun _ ↦ 0) fun hf ↦ @dite _ (g = 0) (Classical.propDecidable _) (fun _
    ↦ 0) fun hg ↦ @ite _ ((moduleDegree μ hf).2 = (moduleDegree μ hg).2) (Classical.dec _)
    (monomial ((moduleDegree μ hg).1 - (moduleDegree μ hf).1) (moduleLeadingCoeff μ g) • f -
    monomial ((moduleDegree μ hf).1 - (moduleDegree μ hg).1) (moduleLeadingCoeff μ f) • g) 0

/-- Definitional unfolding of `MonomialOrder.moduleSVector`. -/
lemma moduleSVector_def (f g : ι →₀ MvPolynomial σ R) : moduleSVector μ f g = @dite _ (f = 0)
    (Classical.dec _) (fun _ ↦ 0) fun hf ↦ @dite _ (g = 0) (Classical.dec _) (fun _ ↦ 0) fun hg ↦
    @ite _ ((moduleDegree μ hf).2 = (moduleDegree μ hg).2) (Classical.dec _) (monomial
    ((moduleDegree μ hg).1 - (moduleDegree μ hf).1) (moduleLeadingCoeff μ g) • f - monomial
    ((moduleDegree μ hf).1 - (moduleDegree μ hg).1) (moduleLeadingCoeff μ f) • g) 0 := rfl

variable {μ}

/-- Negating a vector preserves its `WithBot Λ`-valued degree. -/
@[simp] lemma moduleWithBotDegree_neg (f : ι →₀ MvPolynomial σ R) :
    moduleWithBotDegree μ (-f) = moduleWithBotDegree μ f := by simp [moduleWithBotDegree_def]

/-- Ultrametric inequality for `moduleWithBotDegree` under subtraction. -/
lemma moduleWithBotDegree_sub_le (f g : ι →₀ MvPolynomial σ R) : moduleWithBotDegree μ (f - g) ≤
    moduleWithBotDegree μ f ⊔ moduleWithBotDegree μ g := by
  simpa [sub_eq_add_neg] using moduleWithBotDegree_add_le (μ := μ) f (-g)

/-- Subtracting `q` of degree `≤ deg f` with matching leading coefficient lowers degree. -/
theorem moduleWithBotDegree_sub_lt {f q : ι →₀ MvPolynomial σ R} (hf : f ≠ 0) (hq :
    moduleWithBotDegree μ q ≤ moduleWithBotDegree μ f) (hqf : moduleCoeff q (moduleDegree μ hf) =
    moduleLeadingCoeff μ f) : moduleWithBotDegree μ (f - q) < moduleWithBotDegree μ f := by
  refine lt_of_le_of_ne ((moduleWithBotDegree_sub_le f q).trans (sup_le le_rfl hq)) fun heq ↦ ?_
  have hfq : f - q ≠ 0 := moduleWithBotDegree_eq_bot_iff.not.1 (heq ▸
    moduleWithBotDegree_eq_bot_iff.not.2 hf)
  rw [← coe_apply_moduleDegree hfq, ← coe_apply_moduleDegree hf, WithBot.coe_inj] at heq
  have hmem := moduleDegree_mem_moduleSupport (μ := μ) hfq
  rw [μ.injective heq, mem_moduleSupport_iff, moduleCoeff_sub, hqf, moduleLeadingCoeff_of_ne_zero
    hf, sub_self] at hmem; exact hmem rfl

/-- The module S-vector with `0` on the left is `0`. -/
@[simp] lemma moduleSVector_zero_left (g : ι →₀ MvPolynomial σ R) : moduleSVector μ 0 g = 0 := by
  simp [moduleSVector_def]

/-- The module S-vector with `0` on the right is `0`. -/
@[simp] lemma moduleSVector_zero_right (f : ι →₀ MvPolynomial σ R) : moduleSVector μ f 0 = 0 := by
  by_cases hf : f = 0 <;> simp [moduleSVector_def, hf]

/-- The module S-vector of a vector with itself is `0`. -/
@[simp] lemma moduleSVector_self (f : ι →₀ MvPolynomial σ R) : moduleSVector μ f f = 0 := by
  by_cases hf : f = 0 <;> simp [moduleSVector_def, hf]

/-- Explicit formula for `moduleSVector μ f g` when `f` and `g` are nonzero with equal leading
basis positions. -/
lemma moduleSVector_of_eq {f g : ι →₀ MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) (hu :
    (moduleDegree μ hf).2 = (moduleDegree μ hg).2) : moduleSVector μ f g = monomial ((moduleDegree
    μ hg).1 - (moduleDegree μ hf).1) (moduleLeadingCoeff μ g) • f - monomial ((moduleDegree μ hf).1
    - (moduleDegree μ hg).1)
          (moduleLeadingCoeff μ f) • g := by simp [moduleSVector_def, hf, hg, hu]

/-- `moduleSVector μ f g = 0` when `f` and `g` are nonzero with distinct leading basis positions.
-/
lemma moduleSVector_of_ne {f g : ι →₀ MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) (hu :
    (moduleDegree μ hf).2 ≠ (moduleDegree μ hg).2) :
    moduleSVector μ f g = 0 := by simp [moduleSVector_def, hf, hg, hu]

/-- Any submodule containing `f` and `g` also contains their module S-vector
`moduleSVector μ f g`. -/
lemma moduleSVector_mem_submodule {M : Submodule (MvPolynomial σ R) (ι →₀ MvPolynomial σ R)} {f g :
    ι →₀ MvPolynomial σ R} (hf : f ∈ M) (hg : g ∈ M) : moduleSVector μ f g ∈ M := by
  rcases eq_or_ne f 0 with rfl | hf0; · simp
  rcases eq_or_ne g 0 with rfl | hg0; · simp
  by_cases hu : (moduleDegree μ hf0).2 = (moduleDegree μ hg0).2
  · rw [moduleSVector_of_eq hf0 hg0 hu]; exact sub_mem (M.smul_mem _ hf) (M.smul_mem _ hg)
  · rw [moduleSVector_of_ne hf0 hg0 hu]; exact M.zero_mem

private lemma add_tsub_sup (a b : σ →₀ ℕ) : a + (b - a) = a ⊔ b := by
  ext x; simp only [add_apply, Finsupp.tsub_apply, Finsupp.sup_apply]; omega

/-- Strict degree drop `< μ (α_f ⊔ α_g, u_f)` of `moduleSVector μ f g` on matching components. -/
theorem moduleWithBotDegree_moduleSVector_lt (hμ : IsModuleMonomialOrder μ) {f g : ι →₀
    MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) (hu : (moduleDegree μ hf).2 = (moduleDegree μ
    hg).2) : moduleWithBotDegree μ (moduleSVector μ f g) < (μ ((moduleDegree μ hf).1 ⊔
    (moduleDegree μ hg).1, (moduleDegree μ hf).2) : WithBot Λ) := by
  rw [moduleSVector_of_eq hf hg hu]
  set pL : (σ →₀ ℕ) × ι := ((moduleDegree μ hf).1 ⊔ (moduleDegree μ hg).1, (moduleDegree μ hf).2)
  have h1 : moduleWithBotDegree μ (monomial ((moduleDegree μ hg).1 - (moduleDegree μ hf).1)
    (moduleLeadingCoeff μ g) • f) ≤ (μ pL : WithBot Λ) := by
    simpa only [pL, add_tsub_sup] using moduleWithBotDegree_monomial_smul_le hμ
      ((moduleDegree μ hg).1 - (moduleDegree μ hf).1) (moduleLeadingCoeff μ g) hf
  have h2 : moduleWithBotDegree μ (monomial ((moduleDegree μ hf).1 - (moduleDegree μ hg).1)
    (moduleLeadingCoeff μ f) • g) ≤ (μ pL : WithBot Λ) := by
    simpa only [pL, ← hu, add_tsub_sup, sup_comm] using moduleWithBotDegree_monomial_smul_le hμ
      ((moduleDegree μ hf).1 - (moduleDegree μ hg).1) (moduleLeadingCoeff μ f) hg
  refine lt_of_le_of_ne ((moduleWithBotDegree_sub_le _ _).trans (sup_le h1 h2)) fun heq ↦ ?_
  have hs := moduleWithBotDegree_eq_bot_iff.not.1 (heq ▸ WithBot.coe_ne_bot)
  rw [← coe_apply_moduleDegree hs, WithBot.coe_inj] at heq
  have hmem := moduleDegree_mem_moduleSupport (μ := μ) hs
  rw [μ.injective heq, mem_moduleSupport_iff, moduleCoeff_sub] at hmem
  have hpL₁ : pL = ((moduleDegree μ hf).1 + ((moduleDegree μ hg).1 - (moduleDegree μ hf).1),
    (moduleDegree μ hf).2) := Prod.ext (add_tsub_sup _ _).symm rfl
  have hpL₂ : pL = ((moduleDegree μ hg).1 + ((moduleDegree μ hf).1 - (moduleDegree μ hg).1),
    (moduleDegree μ hg).2) := Prod.ext ((sup_comm _ _).trans (add_tsub_sup _ _).symm) hu
  have hc1 : moduleCoeff (monomial ((moduleDegree μ hg).1 - (moduleDegree μ hf).1)
    (moduleLeadingCoeff μ g) • f) pL = moduleLeadingCoeff μ g * moduleLeadingCoeff μ f
    := by rw [hpL₁, moduleCoeff_monomial_smul_add, moduleLeadingCoeff_of_ne_zero hf]
  have hc2 : moduleCoeff (monomial ((moduleDegree μ hf).1 - (moduleDegree μ hg).1)
    (moduleLeadingCoeff μ f) • g) pL = moduleLeadingCoeff μ f * moduleLeadingCoeff μ g
    := by rw [hpL₂, moduleCoeff_monomial_smul_add, moduleLeadingCoeff_of_ne_zero hg]
  rw [hc1, hc2, mul_comm, sub_self] at hmem; exact hmem rfl
end LeadingDataRing

end MonomialOrder
