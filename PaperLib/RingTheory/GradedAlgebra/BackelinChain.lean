module

public import PaperLib.RingTheory.GradedAlgebra.KoszulAlgebra

/-!
# Backelin Chains and Reverse-Lexicographic Graded Differentials

This module defines Backelin's admissible chains on a finite ordered variable set
`eσ : σ ≃ Fin (Fintype.card σ)` relative to the standard monomials `m.standardMonomials I` of a
graded ideal `I : Ideal (MvPolynomial σ k)`, together with the reverse-lexicographic order on
chains and the graded chain complex used to construct linear free resolutions over
`MvPolynomial σ k ⧸ I`.

## Main declarations

* `MvPolynomial.Backelin.IsBackelinChain`, `MvPolynomial.Backelin.BackelinChain`,
  `MvPolynomial.Backelin.chainVec`, `MvPolynomial.Backelin.chainMonomial`,
  `MvPolynomial.Backelin.chainHead`, `MvPolynomial.Backelin.chainTail`.
* `MvPolynomial.Backelin.vecRevLexLt`, `MvPolynomial.Backelin.chainLt`,
  `MvPolynomial.Backelin.pairLt`.
* `MvPolynomial.Backelin.StdDeg`, `MvPolynomial.Backelin.GradedChain`,
  `MvPolynomial.Backelin.evalGraded`, `MvPolynomial.Backelin.mulMonomialGradedChain`,
  `MvPolynomial.Backelin.diffGraded`, `MvPolynomial.Backelin.chainLeadPair`,
  `MvPolynomial.Backelin.diffGraded_leading`.

## References

* Hidefumi Ohsugi, *Quadratic Gröbner bases for cut ideals of cycles and ring graphs*,
  arXiv:2609.11512 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial
open scoped MonomialOrder

namespace MvPolynomial.Backelin

section Chains

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {k : Type*} [Field k] {σ : Type*} [Fintype σ]

private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx]

/-- Backelin's recursive admissibility predicate on tuples `Fin i → Fin (Fintype.card σ)`:
adjacent entries `(x_0, x_1)` satisfy either `x_0 < x_1` or `x_0 x_1 ∉ m.standardMonomials I`,
and whenever `x_0 x_1 ∈ m.standardMonomials I`, omitting `x_1` still yields an admissible chain. -/
def IsBackelinChain {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    (eσ : σ ≃ Fin (Fintype.card σ)) : {i : ℕ} → (Fin i → Fin (Fintype.card σ)) → Prop
  | 0, _ => True
  | 1, _ => True
  | i + 2, x =>
    IsBackelinChain (m := m) (I := I) eσ (fun r : Fin (i + 1) ↦ x r.succ) ∧
      (x 0 < x 1 ∨
        Finsupp.single (eσ.symm (x 0)) 1 +
          Finsupp.single (eσ.symm (x 1)) 1 ∉ m.standardMonomials I) ∧
      (Finsupp.single (eσ.symm (x 0)) 1 +
        Finsupp.single (eσ.symm (x 1)) 1 ∈ m.standardMonomials I →
        IsBackelinChain (m := m) (I := I) eσ (Fin.cons (x 0) (fun r : Fin i ↦ x r.succ.succ)))

/-- The type of admissible Backelin chains of length `i` for `(m, I, eσ)`. -/
def BackelinChain (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k))
    (eσ : σ ≃ Fin (Fintype.card σ)) : ℕ → Type
  | 0 => Unit
  | i + 1 =>
    { x : Fin (i + 1) → Fin (Fintype.card σ) // IsBackelinChain (m := m) (I := I) eσ x }

/-- Canonical equivalence `BackelinChain m I eσ 0 ≃ Unit`. -/
def backelinChainZeroEquiv (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k))
    (eσ : σ ≃ Fin (Fintype.card σ)) :
    BackelinChain m I eσ 0 ≃ Unit :=
  Equiv.refl Unit

/-- Every `BackelinChain m I eσ i` is finite. -/
instance instFiniteBackelinChain (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i : ℕ) :
    Finite (BackelinChain m I eσ i) := by
  cases i with
  | zero => exact inferInstanceAs (Finite Unit)
  | succ i =>
    unfold BackelinChain
    infer_instance

/-- Underlying `Fin i`-indexed vector of a Backelin chain. -/
def chainVec {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} :
    {i : ℕ} → BackelinChain m I eσ i → (Fin i → Fin (Fintype.card σ))
  | 0, _ => Fin.elim0
  | _ + 1, b => b.val

/-- The underlying vector of a length-`0` Backelin chain is `Fin.elim0`. -/
@[simp]
theorem chainVec_zero {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} (b : BackelinChain m I eσ 0) :
    chainVec b = Fin.elim0 := rfl

/-- The underlying vector of a positive-length Backelin chain `b` is `b.1`. -/
@[simp]
theorem chainVec_succ {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ} (b : BackelinChain m I eσ (i + 1)) :
    chainVec b = b.val := rfl

/-- Exponent vector of the product of variables appearing in a Backelin chain. -/
noncomputable def chainMonomial {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} :
    {i : ℕ} → BackelinChain m I eσ i → (σ →₀ ℕ)
  | 0, _ => 0
  | _ + 1, b => ∑ r, Finsupp.single (eσ.symm (b.val r)) 1

/-- The monomial exponent vector of a length-`0` Backelin chain is `0`. -/
@[simp]
theorem chainMonomial_zero {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} (b : BackelinChain m I eσ 0) :
    chainMonomial b = 0 := rfl

/-- Leading variable `x_0` of a nonempty Backelin chain. -/
def chainHead {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ} (b : BackelinChain m I eσ (i + 1)) : σ :=
  eσ.symm (b.val 0)

/-- Definitional expansion of `chainHead`. -/
theorem chainHead_def {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ} (b : BackelinChain m I eσ (i + 1)) :
    chainHead b = eσ.symm (b.val 0) := rfl

/-- Tail `(x_1, ..., x_i)` of a nonempty Backelin chain. -/
def chainTail {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} :
    {i : ℕ} → BackelinChain m I eσ (i + 1) → BackelinChain m I eσ i
  | 0, _ => ()
  | _ + 1, b => ⟨fun r ↦ b.val r.succ, b.property.1⟩

/-- The tail of a length-`1` Backelin chain is `()`. -/
@[simp]
theorem chainTail_zero {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} (b : BackelinChain m I eσ 1) :
    chainTail b = () := rfl

/-- The tail of a Backelin chain of length `i + 2` drops its leading entry. -/
@[simp]
theorem chainTail_succ {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ} (b : BackelinChain m I eσ (i + 2)) :
    chainTail b = ⟨fun r ↦ b.val r.succ, b.property.1⟩ := rfl

/-- Decomposition of `chainVec b` into `Fin.cons (eσ (chainHead b)) (chainVec (chainTail b))`. -/
theorem chainVec_eq_cons {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ} (b : BackelinChain m I eσ (i + 1)) :
    chainVec b = Fin.cons (eσ (chainHead b)) (chainVec (chainTail b)) := by
  cases i with
  | zero =>
    ext r; fin_cases r; simp [chainVec, chainHead]
  | succ i =>
    ext r; refine Fin.cases ?_ (fun r' ↦ rfl) r; simp [chainVec, chainHead]

/-- Extensionality for nonempty Backelin chains via `chainHead` and `chainTail`. -/
theorem chainExt_of_head_tail {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ} {b₁ b₂ : BackelinChain m I eσ (i + 1)}
    (hh : chainHead b₁ = chainHead b₂) (ht : chainTail b₁ = chainTail b₂) :
    b₁ = b₂ := by
  apply Subtype.ext
  have hv₁ := chainVec_eq_cons b₁
  have hv₂ := chainVec_eq_cons b₂
  change chainVec b₁ = chainVec b₂
  rw [hv₁, hv₂, hh, ht]

/-- Splitting of `chainMonomial b` into
`Finsupp.single (chainHead b) 1 + chainMonomial (chainTail b)`. -/
theorem chainMonomial_eq_single_add_tail {m : MonomialOrder σ}
    {I : Ideal (MvPolynomial σ k)} {eσ : σ ≃ Fin (Fintype.card σ)}
    {i : ℕ} (b : BackelinChain m I eσ (i + 1)) :
    chainMonomial b = Finsupp.single (chainHead b) 1 + chainMonomial (chainTail b) := by
  cases i with
  | zero => simp [chainMonomial, chainHead]
  | succ i =>
    simp only [chainMonomial, chainHead, chainTail, Fin.sum_univ_succ]

/-- Right-to-left reverse-lexicographic strict order on `Fin k → Fin n`. -/
def vecRevLexLt {n : ℕ} : {k : ℕ} → (Fin k → Fin n) → (Fin k → Fin n) → Prop
  | 0, _, _ => False
  | k + 1, x, y =>
    x (Fin.last k) < y (Fin.last k) ∨
      (x (Fin.last k) = y (Fin.last k) ∧
        vecRevLexLt (fun r : Fin k ↦ x r.castSucc) (fun r : Fin k ↦ y r.castSucc))

/-- Irreflexivity of `vecRevLexLt`. -/
theorem vecRevLexLt_irrefl {n k : ℕ} (x : Fin k → Fin n) : ¬ vecRevLexLt x x := by
  induction k with
  | zero => exact id
  | succ k ih =>
    rintro (hlt | ⟨-, hrest⟩)
    · exact lt_irrefl _ hlt
    · exact ih _ hrest

/-- Transitivity of `vecRevLexLt`. -/
theorem vecRevLexLt_trans {n k : ℕ} {x y z : Fin k → Fin n}
    (hxy : vecRevLexLt x y) (hyz : vecRevLexLt y z) : vecRevLexLt x z := by
  induction k with
  | zero => exact hxy
  | succ k ih =>
    rcases hxy with h1 | ⟨heq1, hr1⟩ <;> rcases hyz with h2 | ⟨heq2, hr2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (heq2 ▸ h1)
    · exact Or.inl (heq1.symm ▸ h2)
    · exact Or.inr ⟨heq1.trans heq2, ih hr1 hr2⟩

/-- Prepending `a < b` to a common tail `v` preserves `vecRevLexLt`. -/
theorem vecRevLexLt_cons_of_eq_tail {n k : ℕ} {a b : Fin n} (hab : a < b)
    (v : Fin k → Fin n) :
    vecRevLexLt (Fin.cons a v) (Fin.cons b v) := by
  induction k with
  | zero => exact Or.inl hab
  | succ k ih =>
    refine Or.inr ⟨rfl, ?_⟩
    have h1 : (fun r : Fin (k + 1) ↦ Fin.cons (α := fun _ ↦ Fin n) a v r.castSucc) =
        Fin.cons (α := fun _ ↦ Fin n) a (fun r : Fin k ↦ v r.castSucc) := by
      ext r; cases r with | mk val isLt => cases val with | zero => rfl | succ val' => rfl
    have h2 : (fun r : Fin (k + 1) ↦ Fin.cons (α := fun _ ↦ Fin n) b v r.castSucc) =
        Fin.cons (α := fun _ ↦ Fin n) b (fun r : Fin k ↦ v r.castSucc) := by
      ext r; cases r with | mk val isLt => cases val with | zero => rfl | succ val' => rfl
    rw [h1, h2]
    exact ih (fun r : Fin k ↦ v r.castSucc)

/-- Prepending arbitrary heads `a, b` to `u < v` preserves `vecRevLexLt`. -/
theorem vecRevLexLt_cons_of_vecRevLexLt {n k : ℕ} (a b : Fin n)
    {u v : Fin k → Fin n} (huv : vecRevLexLt u v) :
    vecRevLexLt (Fin.cons a u) (Fin.cons b v) := by
  induction k with
  | zero => exact False.elim huv
  | succ k ih =>
    rcases huv with hlt | ⟨heq, hrest⟩
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      have h1 : (fun r : Fin (k + 1) ↦ Fin.cons (α := fun _ ↦ Fin n) a u r.castSucc) =
          Fin.cons (α := fun _ ↦ Fin n) a (fun r : Fin k ↦ u r.castSucc) := by
        ext r; cases r with | mk val isLt => cases val with | zero => rfl | succ val' => rfl
      have h2 : (fun r : Fin (k + 1) ↦ Fin.cons (α := fun _ ↦ Fin n) b v r.castSucc) =
          Fin.cons (α := fun _ ↦ Fin n) b (fun r : Fin k ↦ v r.castSucc) := by
        ext r; cases r with | mk val isLt => cases val with | zero => rfl | succ val' => rfl
      rw [h1, h2]
      exact ih hrest

/-- Reverse-lexicographic strict order on Backelin chains of length `i`. -/
def chainLt {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ}
    (b₁ b₂ : BackelinChain m I eσ i) : Prop :=
  vecRevLexLt (chainVec b₁) (chainVec b₂)

/-- Definitional expansion of `chainLt`. -/
theorem chainLt_def {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ}
    (b₁ b₂ : BackelinChain m I eσ i) :
    chainLt b₁ b₂ ↔ vecRevLexLt (chainVec b₁) (chainVec b₂) := Iff.rfl

/-- Irreflexivity of `chainLt`. -/
theorem chainLt_irrefl {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ} (b : BackelinChain m I eσ i) :
    ¬ chainLt b b :=
  vecRevLexLt_irrefl (chainVec b)

/-- Transitivity of `chainLt`. -/
theorem chainLt_trans {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ} {b₁ b₂ b₃ : BackelinChain m I eσ i}
    (h₁₂ : chainLt b₁ b₂) (h₂₃ : chainLt b₂ b₃) : chainLt b₁ b₃ :=
  vecRevLexLt_trans h₁₂ h₂₃

/-- Well-foundedness of `chainLt`. -/
theorem chainLt_wf {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} (i : ℕ) :
    WellFounded (chainLt (m := m) (I := I) (eσ := eσ) (i := i)) :=
  have : IsTrans (BackelinChain m I eσ i) chainLt := ⟨fun _ _ _ ↦ chainLt_trans⟩
  have : Std.Irrefl (chainLt (m := m) (I := I) (eσ := eσ) (i := i)) := ⟨chainLt_irrefl⟩
  Finite.wellFounded_of_trans_of_irrefl _

omit [Fintype σ] in
/-- Divisors of standard monomials are standard monomials. -/
theorem standardMonomials_anti {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {u v : σ →₀ ℕ} (hu : u ∈ m.standardMonomials I) (hvu : v ≤ u) :
    v ∈ m.standardMonomials I := by
  rw [m.mem_standardMonomials_iff] at hu ⊢
  intro g hgI hg0 hgv
  exact hu g hgI hg0 (hgv.trans hvu)

omit [Fintype σ] in
/-- When `G` is a quadratic Gröbner basis, if `u` is standard and `u + x` is non-standard, then
`y + x` is non-standard for some variable `y` in the support of `u`. -/
theorem exists_nonStd_pair_of_not_mem_standardMonomials
    {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    {u : σ →₀ ℕ} (hu : u ∈ m.standardMonomials I) {x : σ}
    (hx : u + Finsupp.single x 1 ∉ m.standardMonomials I) :
    ∃ y ∈ u.support, Finsupp.single y 1 + Finsupp.single x 1 ∉ m.standardMonomials I := by
  classical
  rw [hG.mem_standardMonomials_iff] at hu hx; push Not at hx
  obtain ⟨g, hgG, hg0, hgle⟩ := hx
  have hwt : (m.degree g).sum (fun _ c ↦ c) = 2 := by
    simpa [Finsupp.weight_apply] using
      hG2 g hgG (MvPolynomial.mem_support_iff.mp (m.degree_mem_support hg0))
  obtain ⟨a, ha⟩ := (Finsupp.support_nonempty_iff (f := m.degree g)).mpr
    fun h0 ↦ by rw [h0] at hwt; simp at hwt
  have ha_pos : 1 ≤ m.degree g a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
  let r : σ →₀ ℕ := m.degree g - Finsupp.single a 1
  have hdeg_r : m.degree g = r + Finsupp.single a 1 := by
    ext z; by_cases hz : z = a
    · simp [r, hz]; omega
    · simp [r, hz]
  have hr_sum : r.sum (fun _ c ↦ c) = 1 := by
    have h2 := congrArg (fun f : σ →₀ ℕ ↦ f.sum (fun _ c ↦ c)) hdeg_r
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at h2
    omega
  obtain ⟨b, hb⟩ := (Finsupp.support_nonempty_iff (f := r)).mpr
    fun h0 ↦ by rw [h0] at hr_sum; simp at hr_sum
  have hr_eq : r = Finsupp.single b 1 := by
    ext z
    rcases eq_or_ne z b with rfl | hzb
    · have hle1 : r z ≤ 1 := hr_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hb
      have hpos : 1 ≤ r z := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb)
      simp only [Finsupp.single_eq_same]; omega
    · have h0 : r z = 0 := by
        by_contra hnz
        have hpair : ({z, b} : Finset σ) ⊆ r.support := by
          intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finsupp.mem_support_iff.mpr hnz
          · exact Finset.mem_singleton.mp hw' ▸ hb
        have h2 : 2 ≤ r.sum (fun _ c ↦ c) := calc
          2 = ({z, b} : Finset σ).card := (Finset.card_pair hzb).symm
          _ = ∑ _ ∈ ({z, b} : Finset σ), 1 := by simp
          _ ≤ ∑ w ∈ ({z, b} : Finset σ), r w := Finset.sum_le_sum fun w hw ↦
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hpair hw))
          _ ≤ r.sum (fun _ c ↦ c) := Finset.sum_le_sum_of_subset hpair
        omega
      simp [Finsupp.single_eq_of_ne hzb, h0]
  have hdeg_eq : m.degree g = Finsupp.single a 1 + Finsupp.single b 1 := by
    rw [hdeg_r, hr_eq, add_comm]
  have ha_or_hb : a = x ∨ b = x := by
    by_contra! hne
    refine hu g hgG hg0 fun z ↦ ?_
    have hz := hgle z; simp only [add_apply, Finsupp.single_apply] at hz
    split_ifs at hz with hzx
    · rw [hzx, hdeg_eq]
      simp only [add_apply, Finsupp.single_eq_of_ne hne.1.symm,
        Finsupp.single_eq_of_ne hne.2.symm] at hz ⊢
      omega
    · simpa using hz
  have hfinish : ∀ y, m.degree g = Finsupp.single x 1 + Finsupp.single y 1 →
      ∃ z ∈ u.support, Finsupp.single z 1 + Finsupp.single x 1 ∉ m.standardMonomials I := by
    intro y hxy
    refine ⟨y, ?_, fun hstd ↦
      (hG.mem_standardMonomials_iff.mp hstd) g hgG hg0 (by rw [hxy, add_comm])⟩
    by_contra hy_not
    have huy : u y = 0 := Finsupp.notMem_support_iff.mp hy_not
    have hxy_ne : x ≠ y := fun hxy' ↦ by
      have h2 := hgle x; rw [hxy, hxy'] at h2; simp [huy] at h2
    have h2 := hgle y; rw [hxy] at h2; simp [huy, Finsupp.single_eq_of_ne hxy_ne.symm] at h2
  rcases ha_or_hb with rfl | rfl
  · exact hfinish b hdeg_eq
  · exact hfinish a (hdeg_eq.trans (add_comm _ _))

/-- Standard monomials of `I` with respect to `m` of total degree `d`. -/
abbrev StdDeg (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) (d : ℕ) :=
  ↥(m.standardMonomials I ∩ {c : σ →₀ ℕ | Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) c = d})

/-- `k`-linear combinations of pairs `(u, b)` where `u` is a standard monomial of degree `d`
and `b` is a Backelin chain of length `i`. -/
abbrev GradedChain (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d : ℕ) :=
  (StdDeg m I d × BackelinChain m I eσ i) →₀ k

/-- Total multidegree `u + chainMonomial b` of a basis element `(u, b)`. -/
noncomputable def totExp {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p : StdDeg m I d × BackelinChain m I eσ i) : σ →₀ ℕ :=
  p.1.val + chainMonomial p.2

/-- Definitional expansion of `totExp`. -/
theorem totExp_def {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p : StdDeg m I d × BackelinChain m I eσ i) :
    totExp p = p.1.val + chainMonomial p.2 := rfl

/-- Evaluation map from `GradedChain m I eσ i d` to the free module
`BackelinChain m I eσ i →₀ (MvPolynomial σ k ⧸ I)`. -/
noncomputable def evalGraded {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} (i d : ℕ) :
    GradedChain m I eσ i d →ₗ[k] (BackelinChain m I eσ i →₀ (MvPolynomial σ k ⧸ I)) :=
  Finsupp.linearCombination k fun p ↦
    Ideal.Quotient.mk I (monomial p.1.val 1) • Finsupp.single p.2 1

/-- Evaluation of `evalGraded` on a single basis pair `Finsupp.single p c`. -/
theorem evalGraded_single {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} (i d : ℕ)
    (p : StdDeg m I d × BackelinChain m I eσ i) (c : k) :
    evalGraded i d (Finsupp.single p c) =
      c • (Ideal.Quotient.mk I (monomial p.1.val 1) • Finsupp.single p.2 1) := by
  rw [evalGraded, Finsupp.linearCombination_single]

/-- Every coordinate of `evalGraded i d γ` lies in the degree-`d` homogeneous piece of
`MvPolynomial σ k ⧸ I`. -/
theorem evalGraded_mem_deg {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} (i d : ℕ)
    (γ : GradedChain m I eσ i d) (b : BackelinChain m I eσ i) :
    evalGraded i d γ b ∈
      (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ)) d).map
        (Ideal.Quotient.mkₐ k I).toLinearMap := by
  classical
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add γ₁ γ₂ ih₁ ih₂ => rw [map_add, add_apply]; exact Submodule.add_mem _ ih₁ ih₂
  | single p c =>
    rw [evalGraded_single, smul_apply, smul_apply, Finsupp.single_apply]
    split_ifs with hpb
    · subst hpb
      refine Submodule.smul_mem _ c (Submodule.mem_map.mpr ⟨monomial p.1.val 1, ?_, by simp⟩)
      rw [mem_weightedHomogeneousSubmodule]
      exact isWeightedHomogeneous_monomial _ _ _ p.1.property.2
    · simp

/-- Injectivity of `evalGraded i d` via the standard-monomial Macaulay basis. -/
theorem evalGraded_injective {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)} (hG : m.IsGroebnerBasis G I)
    (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d : ℕ) :
    Function.Injective (evalGraded (m := m) (I := I) (eσ := eσ) i d) := by
  classical
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro γ hγ; rw [LinearMap.mem_ker] at hγ; ext ⟨u, b⟩; simp only [zero_apply]
  have hb := congrArg (fun f : BackelinChain m I eσ i →₀ (MvPolynomial σ k ⧸ I) ↦ f b) hγ
  simp only [zero_apply] at hb
  let Bstd := hG.basisMapWeightedHomogeneousSubmodule hG_unit hhom d
  have hmem_deg := evalGraded_mem_deg i d γ b
  have hrepr := congrArg (fun x ↦ Bstd.repr x u) (Subtype.ext hb :
    (⟨evalGraded i d γ b, hmem_deg⟩ :
      (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ)) d).map
        (Ideal.Quotient.mkₐ k I).toLinearMap) = 0)
  rw [map_zero, zero_apply] at hrepr
  have hcalc : ∀ (η : GradedChain m I eσ i d) (hη : evalGraded i d η b ∈ _),
      Bstd.repr ⟨evalGraded i d η b, hη⟩ u = η (u, b) := by
    intro η
    induction η using Finsupp.induction_linear with
    | zero =>
      intro h0
      have heq : (⟨evalGraded i d 0 b, h0⟩ :
          (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ)) d).map
            (Ideal.Quotient.mkₐ k I).toLinearMap) = 0 := by ext; simp
      rw [heq, map_zero, zero_apply, zero_apply]
    | add γ₁ γ₂ ih₁ ih₂ =>
      intro h12
      have h1 := evalGraded_mem_deg i d γ₁ b; have h2 := evalGraded_mem_deg i d γ₂ b
      have heq : (⟨evalGraded i d (γ₁ + γ₂) b, h12⟩ :
          (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ)) d).map
            (Ideal.Quotient.mkₐ k I).toLinearMap) =
          ⟨evalGraded i d γ₁ b, h1⟩ + ⟨evalGraded i d γ₂ b, h2⟩ := by ext; simp [map_add]
      rw [heq, map_add, add_apply, ih₁ h1, ih₂ h2, add_apply]
    | single p c =>
      intro hp
      have hsub : (⟨evalGraded i d (Finsupp.single p c) b, hp⟩ :
          (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ)) d).map
            (Ideal.Quotient.mkₐ k I).toLinearMap) =
          if b = p.2 then c • Bstd p.1 else 0 := by
        apply Subtype.ext
        dsimp only
        rw [evalGraded_single, smul_apply, smul_apply, Finsupp.single_apply]
        split_ifs with hpb
        · simp [Bstd, hG.basisMapWeightedHomogeneousSubmodule_apply_coe]
        · simp
      rw [hsub]; split_ifs with hpb
      · rw [map_smul, smul_apply, Bstd.repr_self, Finsupp.single_apply, smul_eq_mul]
        by_cases hup : u = p.1
        · subst hup; rw [hpb]; simp
        · rw [ite_eq_right hup, mul_zero, Finsupp.single_eq_of_ne]
          exact fun heq ↦ hup (congrArg Prod.fst heq)
      · rw [map_zero, zero_apply, Finsupp.single_eq_of_ne]
        exact fun heq ↦ hpb (congrArg Prod.snd heq)
  exact (hcalc γ hmem_deg).symm.trans hrepr

/-- Surjectivity of `evalGraded i d` onto degree-`d` homogeneous elements. -/
theorem exists_gradedChain_of_mem_deg {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d : ℕ)
    (z : BackelinChain m I eσ i →₀ (MvPolynomial σ k ⧸ I))
    (hz : ∀ b, z b ∈ (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ)) d).map
      (Ideal.Quotient.mkₐ k I).toLinearMap) :
    ∃ γ : GradedChain m I eσ i d, evalGraded i d γ = z := by
  classical
  have := Fintype.ofFinite (BackelinChain m I eσ i)
  let Bstd := hG.basisMapWeightedHomogeneousSubmodule hG_unit hhom d
  refine ⟨∑ b : BackelinChain m I eσ i,
    (Bstd.repr ⟨z b, hz b⟩).sum fun u c ↦ c • Finsupp.single (u, b) 1, ?_⟩
  simp only [map_sum, Finsupp.sum, map_smul, evalGraded_single, one_smul]
  ext b'
  simp only [finsupp_finset_sum_apply, smul_apply, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b' (fun b _ hbb' ↦ Finset.sum_eq_zero fun u _ ↦ by
      rw [ite_eq_right hbb'.symm, mul_zero, smul_zero])
    (fun hb' ↦ absurd (Finset.mem_univ _) hb')]
  simp only [↓reduceIte, mul_one]
  have h1 : Finsupp.linearCombination k Bstd (Bstd.repr ⟨z b', hz b'⟩) = ⟨z b', hz b'⟩ :=
    Bstd.linearCombination_repr ⟨z b', hz b'⟩
  have h2 := congrArg Subtype.val h1
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h2
  have hcoe : ∀ (s : Finset (StdDeg m I d)) (f : StdDeg m I d →
      (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ)) d).map
        (Ideal.Quotient.mkₐ k I).toLinearMap),
      ((∑ u ∈ s, f u : _) : MvPolynomial σ k ⧸ I) = ∑ u ∈ s, (f u : MvPolynomial σ k ⧸ I) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hcoe] at h2
  simpa only [Bstd, Submodule.coe_smul, hG.basisMapWeightedHomogeneousSubmodule_apply_coe] using h2

/-- Normal-form expansion of a monomial times a Backelin chain basis element in `GradedChain`. -/
theorem exists_gradedChain_of_monomial_mul {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d : ℕ)
    (u : σ →₀ ℕ) (hu_wt : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) u = d)
    (b : BackelinChain m I eσ i) :
    ∃ γ : GradedChain m I eσ i d,
      evalGraded i d γ = Ideal.Quotient.mk I (monomial u 1) • Finsupp.single b 1 ∧
      (∀ p ∈ γ.support, totExp p ≼[m] u + chainMonomial b) ∧
      (∀ (hu_std : u ∈ m.standardMonomials I),
        γ = Finsupp.single (⟨u, hu_std, hu_wt⟩, b) 1) := by
  classical
  let nf := hG.normalForm hG_unit (monomial u 1)
  have hnf_std : (nf.support : Set (σ →₀ ℕ)) ⊆ m.standardMonomials I :=
    (mem_restrictSupport_iff k).1 (hG.normalForm_mem_restrictSupport hG_unit (monomial u 1))
  have hnf_hom : nf.IsWeightedHomogeneous (fun _ : σ ↦ (1 : ℕ)) d :=
    hG.isWeightedHomogeneous_normalForm hG_unit hhom (isWeightedHomogeneous_monomial _ _ _ hu_wt)
  let γ : GradedChain m I eσ i d :=
    nf.support.sum fun w ↦
      if hw : w ∈ nf.support then
        Finsupp.single (⟨w, ⟨hnf_std hw, hnf_hom (MvPolynomial.mem_support_iff.mp hw)⟩⟩, b)
          (nf.coeff w)
      else 0
  have heval : evalGraded i d γ = Ideal.Quotient.mk I (monomial u 1) • Finsupp.single b 1 := by
    have h1 : evalGraded i d γ = Ideal.Quotient.mk I nf • Finsupp.single b 1 := by
      simp only [γ, map_sum]
      conv_rhs => rw [nf.as_sum, map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      simp only [hw, ↓reduceDIte, evalGraded_single]
      ext c; by_cases hcb : c = b
      · subst hcb
        have halg : algebraMap k (MvPolynomial σ k ⧸ I) (nf.coeff w) =
            Ideal.Quotient.mk I (C (nf.coeff w)) := rfl
        simp only [smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one,
          Algebra.smul_def, halg, ← map_mul, C_mul_monomial]
      · simp [hcb]
    rw [h1, hG.mk_normalForm hG_unit (monomial u 1)]
  refine ⟨γ, heval, fun p hp ↦ ?_, fun hu_std ↦ ?_⟩
  · have hp0 : γ p ≠ 0 := Finsupp.mem_support_iff.mp hp
    simp only [γ, finsupp_finset_sum_apply] at hp0
    obtain ⟨w, hw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp0
    simp only [hw, ↓reduceDIte, Finsupp.single_apply] at hne
    split_ifs at hne with hwp
    · subst hwp
      have hw_le_u : w ≼[m] u := by
        by_contra hnot
        have hlt : u ≺[m] w := lt_of_not_ge hnot
        have hnf0 : nf ≠ 0 := fun h0 ↦ by simp [nf, h0] at hne
        have hlt_deg : u ≺[m] m.degree nf := lt_of_lt_of_le hlt (m.le_degree hw)
        let diff : MvPolynomial σ k := monomial u 1 - nf
        have hdiff_mem : diff ∈ I := hG.sub_normalForm_mem hG_unit (monomial u 1)
        have hdiff_deg : m.degree diff = m.degree nf := by
          apply m.toSyn.injective
          refine le_antisymm ?_ ?_
          · refine m.degree_le_iff.2 fun c hc ↦ ?_
            rw [MvPolynomial.mem_support_iff] at hc
            by_cases hcu : c = u
            · rw [hcu]; exact le_of_lt hlt_deg
            · refine m.le_degree (MvPolynomial.mem_support_iff.mpr fun h0 ↦ hc ?_)
              simp [diff, coeff_monomial, hcu, h0]
          · refine m.le_degree (MvPolynomial.mem_support_iff.mpr ?_)
            have hne_u : m.degree nf ≠ u := fun h ↦ ne_of_gt hlt_deg (congrArg m.toSyn h)
            simp only [diff, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_monomial,
              ite_eq_right hne_u, zero_sub, neg_ne_zero]
            exact m.leadingCoeff_ne_zero_iff.mpr hnf0
        have hdiff0 : diff ≠ 0 := fun h0 ↦ by
          have : m.degree diff = 0 := by simp [h0]
          rw [hdiff_deg] at this
          rw [this, map_zero] at hlt_deg
          exact (not_le_of_gt hlt_deg) (by simp)
        obtain ⟨g, hgG, hg0, hgle⟩ :=
          ((MonomialOrder.isGroebnerBasis_iff_forall_exists_degree_le_degree
            (hG := hG_unit)).mp hG).2 diff hdiff_mem hdiff0
        rw [hdiff_deg] at hgle
        exact (hG.mem_standardMonomials_iff.mp
          (hnf_std (m.degree_mem_support hnf0))) g hgG hg0 hgle
      change m.toSyn (w + chainMonomial b) ≤ m.toSyn (u + chainMonomial b)
      rw [map_add, map_add]
      exact add_le_add_left hw_le_u (m.toSyn (chainMonomial b))
    · exact absurd rfl hne
  · apply evalGraded_injective hG hG_unit hhom eσ i d
    rw [heval, evalGraded_single, one_smul]

omit [Fintype σ] in
/-- Every degree-`1` monomial `X x` is a standard monomial for a quadratic Gröbner basis. -/
theorem single_mem_standardMonomials_of_quadratic {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG2 : ∀ g ∈ G, g.IsHomogeneous 2) (x : σ) :
    Finsupp.single x 1 ∈ m.standardMonomials I := by
  rw [hG.mem_standardMonomials_iff]
  intro g hgG hg0 hle
  have hwt : (m.degree g).sum (fun _ c ↦ c) = 2 := by
    have hdeg_mem := m.degree_mem_support hg0
    have hhom := hG2 g hgG (MvPolynomial.mem_support_iff.mp hdeg_mem)
    simpa [Finsupp.weight_apply] using hhom
  have hle_sum : (m.degree g).sum (fun _ c ↦ c) ≤ (Finsupp.single x 1).sum (fun _ c ↦ c) := by
    rw [Finsupp.sum_of_support_subset _ (Finsupp.support_mono hle) _ (fun _ _ ↦ rfl)]
    exact Finset.sum_le_sum fun z _ ↦ hle z
  rw [Finsupp.sum_single_index rfl] at hle_sum
  omega

/-- Sort key `(m.toSyn (totExp p), p.2)` for basis pairs `(u, b)`. -/
noncomputable def pairKey {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p : StdDeg m I d × BackelinChain m I eσ i) :
    m.syn × BackelinChain m I eσ i :=
  (m.toSyn (totExp p), p.2)

/-- Definitional expansion of `pairKey`. -/
theorem pairKey_def {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p : StdDeg m I d × BackelinChain m I eσ i) :
    pairKey p = (m.toSyn (totExp p), p.2) := rfl

/-- First component of `pairKey p`, giving `m.toSyn (totExp p)`. -/
@[simp]
theorem pairKey_fst {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p : StdDeg m I d × BackelinChain m I eσ i) :
    (pairKey p).1 = m.toSyn (totExp p) := rfl

/-- Second component of `pairKey p`, giving the Backelin chain `p.2`. -/
@[simp]
theorem pairKey_snd {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p : StdDeg m I d × BackelinChain m I eσ i) :
    (pairKey p).2 = p.2 := rfl

/-- Lexicographic order on basis pairs `(u, b)` comparing total monomial in `m` first and
Backelin chain in `chainLt` second. -/
def pairLt {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p q : StdDeg m I d × BackelinChain m I eσ i) : Prop :=
  Prod.Lex (· < ·) chainLt (pairKey p) (pairKey q)

/-- Irreflexivity of `pairLt`. -/
theorem pairLt_irrefl {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (p : StdDeg m I d × BackelinChain m I eσ i) : ¬ pairLt p p := by
  intro h
  rcases Prod.lex_iff.mp h with h1 | ⟨-, h2⟩
  · exact lt_irrefl _ h1
  · exact chainLt_irrefl p.2 h2

/-- Transitivity of `pairLt`. -/
theorem pairLt_trans {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    {p q r : StdDeg m I d × BackelinChain m I eσ i}
    (hpq : pairLt p q) (hqr : pairLt q r) : pairLt p r := by
  rcases Prod.lex_iff.mp hpq with h1 | ⟨heq1, h2⟩ <;>
    rcases Prod.lex_iff.mp hqr with h3 | ⟨heq3, h4⟩
  · exact Prod.Lex.left _ _ (lt_trans h1 h3)
  · dsimp only [pairKey] at heq3; exact Prod.Lex.left _ _ (heq3 ▸ h1)
  · dsimp only [pairKey] at heq1; exact Prod.Lex.left _ _ (heq1.symm ▸ h3)
  · have heq13 : (pairKey p).1 = (pairKey r).1 := heq1.trans heq3
    change Prod.Lex _ _ ((pairKey p).1, (pairKey p).2) ((pairKey r).1, (pairKey r).2)
    rw [← heq13]
    exact Prod.Lex.right _ (chainLt_trans h2 h4)

/-- Well-foundedness of `pairLt`. -/
theorem pairLt_wf {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} (i d : ℕ) :
    WellFounded (pairLt (m := m) (I := I) (eσ := eσ) (i := i) (d := d)) :=
  InvImage.wf _ (wellFounded_lt.prod_lex (chainLt_wf i))

private theorem exists_maximal_of_trans_irrefl {α : Type*} (lt : α → α → Prop)
    (hirr : ∀ a, ¬ lt a a) (htrans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (s : Finset α) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, ¬ lt a b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert x s hx ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · exact ⟨x, Finset.mem_singleton_self x, fun b hb ↦ by
        rw [Finset.mem_singleton.mp hb]; exact hirr x⟩
    · obtain ⟨a, ha, hmax⟩ := ih hs'
      by_cases hax : lt a x
      · exact ⟨x, Finset.mem_insert_self x s, fun b hb hxb ↦ by
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact hirr b hxb
          · exact hmax b hbs (htrans hax hxb)⟩
      · exact ⟨a, Finset.mem_insert_of_mem ha, fun b hb hab ↦ by
          rcases Finset.mem_insert.mp hb with rfl | hbs
          · exact hax hab
          · exact hmax b hbs hab⟩

/-- Every nonempty finite set of basis pairs in `GradedChain` admits a `pairLt`-maximal element. -/
theorem exists_pairLt_maximal {m : MonomialOrder σ} {I : Ideal (MvPolynomial σ k)}
    {eσ : σ ≃ Fin (Fintype.card σ)} {i d : ℕ}
    (s : Finset (StdDeg m I d × BackelinChain m I eσ i)) (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ b ∈ s, ¬ pairLt a b :=
  exists_maximal_of_trans_irrefl pairLt pairLt_irrefl pairLt_trans s hs

/-- Ordering of `σ` by `Fin (Fintype.card σ)` compatible with `m` on single variables. -/
theorem exists_monotone_equiv (m : MonomialOrder σ) :
    ∃ eσ : σ ≃ Fin (Fintype.card σ),
      ∀ x y : σ, eσ x < eσ y ↔ Finsupp.single x 1 ≺[m] Finsupp.single y 1 := by
  classical
  let f : σ → m.syn := fun x ↦ m.toSyn (Finsupp.single x 1)
  have hf_inj : Function.Injective f := fun x y h ↦
    (Finsupp.single_left_inj one_ne_zero).mp (m.toSyn.injective h)
  let S : Finset m.syn := Finset.univ.image f
  let iso : Fin (Fintype.card σ) ≃o S :=
    S.orderIsoOfFin ((Finset.card_image_of_injective _ hf_inj).trans Finset.card_univ)
  refine ⟨
    { toFun := fun x ↦ iso.symm ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
      invFun := fun idx ↦ Classical.choose (Finset.mem_image.mp (iso idx).property)
      left_inv := fun x ↦ hf_inj (by
        have h1 := (Classical.choose_spec (Finset.mem_image.mp (iso
          (iso.symm ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩)).property)).2
        simpa [iso.apply_symm_apply] using h1)
      right_inv := fun idx ↦ iso.injective (Subtype.ext (by
        have h := (Classical.choose_spec (Finset.mem_image.mp (iso idx).property)).2
        simpa [iso.apply_symm_apply] using h)) },
    fun x y ↦ ?_⟩
  simp only [Equiv.coe_fn_mk, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]; rfl

/-- `k`-linear multiplication by a degree-`d₁` monomial on `GradedChain m I eσ i d₂`. -/
noncomputable def mulMonomialGradedChain {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d₁ d₂ : ℕ)
    (u : σ →₀ ℕ) (hu_wt : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) u = d₁) :
    GradedChain m I eσ i d₂ →ₗ[k] GradedChain m I eσ i (d₁ + d₂) :=
  Finsupp.linearCombination k fun p ↦
    Classical.choose (exists_gradedChain_of_monomial_mul hG hG_unit hhom eσ i (d₁ + d₂)
      (u + p.1.val) (by rw [map_add, hu_wt, p.1.property.2]) p.2)

/-- Evaluation of `mulMonomialGradedChain` on a single basis pair `Finsupp.single p c`. -/
@[simp]
theorem mulMonomialGradedChain_single {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d₁ d₂ : ℕ)
    (u : σ →₀ ℕ) (hu_wt : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) u = d₁)
    (p : StdDeg m I d₂ × BackelinChain m I eσ i) (c : k) :
    mulMonomialGradedChain hG hG_unit hhom eσ i d₁ d₂ u hu_wt (Finsupp.single p c) =
      c • Classical.choose (exists_gradedChain_of_monomial_mul hG hG_unit hhom eσ i (d₁ + d₂)
        (u + p.1.val) (by rw [map_add, hu_wt, p.1.property.2]) p.2) := by
  rw [mulMonomialGradedChain, Finsupp.linearCombination_single]

/-- Expansion of `mulMonomialGradedChain` as a sum over `γ.support`. -/
theorem mulMonomialGradedChain_apply_eq_sum {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d₁ d₂ : ℕ)
    (u : σ →₀ ℕ) (hu_wt : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) u = d₁)
    (γ : GradedChain m I eσ i d₂) :
    mulMonomialGradedChain hG hG_unit hhom eσ i d₁ d₂ u hu_wt γ =
      ∑ p ∈ γ.support,
        mulMonomialGradedChain hG hG_unit hhom eσ i d₁ d₂ u hu_wt (Finsupp.single p (γ p)) := by
  conv_lhs => rw [← Finsupp.sum_single γ, Finsupp.sum, map_sum]

/-- Compatibility of `mulMonomialGradedChain` with `evalGraded`. -/
theorem evalGraded_mulMonomialGradedChain {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d₁ d₂ : ℕ)
    (u : σ →₀ ℕ) (hu_wt : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) u = d₁)
    (γ : GradedChain m I eσ i d₂) :
    evalGraded i (d₁ + d₂) (mulMonomialGradedChain hG hG_unit hhom eσ i d₁ d₂ u hu_wt γ) =
      Ideal.Quotient.mk I (monomial u 1) • evalGraded i d₂ γ := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add γ₁ γ₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂, smul_add]
  | single p c =>
    rw [mulMonomialGradedChain, Finsupp.linearCombination_single, map_smul, evalGraded_single]
    have hspec := (Classical.choose_spec (exists_gradedChain_of_monomial_mul hG hG_unit hhom
      eσ i (d₁ + d₂) (u + p.1.val) (by rw [map_add, hu_wt, p.1.property.2]) p.2)).1
    rw [hspec, ← one_mul (1 : k), ← monomial_mul_monomial, one_mul, map_mul, mul_smul,
      smul_comm c, smul_comm c (Ideal.Quotient.mk I (monomial p.1.val 1))]

/-- `mulMonomialGradedChain` preserves the Backelin chain component `p.2`. -/
theorem mulMonomialGradedChain_single_snd_eq {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d₁ d₂ : ℕ)
    (u : σ →₀ ℕ) (hu_wt : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) u = d₁)
    (p : StdDeg m I d₂ × BackelinChain m I eσ i)
    {q : StdDeg m I (d₁ + d₂) × BackelinChain m I eσ i}
    (hq : q ∈ (mulMonomialGradedChain hG hG_unit hhom eσ i d₁ d₂ u hu_wt
      (Finsupp.single p 1)).support) :
    q.2 = p.2 := by
  classical
  by_contra hne
  let g := mulMonomialGradedChain hG hG_unit hhom eσ i d₁ d₂ u hu_wt (Finsupp.single p 1)
  have h0 : evalGraded i (d₁ + d₂) g q.2 = 0 := by
    rw [evalGraded_mulMonomialGradedChain, evalGraded_single, one_smul,
      smul_apply, smul_apply, Finsupp.single_apply,
      ite_eq_right hne, smul_zero, smul_zero]
  let S := g.support.filter (fun r ↦ r.2 = q.2)
  let γf : GradedChain m I eσ i (d₁ + d₂) := ∑ r ∈ S, g r • Finsupp.single r 1
  have hevf : evalGraded i (d₁ + d₂) γf = 0 := by
    refine Finsupp.ext fun d' ↦ ?_
    simp only [γf, map_sum, map_smul, evalGraded_single, one_smul, finsupp_finset_sum_apply,
      smul_apply, Finsupp.single_apply, zero_apply]
    by_cases hdq : d' = q.2
    · subst hdq
      have hsum : (∑ r ∈ S, g r • Ideal.Quotient.mk I (monomial r.1.val 1) •
          (if q.2 = r.2 then (1 : MvPolynomial σ k ⧸ I) else 0)) =
          evalGraded i (d₁ + d₂) g q.2 := by
        conv_rhs =>
          rw [← Finsupp.sum_single g, Finsupp.sum, map_sum]
          simp only [map_smul, evalGraded_single, one_smul, finsupp_finset_sum_apply,
            smul_apply, Finsupp.single_apply]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr_supp hr_not ↦ ?_
        have hrne : r.2 ≠ q.2 := fun h ↦ hr_not (Finset.mem_filter.mpr ⟨hr_supp, h⟩)
        simp [hrne.symm]
      rw [hsum, h0]
    · exact Finset.sum_eq_zero fun r hr ↦ by
        simp [(Finset.mem_filter.mp hr).2, hdq]
  have hγf0 := evalGraded_injective hG hG_unit hhom eσ i (d₁ + d₂) (hevf.trans (map_zero _).symm)
  have hq_val : γf q = g q := by
    have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hq, rfl⟩
    simp [γf, Finsupp.single_apply, hqS]
  rw [hγf0, zero_apply] at hq_val
  exact Finsupp.mem_support_iff.mp hq hq_val.symm

/-- Monomial upper bound and standard-monomial exactness for `mulMonomialGradedChain`. -/
theorem mulMonomialGradedChain_single_bound {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d₁ d₂ : ℕ)
    (u : σ →₀ ℕ) (hu_wt : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) u = d₁)
    (p : StdDeg m I d₂ × BackelinChain m I eσ i) :
    (∀ q ∈ (mulMonomialGradedChain hG hG_unit hhom eσ i d₁ d₂ u hu_wt (Finsupp.single p 1)).support,
      totExp q ≼[m] u + totExp p) ∧
    (∀ (hstd : u + p.1.val ∈ m.standardMonomials I),
      mulMonomialGradedChain hG hG_unit hhom eσ i d₁ d₂ u hu_wt (Finsupp.single p 1) =
        Finsupp.single (⟨u + p.1.val, ⟨hstd, by
          have hp2 : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) p.1.val = d₂ := p.1.property.2
          change Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) (u + p.1.val) = d₁ + d₂
          rw [map_add, hu_wt, hp2]⟩⟩, p.2) 1) := by
  have hspec := Classical.choose_spec (exists_gradedChain_of_monomial_mul hG hG_unit hhom
    eσ i (d₁ + d₂) (u + p.1.val) (by rw [map_add, hu_wt, p.1.property.2]) p.2)
  refine ⟨fun q hq ↦ ?_, fun hstd ↦ ?_⟩
  · rw [mulMonomialGradedChain, Finsupp.linearCombination_single, one_smul] at hq
    simpa [totExp, add_assoc] using hspec.2.1 q hq
  · rw [mulMonomialGradedChain, Finsupp.linearCombination_single, one_smul]
    exact hspec.2.2 hstd

/-- Leading-term preservation under `mulMonomialGradedChain`. -/
theorem mulMonomialGradedChain_leading {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d₁ d₂ : ℕ)
    (u : σ →₀ ℕ) (hu_wt : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) u = d₁)
    (γ : GradedChain m I eσ i d₂) (p_top : StdDeg m I d₂ × BackelinChain m I eσ i)
    (hsupp : ∀ p ∈ γ.support, p = p_top ∨ pairLt p p_top)
    (hstd : u + p_top.1.val ∈ m.standardMonomials I) :
    let q_top : StdDeg m I (d₁ + d₂) × BackelinChain m I eσ i :=
      (⟨u + p_top.1.val, ⟨hstd, by
        have hp2 : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) p_top.1.val = d₂ := p_top.1.property.2
        change Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) (u + p_top.1.val) = d₁ + d₂
        rw [map_add, hu_wt, hp2]⟩⟩, p_top.2)
    mulMonomialGradedChain hG hG_unit hhom eσ i d₁ d₂ u hu_wt γ q_top = γ p_top ∧
      ∀ q ∈ (mulMonomialGradedChain hG hG_unit hhom eσ i d₁ d₂ u hu_wt γ).support,
        q ≠ q_top → pairLt q q_top := by
  classical
  intro q_top
  let γ' := γ - Finsupp.single p_top (γ p_top)
  have hγ_eq : γ = γ p_top • Finsupp.single p_top 1 + γ' := by
    ext p; by_cases hp : p = p_top <;> simp [γ', hp]
  have htop := (mulMonomialGradedChain_single_bound hG hG_unit hhom eσ i d₁ d₂ u hu_wt p_top).2 hstd
  have hγ'_lt : ∀ q ∈ (mulMonomialGradedChain hG hG_unit hhom eσ i d₁ d₂ u hu_wt γ').support,
      pairLt q q_top := by
    intro q hq
    rw [mulMonomialGradedChain, Finsupp.linearCombination_apply, Finsupp.sum] at hq
    have hq0 := Finsupp.mem_support_iff.mp hq
    simp only [finsupp_finset_sum_apply] at hq0
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq0
    have hp_lt : pairLt p p_top := by
      have hp_ne : p ≠ p_top := fun h ↦ Finsupp.mem_support_iff.mp hp (by simp [γ', h])
      have hp_orig : p ∈ γ.support := by
        rw [Finsupp.mem_support_iff] at hp ⊢; simpa [γ', hp_ne] using hp
      exact (hsupp p hp_orig).resolve_left hp_ne
    have hq_mem : q ∈ (mulMonomialGradedChain hG hG_unit hhom eσ i d₁ d₂ u hu_wt
        (Finsupp.single p 1)).support := by
      rw [mulMonomialGradedChain, Finsupp.linearCombination_single, one_smul,
        Finsupp.mem_support_iff]
      intro h0; rw [smul_apply, h0, smul_zero] at hne; exact hne rfl
    have hle :=
      (mulMonomialGradedChain_single_bound hG hG_unit hhom eσ i d₁ d₂ u hu_wt p).1 q hq_mem
    have hq_snd : q.2 = p.2 :=
      mulMonomialGradedChain_single_snd_eq hG hG_unit hhom eσ i d₁ d₂ u hu_wt p hq_mem
    have hqtop_syn : m.toSyn (totExp q_top) = m.toSyn u + m.toSyn (totExp p_top) := by
      simp only [q_top, totExp, add_assoc, map_add]
    rcases Prod.lex_iff.mp hp_lt with hlt_exp | ⟨heq_exp, htail⟩
    · refine Prod.Lex.left _ _ ?_
      rw [hqtop_syn]
      rw [map_add] at hle
      exact lt_of_le_of_lt hle (add_lt_add_right hlt_exp (m.toSyn u))
    · have hexp_le : totExp q ≼[m] totExp q_top := by
        rw [hqtop_syn, ← map_add]
        exact hle.trans (le_of_eq (congrArg (fun x ↦ m.toSyn (u + x)) (m.toSyn.injective heq_exp)))
      rcases lt_or_eq_of_le hexp_le with hlt | heq
      · exact Prod.Lex.left _ _ hlt
      · have hk_eq : pairKey q = (m.toSyn (totExp q), p.2) := Prod.ext rfl hq_snd
        have hk_top : pairKey q_top = (m.toSyn (totExp q), p_top.2) := Prod.ext heq.symm rfl
        rw [pairLt, hk_eq, hk_top]
        exact Prod.Lex.right _ htail
  have hmul_eq : mulMonomialGradedChain hG hG_unit hhom eσ i d₁ d₂ u hu_wt γ =
      γ p_top • Finsupp.single q_top 1 +
        mulMonomialGradedChain hG hG_unit hhom eσ i d₁ d₂ u hu_wt γ' := by
    conv_lhs => rw [hγ_eq]
    rw [map_add, map_smul, htop]
  refine ⟨?_, ?_⟩
  · rw [hmul_eq, add_apply, smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one, Finsupp.notMem_support_iff.mp (fun h ↦ pairLt_irrefl q_top (hγ'_lt q_top h)),
      add_zero]
  · intro q hq hne
    rw [hmul_eq, Finsupp.mem_support_iff, add_apply, smul_apply,
      Finsupp.single_apply, ite_eq_right hne, smul_zero, zero_add] at hq
    exact hγ'_lt q (Finsupp.mem_support_iff.mpr hq)

/-- Graded differential `GradedChain m I eσ (i + 1) d →ₗ[k] GradedChain m I eσ i (d + 1)`
induced by `γ_step : BackelinChain m I eσ (i + 1) → GradedChain m I eσ i 1`. -/
noncomputable def diffGraded {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d : ℕ)
    (γ_step : BackelinChain m I eσ (i + 1) → GradedChain m I eσ i 1) :
    GradedChain m I eσ (i + 1) d →ₗ[k] GradedChain m I eσ i (d + 1) :=
  Finsupp.linearCombination k fun p ↦
    mulMonomialGradedChain hG hG_unit hhom eσ i d 1 p.1.val p.1.property.2 (γ_step p.2)

/-- Evaluation of `diffGraded` on a single basis pair `Finsupp.single p c`. -/
@[simp]
theorem diffGraded_single {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d : ℕ)
    (γ_step : BackelinChain m I eσ (i + 1) → GradedChain m I eσ i 1)
    (p : StdDeg m I d × BackelinChain m I eσ (i + 1)) (c : k) :
    diffGraded hG hG_unit hhom eσ i d γ_step (Finsupp.single p c) =
      c • mulMonomialGradedChain hG hG_unit hhom eσ i d 1 p.1.val p.1.property.2 (γ_step p.2) := by
  rw [diffGraded, Finsupp.linearCombination_single]

/-- Intertwining of `diffGraded` and `koszulDiff` under `evalGraded`. -/
theorem evalGraded_diffGraded {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d : ℕ)
    (γ_step : BackelinChain m I eσ (i + 1) → GradedChain m I eσ i 1)
    (M : ∀ j, BackelinChain m I eσ (j + 1) → BackelinChain m I eσ j → (σ → k))
    (hM : ∀ b', koszulDiff I (BackelinChain m I eσ) M i (Finsupp.single b' 1) =
      evalGraded i 1 (γ_step b'))
    (η : GradedChain m I eσ (i + 1) d) :
    evalGraded i (d + 1) (diffGraded hG hG_unit hhom eσ i d γ_step η) =
      koszulDiff I (BackelinChain m I eσ) M i (evalGraded (i + 1) d η) := by
  induction η using Finsupp.induction_linear with
  | zero => simp
  | add η₁ η₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | single p c =>
    rw [diffGraded, Finsupp.linearCombination_single, map_smul,
      evalGraded_mulMonomialGradedChain, ← hM p.2, evalGraded_single,
      ← IsScalarTower.algebraMap_smul (MvPolynomial σ k ⧸ I) c
        ((Ideal.Quotient.mk I (monomial p.1.val 1)) • Finsupp.single p.2 1),
      (koszulDiff I (BackelinChain m I eσ) M i).map_smul,
      IsScalarTower.algebraMap_smul]
    congr 1
    rw [← (koszulDiff I (BackelinChain m I eσ) M i).map_smul]

omit [Fintype σ] in
/-- Any exponent vector of total weight `1` is `Finsupp.single x 1` for a unique `x : σ`. -/
theorem exists_single_of_weight_eq_one {u : σ →₀ ℕ}
    (hu : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) u = 1) :
    ∃ x : σ, u = Finsupp.single x 1 := by
  classical
  have hsum : u.sum (fun _ c ↦ c) = 1 := by simpa [Finsupp.weight_apply] using hu
  have hsupp_ne : u.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finsupp.support_eq_empty]
    intro h0; rw [h0] at hsum; simp at hsum
  obtain ⟨x, hx⟩ := hsupp_ne
  have hx_pos : 1 ≤ u x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  refine ⟨x, Finsupp.ext fun z ↦ ?_⟩
  rcases eq_or_ne z x with rfl | hzx
  · have hle : u z ≤ 1 := by
      rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx
    simp only [Finsupp.single_eq_same]; omega
  · have h0 : u z = 0 := by
      by_contra hnz
      have h2 : 2 ≤ u.sum (fun _ c ↦ c) := by
        have hsub : ({z, x} : Finset σ) ⊆ u.support := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finsupp.mem_support_iff.mpr hnz
          · exact hx
        calc 2 = ({z, x} : Finset σ).card := (Finset.card_pair hzx).symm
          _ = ∑ _ ∈ ({z, x} : Finset σ), 1 := by simp
          _ ≤ ∑ w ∈ ({z, x} : Finset σ), u w := Finset.sum_le_sum fun w hw ↦
              Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hsub hw))
          _ ≤ u.sum (fun _ c ↦ c) := Finset.sum_le_sum_of_subset hsub
      omega
    simp [Finsupp.single_eq_of_ne hzx, h0]

/-- Realization of any degree-`1` chain assignment `γ_step` as `koszulDiff` coefficients. -/
theorem exists_coeff_of_gradedChain1 {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    (eσ : σ ≃ Fin (Fintype.card σ)) (i : ℕ)
    (γ_step : BackelinChain m I eσ (i + 1) → GradedChain m I eσ i 1) :
    ∃ M : ∀ j, BackelinChain m I eσ (j + 1) → BackelinChain m I eσ j → (σ → k),
      ∀ b', koszulDiff I (BackelinChain m I eσ) M i (Finsupp.single b' 1) =
        evalGraded i 1 (γ_step b') := by
  classical
  have := Fintype.ofFinite (BackelinChain m I eσ i)
  let mkU : σ → StdDeg m I 1 := fun x ↦
    ⟨Finsupp.single x 1, single_mem_standardMonomials_of_quadratic hG hG2 x,
      by simp [Finsupp.weight_apply]⟩
  let eU : σ ≃ StdDeg m I 1 := Equiv.ofBijective mkU
    ⟨fun x y h ↦ (Finsupp.single_left_inj one_ne_zero).mp (congrArg Subtype.val h),
     fun u ↦ let ⟨x, hx⟩ := exists_single_of_weight_eq_one u.property.2; ⟨x, Subtype.ext hx.symm⟩⟩
  have := Fintype.ofEquiv σ eU
  refine ⟨fun j b' b x ↦ if hj : j = i then γ_step (hj ▸ b') (eU x, hj ▸ b) else 0, fun b' ↦ ?_⟩
  rw [koszulDiff_single]
  conv_rhs =>
    rw [← Finsupp.sum_single (γ_step b'), Finsupp.sum, map_sum]
    simp only [evalGraded_single]
    rw [Finset.sum_subset (Finset.subset_univ (γ_step b').support)
      (fun p _ hp ↦ by simp [Finsupp.notMem_support_iff.mp hp])]
  simp only [↓reduceDIte]
  simp_rw [Finset.sum_smul, smul_assoc]
  rw [← Fintype.sum_prod_type']
  rw [← ((Equiv.prodCongr (Equiv.refl _) eU).trans (Equiv.prodComm _ _)).sum_comp
    (fun p : StdDeg m I 1 × BackelinChain m I eσ i ↦
      γ_step b' p • Ideal.Quotient.mk I (monomial p.1.val 1) •
        Finsupp.single p.2 (1 : MvPolynomial σ k ⧸ I))]
  refine Finset.sum_congr rfl fun ⟨b, x⟩ _ ↦ ?_
  dsimp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
    id_eq, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rfl

/-- Compatibility of `diffGraded` with `mulMonomialGradedChain` on cycles. -/
theorem diffGraded_mulMonomialGradedChain_eq_zero {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (j d₁ d₂ : ℕ)
    (u : σ →₀ ℕ) (hu_wt : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) u = d₁)
    (γ_prev : BackelinChain m I eσ (j + 1) → GradedChain m I eσ j 1)
    (η : GradedChain m I eσ (j + 1) d₂)
    (hη : diffGraded hG hG_unit hhom eσ j d₂ γ_prev η = 0) :
    diffGraded hG hG_unit hhom eσ j (d₁ + d₂) γ_prev
        (mulMonomialGradedChain hG hG_unit hhom eσ (j + 1) d₁ d₂ u hu_wt η) = 0 := by
  obtain ⟨M, hM⟩ := exists_coeff_of_gradedChain1 hG hG2 eσ j γ_prev
  apply evalGraded_injective hG hG_unit hhom eσ j (d₁ + d₂ + 1)
  rw [map_zero, evalGraded_diffGraded hG hG_unit hhom eσ j (d₁ + d₂) γ_prev M hM,
    evalGraded_mulMonomialGradedChain, map_smul]
  have h0 := congrArg (evalGraded j (d₂ + 1)) hη
  rw [map_zero, evalGraded_diffGraded hG hG_unit hhom eσ j d₂ γ_prev M hM] at h0
  rw [h0, smul_zero]

/-- Vanishing of the composition of two consecutive `diffGraded` maps. -/
theorem diffGraded_comp_eq_zero {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (j d : ℕ)
    (γ_prev : BackelinChain m I eσ (j + 1) → GradedChain m I eσ j 1)
    (γ_curr : BackelinChain m I eσ (j + 2) → GradedChain m I eσ (j + 1) 1)
    (hcomp : ∀ b, diffGraded hG hG_unit hhom eσ j 1 γ_prev (γ_curr b) = 0)
    (ξ : GradedChain m I eσ (j + 2) d) :
    diffGraded hG hG_unit hhom eσ j (d + 1) γ_prev
      (diffGraded hG hG_unit hhom eσ (j + 1) d γ_curr ξ) = 0 := by
  induction ξ using Finsupp.induction_linear with
  | zero => simp
  | add ξ₁ ξ₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | single p c =>
    conv_lhs => arg 2; rw [diffGraded, Finsupp.linearCombination_single]
    rw [map_smul,
      diffGraded_mulMonomialGradedChain_eq_zero hG hG_unit hG2 hhom eσ j d 1 p.1.val p.1.property.2
        γ_prev (γ_curr p.2) (hcomp p.2), smul_zero]

/-- Leading pair `(chainHead b', chainTail b')` of a nonempty Backelin chain `b'`. -/
noncomputable def chainLeadPair {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ} (b' : BackelinChain m I eσ (i + 1)) :
    StdDeg m I 1 × BackelinChain m I eσ i :=
  (⟨Finsupp.single (chainHead b') 1,
    single_mem_standardMonomials_of_quadratic hG hG2 _,
    by simp [Finsupp.weight_apply]⟩, chainTail b')

/-- Definitional expansion of `chainLeadPair`. -/
theorem chainLeadPair_def {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ} (b' : BackelinChain m I eσ (i + 1)) :
    chainLeadPair hG hG2 b' =
      (⟨Finsupp.single (chainHead b') 1,
        single_mem_standardMonomials_of_quadratic hG hG2 _,
        by simp [Finsupp.weight_apply]⟩, chainTail b') := rfl

/-- Underlying exponent vector of the first component of `chainLeadPair`. -/
@[simp]
theorem chainLeadPair_fst_val {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ} (b' : BackelinChain m I eσ (i + 1)) :
    (chainLeadPair hG hG2 b').1.val = Finsupp.single (chainHead b') 1 := rfl

/-- Second component of `chainLeadPair`, giving `chainTail b'`. -/
@[simp]
theorem chainLeadPair_snd {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ} (b' : BackelinChain m I eσ (i + 1)) :
    (chainLeadPair hG hG2 b').2 = chainTail b' := rfl

/-- Total exponent of `chainLeadPair b'` equals `chainMonomial b'`. -/
theorem totExp_chainLeadPair {m : MonomialOrder σ} {G : Set (MvPolynomial σ k)}
    {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    {eσ : σ ≃ Fin (Fintype.card σ)} {i : ℕ} (b' : BackelinChain m I eσ (i + 1)) :
    totExp (chainLeadPair hG hG2 b') = chainMonomial b' := by
  simp [chainLeadPair, totExp, chainMonomial_eq_single_add_tail]

/-- Leading term of `diffGraded` on `Finsupp.single (u, b') 1` when `u + chainHead b'` is
standard. -/
theorem diffGraded_leading {m : MonomialOrder σ}
    {G : Set (MvPolynomial σ k)} {I : Ideal (MvPolynomial σ k)}
    (hG : m.IsGroebnerBasis G I) (hG_unit : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hG2 : ∀ g ∈ G, g.IsHomogeneous 2)
    (hhom : I.IsHomogeneous (weightedHomogeneousSubmodule k (fun _ : σ ↦ (1 : ℕ))))
    (eσ : σ ≃ Fin (Fintype.card σ)) (i d : ℕ)
    (γ_step : BackelinChain m I eσ (i + 1) → GradedChain m I eσ i 1)
    (hlead1 : ∀ b', γ_step b' (chainLeadPair hG hG2 b') = 1)
    (hlead_lt : ∀ b' q, q ∈ (γ_step b').support → q ≠ chainLeadPair hG hG2 b' →
      pairLt q (chainLeadPair hG hG2 b'))
    (u : StdDeg m I d) (b' : BackelinChain m I eσ (i + 1))
    (hstd : u.val + Finsupp.single (chainHead b') 1 ∈ m.standardMonomials I) :
    let p_lead : StdDeg m I (d + 1) × BackelinChain m I eσ i :=
      (⟨u.val + Finsupp.single (chainHead b') 1, ⟨hstd, by
        have hu2 : Finsupp.weight (fun _ : σ ↦ (1 : ℕ)) u.val = d := u.property.2
        change Finsupp.weight (fun _ : σ ↦ (1 : ℕ))
          (u.val + Finsupp.single (chainHead b') 1) = d + 1
        rw [map_add, hu2]; simp [Finsupp.weight_apply]⟩⟩,
        chainTail b')
    diffGraded hG hG_unit hhom eσ i d γ_step (Finsupp.single (u, b') 1) p_lead = 1 ∧
      ∀ q ∈ (diffGraded hG hG_unit hhom eσ i d γ_step (Finsupp.single (u, b') 1)).support,
        q ≠ p_lead → pairLt q p_lead := by
  intro p_lead
  rw [diffGraded, Finsupp.linearCombination_single, one_smul]
  have hml := mulMonomialGradedChain_leading hG hG_unit hhom eσ i d 1 u.val u.property.2 (γ_step b')
    (chainLeadPair hG hG2 b')
    (fun q hq ↦ by_cases (fun h ↦ Or.inl h) (fun h ↦ Or.inr (hlead_lt b' q hq h))) hstd
  refine ⟨?_, fun q hq hne ↦ hml.2 q hq hne⟩
  dsimp only [p_lead, chainLeadPair] at hml ⊢
  rw [hml.1]; exact hlead1 b'

end Chains

end MvPolynomial.Backelin
