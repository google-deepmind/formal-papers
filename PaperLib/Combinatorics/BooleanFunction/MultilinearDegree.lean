module

public import PaperLib.Combinatorics.BooleanFunction.ApproximateDegree
public import PaperLib.Combinatorics.BooleanFunction.HypercubeSubgraph

/-!
# Multilinear Real Polynomials and Exact Polynomial Degree of Boolean Functions

This module develops multilinear real polynomials (`PaperLib.MvPolynomial.IsMultilinear`), proves
existence and uniqueness of the multilinear real polynomial representing any function on the Boolean
hypercube, defines the exact real polynomial degree `PaperLib.BooleanFunction.realDegree`, and
establishes its equivalences with $0$-error approximate degree, Walsh--Fourier degree, constancy,
and parity-twisted set cardinality.

## Main declarations

- `PaperLib.MvPolynomial.IsMultilinear`: predicate that every variable has individual degree at
  most $1$ in every monomial in the support.
- `PaperLib.BooleanFunction.existsUnique_isMultilinear_evalBool_eq`: unique multilinear real
  polynomial representation of functions on $(\iota \to \mathrm{Bool}) \to \mathbb{R}$.
- `PaperLib.BooleanFunction.realDegree`: exact real multilinear polynomial degree $\deg(f)$.
- `PaperLib.BooleanFunction.realDegree_eq_approxDegree_zero`,
  `PaperLib.BooleanFunction.realDegree_fin_le_iff_hasDegreeLE`,
  `PaperLib.BooleanFunction.realDegree_eq_zero_iff`,
  `PaperLib.BooleanFunction.realDegree_eq_iff_card_parityTwistedSet_ne`: exact approximate-degree,
  Walsh--Fourier, constancy, and parity-twisted cardinality characterizations of $\deg(f)$.
-/

public section

section MvPolynomialSection

open _root_.MvPolynomial

namespace PaperLib

namespace MvPolynomial

/-- A multivariate polynomial $p \in R[X_i : i \in \iota]$ is *multilinear* if every variable has
individual degree at most $1$ in every monomial in the support of $p$. -/
@[expose]
def IsMultilinear {ι R : Type*} [CommSemiring R] (p : MvPolynomial ι R) : Prop :=
  ∀ m ∈ p.support, ∀ i : ι, m i ≤ 1

lemma isMultilinear_def {ι R : Type*} [CommSemiring R] (p : MvPolynomial ι R) :
    IsMultilinear p = ∀ m ∈ p.support, ∀ i : ι, m i ≤ 1 :=
  rfl

lemma isMultilinear_iff {ι R : Type*} [CommSemiring R] {p : MvPolynomial ι R} :
    IsMultilinear p ↔ ∀ m ∈ p.support, ∀ i : ι, m i ≤ 1 :=
  Iff.rfl

@[simp]
lemma isMultilinear_zero {ι R : Type*} [CommSemiring R] :
    IsMultilinear (0 : MvPolynomial ι R) := by
  simp [IsMultilinear]

@[simp]
lemma isMultilinear_C {ι R : Type*} [CommSemiring R] (c : R) :
    IsMultilinear (C c : MvPolynomial ι R) := fun m hm i ↦ by
  classical
  rw [mem_support_iff, coeff_C] at hm
  by_cases h0 : m = 0
  · subst h0; simp
  · simp [h0] at hm

@[simp]
lemma isMultilinear_one {ι R : Type*} [CommSemiring R] :
    IsMultilinear (1 : MvPolynomial ι R) :=
  isMultilinear_C 1

/-- Every coordinate variable $X_j$ is multilinear. -/
lemma isMultilinear_X {ι R : Type*} [CommSemiring R] (j : ι) :
    IsMultilinear (X j : MvPolynomial ι R) := fun m hm i ↦ by
  classical
  rw [mem_support_iff, coeff_X] at hm
  by_cases hs : m = Finsupp.single j 1
  · subst hs
    by_cases hij : i = j <;> simp [hij]
  · simp [hs] at hm

/-- The sum of two multilinear polynomials is multilinear. -/
lemma IsMultilinear.add {ι R : Type*} [CommSemiring R] {p q : MvPolynomial ι R}
    (hp : IsMultilinear p) (hq : IsMultilinear q) : IsMultilinear (p + q) := fun m hm i ↦ by
  classical
  rcases Finset.mem_union.mp (support_add hm) with hmp | hmq
  · exact hp m hmp i
  · exact hq m hmq i

/-- Multiplying a multilinear polynomial on the left by a scalar constant preserves
multilinearity. -/
lemma IsMultilinear.mul_C_left {ι R : Type*} [CommSemiring R] {p : MvPolynomial ι R}
    (c : R) (hp : IsMultilinear p) : IsMultilinear (C c * p) := fun m hm i ↦ by
  classical
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
  rw [mem_support_iff, coeff_C] at ha
  by_cases ha0 : a = 0
  · subst ha0; simpa using hp b hb i
  · simp [ha0] at ha

/-- A finite sum of multilinear polynomials is multilinear. -/
lemma isMultilinear_sum {ι α R : Type*} [CommSemiring R] (s : Finset α)
    (f : α → MvPolynomial ι R) (hf : ∀ a ∈ s, IsMultilinear (f a)) :
    IsMultilinear (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Nontrivial positive witness on `Fin 2`: $X_0 \in \mathbb{R}[X_0, X_1]$ is multilinear. -/
theorem exists_isMultilinear_fin_two :
    ∃ p : MvPolynomial (Fin 2) ℝ, p ≠ 0 ∧ IsMultilinear p := by
  refine ⟨X 0, X_ne_zero 0, isMultilinear_X 0⟩

/-- Nontrivial negative witness on `Fin 2`: $X_0^2 \in \mathbb{R}[X_0, X_1]$ is not
multilinear. -/
theorem exists_not_isMultilinear_fin_two :
    ∃ p : MvPolynomial (Fin 2) ℝ, ¬ IsMultilinear p := by
  refine ⟨X 0 ^ 2, fun h ↦ ?_⟩
  have hmem :
      Finsupp.single (0 : Fin 2) 2 ∈
        (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).support := by
    rw [mem_support_iff, sq, X, monomial_mul_monomial, ← Finsupp.single_add, one_mul,
      coeff_monomial]
    simp
  have hle := h _ hmem 0
  simp at hle

end MvPolynomial

end PaperLib

end MvPolynomialSection

section BooleanFunctionSection

open _root_.BooleanFunction

namespace PaperLib

namespace BooleanFunction

open PaperLib.MvPolynomial

private lemma isMultilinear_prod_affine {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) :
    IsMultilinear
      (∏ j ∈ s, (MvPolynomial.C (a j) + MvPolynomial.C (b j) * MvPolynomial.X j)) ∧
      ∀ m ∈ (∏ j ∈ s,
        (MvPolynomial.C (a j) + MvPolynomial.C (b j) * MvPolynomial.X j)).support,
        ∀ i : ι, i ∉ s → m i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, isMultilinear_one, true_and]
    intro m hm i _
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.C_1, MvPolynomial.coeff_C] at hm
    by_cases hm0 : m = 0
    · subst hm0; rfl
    · simp [hm0] at hm
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    let Q := MvPolynomial.C (a j) + MvPolynomial.C (b j) * MvPolynomial.X j
    have hQ : ∀ q ∈ Q.support, q j ≤ 1 ∧ ∀ i : ι, i ≠ j → q i = 0 := by
      intro q hq
      rcases Finset.mem_union.mp (MvPolynomial.support_add hq) with hq1 | hq2
      · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hq1
        by_cases hq0 : q = 0
        · subst hq0; simp
        · simp [hq0] at hq1
      · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hq2)
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hu
        have hu0 : u = 0 := by
          by_contra hne; simp [hne] at hu
        subst hu0
        rw [zero_add]
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hv
        have hv1 : v = Finsupp.single j 1 := by
          by_contra hne; simp [hne] at hv
        subst hv1
        exact ⟨by simp, fun i hij ↦ by simp [hij]⟩
    refine ⟨fun m hm i ↦ ?_, fun m hm i hi ↦ ?_⟩
    · obtain ⟨q, hqm, p, hpm, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      by_cases hij : i = j
      · subst hij
        rw [add_apply, ih.2 p hpm i hj, add_zero]
        exact (hQ q hqm).1
      · rw [add_apply, (hQ q hqm).2 i hij, zero_add]
        exact ih.1 p hpm i
    · obtain ⟨q, hqm, p, hpm, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      have hij : i ≠ j := fun h ↦ hi (h ▸ Finset.mem_insert_self j s)
      have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
      rw [add_apply, (hQ q hqm).2 i hij, ih.2 p hpm i his, add_zero]

/-- Every multilinear Lagrange basis polynomial `BooleanFunction.lagrangeBasisPoly x` is
multilinear. -/
theorem isMultilinear_lagrangeBasisPoly {ι : Type*} [Fintype ι] (x : ι → Bool) :
    IsMultilinear (lagrangeBasisPoly x) := by
  classical
  have hconv : lagrangeBasisPoly x =
      ∏ j ∈ (Finset.univ : Finset ι),
        (MvPolynomial.C (if x j then (0 : ℝ) else 1) +
          MvPolynomial.C (if x j then (1 : ℝ) else -1) * MvPolynomial.X j) := by
    rw [lagrangeBasisPoly_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    cases x j <;> simp
  rw [hconv]
  exact (isMultilinear_prod_affine Finset.univ _ _).1

/-- For every $g : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ on a finite index type $\iota$,
`BooleanFunction.interpPoly g` is multilinear. -/
theorem isMultilinear_interpPoly {ι : Type*} [Fintype ι] (g : (ι → Bool) → ℝ) :
    IsMultilinear (interpPoly g) := by
  classical
  rw [interpPoly_def]
  exact isMultilinear_sum Finset.univ _ fun x _ ↦
    (isMultilinear_lagrangeBasisPoly x).mul_C_left (g x)

/-- Every Walsh polynomial `BooleanFunction.walshPoly T` is multilinear. -/
theorem isMultilinear_walshPoly {k : ℕ} (T : Finset (Fin k)) :
    IsMultilinear (walshPoly T) := by
  rw [walshPoly_def]
  exact (isMultilinear_prod_affine T (fun _ ↦ 1) (fun _ ↦ -2)).1

/-- A multilinear real polynomial vanishing at every point of $\Omega_\iota = \iota \to
\mathrm{Bool}$ is identically zero. -/
theorem eq_zero_of_isMultilinear_of_forall_evalBool_eq_zero {ι : Type*}
    {p : MvPolynomial ι ℝ} (hp : IsMultilinear p)
    (hev : ∀ z : ι → Bool, evalBool p z = 0) :
    p = 0 := by
  classical
  by_contra hne
  have hsupp : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  obtain ⟨m₀, hm₀, hmin⟩ := Finset.exists_min_image p.support (fun m ↦ m.support.card) hsupp
  let z₀ : ι → Bool := fun i ↦ decide (i ∈ m₀.support)
  have hz0 := hev z₀
  rw [evalBool_eq_sum_support_prod_toReal, ← Finset.add_sum_erase _ _ hm₀] at hz0
  have hprod₀ : (∏ i ∈ m₀.support, (z₀ i).toReal) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp only [z₀, hi, decide_true, Bool.toReal_true]
  have herase :
      (∑ m ∈ p.support.erase m₀, p.coeff m * ∏ i ∈ m.support, (z₀ i).toReal) = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    obtain ⟨hm_ne, hm_mem⟩ := Finset.mem_erase.mp hm
    have hnot_sub : ¬ m.support ⊆ m₀.support := by
      intro hsub
      have hcard_eq : m.support = m₀.support :=
        Finset.eq_of_subset_of_card_le hsub (hmin m hm_mem)
      apply hm_ne
      ext i
      by_cases hi : i ∈ m₀.support
      · have him : i ∈ m.support := hcard_eq.symm ▸ hi
        have hm1 : 1 ≤ m i :=
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp him)
        have hm01 : 1 ≤ m₀ i :=
          Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
        have hle1 := hp m hm_mem i
        have hle0 := hp m₀ hm₀ i
        omega
      · have him : i ∉ m.support := hcard_eq.symm ▸ hi
        rw [Finsupp.notMem_support_iff.mp him, Finsupp.notMem_support_iff.mp hi]
    obtain ⟨i, him, hi0⟩ := Finset.not_subset.mp hnot_sub
    have hzi : (z₀ i).toReal = 0 := by simp only [z₀, hi0, decide_false, Bool.toReal_false]
    rw [Finset.prod_eq_zero him hzi, mul_zero]
  rw [hprod₀, mul_one, herase, add_zero] at hz0
  exact (MvPolynomial.mem_support_iff.mp hm₀) hz0

/-- Two multilinear real polynomials with identical Boolean evaluations on
$\iota \to \mathrm{Bool}$ are equal. -/
theorem eq_of_isMultilinear_of_evalBool_eq {ι : Type*} {p q : MvPolynomial ι ℝ}
    (hp : IsMultilinear p) (hq : IsMultilinear q)
    (hev : ∀ z : ι → Bool, evalBool p z = evalBool q z) :
    p = q := by
  have hsub : IsMultilinear (p + MvPolynomial.C (-1 : ℝ) * q) :=
    hp.add (hq.mul_C_left (-1))
  have hzero := eq_zero_of_isMultilinear_of_forall_evalBool_eq_zero hsub fun z ↦ by
    rw [evalBool_add, evalBool_mul, evalBool_C, hev z]
    ring
  have hq_eq : p - q = p + MvPolynomial.C (-1 : ℝ) * q := by
    simp [sub_eq_add_neg]
  exact sub_eq_zero.mp (hq_eq.trans hzero)

/-- Every real-valued function $g : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ on a finite index
type $\iota$ is represented by a unique multilinear polynomial in
$\mathbb{R}[X_i : i \in \iota]$, namely `BooleanFunction.interpPoly g`. -/
theorem existsUnique_isMultilinear_evalBool_eq {ι : Type*} [Finite ι] (g : (ι → Bool) → ℝ) :
    ∃! p : MvPolynomial ι ℝ, IsMultilinear p ∧ ∀ z : ι → Bool, evalBool p z = g z := by
  have _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨interpPoly g, ⟨isMultilinear_interpPoly g, evalBool_interpPoly g⟩,
    fun p ⟨hp, hev⟩ ↦ ?_⟩
  exact eq_of_isMultilinear_of_evalBool_eq hp (isMultilinear_interpPoly g) fun z ↦
    (hev z).trans (evalBool_interpPoly g z).symm

/-- The *degree* $\deg(f)$ of a Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$,
defined as the total degree of the unique multilinear real polynomial representing $f$. -/
noncomputable def realDegree {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) : ℕ :=
  (interpPoly (fun z ↦ (f z).toReal)).totalDegree

lemma realDegree_def {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    realDegree f = (interpPoly (fun z ↦ (f z).toReal)).totalDegree := by
  rfl

/-- Any multilinear real polynomial $p$ representing $f$ has total degree equal to
`PaperLib.BooleanFunction.realDegree f`. -/
theorem realDegree_eq_totalDegree_of_isMultilinear {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → Bool} {p : MvPolynomial ι ℝ} (hp : IsMultilinear p)
    (hev : ∀ z : ι → Bool, evalBool p z = (f z).toReal) :
    realDegree f = p.totalDegree := by
  rw [realDegree_def]
  congr 1
  exact eq_of_isMultilinear_of_evalBool_eq (isMultilinear_interpPoly _) hp fun z ↦
    (evalBool_interpPoly _ z).trans (hev z).symm

/-- `PaperLib.BooleanFunction.realDegree f` is at most the cardinality $|\iota|$. -/
theorem realDegree_le_card {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    realDegree f ≤ Fintype.card ι := by
  rw [realDegree_def]
  exact totalDegree_interpPoly_le _

private lemma isMultilinear_renameEquiv {ι κ : Type*} (e : ι ≃ κ) {p : MvPolynomial ι ℝ}
    (hp : IsMultilinear p) :
    IsMultilinear (MvPolynomial.renameEquiv ℝ e p) := by
  classical
  intro m hm k
  rw [MvPolynomial.mem_support_iff] at hm
  have hcoeff :
      (MvPolynomial.renameEquiv ℝ e p).coeff m = p.coeff (m.mapDomain e.symm) := by
    have h1 := MvPolynomial.coeff_rename_mapDomain e e.injective p (m.mapDomain e.symm)
    have hdom : (m.mapDomain e.symm).mapDomain e = m := by
      ext j
      simp [Finsupp.mapDomain_equiv_apply]
    simpa [MvPolynomial.renameEquiv_apply, hdom] using h1
  have hm' : m.mapDomain e.symm ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr (hcoeff ▸ hm)
  have hle := hp _ hm' (e.symm k)
  simpa [Finsupp.mapDomain_equiv_apply] using hle

/-- Evaluating `MvPolynomial.renameEquiv ℝ e p` at `z` equals evaluating `p` at `z ∘ e`. -/
lemma evalBool_renameEquiv {ι κ : Type*} (e : ι ≃ κ) (p : MvPolynomial ι ℝ)
    (z : κ → Bool) :
    evalBool (MvPolynomial.renameEquiv ℝ e p) z = evalBool p (z ∘ e) := by
  rw [evalBool_def, evalBool_def, MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
  rfl

/-- Reindexing coordinates along an equivalence `e : ι ≃ κ` preserves
`PaperLib.BooleanFunction.realDegree`. -/
theorem realDegree_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (f : (κ → Bool) → Bool) :
    realDegree (fun x : ι → Bool ↦ f (x ∘ e.symm)) = realDegree f := by
  let q :=
    MvPolynomial.renameEquiv ℝ e.symm (interpPoly (fun z : κ → Bool ↦ (f z).toReal))
  have hq_ml : IsMultilinear q :=
    isMultilinear_renameEquiv e.symm (isMultilinear_interpPoly _)
  have hq_ev : ∀ x : ι → Bool, evalBool q x = (f (x ∘ e.symm)).toReal := fun x ↦ by
    rw [evalBool_renameEquiv, evalBool_interpPoly]
  rw [realDegree_eq_totalDegree_of_isMultilinear hq_ml hq_ev, realDegree_def]
  exact MvPolynomial.totalDegree_renameEquiv e.symm _

/-- On `Fin n → Bool`, `PaperLib.BooleanFunction.realDegree f ≤ d` holds if and only if
`fun z ↦ (f z).toReal` has Walsh--Fourier degree at most `d`. -/
theorem realDegree_fin_le_iff_hasDegreeLE {n d : ℕ} (f : (Fin n → Bool) → Bool) :
    realDegree f ≤ d ↔ CommunicationComplexity.HasDegreeLE (fun z ↦ (f z).toReal) d := by
  refine ⟨fun hd ↦ ?_, fun hdeg ↦ ?_⟩
  · have hev : (fun z : Fin n → Bool ↦ (f z).toReal) =
        evalBool (interpPoly (fun z ↦ (f z).toReal)) :=
      funext fun z ↦ (evalBool_interpPoly (fun w ↦ (f w).toReal) z).symm
    rw [hev]
    exact (hasDegreeLE_evalBool _).mono hd
  · let g : (Fin n → Bool) → ℝ := fun z ↦ (f z).toReal
    let S_le := Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ d)
    let q : MvPolynomial (Fin n) ℝ :=
      ∑ S ∈ S_le, MvPolynomial.C (CommunicationComplexity.fourierCoeff g S) * walshPoly S
    have hq_ml : IsMultilinear q :=
      isMultilinear_sum S_le _ fun S _ ↦
        (isMultilinear_walshPoly S).mul_C_left _
    have hq_ev : ∀ z : Fin n → Bool, evalBool q z = (f z).toReal := fun z ↦ by
      rw [evalBool_sum]
      simp only [evalBool_mul, evalBool_C, evalBool_walshPoly]
      have hinv := CommunicationComplexity.fourier_inversion g z
      change _ = g z
      rw [hinv, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun S : Finset (Fin n) ↦ S.card ≤ d)]
      have htail :
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ ¬ S.card ≤ d),
            CommunicationComplexity.fourierCoeff g S *
              CommunicationComplexity.walshChar S z) = 0 :=
        Finset.sum_eq_zero fun S hS ↦ by
          have hgt : d < S.card := lt_of_not_ge (Finset.mem_filter.mp hS).2
          rw [(CommunicationComplexity.fourierCoeff_eq_zero_iff g S).mpr (hdeg S hgt),
            zero_mul]
      linarith
    rw [realDegree_eq_totalDegree_of_isMultilinear hq_ml hq_ev]
    refine (MvPolynomial.totalDegree_finsetSum S_le _).trans ?_
    rw [Finset.sup_le_iff]
    intro S hS
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by simpa using (totalDegree_walshPoly_le S).trans (Finset.mem_filter.mp hS).2)

/-- Any polynomial $p \in \mathbb{R}[X_i : i \in \iota]$ agreeing with $f$ on $\iota \to
\mathrm{Bool}$ has total degree at least `PaperLib.BooleanFunction.realDegree f`. -/
theorem realDegree_le_totalDegree_of_evalBool_eq {ι : Type*} [Fintype ι]
    {f : (ι → Bool) → Bool} (p : MvPolynomial ι ℝ)
    (hp : ∀ z : ι → Bool, evalBool p z = (f z).toReal) :
    realDegree f ≤ p.totalDegree := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let f' : (Fin (Fintype.card ι) → Bool) → Bool := fun y ↦ f (y ∘ e)
  let p' : MvPolynomial (Fin (Fintype.card ι)) ℝ := MvPolynomial.renameEquiv ℝ e p
  have hf_eq : f = fun x : ι → Bool ↦ f' (x ∘ e.symm) := by
    ext x; simp [f', Function.comp_def]
  have hp'_ev : ∀ y : Fin (Fintype.card ι) → Bool,
      evalBool p' y = (f' y).toReal := fun y ↦ by
    rw [evalBool_renameEquiv, hp]
  have hdeg_le : realDegree f' ≤ p'.totalDegree := by
    rw [realDegree_fin_le_iff_hasDegreeLE]
    have hfun : (fun y ↦ (f' y).toReal) = evalBool p' := funext fun y ↦ (hp'_ev y).symm
    rw [hfun]
    exact hasDegreeLE_evalBool p'
  rw [hf_eq, realDegree_comp_equiv e f']
  exact hdeg_le.trans_eq (MvPolynomial.totalDegree_renameEquiv e p)

/-- `PaperLib.BooleanFunction.realDegree f` equals the exact ($0$-error) polynomial approximate
degree `BooleanFunction.approxDegree 0 (fun z ↦ (f z).toReal)`. -/
theorem realDegree_eq_approxDegree_zero {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    realDegree f = approxDegree 0 (fun z ↦ (f z).toReal) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hdeg, hp⟩ := exists_approx_mvPolynomial_totalDegree_eq le_rfl
      (fun z : ι → Bool ↦ (f z).toReal)
    rw [← hdeg]
    refine realDegree_le_totalDegree_of_evalBool_eq p fun z ↦ ?_
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (hp z))
  · exact approxDegree_le_of_approx (interpPoly (fun z ↦ (f z).toReal)) fun z ↦ by
      rw [evalBool_interpPoly, sub_self, abs_zero]

/-- Constant Boolean functions have `PaperLib.BooleanFunction.realDegree` equal to $0$. -/
theorem realDegree_const {ι : Type*} [Fintype ι] (b : Bool) :
    realDegree (fun _ : ι → Bool ↦ b) = 0 := by
  rw [realDegree_eq_totalDegree_of_isMultilinear (isMultilinear_C b.toReal)
    (fun z ↦ evalBool_C b.toReal z)]
  simp

/-- A Boolean function has `PaperLib.BooleanFunction.realDegree` equal to $0$ if and only if it
is constant. -/
theorem realDegree_eq_zero_iff {ι : Type*} [Fintype ι] {f : (ι → Bool) → Bool} :
    realDegree f = 0 ↔ ∃ b : Bool, f = fun _ ↦ b := by
  refine ⟨fun h0 ↦ ?_, fun ⟨b, hb⟩ ↦ hb ▸ realDegree_const b⟩
  by_cases hne : Nonempty ι
  · let z₀ : ι → Bool := fun _ ↦ false
    refine ⟨f z₀, funext fun z ↦ ?_⟩
    have hc : interpPoly (fun w : ι → Bool ↦ (f w).toReal) =
        MvPolynomial.C ((interpPoly (fun w : ι → Bool ↦ (f w).toReal)).coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hz := evalBool_interpPoly (fun w : ι → Bool ↦ (f w).toReal) z
    have hz0 := evalBool_interpPoly (fun w : ι → Bool ↦ (f w).toReal) z₀
    rw [hc, evalBool_C] at hz hz0
    have _hreal : (f z).toReal = (f z₀).toReal := hz.symm.trans hz0
    cases hfz : f z <;> cases hfz0 : f z₀ <;> simp_all
  · have _ : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨f isEmptyElim, funext fun z ↦ congrArg f (Subsingleton.elim z isEmptyElim)⟩

private lemma walshChar_univ_eq_parityIntSign {n : ℕ} (z : Fin n → Bool) :
    CommunicationComplexity.walshChar Finset.univ z = (parityIntSign z : ℝ) := by
  suffices ∀ (c : ℕ) (x : Fin n → Bool), (boolSupport x).card = c →
      CommunicationComplexity.walshChar Finset.univ x = (parityIntSign x : ℝ) from
    this (boolSupport z).card z rfl
  intro c
  induction c with
  | zero =>
    intro x hc
    have hx : x = fun _ ↦ false := by
      ext i
      by_contra hne
      have hi : x i = true := Bool.eq_true_of_not_eq_false hne
      have hmem : i ∈ boolSupport x := mem_boolSupport_iff.mpr hi
      rw [Finset.card_eq_zero.mp hc] at hmem
      exact (Finset.notMem_empty i hmem).elim
    subst hx
    rw [CommunicationComplexity.walshChar_eq_prod_boolSign]
    simp [parityIntSign_def, parity_false]
  | succ c ih =>
    intro x hc
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (boolSupport x).card)
    have hxi : x i = true := mem_boolSupport_iff.mp hi
    let y := flipCoord i x
    have hy_supp : boolSupport y = (boolSupport x).erase i := by
      ext j
      simp only [y, mem_boolSupport_iff, Finset.mem_erase]
      by_cases hji : j = i
      · subst hji; simp [hxi]
      · simp [hji, flipCoord_of_ne x hji]
    have hy_card : (boolSupport y).card = c := by
      rw [hy_supp, Finset.card_erase_of_mem hi, hc, Nat.add_sub_cancel]
    have hx_eq : x = flipCoord i y := (flipCoord_flipCoord i x).symm
    rw [hx_eq, flipCoord_fin,
      CommunicationComplexity.walshChar_flipCoord_of_mem (Finset.mem_univ i),
      ← flipCoord_fin, ih y hy_card]
    simp only [parityIntSign_def, parity_flipCoord]
    cases parity y <;> norm_num

/-- For $n \ge 1$, a Boolean function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$
has full degree $\deg(f) = n$ if and only if its parity-twisted set $S_f$ has cardinality
$|S_f| \ne 2^{n-1}$. -/
theorem realDegree_eq_iff_card_parityTwistedSet_ne {n : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → Bool) → Bool) :
    realDegree f = n ↔ (SimpleGraph.parityTwistedSet f).card ≠ 2 ^ (n - 1) := by
  have hle : realDegree f ≤ n := (realDegree_le_card f).trans_eq (Fintype.card_fin n)
  have heq_iff : realDegree f = n ↔ ¬ realDegree f ≤ n - 1 := by omega
  rw [heq_iff, realDegree_fin_le_iff_hasDegreeLE]
  have hdeg_iff : ¬ CommunicationComplexity.HasDegreeLE (fun z ↦ (f z).toReal) (n - 1) ↔
      CommunicationComplexity.fourierCoeff (fun z ↦ (f z).toReal) Finset.univ ≠ 0 := by
    simp only [CommunicationComplexity.hasDegreeLE_iff, not_forall]
    refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun hne ↦ ⟨Finset.univ, ?_⟩⟩
    · push Not at hS
      obtain ⟨hcard_gt, hcoeff_ne⟩ := hS
      have hcard_le : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
      have hS_univ : S = Finset.univ :=
        Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; omega)
      rw [← hS_univ]
      exact mt (CommunicationComplexity.fourierCoeff_eq_zero_iff _ _).mp hcoeff_ne
    · push Not
      exact ⟨by rw [Finset.card_fin]; omega,
        mt (CommunicationComplexity.fourierCoeff_eq_zero_iff _ _).mpr hne⟩
  rw [hdeg_iff]
  have hfc : CommunicationComplexity.fourierCoeff (fun z ↦ (f z).toReal) Finset.univ ≠ 0 ↔
      (∑ z : Fin n → Bool,
        (f z).toReal * CommunicationComplexity.walshChar Finset.univ z) ≠ 0 := by
    rw [ne_eq, CommunicationComplexity.fourierCoeff_eq_zero_iff,
      CommunicationComplexity.walshCoeff_def]
  rw [hfc]
  have hsum_eq : (∑ z : Fin n → Bool,
      (f z).toReal * CommunicationComplexity.walshChar Finset.univ z) =
      ((SimpleGraph.parityTwistedSet f).card : ℝ) - (2 ^ (n - 1) : ℝ) := by
    have hodd_card :
        (Finset.univ.filter (fun x : Fin n → Bool ↦ parity x = true)).card = 2 ^ (n - 1) := by
      have h := Finset.card_filter_add_card_filter_not
        (fun x : Fin n → Bool ↦ parity x = false) (s := Finset.univ)
      have hnot :
          (Finset.univ.filter (fun x : Fin n → Bool ↦ ¬ parity x = false)) =
            Finset.univ.filter (fun x : Fin n → Bool ↦ parity x = true) := by
        ext x; cases parity x <;> simp
      rw [← SimpleGraph.evenCubeVertices_def, SimpleGraph.card_evenCubeVertices hn, hnot,
        Finset.card_univ, card_boolCube] at h
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        cases n with
        | zero => omega
        | succ m => simp [pow_succ']
      omega
    have hpt : ∀ z : Fin n → Bool,
        (if z ∈ SimpleGraph.parityTwistedSet f then (1 : ℝ) else 0) =
          (if parity z = true then (1 : ℝ) else 0) + (f z).toReal * (parityIntSign z : ℝ) :=
      fun z ↦ by
      by_cases hz : z ∈ SimpleGraph.parityTwistedSet f
      · simp only [hz, ↓reduceIte]
        rw [SimpleGraph.mem_parityTwistedSet_iff] at hz
        rw [parityIntSign_def, Bool.toReal_def]
        cases hf : f z <;> cases hp : parity z <;> simp_all
      · simp only [hz, ↓reduceIte]
        rw [SimpleGraph.mem_parityTwistedSet_iff] at hz
        rw [parityIntSign_def, Bool.toReal_def]
        cases hf : f z <;> cases hp : parity z <;> simp_all
    have h1 : ((SimpleGraph.parityTwistedSet f).card : ℝ) =
        ∑ z : Fin n → Bool, if z ∈ SimpleGraph.parityTwistedSet f then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h2 : ((Finset.univ.filter (fun z : Fin n → Bool ↦ parity z = true)).card : ℝ) =
        ∑ z : Fin n → Bool, if parity z = true then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
    simp_rw [walshChar_univ_eq_parityIntSign]
    rw [h1, Finset.sum_congr rfl fun z _ ↦ hpt z, Finset.sum_add_distrib, ← h2,
      hodd_card]
    push_cast
    ring
  rw [hsum_eq, sub_ne_zero]
  exact ⟨fun h hnat ↦ h (by exact_mod_cast hnat), fun h hreal ↦ h (by exact_mod_cast hreal)⟩

end BooleanFunction

end PaperLib

end BooleanFunctionSection
