module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

/-!
# Weak Compositions, Dominance Order, and Left-Swaps

This module develops the foundational combinatorics of weak compositions `Fin n → ℕ` used in the
theory of key polynomials (type-$A$ Demazure characters) and quasi-key polynomials: composition
monomials in `MvPolynomial (Fin n) R`, uniform shifts, adjacent transpositions via
`TauCeti.BraidGroup.transposition`, inversion counts, the dominance partial order, left-swaps,
flattening, and quasi-left-swaps.

## Main declarations

- `KeyPolynomial.compToFinsupp`, `KeyPolynomial.compMonomial`, `KeyPolynomial.compShiftRight`,
  `KeyPolynomial.adjSwap`: exponent support vectors, composition monomials $x^\alpha$, uniform
  shifts $\alpha + k\mathbf{1}$, and adjacent transpositions $s_r \cdot \alpha$.
- `KeyPolynomial.compInversions`, `KeyPolynomial.compInvCount`,
  `KeyPolynomial.compInvCount_eq_zero_iff_antitone`, `KeyPolynomial.compInvCount_comp_swap_lt`,
  `KeyPolynomial.compInvCount_adjSwap_of_lt`: composition inversions and exact/strict drop under
  left-swaps and adjacent ascents.
- `KeyPolynomial.CompDominates`, `KeyPolynomial.compDominates_refl`,
  `KeyPolynomial.compDominates_trans`, `KeyPolynomial.compDominates_antisymm`,
  `KeyPolynomial.CompDominates.sum_le`, `KeyPolynomial.compDominates_comp_swap_of_lt`,
  `KeyPolynomial.compDominates_compShiftRight_iff`: dominance partial order on weak compositions.
- `KeyPolynomial.IsLeftSwapStep`, `KeyPolynomial.IsLeftSwap`, `KeyPolynomial.lswap`,
  `KeyPolynomial.flat`, `KeyPolynomial.IsQuasiLeftSwap`, `KeyPolynomial.qlswap`: left-swaps,
  flattening, and quasi-left-swaps, including `KeyPolynomial.self_mem_qlswap`,
  `KeyPolynomial.qlswap_eq_lswap_of_pos`, and `KeyPolynomial.qlswap_compShiftRight_pos`.
-/

@[expose] public section

namespace KeyPolynomial

/-! ### Weak Compositions, Monomials, Shifts, and Adjacent Swaps -/

section WeakCompositions

variable {n : ℕ}

/-- Convert a weak composition `α : Fin n → ℕ` to its finitely supported exponent vector. -/
noncomputable def compToFinsupp (α : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm α

/-- Defining equation for `compToFinsupp`. -/
theorem compToFinsupp_def (α : Fin n → ℕ) :
    compToFinsupp α = Finsupp.equivFunOnFinite.symm α := rfl

@[simp, grind =]
lemma compToFinsupp_apply (α : Fin n → ℕ) (i : Fin n) : compToFinsupp α i = α i := rfl

/-- `compToFinsupp` is injective on weak compositions. -/
theorem compToFinsupp_injective : Function.Injective (compToFinsupp (n := n)) :=
  Finsupp.equivFunOnFinite.symm.injective

@[simp]
lemma compToFinsupp_eq_iff {α β : Fin n → ℕ} : compToFinsupp α = compToFinsupp β ↔ α = β :=
  compToFinsupp_injective.eq_iff

@[simp]
lemma compToFinsupp_zero : compToFinsupp (0 : Fin n → ℕ) = 0 := by
  ext i
  simp

@[simp]
lemma compToFinsupp_add (α β : Fin n → ℕ) :
    compToFinsupp (α + β) = compToFinsupp α + compToFinsupp β := by
  ext i
  simp

/-- `compToFinsupp` sends a single-coordinate weak composition to `Finsupp.single`. -/
@[simp]
theorem compToFinsupp_single (i : Fin n) (k : ℕ) :
    compToFinsupp (Pi.single i k) = Finsupp.single i k := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp
  · rw [compToFinsupp_apply, Pi.single_eq_of_ne hji, Finsupp.single_eq_of_ne hji]

/-- The monomial $x^\alpha \in R[x_0, \dots, x_{n-1}]$ associated to a weak composition `α`. -/
noncomputable def compMonomial (R : Type*) [CommSemiring R] (α : Fin n → ℕ) :
    MvPolynomial (Fin n) R :=
  MvPolynomial.monomial (compToFinsupp α) 1

/-- Defining equation for `compMonomial`. -/
theorem compMonomial_def (R : Type*) [CommSemiring R] (α : Fin n → ℕ) :
    compMonomial R α = MvPolynomial.monomial (compToFinsupp α) 1 := rfl

/-- The coefficient of `x^β` in `x^α` is `1` if `α = β` and `0` otherwise. -/
@[simp]
theorem coeff_compMonomial {R : Type*} [CommSemiring R] (α β : Fin n → ℕ) :
    (compMonomial R α).coeff (compToFinsupp β) = if α = β then 1 else 0 := by
  simp only [compMonomial_def, MvPolynomial.coeff_monomial, compToFinsupp_eq_iff]
  exact if_congr eq_comm rfl rfl

/-- Express the composition monomial `compMonomial R α` as a product of variable powers. -/
theorem compMonomial_eq_prod_X_pow (R : Type*) [CommSemiring R] (α : Fin n → ℕ) :
    compMonomial R α = ∏ i : Fin n, MvPolynomial.X i ^ α i := by
  rw [compMonomial_def, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  refine Finset.prod_subset (Finset.subset_univ _) ?_
  intro i _ hi
  rw [Finsupp.notMem_support_iff.mp hi, pow_zero]

/-- The composition monomial of the zero composition is `1`. -/
@[simp]
theorem compMonomial_zero (R : Type*) [CommSemiring R] :
    compMonomial R (0 : Fin n → ℕ) = 1 := by
  rw [compMonomial_eq_prod_X_pow]
  simp

/-- Composition monomials turn pointwise addition into multiplication. -/
theorem compMonomial_add (R : Type*) [CommSemiring R] (α β : Fin n → ℕ) :
    compMonomial R (α + β) = compMonomial R α * compMonomial R β := by
  simp only [compMonomial_eq_prod_X_pow, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

/-- Scalar-ring homomorphisms preserve composition monomials. -/
@[simp]
theorem map_compMonomial {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (α : Fin n → ℕ) :
    MvPolynomial.map f (compMonomial R α) = compMonomial S α := by
  rw [compMonomial_def, MvPolynomial.map_monomial, map_one, compMonomial_def]

/-- Variable renaming by a permutation `w` acts on composition monomials by precomposition with
`w.symm`. -/
theorem rename_compMonomial (R : Type*) [CommSemiring R] (w : Equiv.Perm (Fin n))
    (α : Fin n → ℕ) :
    MvPolynomial.rename w (compMonomial R α) = compMonomial R (α ∘ w.symm) := by
  rw [compMonomial_eq_prod_X_pow, compMonomial_eq_prod_X_pow, map_prod]
  simp only [map_pow, MvPolynomial.rename_X]
  refine Fintype.prod_equiv w (fun i ↦ MvPolynomial.X (w i) ^ α i)
    (fun j ↦ MvPolynomial.X j ^ (α ∘ w.symm) j) ?_
  intro i
  simp

/-- Over a nontrivial commutative semiring, distinct weak compositions have distinct monomials. -/
theorem compMonomial_injective (R : Type*) [CommSemiring R] [Nontrivial R] :
    Function.Injective (compMonomial (n := n) R) := by
  intro α β h
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) R ↦ p.coeff (compToFinsupp β)) h
  simp only [coeff_compMonomial, ite_true] at hcoeff
  by_contra hne
  simp only [hne, ite_false] at hcoeff
  exact zero_ne_one hcoeff

/-- Uniformly shift every entry of a weak composition `α` upward by `k`. -/
def compShiftRight (α : Fin n → ℕ) (k : ℕ) : Fin n → ℕ :=
  fun i ↦ α i + k

/-- Defining equation for `compShiftRight`. -/
theorem compShiftRight_def (α : Fin n → ℕ) (k : ℕ) :
    compShiftRight α k = fun i ↦ α i + k := rfl

@[simp, grind =]
lemma compShiftRight_apply (α : Fin n → ℕ) (k : ℕ) (i : Fin n) :
    compShiftRight α k i = α i + k := rfl

@[simp]
lemma compShiftRight_zero (α : Fin n → ℕ) : compShiftRight α 0 = α := by
  ext i
  simp

/-- Iterated uniform shifts add their shift amounts. -/
theorem compShiftRight_add (α : Fin n → ℕ) (k l : ℕ) :
    compShiftRight (compShiftRight α k) l = compShiftRight α (k + l) := by
  ext i
  simp [Nat.add_assoc]

/-- Uniform shifting by a fixed `k` is injective on weak compositions. -/
theorem compShiftRight_injective (k : ℕ) :
    Function.Injective (fun α : Fin n → ℕ ↦ compShiftRight α k) := by
  intro α β h
  ext i
  have hi := congrFun h i
  simp only [compShiftRight_apply] at hi
  omega

/-- Shifting a weak composition uniformly by `k` multiplies its monomial by
`∏ i, X i ^ k`. -/
theorem compMonomial_compShiftRight (R : Type*) [CommSemiring R] (α : Fin n → ℕ) (k : ℕ) :
    compMonomial R (compShiftRight α k) =
      (∏ i : Fin n, MvPolynomial.X i ^ k) * compMonomial R α := by
  rw [compMonomial_eq_prod_X_pow, compMonomial_eq_prod_X_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [compShiftRight_apply, Nat.add_comm, pow_add]

/-- Swap the adjacent entries `r` and `r + 1` of a weak composition `α`. -/
def adjSwap (α : Fin n → ℕ) (r : Fin (n - 1)) : Fin n → ℕ :=
  α ∘ TauCeti.BraidGroup.transposition r

/-- Defining equation for `adjSwap`. -/
theorem adjSwap_def (α : Fin n → ℕ) (r : Fin (n - 1)) :
    adjSwap α r = α ∘ TauCeti.BraidGroup.transposition r := rfl

@[simp, grind =]
lemma adjSwap_apply (α : Fin n → ℕ) (r : Fin (n - 1)) (i : Fin n) :
    adjSwap α r i = α (TauCeti.BraidGroup.transposition r i) := rfl

@[simp]
lemma adjSwap_adjSwap (α : Fin n → ℕ) (r : Fin (n - 1)) :
    adjSwap (adjSwap α r) r = α := by
  ext i
  simp [adjSwap_apply, TauCeti.BraidGroup.transposition_eq_swap]

/-- Express `adjSwap α r` using `Equiv.swap` on the two adjacent strands of `r`. -/
theorem adjSwap_eq_comp_swap (α : Fin n → ℕ) (r : Fin (n - 1)) :
    adjSwap α r =
      α ∘ Equiv.swap (TauCeti.BraidGroup.strand r) (TauCeti.BraidGroup.strandSucc r) := by
  rw [adjSwap_def, TauCeti.BraidGroup.transposition_eq_swap]

/-- Adjacent swaps commute with uniform right shifts. -/
theorem adjSwap_compShiftRight (α : Fin n → ℕ) (k : ℕ) (r : Fin (n - 1)) :
    adjSwap (compShiftRight α k) r = compShiftRight (adjSwap α r) k := by
  ext i
  simp

/-! ### Composition Inversions -/

/-- The finite set of ascent-inversions `(i, j)` of `α` with `i < j` and `α i < α j`. -/
def compInversions (α : Fin n → ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ α p.1 < α p.2

@[simp]
lemma mem_compInversions {α : Fin n → ℕ} {p : Fin n × Fin n} :
    p ∈ compInversions α ↔ p.1 < p.2 ∧ α p.1 < α p.2 := by
  simp [compInversions]

/-- The number of inversion pairs `(i, j)` with `i < j` and `α i < α j`. -/
def compInvCount (α : Fin n → ℕ) : ℕ :=
  (compInversions α).card

/-- Defining equation for `compInvCount`. -/
theorem compInvCount_def (α : Fin n → ℕ) : compInvCount α = (compInversions α).card := rfl

/-- A weak composition has zero inversions if and only if it is weakly decreasing (antitone). -/
theorem compInvCount_eq_zero_iff_antitone (α : Fin n → ℕ) :
    compInvCount α = 0 ↔ Antitone α := by
  rw [compInvCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h i j hij
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · by_contra hgt
      exact h (i, j) (mem_compInversions.mpr ⟨hlt, Nat.lt_of_not_ge hgt⟩)
  · intro h p hp
    rcases mem_compInversions.mp hp with ⟨hlt, hα⟩
    exact absurd hα (not_lt_of_ge (h hlt.le))

private def swapInvMap (i j : Fin n) (p : Fin n × Fin n) : Fin n × Fin n :=
  if p.1 < i ∧ p.2 = i then (p.1, j)
  else if p.1 < i ∧ p.2 = j then (p.1, i)
  else if p.1 = i ∧ j < p.2 then (j, p.2)
  else if p.1 = j ∧ j < p.2 then (i, p.2)
  else p

private lemma swapInvMap_involutive {i j : Fin n} (hij : i < j) :
    Function.Involutive (swapInvMap i j) := by
  intro ⟨a, b⟩
  by_cases h1 : a < i ∧ b = i
  · rcases h1 with ⟨hai, hbi⟩
    subst b
    have hstep : swapInvMap i j (a, i) = (a, j) := by simp [swapInvMap, hai]
    rw [hstep, swapInvMap]
    simp [hai, hij.ne']
  · by_cases h2 : a < i ∧ b = j
    · rcases h2 with ⟨hai, hbj⟩
      subst b
      have hstep : swapInvMap i j (a, j) = (a, i) := by simp [swapInvMap, hai, hij.ne']
      rw [hstep, swapInvMap]
      simp [hai]
    · by_cases h3 : a = i ∧ j < b
      · rcases h3 with ⟨hai, hjb⟩
        subst a
        have hstep : swapInvMap i j (i, b) = (j, b) := by simp [swapInvMap, hjb]
        rw [hstep, swapInvMap]
        simp [not_lt_of_gt hij, hij.ne', hjb]
      · by_cases h4 : a = j ∧ j < b
        · rcases h4 with ⟨haj, hjb⟩
          subst a
          have hstep : swapInvMap i j (j, b) = (i, b) := by
            simp [swapInvMap, not_lt_of_gt hij, hij.ne', hjb]
          rw [hstep, swapInvMap]
          simp [hjb]
        · have hstep : swapInvMap i j (a, b) = (a, b) := by
            simp only [swapInvMap, h1, h2, h3, h4, ite_false]
          rw [hstep, hstep]

private lemma swapInvMap_maps_to_erase {α : Fin n → ℕ} {i j : Fin n} (hij : i < j)
    (hα : α i < α j) {p : Fin n × Fin n} (hp : p ∈ compInversions (α ∘ Equiv.swap i j)) :
    swapInvMap i j p ∈ (compInversions α).erase (i, j) := by
  rcases p with ⟨a, b⟩
  rcases mem_compInversions.mp hp with ⟨hab, hval⟩
  simp only [Function.comp_apply] at hval
  rw [Finset.mem_erase, mem_compInversions]
  simp only [swapInvMap]
  split_ifs with h1 h2 h3 h4
  · rcases h1 with ⟨hai, hbi⟩
    subst b
    have hne : a ≠ i := hai.ne
    have hnej : a ≠ j := (hai.trans hij).ne
    rw [Equiv.swap_apply_of_ne_of_ne hne hnej, Equiv.swap_apply_left] at hval
    exact ⟨by simp [hne], hai.trans hij, hval⟩
  · rcases h2 with ⟨hai, hbj⟩
    subst b
    have hne : a ≠ i := hai.ne
    have hnej : a ≠ j := (hai.trans hij).ne
    rw [Equiv.swap_apply_of_ne_of_ne hne hnej, Equiv.swap_apply_right] at hval
    exact ⟨by simp [hne], hai, hval⟩
  · rcases h3 with ⟨hai, hjb⟩
    subst a
    have hnei : b ≠ i := (hij.trans hjb).ne'
    have hnej : b ≠ j := hjb.ne'
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hnei hnej] at hval
    exact ⟨by simp [hij.ne'], hjb, hval⟩
  · rcases h4 with ⟨haj, hjb⟩
    subst a
    have hnei : b ≠ i := (hij.trans hjb).ne'
    have hnej : b ≠ j := hjb.ne'
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hnei hnej] at hval
    exact ⟨by simp [hjb.ne'], hij.trans hjb, hval⟩
  · have hne_pair : (a, b) ≠ (i, j) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨hai, hbj⟩
      subst a
      subst b
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at hval
      exact absurd hval (not_lt_of_gt hα)
    refine ⟨hne_pair, hab, ?_⟩
    by_cases hai : a = i
    · subst a
      have hbj : b ≠ j := fun h ↦ hne_pair (Prod.ext rfl h)
      have hbi : b ≠ i := hab.ne'
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbi hbj] at hval
      exact hα.trans hval
    · by_cases haj : a = j
      · subst a
        exact absurd ⟨rfl, hab⟩ h4
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj] at hval
        by_cases hbi : b = i
        · subst b
          exact absurd ⟨hab, rfl⟩ h1
        · by_cases hbj : b = j
          · subst b
            rw [Equiv.swap_apply_right] at hval
            exact hval.trans hα
          · rw [Equiv.swap_apply_of_ne_of_ne hbi hbj] at hval
            exact hval

/-- Swapping an inversion pair `(i, j)` (`i < j`, `α i < α j`) strictly decreases the inversion
count. -/
theorem compInvCount_comp_swap_lt {α : Fin n → ℕ} {i j : Fin n}
    (hij : i < j) (hα : α i < α j) :
    compInvCount (α ∘ Equiv.swap i j) < compInvCount α := by
  have hmem : (i, j) ∈ compInversions α := mem_compInversions.mpr ⟨hij, hα⟩
  have hle : (compInversions (α ∘ Equiv.swap i j)).card ≤
      ((compInversions α).erase (i, j)).card :=
    Finset.card_le_card_of_injOn (swapInvMap i j)
      (fun p hp ↦ swapInvMap_maps_to_erase hij hα hp)
      (fun p _ q _ h ↦ (swapInvMap_involutive hij).injective h)
  rw [Finset.card_erase_of_mem hmem] at hle
  have hpos : 0 < (compInversions α).card := Finset.card_pos.mpr ⟨(i, j), hmem⟩
  rw [compInvCount_def, compInvCount_def]
  omega

/-- Swapping an adjacent ascent (`α (strand r) < α (strandSucc r)`) decreases the inversion count
by exactly `1`. -/
theorem compInvCount_adjSwap_of_lt {α : Fin n → ℕ} {r : Fin (n - 1)}
    (hα : α (TauCeti.BraidGroup.strand r) < α (TauCeti.BraidGroup.strandSucc r)) :
    compInvCount (adjSwap α r) + 1 = compInvCount α := by
  let s := TauCeti.BraidGroup.transposition r
  let target := (TauCeti.BraidGroup.strand r, TauCeti.BraidGroup.strandSucc r)
  have hrs : TauCeti.BraidGroup.strand r < TauCeti.BraidGroup.strandSucc r := by
    rw [Fin.lt_def, TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
    omega
  have hmem : target ∈ compInversions α := mem_compInversions.mpr ⟨hrs, hα⟩
  have hcard : (compInversions (adjSwap α r)).card = ((compInversions α).erase target).card := by
    refine Finset.card_bij (fun p _ ↦ (s p.1, s p.2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      rcases mem_compInversions.mp hp with ⟨hab, hval⟩
      rw [Finset.mem_erase, mem_compInversions]
      have hne_pair : (s a, s b) ≠ target := by
        intro heq
        have ha : a = TauCeti.BraidGroup.strandSucc r := by
          have h1 := congrArg Prod.fst heq
          simpa [s, target, TauCeti.BraidGroup.transposition_eq_swap] using congrArg s h1
        have hb : b = TauCeti.BraidGroup.strand r := by
          have h2 := congrArg Prod.snd heq
          simpa [s, target, TauCeti.BraidGroup.transposition_eq_swap] using congrArg s h2
        subst ha
        subst hb
        exact absurd hab (not_lt_of_gt hrs)
      have hslt : s a < s b := by
        by_contra hnot
        have hgt : s b < s a :=
          lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ hab.ne (s.injective h.symm)
        rcases TauCeti.BraidGroup.eq_strand_of_transposition_lt hab hgt with ⟨rfl, rfl⟩
        simp only [adjSwap_apply, TauCeti.BraidGroup.transposition_apply_strand,
          TauCeti.BraidGroup.transposition_apply_strandSucc] at hval
        exact absurd hval (not_lt_of_gt hα)
      exact ⟨hne_pair, hslt, hval⟩
    · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (s.injective h1) (s.injective h2)
    · rintro ⟨a, b⟩ hp
      rw [Finset.mem_erase, mem_compInversions] at hp
      rcases hp with ⟨hne, hab, hval⟩
      refine ⟨(s a, s b), ?_, ?_⟩
      · rw [mem_compInversions]
        have hslt : s a < s b := by
          by_contra hnot
          have hgt : s b < s a :=
            lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ hab.ne (s.injective h.symm)
          rcases TauCeti.BraidGroup.eq_strand_of_transposition_lt hab hgt with ⟨rfl, rfl⟩
          exact hne rfl
        refine ⟨hslt, ?_⟩
        simpa [adjSwap_apply, s, TauCeti.BraidGroup.transposition_eq_swap] using hval
      · simp [s, TauCeti.BraidGroup.transposition_eq_swap]
  rw [compInvCount_def, compInvCount_def, hcard, Finset.card_erase_of_mem hmem]
  have hpos : 0 < (compInversions α).card := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

end WeakCompositions

/-! ### Dominance Order on Weak Compositions -/

section Dominance

variable {n : ℕ}

/-- Dominance order on weak compositions: `α` dominates `β` (`α ≥_Dom β`) if every prefix sum of
`β` is at most the corresponding prefix sum of `α`. -/
def CompDominates (α β : Fin n → ℕ) : Prop :=
  ∀ k : Fin n, ∑ i ∈ Finset.Iic k, β i ≤ ∑ i ∈ Finset.Iic k, α i

/-- Defining equation for `CompDominates`. -/
theorem compDominates_def (α β : Fin n → ℕ) :
    CompDominates α β ↔ ∀ k : Fin n, ∑ i ∈ Finset.Iic k, β i ≤ ∑ i ∈ Finset.Iic k, α i :=
  Iff.rfl

/-- Decidability of the dominance relation on weak compositions of fixed length `n`. -/
instance instDecidableRelCompDominates : DecidableRel (CompDominates (n := n)) :=
  fun α β ↦ inferInstanceAs
    (Decidable (∀ k : Fin n, ∑ i ∈ Finset.Iic k, β i ≤ ∑ i ∈ Finset.Iic k, α i))

/-- Dominance order is reflexive. -/
theorem compDominates_refl (α : Fin n → ℕ) : CompDominates α α :=
  fun _ ↦ le_rfl

/-- Dominance order is transitive. -/
theorem compDominates_trans {α β γ : Fin n → ℕ}
    (h₁ : CompDominates α β) (h₂ : CompDominates β γ) : CompDominates α γ :=
  fun k ↦ (h₂ k).trans (h₁ k)

/-- Dominance order is antisymmetric. -/
theorem compDominates_antisymm {α β : Fin n → ℕ}
    (h₁ : CompDominates α β) (h₂ : CompDominates β α) : α = β := by
  have hsum : ∀ k : Fin n, ∑ i ∈ Finset.Iic k, α i = ∑ i ∈ Finset.Iic k, β i :=
    fun k ↦ le_antisymm (h₂ k) (h₁ k)
  ext k
  rcases k with ⟨m, hm⟩
  cases m with
  | zero =>
    have h0 := hsum ⟨0, hm⟩
    have hIic : Finset.Iic (⟨0, hm⟩ : Fin n) = {⟨0, hm⟩} := by
      ext x
      simp [Fin.ext_iff, Fin.le_def]
    simpa [hIic] using h0
  | succ m =>
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have hprev := hsum ⟨m, hm'⟩
    have hcurr := hsum ⟨m + 1, hm⟩
    have hinsert : Finset.Iic (⟨m + 1, hm⟩ : Fin n) =
        insert ⟨m + 1, hm⟩ (Finset.Iic ⟨m, hm'⟩) := by
      ext x
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
      omega
    have hnotmem : (⟨m + 1, hm⟩ : Fin n) ∉ Finset.Iic ⟨m, hm'⟩ := by
      simp [Fin.le_def]
    rw [hinsert, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, hprev] at hcurr
    exact Nat.add_right_cancel hcurr

/-- Dominance implies inequality of total sums. -/
theorem CompDominates.sum_le {α β : Fin n → ℕ} (h : CompDominates α β) :
    ∑ i : Fin n, β i ≤ ∑ i : Fin n, α i := by
  cases n with
  | zero => simp
  | succ m =>
    have hlast := h (Fin.last m)
    have hIic : Finset.Iic (Fin.last m) = Finset.univ := by
      ext i
      simp [Fin.le_last]
    simpa [hIic] using hlast

/-- Swapping `i ≤ j` with `α i ≤ α j` weakly increases dominance. -/
theorem compDominates_comp_swap_of_le {α : Fin n → ℕ} {i j : Fin n}
    (hij : i ≤ j) (hα : α i ≤ α j) :
    CompDominates (α ∘ Equiv.swap i j) α := by
  intro k
  by_cases hki : k < i
  · refine le_of_eq (Finset.sum_congr rfl fun m hm ↦ ?_)
    have hmi : m < i := lt_of_le_of_lt (Finset.mem_Iic.mp hm) hki
    have hmj : m < j := lt_of_lt_of_le hmi hij
    simp [Equiv.swap_apply_of_ne_of_ne hmi.ne hmj.ne]
  · push Not at hki
    by_cases hkj : k < j
    · have hi_mem : i ∈ Finset.Iic k := Finset.mem_Iic.mpr hki
      rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hi_mem]
      refine Nat.add_le_add ?_ (le_of_eq (Finset.sum_congr rfl fun m hm ↦ ?_))
      · simpa [Function.comp_apply] using hα
      · rcases Finset.mem_erase.mp hm with ⟨hmi, hmk⟩
        have hmj : m ≠ j := (lt_of_le_of_lt (Finset.mem_Iic.mp hmk) hkj).ne
        simp [Equiv.swap_apply_of_ne_of_ne hmi hmj]
    · push Not at hkj
      refine le_of_eq ?_
      symm
      refine Finset.sum_bij (fun m _ ↦ Equiv.swap i j m) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Iic] at hm ⊢
        by_cases hmi : m = i
        · subst hmi; simpa using hkj
        · by_cases hmj : m = j
          · subst hmj; simpa using hki
          · rwa [Equiv.swap_apply_of_ne_of_ne hmi hmj]
      · intro m₁ _ m₂ _ h
        exact (Equiv.swap i j).injective h
      · intro m hm
        refine ⟨Equiv.swap i j m, ?_, Equiv.swap_apply_self i j m⟩
        rw [Finset.mem_Iic] at hm ⊢
        by_cases hmi : m = i
        · subst hmi; simpa using hkj
        · by_cases hmj : m = j
          · subst hmj; simpa using hki
          · rwa [Equiv.swap_apply_of_ne_of_ne hmi hmj]
      · intro m _
        rfl

/-- Swapping an inversion pair `i < j` with `α i < α j` increases dominance. -/
theorem compDominates_comp_swap_of_lt {α : Fin n → ℕ} {i j : Fin n}
    (hij : i < j) (hα : α i < α j) :
    CompDominates (α ∘ Equiv.swap i j) α :=
  compDominates_comp_swap_of_le hij.le hα.le

/-- Uniform shifting preserves and reflects dominance order. -/
theorem compDominates_compShiftRight_iff (α β : Fin n → ℕ) (k : ℕ) :
    CompDominates (compShiftRight α k) (compShiftRight β k) ↔ CompDominates α β := by
  simp only [compDominates_def, compShiftRight_apply, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, Nat.add_le_add_iff_right]

end Dominance

/-! ### Left-Swaps, Flattening, and Quasi-Left-Swaps -/

section LeftSwaps

variable {n : ℕ}

/-- Single-step left-swap relation: `β` is obtained from `α` by swapping two entries `i < j` with
`α i < α j`. -/
def IsLeftSwapStep (α β : Fin n → ℕ) : Prop :=
  ∃ i j : Fin n, i < j ∧ α i < α j ∧ β = α ∘ Equiv.swap i j

/-- Defining equivalence for `IsLeftSwapStep`. -/
theorem isLeftSwapStep_def (α β : Fin n → ℕ) :
    IsLeftSwapStep α β ↔ ∃ i j : Fin n, i < j ∧ α i < α j ∧ β = α ∘ Equiv.swap i j :=
  Iff.rfl

/-- A single left-swap strictly decreases the inversion count. -/
theorem IsLeftSwapStep.compInvCount_lt {α β : Fin n → ℕ} (h : IsLeftSwapStep α β) :
    compInvCount β < compInvCount α := by
  rcases h with ⟨i, j, hij, hα, rfl⟩
  exact compInvCount_comp_swap_lt hij hα

/-- A single left-swap increases dominance (`β ≥_Dom α`). -/
theorem IsLeftSwapStep.compDominates {α β : Fin n → ℕ} (h : IsLeftSwapStep α β) :
    CompDominates β α := by
  rcases h with ⟨i, j, hij, hα, rfl⟩
  exact compDominates_comp_swap_of_lt hij hα

/-- A single left-swap preserves the total sum of entries. -/
theorem IsLeftSwapStep.sum_eq {α β : Fin n → ℕ} (h : IsLeftSwapStep α β) :
    ∑ i : Fin n, β i = ∑ i : Fin n, α i := by
  rcases h with ⟨i, j, _, _, rfl⟩
  exact Equiv.sum_comp (Equiv.swap i j) α

private lemma isLeftSwapStep_compShiftRight_of {α β : Fin n → ℕ} {k : ℕ}
    (h : IsLeftSwapStep α β) :
    IsLeftSwapStep (compShiftRight α k) (compShiftRight β k) := by
  rcases h with ⟨i, j, hij, hα, rfl⟩
  refine ⟨i, j, hij, Nat.add_lt_add_right hα k, ?_⟩
  ext m
  simp

private lemma exists_of_isLeftSwapStep_compShiftRight {α γ : Fin n → ℕ} {k : ℕ}
    (h : IsLeftSwapStep (compShiftRight α k) γ) :
    ∃ β : Fin n → ℕ, γ = compShiftRight β k ∧ IsLeftSwapStep α β := by
  rcases h with ⟨i, j, hij, hα, rfl⟩
  refine ⟨α ∘ Equiv.swap i j, ?_, ⟨i, j, hij, Nat.lt_of_add_lt_add_right hα, rfl⟩⟩
  ext m
  simp

/-- Reachability by a finite (possibly empty) sequence of single-step left-swaps. -/
def IsLeftSwap (α β : Fin n → ℕ) : Prop :=
  Relation.ReflTransGen IsLeftSwapStep α β

/-- Defining equation for `IsLeftSwap`. -/
theorem isLeftSwap_def (α β : Fin n → ℕ) :
    IsLeftSwap α β ↔ Relation.ReflTransGen IsLeftSwapStep α β :=
  Iff.rfl

/-- Every weak composition is a left-swap of itself. -/
theorem isLeftSwap_refl (α : Fin n → ℕ) : IsLeftSwap α α :=
  Relation.ReflTransGen.refl

/-- Transitivity of `IsLeftSwap`. -/
theorem IsLeftSwap.trans {α β γ : Fin n → ℕ} (h₁ : IsLeftSwap α β) (h₂ : IsLeftSwap β γ) :
    IsLeftSwap α γ :=
  Relation.ReflTransGen.trans h₁ h₂

/-- A single left-swap step yields a left-swap. -/
theorem IsLeftSwapStep.isLeftSwap {α β : Fin n → ℕ} (h : IsLeftSwapStep α β) :
    IsLeftSwap α β :=
  Relation.ReflTransGen.single h

/-- Any left-swap of `α` dominates `α`. -/
theorem IsLeftSwap.compDominates {α β : Fin n → ℕ} (h : IsLeftSwap α β) :
    CompDominates β α := by
  induction h with
  | refl => exact compDominates_refl α
  | tail _ hstep ih => exact compDominates_trans hstep.compDominates ih

/-- The left-swap relation is antisymmetric. -/
theorem IsLeftSwap.antisymm {α β : Fin n → ℕ} (h₁ : IsLeftSwap α β) (h₂ : IsLeftSwap β α) :
    α = β :=
  compDominates_antisymm h₂.compDominates h₁.compDominates

/-- Left-swaps preserve the total sum of entries. -/
theorem IsLeftSwap.sum_eq {α β : Fin n → ℕ} (h : IsLeftSwap α β) :
    ∑ i : Fin n, β i = ∑ i : Fin n, α i := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact hstep.sum_eq.trans ih

/-- An antitone (weakly decreasing) weak composition admits no nontrivial left-swaps. -/
theorem IsLeftSwap.eq_of_antitone {α β : Fin n → ℕ} (hα : Antitone α) (h : IsLeftSwap α β) :
    β = α := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨γ, hstep, _⟩
  · rfl
  · rcases hstep with ⟨i, j, hij, hlt, _⟩
    exact absurd hlt (not_lt_of_ge (hα hij.le))

/-- Every left-swap of `α` is obtained by permuting the entries of `α`. -/
theorem IsLeftSwap.exists_perm {α β : Fin n → ℕ} (h : IsLeftSwap α β) :
    ∃ w : Equiv.Perm (Fin n), β = α ∘ w := by
  induction h with
  | refl => exact ⟨1, rfl⟩
  | tail _ hstep ih =>
    rcases ih with ⟨w, rfl⟩
    rcases hstep with ⟨i, j, _, _, rfl⟩
    exact ⟨w * Equiv.swap i j, rfl⟩

/-- Left-swaps preserve whether all entries of a weak composition are positive. -/
theorem IsLeftSwap.pos_iff {α β : Fin n → ℕ} (h : IsLeftSwap α β) :
    (∀ i : Fin n, 0 < α i) ↔ (∀ i : Fin n, 0 < β i) := by
  rcases h.exists_perm with ⟨w, rfl⟩
  constructor
  · intro hpos i
    exact hpos (w i)
  · intro hpos i
    simpa using hpos (w.symm i)

private lemma exists_of_isLeftSwap_compShiftRight {α γ : Fin n → ℕ} {k : ℕ}
    (h : IsLeftSwap (compShiftRight α k) γ) :
    ∃ β : Fin n → ℕ, γ = compShiftRight β k ∧ IsLeftSwap α β := by
  induction h with
  | refl => exact ⟨α, rfl, isLeftSwap_refl α⟩
  | tail _ hstep ih =>
    rcases ih with ⟨β, rfl, hαβ⟩
    rcases exists_of_isLeftSwapStep_compShiftRight hstep with ⟨β', rfl, hββ'⟩
    exact ⟨β', rfl, hαβ.trans hββ'.isLeftSwap⟩

/-- Uniform shifting preserves and reflects the left-swap relation. -/
theorem IsLeftSwap.compShiftRight_iff {α β : Fin n → ℕ} {k : ℕ} :
    IsLeftSwap (compShiftRight α k) (compShiftRight β k) ↔ IsLeftSwap α β := by
  constructor
  · intro h
    rcases exists_of_isLeftSwap_compShiftRight h with ⟨β', heq, hαβ'⟩
    rwa [compShiftRight_injective k heq]
  · intro h
    induction h with
    | refl => exact isLeftSwap_refl _
    | tail _ hstep ih => exact ih.trans (isLeftSwapStep_compShiftRight_of hstep).isLeftSwap

/-- The finite set of all weak compositions reachable from `α` by left-swaps. -/
noncomputable def lswap (α : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  @Finset.filter _ (IsLeftSwap α) (Classical.decPred _)
    (Finset.univ.image fun w : Equiv.Perm (Fin n) ↦ α ∘ w)

/-- Membership in `lswap α` is equivalent to `IsLeftSwap α`. -/
@[simp]
theorem mem_lswap_iff {α β : Fin n → ℕ} : β ∈ lswap α ↔ IsLeftSwap α β := by
  simp only [lswap, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact fun h ↦ h.2
  · intro h
    rcases h.exists_perm with ⟨w, rfl⟩
    exact ⟨⟨w, rfl⟩, h⟩

/-- Every weak composition belongs to its own left-swap set. -/
theorem self_mem_lswap (α : Fin n → ℕ) : α ∈ lswap α :=
  mem_lswap_iff.mpr (isLeftSwap_refl α)

/-- The left-swap set of a weakly decreasing (antitone) composition is a singleton. -/
theorem lswap_of_antitone {α : Fin n → ℕ} (hα : Antitone α) : lswap α = {α} := by
  ext β
  simp only [mem_lswap_iff, Finset.mem_singleton]
  exact ⟨IsLeftSwap.eq_of_antitone hα, fun h ↦ h ▸ isLeftSwap_refl α⟩

/-- Shifting a composition uniformly by `k` images its left-swap set under `compShiftRight · k`. -/
theorem lswap_compShiftRight (α : Fin n → ℕ) (k : ℕ) :
    lswap (compShiftRight α k) = (lswap α).image (fun β ↦ compShiftRight β k) := by
  ext γ
  simp only [mem_lswap_iff, Finset.mem_image]
  constructor
  · intro h
    rcases exists_of_isLeftSwap_compShiftRight h with ⟨β, rfl, hαβ⟩
    exact ⟨β, hαβ, rfl⟩
  · rintro ⟨β, hαβ, rfl⟩
    exact IsLeftSwap.compShiftRight_iff.mpr hαβ

/-- The flattening of `α`, obtained by removing all zero entries while preserving order. -/
def flat (α : Fin n → ℕ) : List ℕ :=
  (List.ofFn α).filter (· ≠ 0)

/-- Defining equation for `flat`. -/
theorem flat_def (α : Fin n → ℕ) : flat α = (List.ofFn α).filter (· ≠ 0) := rfl

/-- If all entries of `α` are positive, flattening leaves `List.ofFn α` unchanged. -/
theorem flat_eq_ofFn_of_pos {α : Fin n → ℕ} (hα : ∀ i : Fin n, 0 < α i) :
    flat α = List.ofFn α := by
  rw [flat_def, List.filter_eq_self]
  intro x hx
  rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
  exact decide_eq_true (Nat.ne_of_gt (hα i))

/-- On compositions with all positive entries, flattening is injective. -/
theorem flat_eq_iff_of_pos {α β : Fin n → ℕ}
    (hα : ∀ i : Fin n, 0 < α i) (hβ : ∀ i : Fin n, 0 < β i) :
    flat α = flat β ↔ α = β := by
  rw [flat_eq_ofFn_of_pos hα, flat_eq_ofFn_of_pos hβ, List.ofFn_inj]

/-- Shifting by a positive integer `k` ensures flattening preserves all entries. -/
theorem flat_compShiftRight_pos (α : Fin n → ℕ) {k : ℕ} (hk : 0 < k) :
    flat (compShiftRight α k) = List.ofFn (compShiftRight α k) :=
  flat_eq_ofFn_of_pos fun i ↦ Nat.add_pos_right (α i) hk

/-- Quasi-left-swap predicate: `γ` is a left-swap of `α` that is dominance-minimal among all
left-swaps of `α` having the same flattening as `γ`. -/
def IsQuasiLeftSwap (α γ : Fin n → ℕ) : Prop :=
  IsLeftSwap α γ ∧ ∀ τ : Fin n → ℕ, IsLeftSwap α τ → flat γ = flat τ → CompDominates τ γ

/-- Defining equivalence for `IsQuasiLeftSwap`. -/
theorem isQuasiLeftSwap_def (α γ : Fin n → ℕ) :
    IsQuasiLeftSwap α γ ↔
      IsLeftSwap α γ ∧ ∀ τ : Fin n → ℕ, IsLeftSwap α τ → flat γ = flat τ → CompDominates τ γ :=
  Iff.rfl

/-- Every weak composition is a quasi-left-swap of itself. -/
@[simp]
theorem isQuasiLeftSwap_refl (α : Fin n → ℕ) : IsQuasiLeftSwap α α :=
  ⟨isLeftSwap_refl α, fun _ hτ _ ↦ hτ.compDominates⟩

/-- Every quasi-left-swap of `α` is in particular a left-swap of `α`. -/
theorem IsQuasiLeftSwap.isLeftSwap {α γ : Fin n → ℕ} (h : IsQuasiLeftSwap α γ) :
    IsLeftSwap α γ :=
  h.1

/-- Any left-swap of `α` with the same flattening as a quasi-left-swap `γ` dominates `γ`. -/
theorem IsQuasiLeftSwap.compDominates_of_flat_eq {α γ τ : Fin n → ℕ}
    (h : IsQuasiLeftSwap α γ) (hτ : IsLeftSwap α τ) (hf : flat γ = flat τ) :
    CompDominates τ γ :=
  h.2 τ hτ hf

/-- The finite set of quasi-left-swaps of `α`. -/
noncomputable def qlswap (α : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (lswap α).filter fun γ ↦ ∀ τ ∈ lswap α, flat γ = flat τ → CompDominates τ γ

/-- Membership in `qlswap α` is equivalent to `IsQuasiLeftSwap α`. -/
@[simp]
theorem mem_qlswap_iff {α γ : Fin n → ℕ} : γ ∈ qlswap α ↔ IsQuasiLeftSwap α γ := by
  simp only [qlswap, Finset.mem_filter, mem_lswap_iff, isQuasiLeftSwap_def]

/-- The quasi-left-swap set is a subset of the left-swap set. -/
theorem qlswap_subset_lswap (α : Fin n → ℕ) : qlswap α ⊆ lswap α :=
  Finset.filter_subset _ _

/-- Every weak composition belongs to its own quasi-left-swap set. -/
theorem self_mem_qlswap (α : Fin n → ℕ) : α ∈ qlswap α :=
  mem_qlswap_iff.mpr (isQuasiLeftSwap_refl α)

/-- When all entries of `α` are positive, every left-swap of `α` is a quasi-left-swap. -/
theorem qlswap_eq_lswap_of_pos {α : Fin n → ℕ} (hα : ∀ i : Fin n, 0 < α i) :
    qlswap α = lswap α := by
  ext γ
  simp only [mem_qlswap_iff, mem_lswap_iff, isQuasiLeftSwap_def, and_iff_left_iff_imp]
  intro hγ τ hτ hflat
  have hγpos : ∀ i : Fin n, 0 < γ i := hγ.pos_iff.mp hα
  have hτpos : ∀ i : Fin n, 0 < τ i := hτ.pos_iff.mp hα
  rw [(flat_eq_iff_of_pos hγpos hτpos).mp hflat]
  exact compDominates_refl τ

/-- Shifting any weak composition by a positive integer forces `qlswap` to equal `lswap`. -/
theorem qlswap_compShiftRight_pos (α : Fin n → ℕ) {k : ℕ} (hk : 0 < k) :
    qlswap (compShiftRight α k) = lswap (compShiftRight α k) :=
  qlswap_eq_lswap_of_pos fun i ↦ Nat.add_pos_right (α i) hk

end LeftSwaps

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: `(1, 0)` dominates `(0, 1)`. -/
theorem compDominates_finTwo_one_zero :
    CompDominates (![1, 0] : Fin 2 → ℕ) (![0, 1] : Fin 2 → ℕ) := by
  decide

/-- Witness that `(1, 0)` is a left-swap of `(0, 1)`. -/
theorem mem_lswap_finTwo_zero_one : (![1, 0] : Fin 2 → ℕ) ∈ lswap (![0, 1] : Fin 2 → ℕ) := by
  rw [mem_lswap_iff]
  refine IsLeftSwapStep.isLeftSwap ⟨(0 : Fin 2), (1 : Fin 2), by decide, by decide, ?_⟩
  ext i
  fin_cases i <;> decide

/-- Negative witness: `(0, 1)` is not a left-swap of the antitone composition `(1, 0)`. -/
theorem not_mem_lswap_finTwo_one_zero : (![0, 1] : Fin 2 → ℕ) ∉ lswap (![1, 0] : Fin 2 → ℕ) := by
  rw [mem_lswap_iff]
  intro h
  have hdom : CompDominates (![0, 1] : Fin 2 → ℕ) (![1, 0] : Fin 2 → ℕ) := h.compDominates
  have h0 := hdom (0 : Fin 2)
  revert h0
  decide

/-- Sharpness witness: `(1, 0)` lies in `lswap (0, 1)` but not in `qlswap (0, 1)`. -/
theorem not_mem_qlswap_finTwo_zero_one :
    (![1, 0] : Fin 2 → ℕ) ∉ qlswap (![0, 1] : Fin 2 → ℕ) := by
  rw [mem_qlswap_iff, isQuasiLeftSwap_def]
  intro h
  have hflat : flat (![1, 0] : Fin 2 → ℕ) = flat (![0, 1] : Fin 2 → ℕ) := by decide
  have hdom : CompDominates (![0, 1] : Fin 2 → ℕ) (![1, 0] : Fin 2 → ℕ) :=
    h.2 ![0, 1] (isLeftSwap_refl _) hflat
  have h0 := hdom (0 : Fin 2)
  revert h0
  decide

/-- Positive-entry witness: `(2, 1)` belongs to `qlswap (1, 2)`. -/
theorem mem_qlswap_finTwo_one_two : (![2, 1] : Fin 2 → ℕ) ∈ qlswap (![1, 2] : Fin 2 → ℕ) := by
  rw [qlswap_eq_lswap_of_pos (fun i ↦ by fin_cases i <;> decide), mem_lswap_iff]
  refine IsLeftSwapStep.isLeftSwap ⟨(0 : Fin 2), (1 : Fin 2), by decide, by decide, ?_⟩
  ext i
  fin_cases i <;> decide

/-- Incomparability witness (left): `(2, 0, 1)` does not dominate `(1, 2, 0)`. -/
theorem not_compDominates_finThree_left :
    ¬ CompDominates (![2, 0, 1] : Fin 3 → ℕ) (![1, 2, 0] : Fin 3 → ℕ) := by
  decide

/-- Incomparability witness (right): `(1, 2, 0)` does not dominate `(2, 0, 1)`. -/
theorem not_compDominates_finThree_right :
    ¬ CompDominates (![1, 2, 0] : Fin 3 → ℕ) (![2, 0, 1] : Fin 3 → ℕ) := by
  decide

end Witnesses

end KeyPolynomial
