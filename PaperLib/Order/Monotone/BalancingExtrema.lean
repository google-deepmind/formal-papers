module

public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Robin-Hood Balancing Moves and Fixed-Sum Discrete Extrema

Discrete order-theoretic optimization for functions `F : (Fin r → ℕ) → α` valued in a preordered
type `α` on fixed-sum slices `{v : Fin r → ℕ | ∑ i, v i = S}`:

- **Robin-Hood moves (`balancingStep`)**: one-unit transfers incrementing `i` and decrementing `j`
  (`i ≠ j`), `@[simp, grind =]` API, permutation equivariance, reversibility, unit-gap swap, sum
  preservation, and exact sum-of-squares decrease `+ 2 * (v j - v i - 1)` for `v i < v j`.
- **Balanced and concentrated tuples (`IsBalancedFin`, `balancedFinTuple`, `IsConcentratedFin`,
  `concentratedFinTuple`)**: quotient–remainder characterization (`S / r` and `S / r + 1` with
  `S % r` upper entries when `0 < r`), single-coordinate concentration equivalence (`0 < r`),
  canonical constructors, and permutation uniqueness on fixed-sum slices.
- **Global fixed-sum extrema**: `IsPermInvariant`, `IsBalancingMonotoneOn`, `IsBalancingMonotone`,
  gap-two reduction (`v i + 2 ≤ v j`), global balanced maximum (`le_of_isBalancedFin`), and global
  concentrated minimum (`le_of_isConcentratedFin`).
- **Multinomial extrema, dual quadratic extrema, and witnesses**: exact transfer identity
  `(v i + 1) * multinomial (balancingStep v i j) = v j * multinomial v`, multinomial extrema,
  order-dual `∑ i, (v i) ^ 2` extrema and negative witness, the GNYZ length-first non-monotonicity
  witness at `r = 3, S = 8` (`![4, 4, 0]`, `![6, 1, 1]`, `![4, 2, 2]` giving `70`, `56`, `420`),
  and `[Nontrivial]` separation witnesses.

## Main declarations

- `balancingStep`, `sum_balancingStep`, `sum_sq_balancingStep_add`, `sum_sq_balancingStep_lt`.
- `IsBalancedFin`, `isBalancedFin_iff_div_mod`, `exists_perm_of_isBalancedFin_of_sum_eq`,
  `balancedFinTuple`, `isBalancedFin_balancedFinTuple`, `sum_balancedFinTuple`.
- `IsConcentratedFin`, `isConcentratedFin_iff_exists_eq_sum`,
  `exists_perm_of_isConcentratedFin_of_sum_eq`, `concentratedFinTuple`,
  `isConcentratedFin_concentratedFinTuple`, `sum_concentratedFinTuple`.
- `IsPermInvariant`, `IsBalancingMonotoneOn`, `IsBalancingMonotone`,
  `isBalancingMonotoneOn_iff_gap_two`, `le_of_isBalancedFin`, `le_of_isConcentratedFin`.
- `isPermInvariant_multinomial`, `mul_multinomial_balancingStep`,
  `isBalancingMonotone_multinomial`, `multinomial_le_of_isBalancedFin`,
  `multinomial_eq_one_of_isConcentratedFin`, `one_le_multinomial_of_sum_eq`,
  `sum_sq_le_of_isBalancedFin`, `sum_sq_le_of_isConcentratedFin`,
  `not_isBalancingMonotoneOn_sum_sq`, `exists_multinomial_nonmonotone_support_card`.
-/

@[expose] public section

open scoped Nat

private lemma sum_univ_eq_add_add_erase {r : ℕ} {i j : Fin r} (hij : i ≠ j) (g : Fin r → ℕ) :
    ∑ k : Fin r, g k = g i + g j + ∑ k ∈ (Finset.univ.erase i).erase j, g k := by
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
    ← Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]

private lemma prod_univ_eq_mul_mul_erase {r : ℕ} {i j : Fin r} (hij : i ≠ j) (g : Fin r → ℕ) :
    ∏ k : Fin r, g k = g i * g j * ∏ k ∈ (Finset.univ.erase i).erase j, g k := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ g (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), mul_assoc]

section BalancingStep

variable {r : ℕ}

/-- One-unit Robin-Hood balancing move on `v : Fin r → ℕ`: leaves `v` unchanged when `i = j`,
and otherwise increments coordinate `i` by `1` while decrementing coordinate `j` by `1`. -/
def balancingStep (v : Fin r → ℕ) (i j : Fin r) : Fin r → ℕ :=
  if i = j then v else Function.update (Function.update v i (v i + 1)) j (v j - 1)

/-- Definitional equality for `balancingStep`. -/
lemma balancingStep_def (v : Fin r → ℕ) (i j : Fin r) :
    balancingStep v i j =
      if i = j then v else Function.update (Function.update v i (v i + 1)) j (v j - 1) := rfl

@[simp, grind =]
lemma balancingStep_self (v : Fin r → ℕ) (i : Fin r) : balancingStep v i i = v := by
  simp only [balancingStep, ↓reduceIte]

@[simp, grind =]
lemma balancingStep_apply_left {v : Fin r → ℕ} {i j : Fin r} (hij : i ≠ j) :
    balancingStep v i j i = v i + 1 := by
  simp only [balancingStep, hij, ↓reduceIte, Function.update_of_ne hij, Function.update_self]

@[simp, grind =]
lemma balancingStep_apply_right {v : Fin r → ℕ} {i j : Fin r} (hij : i ≠ j) :
    balancingStep v i j j = v j - 1 := by
  simp only [balancingStep, hij, ↓reduceIte, Function.update_self]

@[simp, grind =]
lemma balancingStep_apply_of_ne {v : Fin r → ℕ} {i j k : Fin r} (hki : k ≠ i) (hkj : k ≠ j) :
    balancingStep v i j k = v k := by
  by_cases hij : i = j
  · subst hij; simp only [balancingStep_self]
  · simp only [balancingStep, hij, ↓reduceIte, Function.update_of_ne hkj,
      Function.update_of_ne hki]

/-- Balancing moves commute with coordinate permutations. -/
theorem balancingStep_comp_perm (v : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) (i j : Fin r) :
    balancingStep (v ∘ σ) i j = balancingStep v (σ i) (σ j) ∘ σ := by
  by_cases hij : i = j
  · subst hij; simp only [balancingStep_self]
  · have hσ : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
    funext k; simp only [Function.comp_apply]
    by_cases hki : k = i
    · subst hki; rw [balancingStep_apply_left hij, balancingStep_apply_left hσ]; rfl
    · by_cases hkj : k = j
      · subst hkj; rw [balancingStep_apply_right hij, balancingStep_apply_right hσ]; rfl
      · rw [balancingStep_apply_of_ne hki hkj,
          balancingStep_apply_of_ne (fun h ↦ hki (σ.injective h)) (fun h ↦ hkj (σ.injective h))]
        rfl

/-- Applying the reverse transfer cancels `balancingStep v i j` whenever `i ≠ j` and `1 ≤ v j`. -/
theorem balancingStep_balancingStep_symm {v : Fin r → ℕ} {i j : Fin r}
    (hij : i ≠ j) (hj : 1 ≤ v j) : balancingStep (balancingStep v i j) j i = v := by
  funext k
  by_cases hki : k = i
  · subst hki; rw [balancingStep_apply_right hij.symm, balancingStep_apply_left hij]; omega
  · by_cases hkj : k = j
    · subst hkj; rw [balancingStep_apply_left hij.symm, balancingStep_apply_right hij]; omega
    · rw [balancingStep_apply_of_ne hkj hki, balancingStep_apply_of_ne hki hkj]

/-- When two distinct coordinates differ by `1`, `balancingStep v i j` swaps `i` and `j`. -/
theorem balancingStep_eq_comp_swap_of_eq_add_one {v : Fin r → ℕ} {i j : Fin r}
    (hij : i ≠ j) (hgap : v j = v i + 1) : balancingStep v i j = v ∘ Equiv.swap i j := by
  funext k; simp only [Function.comp_apply]
  by_cases hki : k = i
  · subst hki; rw [balancingStep_apply_left hij, Equiv.swap_apply_left, hgap]
  · by_cases hkj : k = j
    · subst hkj; rw [balancingStep_apply_right hij, Equiv.swap_apply_right, hgap]; omega
    · rw [balancingStep_apply_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

/-- A Robin-Hood balancing move preserves the total coordinate sum whenever `1 ≤ v j`. -/
theorem sum_balancingStep {v : Fin r → ℕ} {i j : Fin r} (hj : 1 ≤ v j) :
    ∑ k : Fin r, balancingStep v i j k = ∑ k : Fin r, v k := by
  by_cases hij : i = j
  · subst hij; simp only [balancingStep_self]
  · rw [sum_univ_eq_add_add_erase hij (balancingStep v i j), sum_univ_eq_add_add_erase hij v,
      balancingStep_apply_left hij, balancingStep_apply_right hij,
      Finset.sum_congr rfl fun _ hk ↦ balancingStep_apply_of_ne
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]
    omega

/-- A Robin-Hood balancing move with `v i < v j` preserves the total coordinate sum. -/
theorem sum_balancingStep_of_lt {v : Fin r → ℕ} {i j : Fin r} (hlt : v i < v j) :
    ∑ k : Fin r, balancingStep v i j k = ∑ k : Fin r, v k := sum_balancingStep (by omega)

/-- Exact sum-of-squares decrease identity: for `i ≠ j` and `v i < v j`, `balancingStep v i j`
decreases `∑ k, (v k) ^ 2` by `2 * (v j - v i - 1)`. -/
theorem sum_sq_balancingStep_add {v : Fin r → ℕ} {i j : Fin r} (hij : i ≠ j) (hlt : v i < v j) :
    ∑ k : Fin r, (balancingStep v i j k) ^ 2 + 2 * (v j - v i - 1) = ∑ k : Fin r, (v k) ^ 2 := by
  rw [sum_univ_eq_add_add_erase hij (fun k ↦ (balancingStep v i j k) ^ 2),
    sum_univ_eq_add_add_erase hij (fun k ↦ (v k) ^ 2),
    balancingStep_apply_left hij, balancingStep_apply_right hij,
    Finset.sum_congr rfl fun _ hk ↦ by rw [balancingStep_apply_of_ne
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  rw [show v j - 1 = v i + d by omega, show v j - v i - 1 = d by omega, hd]; ring

/-- A balancing move across a gap `v i + 2 ≤ v j` strictly decreases `∑ k, (v k) ^ 2`. -/
theorem sum_sq_balancingStep_lt {v : Fin r → ℕ} {i j : Fin r} (hij : i ≠ j)
    (hgap : v i + 2 ≤ v j) : ∑ k : Fin r, (balancingStep v i j k) ^ 2 < ∑ k : Fin r, (v k) ^ 2 := by
  have hid := sum_sq_balancingStep_add hij (show v i < v j by omega); omega

/-- The sum of squares of `ℕ`-valued coordinates is at most the square of their sum. -/
theorem sum_sq_le_sq_sum (v : Fin r → ℕ) : ∑ k : Fin r, (v k) ^ 2 ≤ (∑ k : Fin r, v k) ^ 2 := by
  calc ∑ k : Fin r, (v k) ^ 2 = ∑ k : Fin r, v k * v k := by simp only [sq]
    _ ≤ ∑ k : Fin r, v k * (∑ m : Fin r, v m) := Finset.sum_le_sum fun k _ ↦
      Nat.mul_le_mul_left (v k) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k))
    _ = (∑ k : Fin r, v k) ^ 2 := by rw [← Finset.sum_mul, sq]

end BalancingStep

section BalancedTuples

variable {r : ℕ}

/-- A tuple `v : Fin r → ℕ` is *balanced* if any two entries differ by at most `1`. -/
def IsBalancedFin (v : Fin r → ℕ) : Prop := ∀ i j : Fin r, v i ≤ v j + 1

/-- Definitional equality for `IsBalancedFin`. -/
lemma isBalancedFin_def (v : Fin r → ℕ) : IsBalancedFin v = (∀ i j : Fin r, v i ≤ v j + 1) := rfl

@[simp, grind =]
lemma isBalancedFin_iff {v : Fin r → ℕ} : IsBalancedFin v ↔ ∀ i j : Fin r, v i ≤ v j + 1 := Iff.rfl

/-- Every constant tuple on `Fin r` is balanced. -/
lemma isBalancedFin_const (r c : ℕ) : IsBalancedFin (fun _ : Fin r ↦ c) :=
  fun _ _ ↦ Nat.le_succ c

/-- Balancing is invariant under coordinate permutations. -/
theorem isBalancedFin_comp_perm_iff {v : Fin r → ℕ} (σ : Equiv.Perm (Fin r)) :
    IsBalancedFin (v ∘ σ) ↔ IsBalancedFin v := by
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ h (σ i) (σ j)⟩
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i) (σ.symm j)

private lemma isBalancedFin_min_div_mod {v : Fin r → ℕ} (hr : 0 < r) (hv : IsBalancedFin v) :
    let m := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)) v
    m = (∑ k : Fin r, v k) / r ∧
      (Finset.univ.filter fun i : Fin r ↦ v i = m + 1).card = (∑ k : Fin r, v k) % r := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)
  set m := Finset.univ.inf' hne v
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hne v
  have hm_le : ∀ i : Fin r, m ≤ v i := fun i ↦ Finset.inf'_le v (Finset.mem_univ i)
  have hle_msucc : ∀ i : Fin r, v i ≤ m + 1 := fun i ↦ by simpa only [← hi₀] using hv i i₀
  set hiSet := Finset.univ.filter fun i : Fin r ↦ v i = m + 1
  have hcard_lt : hiSet.card < r := by
    have hnot : i₀ ∉ hiSet := by simp only [hiSet, Finset.mem_filter, Finset.mem_univ]; omega
    have hss : hiSet ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun h ↦ hnot (h ▸ Finset.mem_univ i₀)⟩
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
  have hsum : ∑ k : Fin r, v k = hiSet.card + r * m := by
    rw [Finset.sum_congr rfl fun k _ ↦ (by
        have := hm_le k; have := hle_msucc k; split_ifs <;> omega :
        v k = m + if v k = m + 1 then 1 else 0),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_boole, Nat.cast_id, add_comm]
  exact ⟨by rw [hsum, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hcard_lt, zero_add],
    by rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcard_lt]⟩

/-- Every entry of a balanced tuple (`0 < r`) equals `(∑ k, v k) / r` or `(∑ k, v k) / r + 1`. -/
theorem IsBalancedFin.eq_div_or_eq_div_add_one {v : Fin r → ℕ} (hr : 0 < r)
    (hv : IsBalancedFin v) (i : Fin r) :
    v i = (∑ k : Fin r, v k) / r ∨ v i = (∑ k : Fin r, v k) / r + 1 := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hr)
  obtain ⟨hmin, -⟩ := isBalancedFin_min_div_mod hr hv
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' hne v
  have h1 : Finset.univ.inf' hne v ≤ v i := Finset.inf'_le v (Finset.mem_univ i)
  have h2 : v i ≤ Finset.univ.inf' hne v + 1 := by simpa only [← hi₀] using hv i i₀
  rw [← hmin]; omega

/-- A balanced tuple on `Fin r` (`0 < r`) has `(∑ k, v k) % r` entries equal to `S / r + 1`. -/
theorem IsBalancedFin.card_filter_eq_div_add_one {v : Fin r → ℕ} (hr : 0 < r)
    (hv : IsBalancedFin v) :
    (Finset.univ.filter fun i : Fin r ↦ v i = (∑ k : Fin r, v k) / r + 1).card =
      (∑ k : Fin r, v k) % r := by
  obtain ⟨hmin, hcard⟩ := isBalancedFin_min_div_mod hr hv; simpa only [← hmin] using hcard

/-- A balanced tuple on `Fin r` (`0 < r`) has `r - (∑ k, v k) % r` entries equal to `S / r`. -/
theorem IsBalancedFin.card_filter_eq_div {v : Fin r → ℕ} (hr : 0 < r) (hv : IsBalancedFin v) :
    (Finset.univ.filter fun i : Fin r ↦ v i = (∑ k : Fin r, v k) / r).card =
      r - (∑ k : Fin r, v k) % r := by
  have hcompl : (Finset.univ.filter fun i : Fin r ↦ v i = (∑ k : Fin r, v k) / r) =
      (Finset.univ.filter fun i : Fin r ↦ v i = (∑ k : Fin r, v k) / r + 1)ᶜ := by
    ext i; simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv.eq_div_or_eq_div_add_one hr i with h | h <;> omega
  rw [hcompl, Finset.card_compl, Fintype.card_fin, hv.card_filter_eq_div_add_one hr]

/-- Quotient–remainder characterization of `IsBalancedFin` for `0 < r`. -/
theorem isBalancedFin_iff_div_mod {v : Fin r → ℕ} (hr : 0 < r) :
    IsBalancedFin v ↔
      ∀ i : Fin r, v i = (∑ k : Fin r, v k) / r ∨ v i = (∑ k : Fin r, v k) / r + 1 :=
  ⟨fun hv ↦ hv.eq_div_or_eq_div_add_one hr,
    fun h i j ↦ by rcases h i with hi | hi <;> rcases h j with hj | hj <;> omega⟩

/-- Permutation uniqueness of balanced tuples of equal coordinate sum. -/
theorem exists_perm_of_isBalancedFin_of_sum_eq {u v : Fin r → ℕ}
    (hu : IsBalancedFin u) (hv : IsBalancedFin v) (hsum : ∑ i : Fin r, u i = ∑ i : Fin r, v i) :
    ∃ σ : Equiv.Perm (Fin r), u = v ∘ σ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨Equiv.refl _, funext fun i ↦ i.elim0⟩
  · set S := ∑ i : Fin r, u i; set q := S / r
    set A := Finset.univ.filter fun i : Fin r ↦ u i = q + 1
    set B := Finset.univ.filter fun i : Fin r ↦ v i = q + 1
    have hAcard : A.card = S % r := hu.card_filter_eq_div_add_one hr
    have hBcard : B.card = S % r := by
      have h := hv.card_filter_eq_div_add_one hr; rw [← hsum] at h; exact h
    have hcard_eq : Fintype.card {i : Fin r // i ∈ A} = Fintype.card {i : Fin r // i ∈ B} := by
      simp only [Fintype.card_coe, hAcard, hBcard]
    have hcard_compl :
        Fintype.card {i : Fin r // i ∉ A} = Fintype.card {i : Fin r // i ∉ B} := by
      have h1 : Fintype.card {i : Fin r // i ∉ A} = (Aᶜ : Finset (Fin r)).card := by
        simpa only [Finset.mem_compl] using Fintype.card_coe (Aᶜ : Finset (Fin r))
      have h2 : Fintype.card {i : Fin r // i ∉ B} = (Bᶜ : Finset (Fin r)).card := by
        simpa only [Finset.mem_compl] using Fintype.card_coe (Bᶜ : Finset (Fin r))
      rw [h1, h2, Finset.card_compl, Finset.card_compl, hAcard, hBcard]
    let e₁ := Fintype.equivOfCardEq hcard_eq; let e₂ := Fintype.equivOfCardEq hcard_compl
    let σ : Equiv.Perm (Fin r) := (Equiv.Set.sumCompl (A : Set (Fin r))).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl (B : Set (Fin r))))
    refine ⟨σ, funext fun i ↦ ?_⟩; simp only [Function.comp_apply]
    by_cases hi : i ∈ A
    · have hi' : i ∈ (A : Set (Fin r)) := Finset.mem_coe.mpr hi
      have hσ : σ i = (e₁ ⟨i, hi'⟩).val := by
        simp only [σ, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem hi',
          Equiv.sumCongr_apply, Sum.map_inl]; rfl
      have hmemB : σ i ∈ B := hσ ▸ (e₁ ⟨i, hi'⟩).property
      rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hmemB).2]
    · have hi' : i ∉ (A : Set (Fin r)) := hi
      have hσ : σ i = (e₂ ⟨i, hi'⟩).val := by
        simp only [σ, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_notMem hi',
          Equiv.sumCongr_apply, Sum.map_inr]; rfl
      have hnotB : σ i ∉ B := hσ ▸ (e₂ ⟨i, hi'⟩).property
      have hui : u i = q := (hu.eq_div_or_eq_div_add_one hr i).resolve_right fun h ↦
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hvσ : v (σ i) = q := by
        have hcases := hv.eq_div_or_eq_div_add_one hr (σ i); rw [← hsum] at hcases
        exact hcases.resolve_right fun h ↦ hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [hui, hvσ]

/-- The canonical balanced tuple of length `r` and sum `S` (`0 < r`): first `S % r` entries equal
`S / r + 1` and the rest equal `S / r`. -/
def balancedFinTuple (r S : ℕ) : Fin r → ℕ := fun i ↦ S / r + if i.val < S % r then 1 else 0

/-- Definitional equality for `balancedFinTuple`. -/
lemma balancedFinTuple_def (r S : ℕ) :
    balancedFinTuple r S = fun i : Fin r ↦ S / r + if i.val < S % r then 1 else 0 := rfl

@[simp, grind =]
lemma balancedFinTuple_apply (r S : ℕ) (i : Fin r) :
    balancedFinTuple r S i = S / r + if i.val < S % r then 1 else 0 := rfl

/-- `balancedFinTuple r S` is always balanced. -/
theorem isBalancedFin_balancedFinTuple (r S : ℕ) : IsBalancedFin (balancedFinTuple r S) := by
  intro i j; simp only [balancedFinTuple_apply]; split_ifs <;> omega

/-- For `0 < r`, the coordinates of `balancedFinTuple r S` sum to `S`. -/
theorem sum_balancedFinTuple {r : ℕ} (hr : 0 < r) (S : ℕ) :
    ∑ i : Fin r, balancedFinTuple r S i = S := by
  simp only [balancedFinTuple_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Finset.sum_boole, Nat.cast_id]
  have hmod : S % r < r := Nat.mod_lt S hr
  have hcard : (Finset.univ.filter fun i : Fin r ↦ i.val < S % r).card = S % r := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (S % r)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.val, lt_trans b.isLt hmod⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          b.isLt⟩,
          rfl⟩)
  rw [hcard, Nat.div_add_mod]

/-- Every balanced tuple of sum `S` on `Fin r` (`0 < r`) is a permutation of
`balancedFinTuple r S`. -/
theorem exists_perm_balancedFinTuple_of_isBalancedFin {v : Fin r → ℕ} (hr : 0 < r)
    (hv : IsBalancedFin v) {S : ℕ} (hsum : ∑ i : Fin r, v i = S) :
    ∃ σ : Equiv.Perm (Fin r), v = balancedFinTuple r S ∘ σ :=
  exists_perm_of_isBalancedFin_of_sum_eq hv (isBalancedFin_balancedFinTuple r S)
    (hsum.trans (sum_balancedFinTuple hr S).symm)

end BalancedTuples

section ConcentratedTuples

variable {r : ℕ}

/-- A tuple `v : Fin r → ℕ` is *concentrated* if at most one entry is nonzero. -/
def IsConcentratedFin (v : Fin r → ℕ) : Prop := ∀ i j : Fin r, i ≠ j → v i = 0 ∨ v j = 0

/-- Definitional equality for `IsConcentratedFin`. -/
lemma isConcentratedFin_def (v : Fin r → ℕ) :
    IsConcentratedFin v = (∀ i j : Fin r, i ≠ j → v i = 0 ∨ v j = 0) := rfl

@[simp, grind =]
lemma isConcentratedFin_iff {v : Fin r → ℕ} :
    IsConcentratedFin v ↔ ∀ i j : Fin r, i ≠ j → v i = 0 ∨ v j = 0 := Iff.rfl

/-- The all-zero tuple on `Fin r` is concentrated. -/
lemma isConcentratedFin_zero (r : ℕ) : IsConcentratedFin (fun _ : Fin r ↦ 0) :=
  fun _ _ _ ↦ Or.inl rfl

/-- Concentration is invariant under coordinate permutations. -/
theorem isConcentratedFin_comp_perm_iff {v : Fin r → ℕ} (σ : Equiv.Perm (Fin r)) :
    IsConcentratedFin (v ∘ σ) ↔ IsConcentratedFin v := by
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h (σ i) (σ j) fun heq ↦ hij (σ.injective heq)⟩
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    h (σ.symm i) (σ.symm j) fun heq ↦ hij (σ.symm.injective heq)

/-- On a nonempty index set (`0 < r`), `v` is concentrated iff all mass lies at a single `i₀`. -/
theorem isConcentratedFin_iff_exists_eq_sum {v : Fin r → ℕ} (hr : 0 < r) :
    IsConcentratedFin v ↔
      ∃ i₀ : Fin r, v i₀ = ∑ k : Fin r, v k ∧ ∀ j : Fin r, j ≠ i₀ → v j = 0 := by
  refine ⟨fun hv ↦ ?_, fun ⟨i₀, _, hzero⟩ i j hij ↦
    if hi : i = i₀ then Or.inr (hzero j (hi ▸ hij.symm)) else Or.inl (hzero i hi)⟩
  by_cases hnz : ∃ i₀ : Fin r, v i₀ ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hnz
    exact ⟨i₀, (Finset.sum_eq_single i₀ (fun j _ hj ↦ (hv i₀ j hj.symm).resolve_left hi₀)
      fun h ↦ absurd (Finset.mem_univ i₀) h).symm, fun j hj ↦ (hv i₀ j hj.symm).resolve_left hi₀⟩
  · push Not at hnz
    exact ⟨⟨0, hr⟩, by simp only [hnz, Finset.sum_const_zero], fun j _ ↦ hnz j⟩

/-- On a nonempty index set (`0 < r`), `v` is concentrated iff `v = Pi.single i₀ (∑ k, v k)`. -/
theorem isConcentratedFin_iff_exists_single {v : Fin r → ℕ} (hr : 0 < r) :
    IsConcentratedFin v ↔ ∃ i₀ : Fin r, v = Pi.single i₀ (∑ k : Fin r, v k) := by
  rw [isConcentratedFin_iff_exists_eq_sum hr]
  refine exists_congr fun i₀ ↦ ⟨fun ⟨hsum, hzero⟩ ↦ funext fun k ↦ ?_, fun hv ↦ ?_⟩
  · by_cases hk : k = i₀
    · subst hk; simp only [Pi.single_eq_same, hsum]
    · simp only [Pi.single_eq_of_ne hk, hzero k hk]
  · exact ⟨by simpa only [Pi.single_eq_same] using congrFun hv i₀,
      fun j hj ↦ by simpa only [Pi.single_eq_of_ne hj] using congrFun hv j⟩

/-- Permutation uniqueness of concentrated tuples of equal coordinate sum. -/
theorem exists_perm_of_isConcentratedFin_of_sum_eq {u v : Fin r → ℕ}
    (hu : IsConcentratedFin u) (hv : IsConcentratedFin v)
    (hsum : ∑ i : Fin r, u i = ∑ i : Fin r, v i) : ∃ σ : Equiv.Perm (Fin r), u = v ∘ σ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨Equiv.refl _, funext fun i ↦ i.elim0⟩
  · obtain ⟨i₀, hui, huz⟩ := (isConcentratedFin_iff_exists_eq_sum hr).mp hu
    obtain ⟨j₀, hvj, hvz⟩ := (isConcentratedFin_iff_exists_eq_sum hr).mp hv
    refine ⟨Equiv.swap i₀ j₀, funext fun k ↦ ?_⟩; simp only [Function.comp_apply]
    by_cases hk : k = i₀
    · subst hk; rw [Equiv.swap_apply_left, hui, hvj, hsum]
    · rw [huz k hk, hvz _ fun h ↦
        hk ((Equiv.swap i₀ j₀).injective (h.trans (Equiv.swap_apply_left i₀ j₀).symm))]

/-- The canonical concentrated tuple `(S, 0, …, 0)` on `Fin r`. -/
def concentratedFinTuple (r S : ℕ) : Fin r → ℕ := fun i ↦ if i.val = 0 then S else 0

/-- Definitional equality for `concentratedFinTuple`. -/
lemma concentratedFinTuple_def (r S : ℕ) :
    concentratedFinTuple r S = fun i : Fin r ↦ if i.val = 0 then S else 0 := rfl

@[simp, grind =]
lemma concentratedFinTuple_apply (r S : ℕ) (i : Fin r) :
    concentratedFinTuple r S i = if i.val = 0 then S else 0 := rfl

/-- `concentratedFinTuple r S` is always concentrated. -/
theorem isConcentratedFin_concentratedFinTuple (r S : ℕ) :
    IsConcentratedFin (concentratedFinTuple r S) := by
  intro i j hij; simp only [concentratedFinTuple_apply]
  by_cases hi : i.val = 0
  · simp only [show j.val ≠ 0 from fun h ↦ hij (Fin.ext (hi.trans h.symm)), ↓reduceIte, or_true]
  · simp only [hi, ↓reduceIte, true_or]

/-- For `0 < r`, the coordinates of `concentratedFinTuple r S` sum to `S`. -/
theorem sum_concentratedFinTuple {r : ℕ} (hr : 0 < r) (S : ℕ) :
    ∑ i : Fin r, concentratedFinTuple r S i = S := by
  rw [Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
  · simp only [concentratedFinTuple_apply, ↓reduceIte]
  · intro j _ hj; simp only [concentratedFinTuple_apply, show j.val ≠ 0 from fun h ↦ hj (Fin.ext h),
      ↓reduceIte]
  · exact fun h ↦ absurd (Finset.mem_univ (⟨0, hr⟩ : Fin r)) h

/-- Every concentrated tuple of sum `S` on `Fin r` (`0 < r`) is a permutation of
`concentratedFinTuple r S`. -/
theorem exists_perm_concentratedFinTuple_of_isConcentratedFin {v : Fin r → ℕ} (hr : 0 < r)
    (hv : IsConcentratedFin v) {S : ℕ} (hsum : ∑ i : Fin r, v i = S) :
    ∃ σ : Equiv.Perm (Fin r), v = concentratedFinTuple r S ∘ σ :=
  exists_perm_of_isConcentratedFin_of_sum_eq hv (isConcentratedFin_concentratedFinTuple r S)
    (hsum.trans (sum_concentratedFinTuple hr S).symm)

end ConcentratedTuples

section BalancingMonotonePreorder

variable {α : Type*} [Preorder α] {r : ℕ}

/-- A preorder-valued function `F : (Fin r → ℕ) → α` is *permutation-invariant* if
`F (v ∘ σ) ≤ F v` for every tuple `v` and permutation `σ` (forcing order equivalence, and
exact equality in a `PartialOrder`). -/
def IsPermInvariant (F : (Fin r → ℕ) → α) : Prop :=
  ∀ (v : Fin r → ℕ) (σ : Equiv.Perm (Fin r)), F (v ∘ σ) ≤ F v

/-- Definitional equality for `IsPermInvariant`. -/
lemma isPermInvariant_def (F : (Fin r → ℕ) → α) :
    IsPermInvariant F = (∀ (v : Fin r → ℕ) (σ : Equiv.Perm (Fin r)), F (v ∘ σ) ≤ F v) := rfl

@[simp, grind =]
lemma isPermInvariant_iff {F : (Fin r → ℕ) → α} :
    IsPermInvariant F ↔ ∀ (v : Fin r → ℕ) (σ : Equiv.Perm (Fin r)), F (v ∘ σ) ≤ F v := Iff.rfl

/-- Applying `IsPermInvariant` in the direction `F (v ∘ σ) ≤ F v`. -/
lemma IsPermInvariant.comp_le {F : (Fin r → ℕ) → α} (hF : IsPermInvariant F)
    (v : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) : F (v ∘ σ) ≤ F v := hF v σ

/-- Symmetric direction of `IsPermInvariant` in an arbitrary preorder: `F v ≤ F (v ∘ σ)`. -/
lemma IsPermInvariant.le_comp {F : (Fin r → ℕ) → α} (hF : IsPermInvariant F)
    (v : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) : F v ≤ F (v ∘ σ) := by
  have hcomp : (v ∘ σ) ∘ σ.symm = v := funext fun k ↦ by
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  simpa only [hcomp] using hF (v ∘ σ) σ.symm

/-- In a `PartialOrder`, `IsPermInvariant` yields exact equality `F (v ∘ σ) = F v`. -/
lemma IsPermInvariant.comp_eq {β : Type*} [PartialOrder β] {F : (Fin r → ℕ) → β}
    (hF : IsPermInvariant F) (v : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) : F (v ∘ σ) = F v :=
  le_antisymm (hF.comp_le v σ) (hF.le_comp v σ)

/-- Exact equality under coordinate permutations implies `IsPermInvariant` in any preorder. -/
lemma isPermInvariant_of_eq {F : (Fin r → ℕ) → α}
    (h : ∀ (v : Fin r → ℕ) (σ : Equiv.Perm (Fin r)), F (v ∘ σ) = F v) : IsPermInvariant F :=
  fun v σ ↦ le_of_eq (h v σ)

/-- `F` is *balancing-monotone on the slice of sum `S`* if every Robin-Hood move with `i ≠ j` and
`v i < v j` on `{v | ∑ k, v k = S}` satisfies `F v ≤ F (balancingStep v i j)`. -/
def IsBalancingMonotoneOn (S : ℕ) (F : (Fin r → ℕ) → α) : Prop :=
  ∀ ⦃v : Fin r → ℕ⦄, ∑ k : Fin r, v k = S →
    ∀ ⦃i j : Fin r⦄, i ≠ j → v i < v j → F v ≤ F (balancingStep v i j)

/-- Definitional equality for `IsBalancingMonotoneOn`. -/
lemma isBalancingMonotoneOn_def (S : ℕ) (F : (Fin r → ℕ) → α) :
    IsBalancingMonotoneOn S F = (∀ ⦃v : Fin r → ℕ⦄, ∑ k : Fin r, v k = S →
      ∀ ⦃i j : Fin r⦄, i ≠ j → v i < v j → F v ≤ F (balancingStep v i j)) := rfl

@[simp, grind =]
lemma isBalancingMonotoneOn_iff {S : ℕ} {F : (Fin r → ℕ) → α} :
    IsBalancingMonotoneOn S F ↔ ∀ ⦃v : Fin r → ℕ⦄, ∑ k : Fin r, v k = S →
      ∀ ⦃i j : Fin r⦄, i ≠ j → v i < v j → F v ≤ F (balancingStep v i j) := Iff.rfl

/-- `F` is *balancing-monotone* if it is balancing-monotone on every fixed-sum slice `S : ℕ`. -/
def IsBalancingMonotone (F : (Fin r → ℕ) → α) : Prop := ∀ S : ℕ, IsBalancingMonotoneOn S F

/-- Definitional equality for `IsBalancingMonotone`. -/
lemma isBalancingMonotone_def (F : (Fin r → ℕ) → α) :
    IsBalancingMonotone F = (∀ S : ℕ, IsBalancingMonotoneOn S F) := rfl

@[simp, grind =]
lemma isBalancingMonotone_iff {F : (Fin r → ℕ) → α} :
    IsBalancingMonotone F ↔ ∀ S : ℕ, IsBalancingMonotoneOn S F := Iff.rfl

/-- Unsliced characterization of `IsBalancingMonotone`. -/
lemma isBalancingMonotone_iff_forall {F : (Fin r → ℕ) → α} :
    IsBalancingMonotone F ↔
      ∀ ⦃v : Fin r → ℕ⦄ ⦃i j : Fin r⦄, i ≠ j → v i < v j → F v ≤ F (balancingStep v i j) :=
  ⟨fun h v _ _ hij hlt ↦ h (∑ k, v k) rfl hij hlt, fun h _ _ _ _ _ hij hlt ↦ h hij hlt⟩

/-- Under permutation invariance, `IsBalancingMonotoneOn S F` reduces to gaps `v i + 2 ≤ v j`. -/
theorem isBalancingMonotoneOn_iff_gap_two {S : ℕ} {F : (Fin r → ℕ) → α}
    (hperm : IsPermInvariant F) :
    IsBalancingMonotoneOn S F ↔ ∀ ⦃v : Fin r → ℕ⦄, ∑ k : Fin r, v k = S →
      ∀ ⦃i j : Fin r⦄, i ≠ j → v i + 2 ≤ v j → F v ≤ F (balancingStep v i j) := by
  refine ⟨fun h v hv i j hij hgap ↦ h hv hij (by omega), fun h v hv i j hij hlt ↦ ?_⟩
  by_cases hgap : v i + 2 ≤ v j
  · exact h hv hij hgap
  · rw [balancingStep_eq_comp_swap_of_eq_add_one hij (by omega)]
    exact hperm.le_comp v (Equiv.swap i j)

/-- Under permutation invariance, `IsBalancingMonotone F` reduces to gaps `v i + 2 ≤ v j`. -/
theorem isBalancingMonotone_iff_gap_two {F : (Fin r → ℕ) → α} (hperm : IsPermInvariant F) :
    IsBalancingMonotone F ↔
      ∀ ⦃v : Fin r → ℕ⦄ ⦃i j : Fin r⦄, i ≠ j → v i + 2 ≤ v j → F v ≤ F (balancingStep v i j) :=
  ⟨fun h v _ _ hij hgap ↦ (isBalancingMonotoneOn_iff_gap_two hperm).mp (h (∑ k, v k)) rfl hij hgap,
    fun h _ ↦ (isBalancingMonotoneOn_iff_gap_two hperm).mpr fun _ _ _ _ hij hgap ↦ h hij hgap⟩

/-- Every balancing-monotone function on the slice of sum `S` admits a balanced upper bound. -/
theorem exists_isBalancedFin_le {S : ℕ} {F : (Fin r → ℕ) → α}
    (hbal : IsBalancingMonotoneOn S F) {v : Fin r → ℕ} (hv : ∑ k : Fin r, v k = S) :
    ∃ b : Fin r → ℕ, ∑ k : Fin r, b k = S ∧ IsBalancedFin b ∧ F v ≤ F b := by
  have hmain : ∀ M : ℕ, ∀ u : Fin r → ℕ, ∑ k : Fin r, (u k) ^ 2 = M → ∑ k : Fin r, u k = S →
      ∃ b : Fin r → ℕ, ∑ k : Fin r, b k = S ∧ IsBalancedFin b ∧ F u ≤ F b := by
    intro M; induction M using Nat.strong_induction_on with
    | ind M ih =>
      intro u huSq huSum
      by_cases hbu : IsBalancedFin u
      · exact ⟨u, huSum, hbu, le_rfl⟩
      · simp only [isBalancedFin_iff] at hbu; push Not at hbu
        obtain ⟨j, i, hlt⟩ := hbu
        have hij : i ≠ j := fun heq ↦ by subst heq; omega
        set w := balancingStep u i j
        have hwSum : ∑ k : Fin r, w k = S := (sum_balancingStep_of_lt (by omega)).trans huSum
        have hwSq : ∑ k : Fin r, (w k) ^ 2 < M := huSq ▸ sum_sq_balancingStep_lt hij (by omega)
        obtain ⟨b, hbSum, hbBal, hwb⟩ := ih _ hwSq w rfl hwSum
        exact ⟨b, hbSum, hbBal, le_trans (hbal huSum hij (by omega)) hwb⟩
  exact hmain _ v rfl hv

/-- **Global Balanced Maximum Theorem**: if `F` is permutation-invariant and balancing-monotone on
the slice of sum `S`, then `F` attains a global maximum on every balanced tuple of sum `S`. -/
theorem le_of_isBalancedFin {S : ℕ} {F : (Fin r → ℕ) → α}
    (hperm : IsPermInvariant F) (hbal : IsBalancingMonotoneOn S F)
    {v b : Fin r → ℕ} (hv : ∑ k : Fin r, v k = S) (hb : ∑ k : Fin r, b k = S)
    (hbb : IsBalancedFin b) : F v ≤ F b := by
  obtain ⟨b', hb'Sum, hb'Bal, hvb'⟩ := exists_isBalancedFin_le hbal hv
  obtain ⟨σ, rfl⟩ := exists_perm_of_isBalancedFin_of_sum_eq hb'Bal hbb (hb'Sum.trans hb.symm)
  exact le_trans hvb' (hperm.comp_le b σ)

/-- Specialization of `le_of_isBalancedFin` to `balancedFinTuple r S` (`0 < r`). -/
theorem le_balancedFinTuple {S : ℕ} {F : (Fin r → ℕ) → α} (hr : 0 < r)
    (hperm : IsPermInvariant F) (hbal : IsBalancingMonotoneOn S F)
    {v : Fin r → ℕ} (hv : ∑ k : Fin r, v k = S) : F v ≤ F (balancedFinTuple r S) :=
  le_of_isBalancedFin hperm hbal hv (sum_balancedFinTuple hr S) (isBalancedFin_balancedFinTuple r S)

/-- Every balancing-monotone function on the slice of sum `S` admits a concentrated lower bound. -/
theorem exists_isConcentratedFin_le {S : ℕ} {F : (Fin r → ℕ) → α}
    (hbal : IsBalancingMonotoneOn S F) {v : Fin r → ℕ} (hv : ∑ k : Fin r, v k = S) :
    ∃ c : Fin r → ℕ, ∑ k : Fin r, c k = S ∧ IsConcentratedFin c ∧ F c ≤ F v := by
  have hmain : ∀ D : ℕ, ∀ u : Fin r → ℕ, S ^ 2 - ∑ k : Fin r, (u k) ^ 2 = D →
      ∑ k : Fin r, u k = S →
      ∃ c : Fin r → ℕ, ∑ k : Fin r, c k = S ∧ IsConcentratedFin c ∧ F c ≤ F u := by
    intro D; induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro u huDiff huSum
      by_cases hcu : IsConcentratedFin u
      · exact ⟨u, huSum, hcu, le_rfl⟩
      · simp only [isConcentratedFin_iff] at hcu; push Not at hcu
        obtain ⟨a, b, hab, ha0, hb0⟩ := hcu
        obtain ⟨i, j, hij, hi0, hij_le⟩ : ∃ i j : Fin r, i ≠ j ∧ 1 ≤ u i ∧ u i ≤ u j :=
          (le_total (u a) (u b)).elim (fun h ↦ ⟨a, b, hab, Nat.pos_of_ne_zero ha0, h⟩)
            fun h ↦ ⟨b, a, hab.symm, Nat.pos_of_ne_zero hb0, h⟩
        set w := balancingStep u j i
        have hwSum : ∑ k : Fin r, w k = S := (sum_balancingStep hi0).trans huSum
        have hstep : balancingStep w i j = u := balancingStep_balancingStep_symm hij.symm hi0
        have hwi : w i = u i - 1 := balancingStep_apply_right hij.symm
        have hwj : w j = u j + 1 := balancingStep_apply_left hij.symm
        have hwgap : w i + 2 ≤ w j := by omega
        have huSq_lt : ∑ k : Fin r, (u k) ^ 2 < ∑ k : Fin r, (w k) ^ 2 := by
          simpa only [hstep] using sum_sq_balancingStep_lt hij hwgap
        have hwSq_le : ∑ k : Fin r, (w k) ^ 2 ≤ S ^ 2 := by
          simpa only [hwSum] using sum_sq_le_sq_sum w
        obtain ⟨c, hcSum, hcConc, hcw⟩ :=
          ih _ (show S ^ 2 - ∑ k, (w k) ^ 2 < D by omega) w rfl hwSum
        exact ⟨c, hcSum, hcConc,
          le_trans hcw (by simpa only [hstep] using hbal hwSum hij (by omega))⟩
  exact hmain _ v rfl hv

/-- **Global Concentrated Minimum Theorem**: if `F` is permutation-invariant and balancing-monotone
on the slice of sum `S`, then `F` attains a global minimum on every concentrated tuple of sum
`S`. -/
theorem le_of_isConcentratedFin {S : ℕ} {F : (Fin r → ℕ) → α}
    (hperm : IsPermInvariant F) (hbal : IsBalancingMonotoneOn S F)
    {v c : Fin r → ℕ} (hv : ∑ k : Fin r, v k = S) (hc : ∑ k : Fin r, c k = S)
    (hcc : IsConcentratedFin c) : F c ≤ F v := by
  obtain ⟨c', hc'Sum, hc'Conc, hc'v⟩ := exists_isConcentratedFin_le hbal hv
  obtain ⟨σ, rfl⟩ := exists_perm_of_isConcentratedFin_of_sum_eq hcc hc'Conc (hc.trans hc'Sum.symm)
  exact le_trans (hperm.comp_le c' σ) hc'v

/-- Specialization of `le_of_isConcentratedFin` to `concentratedFinTuple r S` (`0 < r`). -/
theorem concentratedFinTuple_le {S : ℕ} {F : (Fin r → ℕ) → α} (hr : 0 < r)
    (hperm : IsPermInvariant F) (hbal : IsBalancingMonotoneOn S F)
    {v : Fin r → ℕ} (hv : ∑ k : Fin r, v k = S) : F (concentratedFinTuple r S) ≤ F v :=
  le_of_isConcentratedFin hperm hbal hv (sum_concentratedFinTuple hr S)
    (isConcentratedFin_concentratedFinTuple r S)

/-- In a `PartialOrder`, a permutation-invariant function is constant on balanced tuples of fixed
sum. -/
theorem eq_of_isBalancedFin_of_sum_eq {β : Type*} [PartialOrder β] {F : (Fin r → ℕ) → β}
    (hperm : IsPermInvariant F) {u v : Fin r → ℕ}
    (hu : IsBalancedFin u) (hv : IsBalancedFin v) (hsum : ∑ i : Fin r, u i = ∑ i : Fin r, v i) :
    F u = F v := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_isBalancedFin_of_sum_eq hu hv hsum; exact hperm.comp_eq v σ

/-- In a `PartialOrder`, a permutation-invariant function is constant on concentrated tuples of
fixed sum. -/
theorem eq_of_isConcentratedFin_of_sum_eq {β : Type*} [PartialOrder β] {F : (Fin r → ℕ) → β}
    (hperm : IsPermInvariant F) {u v : Fin r → ℕ}
    (hu : IsConcentratedFin u) (hv : IsConcentratedFin v)
    (hsum : ∑ i : Fin r, u i = ∑ i : Fin r, v i) : F u = F v := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_isConcentratedFin_of_sum_eq hu hv hsum; exact hperm.comp_eq v σ

end BalancingMonotonePreorder

section MultinomialAndSumSq

variable {r : ℕ}

/-- Multinomial coefficients on `Finset.univ` are invariant under coordinate permutations. -/
theorem multinomial_comp_perm (v : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    Nat.multinomial Finset.univ (v ∘ σ) = Nat.multinomial Finset.univ v := by
  unfold Nat.multinomial; congr 1
  · exact congrArg Nat.factorial (Equiv.sum_comp σ v)
  · exact Equiv.prod_comp σ (fun k ↦ (v k)!)

/-- `fun v : Fin r → ℕ ↦ Nat.multinomial Finset.univ v` is permutation-invariant. -/
theorem isPermInvariant_multinomial (r : ℕ) :
    IsPermInvariant (fun v : Fin r → ℕ ↦ Nat.multinomial Finset.univ v) :=
  isPermInvariant_of_eq multinomial_comp_perm

private lemma prod_factorial_balancingStep {v : Fin r → ℕ} {i j : Fin r}
    (hij : i ≠ j) (hlt : v i < v j) :
    v j * (∏ k : Fin r, (balancingStep v i j k)!) = (v i + 1) * (∏ k : Fin r, (v k)!) := by
  rw [prod_univ_eq_mul_mul_erase hij (fun k ↦ (balancingStep v i j k)!),
    prod_univ_eq_mul_mul_erase hij (fun k ↦ (v k)!),
    balancingStep_apply_left hij, balancingStep_apply_right hij,
    Finset.prod_congr rfl fun _ hk ↦ by rw [balancingStep_apply_of_ne
      (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1]]
  obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (show v j ≠ 0 by omega)
  rw [show v j - 1 = q by omega, hq, Nat.factorial_succ, Nat.factorial_succ, Nat.succ_eq_add_one]
  ring

/-- Exact multiplicative transfer identity for multinomial coefficients under a Robin-Hood
balancing move: `(v i + 1) * multinomial (balancingStep v i j) = v j * multinomial v`. -/
theorem mul_multinomial_balancingStep {v : Fin r → ℕ} {i j : Fin r}
    (hij : i ≠ j) (hlt : v i < v j) :
    (v i + 1) * Nat.multinomial Finset.univ (balancingStep v i j) =
      v j * Nat.multinomial Finset.univ v := by
  have hpos : 0 < ∏ k : Fin r, (balancingStep v i j k)! :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_left hpos ?_
  calc (∏ k : Fin r, (balancingStep v i j k)!) *
        ((v i + 1) * Nat.multinomial Finset.univ (balancingStep v i j))
      = (v i + 1) * ((∏ k : Fin r, (balancingStep v i j k)!) *
          Nat.multinomial Finset.univ (balancingStep v i j)) := by ring
    _ = (v i + 1) * (∑ k : Fin r, v k)! := by
      rw [Nat.multinomial_spec, sum_balancingStep_of_lt hlt]
    _ = ((v i + 1) * (∏ k : Fin r, (v k)!)) * Nat.multinomial Finset.univ v := by
      rw [← Nat.multinomial_spec (Finset.univ : Finset (Fin r)) v]; ring
    _ = (∏ k : Fin r, (balancingStep v i j k)!) * (v j * Nat.multinomial Finset.univ v) := by
      rw [← prod_factorial_balancingStep hij hlt]; ring

/-- A balancing move with `v i + 2 ≤ v j` strictly increases `Nat.multinomial Finset.univ`. -/
theorem multinomial_lt_balancingStep {v : Fin r → ℕ} {i j : Fin r}
    (hij : i ≠ j) (hgap : v i + 2 ≤ v j) :
    Nat.multinomial Finset.univ v < Nat.multinomial Finset.univ (balancingStep v i j) := by
  refine Nat.lt_of_mul_lt_mul_left (a := v i + 1) ?_
  rw [mul_multinomial_balancingStep hij (by omega)]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.multinomial_pos _ _)

/-- `fun v : Fin r → ℕ ↦ Nat.multinomial Finset.univ v` is balancing-monotone on every slice. -/
theorem isBalancingMonotone_multinomial (r : ℕ) :
    IsBalancingMonotone (fun v : Fin r → ℕ ↦ Nat.multinomial Finset.univ v) := by
  rw [isBalancingMonotone_iff_forall]; intro v i j hij hlt
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos (v i))
  rw [mul_multinomial_balancingStep hij hlt]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)

/-- Balanced tuples maximize the multinomial coefficient on every fixed-sum slice. -/
theorem multinomial_le_of_isBalancedFin {S : ℕ} {v b : Fin r → ℕ}
    (hv : ∑ k : Fin r, v k = S) (hb : ∑ k : Fin r, b k = S) (hbb : IsBalancedFin b) :
    Nat.multinomial Finset.univ v ≤ Nat.multinomial Finset.univ b :=
  le_of_isBalancedFin (isPermInvariant_multinomial r) (isBalancingMonotone_multinomial r S)
    hv hb hbb

/-- Specialization of `multinomial_le_of_isBalancedFin` to `balancedFinTuple r S` (`0 < r`). -/
theorem multinomial_le_balancedFinTuple {S : ℕ} (hr : 0 < r) {v : Fin r → ℕ}
    (hv : ∑ k : Fin r, v k = S) :
    Nat.multinomial Finset.univ v ≤ Nat.multinomial Finset.univ (balancedFinTuple r S) :=
  le_balancedFinTuple hr (isPermInvariant_multinomial r) (isBalancingMonotone_multinomial r S) hv

/-- Every concentrated tuple on `Fin r` has multinomial coefficient `1`. -/
theorem multinomial_eq_one_of_isConcentratedFin {c : Fin r → ℕ} (hc : IsConcentratedFin c) :
    Nat.multinomial Finset.univ c = 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [Finset.univ_eq_empty, Nat.multinomial_empty]
  · obtain ⟨i₀, hcEq⟩ := (isConcentratedFin_iff_exists_single hr).mp hc
    rw [hcEq]; exact Nat.multinomial_single Finset.univ i₀ _

/-- Concentrated tuples attain the global minimum `1` of the multinomial coefficient on fixed-sum
slices. -/
theorem one_le_multinomial_of_sum_eq {S : ℕ} {v c : Fin r → ℕ}
    (hv : ∑ k : Fin r, v k = S) (hc : ∑ k : Fin r, c k = S) (hcc : IsConcentratedFin c) :
    1 ≤ Nat.multinomial Finset.univ v := by
  simpa only [multinomial_eq_one_of_isConcentratedFin hcc] using
    le_of_isConcentratedFin (isPermInvariant_multinomial r) (isBalancingMonotone_multinomial r S)
      hv hc hcc

/-- The sum-of-squares functional `fun v : Fin r → ℕ ↦ ∑ i, (v i) ^ 2` is permutation-invariant. -/
theorem isPermInvariant_sum_sq (r : ℕ) :
    IsPermInvariant (fun v : Fin r → ℕ ↦ ∑ i : Fin r, (v i) ^ 2) :=
  isPermInvariant_of_eq fun v σ ↦ Equiv.sum_comp σ (fun i ↦ (v i) ^ 2)

/-- Viewed in `ℕᵒᵈ`, the sum of squares is balancing-monotone. -/
theorem isBalancingMonotone_toDual_sum_sq (r : ℕ) :
    IsBalancingMonotone (fun v : Fin r → ℕ ↦ OrderDual.toDual (∑ i : Fin r, (v i) ^ 2)) := by
  rw [isBalancingMonotone_iff_forall]; intro v i j hij hlt
  change ∑ k : Fin r, (balancingStep v i j k) ^ 2 ≤ ∑ k : Fin r, (v k) ^ 2
  have hid := sum_sq_balancingStep_add hij hlt; omega

/-- Balanced tuples minimize `∑ k, (v k) ^ 2` on every fixed-sum slice. -/
theorem sum_sq_le_of_isBalancedFin {S : ℕ} {v b : Fin r → ℕ}
    (hv : ∑ k : Fin r, v k = S) (hb : ∑ k : Fin r, b k = S) (hbb : IsBalancedFin b) :
    ∑ k : Fin r, (b k) ^ 2 ≤ ∑ k : Fin r, (v k) ^ 2 := by
  have hperm : IsPermInvariant (fun u : Fin r → ℕ ↦ OrderDual.toDual (∑ i : Fin r, (u i) ^ 2)) :=
    isPermInvariant_of_eq fun u σ ↦ congrArg OrderDual.toDual
      (Equiv.sum_comp σ (fun i ↦ (u i) ^ 2))
  exact le_of_isBalancedFin hperm (isBalancingMonotone_toDual_sum_sq r S) hv hb hbb

/-- Concentrated tuples maximize `∑ k, (v k) ^ 2` on every fixed-sum slice. -/
theorem sum_sq_le_of_isConcentratedFin {S : ℕ} {v c : Fin r → ℕ}
    (hv : ∑ k : Fin r, v k = S) (hc : ∑ k : Fin r, c k = S) (hcc : IsConcentratedFin c) :
    ∑ k : Fin r, (v k) ^ 2 ≤ ∑ k : Fin r, (c k) ^ 2 := by
  have hperm : IsPermInvariant (fun u : Fin r → ℕ ↦ OrderDual.toDual (∑ i : Fin r, (u i) ^ 2)) :=
    isPermInvariant_of_eq fun u σ ↦ congrArg OrderDual.toDual
      (Equiv.sum_comp σ (fun i ↦ (u i) ^ 2))
  exact le_of_isConcentratedFin hperm (isBalancingMonotone_toDual_sum_sq r S) hv hc hcc

/-- Negative witness: for `2 ≤ r` and `2 ≤ S`, `∑ i, (v i) ^ 2` fails `IsBalancingMonotoneOn S`. -/
theorem not_isBalancingMonotoneOn_sum_sq {r S : ℕ} (hr : 2 ≤ r) (hS : 2 ≤ S) :
    ¬ IsBalancingMonotoneOn S (fun v : Fin r → ℕ ↦ ∑ i : Fin r, (v i) ^ 2) := by
  intro hbal; set v := concentratedFinTuple r S
  let i : Fin r := ⟨1, hr⟩; let j : Fin r := ⟨0, by omega⟩
  have hij : i ≠ j := fun h ↦ Nat.one_ne_zero (congrArg Fin.val h)
  have hvi : v i = 0 := by simp only [v, concentratedFinTuple_apply, i, one_ne_zero, ↓reduceIte]
  have hvj : v j = S := by simp only [v, concentratedFinTuple_apply, j, ↓reduceIte]
  have hlt_ij : v i < v j := by omega
  have hgap_ij : v i + 2 ≤ v j := by omega
  have hle : ∑ k : Fin r, (v k) ^ 2 ≤ ∑ k : Fin r, (balancingStep v i j k) ^ 2 :=
    hbal (sum_concentratedFinTuple (by omega) S) hij hlt_ij
  exact lt_irrefl _ (lt_of_le_of_lt hle (sum_sq_balancingStep_lt hij hgap_ij))

/-- Negative witness: for `2 ≤ r`, `∑ i, (v i) ^ 2` is not balancing-monotone. -/
theorem not_isBalancingMonotone_sum_sq {r : ℕ} (hr : 2 ≤ r) :
    ¬ IsBalancingMonotone (fun v : Fin r → ℕ ↦ ∑ i : Fin r, (v i) ^ 2) :=
  fun h ↦ not_isBalancingMonotoneOn_sum_sq hr (le_refl 2) (h 2)

end MultinomialAndSumSq

section ConcreteWitnesses

/-- Multinomial coefficient of `![4, 4, 0]` (`r = 3`, `S = 8`, support size `2`) is `70`. -/
theorem multinomial_440 : Nat.multinomial Finset.univ (![4, 4, 0] : Fin 3 → ℕ) = 70 := by
  rw [Nat.multinomial_univ_three]; decide

/-- Multinomial coefficient of `![6, 1, 1]` (`r = 3`, `S = 8`, support size `3`) is `56`. -/
theorem multinomial_611 : Nat.multinomial Finset.univ (![6, 1, 1] : Fin 3 → ℕ) = 56 := by
  rw [Nat.multinomial_univ_three]; decide

/-- Multinomial coefficient of `![4, 2, 2]` (`r = 3`, `S = 8`, support size `3`) is `420`. -/
theorem multinomial_422 : Nat.multinomial Finset.univ (![4, 2, 2] : Fin 3 → ℕ) = 420 := by
  rw [Nat.multinomial_univ_three]; decide

/-- Multinomial coefficient of the balanced tuple `![3, 3, 2]` (`r = 3`, `S = 8`) is `560`. -/
theorem multinomial_332 : Nat.multinomial Finset.univ (![3, 3, 2] : Fin 3 → ℕ) = 560 := by
  rw [Nat.multinomial_univ_three]; decide

/-- Concrete non-monotonicity witness under support size / length-first partition order (`r = 3`,
`S = 8`): `![4, 4, 0]` (2 nonzero parts, multinomial `70`) sits strictly between the 3-part tuples
`![6, 1, 1]` (`56`) and `![4, 2, 2]` (`420`). -/
theorem exists_multinomial_nonmonotone_support_card :
    ∃ (u v w : Fin 3 → ℕ),
      ∑ i, u i = 8 ∧ ∑ i, v i = 8 ∧ ∑ i, w i = 8 ∧
      (Finset.univ.filter fun i ↦ u i ≠ 0).card = 2 ∧
      (Finset.univ.filter fun i ↦ v i ≠ 0).card = 3 ∧
      (Finset.univ.filter fun i ↦ w i ≠ 0).card = 3 ∧
      Nat.multinomial Finset.univ v < Nat.multinomial Finset.univ u ∧
      Nat.multinomial Finset.univ u < Nat.multinomial Finset.univ w :=
  ⟨![4, 4, 0], ![6, 1, 1], ![4, 2, 2], by decide, by decide, by decide, by decide, by decide,
    by decide, by rw [multinomial_611, multinomial_440]; omega,
    by rw [multinomial_440, multinomial_422]; omega⟩

/-- Positive `[Nontrivial]` witness for `IsBalancedFin`. -/
theorem exists_nontrivial_isBalancedFin :
    ∃ (r : ℕ) (v : Fin r → ℕ), Nontrivial (Fin r) ∧ IsBalancedFin v :=
  ⟨3, balancedFinTuple 3 8, inferInstance, isBalancedFin_balancedFinTuple 3 8⟩

/-- Negative `[Nontrivial]` witness for `IsBalancedFin`. -/
theorem exists_nontrivial_not_isBalancedFin :
    ∃ (r : ℕ) (v : Fin r → ℕ), Nontrivial (Fin r) ∧ ¬ IsBalancedFin v :=
  ⟨3, ![4, 4, 0], inferInstance, by rw [isBalancedFin_iff]; decide⟩

/-- Positive `[Nontrivial]` witness for `IsConcentratedFin`. -/
theorem exists_nontrivial_isConcentratedFin :
    ∃ (r : ℕ) (v : Fin r → ℕ), Nontrivial (Fin r) ∧ IsConcentratedFin v :=
  ⟨3, concentratedFinTuple 3 8, inferInstance, isConcentratedFin_concentratedFinTuple 3 8⟩

/-- Negative `[Nontrivial]` witness for `IsConcentratedFin`. -/
theorem exists_nontrivial_not_isConcentratedFin :
    ∃ (r : ℕ) (v : Fin r → ℕ), Nontrivial (Fin r) ∧ ¬ IsConcentratedFin v :=
  ⟨3, ![4, 4, 0], inferInstance, by rw [isConcentratedFin_iff]; decide⟩

/-- Positive `[Nontrivial]` witness for `IsPermInvariant`. -/
theorem exists_nontrivial_isPermInvariant :
    ∃ (r : ℕ) (F : (Fin r → ℕ) → ℕ), Nontrivial (Fin r) ∧ IsPermInvariant F :=
  ⟨3, fun v ↦ Nat.multinomial Finset.univ v, inferInstance, isPermInvariant_multinomial 3⟩

/-- Negative `[Nontrivial]` witness for `IsPermInvariant`. -/
theorem exists_nontrivial_not_isPermInvariant :
    ∃ (r : ℕ) (F : (Fin r → ℕ) → ℕ), Nontrivial (Fin r) ∧ ¬ IsPermInvariant F := by
  refine ⟨3, fun v ↦ v 0, inferInstance, fun h ↦ ?_⟩
  have hle : ((![0, 1, 0] : Fin 3 → ℕ) ∘ Equiv.swap 0 1) 0 ≤ (![0, 1, 0] : Fin 3 → ℕ) 0 :=
    h (![0, 1, 0] : Fin 3 → ℕ) (Equiv.swap 0 1)
  have h0 : (![0, 1, 0] : Fin 3 → ℕ) 0 = 0 := rfl
  have h1 : ((![0, 1, 0] : Fin 3 → ℕ) ∘ Equiv.swap 0 1) 0 = 1 := by
    simp only [Function.comp_apply, Equiv.swap_apply_left]; rfl
  omega

/-- Positive `[Nontrivial]` witness for `IsBalancingMonotoneOn`. -/
theorem exists_nontrivial_isBalancingMonotoneOn :
    ∃ (r S : ℕ) (F : (Fin r → ℕ) → ℕ), Nontrivial (Fin r) ∧ IsBalancingMonotoneOn S F :=
  ⟨3, 8, fun v ↦ Nat.multinomial Finset.univ v, inferInstance, isBalancingMonotone_multinomial 3 8⟩

/-- Negative `[Nontrivial]` witness for `IsBalancingMonotoneOn`. -/
theorem exists_nontrivial_not_isBalancingMonotoneOn :
    ∃ (r S : ℕ) (F : (Fin r → ℕ) → ℕ), Nontrivial (Fin r) ∧ ¬ IsBalancingMonotoneOn S F :=
  ⟨3, 8, fun v ↦ ∑ i, (v i) ^ 2, inferInstance,
    not_isBalancingMonotoneOn_sum_sq (by decide) (by decide)⟩

/-- Positive `[Nontrivial]` witness for `IsBalancingMonotone`. -/
theorem exists_nontrivial_isBalancingMonotone :
    ∃ (r : ℕ) (F : (Fin r → ℕ) → ℕ), Nontrivial (Fin r) ∧ IsBalancingMonotone F :=
  ⟨3, fun v ↦ Nat.multinomial Finset.univ v, inferInstance, isBalancingMonotone_multinomial 3⟩

/-- Negative `[Nontrivial]` witness for `IsBalancingMonotone`. -/
theorem exists_nontrivial_not_isBalancingMonotone :
    ∃ (r : ℕ) (F : (Fin r → ℕ) → ℕ), Nontrivial (Fin r) ∧ ¬ IsBalancingMonotone F :=
  ⟨3, fun v ↦ ∑ i, (v i) ^ 2, inferInstance, not_isBalancingMonotone_sum_sq (by decide)⟩

end ConcreteWitnesses
