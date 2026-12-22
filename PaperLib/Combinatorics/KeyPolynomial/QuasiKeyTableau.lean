module

public import PaperLib.Algebra.MvPolynomial.MultiplicityFree
public import PaperLib.Combinatorics.KeyPolynomial.Basic

/-!
# Quasi-Key Tableaux and Quasi-Key Polynomials

This module develops Assaf--Searles quasi-key tableaux on skyline diagrams of weak compositions
`α : Fin n → ℕ` and the associated quasi-key polynomials `quasiKeyPolynomial R α` in
`MvPolynomial (Fin n) R`.

A skyline filling of shape `α` assigns to each $0$-indexed row `r : Fin n` and column
`c : Fin (α r)` an entry in `Fin n`. Quasi-key tableaux are skyline fillings satisfying the four
Assaf--Searles axioms `(QK1)`--`(QK4)`. Every shape `α` admits a canonical super quasi-key tableau
placing `r` in every cell of row `r`, whose weight is `α` and whose weight is uniquely realized
among all row-bounded fillings.

## Main declarations

- `KeyPolynomial.SkylineFilling`, `KeyPolynomial.fillingWeight`, `KeyPolynomial.superFilling`:
  skyline fillings of shape `α`, entry-count weights, and the canonical super filling.
- `KeyPolynomial.sum_Iic_fillingWeight`, `KeyPolynomial.sum_fillingWeight`,
  `KeyPolynomial.fillingWeight_superFilling`,
  `KeyPolynomial.compDominates_fillingWeight_of_entry_le_row`,
  `KeyPolynomial.eq_superFilling_iff_fillingWeight_eq_of_entry_le_row`: prefix sums, total box
  count, weight of the super filling, dominance lower bound for row-bounded fillings, and
  uniqueness of the weight `α`.
- `KeyPolynomial.IsQuasiKeyTableau`, `KeyPolynomial.isQuasiKeyTableau_iff`,
  `KeyPolynomial.QuasiKeyTableau`, `KeyPolynomial.quasiKeyTableaux`,
  `KeyPolynomial.superQuasiKeyTableau`: the four quasi-key tableau axioms `(QK1)`--`(QK4)`,
  decidability, finite set of quasi-key tableaux, and the super quasi-key tableau.
- `KeyPolynomial.IsQuasiKeyTableau.firstCol_eq_row_of_pos`,
  `KeyPolynomial.IsQuasiKeyTableau.eq_row_of_forall_le_lt`,
  `KeyPolynomial.IsQuasiKeyTableau.eq_row_of_southwest_rect`,
  `KeyPolynomial.IsQuasiKeyTableau.eq_superFilling_of_antitone`,
  `KeyPolynomial.quasiKeyTableaux_of_antitone`: column, southwest-rectangle, and antitone rigidity
  theorems for quasi-key tableaux.
- `KeyPolynomial.quasiKeyPolynomial`, `KeyPolynomial.quasiKeyPolynomial_of_antitone`,
  `KeyPolynomial.quasiKeyPolynomial_zero`,
  `KeyPolynomial.isMultiplicityFree_quasiKeyPolynomial_of_antitone`,
  `KeyPolynomial.map_quasiKeyPolynomial`, `KeyPolynomial.coeff_quasiKeyPolynomial_eq_card`,
  `KeyPolynomial.coeff_quasiKeyPolynomial_self`,
  `KeyPolynomial.compDominates_of_mem_support_quasiKeyPolynomial`,
  `KeyPolynomial.sum_eq_of_mem_support_quasiKeyPolynomial`,
  `KeyPolynomial.isMultiplicityFree_quasiKeyPolynomial_of_injOn`,
  `KeyPolynomial.isMultiplicityFree_quasiKeyPolynomial_iff`: quasi-key polynomials, coefficients,
  dominance and degree of support exponents, and multiplicity-freeness criteria.
-/

@[expose] public section

namespace KeyPolynomial

/-! ### Skyline Fillings, Weights, and the Super Filling -/

section SkylineFillings

variable {n : ℕ}

/-- A filling of the skyline diagram
$D(\alpha) = \{(r, c) : r \in \mathrm{Fin}\,n,\; c < \alpha_r\}$ with entries in
$\mathrm{Fin}\,n$. -/
abbrev SkylineFilling (α : Fin n → ℕ) :=
  ∀ r : Fin n, Fin (α r) → Fin n

/-- The weight weak composition of a skyline filling `T`, whose `v`-th entry counts how many cells
of $D(\alpha)$ are filled with `v`. -/
def fillingWeight {α : Fin n → ℕ} (T : SkylineFilling α) : Fin n → ℕ :=
  fun v ↦ ∑ r : Fin n, (Finset.univ.filter fun c : Fin (α r) ↦ T r c = v).card

/-- Defining equation for `fillingWeight`. -/
theorem fillingWeight_def {α : Fin n → ℕ} (T : SkylineFilling α) :
    fillingWeight T =
      fun v ↦ ∑ r : Fin n, (Finset.univ.filter fun c : Fin (α r) ↦ T r c = v).card :=
  rfl

@[simp, grind =]
lemma fillingWeight_apply {α : Fin n → ℕ} (T : SkylineFilling α) (v : Fin n) :
    fillingWeight T v = ∑ r : Fin n, (Finset.univ.filter fun c : Fin (α r) ↦ T r c = v).card :=
  rfl

/-- Express the `v`-th weight entry of `T` as the number of skyline cells `(r, c)` with entry
`v`. -/
theorem fillingWeight_eq_card_sigma {α : Fin n → ℕ} (T : SkylineFilling α) (v : Fin n) :
    fillingWeight T v =
      (Finset.univ.filter fun p : (r : Fin n) × Fin (α r) ↦ T p.1 p.2 = v).card := by
  rw [fillingWeight_apply]
  have hsigma :
      (Finset.univ.filter fun p : (r : Fin n) × Fin (α r) ↦ T p.1 p.2 = v) =
        Finset.univ.sigma fun r : Fin n ↦ Finset.univ.filter fun c : Fin (α r) ↦ T r c = v := by
    ext ⟨r, c⟩; simp
  rw [hsigma, Finset.card_sigma]

/-- Prefix sums of `fillingWeight T` count cells of $D(\alpha)$ whose entry is at most `b`. -/
theorem sum_Iic_fillingWeight {α : Fin n → ℕ} (T : SkylineFilling α) (b : Fin n) :
    ∑ v ∈ Finset.Iic b, fillingWeight T v =
      ∑ r : Fin n, (Finset.univ.filter fun c : Fin (α r) ↦ T r c ≤ b).card := by
  simp only [fillingWeight_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun c : Fin (α r) ↦ T r c) (s := Finset.univ.filter fun c : Fin (α r) ↦ T r c ≤ b)
    (t := Finset.Iic b) (fun c hc ↦ Finset.mem_Iic.mpr (Finset.mem_filter.mp hc).2)
  rw [hfib]
  refine Finset.sum_congr rfl fun v hv ↦ congrArg Finset.card ?_
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨h.symm ▸ Finset.mem_Iic.mp hv, h⟩, And.right⟩

/-- The entries of `fillingWeight T` sum to the total number of cells `∑ r, α r`. -/
theorem sum_fillingWeight {α : Fin n → ℕ} (T : SkylineFilling α) :
    ∑ v : Fin n, fillingWeight T v = ∑ r : Fin n, α r := by
  simp only [fillingWeight_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun c : Fin (α r) ↦ T r c)
    (s := (Finset.univ : Finset (Fin (α r)))) (t := (Finset.univ : Finset (Fin n)))
    (fun _ _ ↦ Finset.mem_univ _)
  simpa using hfib.symm

/-- Every skyline filling whose entries in each row `r` are at most `r` has weight dominating the
shape `α`. -/
theorem compDominates_fillingWeight_of_entry_le_row {α : Fin n → ℕ} {T : SkylineFilling α}
    (h : ∀ (r : Fin n) (c : Fin (α r)), T r c ≤ r) :
    CompDominates (fillingWeight T) α := by
  rw [compDominates_def]
  intro k
  calc
    ∑ r ∈ Finset.Iic k, α r
        = ∑ r ∈ Finset.Iic k,
            ∑ v ∈ Finset.Iic k, (Finset.univ.filter fun c : Fin (α r) ↦ T r c = v).card := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hfib := Finset.card_eq_sum_card_fiberwise (f := fun c : Fin (α r) ↦ T r c)
            (s := (Finset.univ : Finset (Fin (α r)))) (t := Finset.Iic k)
            (fun c _ ↦ Finset.mem_Iic.mpr ((h r c).trans (Finset.mem_Iic.mp hr)))
          simpa using hfib
    _ ≤ ∑ r : Fin n,
          ∑ v ∈ Finset.Iic k, (Finset.univ.filter fun c : Fin (α r) ↦ T r c = v).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ v ∈ Finset.Iic k, fillingWeight T v := by
        rw [Finset.sum_comm]; rfl

/-- The super skyline filling of shape `α`, placing the row index `r` in every cell of row `r`. -/
def superFilling (α : Fin n → ℕ) : SkylineFilling α :=
  fun r _ ↦ r

/-- Defining equation for `superFilling`. -/
theorem superFilling_def (α : Fin n → ℕ) : superFilling α = fun r _ ↦ r := rfl

@[simp, grind =]
lemma superFilling_apply (α : Fin n → ℕ) (r : Fin n) (c : Fin (α r)) :
    superFilling α r c = r := rfl

/-- The weight of the super filling of shape `α` equals `α`. -/
@[simp]
theorem fillingWeight_superFilling (α : Fin n → ℕ) :
    fillingWeight (superFilling α) = α := by
  ext v
  simp only [fillingWeight_apply, superFilling_apply]
  rw [Finset.sum_eq_single v]
  · simp
  · intro r _ hrv; simp [hrv]
  · intro hv; exact absurd (Finset.mem_univ v) hv

/-- Among row-bounded skyline fillings (`T r c ≤ r`), the super filling is uniquely characterized
by having weight equal to `α`. -/
theorem eq_superFilling_iff_fillingWeight_eq_of_entry_le_row {α : Fin n → ℕ} {T : SkylineFilling α}
    (h : ∀ (r : Fin n) (c : Fin (α r)), T r c ≤ r) :
    T = superFilling α ↔ fillingWeight T = α := by
  refine ⟨fun hT ↦ hT ▸ fillingWeight_superFilling α, fun hw ↦ ?_⟩
  have hrow : ∀ m : ℕ, ∀ (r : Fin n), n - 1 - r.val = m → ∀ c : Fin (α r), T r c = r := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro r hr
      have habove : ∀ r' : Fin n, r < r' → ∀ c : Fin (α r'), T r' c = r' := by
        intro r' hrr' c
        exact ih (n - 1 - r'.val) (by omega) r' rfl c
      have hcard_eq : (Finset.univ.filter fun c : Fin (α r) ↦ T r c = r).card = α r := by
        have hwr : fillingWeight T r = α r := congrFun hw r
        rw [fillingWeight_apply] at hwr
        have hsum :
            ∑ r' : Fin n, (Finset.univ.filter fun c : Fin (α r') ↦ T r' c = r).card =
              (Finset.univ.filter fun c : Fin (α r) ↦ T r c = r).card := by
          refine Finset.sum_eq_single r ?_ (fun hr' ↦ absurd (Finset.mem_univ r) hr')
          intro r' _ hr'ne
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro c _
          rcases lt_or_gt_of_ne hr'ne with hlt | hgt
          · exact ne_of_lt (lt_of_le_of_lt (h r' c) hlt)
          · rw [habove r' hgt c]
            exact ne_of_gt hgt
        omega
      have hfilter_univ :
          (Finset.univ.filter fun c : Fin (α r) ↦ T r c = r) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using hcard_eq.ge)
      intro c
      have hc : c ∈ Finset.univ.filter fun c : Fin (α r) ↦ T r c = r := by
        rw [hfilter_univ]
        exact Finset.mem_univ c
      exact (Finset.mem_filter.mp hc).2
  funext r c
  exact hrow (n - 1 - r.val) r rfl c

end SkylineFillings

/-! ### Quasi-Key Tableaux `(QK1)`--`(QK4)` and Rigidity -/

section QuasiKeyTableaux

variable {n : ℕ}

/-- Assaf--Searles quasi-key tableau axioms `(QK1)`--`(QK4)` on a skyline filling `T` of shape `α`
with $0$-indexed rows `r : Fin n` (ordered bottom to top) and $0$-indexed columns `c < α r`
(ordered left to right). -/
structure IsQuasiKeyTableau (α : Fin n → ℕ) (T : SkylineFilling α) : Prop where
  /-- `(QK1)` part 1: entries weakly decrease left to right along each row. -/
  row_antitone : ∀ (r : Fin n) (c₁ c₂ : Fin (α r)), c₁ ≤ c₂ → T r c₂ ≤ T r c₁
  /-- `(QK1)` part 2: every entry in row `r` is at most `r`. -/
  entry_le_row : ∀ (r : Fin n) (c : Fin (α r)), T r c ≤ r
  /-- `(QK2)` part 1: entries in each column are pairwise distinct. -/
  col_injective : ∀ (c : ℕ) (r₁ r₂ : Fin n) (h₁ : c < α r₁) (h₂ : c < α r₂),
    T r₁ ⟨c, h₁⟩ = T r₂ ⟨c, h₂⟩ → r₁ = r₂
  /-- `(QK2)` part 2: entries in column `0` strictly increase upward with the row index. -/
  firstCol_strictMono : ∀ (r₁ r₂ : Fin n) (h₁ : 0 < α r₁) (h₂ : 0 < α r₂),
    r₁ < r₂ → T r₁ ⟨0, h₁⟩ < T r₂ ⟨0, h₂⟩
  /-- `(QK3)`: if `T r₂ c < T r₁ c` with `r₂` above `r₁` (`r₁ < r₂`), then cell `(r₁, c + 1)`
  belongs to $D(\alpha)$ and satisfies `T r₂ c < T r₁ (c + 1)`. -/
  qk3 : ∀ (c : ℕ) (r₁ r₂ : Fin n) (h₁ : c < α r₁) (h₂ : c < α r₂),
    r₁ < r₂ → T r₂ ⟨c, h₂⟩ < T r₁ ⟨c, h₁⟩ →
      ∃ h₁' : c + 1 < α r₁, T r₂ ⟨c, h₂⟩ < T r₁ ⟨c + 1, h₁'⟩
  /-- `(QK4)`: if `r < s`, `α r < α s`, and both `(r, c)` and `(s, c + 1)` belong to $D(\alpha)$,
  then `T r c < T s (c + 1)`. -/
  qk4 : ∀ (c : ℕ) (r s : Fin n) (hr : c < α r) (hs : c + 1 < α s),
    r < s → α r < α s → T r ⟨c, hr⟩ < T s ⟨c + 1, hs⟩

/-- Bounded-quantifier characterization of `IsQuasiKeyTableau α T`. -/
theorem isQuasiKeyTableau_iff (α : Fin n → ℕ) (T : SkylineFilling α) :
    IsQuasiKeyTableau α T ↔
      (∀ (r : Fin n) (c₁ c₂ : Fin (α r)), c₁ ≤ c₂ → T r c₂ ≤ T r c₁) ∧
      (∀ (r : Fin n) (c : Fin (α r)), T r c ≤ r) ∧
      (∀ (r₁ r₂ : Fin n) (c : Fin (α r₁)) (h₂ : c.val < α r₂),
        T r₁ c = T r₂ ⟨c.val, h₂⟩ → r₁ = r₂) ∧
      (∀ (r₁ r₂ : Fin n) (h₁ : 0 < α r₁) (h₂ : 0 < α r₂),
        r₁ < r₂ → T r₁ ⟨0, h₁⟩ < T r₂ ⟨0, h₂⟩) ∧
      (∀ (r₁ r₂ : Fin n) (c : Fin (α r₁)) (h₂ : c.val < α r₂),
        r₁ < r₂ → T r₂ ⟨c.val, h₂⟩ < T r₁ c →
          ∃ h₁' : c.val + 1 < α r₁, T r₂ ⟨c.val, h₂⟩ < T r₁ ⟨c.val + 1, h₁'⟩) ∧
      (∀ (r s : Fin n) (c : Fin (α r)) (hs : c.val + 1 < α s),
        r < s → α r < α s → T r c < T s ⟨c.val + 1, hs⟩) := by
  constructor
  · intro h
    refine ⟨h.row_antitone, h.entry_le_row, ?_, h.firstCol_strictMono, ?_, ?_⟩
    · intro r₁ r₂ c h₂ heq
      exact h.col_injective c.val r₁ r₂ c.isLt h₂ heq
    · intro r₁ r₂ c h₂ hlt hval
      exact h.qk3 c.val r₁ r₂ c.isLt h₂ hlt hval
    · intro r s c hs hrs hα
      exact h.qk4 c.val r s c.isLt hs hrs hα
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, ?_, h4, ?_, ?_⟩
    · intro c r₁ r₂ h₁ h₂ heq
      exact h3 r₁ r₂ ⟨c, h₁⟩ h₂ heq
    · intro c r₁ r₂ h₁ h₂ hlt hval
      exact h5 r₁ r₂ ⟨c, h₁⟩ h₂ hlt hval
    · intro c r s hr hs hrs hα
      exact h6 r s ⟨c, hr⟩ hs hrs hα

/-- Decidability of `IsQuasiKeyTableau α` on skyline fillings of shape `α`. -/
instance instDecidablePredIsQuasiKeyTableau (α : Fin n → ℕ) :
    DecidablePred (IsQuasiKeyTableau α) :=
  fun T ↦ decidable_of_iff' _ (isQuasiKeyTableau_iff α T)

/-- Distinct rows in the same column of a quasi-key tableau hold distinct entries. -/
theorem IsQuasiKeyTableau.col_ne {α : Fin n → ℕ} {T : SkylineFilling α}
    (hT : IsQuasiKeyTableau α T) {c : ℕ} {r₁ r₂ : Fin n} (hr : r₁ ≠ r₂)
    (h₁ : c < α r₁) (h₂ : c < α r₂) :
    T r₁ ⟨c, h₁⟩ ≠ T r₂ ⟨c, h₂⟩ :=
  fun heq ↦ hr (hT.col_injective c r₁ r₂ h₁ h₂ heq)

/-- In a quasi-key tableau, if cell `(r, c₁)` has entry `r`, then every cell `(r, c₀)` weakly to
its left in row `r` also has entry `r`. -/
theorem IsQuasiKeyTableau.eq_row_of_le_of_eq_row {α : Fin n → ℕ} {T : SkylineFilling α}
    (hT : IsQuasiKeyTableau α T) {r : Fin n} {c₀ c₁ : Fin (α r)} (hc : c₀ ≤ c₁)
    (h1 : T r c₁ = r) :
    T r c₀ = r :=
  le_antisymm (hT.entry_le_row r c₀) (h1.symm.trans_le (hT.row_antitone r c₀ c₁ hc))

/-- The bundled subtype of quasi-key tableaux of shape `α`. -/
abbrev QuasiKeyTableau (α : Fin n → ℕ) :=
  { T : SkylineFilling α // IsQuasiKeyTableau α T }

/-- The finite set of all quasi-key tableaux of shape `α`. -/
def quasiKeyTableaux (α : Fin n → ℕ) : Finset (SkylineFilling α) :=
  Finset.univ.filter (IsQuasiKeyTableau α)

/-- Defining equation for `quasiKeyTableaux`. -/
theorem quasiKeyTableaux_def (α : Fin n → ℕ) :
    quasiKeyTableaux α = Finset.univ.filter (IsQuasiKeyTableau α) :=
  rfl

/-- Membership in `quasiKeyTableaux α` is equivalent to `IsQuasiKeyTableau α`. -/
@[simp]
theorem mem_quasiKeyTableaux_iff {α : Fin n → ℕ} {T : SkylineFilling α} :
    T ∈ quasiKeyTableaux α ↔ IsQuasiKeyTableau α T := by
  simp [quasiKeyTableaux_def]

/-- The cardinality of `quasiKeyTableaux α` equals `Fintype.card (QuasiKeyTableau α)`. -/
theorem card_quasiKeyTableaux_eq_fintype_card (α : Fin n → ℕ) :
    (quasiKeyTableaux α).card = Fintype.card (QuasiKeyTableau α) := by
  rw [quasiKeyTableaux_def, Fintype.card_subtype]

/-- The super filling of any weak composition `α` is a quasi-key tableau. -/
theorem isQuasiKeyTableau_superFilling (α : Fin n → ℕ) :
    IsQuasiKeyTableau α (superFilling α) where
  row_antitone _ _ _ _ := le_rfl
  entry_le_row _ _ := le_rfl
  col_injective _ _ _ _ _ h := h
  firstCol_strictMono _ _ _ _ h := h
  qk3 _ _ _ _ _ hlt hgt := absurd hgt (not_lt_of_gt hlt)
  qk4 _ _ _ _ _ hrs _ := hrs

/-- The super filling belongs to `quasiKeyTableaux α`. -/
theorem superFilling_mem_quasiKeyTableaux (α : Fin n → ℕ) :
    superFilling α ∈ quasiKeyTableaux α :=
  mem_quasiKeyTableaux_iff.mpr (isQuasiKeyTableau_superFilling α)

/-- Every weak composition admits at least one quasi-key tableau. -/
theorem quasiKeyTableaux_nonempty (α : Fin n → ℕ) :
    (quasiKeyTableaux α).Nonempty :=
  ⟨superFilling α, superFilling_mem_quasiKeyTableaux α⟩

/-- The canonical super quasi-key tableau of shape `α`, placing `r` in every cell of row `r`. -/
def superQuasiKeyTableau (α : Fin n → ℕ) : QuasiKeyTableau α :=
  ⟨superFilling α, isQuasiKeyTableau_superFilling α⟩

/-- Defining equation for `superQuasiKeyTableau`. -/
theorem superQuasiKeyTableau_def (α : Fin n → ℕ) :
    superQuasiKeyTableau α = ⟨superFilling α, isQuasiKeyTableau_superFilling α⟩ :=
  rfl

/-- Coercion of `superQuasiKeyTableau α` to a `SkylineFilling α` equals `superFilling α`. -/
@[simp]
theorem coe_superQuasiKeyTableau (α : Fin n → ℕ) :
    (superQuasiKeyTableau α : SkylineFilling α) = superFilling α :=
  rfl

/-- Every weak composition has a nonempty type of quasi-key tableaux. -/
instance instNonemptyQuasiKeyTableau (α : Fin n → ℕ) : Nonempty (QuasiKeyTableau α) :=
  ⟨superQuasiKeyTableau α⟩

/-- The weight of any quasi-key tableau of shape `α` dominates `α`. -/
theorem IsQuasiKeyTableau.compDominates_fillingWeight {α : Fin n → ℕ} {T : SkylineFilling α}
    (hT : IsQuasiKeyTableau α T) :
    CompDominates (fillingWeight T) α :=
  compDominates_fillingWeight_of_entry_le_row hT.entry_le_row

/-- A quasi-key tableau of shape `α` has weight `α` if and only if it is the super filling. -/
theorem IsQuasiKeyTableau.eq_superFilling_iff_fillingWeight_eq {α : Fin n → ℕ}
    {T : SkylineFilling α} (hT : IsQuasiKeyTableau α T) :
    T = superFilling α ↔ fillingWeight T = α :=
  eq_superFilling_iff_fillingWeight_eq_of_entry_le_row hT.entry_le_row

/-- If every row of `α` is nonempty, then every entry in column `0` of a quasi-key tableau equals
its row index. -/
theorem IsQuasiKeyTableau.firstCol_eq_row_of_pos {α : Fin n → ℕ} {T : SkylineFilling α}
    (hT : IsQuasiKeyTableau α T) (hα : ∀ r : Fin n, 0 < α r) (r : Fin n) :
    T r ⟨0, hα r⟩ = r := by
  have hge : ∀ k : ℕ, ∀ (hk : k < n), k ≤ (T ⟨k, hk⟩ ⟨0, hα ⟨k, hk⟩⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hlt : T ⟨k, hk'⟩ ⟨0, hα ⟨k, hk'⟩⟩ < T ⟨k + 1, hk⟩ ⟨0, hα ⟨k + 1, hk⟩⟩ :=
        hT.firstCol_strictMono ⟨k, hk'⟩ ⟨k + 1, hk⟩ (hα ⟨k, hk'⟩) (hα ⟨k + 1, hk⟩)
          (Fin.lt_def.mpr (Nat.lt_succ_self k))
      have hih := ih hk'
      rw [Fin.lt_def] at hlt
      omega
  exact le_antisymm (hT.entry_le_row r ⟨0, hα r⟩) (Fin.le_def.mpr (hge r.val r.isLt))

/-- Column rigidity: if column `c` appears in every row `r' ≤ r`, then any quasi-key tableau
places `r` at `(r, c)`. -/
theorem IsQuasiKeyTableau.eq_row_of_forall_le_lt {α : Fin n → ℕ} {T : SkylineFilling α}
    (hT : IsQuasiKeyTableau α T) {r : Fin n} {c : ℕ}
    (hcol : ∀ r' : Fin n, r' ≤ r → c < α r') :
    T r ⟨c, hcol r le_rfl⟩ = r := by
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    have hle : T r ⟨c, hcol r le_rfl⟩ ≤ r := hT.entry_le_row r ⟨c, hcol r le_rfl⟩
    rcases hle.eq_or_lt with heq | hlt
    · exact heq
    · set v : Fin n := T r ⟨c, hcol r le_rfl⟩
      have hv_col : ∀ r' : Fin n, r' ≤ v → c < α r' :=
        fun r' hr' ↦ hcol r' (hr'.trans hlt.le)
      have hv_eq : T v ⟨c, hv_col v le_rfl⟩ = v := ih v hlt hv_col
      have hreq : v = r :=
        hT.col_injective c v r (hv_col v le_rfl) (hcol r le_rfl) hv_eq
      exact absurd hreq (ne_of_lt hlt)

/-- Southwest-rectangle rigidity: if `D(α)` contains the southwest rectangle up to row `s` and
column count `t`, then any quasi-key tableau satisfies `T r c = r` for all `r ≤ s` and `c < t`. -/
theorem IsQuasiKeyTableau.eq_row_of_southwest_rect {α : Fin n → ℕ} {T : SkylineFilling α}
    (hT : IsQuasiKeyTableau α T) {s : Fin n} {t : ℕ}
    (hrect : ∀ r : Fin n, r ≤ s → t ≤ α r) {r : Fin n} (hr : r ≤ s) {c : ℕ} (hc : c < t) :
    T r ⟨c, lt_of_lt_of_le hc (hrect r hr)⟩ = r :=
  hT.eq_row_of_forall_le_lt fun r' hr' ↦ lt_of_lt_of_le hc (hrect r' (hr'.trans hr))

/-- Every quasi-key tableau of an antitone (weakly decreasing) weak composition is the super
filling. -/
theorem IsQuasiKeyTableau.eq_superFilling_of_antitone {α : Fin n → ℕ} {T : SkylineFilling α}
    (hT : IsQuasiKeyTableau α T) (hα : Antitone α) :
    T = superFilling α := by
  funext r ⟨c, hc⟩
  exact hT.eq_row_of_forall_le_lt fun r' hr' ↦ lt_of_lt_of_le hc (hα hr')

/-- The set of quasi-key tableaux of an antitone weak composition is the singleton containing the
super filling. -/
theorem quasiKeyTableaux_of_antitone {α : Fin n → ℕ} (hα : Antitone α) :
    quasiKeyTableaux α = {superFilling α} := by
  ext T
  simp only [mem_quasiKeyTableaux_iff, Finset.mem_singleton]
  exact ⟨fun hT ↦ hT.eq_superFilling_of_antitone hα,
    fun h ↦ h ▸ isQuasiKeyTableau_superFilling α⟩

end QuasiKeyTableaux

/-! ### Quasi-Key Polynomials -/

section QuasiKeyPolynomials

variable {n : ℕ}

/-- The quasi-key polynomial $\mathfrak{D}_\alpha \in R[x_0, \dots, x_{n-1}]$, defined as the sum
of weight monomials over all quasi-key tableaux of shape `α`. -/
noncomputable def quasiKeyPolynomial (R : Type*) [CommSemiring R] (α : Fin n → ℕ) :
    MvPolynomial (Fin n) R :=
  ∑ T ∈ quasiKeyTableaux α, compMonomial R (fillingWeight T)

/-- Defining equation for `quasiKeyPolynomial`. -/
theorem quasiKeyPolynomial_def (R : Type*) [CommSemiring R] (α : Fin n → ℕ) :
    quasiKeyPolynomial R α = ∑ T ∈ quasiKeyTableaux α, compMonomial R (fillingWeight T) :=
  rfl

/-- For an antitone weak composition `α`, the quasi-key polynomial equals the single monomial
$x^\alpha$. -/
theorem quasiKeyPolynomial_of_antitone (R : Type*) [CommSemiring R] {α : Fin n → ℕ}
    (hα : Antitone α) :
    quasiKeyPolynomial R α = compMonomial R α := by
  rw [quasiKeyPolynomial_def, quasiKeyTableaux_of_antitone hα, Finset.sum_singleton,
    fillingWeight_superFilling]

/-- The quasi-key polynomial of the zero weak composition equals `1`. -/
@[simp]
theorem quasiKeyPolynomial_zero (R : Type*) [CommSemiring R] :
    quasiKeyPolynomial R (0 : Fin n → ℕ) = 1 := by
  rw [quasiKeyPolynomial_of_antitone R (fun _ _ _ ↦ le_rfl), compMonomial_zero]

/-- For an antitone weak composition `α`, `quasiKeyPolynomial R α` is multiplicity-free over
every commutative semiring `R`. -/
theorem isMultiplicityFree_quasiKeyPolynomial_of_antitone (R : Type*) [CommSemiring R]
    {α : Fin n → ℕ} (hα : Antitone α) :
    (quasiKeyPolynomial R α).IsMultiplicityFree := by
  rw [quasiKeyPolynomial_of_antitone R hα, compMonomial_def]
  exact MvPolynomial.isMultiplicityFree_monomial_one _

/-- Scalar-ring homomorphisms preserve quasi-key polynomials. -/
@[simp]
theorem map_quasiKeyPolynomial {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (α : Fin n → ℕ) :
    MvPolynomial.map φ (quasiKeyPolynomial R α) = quasiKeyPolynomial S α := by
  rw [quasiKeyPolynomial_def, quasiKeyPolynomial_def, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ map_compMonomial φ (fillingWeight T)

/-- The coefficient of $x^\beta$ in `quasiKeyPolynomial R α` equals the number of quasi-key
tableaux of shape `α` and weight `β`, cast into `R`. -/
theorem coeff_quasiKeyPolynomial_eq_card (R : Type*) [CommSemiring R] (α β : Fin n → ℕ) :
    (quasiKeyPolynomial R α).coeff (compToFinsupp β) =
      (((quasiKeyTableaux α).filter fun T ↦ fillingWeight T = β).card : R) := by
  rw [quasiKeyPolynomial_def, MvPolynomial.coeff_sum]
  simp only [coeff_compMonomial, Finset.sum_boole]

/-- The coefficient of $x^\alpha$ in `quasiKeyPolynomial R α` is always `1`. -/
theorem coeff_quasiKeyPolynomial_self (R : Type*) [CommSemiring R] (α : Fin n → ℕ) :
    (quasiKeyPolynomial R α).coeff (compToFinsupp α) = 1 := by
  rw [coeff_quasiKeyPolynomial_eq_card]
  have hfilt :
      ((quasiKeyTableaux α).filter fun T ↦ fillingWeight T = α) = {superFilling α} := by
    ext T
    simp only [Finset.mem_filter, mem_quasiKeyTableaux_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hT, hw⟩ ↦ hT.eq_superFilling_iff_fillingWeight_eq.mpr hw, fun h ↦ ?_⟩
    subst h
    exact ⟨isQuasiKeyTableau_superFilling α, fillingWeight_superFilling α⟩
  rw [hfilt, Finset.card_singleton, Nat.cast_one]

/-- Over a nontrivial commutative semiring, every quasi-key polynomial is nonzero. -/
theorem quasiKeyPolynomial_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] (α : Fin n → ℕ) :
    quasiKeyPolynomial R α ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) R ↦ p.coeff (compToFinsupp α)) h0
  simp [coeff_quasiKeyPolynomial_self] at hcoeff

/-- Every exponent vector in the support of `quasiKeyPolynomial R α` is the weight of some
quasi-key tableau of shape `α`. -/
theorem exists_mem_quasiKeyTableaux_of_mem_support {R : Type*} [CommSemiring R] {α : Fin n → ℕ}
    {d : Fin n →₀ ℕ} (hd : d ∈ (quasiKeyPolynomial R α).support) :
    ∃ T ∈ quasiKeyTableaux α, compToFinsupp (fillingWeight T) = d := by
  have hne : (quasiKeyPolynomial R α).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  let β : Fin n → ℕ := Finsupp.equivFunOnFinite d
  have hd_eq : compToFinsupp β = d := by
    rw [compToFinsupp_def]
    exact Finsupp.equivFunOnFinite.symm_apply_apply d
  rw [← hd_eq, coeff_quasiKeyPolynomial_eq_card] at hne
  have hcard_ne : ((quasiKeyTableaux α).filter fun T ↦ fillingWeight T = β).card ≠ 0 := by
    intro h0
    exact hne (by simp [h0])
  rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hcard_ne) with ⟨T, hT⟩
  rcases Finset.mem_filter.mp hT with ⟨hTmem, hTw⟩
  exact ⟨T, hTmem, by rw [hTw, hd_eq]⟩

/-- Every exponent vector in the support of `quasiKeyPolynomial R α` dominates `α`. -/
theorem compDominates_of_mem_support_quasiKeyPolynomial {R : Type*} [CommSemiring R]
    {α : Fin n → ℕ} {d : Fin n →₀ ℕ} (hd : d ∈ (quasiKeyPolynomial R α).support) :
    CompDominates (Finsupp.equivFunOnFinite d) α := by
  rcases exists_mem_quasiKeyTableaux_of_mem_support hd with ⟨T, hT, rfl⟩
  have heq : Finsupp.equivFunOnFinite (compToFinsupp (fillingWeight T)) = fillingWeight T := by
    rw [compToFinsupp_def]
    exact Finsupp.equivFunOnFinite.apply_symm_apply (fillingWeight T)
  rw [heq]
  exact (mem_quasiKeyTableaux_iff.mp hT).compDominates_fillingWeight

/-- Every exponent vector in the support of `quasiKeyPolynomial R α` has total degree
`∑ i, α i`. -/
theorem sum_eq_of_mem_support_quasiKeyPolynomial {R : Type*} [CommSemiring R]
    {α : Fin n → ℕ} {d : Fin n →₀ ℕ} (hd : d ∈ (quasiKeyPolynomial R α).support) :
    ∑ i : Fin n, d i = ∑ i : Fin n, α i := by
  rcases exists_mem_quasiKeyTableaux_of_mem_support hd with ⟨T, _, rfl⟩
  simpa only [compToFinsupp_apply] using sum_fillingWeight T

/-- If `fillingWeight` is injective on `quasiKeyTableaux α`, then `quasiKeyPolynomial R α` is
multiplicity-free over every commutative semiring `R`. -/
theorem isMultiplicityFree_quasiKeyPolynomial_of_injOn (R : Type*) [CommSemiring R]
    {α : Fin n → ℕ}
    (hinj : Set.InjOn fillingWeight (quasiKeyTableaux α : Set (SkylineFilling α))) :
    (quasiKeyPolynomial R α).IsMultiplicityFree := by
  rw [quasiKeyPolynomial_def]
  simp only [compMonomial_def]
  refine MvPolynomial.isMultiplicityFree_sum_monomial_one_of_injOn
    (w := fun T ↦ compToFinsupp (fillingWeight T)) ?_
  intro T₁ hT₁ T₂ hT₂ heq
  exact hinj hT₁ hT₂ (compToFinsupp_injective heq)

/-- Over a commutative semiring of characteristic zero, `quasiKeyPolynomial R α` is
multiplicity-free if and only if `fillingWeight` is injective on `quasiKeyTableaux α`. -/
theorem isMultiplicityFree_quasiKeyPolynomial_iff (R : Type*) [CommSemiring R] [CharZero R]
    (α : Fin n → ℕ) :
    (quasiKeyPolynomial R α).IsMultiplicityFree ↔
      Set.InjOn fillingWeight (quasiKeyTableaux α : Set (SkylineFilling α)) := by
  rw [quasiKeyPolynomial_def]
  simp only [compMonomial_def]
  rw [MvPolynomial.isMultiplicityFree_sum_monomial_one_iff
    (w := fun T ↦ compToFinsupp (fillingWeight T))]
  constructor
  · intro h T₁ hT₁ T₂ hT₂ heq
    exact h hT₁ hT₂ (congrArg compToFinsupp heq)
  · intro h T₁ hT₁ T₂ hT₂ heq
    exact h hT₁ hT₂ (compToFinsupp_injective heq)

end QuasiKeyPolynomials

/-! ### Non-Vacuity and Axiom-Sharpness Witnesses -/

section Witnesses

/-- The non-super quasi-key tableau of shape `(0, 1)`, placing `0` in cell `(1, 0)`. -/
def finTwoZeroOneAltFilling : SkylineFilling (![0, 1] : Fin 2 → ℕ) :=
  fun _ _ ↦ 0

/-- Defining equation for `finTwoZeroOneAltFilling`. -/
theorem finTwoZeroOneAltFilling_def :
    finTwoZeroOneAltFilling = fun _ _ ↦ 0 :=
  rfl

/-- `finTwoZeroOneAltFilling` is a quasi-key tableau of shape `(0, 1)`. -/
theorem isQuasiKeyTableau_finTwoZeroOneAltFilling :
    IsQuasiKeyTableau (![0, 1] : Fin 2 → ℕ) finTwoZeroOneAltFilling where
  row_antitone _ _ _ _ := le_rfl
  entry_le_row _ _ := Fin.zero_le _
  col_injective c r₁ r₂ h₁ h₂ _ := by
    fin_cases r₁ <;> fin_cases r₂
    · rfl
    · exact absurd h₁ (Nat.not_lt_zero c)
    · exact absurd h₂ (Nat.not_lt_zero c)
    · rfl
  firstCol_strictMono r₁ r₂ h₁ h₂ hlt := by
    fin_cases r₁ <;> fin_cases r₂
    · exact absurd hlt (lt_irrefl _)
    · exact absurd h₁ (by decide)
    · exact absurd h₂ (by decide)
    · exact absurd hlt (lt_irrefl _)
  qk3 _ _ _ _ _ _ hgt := absurd hgt (by simp [finTwoZeroOneAltFilling])
  qk4 c r s hr hs hrs hα := by
    fin_cases r <;> fin_cases s
    · exact absurd hrs (lt_irrefl _)
    · exact absurd hr (Nat.not_lt_zero c)
    · exact absurd hrs (by decide)
    · exact absurd hrs (lt_irrefl _)

/-- The quasi-key tableaux of shape `(0, 1)` are precisely `superFilling ![0, 1]` and
`finTwoZeroOneAltFilling`. -/
theorem quasiKeyTableaux_finTwo_zero_one :
    quasiKeyTableaux (![0, 1] : Fin 2 → ℕ) =
      {superFilling (![0, 1] : Fin 2 → ℕ), finTwoZeroOneAltFilling} := by
  ext T
  simp only [mem_quasiKeyTableaux_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro _
    have hval := (T (1 : Fin 2) ⟨0, by decide⟩).isLt
    by_cases h0 : (T (1 : Fin 2) ⟨0, by decide⟩).val = 0
    · right
      refine funext fun r ↦ ?_
      fin_cases r
      · exact funext fun c ↦ Fin.elim0 c
      · exact funext fun c ↦ by
          obtain rfl : c = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using c.isLt))
          exact Fin.ext h0
    · left
      refine funext fun r ↦ ?_
      fin_cases r
      · exact funext fun c ↦ Fin.elim0 c
      · exact funext fun c ↦ by
          obtain rfl : c = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using c.isLt))
          exact Fin.ext (by change (T 1 ⟨0, _⟩).val = 1; omega)
  · rintro (rfl | rfl)
    · exact isQuasiKeyTableau_superFilling _
    · exact isQuasiKeyTableau_finTwoZeroOneAltFilling

/-- Shape `(0, 1)` has exactly two quasi-key tableaux. -/
theorem card_quasiKeyTableaux_finTwo_zero_one :
    (quasiKeyTableaux (![0, 1] : Fin 2 → ℕ)).card = 2 := by
  rw [quasiKeyTableaux_finTwo_zero_one, Finset.card_pair]
  intro h
  have h1 : (1 : Fin 2) = 0 := congrFun (congrFun h (1 : Fin 2)) ⟨0, by decide⟩
  revert h1
  decide

/-- The quasi-key polynomial of `(0, 1)` equals `X 0 + X 1` over any commutative semiring `R`. -/
theorem quasiKeyPolynomial_finTwo_zero_one (R : Type*) [CommSemiring R] :
    quasiKeyPolynomial R (![0, 1] : Fin 2 → ℕ) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  have hne : superFilling (![0, 1] : Fin 2 → ℕ) ≠ finTwoZeroOneAltFilling := by
    intro h
    have h1 : (1 : Fin 2) = 0 := congrFun (congrFun h (1 : Fin 2)) ⟨0, by decide⟩
    revert h1
    decide
  have hw_alt : fillingWeight finTwoZeroOneAltFilling = (![1, 0] : Fin 2 → ℕ) := by
    ext v
    fin_cases v <;> decide
  rw [quasiKeyPolynomial_def, quasiKeyTableaux_finTwo_zero_one, Finset.sum_pair hne,
    fillingWeight_superFilling, hw_alt, compMonomial_eq_prod_X_pow, compMonomial_eq_prod_X_pow,
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp [add_comm]

/-- By `(QK4)`, the only quasi-key tableau of shape `(1, 2)` is the super filling. -/
theorem quasiKeyTableaux_finTwo_one_two :
    quasiKeyTableaux (![1, 2] : Fin 2 → ℕ) = {superFilling (![1, 2] : Fin 2 → ℕ)} := by
  ext T
  simp only [mem_quasiKeyTableaux_iff, Finset.mem_singleton]
  refine ⟨fun hT ↦ ?_, fun h ↦ h ▸ isQuasiKeyTableau_superFilling _⟩
  have hpos : ∀ r : Fin 2, 0 < (![1, 2] : Fin 2 → ℕ) r := fun r ↦ by fin_cases r <;> decide
  have h00 : T 0 ⟨0, by decide⟩ = 0 := hT.firstCol_eq_row_of_pos hpos 0
  have h10 : T 1 ⟨0, by decide⟩ = 1 := hT.firstCol_eq_row_of_pos hpos 1
  have h11_gt : (0 : Fin 2) < T 1 ⟨1, by decide⟩ := by
    have hqk := hT.qk4 0 0 1 (by decide) (by decide) (by decide) (by decide)
    rwa [h00] at hqk
  have h11 : T 1 ⟨1, by decide⟩ = 1 := by
    have hlt : (0 : ℕ) < (T 1 ⟨1, by decide⟩).val := Fin.lt_def.mp h11_gt
    have hbound : (T 1 ⟨1, by decide⟩).val < 2 := (T 1 ⟨1, by decide⟩).isLt
    exact Fin.ext (by change (T 1 ⟨1, _⟩).val = 1; omega)
  refine funext fun r ↦ ?_
  fin_cases r
  · exact funext fun c ↦ by
      obtain rfl : c = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using c.isLt))
      exact h00
  · exact funext fun ⟨k, hk⟩ ↦ by
      have hk2 : k < 2 := hk
      have hc : k = 0 ∨ k = 1 := by omega
      rcases hc with rfl | rfl
      · exact h10
      · exact h11

/-- The quasi-key polynomial of `(1, 2)` equals the single monomial $x_0 x_1^2$. -/
theorem quasiKeyPolynomial_finTwo_one_two (R : Type*) [CommSemiring R] :
    quasiKeyPolynomial R (![1, 2] : Fin 2 → ℕ) = compMonomial R (![1, 2] : Fin 2 → ℕ) := by
  rw [quasiKeyPolynomial_def, quasiKeyTableaux_finTwo_one_two, Finset.sum_singleton,
    fillingWeight_superFilling]

/-- Negative witness (`(QK1)` failure): placing `1` in row `0` of shape `(1, 1)` violates
`entry_le_row`. -/
theorem not_isQuasiKeyTableau_finTwo_entry_gt_row :
    ¬ IsQuasiKeyTableau (![1, 1] : Fin 2 → ℕ) (fun _ _ ↦ (1 : Fin 2)) := by
  intro hT
  have h0 := hT.entry_le_row (0 : Fin 2) ⟨0, by decide⟩
  revert h0
  decide

/-- Negative witness (`(QK2)` failure): repeating `0` in column `0` of shape `(1, 1)` violates
`col_injective` while satisfying `(QK1)`, `(QK3)`, and `(QK4)`. -/
theorem not_isQuasiKeyTableau_finTwo_col_dup :
    ¬ IsQuasiKeyTableau (![1, 1] : Fin 2 → ℕ) (fun _ _ ↦ (0 : Fin 2)) := by
  intro hT
  have heq := hT.col_injective 0 (0 : Fin 2) (1 : Fin 2) (by decide) (by decide) rfl
  revert heq
  decide

/-- Axiom-sharpness witness (`(QK4)` failure): the filling of `(1, 2)` with row `0` equal to `[0]`
and row `1` equal to `[1, 0]` satisfies `(QK1)`--`(QK3)` but fails `(QK4)`. -/
theorem not_isQuasiKeyTableau_finTwo_one_two_bad_qk4 :
    ¬ IsQuasiKeyTableau (![1, 2] : Fin 2 → ℕ)
        (fun r c ↦ if r = 1 ∧ c.val = 0 then (1 : Fin 2) else 0) := by
  intro hT
  have hlt := hT.qk4 0 (0 : Fin 2) (1 : Fin 2) (by decide) (by decide) (by decide) (by decide)
  revert hlt
  decide

/-- Axiom-sharpness witness (`(QK3)` failure): the filling of `(0, 2, 2)` with row `1` equal to
`[1, 1]` and row `2` equal to `[2, 0]` satisfies `(QK1)`, `(QK2)`, and `(QK4)` but fails
`(QK3)` at column `1`. -/
theorem not_isQuasiKeyTableau_finThree_bad_qk3 :
    ¬ IsQuasiKeyTableau (![0, 2, 2] : Fin 3 → ℕ)
        (fun r c ↦ if r = 2 ∧ c.val = 1 then (0 : Fin 3) else r) := by
  intro hT
  have hex := hT.qk3 1 (1 : Fin 3) (2 : Fin 3) (by decide) (by decide) (by decide) (by decide)
  rcases hex with ⟨hbound, _⟩
  revert hbound
  decide

end Witnesses

end KeyPolynomial
