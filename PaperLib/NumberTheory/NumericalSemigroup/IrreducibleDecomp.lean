module

public import PaperLib.NumberTheory.NumericalSemigroup.Irreducible

import Mathlib.Tactic.IntervalCases

/-!
# Irreducible Decompositions and Rosales–Branco Bounds

Finite irreducible decompositions, minimum irreducible decomposition number `irredDecompNumber`,
pseudo-Frobenius numbers `pseudoFrobenius`, big pseudo-Frobenius numbers `bigPseudoFrobenius`,
candidate Frobenius sets `irredFrobeniusCandidates`, and the Rosales–Branco upper and lower bounds
for numerical semigroups `S : AddSubmonoid ℕ`.

## Main declarations

- `AddSubmonoid.IsIrreducibleDecomp`, `AddSubmonoid.isIrreducibleDecomp_def`,
  `AddSubmonoid.isIrreducibleDecomp_iff`, `AddSubmonoid.irredDecompNumber`,
  `AddSubmonoid.exists_isIrreducibleDecomp`, `AddSubmonoid.exists_isIrreducibleDecomp_card_eq`,
  `AddSubmonoid.le_irredDecompNumber_iff`, `AddSubmonoid.irredDecompNumber_eq_iff`,
  `AddSubmonoid.irredDecompNumber_eq_one_of_isIrreducible`: finite irreducible decompositions and
  their minimum cardinality.
- `AddSubmonoid.pseudoFrobenius`, `AddSubmonoid.bigPseudoFrobenius`,
  `AddSubmonoid.irredFrobeniusCandidates`, `AddSubmonoid.rosalesBrancoLowerBound`:
  pseudo-Frobenius numbers `PF(S)`, big pseudo-Frobenius numbers `BPF(S)`, candidate Frobenius
  sets `ξ_S(a)`, and the Rosales–Branco lower-bound invariant `h(S)`.
- `AddSubmonoid.exists_isIrreducibleDecomp_card_le_bigPseudoFrobenius`,
  `AddSubmonoid.irredDecompNumber_le_bigPseudoFrobenius`,
  `AddSubmonoid.numericalFrobenius_toNat_mem_irredFrobeniusCandidates`,
  `AddSubmonoid.rosalesBrancoLowerBound_le_card_of_isIrreducibleDecomp`,
  `AddSubmonoid.rosalesBrancoLowerBound_le_irredDecompNumber`,
  `AddSubmonoid.card_le_rosalesBrancoLowerBound_of_singleton_candidates`: Rosales–Branco upper and
  lower bounds on irreducible decompositions.
- `AddSubmonoid.irredDecompNumber_closure_two_three`,
  `AddSubmonoid.irredDecompNumber_closure_three_four_five`,
  `AddSubmonoid.irredDecompNumber_closure_four_six_seven_nine`: concrete decomposition-number
  witnesses.

## References

* Tristram Bogart, Seyed Amin Seyed Fakhari, *Unboundedness of irreducible decompositions of
  numerical semigroups*, arXiv:2405.11080 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace AddSubmonoid

/-! ### Private oversemigroup and irreducible-hull helpers -/

private lemma mem_finset_inf_iff {ℱ : Finset (AddSubmonoid ℕ)} {x : ℕ} :
    x ∈ ℱ.inf id ↔ ∀ I ∈ ℱ, x ∈ I := by
  classical
  induction ℱ using Finset.induction with
  | empty => simp | insert I ℱ _ ih => simp [Finset.inf_insert, ih]

private def tailOverSemigroup (S : AddSubmonoid ℕ) (a : ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | n ∈ S ∨ a < n}
  zero_mem' := Or.inl S.zero_mem
  add_mem' := by
    rintro _ _ (hx | hx) (hy | hy)
    · exact Or.inl (S.add_mem hx hy)
    all_goals exact Or.inr (by omega)

private noncomputable def irredHullAux {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : AddSubmonoid ℕ where
  carrier := {y : ℕ | y ∈ S ∨
    (S.numericalFrobenius < 2 * (y : ℤ) ∧ S.numericalFrobenius.toNat - y ∉ S)}
  zero_mem' := Or.inl S.zero_mem
  add_mem' := by
    have hf_nonneg := numericalFrobenius_nonneg hS hne
    have hstep : ∀ {a b : ℕ}, a ∈ S → S.numericalFrobenius < 2 * (b : ℤ) →
        S.numericalFrobenius.toNat - b ∉ S → a + b ∈ S ∨ (S.numericalFrobenius <
          2 * ((a + b : ℕ) : ℤ) ∧ S.numericalFrobenius.toNat - (a + b) ∉ S) :=
      fun {a b} ha hb2 hbf ↦ by
        by_cases hgt : S.numericalFrobenius < ((a + b : ℕ) : ℤ)
        · exact Or.inl (mem_of_numericalFrobenius_lt hS hgt)
        · exact Or.inr ⟨by omega, fun hm ↦ hbf ((by omega :
            a + (S.numericalFrobenius.toNat - (a + b)) = S.numericalFrobenius.toNat - b) ▸
              S.add_mem ha hm)⟩
    rintro x y (hx | ⟨hx2, hxf⟩) (hy | ⟨hy2, hyf⟩)
    · exact Or.inl (S.add_mem hx hy)
    · exact hstep hx hy2 hyf
    · have h := hstep hy hx2 hxf; rw [add_comm] at h; exact h
    · exact Or.inl (mem_of_numericalFrobenius_lt hS (by omega))

private lemma irredHullAux_props {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    S ≤ irredHullAux hS hne ∧
      (irredHullAux hS hne).numericalFrobenius = S.numericalFrobenius ∧
      (irredHullAux hS hne).IsIrreducibleNumerical := by
  have hle : S ≤ irredHullAux hS hne := fun _ hy ↦ Or.inl hy
  have hf_nonneg := numericalFrobenius_nonneg hS hne
  have hF : (irredHullAux hS hne).numericalFrobenius = S.numericalFrobenius := by
    rw [← Int.toNat_of_nonneg hf_nonneg, numericalFrobenius_eq_natCast_iff]
    refine ⟨?_, fun _ hk ↦ hle (mem_of_numericalFrobenius_lt hS (by omega))⟩
    rintro (hmem | ⟨_, hsub⟩)
    · exact numericalFrobenius_toNat_notMem hS hne hmem
    · simp [S.zero_mem] at hsub
  set f := S.numericalFrobenius.toNat
  have hrefl : ∀ x : ℕ, x ∉ irredHullAux hS hne →
      2 * (x : ℤ) ≠ (irredHullAux hS hne).numericalFrobenius →
      ∃ s ∈ irredHullAux hS hne, (s : ℤ) = (irredHullAux hS hne).numericalFrobenius - x := by
    intro x hx h2x; have hxS : x ∉ S := fun hm ↦ hx (hle hm)
    have := le_numericalFrobenius_of_notMem hS hxS; refine ⟨f - x, ?_, by omega⟩
    by_cases hgt : S.numericalFrobenius < 2 * (x : ℤ)
    · exact Or.inl (by by_contra hfx; exact hx (Or.inr ⟨hgt, hfx⟩))
    · exact Or.inr ⟨by omega, (by omega : f - (f - x) = x).symm ▸ hxS⟩
  refine ⟨hle, hF, isIrreducibleNumerical_iff_frobenius_reflection.mpr ⟨hS.mono hle, ?_⟩⟩
  rcases Int.even_or_odd (irredHullAux hS hne).numericalFrobenius with heven | hodd
  · exact Or.inr ⟨heven, hrefl⟩
  · exact Or.inl ⟨hodd, fun x hx ↦ hrefl x hx (by rcases hodd with ⟨k, hk⟩; omega)⟩

/-! ### Finite irreducible decompositions and minimum component count -/

section IrreducibleDecomp

variable (S : AddSubmonoid ℕ)

/-- A finite family `ℱ` of additive submonoids of `ℕ` is an *irreducible decomposition* of `S` if
every member of `ℱ` is an irreducible numerical semigroup and `ℱ.inf id = S`. -/
def IsIrreducibleDecomp (ℱ : Finset (AddSubmonoid ℕ)) : Prop :=
  (∀ I ∈ ℱ, I.IsIrreducibleNumerical) ∧ ℱ.inf id = S

/-- Exact defining characterization of `AddSubmonoid.IsIrreducibleDecomp`. -/
theorem isIrreducibleDecomp_def (ℱ : Finset (AddSubmonoid ℕ)) :
    S.IsIrreducibleDecomp ℱ ↔ (∀ I ∈ ℱ, I.IsIrreducibleNumerical) ∧ ℱ.inf id = S := Iff.rfl

@[simp, grind =]
theorem isIrreducibleDecomp_iff (ℱ : Finset (AddSubmonoid ℕ)) :
    S.IsIrreducibleDecomp ℱ ↔ (∀ I ∈ ℱ, I.IsIrreducibleNumerical) ∧ ℱ.inf id = S := Iff.rfl

variable {S}

/-- Every component of an irreducible decomposition is an irreducible numerical semigroup. -/
theorem IsIrreducibleDecomp.isIrreducibleNumerical {ℱ : Finset (AddSubmonoid ℕ)}
    (hℱ : S.IsIrreducibleDecomp ℱ) {I : AddSubmonoid ℕ} (hI : I ∈ ℱ) :
    I.IsIrreducibleNumerical := hℱ.1 I hI

/-- The intersection `ℱ.inf id` of an irreducible decomposition of `S` equals `S`. -/
theorem IsIrreducibleDecomp.inf_eq {ℱ : Finset (AddSubmonoid ℕ)}
    (hℱ : S.IsIrreducibleDecomp ℱ) : ℱ.inf id = S := hℱ.2

/-- An irreducible numerical semigroup forms a singleton irreducible decomposition of itself. -/
theorem isIrreducibleDecomp_singleton {S : AddSubmonoid ℕ} (hS : S.IsIrreducibleNumerical) :
    S.IsIrreducibleDecomp {S} := by simp [hS]

/-- The empty family is an irreducible decomposition of `⊤ : AddSubmonoid ℕ`. -/
theorem isIrreducibleDecomp_top_empty : (⊤ : AddSubmonoid ℕ).IsIrreducibleDecomp ∅ := by simp

/-- Every component of an irreducible decomposition of `S` contains `S`. -/
theorem IsIrreducibleDecomp.le_of_mem {ℱ : Finset (AddSubmonoid ℕ)}
    (hℱ : S.IsIrreducibleDecomp ℱ) {I : AddSubmonoid ℕ} (hI : I ∈ ℱ) : S ≤ I :=
  hℱ.2 ▸ Finset.inf_le hI

/-- Every gap of `S` is excluded by at least one component of any irreducible decomposition. -/
theorem IsIrreducibleDecomp.exists_notMem {ℱ : Finset (AddSubmonoid ℕ)}
    (hℱ : S.IsIrreducibleDecomp ℱ) {x : ℕ} (hx : x ∉ S) : ∃ I ∈ ℱ, x ∉ I := by
  by_contra hall; push Not at hall; exact hx (hℱ.2 ▸ mem_finset_inf_iff.mpr hall)

/-- Any irreducible decomposition of a proper submonoid `S ≠ ⊤` is nonempty. -/
theorem IsIrreducibleDecomp.nonempty_of_ne_top {ℱ : Finset (AddSubmonoid ℕ)}
    (hℱ : S.IsIrreducibleDecomp ℱ) (hne : S ≠ ⊤) : ℱ.Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  exact hne (by rw [← hℱ.2, hemp, Finset.inf_empty])

/-- The minimum number of components in a finite irreducible decomposition of `S`. -/
noncomputable def irredDecompNumber (S : AddSubmonoid ℕ) : ℕ :=
  sInf {r : ℕ | ∃ ℱ : Finset (AddSubmonoid ℕ), S.IsIrreducibleDecomp ℱ ∧ ℱ.card = r}

/-- Exact defining formula for `AddSubmonoid.irredDecompNumber`. -/
theorem irredDecompNumber_def (S : AddSubmonoid ℕ) : S.irredDecompNumber =
    sInf {r : ℕ | ∃ ℱ : Finset (AddSubmonoid ℕ), S.IsIrreducibleDecomp ℱ ∧ ℱ.card = r} := by rfl

/-- `irredDecompNumber` is bounded above by the size of any irreducible decomposition of `S`. -/
theorem irredDecompNumber_le_card {ℱ : Finset (AddSubmonoid ℕ)} (hℱ : S.IsIrreducibleDecomp ℱ) :
    S.irredDecompNumber ≤ ℱ.card := Nat.sInf_le ⟨ℱ, hℱ, rfl⟩

end IrreducibleDecomp

/-! ### Pseudo-Frobenius numbers, candidate sets, and Rosales–Branco bounds -/

section PseudoFrobeniusAndBounds

variable (S : AddSubmonoid ℕ)

/-- The set `PF(S) ⊆ ℤ` of *pseudo-Frobenius numbers* of `S`. -/
def pseudoFrobenius : Set ℤ :=
  {x : ℤ | x ∉ ((↑) : ℕ → ℤ) '' (S : Set ℕ) ∧
    ∀ s ∈ S, s ≠ 0 → x + (s : ℤ) ∈ ((↑) : ℕ → ℤ) '' (S : Set ℕ)}

/-- Exact defining formula for `AddSubmonoid.pseudoFrobenius`. -/
theorem pseudoFrobenius_def : S.pseudoFrobenius =
    {x : ℤ | x ∉ ((↑) : ℕ → ℤ) '' (S : Set ℕ) ∧
      ∀ s ∈ S, s ≠ 0 → x + (s : ℤ) ∈ ((↑) : ℕ → ℤ) '' (S : Set ℕ)} := by rfl

@[simp, grind =]
theorem mem_pseudoFrobenius_iff {S : AddSubmonoid ℕ} {x : ℤ} :
    x ∈ S.pseudoFrobenius ↔
      x ∉ ((↑) : ℕ → ℤ) '' (S : Set ℕ) ∧
        ∀ s ∈ S, s ≠ 0 → x + (s : ℤ) ∈ ((↑) : ℕ → ℤ) '' (S : Set ℕ) := Iff.rfl

/-- Natural-number membership characterization for `AddSubmonoid.pseudoFrobenius`. -/
theorem mem_pseudoFrobenius_natCast_iff {S : AddSubmonoid ℕ} {a : ℕ} :
    (a : ℤ) ∈ S.pseudoFrobenius ↔ a ∉ S ∧ ∀ s ∈ S, s ≠ 0 → a + s ∈ S := by
  rw [mem_pseudoFrobenius_iff]
  have hcast : ∀ n : ℕ, (n : ℤ) ∈ ((↑) : ℕ → ℤ) '' (S : Set ℕ) ↔ n ∈ S := fun n ↦
    ⟨fun ⟨_, hm, heq⟩ ↦ Int.ofNat.inj heq ▸ hm, fun hn ↦ ⟨n, hn, rfl⟩⟩
  refine ⟨fun ⟨ha, hadd⟩ ↦ ⟨fun haS ↦ ha ((hcast a).mpr haS), fun s hs hs0 ↦ ?_⟩,
    fun ⟨ha, hadd⟩ ↦ ⟨fun haS ↦ ha ((hcast a).mp haS), fun s hs hs0 ↦ ?_⟩⟩
  · have hm := hadd s hs hs0; rw [← Nat.cast_add] at hm; exact (hcast (a + s)).mp hm
  · rw [← Nat.cast_add]; exact (hcast (a + s)).mpr (hadd s hs hs0)

/-- The only pseudo-Frobenius number of `⊤ : AddSubmonoid ℕ` is `-1`. -/
theorem pseudoFrobenius_top : (⊤ : AddSubmonoid ℕ).pseudoFrobenius = {-1} := by
  ext x; rw [mem_pseudoFrobenius_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hnot, hadd⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun ⟨_, _, hm⟩ ↦ by omega,
    fun s _ hs0 ↦ ⟨s - 1, trivial, by omega⟩⟩⟩
  have hlt : x < 0 := by by_contra hge; exact hnot ⟨x.toNat, trivial, by omega⟩
  obtain ⟨_, _, hm⟩ := hadd 1 trivial (by omega); omega

variable {S}

/-- The integer-valued Frobenius number of a numerical semigroup is a pseudo-Frobenius number. -/
theorem numericalFrobenius_mem_pseudoFrobenius (hS : S.IsNumericalSemigroup) :
    S.numericalFrobenius ∈ S.pseudoFrobenius := by
  by_cases htop : S = ⊤
  · subst htop; rw [numericalFrobenius_top, pseudoFrobenius_top]; exact Set.mem_singleton (-1)
  · rw [← Int.toNat_of_nonneg (numericalFrobenius_nonneg hS htop), mem_pseudoFrobenius_natCast_iff]
    exact ⟨numericalFrobenius_toNat_notMem hS htop,
      fun _ _ hs0 ↦ mem_of_numericalFrobenius_lt hS (by omega)⟩

/-- Every pseudo-Frobenius number of a proper numerical semigroup `S ≠ ⊤` is strictly positive. -/
theorem pos_of_mem_pseudoFrobenius (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) {x : ℤ}
    (hx : x ∈ S.pseudoFrobenius) : 0 < x := by
  rw [mem_pseudoFrobenius_iff] at hx; by_contra hle
  have hx0 : x ≠ 0 := fun h0 ↦ hx.1 ⟨0, S.zero_mem, by omega⟩
  set m := S.numericalMultiplicity; have hmPos : 0 < m := numericalMultiplicity_pos hS
  obtain ⟨t, htS, hxt⟩ := hx.2 m (numericalMultiplicity_mem hS) hmPos.ne'
  have ht0 : t = 0 := by
    by_contra htne; have := numericalMultiplicity_le htS (Nat.pos_of_ne_zero htne); omega
  have hf_nonneg := numericalFrobenius_nonneg hS hne
  obtain ⟨u, huS, hxu⟩ :=
    hx.2 (S.numericalFrobenius.toNat + m) (mem_of_numericalFrobenius_lt hS (by omega)) (by omega)
  exact numericalFrobenius_toNat_notMem hS hne ((by omega : u = S.numericalFrobenius.toNat) ▸ huS)

/-- Every numerical semigroup has finitely many pseudo-Frobenius numbers. -/
theorem finite_pseudoFrobenius (hS : S.IsNumericalSemigroup) : S.pseudoFrobenius.Finite := by
  by_cases htop : S = ⊤
  · subst htop; rw [pseudoFrobenius_top]; exact Set.finite_singleton (-1)
  · refine (hS.finite_numericalGaps.image ((↑) : ℕ → ℤ)).subset fun x hx ↦ ?_
    have hpos := pos_of_mem_pseudoFrobenius hS htop hx
    exact ⟨x.toNat, (mem_numericalGaps S).mpr fun hm ↦
      (mem_pseudoFrobenius_iff.mp hx).1 ⟨x.toNat, hm, by omega⟩, by omega⟩

variable (S)

/-- The set `BPF(S) ⊆ ℕ` of *big pseudo-Frobenius numbers* of `S`: `a ∈ PF(S)` with `F(S) < 2a`. -/
def bigPseudoFrobenius : Set ℕ :=
  {a : ℕ | (a : ℤ) ∈ S.pseudoFrobenius ∧ S.numericalFrobenius < 2 * (a : ℤ)}

/-- Exact defining formula for `AddSubmonoid.bigPseudoFrobenius`. -/
theorem bigPseudoFrobenius_def : S.bigPseudoFrobenius =
    {a : ℕ | (a : ℤ) ∈ S.pseudoFrobenius ∧ S.numericalFrobenius < 2 * (a : ℤ)} := by rfl

@[simp, grind =]
theorem mem_bigPseudoFrobenius_iff {S : AddSubmonoid ℕ} {a : ℕ} : a ∈ S.bigPseudoFrobenius ↔
    (a : ℤ) ∈ S.pseudoFrobenius ∧ S.numericalFrobenius < 2 * (a : ℤ) := Iff.rfl

/-- Every big pseudo-Frobenius number is a gap of `S`. -/
theorem bigPseudoFrobenius_subset_numericalGaps : S.bigPseudoFrobenius ⊆ S.numericalGaps :=
  fun _ ha ↦ (mem_numericalGaps S).mpr (mem_pseudoFrobenius_natCast_iff.mp ha.1).1

/-- Every numerical semigroup has finitely many big pseudo-Frobenius numbers. -/
theorem finite_bigPseudoFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.bigPseudoFrobenius.Finite :=
  hS.finite_numericalGaps.subset (bigPseudoFrobenius_subset_numericalGaps S)

/-- The full semigroup `⊤ : AddSubmonoid ℕ` has no big pseudo-Frobenius numbers. -/
theorem bigPseudoFrobenius_top : (⊤ : AddSubmonoid ℕ).bigPseudoFrobenius = ∅ :=
  Set.subset_empty_iff.mp ((bigPseudoFrobenius_subset_numericalGaps ⊤).trans_eq numericalGaps_top)

/-- For a proper numerical semigroup `S ≠ ⊤`, its Frobenius number lies in `BPF(S)`. -/
theorem numericalFrobenius_toNat_mem_bigPseudoFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    S.numericalFrobenius.toNat ∈ S.bigPseudoFrobenius := by
  have hf_nonneg := numericalFrobenius_nonneg hS hne
  have hf_pos : 0 < S.numericalFrobenius.toNat :=
    Nat.pos_of_ne_zero fun h0 ↦ numericalFrobenius_toNat_notMem hS hne (h0 ▸ S.zero_mem)
  rw [mem_bigPseudoFrobenius_iff, Int.toNat_of_nonneg hf_nonneg]
  exact ⟨numericalFrobenius_mem_pseudoFrobenius hS, by omega⟩

/-- The integer image of `BPF(S)` equals `{x ∈ PF(S) | F(S) < 2 * x}` for every `S`. -/
theorem image_natCast_bigPseudoFrobenius :
    ((↑) : ℕ → ℤ) '' S.bigPseudoFrobenius =
      {x ∈ S.pseudoFrobenius | S.numericalFrobenius < 2 * x} := by
  ext x; refine ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun ⟨hxPF, h2x⟩ ↦ ?_⟩
  have h1 := numericalFrobenius_add_one S
  refine ⟨x.toNat, ?_, by omega⟩
  rw [mem_bigPseudoFrobenius_iff, Int.toNat_of_nonneg (by omega)]; exact ⟨hxPF, h2x⟩

/-- The *candidate Frobenius set* `ξ_S(a) = {a + t | t : ℕ, a + t ∉ ⟨S, t⟩}`. -/
def irredFrobeniusCandidates (a : ℕ) : Set ℕ :=
  {b : ℕ | ∃ t : ℕ, b = a + t ∧ a + t ∉ closure (insert t (S : Set ℕ))}

/-- Exact defining formula for `AddSubmonoid.irredFrobeniusCandidates`. -/
theorem irredFrobeniusCandidates_def (a : ℕ) : S.irredFrobeniusCandidates a =
    {b : ℕ | ∃ t : ℕ, b = a + t ∧ a + t ∉ closure (insert t (S : Set ℕ))} := by rfl

@[simp, grind =]
theorem mem_irredFrobeniusCandidates_iff {S : AddSubmonoid ℕ} {a b : ℕ} :
    b ∈ S.irredFrobeniusCandidates a ↔
      ∃ t : ℕ, b = a + t ∧ a + t ∉ closure (insert t (S : Set ℕ)) := Iff.rfl

/-- Every gap `a ∉ S` belongs to its own candidate Frobenius set `ξ_S(a)`. -/
theorem self_mem_irredFrobeniusCandidates {S : AddSubmonoid ℕ} {a : ℕ} (ha : a ∉ S) :
    a ∈ S.irredFrobeniusCandidates a := by
  refine ⟨0, by omega, ?_⟩
  have hcl : closure (insert (0 : ℕ) (S : Set ℕ)) = S := by
    rw [Set.insert_eq_of_mem S.zero_mem, closure_eq]
  simpa [hcl] using ha

/-- Every candidate Frobenius set `ξ_S(a)` of a numerical semigroup `S` is finite. -/
theorem finite_irredFrobeniusCandidates {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (a : ℕ) : (S.irredFrobeniusCandidates a).Finite :=
  hS.finite_numericalGaps.subset fun _ ⟨t, hEq, hnot⟩ ↦
    (mem_numericalGaps S).mpr fun hm ↦ hnot (subset_closure (Set.mem_insert_of_mem t (hEq ▸ hm)))

/-- If `I ≥ S` is an irreducible numerical semigroup excluding `a` with `2 * a ≠ F(I)`, then
`F(I)` belongs to the candidate Frobenius set `ξ_S(a)`. -/
theorem numericalFrobenius_toNat_mem_irredFrobeniusCandidates {S I : AddSubmonoid ℕ}
    (hI : I.IsIrreducibleNumerical) (hSI : S ≤ I) {a : ℕ} (haI : a ∉ I)
    (hne : 2 * (a : ℤ) ≠ I.numericalFrobenius) :
    I.numericalFrobenius.toNat ∈ S.irredFrobeniusCandidates a := by
  have hIS := hI.isNumericalSemigroup
  have hItop : I ≠ ⊤ := fun htop ↦ haI (htop ▸ trivial)
  have hf_nonneg := numericalFrobenius_nonneg hIS hItop
  have hf_not := numericalFrobenius_toNat_notMem hIS hItop
  set b := I.numericalFrobenius.toNat
  have hb_eq : I.numericalFrobenius = b := (Int.toNat_of_nonneg hf_nonneg).symm
  have hab : a ≤ b := by have := le_numericalFrobenius_of_notMem hIS haI; omega
  have hcl_le : closure (insert (b - a) (S : Set ℕ)) ≤ I := closure_le.mpr
    (Set.insert_subset (sub_mem_of_isIrreducibleNumerical_nat hI hb_eq haI (by omega)) hSI)
  exact ⟨b - a, by omega, fun hmem ↦ hf_not ((by omega : a + (b - a) = b) ▸ hcl_le hmem)⟩

/-- The *Rosales–Branco lower-bound invariant* `h(S)`. -/
noncomputable def rosalesBrancoLowerBound : ℕ :=
  sInf {r : ℕ | ∃ f : S.bigPseudoFrobenius → ℕ,
    (∀ a : S.bigPseudoFrobenius, f a ∈ S.irredFrobeniusCandidates a.val) ∧
      (Set.range f).ncard = r}

/-- Exact defining formula for `AddSubmonoid.rosalesBrancoLowerBound`. -/
theorem rosalesBrancoLowerBound_def :
    S.rosalesBrancoLowerBound =
      sInf {r : ℕ | ∃ f : S.bigPseudoFrobenius → ℕ,
        (∀ a : S.bigPseudoFrobenius, f a ∈ S.irredFrobeniusCandidates a.val) ∧
          (Set.range f).ncard = r} := by rfl

/-- `rosalesBrancoLowerBound` is bounded above by `|(Set.range f)|` for any candidate choice `f`. -/
theorem rosalesBrancoLowerBound_le_ncard {S : AddSubmonoid ℕ} (f : S.bigPseudoFrobenius → ℕ)
    (hf : ∀ a : S.bigPseudoFrobenius, f a ∈ S.irredFrobeniusCandidates a.val) :
    S.rosalesBrancoLowerBound ≤ (Set.range f).ncard := Nat.sInf_le ⟨f, hf, rfl⟩

/-- Lower-bound characterization for `AddSubmonoid.rosalesBrancoLowerBound`. -/
theorem le_rosalesBrancoLowerBound_iff {S : AddSubmonoid ℕ} {k : ℕ} :
    k ≤ S.rosalesBrancoLowerBound ↔
      ∀ f : S.bigPseudoFrobenius → ℕ,
        (∀ a : S.bigPseudoFrobenius, f a ∈ S.irredFrobeniusCandidates a.val) →
          k ≤ (Set.range f).ncard := by
  refine ⟨fun hk f hf ↦ hk.trans (rosalesBrancoLowerBound_le_ncard f hf), fun hle ↦ ?_⟩
  have hne : {r : ℕ | ∃ f : S.bigPseudoFrobenius → ℕ,
      (∀ a : S.bigPseudoFrobenius, f a ∈ S.irredFrobeniusCandidates a.val) ∧
        (Set.range f).ncard = r}.Nonempty :=
    ⟨_, fun a ↦ a.val, fun a ↦ self_mem_irredFrobeniusCandidates
      ((mem_numericalGaps S).mp (bigPseudoFrobenius_subset_numericalGaps S a.property)), rfl⟩
  obtain ⟨f, hf, hcard⟩ := Nat.sInf_mem hne
  rw [rosalesBrancoLowerBound_def, ← hcard]; exact hle f hf

/-- Any finite subset `A ⊆ BPF(S)` with singleton candidate sets satisfies `A.card ≤ h(S)`. -/
theorem card_le_rosalesBrancoLowerBound_of_singleton_candidates {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {A : Finset ℕ} (hA : (A : Set ℕ) ⊆ S.bigPseudoFrobenius)
    (hsingle : ∀ a ∈ A, S.irredFrobeniusCandidates a = {a}) :
    A.card ≤ S.rosalesBrancoLowerBound := by
  rw [le_rosalesBrancoLowerBound_iff]; intro f hf
  have hsub : (A : Set ℕ) ⊆ Set.range f := fun a ha ↦
    ⟨⟨a, hA ha⟩, Set.mem_singleton_iff.mp (hsingle a ha ▸ hf ⟨a, hA ha⟩)⟩
  have : Finite S.bigPseudoFrobenius := (finite_bigPseudoFrobenius hS).to_subtype
  rw [← Set.ncard_coe_finset A]; exact Set.ncard_le_ncard hsub (Set.finite_range f)

/-- **Rosales–Branco upper bound (decomposition form)**: every numerical semigroup `S` admits a
finite irreducible decomposition of cardinality at most `|BPF(S)|`. -/
theorem exists_isIrreducibleDecomp_card_le_bigPseudoFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    ∃ ℱ : Finset (AddSubmonoid ℕ),
      S.IsIrreducibleDecomp ℱ ∧ ℱ.card ≤ S.bigPseudoFrobenius.ncard := by
  classical
  by_cases htop : S = ⊤
  · subst htop; exact ⟨∅, isIrreducibleDecomp_top_empty, by simp⟩
  · have hfin := finite_bigPseudoFrobenius hS
    have hle_tail : ∀ a : ℕ, S ≤ tailOverSemigroup S a := fun _ _ hx ↦ Or.inl hx
    have htail_frob : ∀ a : ℕ, a ∉ S → (tailOverSemigroup S a).numericalFrobenius = a :=
      fun a ha ↦ (numericalFrobenius_eq_natCast_iff _ a).mpr
        ⟨fun h ↦ h.elim ha (by omega), fun _ hk ↦ Or.inr hk⟩
    have htail_ne : ∀ a : ℕ, a ∉ S → tailOverSemigroup S a ≠ ⊤ := fun a ha hEq ↦ by
      have := htail_frob a ha; rw [hEq, numericalFrobenius_top] at this; omega
    let comp : ℕ → AddSubmonoid ℕ := fun a ↦
      if ha : a ∉ S then irredHullAux (hS.mono (hle_tail a)) (htail_ne a ha) else ⊤
    let ℱ : Finset (AddSubmonoid ℕ) := hfin.toFinset.image comp
    have hcomp_props : ∀ a : ℕ, a ∉ S →
        S ≤ comp a ∧ (comp a).IsIrreducibleNumerical ∧ (comp a).numericalFrobenius = a :=
      fun a ha ↦ by
        have hp := irredHullAux_props (hS.mono (hle_tail a)) (htail_ne a ha)
        rw [show comp a = irredHullAux (hS.mono (hle_tail a)) (htail_ne a ha) from dite_eq_left ha]
        exact ⟨(hle_tail a).trans hp.1, hp.2.2, hp.2.1.trans (htail_frob a ha)⟩
    have hS_le_inf : S ≤ ℱ.inf id := Finset.le_inf fun I hI ↦ by
      obtain ⟨a, haF, rfl⟩ := Finset.mem_image.mp hI
      exact (hcomp_props a ((mem_numericalGaps S).mp
        (bigPseudoFrobenius_subset_numericalGaps S (hfin.mem_toFinset.mp haF)))).1
    refine ⟨ℱ, ⟨fun I hI ↦ ?_, le_antisymm ?_ hS_le_inf⟩,
      Finset.card_image_le.trans_eq (Set.ncard_eq_toFinset_card _ hfin).symm⟩
    · obtain ⟨a, haF, rfl⟩ := Finset.mem_image.mp hI
      exact (hcomp_props a ((mem_numericalGaps S).mp
        (bigPseudoFrobenius_subset_numericalGaps S (hfin.mem_toFinset.mp haF)))).2.1
    · intro x hx; by_contra hxS
      have hAfin : {a : ℕ | a ∉ S ∧ ∃ s ∈ S, x + s = a}.Finite :=
        hS.finite_numericalGaps.subset fun _ ha ↦ (mem_numericalGaps S).mpr ha.1
      have hAne : hAfin.toFinset.Nonempty :=
        ⟨x, hAfin.mem_toFinset.mpr ⟨hxS, 0, S.zero_mem, by omega⟩⟩
      set p := hAfin.toFinset.max' hAne with hp_def
      obtain ⟨hpNot, s, hsS, hxs⟩ := hAfin.mem_toFinset.mp (Finset.max'_mem _ hAne)
      rw [← hp_def] at hpNot hxs
      have hpPF : (p : ℤ) ∈ S.pseudoFrobenius := mem_pseudoFrobenius_natCast_iff.mpr ⟨hpNot,
        fun t htS ht0 ↦ by
          by_contra hnot
          have := Finset.le_max' _ _
            (hAfin.mem_toFinset.mpr ⟨hnot, s + t, S.add_mem hsS htS, by omega⟩)
          omega⟩
      have hpU : p ∈ ℱ.inf id := hxs ▸ (ℱ.inf id).add_mem hx (hS_le_inf hsS)
      by_cases hbig : S.numericalFrobenius < 2 * (p : ℤ)
      · have hpMem := mem_finset_inf_iff.mp hpU (comp p)
          (Finset.mem_image_of_mem comp (hfin.mem_toFinset.mpr ⟨hpPF, hbig⟩))
        have ⟨_, hIrr, hFp⟩ := hcomp_props p hpNot
        have hne_p : comp p ≠ ⊤ := fun hEq ↦ by rw [hEq, numericalFrobenius_top] at hFp; omega
        exact ((by omega : (comp p).numericalFrobenius.toNat = p) ▸
          numericalFrobenius_toNat_notMem hIrr.isNumericalSemigroup hne_p) hpMem
      · set f := S.numericalFrobenius.toNat
        have hf_nonneg := numericalFrobenius_nonneg hS htop
        have hf_not := numericalFrobenius_toNat_notMem hS htop
        have hpIf := mem_finset_inf_iff.mp hpU (comp f) (Finset.mem_image_of_mem comp
          (hfin.mem_toFinset.mpr (numericalFrobenius_toNat_mem_bigPseudoFrobenius hS htop)))
        rw [show comp f = irredHullAux (hS.mono (hle_tail f)) (htail_ne f hf_not) from
          dite_eq_left hf_not] at hpIf
        have hTf := htail_frob f hf_not
        rcases hpIf with (hpS | hpGt) | ⟨hp2, _⟩
        · exact hpNot hpS
        · omega
        · rw [hTf] at hp2; omega

/-- Every numerical semigroup admits a finite irreducible decomposition. -/
theorem exists_isIrreducibleDecomp {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    ∃ ℱ : Finset (AddSubmonoid ℕ), S.IsIrreducibleDecomp ℱ :=
  let ⟨ℱ, hℱ, _⟩ := exists_isIrreducibleDecomp_card_le_bigPseudoFrobenius hS
  ⟨ℱ, hℱ⟩

/-- Every numerical semigroup attains `irredDecompNumber` via a finite irreducible decomposition. -/
theorem exists_isIrreducibleDecomp_card_eq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    ∃ ℱ : Finset (AddSubmonoid ℕ), S.IsIrreducibleDecomp ℱ ∧ ℱ.card = S.irredDecompNumber := by
  obtain ⟨ℱ₀, hℱ₀⟩ := exists_isIrreducibleDecomp hS
  exact Nat.sInf_mem
    (s := {r : ℕ | ∃ ℱ, S.IsIrreducibleDecomp ℱ ∧ ℱ.card = r}) ⟨ℱ₀.card, ℱ₀, hℱ₀, rfl⟩

/-- Lower-bound characterization for `AddSubmonoid.irredDecompNumber` on a numerical semigroup. -/
theorem le_irredDecompNumber_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {k : ℕ} :
    k ≤ S.irredDecompNumber ↔
      ∀ ℱ : Finset (AddSubmonoid ℕ), S.IsIrreducibleDecomp ℱ → k ≤ ℱ.card :=
  ⟨fun hk _ hℱ ↦ hk.trans (irredDecompNumber_le_card hℱ), fun hle ↦ by
    obtain ⟨ℱ, hℱ, hcard⟩ := exists_isIrreducibleDecomp_card_eq hS; exact hcard ▸ hle ℱ hℱ⟩

/-- Equality characterization for `AddSubmonoid.irredDecompNumber` on a numerical semigroup. -/
theorem irredDecompNumber_eq_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {k : ℕ} :
    S.irredDecompNumber = k ↔
      (∃ ℱ : Finset (AddSubmonoid ℕ), S.IsIrreducibleDecomp ℱ ∧ ℱ.card = k) ∧
        ∀ ℱ : Finset (AddSubmonoid ℕ), S.IsIrreducibleDecomp ℱ → k ≤ ℱ.card :=
  ⟨fun h ↦ h ▸ ⟨exists_isIrreducibleDecomp_card_eq hS, fun _ hℱ ↦ irredDecompNumber_le_card hℱ⟩,
    fun ⟨⟨_, hℱ, hcard⟩, hle⟩ ↦
      le_antisymm (hcard ▸ irredDecompNumber_le_card hℱ) ((le_irredDecompNumber_iff hS).mpr hle)⟩

/-- Every proper irreducible numerical semigroup has minimum decomposition number `1`. -/
theorem irredDecompNumber_eq_one_of_isIrreducible {S : AddSubmonoid ℕ}
    (hS : S.IsIrreducibleNumerical) (hne : S ≠ ⊤) : S.irredDecompNumber = 1 :=
  le_antisymm (by simpa using irredDecompNumber_le_card (isIrreducibleDecomp_singleton hS))
    ((le_irredDecompNumber_iff hS.isNumericalSemigroup).mpr fun _ hℱ ↦
      (hℱ.nonempty_of_ne_top hne).card_pos)

/-- **Rosales–Branco upper bound**: `S.irredDecompNumber ≤ S.bigPseudoFrobenius.ncard`. -/
theorem irredDecompNumber_le_bigPseudoFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : S.irredDecompNumber ≤ S.bigPseudoFrobenius.ncard := by
  obtain ⟨ℱ, hℱ, hcard⟩ := exists_isIrreducibleDecomp_card_le_bigPseudoFrobenius hS
  exact (irredDecompNumber_le_card hℱ).trans hcard

/-- **Rosales–Branco lower bound (decomposition form)**: every finite irreducible decomposition `ℱ`
of a numerical semigroup `S` satisfies `S.rosalesBrancoLowerBound ≤ ℱ.card`. -/
theorem rosalesBrancoLowerBound_le_card_of_isIrreducibleDecomp {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {ℱ : Finset (AddSubmonoid ℕ)} (hℱ : S.IsIrreducibleDecomp ℱ) :
    S.rosalesBrancoLowerBound ≤ ℱ.card := by
  classical
  have hex : ∀ a : S.bigPseudoFrobenius, ∃ I ∈ ℱ, a.val ∉ I := fun a ↦
    hℱ.exists_notMem ((mem_numericalGaps S).mp
      (bigPseudoFrobenius_subset_numericalGaps S a.property))
  let g : S.bigPseudoFrobenius → AddSubmonoid ℕ := fun a ↦ (hex a).choose
  let f : S.bigPseudoFrobenius → ℕ := fun a ↦ (g a).numericalFrobenius.toNat
  have hf_cand : ∀ a : S.bigPseudoFrobenius, f a ∈ S.irredFrobeniusCandidates a.val := fun a ↦ by
    have hmem : g a ∈ ℱ := (hex a).choose_spec.1
    have hanti : (g a).numericalFrobenius ≤ S.numericalFrobenius :=
      numericalFrobenius_anti hS (hℱ.le_of_mem hmem)
    have h2a : S.numericalFrobenius < 2 * (a.val : ℤ) :=
      (mem_bigPseudoFrobenius_iff.mp a.property).2
    exact numericalFrobenius_toNat_mem_irredFrobeniusCandidates
      (hℱ.isIrreducibleNumerical hmem) (hℱ.le_of_mem hmem) (hex a).choose_spec.2 (by omega)
  have hsub : Set.range f ⊆ (fun I : AddSubmonoid ℕ ↦ I.numericalFrobenius.toNat) '' (ℱ : Set _) :=
    fun _ ⟨a, ha⟩ ↦ ⟨g a, (hex a).choose_spec.1, ha⟩
  calc S.rosalesBrancoLowerBound ≤ (Set.range f).ncard := rosalesBrancoLowerBound_le_ncard f hf_cand
    _ ≤ ((fun I : AddSubmonoid ℕ ↦ I.numericalFrobenius.toNat) '' (ℱ : Set _)).ncard :=
      Set.ncard_le_ncard hsub (ℱ.finite_toSet.image _)
    _ ≤ (ℱ : Set (AddSubmonoid ℕ)).ncard := Set.ncard_image_le ℱ.finite_toSet
    _ = ℱ.card := Set.ncard_coe_finset ℱ

/-- **Rosales–Branco lower bound**: `S.rosalesBrancoLowerBound ≤ S.irredDecompNumber`. -/
theorem rosalesBrancoLowerBound_le_irredDecompNumber {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : S.rosalesBrancoLowerBound ≤ S.irredDecompNumber :=
  (le_irredDecompNumber_iff hS).mpr fun _ hℱ ↦
    rosalesBrancoLowerBound_le_card_of_isIrreducibleDecomp hS hℱ

end PseudoFrobeniusAndBounds

/-! ### Concrete decomposition-number witnesses -/

section Examples

private lemma one_notMem_closure_two_three : (1 : ℕ) ∉ closure ({2, 3} : Set ℕ) := by
  rw [mem_closure_pair]
  rintro ⟨a, b, hab⟩
  simp only [smul_eq_mul] at hab
  omega

/-- The semigroup `⟨2, 3⟩` has minimum irreducible decomposition number `1`. -/
theorem irredDecompNumber_closure_two_three : (closure ({2, 3} : Set ℕ)).irredDecompNumber = 1 :=
  irredDecompNumber_eq_one_of_isIrreducible isIrreducibleNumerical_closure_two_three
    fun htop ↦ one_notMem_closure_two_three (htop ▸ trivial)

private lemma one_notMem_closure_three_four_five : (1 : ℕ) ∉ closure ({3, 4, 5} : Set ℕ) := by
  intro hn
  have hge : 1 = 0 ∨ 3 ≤ 1 := by
    refine closure_induction (motive := fun x _ ↦ x = 0 ∨ 3 ≤ x) ?_ (Or.inl rfl) ?_ hn
    · rintro m (rfl | rfl | rfl) <;> omega
    · rintro _ _ _ _ (rfl | ha) (rfl | hb) <;> omega
  omega

/-- The semigroup `⟨3, 4, 5⟩` has minimum irreducible decomposition number `1`. -/
theorem irredDecompNumber_closure_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).irredDecompNumber = 1 :=
  irredDecompNumber_eq_one_of_isIrreducible isIrreducibleNumerical_closure_three_four_five
    fun htop ↦ one_notMem_closure_three_four_five (htop ▸ trivial)

private lemma mem_closure_four_six_seven_nine_aux (n : ℕ) :
    n ∈ closure ({4, 6, 7, 9} : Set ℕ) ↔ n = 0 ∨ n = 4 ∨ 6 ≤ n := by
  constructor
  · intro hn; refine closure_induction ?_ (Or.inl rfl) ?_ hn
    · rintro m (rfl | rfl | rfl | rfl) <;> omega
    · rintro _ _ _ _ ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb <;> omega
  · intro hn; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases hn with rfl | rfl | hge
      · exact zero_mem _
      · exact subset_closure (by simp)
      · by_cases hlt : n < 10
        · interval_cases n
          · exact subset_closure (by simp)
          · exact subset_closure (by simp)
          · exact (by omega : 4 + 4 = 8) ▸
              add_mem (subset_closure (by simp)) (subset_closure (by simp))
          · exact subset_closure (by simp)
        · exact (by omega : n - 4 + 4 = n) ▸
            add_mem (ih (n - 4) (by omega) (Or.inr (Or.inr (by omega)))) (subset_closure (by simp))

/-- The reducible numerical semigroup `⟨4, 6, 7, 9⟩` has minimum irreducible decomposition
number `2`. -/
theorem irredDecompNumber_closure_four_six_seven_nine :
    (closure ({4, 6, 7, 9} : Set ℕ)).irredDecompNumber = 2 := by
  have hS := (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨6, fun n hn ↦ (mem_closure_four_six_seven_nine_aux n).mpr (Or.inr (Or.inr hn))⟩
  have hF : (closure ({4, 6, 7, 9} : Set ℕ)).numericalFrobenius = 5 :=
    (numericalFrobenius_eq_natCast_iff _ 5).mpr ⟨by simp [mem_closure_four_six_seven_nine_aux],
      fun _ hk ↦ (mem_closure_four_six_seven_nine_aux _).mpr (Or.inr (Or.inr (by omega)))⟩
  have hne : closure ({4, 6, 7, 9} : Set ℕ) ≠ ⊤ := fun htop ↦ by
    have := (mem_closure_four_six_seven_nine_aux 1).mp (htop ▸ trivial); omega
  have hBPF : (closure ({4, 6, 7, 9} : Set ℕ)).bigPseudoFrobenius = {3, 5} := by
    ext a; rw [mem_bigPseudoFrobenius_iff, mem_pseudoFrobenius_natCast_iff, hF]
    simp only [mem_closure_four_six_seven_nine_aux, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨hnot, _⟩, h2a⟩ ↦ by omega, ?_⟩
    rintro (rfl | rfl) <;> exact ⟨⟨by omega, fun s hs hs0 ↦ by omega⟩, by omega⟩
  refine le_antisymm ((irredDecompNumber_le_bigPseudoFrobenius hS).trans (by rw [hBPF]; simp))
    ((le_irredDecompNumber_iff hS).mpr fun ℱ hℱ ↦ ?_)
  have hpos : 1 ≤ ℱ.card := (hℱ.nonempty_of_ne_top hne).card_pos
  by_contra hlt
  obtain ⟨I, rfl⟩ := Finset.card_eq_one.mp (by omega : ℱ.card = 1)
  exact not_isIrreducibleNumerical_closure_four_six_seven_nine
    ((by simpa using hℱ.inf_eq : I = _) ▸ hℱ.isIrreducibleNumerical (Finset.mem_singleton_self I))

end Examples

end AddSubmonoid
