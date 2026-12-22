module

public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius
public import PaperLib.NumberTheory.NumericalSemigroup.Varieties

/-!
# Almost Symmetric Numerical Semigroups

This module formalizes Barucci–Fröberg almost symmetric numerical semigroups `S : AddSubmonoid ℕ`
(`S.IsAlmostSymmetricNumerical`), Nari's universal inequality `2 * n(S) + t(S) ≤ c(S) + 1`, the
exact equality characterization of almost symmetry, the reduction to symmetric numerical semigroups
at type `t(S) = 1`, the invariants and almost symmetry of half-line semigroups `deltaSemigroup F`,
and concrete positive and negative benchmark witnesses.

## Main declarations

- `AddSubmonoid.IsAlmostSymmetricNumerical`, `AddSubmonoid.isAlmostSymmetricNumerical_def`,
  `AddSubmonoid.isAlmostSymmetricNumerical_iff`, `AddSubmonoid.isAlmostSymmetricNumerical_iff_nat`,
  `AddSubmonoid.isAlmostSymmetricNumerical_top`,
  `AddSubmonoid.IsSymmetricNumerical.isAlmostSymmetricNumerical`: definition, natural-number gap
  form, `⊤`, and symmetry implication.
- `AddSubmonoid.two_mul_sporadicCount_add_numericalType_le`,
  `AddSubmonoid.two_mul_sporadicCount_add_numericalType_le_add_two`: Nari's universal inequality
  for all numerical semigroups (including `⊤`).
- `AddSubmonoid.isAlmostSymmetricNumerical_iff_eq`,
  `AddSubmonoid.IsAlmostSymmetricNumerical.two_mul_sporadicCount_add_numericalType`,
  `AddSubmonoid.IsAlmostSymmetricNumerical.two_mul_sporadicCount_add_numericalType_eq_add_two`,
  `AddSubmonoid.IsSymmetricNumerical.numericalType_eq_one`,
  `AddSubmonoid.isSymmetricNumerical_iff_isAlmostSymmetricNumerical_and_numericalType_eq_one`:
  Nari's equality characterization and symmetry-at-type-one equivalence.
- `AddSubmonoid.pseudoFrobeniusSet_deltaSemigroup`,
  `AddSubmonoid.numericalType_deltaSemigroup`, `AddSubmonoid.sporadicSet_deltaSemigroup`,
  `AddSubmonoid.sporadicCount_deltaSemigroup`,
  `AddSubmonoid.isAlmostSymmetricNumerical_deltaSemigroup`: invariants and almost symmetry of
  `deltaSemigroup F`.
- `AddSubmonoid.isAlmostSymmetricNumerical_closure_three_four_five`,
  `AddSubmonoid.isAlmostSymmetricNumerical_closure_three_five_seven`,
  `AddSubmonoid.not_isAlmostSymmetricNumerical_closure_three_seven_eight`,
  `AddSubmonoid.not_isAlmostSymmetricNumerical_closure_two_four`: concrete positive and negative
  witnesses.

## References

* Marco D'Anna, Alessio Moscariello, *Bounds for invariants of numerical semigroups and Wilf's
  Conjecture*, arXiv:2208.14090 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AddSubmonoid

section AlmostSymmetricDef

variable (S : AddSubmonoid ℕ)

/-- An additive submonoid `S ≤ ℕ` is an *almost symmetric numerical semigroup* if `S` is a
numerical semigroup and for every `x : ℤ` not in `S`, either `S.numericalFrobenius - x ∈ S` or
both `x` and `S.numericalFrobenius - x` belong to `S.pseudoFrobeniusSet`. -/
def IsAlmostSymmetricNumerical : Prop :=
  S.IsNumericalSemigroup ∧
    ∀ x : ℤ, (∀ s ∈ S, (s : ℤ) ≠ x) →
      (∃ s ∈ S, (s : ℤ) = S.numericalFrobenius - x) ∨
        (x ∈ S.pseudoFrobeniusSet ∧ S.numericalFrobenius - x ∈ S.pseudoFrobeniusSet)

/-- Definitional unfolding of `AddSubmonoid.IsAlmostSymmetricNumerical`. -/
theorem isAlmostSymmetricNumerical_def :
    S.IsAlmostSymmetricNumerical =
      (S.IsNumericalSemigroup ∧
        ∀ x : ℤ, (∀ s ∈ S, (s : ℤ) ≠ x) →
          (∃ s ∈ S, (s : ℤ) = S.numericalFrobenius - x) ∨
            (x ∈ S.pseudoFrobeniusSet ∧ S.numericalFrobenius - x ∈ S.pseudoFrobeniusSet)) :=
  rfl

/-- Characterization of `AddSubmonoid.IsAlmostSymmetricNumerical`. -/
@[grind =]
theorem isAlmostSymmetricNumerical_iff :
    S.IsAlmostSymmetricNumerical ↔
      S.IsNumericalSemigroup ∧
        ∀ x : ℤ, (∀ s ∈ S, (s : ℤ) ≠ x) →
          (∃ s ∈ S, (s : ℤ) = S.numericalFrobenius - x) ∨
            (x ∈ S.pseudoFrobeniusSet ∧ S.numericalFrobenius - x ∈ S.pseudoFrobeniusSet) :=
  Iff.rfl

/-- The full semigroup `⊤ : AddSubmonoid ℕ` is almost symmetric. -/
@[simp]
theorem isAlmostSymmetricNumerical_top : (⊤ : AddSubmonoid ℕ).IsAlmostSymmetricNumerical := by
  rw [isAlmostSymmetricNumerical_iff]
  refine ⟨isNumericalSemigroup_top, fun x hx ↦ Or.inl ?_⟩
  have hxneg : x < 0 := by
    by_contra! hge
    exact hx x.toNat trivial (Int.toNat_of_nonneg hge)
  rw [numericalFrobenius_top]
  exact ⟨(-1 - x).toNat, trivial, by omega⟩

variable {S}

/-- Natural-number gap characterization of almost symmetry for a numerical semigroup `S`: every
gap `x < S.numericalConductor` satisfies either `S.numericalConductor - 1 - x ∈ S` or both `x`
and `S.numericalConductor - 1 - x` lie in `S.pseudoFrobeniusSet`. -/
theorem isAlmostSymmetricNumerical_iff_nat (hS : S.IsNumericalSemigroup) :
    S.IsAlmostSymmetricNumerical ↔
      ∀ x < S.numericalConductor, x ∉ S →
        (S.numericalConductor - 1 - x ∈ S ∨
          ((x : ℤ) ∈ S.pseudoFrobeniusSet ∧
            ((S.numericalConductor - 1 - x : ℕ) : ℤ) ∈ S.pseudoFrobeniusSet)) := by
  by_cases htop : S = ⊤
  · subst htop
    simp
  · have hadd := numericalFrobenius_add_one S
    have hcpos := numericalConductor_pos hS htop
    rw [isAlmostSymmetricNumerical_iff]
    constructor
    · rintro ⟨_, h⟩ x hxlt hxnot
      have hcast : ((S.numericalConductor - 1 - x : ℕ) : ℤ) = S.numericalFrobenius - (x : ℤ) := by
        omega
      rcases h (x : ℤ) (fun s hs heq ↦ hxnot ((by omega : x = s) ▸ hs)) with
        ⟨s, hs, hseq⟩ | ⟨hxpf, hfxpf⟩
      · exact Or.inl ((by omega : S.numericalConductor - 1 - x = s) ▸ hs)
      · exact Or.inr ⟨hxpf, hcast ▸ hfxpf⟩
    · intro h
      refine ⟨hS, fun x hxnot ↦ ?_⟩
      rcases lt_or_ge x 0 with hxneg | hxnonneg
      · refine Or.inl ⟨(S.numericalFrobenius - x).toNat, ?_, ?_⟩
        · exact mem_of_numericalConductor_le hS (by omega)
        · exact Int.toNat_of_nonneg (by omega)
      · have hn_eq : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hxnonneg
        have hn_not : x.toNat ∉ S := fun hnS ↦ hxnot x.toNat hnS hn_eq
        have hn_lt : x.toNat < S.numericalConductor := by
          by_contra! hge
          exact hn_not (mem_of_numericalConductor_le hS hge)
        have hcast :
            ((S.numericalConductor - 1 - x.toNat : ℕ) : ℤ) = S.numericalFrobenius - x := by
          omega
        rcases h x.toNat hn_lt hn_not with hmem | ⟨h1, h2⟩
        · exact Or.inl ⟨S.numericalConductor - 1 - x.toNat, hmem, hcast⟩
        · exact Or.inr ⟨hn_eq ▸ h1, hcast ▸ h2⟩

/-- Every symmetric numerical semigroup is almost symmetric. -/
theorem IsSymmetricNumerical.isAlmostSymmetricNumerical {S : AddSubmonoid ℕ}
    (h : S.IsSymmetricNumerical) : S.IsAlmostSymmetricNumerical := by
  have hS : S.IsNumericalSemigroup := ((isSymmetricNumerical_iff S).mp h).1
  rw [isAlmostSymmetricNumerical_iff_nat hS]
  intro x hxlt hxnot
  have hiff := (isSymmetricNumerical_iff_forall_mem_iff_notMem hS).mp h x hxlt
  refine Or.inl ?_
  by_contra hnot
  exact hxnot (hiff.mpr hnot)

end AlmostSymmetricDef

section NariInequalityAndCharacterization

private def natPseudoFrobenius (S : AddSubmonoid ℕ) : Set ℕ :=
  {g : ℕ | (g : ℤ) ∈ S.pseudoFrobeniusSet}

private lemma mem_natPseudoFrobenius_iff {S : AddSubmonoid ℕ} {g : ℕ} :
    g ∈ natPseudoFrobenius S ↔ (g : ℤ) ∈ S.pseudoFrobeniusSet :=
  Iff.rfl

private lemma natPseudoFrobenius_subset_numericalGaps (S : AddSubmonoid ℕ) :
    natPseudoFrobenius S ⊆ S.numericalGaps := by
  intro g hg
  rw [mem_natPseudoFrobenius_iff, mem_pseudoFrobeniusSet_iff] at hg
  rw [mem_numericalGaps]
  intro hgS
  exact hg.1 g hgS rfl

private lemma natPseudoFrobenius_ncard_eq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : (natPseudoFrobenius S).ncard = S.numericalType := by
  have himg : (Nat.cast '' natPseudoFrobenius S : Set ℤ) = S.pseudoFrobeniusSet := by
    ext x
    rw [Set.mem_image]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hx
      have hxpos := pos_of_mem_pseudoFrobeniusSet hS hne hx
      refine ⟨x.toNat, ?_, Int.toNat_of_nonneg hxpos.le⟩
      rw [mem_natPseudoFrobenius_iff, Int.toNat_of_nonneg hxpos.le]
      exact hx
  rw [numericalType_def, ← himg, Set.ncard_image_of_injective _ Nat.cast_injective]

private lemma sporadicSet_sdiff_zero_ncard_add_one {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (S.sporadicSet \ {0}).ncard + 1 = S.sporadicCount := by
  have hcpos := numericalConductor_pos hS hne
  have h0_mem : 0 ∈ S.sporadicSet := (mem_sporadicSet_iff).mpr ⟨S.zero_mem, hcpos⟩
  have h0_not : 0 ∉ S.sporadicSet \ {0} := fun h ↦ h.2 rfl
  have hins : insert 0 (S.sporadicSet \ {0}) = S.sporadicSet := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem h0_mem]
  have hfin : (S.sporadicSet \ {0}).Finite := (finite_sporadicSet S).subset Set.sdiff_subset
  have hcard : S.sporadicSet.ncard = (S.sporadicSet \ {0}).ncard + 1 := by
    conv_lhs => rw [← hins]
    exact Set.ncard_insert_of_notMem h0_not hfin
  rw [sporadicCount_def, hcard]

private lemma reflection_sdiff_zero_subset_numericalGaps {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (fun a : ℕ ↦ S.numericalConductor - 1 - a) '' (S.sporadicSet \ {0}) ⊆ S.numericalGaps := by
  rintro _ ⟨a, ha, rfl⟩
  have ha_sp : a ∈ (S : Set ℕ) ∩ Set.Iio S.numericalConductor := by
    rw [← sporadicSet_def]
    exact ha.1
  exact mapsTo_sub_numericalConductor_sub_one hS hne ha_sp

private lemma disjoint_natPseudoFrobenius_reflection {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    Disjoint (natPseudoFrobenius S)
      ((fun a : ℕ ↦ S.numericalConductor - 1 - a) '' (S.sporadicSet \ {0})) := by
  rw [Set.disjoint_left]
  rintro g hg ⟨a, ⟨ha_sp, ha0⟩, hag⟩
  rw [mem_sporadicSet_iff] at ha_sp
  rw [mem_natPseudoFrobenius_iff, mem_pseudoFrobeniusSet_iff] at hg
  have ha_ne0 : a ≠ 0 := by simpa [Set.mem_singleton_iff] using ha0
  have hcpos := numericalConductor_pos hS hne
  dsimp only at hag
  obtain ⟨t, htS, hteq⟩ := hg.2 a ha_sp.1 ha_ne0
  have htc : t = S.numericalConductor - 1 := by omega
  exact numericalConductor_sub_one_notMem hcpos.ne' (htc ▸ htS)

private lemma nari_gap_partition_summary {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) :
    2 * S.sporadicCount + S.numericalType ≤ S.numericalConductor + 1 ∧
      (2 * S.sporadicCount + S.numericalType = S.numericalConductor + 1 ↔
        natPseudoFrobenius S ∪
          (fun a : ℕ ↦ S.numericalConductor - 1 - a) '' (S.sporadicSet \ {0}) =
          S.numericalGaps) := by
  let P : Set ℕ := natPseudoFrobenius S
  let R : Set ℕ := (fun a : ℕ ↦ S.numericalConductor - 1 - a) '' (S.sporadicSet \ {0})
  have hPsub : P ⊆ S.numericalGaps := natPseudoFrobenius_subset_numericalGaps S
  have hRsub : R ⊆ S.numericalGaps := reflection_sdiff_zero_subset_numericalGaps hS hne
  have hUsub : P ∪ R ⊆ S.numericalGaps := Set.union_subset hPsub hRsub
  have hPfin : P.Finite := hS.finite_numericalGaps.subset hPsub
  have hRfin : R.Finite := hS.finite_numericalGaps.subset hRsub
  have hdisj : Disjoint P R := disjoint_natPseudoFrobenius_reflection hS hne
  have hinj : Set.InjOn (fun a : ℕ ↦ S.numericalConductor - 1 - a) (S.sporadicSet \ {0}) := by
    refine (injOn_sub_numericalConductor_sub_one hS hne).mono fun a ha ↦ ?_
    rw [← sporadicSet_def]
    exact ha.1
  have hRcard : R.ncard + 1 = S.sporadicCount := by
    rw [show R.ncard = (S.sporadicSet \ {0}).ncard from hinj.ncard_image]
    exact sporadicSet_sdiff_zero_ncard_add_one hS hne
  have hPcard : P.ncard = S.numericalType := natPseudoFrobenius_ncard_eq hS hne
  have hUcard : (P ∪ R).ncard = P.ncard + R.ncard := Set.ncard_union_eq hdisj hPfin hRfin
  have hle_gaps : (P ∪ R).ncard ≤ S.numericalGaps.ncard :=
    Set.ncard_le_ncard hUsub hS.finite_numericalGaps
  have hpart := numericalGenus_add_sporadicCount hS
  have hgen := numericalGenus_def S
  refine ⟨by omega, ?_⟩
  constructor
  · intro heq
    have hcard_ge : S.numericalGaps.ncard ≤ (P ∪ R).ncard := by omega
    exact Set.eq_of_subset_of_ncard_le hUsub hcard_ge hS.finite_numericalGaps
  · intro hUeq
    have hcard_eq : (P ∪ R).ncard = S.numericalGaps.ncard := congrArg Set.ncard hUeq
    omega

/-- **Nari's universal inequality**: every numerical semigroup `S` (including `⊤`) satisfies
`2 * S.sporadicCount + S.numericalType ≤ S.numericalConductor + 1`. -/
theorem two_mul_sporadicCount_add_numericalType_le {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    2 * S.sporadicCount + S.numericalType ≤ S.numericalConductor + 1 := by
  by_cases htop : S = ⊤
  · subst htop
    simp
  · exact (nari_gap_partition_summary hS htop).1

/-- Integer Frobenius form of **Nari's universal inequality**: every numerical semigroup `S`
satisfies `2 * (S.sporadicCount : ℤ) + S.numericalType ≤ S.numericalFrobenius + 2`. -/
theorem two_mul_sporadicCount_add_numericalType_le_add_two {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    2 * (S.sporadicCount : ℤ) + S.numericalType ≤ S.numericalFrobenius + 2 := by
  have hle := two_mul_sporadicCount_add_numericalType_le hS
  have hadd := numericalFrobenius_add_one S
  omega

/-- **Nari's equality characterization**: a numerical semigroup `S` is almost symmetric if and only
if `2 * S.sporadicCount + S.numericalType = S.numericalConductor + 1`. -/
theorem isAlmostSymmetricNumerical_iff_eq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.IsAlmostSymmetricNumerical ↔
      2 * S.sporadicCount + S.numericalType = S.numericalConductor + 1 := by
  by_cases htop : S = ⊤
  · subst htop
    simp
  · have hsum := (nari_gap_partition_summary hS htop).2
    rw [hsum, isAlmostSymmetricNumerical_iff_nat hS]
    have hadd := numericalFrobenius_add_one S
    have hcpos := numericalConductor_pos hS htop
    constructor
    · intro h
      apply Set.Subset.antisymm
      · exact Set.union_subset (natPseudoFrobenius_subset_numericalGaps S)
          (reflection_sdiff_zero_subset_numericalGaps hS htop)
      · intro g hg
        have hg_not : g ∉ S := (mem_numericalGaps S).mp hg
        have hg_lt : g < S.numericalConductor := numericalGaps_subset_Iio_numericalConductor hS hg
        have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ hg_not (h0 ▸ S.zero_mem)
        rcases h g hg_lt hg_not with hmem | ⟨hgpf, _⟩
        · rcases eq_or_ne (S.numericalConductor - 1 - g) 0 with h0 | hne0
          · have hgf : (g : ℤ) = S.numericalFrobenius := by omega
            refine Or.inl ?_
            rw [mem_natPseudoFrobenius_iff, hgf]
            exact numericalFrobenius_mem_pseudoFrobeniusSet hS
          · refine Or.inr ⟨S.numericalConductor - 1 - g, ?_, by dsimp only; omega⟩
            refine ⟨(mem_sporadicSet_iff).mpr ⟨hmem, by omega⟩, ?_⟩
            simpa [Set.mem_singleton_iff] using hne0
        · exact Or.inl hgpf
    · intro hUeq x hxlt hxnot
      have hx_gap : x ∈ S.numericalGaps := (mem_numericalGaps S).mpr hxnot
      have hx_pos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ hxnot (h0 ▸ S.zero_mem)
      let y := S.numericalConductor - 1 - x
      by_cases hyS : y ∈ S
      · exact Or.inl hyS
      · have hy_lt : y < S.numericalConductor := by omega
        have hy_gap : y ∈ S.numericalGaps := (mem_numericalGaps S).mpr hyS
        have hx_in : x ∈ natPseudoFrobenius S ∪
            (fun a : ℕ ↦ S.numericalConductor - 1 - a) '' (S.sporadicSet \ {0}) :=
          hUeq ▸ hx_gap
        have hy_in : y ∈ natPseudoFrobenius S ∪
            (fun a : ℕ ↦ S.numericalConductor - 1 - a) '' (S.sporadicSet \ {0}) :=
          hUeq ▸ hy_gap
        have hxpf : (x : ℤ) ∈ S.pseudoFrobeniusSet := by
          rcases hx_in with hx1 | ⟨a, ⟨ha_sp, _⟩, hax⟩
          · exact hx1
          · rw [mem_sporadicSet_iff] at ha_sp
            have hay : a = y := by dsimp only at hax; omega
            exact (hyS (hay ▸ ha_sp.1)).elim
        have hypf : (y : ℤ) ∈ S.pseudoFrobeniusSet := by
          rcases hy_in with hy1 | ⟨a, ⟨ha_sp, _⟩, hay⟩
          · exact hy1
          · rw [mem_sporadicSet_iff] at ha_sp
            have hax : a = x := by dsimp only at hay; omega
            exact (hxnot (hax ▸ ha_sp.1)).elim
        exact Or.inr ⟨hxpf, hypf⟩

/-- Projection from `IsAlmostSymmetricNumerical` to Nari's equality
`2 * S.sporadicCount + S.numericalType = S.numericalConductor + 1`. -/
theorem IsAlmostSymmetricNumerical.two_mul_sporadicCount_add_numericalType {S : AddSubmonoid ℕ}
    (h : S.IsAlmostSymmetricNumerical) :
    2 * S.sporadicCount + S.numericalType = S.numericalConductor + 1 :=
  (isAlmostSymmetricNumerical_iff_eq ((isAlmostSymmetricNumerical_iff S).mp h).1).mp h

/-- Integer Frobenius form of Nari's equality for an almost symmetric numerical semigroup:
`2 * (S.sporadicCount : ℤ) + S.numericalType = S.numericalFrobenius + 2`. -/
theorem IsAlmostSymmetricNumerical.two_mul_sporadicCount_add_numericalType_eq_add_two
    {S : AddSubmonoid ℕ} (h : S.IsAlmostSymmetricNumerical) :
    2 * (S.sporadicCount : ℤ) + S.numericalType = S.numericalFrobenius + 2 := by
  have heq := h.two_mul_sporadicCount_add_numericalType
  have hadd := numericalFrobenius_add_one S
  omega

/-- Every symmetric numerical semigroup has type `1` (`S.numericalType = 1`). -/
theorem IsSymmetricNumerical.numericalType_eq_one {S : AddSubmonoid ℕ}
    (h : S.IsSymmetricNumerical) : S.numericalType = 1 := by
  obtain ⟨hS, hsym⟩ := (isSymmetricNumerical_iff S).mp h
  have hpart := numericalGenus_add_sporadicCount hS
  have hle := two_mul_sporadicCount_add_numericalType_le hS
  have hpos := numericalType_pos hS
  omega

/-- A numerical semigroup `S` is symmetric if and only if it is almost symmetric and has type
`1`. -/
theorem isSymmetricNumerical_iff_isAlmostSymmetricNumerical_and_numericalType_eq_one
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.IsSymmetricNumerical ↔ S.IsAlmostSymmetricNumerical ∧ S.numericalType = 1 := by
  constructor
  · intro h
    exact ⟨h.isAlmostSymmetricNumerical, h.numericalType_eq_one⟩
  · rintro ⟨has, ht1⟩
    have heq := has.two_mul_sporadicCount_add_numericalType
    have hpart := numericalGenus_add_sporadicCount hS
    exact (isSymmetricNumerical_iff S).mpr ⟨hS, by omega⟩

end NariInequalityAndCharacterization

section DeltaSemigroupAlmostSymmetric

private lemma pseudoFrobeniusSet_deltaSemigroup_eq_Icc {F : ℕ} (hF : 0 < F) :
    (deltaSemigroup F).pseudoFrobeniusSet = Set.Icc (1 : ℤ) F := by
  have hne : deltaSemigroup F ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : ℕ) ∈ deltaSemigroup F := htop ▸ trivial
    rw [mem_deltaSemigroup_iff] at h1
    omega
  ext x
  rw [mem_pseudoFrobeniusSet_iff, Set.mem_Icc]
  constructor
  · intro hx
    have hxpos := pos_of_mem_pseudoFrobeniusSet (isNumericalSemigroup_deltaSemigroup F) hne hx
    have hxle :=
      le_numericalFrobenius_of_mem_pseudoFrobeniusSet (isNumericalSemigroup_deltaSemigroup F) hx
    rw [numericalFrobenius_deltaSemigroup hF] at hxle
    exact ⟨by omega, hxle⟩
  · rintro ⟨hx1, hxF⟩
    refine ⟨fun s hs heq ↦ ?_, fun s hs hs0 ↦ ?_⟩
    · rw [mem_deltaSemigroup_iff] at hs
      omega
    · rw [mem_deltaSemigroup_iff] at hs
      exact ⟨(x + s).toNat, mem_deltaSemigroup_iff.mpr (Or.inr (by omega)), by omega⟩

/-- For `0 < F`, the pseudo-Frobenius set of `deltaSemigroup F` is `Int.cast '' Set.Icc 1 F`
(i.e. `{1, ..., F}` in `ℤ`). -/
theorem pseudoFrobeniusSet_deltaSemigroup {F : ℕ} (hF : 0 < F) :
    (deltaSemigroup F).pseudoFrobeniusSet = Int.cast '' Set.Icc 1 F := by
  rw [pseudoFrobeniusSet_deltaSemigroup_eq_Icc hF]
  ext x
  simp only [Set.mem_image, Set.mem_Icc, Int.cast_id]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩

/-- For `0 < F`, the type of `deltaSemigroup F` is `F`. -/
theorem numericalType_deltaSemigroup {F : ℕ} (hF : 0 < F) :
    (deltaSemigroup F).numericalType = F := by
  rw [numericalType_def, pseudoFrobeniusSet_deltaSemigroup_eq_Icc hF]
  have hnat : Set.Icc (1 : ℤ) F = Nat.cast '' Set.Icc (1 : ℕ) F := by
    ext x
    simp only [Set.mem_Icc, Set.mem_image]
    exact ⟨fun hx ↦ ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨n, hn, hnx⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hnat, Set.ncard_image_of_injective _ Nat.cast_injective, ← Finset.coe_Icc,
    Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- The sporadic set of `deltaSemigroup F` is `∅` when `F = 0` and `{0}` when `F ≠ 0`. -/
theorem sporadicSet_deltaSemigroup (F : ℕ) :
    (deltaSemigroup F).sporadicSet = if F = 0 then ∅ else {0} := by
  split_ifs with hF
  · subst hF
    rw [deltaSemigroup_zero, sporadicSet_top]
  · have hFpos : 0 < F := Nat.pos_of_ne_zero hF
    have hc : (deltaSemigroup F).numericalConductor = F + 1 := by
      have h1 := numericalFrobenius_add_one (deltaSemigroup F)
      rw [numericalFrobenius_deltaSemigroup hFpos] at h1
      omega
    ext s
    rw [mem_sporadicSet_iff, mem_deltaSemigroup_iff, hc, Set.mem_singleton_iff]
    omega

/-- The sporadic count of `deltaSemigroup F` is `0` when `F = 0` and `1` when `F ≠ 0`. -/
theorem sporadicCount_deltaSemigroup (F : ℕ) :
    (deltaSemigroup F).sporadicCount = if F = 0 then 0 else 1 := by
  rw [sporadicCount_def, sporadicSet_deltaSemigroup]
  split_ifs <;> simp

/-- Every half-line semigroup `deltaSemigroup F` is almost symmetric. -/
theorem isAlmostSymmetricNumerical_deltaSemigroup (F : ℕ) :
    (deltaSemigroup F).IsAlmostSymmetricNumerical := by
  rcases eq_or_ne F 0 with rfl | hF
  · rw [deltaSemigroup_zero]
    exact isAlmostSymmetricNumerical_top
  · have hFpos : 0 < F := Nat.pos_of_ne_zero hF
    rw [isAlmostSymmetricNumerical_iff_eq (isNumericalSemigroup_deltaSemigroup F),
      sporadicCount_deltaSemigroup, numericalType_deltaSemigroup hFpos]
    have h1 := numericalFrobenius_add_one (deltaSemigroup F)
    rw [numericalFrobenius_deltaSemigroup hFpos] at h1
    split_ifs <;> omega

end DeltaSemigroupAlmostSymmetric

section Witnesses

private lemma mem_closure_three_five_seven_iff {n : ℕ} :
    n ∈ closure ({3, 5, 7} : Set ℕ) ↔ n = 0 ∨ n = 3 ∨ 5 ≤ n := by
  constructor
  · intro hn
    refine closure_induction (fun x hx ↦ ?_) (Or.inl rfl) (fun x y _ _ hx hy ↦ ?_) hn
    · rcases hx with rfl | rfl | rfl <;> omega
    · rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy <;> omega
  · rintro (rfl | rfl | hn5)
    · exact zero_mem _
    · exact subset_closure (by simp)
    · have h3 : (3 : ℕ) ∈ closure ({3, 5, 7} : Set ℕ) := subset_closure (by simp)
      have h5 : (5 : ℕ) ∈ closure ({3, 5, 7} : Set ℕ) := subset_closure (by simp)
      have h7 : (7 : ℕ) ∈ closure ({3, 5, 7} : Set ℕ) := subset_closure (by simp)
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · rw [show n = (n / 3) • 3 by simp; omega]
        exact nsmul_mem h3 _
      · rw [show n = ((n - 7) / 3) • 3 + 7 by simp; omega]
        exact add_mem (nsmul_mem h3 _) h7
      · rw [show n = ((n - 5) / 3) • 3 + 5 by simp; omega]
        exact add_mem (nsmul_mem h3 _) h5

private lemma mem_closure_three_seven_eight_iff {n : ℕ} :
    n ∈ closure ({3, 7, 8} : Set ℕ) ↔ n = 0 ∨ n = 3 ∨ 6 ≤ n := by
  constructor
  · intro hn
    refine closure_induction (fun x hx ↦ ?_) (Or.inl rfl) (fun x y _ _ hx hy ↦ ?_) hn
    · rcases hx with rfl | rfl | rfl <;> omega
    · rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy <;> omega
  · rintro (rfl | rfl | hn6)
    · exact zero_mem _
    · exact subset_closure (by simp)
    · have h3 : (3 : ℕ) ∈ closure ({3, 7, 8} : Set ℕ) := subset_closure (by simp)
      have h7 : (7 : ℕ) ∈ closure ({3, 7, 8} : Set ℕ) := subset_closure (by simp)
      have h8 : (8 : ℕ) ∈ closure ({3, 7, 8} : Set ℕ) := subset_closure (by simp)
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · rw [show n = (n / 3) • 3 by simp; omega]
        exact nsmul_mem h3 _
      · rw [show n = ((n - 7) / 3) • 3 + 7 by simp; omega]
        exact add_mem (nsmul_mem h3 _) h7
      · rw [show n = ((n - 8) / 3) • 3 + 8 by simp; omega]
        exact add_mem (nsmul_mem h3 _) h8

/-- Positive witness: `⟨3, 4, 5⟩ = deltaSemigroup 2` is almost symmetric (yet non-symmetric). -/
theorem isAlmostSymmetricNumerical_closure_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).IsAlmostSymmetricNumerical := by
  have heq : closure ({3, 4, 5} : Set ℕ) = deltaSemigroup 2 := by
    ext n
    rw [mem_closure_three_four_five_iff, mem_deltaSemigroup_iff]
    omega
  rw [heq]
  exact isAlmostSymmetricNumerical_deltaSemigroup 2

/-- `⟨3, 5, 7⟩` is a numerical semigroup. -/
theorem isNumericalSemigroup_closure_three_five_seven :
    (closure ({3, 5, 7} : Set ℕ)).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨5, fun _ hn ↦ mem_closure_three_five_seven_iff.mpr (Or.inr (Or.inr hn))⟩

/-- `⟨3, 5, 7⟩` has Frobenius number `4`. -/
theorem numericalFrobenius_closure_three_five_seven :
    (closure ({3, 5, 7} : Set ℕ)).numericalFrobenius = 4 :=
  (numericalFrobenius_eq_natCast_iff _ 4).mpr
    ⟨fun h4 ↦ by rw [mem_closure_three_five_seven_iff] at h4; omega,
      fun k hk ↦ mem_closure_three_five_seven_iff.mpr (Or.inr (Or.inr hk))⟩

/-- `⟨3, 5, 7⟩` has pseudo-Frobenius set `{2, 4}`. -/
theorem pseudoFrobeniusSet_closure_three_five_seven :
    (closure ({3, 5, 7} : Set ℕ)).pseudoFrobeniusSet = {2, 4} := by
  have hne : closure ({3, 5, 7} : Set ℕ) ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : ℕ) ∈ closure ({3, 5, 7} : Set ℕ) := htop ▸ trivial
    rw [mem_closure_three_five_seven_iff] at h1
    omega
  ext x
  rw [mem_pseudoFrobeniusSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hpos :=
      pos_of_mem_pseudoFrobeniusSet isNumericalSemigroup_closure_three_five_seven hne hx
    have hle :=
      le_numericalFrobenius_of_mem_pseudoFrobeniusSet isNumericalSemigroup_closure_three_five_seven
        hx
    rw [numericalFrobenius_closure_three_five_seven] at hle
    have hne1 : x ≠ 1 := fun h1 ↦ by
      obtain ⟨t, htS, hteq⟩ :=
        hx.2 3 (mem_closure_three_five_seven_iff.mpr (Or.inr (Or.inl rfl))) (by decide)
      rw [mem_closure_three_five_seven_iff] at htS
      omega
    have hne3 : x ≠ 3 := fun h3 ↦
      hx.1 3 (mem_closure_three_five_seven_iff.mpr (Or.inr (Or.inl rfl))) h3.symm
    omega
  · rintro (rfl | rfl)
    · refine ⟨fun s hs heq ↦ ?_, fun s hs hs0 ↦ ?_⟩
      · rw [mem_closure_three_five_seven_iff] at hs; omega
      · rw [mem_closure_three_five_seven_iff] at hs
        exact ⟨2 + s, mem_closure_three_five_seven_iff.mpr (Or.inr (Or.inr (by omega))), by omega⟩
    · refine ⟨fun s hs heq ↦ ?_, fun s hs hs0 ↦ ?_⟩
      · rw [mem_closure_three_five_seven_iff] at hs; omega
      · rw [mem_closure_three_five_seven_iff] at hs
        exact ⟨4 + s, mem_closure_three_five_seven_iff.mpr (Or.inr (Or.inr (by omega))), by omega⟩

/-- `⟨3, 5, 7⟩` has sporadic count `2`. -/
theorem sporadicCount_closure_three_five_seven :
    (closure ({3, 5, 7} : Set ℕ)).sporadicCount = 2 := by
  have hc : (closure ({3, 5, 7} : Set ℕ)).numericalConductor = 5 := by
    have h1 := numericalFrobenius_add_one (closure ({3, 5, 7} : Set ℕ))
    rw [numericalFrobenius_closure_three_five_seven] at h1
    omega
  have hsp : (closure ({3, 5, 7} : Set ℕ)).sporadicSet = {0, 3} := by
    ext s
    rw [mem_sporadicSet_iff, mem_closure_three_five_seven_iff, hc, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  rw [sporadicCount_def, hsp, Set.ncard_pair (by decide)]

/-- `⟨3, 5, 7⟩` has type `2`. -/
theorem numericalType_closure_three_five_seven :
    (closure ({3, 5, 7} : Set ℕ)).numericalType = 2 := by
  rw [numericalType_def, pseudoFrobeniusSet_closure_three_five_seven, Set.ncard_pair (by decide)]

/-- Non-half-line positive witness: `⟨3, 5, 7⟩` (`F = 4`, `t = 2`, `n = 2`) is almost symmetric. -/
theorem isAlmostSymmetricNumerical_closure_three_five_seven :
    (closure ({3, 5, 7} : Set ℕ)).IsAlmostSymmetricNumerical := by
  rw [isAlmostSymmetricNumerical_iff_eq isNumericalSemigroup_closure_three_five_seven,
    sporadicCount_closure_three_five_seven, numericalType_closure_three_five_seven]
  have h1 := numericalFrobenius_add_one (closure ({3, 5, 7} : Set ℕ))
  rw [numericalFrobenius_closure_three_five_seven] at h1
  omega

/-- `⟨3, 5, 7⟩` is not symmetric (`t = 2 ≠ 1`). -/
theorem not_isSymmetricNumerical_closure_three_five_seven :
    ¬ (closure ({3, 5, 7} : Set ℕ)).IsSymmetricNumerical := fun h ↦ by
  have ht1 := h.numericalType_eq_one
  rw [numericalType_closure_three_five_seven] at ht1
  omega

/-- `⟨3, 7, 8⟩` is a numerical semigroup. -/
theorem isNumericalSemigroup_closure_three_seven_eight :
    (closure ({3, 7, 8} : Set ℕ)).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨6, fun _ hn ↦ mem_closure_three_seven_eight_iff.mpr (Or.inr (Or.inr hn))⟩

/-- `⟨3, 7, 8⟩` has Frobenius number `5`. -/
theorem numericalFrobenius_closure_three_seven_eight :
    (closure ({3, 7, 8} : Set ℕ)).numericalFrobenius = 5 :=
  (numericalFrobenius_eq_natCast_iff _ 5).mpr
    ⟨fun h5 ↦ by rw [mem_closure_three_seven_eight_iff] at h5; omega,
      fun k hk ↦ mem_closure_three_seven_eight_iff.mpr (Or.inr (Or.inr hk))⟩

/-- `⟨3, 7, 8⟩` has pseudo-Frobenius set `{4, 5}`. -/
theorem pseudoFrobeniusSet_closure_three_seven_eight :
    (closure ({3, 7, 8} : Set ℕ)).pseudoFrobeniusSet = {4, 5} := by
  have hne : closure ({3, 7, 8} : Set ℕ) ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : ℕ) ∈ closure ({3, 7, 8} : Set ℕ) := htop ▸ trivial
    rw [mem_closure_three_seven_eight_iff] at h1
    omega
  ext x
  rw [mem_pseudoFrobeniusSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hpos :=
      pos_of_mem_pseudoFrobeniusSet isNumericalSemigroup_closure_three_seven_eight hne hx
    have hle :=
      le_numericalFrobenius_of_mem_pseudoFrobeniusSet
        isNumericalSemigroup_closure_three_seven_eight hx
    rw [numericalFrobenius_closure_three_seven_eight] at hle
    have hne1 : x ≠ 1 := fun h1 ↦ by
      obtain ⟨t, htS, hteq⟩ :=
        hx.2 3 (mem_closure_three_seven_eight_iff.mpr (Or.inr (Or.inl rfl))) (by decide)
      rw [mem_closure_three_seven_eight_iff] at htS
      omega
    have hne2 : x ≠ 2 := fun h2 ↦ by
      obtain ⟨t, htS, hteq⟩ :=
        hx.2 3 (mem_closure_three_seven_eight_iff.mpr (Or.inr (Or.inl rfl))) (by decide)
      rw [mem_closure_three_seven_eight_iff] at htS
      omega
    have hne3 : x ≠ 3 := fun h3 ↦
      hx.1 3 (mem_closure_three_seven_eight_iff.mpr (Or.inr (Or.inl rfl))) h3.symm
    omega
  · rintro (rfl | rfl)
    · refine ⟨fun s hs heq ↦ ?_, fun s hs hs0 ↦ ?_⟩
      · rw [mem_closure_three_seven_eight_iff] at hs; omega
      · rw [mem_closure_three_seven_eight_iff] at hs
        exact ⟨4 + s, mem_closure_three_seven_eight_iff.mpr (Or.inr (Or.inr (by omega))), by omega⟩
    · refine ⟨fun s hs heq ↦ ?_, fun s hs hs0 ↦ ?_⟩
      · rw [mem_closure_three_seven_eight_iff] at hs; omega
      · rw [mem_closure_three_seven_eight_iff] at hs
        exact ⟨5 + s, mem_closure_three_seven_eight_iff.mpr (Or.inr (Or.inr (by omega))), by omega⟩

/-- `⟨3, 7, 8⟩` has sporadic count `2`. -/
theorem sporadicCount_closure_three_seven_eight :
    (closure ({3, 7, 8} : Set ℕ)).sporadicCount = 2 := by
  have hc : (closure ({3, 7, 8} : Set ℕ)).numericalConductor = 6 := by
    have h1 := numericalFrobenius_add_one (closure ({3, 7, 8} : Set ℕ))
    rw [numericalFrobenius_closure_three_seven_eight] at h1
    omega
  have hsp : (closure ({3, 7, 8} : Set ℕ)).sporadicSet = {0, 3} := by
    ext s
    rw [mem_sporadicSet_iff, mem_closure_three_seven_eight_iff, hc, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  rw [sporadicCount_def, hsp, Set.ncard_pair (by decide)]

/-- `⟨3, 7, 8⟩` has type `2`. -/
theorem numericalType_closure_three_seven_eight :
    (closure ({3, 7, 8} : Set ℕ)).numericalType = 2 := by
  rw [numericalType_def, pseudoFrobeniusSet_closure_three_seven_eight, Set.ncard_pair (by decide)]

/-- Separating numerical negative witness: `⟨3, 7, 8⟩` (`t = 2`, `n = 2`, `F = 5`) is a numerical
semigroup that is not almost symmetric (`2 * 2 + 2 = 6 ≠ 7`). -/
theorem not_isAlmostSymmetricNumerical_closure_three_seven_eight :
    ¬ (closure ({3, 7, 8} : Set ℕ)).IsAlmostSymmetricNumerical := by
  rw [isAlmostSymmetricNumerical_iff_eq isNumericalSemigroup_closure_three_seven_eight,
    sporadicCount_closure_three_seven_eight, numericalType_closure_three_seven_eight]
  have h1 := numericalFrobenius_add_one (closure ({3, 7, 8} : Set ℕ))
  rw [numericalFrobenius_closure_three_seven_eight] at h1
  omega

/-- Non-numerical negative witness: `⟨2, 4⟩` is not a numerical semigroup, hence not almost
symmetric. -/
theorem not_isAlmostSymmetricNumerical_closure_two_four :
    ¬ (closure ({2, 4} : Set ℕ)).IsAlmostSymmetricNumerical := by
  intro h
  have hnot : ¬ (closure ({2, 4} : Set ℕ)).IsNumericalSemigroup := by
    rw [isNumericalSemigroup_closure_pair_iff]
    decide
  exact hnot ((isAlmostSymmetricNumerical_iff _).mp h).1

end Witnesses

end AddSubmonoid
