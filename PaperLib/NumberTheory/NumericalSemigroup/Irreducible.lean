module

public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.Tactic.IntervalCases

/-!
# Irreducible and Pseudo-Symmetric Numerical Semigroups

Monotonicity of numerical semigroup invariants, Sylvester's two-generator Frobenius formula, and
the Rosales–Branco reflection and conductor–genus characterizations of pseudo-symmetric and
irreducible numerical semigroups on `AddSubmonoid ℕ`.

## Main declarations

- `AddSubmonoid.IsNumericalSemigroup.mono`, `AddSubmonoid.numericalConductor_anti`,
  `AddSubmonoid.numericalFrobenius_anti`, `AddSubmonoid.le_numericalFrobenius_of_notMem`,
  `PaperLib.NumberTheory.NumericalSemigroup.numericalFrobenius_closure_pair`: monotonicity under
  semigroup inclusion and
  Sylvester's formula `F(⟨a, b⟩) = a * b - a - b` for coprime positive `a, b`.
- `AddSubmonoid.IsPseudoSymmetricNumerical`, `AddSubmonoid.isPseudoSymmetricNumerical_def`,
  `AddSubmonoid.isPseudoSymmetricNumerical_iff`,
  `AddSubmonoid.isPseudoSymmetricNumerical_iff_even_numericalFrobenius`,
  `AddSubmonoid.numericalConductor_eq_two_mul_numericalGenus_iff_odd_numericalFrobenius`:
  pseudo-symmetric numerical semigroups and parity/gap-reflection criteria.
- `AddSubmonoid.IsIrreducibleNumerical`, `AddSubmonoid.isIrreducibleNumerical_def`,
  `AddSubmonoid.isIrreducibleNumerical_iff`,
  `AddSubmonoid.isIrreducibleNumerical_iff_frobenius_reflection`,
  `AddSubmonoid.isIrreducibleNumerical_iff_conductor_genus`,
  `AddSubmonoid.sub_mem_of_isIrreducibleNumerical`,
  `AddSubmonoid.sub_mem_of_isIrreducibleNumerical_nat`: irreducible numerical semigroups and their
  Rosales–Branco characterizations.
- `AddSubmonoid.isIrreducibleNumerical_closure_two_three`,
  `AddSubmonoid.isPseudoSymmetricNumerical_closure_three_four_five`,
  `AddSubmonoid.isIrreducibleNumerical_closure_three_four_five`,
  `AddSubmonoid.not_isIrreducibleNumerical_closure_four_six_seven_nine`,
  `AddSubmonoid.not_isIrreducibleNumerical_closure_two_four`: concrete positive and negative
  irreducibility witnesses.

## References

* Tristram Bogart, Seyed Amin Seyed Fakhari, *Unboundedness of irreducible decompositions of
  numerical semigroups*, arXiv:2405.11080 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace AddSubmonoid

/-! ### Private conductor, gap-reflection, and generator helpers -/

private lemma conductor_reflect_props {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) :
    let f := S.numericalConductor - 1
    let A : Set ℕ := (S : Set ℕ) ∩ Set.Iio S.numericalConductor
    0 < S.numericalConductor ∧ f ∉ S ∧ S.numericalGaps ⊆ Set.Iio S.numericalConductor ∧
      S.numericalConductor = S.numericalGenus + A.ncard ∧
      ((fun a ↦ f - a) '' A) ⊆ S.numericalGaps ∧ ((fun a ↦ f - a) '' A).ncard = A.ncard := by
  have hc : 0 < S.numericalConductor :=
    Nat.pos_of_ne_zero ((numericalConductor_eq_zero_iff hS).not.mpr hne)
  have h1 := numericalFrobenius_add_one S
  have hf_not : S.numericalConductor - 1 ∉ S :=
    (by omega : S.numericalFrobenius.toNat = S.numericalConductor - 1) ▸
      numericalFrobenius_toNat_notMem hS hne
  have hsubIio : S.numericalGaps ⊆ Set.Iio S.numericalConductor := fun _ hn ↦ by
    rw [mem_numericalGaps] at hn; by_contra hge
    exact hn (mem_of_numericalConductor_le hS (by simp only [Set.mem_Iio] at hge; omega))
  have hpart : S.numericalConductor =
      S.numericalGenus + ((S : Set ℕ) ∩ Set.Iio S.numericalConductor).ncard := by
    have hunion : S.numericalGaps ∪ ((S : Set ℕ) ∩ Set.Iio S.numericalConductor) =
        Set.Iio S.numericalConductor := by
      ext n; simp only [Set.mem_union, mem_numericalGaps, Set.mem_inter_iff, SetLike.mem_coe,
        Set.mem_Iio]
      exact ⟨fun h ↦ h.elim (fun hn ↦ hsubIio ((mem_numericalGaps _).mpr hn)) And.right,
        fun hn ↦ by by_cases h : n ∈ S; exacts [Or.inr ⟨h, hn⟩, Or.inl h]⟩
    have hdisj : Disjoint S.numericalGaps ((S : Set ℕ) ∩ Set.Iio S.numericalConductor) :=
      Set.disjoint_left.mpr fun _ hn hm ↦ ((mem_numericalGaps _).mp hn) hm.1
    have hcard := Set.ncard_union_eq hdisj hS.finite_numericalGaps
      ((Set.finite_lt_nat S.numericalConductor).subset Set.inter_subset_right)
    have hIio : (Set.Iio S.numericalConductor).ncard = S.numericalConductor := by
      rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    rw [hunion, hIio, ← numericalGenus_def] at hcard; exact hcard
  have hmaps : Set.MapsTo (fun a ↦ S.numericalConductor - 1 - a)
      ((S : Set ℕ) ∩ Set.Iio S.numericalConductor) S.numericalGaps := by
    rintro a ⟨haS, haLt⟩; rw [Set.mem_Iio] at haLt; rw [mem_numericalGaps]; intro hm
    exact hf_not ((by omega : a + (S.numericalConductor - 1 - a) = S.numericalConductor - 1) ▸
      S.add_mem haS hm)
  have hinj : Set.InjOn (fun a ↦ S.numericalConductor - 1 - a)
      ((S : Set ℕ) ∩ Set.Iio S.numericalConductor) := by
    rintro a ⟨-, haLt⟩ b ⟨-, hbLt⟩ hab; rw [Set.mem_Iio] at haLt hbLt; dsimp only at hab; omega
  exact ⟨hc, hf_not, hsubIio, hpart, hmaps.image_subset, hinj.ncard_image⟩

private lemma mem_closure_insert_nat_iff (S : AddSubmonoid ℕ) (y n : ℕ) :
    n ∈ closure (insert y (S : Set ℕ)) ↔ ∃ k : ℕ, ∃ s ∈ S, n = k * y + s := by
  constructor
  · intro hn; refine closure_induction ?_ ⟨0, 0, S.zero_mem, by omega⟩ ?_ hn
    · rintro m (rfl | hm); exacts [⟨1, 0, S.zero_mem, by omega⟩, ⟨0, m, hm, by omega⟩]
    · rintro _ _ _ _ ⟨k₁, s₁, hs₁, rfl⟩ ⟨k₂, s₂, hs₂, rfl⟩
      exact ⟨k₁ + k₂, s₁ + s₂, S.add_mem hs₁ hs₂, by ring⟩
  · rintro ⟨k, s, hs, rfl⟩
    have hky : k * y ∈ closure (insert y (S : Set ℕ)) := by
      simpa [smul_eq_mul] using nsmul_mem (subset_closure (Set.mem_insert y (S : Set ℕ))) k
    exact add_mem hky (subset_closure (Set.mem_insert_of_mem y hs))

/-! ### Monotonicity and two-generator Frobenius formula -/

section MonotonicityAndPair

/-- Any additive submonoid of `ℕ` containing a numerical semigroup is a numerical semigroup. -/
theorem IsNumericalSemigroup.mono {S T : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hST : S ≤ T) : T.IsNumericalSemigroup := by
  rw [isNumericalSemigroup_def] at hS ⊢; exact hS.subset (Set.compl_subset_compl.mpr hST)

/-- The conductor of a numerical semigroup is antitone under semigroup inclusion. -/
theorem numericalConductor_anti {S T : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hST : S ≤ T) : T.numericalConductor ≤ S.numericalConductor :=
  (numericalConductor_le_iff (hS.mono hST)).mpr fun _ hn ↦ hST (mem_of_numericalConductor_le hS hn)

/-- The integer-valued Frobenius number of a numerical semigroup is antitone under inclusion. -/
theorem numericalFrobenius_anti {S T : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hST : S ≤ T) : T.numericalFrobenius ≤ S.numericalFrobenius := by
  have h1 := numericalFrobenius_add_one S; have h2 := numericalFrobenius_add_one T
  have hle := numericalConductor_anti hS hST; omega

/-- Every gap of a numerical semigroup is at most its integer-valued Frobenius number. -/
theorem le_numericalFrobenius_of_notMem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {x : ℕ} (hx : x ∉ S) : (x : ℤ) ≤ S.numericalFrobenius := by
  by_contra hlt; exact hx (mem_of_numericalFrobenius_lt hS (by omega))

/-- **Sylvester's two-generator Frobenius formula**: for all coprime positive `a, b` (including
`a = 1` or `b = 1`), the Frobenius number of `⟨a, b⟩` equals `a * b - a - b`. -/
theorem _root_.PaperLib.NumberTheory.NumericalSemigroup.numericalFrobenius_closure_pair {a b : ℕ}
  (hab : a.Coprime b) (ha : 0 < a) (hb : 0 < b) :
    (closure ({a, b} : Set ℕ)).numericalFrobenius = (a : ℤ) * b - a - b := by
  have htop_of_one : 1 ∈ ({a, b} : Set ℕ) → closure ({a, b} : Set ℕ) = ⊤ := fun h1 ↦
    top_unique fun n _ ↦ by simpa [smul_eq_mul] using nsmul_mem (subset_closure h1) n
  by_cases ha1 : a = 1
  · rw [htop_of_one (by simp [ha1]), numericalFrobenius_top, ha1]; omega
  · by_cases hb1 : b = 1
    · rw [htop_of_one (by simp [hb1]), numericalFrobenius_top, hb1]; omega
    · have ha' : 1 < a := by omega
      have hb' : 1 < b := by omega
      have hcast := (numericalFrobenius_eq_natCast_iff (closure ({a, b} : Set ℕ))
        (a * b - a - b)).mpr (frobeniusNumber_iff.mp (frobeniusNumber_pair hab ha' hb'))
      have hab_le : a + b ≤ a * b := Nat.add_le_mul ha' hb'
      rw [hcast]; omega

end MonotonicityAndPair

/-! ### Pseudo-symmetric and irreducible numerical semigroups -/

section Irreducible

variable (S : AddSubmonoid ℕ)

/-- A numerical semigroup `S ≤ ℕ` is *pseudo-symmetric* if `c(S) + 1 = 2 * δ(S)`. -/
def IsPseudoSymmetricNumerical : Prop :=
  S.IsNumericalSemigroup ∧ S.numericalConductor + 1 = 2 * S.numericalGenus

/-- Exact defining characterization of `AddSubmonoid.IsPseudoSymmetricNumerical`. -/
theorem isPseudoSymmetricNumerical_def : S.IsPseudoSymmetricNumerical ↔
    S.IsNumericalSemigroup ∧ S.numericalConductor + 1 = 2 * S.numericalGenus := Iff.rfl

@[simp, grind =]
theorem isPseudoSymmetricNumerical_iff : S.IsPseudoSymmetricNumerical ↔
    S.IsNumericalSemigroup ∧ S.numericalConductor + 1 = 2 * S.numericalGenus := Iff.rfl

/-- Every pseudo-symmetric numerical semigroup is a numerical semigroup. -/
theorem IsPseudoSymmetricNumerical.isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsPseudoSymmetricNumerical) : S.IsNumericalSemigroup := hS.1

/-- Conductor–genus identity `c(S) + 1 = 2 * δ(S)` for a pseudo-symmetric numerical semigroup. -/
theorem IsPseudoSymmetricNumerical.conductor_add_one_eq {S : AddSubmonoid ℕ}
    (hS : S.IsPseudoSymmetricNumerical) : S.numericalConductor + 1 = 2 * S.numericalGenus := hS.2

/-- The full semigroup `⊤ : AddSubmonoid ℕ` is not pseudo-symmetric. -/
theorem not_isPseudoSymmetricNumerical_top : ¬ (⊤ : AddSubmonoid ℕ).IsPseudoSymmetricNumerical := by
  rw [isPseudoSymmetricNumerical_iff]; simp

variable {S}

/-- A numerical semigroup `S` is pseudo-symmetric iff `F(S)` is even and every gap `x ∉ S` with
`2 * x ≠ F(S)` satisfies `F(S) - x ∈ S`. -/
theorem isPseudoSymmetricNumerical_iff_even_numericalFrobenius (hS : S.IsNumericalSemigroup) :
    S.IsPseudoSymmetricNumerical ↔
      Even S.numericalFrobenius ∧
        ∀ x : ℕ, x ∉ S → 2 * (x : ℤ) ≠ S.numericalFrobenius →
          ∃ s ∈ S, (s : ℤ) = S.numericalFrobenius - x := by
  by_cases htop : S = ⊤
  · subst htop; refine ⟨fun h ↦ (not_isPseudoSymmetricNumerical_top h).elim,
      fun ⟨⟨k, hk⟩, _⟩ ↦ by rw [numericalFrobenius_top] at hk; omega⟩
  · have hf1 := numericalFrobenius_add_one S
    set f := S.numericalConductor - 1 with hf_def
    obtain ⟨hc_pos, hf_not, hsubIio, hpart, hsub, hcard_img⟩ := conductor_reflect_props hS htop
    rw [← hf_def] at hf_not hsub hcard_img
    have hf_eq : S.numericalFrobenius = f := by omega
    have hmid : ∀ m : ℕ, 2 * m = f → m ∉ S ∧
        m ∉ (fun a ↦ f - a) '' ((S : Set ℕ) ∩ Set.Iio S.numericalConductor) := fun m hm ↦ by
      have hm_not : m ∉ S := fun hmS ↦ hf_not ((by omega : m + m = f) ▸ S.add_mem hmS hmS)
      refine ⟨hm_not, ?_⟩
      rintro ⟨a, ⟨haS, haLt⟩, har⟩; rw [Set.mem_Iio] at haLt; dsimp only at har
      exact hm_not ((by omega : a = m) ▸ haS)
    rw [isPseudoSymmetricNumerical_iff]; constructor
    · rintro ⟨_, hcg⟩; obtain ⟨hm_not, hm_not_img⟩ := hmid (f / 2) (by omega)
      have hEq : insert (f / 2)
          ((fun a ↦ f - a) '' ((S : Set ℕ) ∩ Set.Iio S.numericalConductor)) = S.numericalGaps :=
        Set.eq_of_subset_of_ncard_le (Set.insert_subset ((mem_numericalGaps S).mpr hm_not) hsub)
          (by rw [Set.ncard_insert_of_notMem hm_not_img (hS.finite_numericalGaps.subset hsub),
            hcard_img, ← numericalGenus_def]; omega) hS.finite_numericalGaps
      refine ⟨hf_eq ▸ ⟨(S.numericalGenus : ℤ) - 1, by omega⟩, fun x hx h2x ↦ ?_⟩
      obtain ⟨a, ⟨haS, haLt⟩, har⟩ := (Set.mem_insert_iff.mp
        (hEq.symm ▸ (mem_numericalGaps S).mpr hx)).resolve_left (by omega)
      rw [Set.mem_Iio] at haLt; dsimp only at har; exact ⟨a, haS, by omega⟩
    · rintro ⟨heven, hrefl⟩; rw [hf_eq] at heven; rcases heven with ⟨k, hk⟩
      set m : ℕ := k.toNat; obtain ⟨hm_not, hm_not_img⟩ := hmid m (by omega)
      have hEq : insert m ((fun a ↦ f - a) '' ((S : Set ℕ) ∩ Set.Iio S.numericalConductor)) =
          S.numericalGaps :=
        Set.Subset.antisymm (Set.insert_subset ((mem_numericalGaps S).mpr hm_not) hsub)
          fun x hx ↦ by
            by_cases hxm : x = m
            · exact Set.mem_insert_iff.mpr (Or.inl hxm)
            · have hxLt : x < S.numericalConductor := hsubIio hx
              obtain ⟨s, hsS, hs_eq⟩ := hrefl x ((mem_numericalGaps S).mp hx) (by omega)
              exact Set.mem_insert_of_mem m ⟨s, ⟨hsS, by simp only [Set.mem_Iio]; omega⟩,
                by dsimp only; omega⟩
      have hcard := congrArg Set.ncard hEq
      rw [Set.ncard_insert_of_notMem hm_not_img (hS.finite_numericalGaps.subset hsub),
        hcard_img, ← numericalGenus_def] at hcard; exact ⟨hS, by omega⟩

/-- A numerical semigroup `S` satisfies `c(S) = 2 * δ(S)` iff `F(S)` is odd and every gap `x ∉ S`
satisfies `F(S) - x ∈ S`. -/
theorem numericalConductor_eq_two_mul_numericalGenus_iff_odd_numericalFrobenius
    (hS : S.IsNumericalSemigroup) :
    S.numericalConductor = 2 * S.numericalGenus ↔
      Odd S.numericalFrobenius ∧
        ∀ x : ℕ, x ∉ S → ∃ s ∈ S, (s : ℤ) = S.numericalFrobenius - x := by
  by_cases htop : S = ⊤
  · subst htop; simp only [numericalConductor_top, numericalGenus_top, mul_zero,
      numericalFrobenius_top, mem_top, not_true_eq_false, IsEmpty.forall_iff, implies_true,
      and_true, true_iff]; exact ⟨-1, by norm_num⟩
  · have hf1 := numericalFrobenius_add_one S
    set f := S.numericalConductor - 1 with hf_def
    obtain ⟨hc_pos, _, hsubIio, hpart, hsub, hcard_img⟩ := conductor_reflect_props hS htop
    rw [← hf_def] at hsub hcard_img; have hf_eq : S.numericalFrobenius = f := by omega
    constructor
    · intro hcg
      have hEq : (fun a ↦ f - a) '' ((S : Set ℕ) ∩ Set.Iio S.numericalConductor) =
          S.numericalGaps :=
        Set.eq_of_subset_of_ncard_le hsub (by rw [hcard_img, ← numericalGenus_def]; omega)
          hS.finite_numericalGaps
      refine ⟨hf_eq ▸ ⟨(S.numericalGenus : ℤ) - 1, by omega⟩, fun x hx ↦ ?_⟩
      obtain ⟨a, ⟨haS, haLt⟩, har⟩ := hEq.symm ▸ (mem_numericalGaps S).mpr hx
      rw [Set.mem_Iio] at haLt; dsimp only at har; exact ⟨a, haS, by omega⟩
    · rintro ⟨_, hrefl⟩
      have hEq : (fun a ↦ f - a) '' ((S : Set ℕ) ∩ Set.Iio S.numericalConductor) =
          S.numericalGaps :=
        Set.Subset.antisymm hsub fun x hx ↦ by
          have hxLt : x < S.numericalConductor := hsubIio hx
          obtain ⟨s, hsS, hs_eq⟩ := hrefl x ((mem_numericalGaps S).mp hx)
          exact ⟨s, ⟨hsS, by simp only [Set.mem_Iio]; omega⟩, by dsimp only; omega⟩
      have hcard := congrArg Set.ncard hEq
      rw [hcard_img, ← numericalGenus_def] at hcard; omega

variable (S)

/-- A numerical semigroup `S ≤ ℕ` is *irreducible* if it is not the intersection `T₁ ⊓ T₂` of two
strictly larger numerical semigroups. -/
def IsIrreducibleNumerical : Prop :=
  S.IsNumericalSemigroup ∧
    ∀ T₁ T₂ : AddSubmonoid ℕ, T₁.IsNumericalSemigroup → T₂.IsNumericalSemigroup →
      S < T₁ → S < T₂ → T₁ ⊓ T₂ ≠ S

/-- Exact defining characterization of `AddSubmonoid.IsIrreducibleNumerical`. -/
theorem isIrreducibleNumerical_def :
    S.IsIrreducibleNumerical ↔
      S.IsNumericalSemigroup ∧
        ∀ T₁ T₂ : AddSubmonoid ℕ, T₁.IsNumericalSemigroup → T₂.IsNumericalSemigroup →
          S < T₁ → S < T₂ → T₁ ⊓ T₂ ≠ S := Iff.rfl

@[grind =]
theorem isIrreducibleNumerical_iff :
    S.IsIrreducibleNumerical ↔
      S.IsNumericalSemigroup ∧ ∀ T₁ T₂ : AddSubmonoid ℕ, S < T₁ → S < T₂ → T₁ ⊓ T₂ ≠ S :=
  ⟨fun ⟨hS, h⟩ ↦ ⟨hS, fun T₁ T₂ h₁ h₂ ↦ h T₁ T₂ (hS.mono h₁.le) (hS.mono h₂.le) h₁ h₂⟩,
    fun ⟨hS, h⟩ ↦ ⟨hS, fun T₁ T₂ _ _ h₁ h₂ ↦ h T₁ T₂ h₁ h₂⟩⟩

/-- Every irreducible numerical semigroup is a numerical semigroup. -/
theorem IsIrreducibleNumerical.isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : S.IsIrreducibleNumerical) : S.IsNumericalSemigroup := hS.1

/-- The full semigroup `⊤ : AddSubmonoid ℕ` is vacuously irreducible. -/
theorem isIrreducibleNumerical_top : (⊤ : AddSubmonoid ℕ).IsIrreducibleNumerical :=
  (isIrreducibleNumerical_iff ⊤).mpr ⟨isNumericalSemigroup_top, fun _ _ h₁ _ ↦ (not_top_lt h₁).elim⟩

variable {S}

/-- **Rosales–Branco reflection characterization**: a numerical semigroup is irreducible iff `F(S)`
is odd with complete gap reflection or even with reflection away from `F(S) / 2`. -/
theorem isIrreducibleNumerical_iff_frobenius_reflection :
    S.IsIrreducibleNumerical ↔
      S.IsNumericalSemigroup ∧
        ((Odd S.numericalFrobenius ∧
            ∀ x : ℕ, x ∉ S → ∃ s ∈ S, (s : ℤ) = S.numericalFrobenius - x) ∨
          (Even S.numericalFrobenius ∧
            ∀ x : ℕ, x ∉ S → 2 * (x : ℤ) ≠ S.numericalFrobenius →
              ∃ s ∈ S, (s : ℤ) = S.numericalFrobenius - x)) := by
  rw [isIrreducibleNumerical_iff]; constructor
  · rintro ⟨hS, hirr⟩; refine ⟨hS, ?_⟩
    by_cases htop : S = ⊤
    · subst htop; exact Or.inl ⟨⟨-1, by norm_num⟩, fun _ hx ↦ (hx trivial).elim⟩
    · have hf_nonneg := numericalFrobenius_nonneg hS htop
      have hf_not := numericalFrobenius_toNat_notMem hS htop
      set f := S.numericalFrobenius.toNat
      have hf_pos : 0 < f := Nat.pos_of_ne_zero fun h0 ↦ hf_not (h0 ▸ S.zero_mem)
      have hf_add : ∀ a : ℕ, a + f ∈ insert f (S : Set ℕ) := fun a ↦ by
        by_cases ha0 : a = 0
        · subst ha0; simp
        · exact Set.mem_insert_of_mem _ (mem_of_numericalFrobenius_lt hS (by omega))
      let adj : AddSubmonoid ℕ :=
        { carrier := insert f (S : Set ℕ), zero_mem' := Set.mem_insert_of_mem _ S.zero_mem
          add_mem' := by
            rintro a b (rfl | haS) (rfl | hbS)
            · exact hf_add f
            · simpa only [add_comm] using hf_add b
            · exact hf_add a
            · exact Set.mem_insert_of_mem _ (S.add_mem haS hbS) }
      have hS_lt_adj : S < adj := lt_of_le_of_ne (fun _ hx ↦ Set.mem_insert_of_mem _ hx) fun heq ↦
        hf_not (heq ▸ (Set.mem_insert f _ : f ∈ adj))
      have hf_mem_of_lt : ∀ T : AddSubmonoid ℕ, S < T → f ∈ T := fun T hST ↦ by
        by_contra hnot; apply hirr T adj hST hS_lt_adj (le_antisymm _ (le_inf hST.le hS_lt_adj.le))
        rintro _ ⟨hxT, rfl | hxS⟩; exacts [(hnot hxT).elim, hxS]
      have hrefl : ∀ x : ℕ, x ∉ S → 2 * x ≠ f → f - x ∈ S := fun x hx h2x ↦ by
        by_contra hfx
        have hx_le : x ≤ f := by have := le_numericalFrobenius_of_notMem hS hx; omega
        set y := max x (f - x) with hy_def
        have hy_not : y ∉ S := by
          rcases max_choice x (f - x) with h | h <;> rw [hy_def, h] <;> assumption
        have hfy_not : f - y ∉ S := by
          rcases max_choice x (f - x) with h | h
          · rwa [hy_def, h]
          · rw [hy_def, h]; exact (by omega : f - (f - x) = x).symm ▸ hx
        let T := closure (insert y (S : Set ℕ))
        have hST : S < T := lt_of_le_of_ne (fun _ hz ↦ subset_closure (Set.mem_insert_of_mem y hz))
          fun heq ↦ hy_not (heq ▸ (subset_closure (Set.mem_insert y _) : y ∈ T))
        obtain ⟨k, s, hsS, hks⟩ := (mem_closure_insert_nat_iff S y f).mp (hf_mem_of_lt T hST)
        match k with
        | 0 => exact hf_not ((by omega : f = s) ▸ hsS)
        | 1 => exact hfy_not ((by omega : f - y = s) ▸ hsS)
        | k + 2 => have : 2 * y ≤ (k + 2) * y + s := by nlinarith
                   omega
      rcases Int.even_or_odd S.numericalFrobenius with heven | hodd
      · exact Or.inr ⟨heven, fun x hx h2x ↦ by
          have := le_numericalFrobenius_of_notMem hS hx
          exact ⟨f - x, hrefl x hx (by omega), by omega⟩⟩
      · exact Or.inl ⟨hodd, fun x hx ↦ by
          have := le_numericalFrobenius_of_notMem hS hx
          exact ⟨f - x, hrefl x hx (by rcases hodd with ⟨k, hk⟩; omega), by omega⟩⟩
  · rintro ⟨hS, hrefl⟩; refine ⟨hS, fun T₁ T₂ h₁ h₂ hinf ↦ ?_⟩
    have hne : S ≠ ⊤ := ne_top_of_lt h₁; have hf_nonneg := numericalFrobenius_nonneg hS hne
    set f := S.numericalFrobenius.toNat
    have hmem_of_lt : ∀ T : AddSubmonoid ℕ, S < T → f ∈ T := fun T hST ↦ by
      have hex : ∃ x ∈ T, x ∉ S := by
        by_contra hall; push Not at hall; exact hST.ne (le_antisymm hST.le fun x hx ↦ hall x hx)
      obtain ⟨x, hxT, hxS⟩ := hex
      by_cases h2x : 2 * (x : ℤ) = S.numericalFrobenius
      · exact (by omega : x + x = f) ▸ T.add_mem hxT hxT
      · obtain ⟨s, hsS, hs_eq⟩ : ∃ s ∈ S, (s : ℤ) = S.numericalFrobenius - x :=
          hrefl.elim (fun h ↦ h.2 x hxS) (fun h ↦ h.2 x hxS h2x)
        exact (by omega : x + s = f) ▸ T.add_mem hxT (hST.le hsS)
    have hmem : f ∈ T₁ ⊓ T₂ := ⟨hmem_of_lt T₁ h₁, hmem_of_lt T₂ h₂⟩
    rw [hinf] at hmem; exact numericalFrobenius_toNat_notMem hS hne hmem

/-- **Rosales–Branco conductor–genus characterization**: a numerical semigroup is irreducible iff
`c(S) = 2 * δ(S)` or `c(S) + 1 = 2 * δ(S)`. -/
theorem isIrreducibleNumerical_iff_conductor_genus :
    S.IsIrreducibleNumerical ↔
      S.IsNumericalSemigroup ∧
        (S.numericalConductor = 2 * S.numericalGenus ∨
          S.numericalConductor + 1 = 2 * S.numericalGenus) := by
  rw [isIrreducibleNumerical_iff_frobenius_reflection]
  exact ⟨fun ⟨hS, h⟩ ↦ ⟨hS, h.imp
      (numericalConductor_eq_two_mul_numericalGenus_iff_odd_numericalFrobenius hS).mpr
      fun he ↦ ((isPseudoSymmetricNumerical_iff_even_numericalFrobenius hS).mpr he).2⟩,
    fun ⟨hS, h⟩ ↦ ⟨hS, h.imp
      (numericalConductor_eq_two_mul_numericalGenus_iff_odd_numericalFrobenius hS).mp
      fun hp ↦ (isPseudoSymmetricNumerical_iff_even_numericalFrobenius hS).mp ⟨hS, hp⟩⟩⟩

/-- For an irreducible numerical semigroup `S`, every gap `x ∉ S` with `2 * x ≠ F(S)` satisfies
`F(S) - x ∈ S`. -/
theorem sub_mem_of_isIrreducibleNumerical (hS : S.IsIrreducibleNumerical) {x : ℕ} (hx : x ∉ S)
    (hne : 2 * (x : ℤ) ≠ S.numericalFrobenius) : ∃ s ∈ S, (s : ℤ) = S.numericalFrobenius - x :=
  (isIrreducibleNumerical_iff_frobenius_reflection.mp hS).2.elim (fun h ↦ h.2 x hx)
    (fun h ↦ h.2 x hx hne)

/-- Natural-number form of `sub_mem_of_isIrreducibleNumerical`. -/
theorem sub_mem_of_isIrreducibleNumerical_nat (hS : S.IsIrreducibleNumerical) {f x : ℕ}
    (hf : S.numericalFrobenius = f) (hx : x ∉ S) (hne : 2 * x ≠ f) : f - x ∈ S := by
  obtain ⟨s, hsS, hs_eq⟩ := sub_mem_of_isIrreducibleNumerical hS hx (by omega)
  have := le_numericalFrobenius_of_notMem hS.isNumericalSemigroup hx
  exact (by omega : s = f - x) ▸ hsS

end Irreducible

/-! ### Concrete positive and negative irreducibility witnesses -/

section Examples

private lemma mem_closure_two_three_aux (n : ℕ) : n ∈ closure ({2, 3} : Set ℕ) ↔ n ≠ 1 := by
  rw [mem_closure_pair]
  refine ⟨fun ⟨_, _, hab⟩ ↦ by simp only [smul_eq_mul] at hab; omega, fun hn ↦ ?_⟩
  by_cases he : n % 2 = 0
  · exact ⟨n / 2, 0, by simp only [smul_eq_mul]; omega⟩
  · exact ⟨(n - 3) / 2, 1, by simp only [smul_eq_mul]; omega⟩

/-- The semigroup `⟨2, 3⟩` is a symmetric irreducible numerical semigroup. -/
theorem isIrreducibleNumerical_closure_two_three :
    (closure ({2, 3} : Set ℕ)).IsIrreducibleNumerical := by
  have hS := (isNumericalSemigroup_closure_pair_iff 2 3).mpr (by decide)
  have hF : (closure ({2, 3} : Set ℕ)).numericalFrobenius = 1 := by
    simpa using PaperLib.NumberTheory.NumericalSemigroup.numericalFrobenius_closure_pair (a :=
      2) (b := 3)
      (by decide) (by decide) (by decide)
  have hc1 := numericalFrobenius_add_one (closure ({2, 3} : Set ℕ))
  have hg : (closure ({2, 3} : Set ℕ)).numericalGenus = 1 := by
    rw [numericalGenus_def, show (closure ({2, 3} : Set ℕ)).numericalGaps = {1} by
      ext n; simp [mem_numericalGaps, mem_closure_two_three_aux], Set.ncard_singleton]
  exact isIrreducibleNumerical_iff_conductor_genus.mpr ⟨hS, Or.inl (by omega)⟩

private lemma mem_closure_three_four_five_aux (n : ℕ) :
    n ∈ closure ({3, 4, 5} : Set ℕ) ↔ n = 0 ∨ 3 ≤ n := by
  constructor
  · intro hn; refine closure_induction ?_ (Or.inl rfl) ?_ hn
    · rintro m (rfl | rfl | rfl) <;> omega
    · rintro _ _ _ _ (rfl | ha) (rfl | hb) <;> omega
  · intro hn; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases hn with rfl | hge
      · exact zero_mem _
      · by_cases hlt : n < 6
        · interval_cases n <;> exact subset_closure (by simp)
        · exact (by omega : n - 3 + 3 = n) ▸
            add_mem (ih (n - 3) (by omega) (Or.inr (by omega))) (subset_closure (by simp))

/-- The semigroup `⟨3, 4, 5⟩` is a pseudo-symmetric numerical semigroup (`c = 3`, `δ = 2`). -/
theorem isPseudoSymmetricNumerical_closure_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).IsPseudoSymmetricNumerical := by
  have hS := (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨3, fun n hn ↦ (mem_closure_three_four_five_aux n).mpr (Or.inr hn)⟩
  have hF : (closure ({3, 4, 5} : Set ℕ)).numericalFrobenius = (2 : ℕ) :=
    (numericalFrobenius_eq_natCast_iff _ 2).mpr ⟨by simp [mem_closure_three_four_five_aux],
      fun _ hk ↦ (mem_closure_three_four_five_aux _).mpr (Or.inr (by omega))⟩
  have hc1 := numericalFrobenius_add_one (closure ({3, 4, 5} : Set ℕ))
  have hg : (closure ({3, 4, 5} : Set ℕ)).numericalGenus = 2 := by
    rw [numericalGenus_def, show (closure ({3, 4, 5} : Set ℕ)).numericalGaps = {1, 2} by
      ext n; simp only [mem_numericalGaps, mem_closure_three_four_five_aux, Set.mem_insert_iff,
        Set.mem_singleton_iff]; omega]; simp
  exact ⟨hS, by omega⟩

/-- The pseudo-symmetric semigroup `⟨3, 4, 5⟩` is irreducible. -/
theorem isIrreducibleNumerical_closure_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).IsIrreducibleNumerical :=
  isIrreducibleNumerical_iff_conductor_genus.mpr
    ⟨isPseudoSymmetricNumerical_closure_three_four_five.isNumericalSemigroup,
      Or.inr isPseudoSymmetricNumerical_closure_three_four_five.conductor_add_one_eq⟩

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

/-- The numerical semigroup `⟨4, 6, 7, 9⟩` is reducible (`c = 6`, `δ = 4`). -/
theorem not_isIrreducibleNumerical_closure_four_six_seven_nine :
    ¬ (closure ({4, 6, 7, 9} : Set ℕ)).IsIrreducibleNumerical := by
  have hF : (closure ({4, 6, 7, 9} : Set ℕ)).numericalFrobenius = (5 : ℕ) :=
    (numericalFrobenius_eq_natCast_iff _ 5).mpr ⟨by simp [mem_closure_four_six_seven_nine_aux],
      fun _ hk ↦ (mem_closure_four_six_seven_nine_aux _).mpr (Or.inr (Or.inr (by omega)))⟩
  have hc1 := numericalFrobenius_add_one (closure ({4, 6, 7, 9} : Set ℕ))
  have hg : (closure ({4, 6, 7, 9} : Set ℕ)).numericalGenus = 4 := by
    rw [numericalGenus_def, show (closure ({4, 6, 7, 9} : Set ℕ)).numericalGaps = {1, 2, 3, 5} by
      ext n; simp only [mem_numericalGaps, mem_closure_four_six_seven_nine_aux, Set.mem_insert_iff,
        Set.mem_singleton_iff]; omega]; simp
  rw [isIrreducibleNumerical_iff_conductor_genus]; omega

/-- The submonoid `⟨2, 4⟩ = 2ℕ` is not a numerical semigroup, hence not irreducible. -/
theorem not_isIrreducibleNumerical_closure_two_four :
    ¬ (closure ({2, 4} : Set ℕ)).IsIrreducibleNumerical := fun hirr ↦
  absurd ((isNumericalSemigroup_closure_pair_iff 2 4).mp hirr.isNumericalSemigroup) (by decide)

end Examples

end AddSubmonoid
