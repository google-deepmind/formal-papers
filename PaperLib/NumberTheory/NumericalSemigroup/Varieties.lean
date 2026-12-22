module

public import PaperLib.Combinatorics.Digraph.InTree
public import PaperLib.NumberTheory.NumericalSemigroup.SpecialGap

import Mathlib.Tactic.IntervalCases

/-!
# Numerical Semigroup Varieties, Covarieties, Pseudo-Varieties, Ratio-Covarieties, and Trees

Order-theoretic and in-tree theory of Frobenius varieties, covarieties, Frobenius pseudo-varieties,
and ratio-covarieties of numerical semigroups `S : AddSubmonoid ℕ` (`S.IsNumericalSemigroup`),
reusing `PaperLib.Combinatorics.Digraph.InTree` and
`PaperLib.NumberTheory.NumericalSemigroup.SpecialGap`:

1. **Canonical semigroups**: `deltaSemigroup F` (`{0} ∪ {n | F < n}`) and
   `mulFrobMinSemigroup m F` (`{n | m ∣ n ∨ F < n}`), with invariants and minimal generators.
2. **Frobenius varieties**: `IsFrobeniusVariety`, `top_mem`, `frobeniusVarietyDigraph`, strict
   in-tree at `⊤`, depth `g(S)`, and `childrenSet` via minimal-generator erasure.
3. **Covarieties**: `IsCovariety`, `covarietyDigraph`, strict in-tree at minimum `M`, depth
   `g(M) - g(S)`, and `childrenSet` via special-gap insertion below `m(S)`.
4. **Frobenius pseudo-varieties**: `IsFrobeniusPseudoVariety`, `frobeniusPseudoVarietyDigraph`,
   strict in-tree at maximum `M`, depth `g(S) - g(M)`, and `childrenSet` via erasure.
5. **Ratio-covarieties**: `IsRatioCovariety`, `ratioCovarietyDigraph`, strict in-tree at minimum
   `M`, depth `g(M) - g(S)`, and `childrenSet` via special-gap insertion in `(m(S), r(S))`.
6. **Ambient families & witnesses**: all numerical semigroups, fixed `F`, fixed `m ≥ 2`, fixed
   `(m, F)` (`m ≤ F + 1`, `¬ m ∣ F`), separating non-examples, and tree witnesses.

## Main declarations

- `AddSubmonoid.deltaSemigroup`, `AddSubmonoid.mem_deltaSemigroup_iff`,
  `AddSubmonoid.isNumericalSemigroup_deltaSemigroup`, `AddSubmonoid.deltaSemigroup_zero`,
  `AddSubmonoid.numericalFrobenius_deltaSemigroup`,
  `AddSubmonoid.numericalMultiplicity_deltaSemigroup`, `AddSubmonoid.numericalGenus_deltaSemigroup`,
  `AddSubmonoid.minimalGenerators_deltaSemigroup`.
- `AddSubmonoid.mulFrobMinSemigroup`, `AddSubmonoid.mem_mulFrobMinSemigroup_iff`,
  `AddSubmonoid.isNumericalSemigroup_mulFrobMinSemigroup`,
  `AddSubmonoid.numericalMultiplicity_mulFrobMinSemigroup`,
  `AddSubmonoid.numericalFrobenius_mulFrobMinSemigroup`.
- `AddSubmonoid.IsFrobeniusVariety`, `AddSubmonoid.IsFrobeniusVariety.top_mem`,
  `AddSubmonoid.frobeniusVarietyDigraph`, `AddSubmonoid.frobeniusVarietyDigraph_adj_iff`,
  `AddSubmonoid.IsFrobeniusVariety.isStrictRootedInTree`,
  `AddSubmonoid.IsFrobeniusVariety.inTreeDepth_eq_numericalGenus`,
  `AddSubmonoid.IsFrobeniusVariety.mem_childrenSet_iff`.
- `AddSubmonoid.IsCovariety`, `AddSubmonoid.covarietyDigraph`, `AddSubmonoid.IsCovariety.adj_iff`,
  `AddSubmonoid.IsCovariety.isStrictRootedInTree`, `AddSubmonoid.IsCovariety.inTreeDepth_eq`,
  `AddSubmonoid.IsCovariety.mem_childrenSet_iff`.
- `AddSubmonoid.IsFrobeniusPseudoVariety`, `AddSubmonoid.frobeniusPseudoVarietyDigraph`,
  `AddSubmonoid.IsFrobeniusPseudoVariety.adj_iff`,
  `AddSubmonoid.IsFrobeniusPseudoVariety.isStrictRootedInTree`,
  `AddSubmonoid.IsFrobeniusPseudoVariety.inTreeDepth_eq`,
  `AddSubmonoid.IsFrobeniusPseudoVariety.mem_childrenSet_iff`.
- `AddSubmonoid.IsRatioCovariety`, `AddSubmonoid.ratioCovarietyDigraph`,
  `AddSubmonoid.IsRatioCovariety.adj_iff`, `AddSubmonoid.IsRatioCovariety.isStrictRootedInTree`,
  `AddSubmonoid.IsRatioCovariety.inTreeDepth_eq`,
  `AddSubmonoid.IsRatioCovariety.mem_childrenSet_iff`.
- `AddSubmonoid.isFrobeniusVariety_numericalSemigroups`, `AddSubmonoid.isCovariety_fixedFrobenius`,
  `AddSubmonoid.isFrobeniusPseudoVariety_fixedMultiplicity`,
  `AddSubmonoid.isRatioCovariety_fixedMultiplicity_fixedFrobenius`.

## References

* Mario Casas, José A. Madrid, J. C. Rosales, *Internal numerical semigroups*, arXiv:2608.19984
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AddSubmonoid

section Helpers

private lemma numericalGenus_le_of_le {S T : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hle : S ≤ T) : T.numericalGenus ≤ S.numericalGenus := by
  rw [numericalGenus_def, numericalGenus_def]
  exact Set.ncard_le_ncard (fun n hn ↦ by
    rw [mem_numericalGaps] at hn ⊢; exact fun hnS ↦ hn (hle hnS)) hS.finite_numericalGaps

private lemma inTree_of_next {V : Type*} (D : Digraph V) (r : V) (next : ∀ u, u ≠ r → V)
    (rank : V → ℕ) (hadj_ne : ∀ (u : V) (hu : u ≠ r) (v : V), D.Adj u v ↔ v = next u hu)
    (hsink : ∀ v, ¬ D.Adj r v) (hrank_root : rank r = 0)
    (hrank_step : ∀ (u : V) (hu : u ≠ r), rank (next u hu) + 1 = rank u) :
    D.IsStrictRootedInTree r ∧ ∀ u : V, D.inTreeDepth r u = rank u := by
  classical
  have hT : D.IsStrictRootedInTree r := by
    refine Digraph.isStrictRootedInTree_of_parentMap D r
      (fun u ↦ if h : u = r then r else next u h) rank (fun u v ↦ ?_) (fun u hne ↦ ?_)
    · split_ifs with h
      · subst h; simp [hsink v]
      · rw [hadj_ne u h v]; exact ⟨fun hv ↦ ⟨h, hv.symm⟩, fun ⟨_, hv⟩ ↦ hv.symm⟩
    · split_ifs with h
      · exact absurd h hne
      · have hs := hrank_step u h; omega
  refine ⟨hT, fun u ↦ ?_⟩
  have hmain : ∀ n (x : V), rank x = n → D.inTreeDepth r x = n := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx; by_cases hxr : x = r
      · subst hxr; rw [Digraph.inTreeDepth_root, ← hx, hrank_root]
      · have hs := hrank_step x hxr
        rw [hT.inTreeDepth_eq_succ_of_adj ((hadj_ne x hxr _).mpr rfl),
          ih (rank (next x hxr)) (by omega) (next x hxr) rfl]; omega
  exact hmain (rank u) u rfl

private lemma natCast_image_eq_insert_numericalFrobenius_iff {S T : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    ((Nat.cast '' (T : Set ℕ) : Set ℤ) =
        insert S.numericalFrobenius (Nat.cast '' (S : Set ℕ))) ↔
      S ≠ ⊤ ∧ T = S.insertFrobenius := by
  constructor
  · intro hEq
    have hne : S ≠ ⊤ := by
      rintro rfl
      have hmem : (-1 : ℤ) ∈ (Nat.cast '' (T : Set ℕ) : Set ℤ) := by
        rw [hEq, numericalFrobenius_top]; exact Set.mem_insert _ _
      rcases hmem with ⟨n, -, hn⟩; omega
    have hf : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
      Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hne)
    refine ⟨hne, SetLike.coe_injective ?_⟩
    rw [coe_insertFrobenius hS hne]
    have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := fun _ _ h ↦ by omega
    apply Set.image_injective.mpr hinj; rw [hEq, Set.image_insert_eq, hf]
  · rintro ⟨hne, rfl⟩
    have hf : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
      Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hne)
    rw [coe_insertFrobenius hS hne, Set.image_insert_eq, hf]

private lemma insertFrobenius_eq_iff_exists_eraseMinGen {S Q : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hQ : Q.IsNumericalSemigroup) :
    (Q ≠ ⊤ ∧ S = Q.insertFrobenius) ↔
      ∃ x ∈ S.minimalGenerators, S.numericalFrobenius < (x : ℤ) ∧ Q = S.eraseMinGen x := by
  constructor
  · rintro ⟨hQne, hS_eq⟩
    refine ⟨Q.numericalFrobenius.toNat, ?_, ?_, ?_⟩
    · rw [hS_eq]; exact numericalFrobenius_toNat_mem_minimalGenerators_insertFrobenius hQ hQne
    · have hf : (Q.numericalFrobenius.toNat : ℤ) = Q.numericalFrobenius :=
        Int.toNat_of_nonneg (numericalFrobenius_nonneg hQ hQne)
      rw [hS_eq, hf]; exact numericalFrobenius_insertFrobenius_lt hQ hQne
    · rw [hS_eq, eraseMinGen_insertFrobenius hQ hQne]
  · rintro ⟨x, hx, hgt, rfl⟩
    refine ⟨fun htop ↦ ?_, (insertFrobenius_eraseMinGen hS hx hgt).symm⟩
    have hxmem : x ∈ S.eraseMinGen x := htop.symm ▸ trivial
    exact ((mem_eraseMinGen_iff hx).mp hxmem).2 rfl

end Helpers

section CanonicalSemigroups

/-- The half-line numerical semigroup `{0} ∪ {n : ℕ | F < n}` with Frobenius number `F` (for
`0 < F`, and `⊤` when `F = 0`). -/
def deltaSemigroup (F : ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | n = 0 ∨ F < n}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> [exact Or.inl rfl;
      exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega)]

/-- Definitional carrier characterization of `AddSubmonoid.deltaSemigroup`. -/
lemma deltaSemigroup_def (F : ℕ) : (deltaSemigroup F : Set ℕ) = {n : ℕ | n = 0 ∨ F < n} := rfl

/-- Membership characterization for `AddSubmonoid.deltaSemigroup`. -/
@[simp, grind =]
theorem mem_deltaSemigroup_iff {F n : ℕ} : n ∈ deltaSemigroup F ↔ n = 0 ∨ F < n := .rfl

/-- For every `F : ℕ`, `deltaSemigroup F` is a numerical semigroup. -/
theorem isNumericalSemigroup_deltaSemigroup (F : ℕ) : (deltaSemigroup F).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr ⟨F + 1, fun _ hn ↦ Or.inr (by omega)⟩

/-- At `F = 0`, `deltaSemigroup 0` equals `⊤`. -/
@[simp] theorem deltaSemigroup_zero : deltaSemigroup 0 = ⊤ := by
  ext n; simp only [mem_deltaSemigroup_iff, mem_top, iff_true]; omega

/-- For `0 < F`, `deltaSemigroup F` has Frobenius number `F`. -/
theorem numericalFrobenius_deltaSemigroup {F : ℕ} (hF : 0 < F) :
    (deltaSemigroup F).numericalFrobenius = F :=
  (numericalFrobenius_eq_natCast_iff _ F).mpr ⟨by simp [hF.ne'], fun _ hk ↦ Or.inr hk⟩

/-- For every `F : ℕ`, `deltaSemigroup F` has multiplicity `F + 1`. -/
theorem numericalMultiplicity_deltaSemigroup (F : ℕ) :
    (deltaSemigroup F).numericalMultiplicity = F + 1 := by
  have hS := isNumericalSemigroup_deltaSemigroup F
  refine le_antisymm (numericalMultiplicity_le (Or.inr (Nat.lt_succ_self F)) (Nat.succ_pos F)) ?_
  have hmem := numericalMultiplicity_mem hS; have hpos := numericalMultiplicity_pos hS
  rw [mem_deltaSemigroup_iff] at hmem; omega

/-- For every `F : ℕ`, `deltaSemigroup F` has genus `F`. -/
theorem numericalGenus_deltaSemigroup (F : ℕ) : (deltaSemigroup F).numericalGenus = F := by
  have hgaps : (deltaSemigroup F).numericalGaps = (Finset.Ico 1 (F + 1) : Set ℕ) := by
    ext n; simp only [mem_numericalGaps, mem_deltaSemigroup_iff, Finset.mem_coe, Finset.mem_Ico]
    omega
  rw [numericalGenus_def, hgaps, Set.ncard_coe_finset, Nat.card_Ico]; omega

/-- For every `F : ℕ`, the minimal generators of `deltaSemigroup F` are `Set.Icc (F + 1)
(2 * F + 1)` (reducing to `{1}` when `F = 0`). -/
theorem minimalGenerators_deltaSemigroup (F : ℕ) :
    (deltaSemigroup F).minimalGenerators = Set.Icc (F + 1) (2 * F + 1) := by
  ext n; rw [mem_minimalGenerators_iff, isMinimalGenerator_iff, mem_deltaSemigroup_iff, Set.mem_Icc]
  constructor
  · rintro ⟨hn, hpos, hnd⟩; refine ⟨by omega, ?_⟩
    by_contra! hhi
    exact hnd (F + 1) (Or.inr (by omega)) (n - (F + 1)) (Or.inr (by omega))
      (Nat.succ_pos F) (by omega) (by omega)
  · rintro ⟨hlo, hhi⟩; refine ⟨Or.inr (by omega), by omega, fun a ha b hb hap hbpos _ ↦ ?_⟩
    rw [mem_deltaSemigroup_iff] at ha hb; omega

/-- The minimal semigroup `mulFrobMinSemigroup m F` with carrier `{n : ℕ | m ∣ n ∨ F < n}`
(equal to `deltaSemigroup F` when `m = 0` and to `⊤` when `m = 1`). -/
def mulFrobMinSemigroup (m F : ℕ) : AddSubmonoid ℕ where
  carrier := {n : ℕ | m ∣ n ∨ F < n}
  zero_mem' := Or.inl (dvd_zero m)
  add_mem' {a b} ha hb := by
    rcases ha with ha | ha <;> [rcases hb with hb | hb <;> [exact Or.inl (dvd_add ha hb);
      exact Or.inr (by omega)]; exact Or.inr (by omega)]

/-- Definitional carrier characterization of `AddSubmonoid.mulFrobMinSemigroup`. -/
lemma mulFrobMinSemigroup_def (m F : ℕ) :
    (mulFrobMinSemigroup m F : Set ℕ) = {n : ℕ | m ∣ n ∨ F < n} := rfl

/-- Membership characterization for `AddSubmonoid.mulFrobMinSemigroup`. -/
@[simp, grind =]
theorem mem_mulFrobMinSemigroup_iff {m F n : ℕ} : n ∈ mulFrobMinSemigroup m F ↔ m ∣ n ∨ F < n :=
  .rfl

/-- At `m = 0`, `mulFrobMinSemigroup 0 F` equals `deltaSemigroup F`. -/
@[simp] theorem mulFrobMinSemigroup_zero (F : ℕ) : mulFrobMinSemigroup 0 F = deltaSemigroup F := by
  ext n; simp

/-- At `m = 1`, `mulFrobMinSemigroup 1 F` equals `⊤`. -/
@[simp] theorem mulFrobMinSemigroup_one (F : ℕ) : mulFrobMinSemigroup 1 F = ⊤ := by ext n; simp

/-- For all `m, F : ℕ`, `mulFrobMinSemigroup m F` is a numerical semigroup. -/
theorem isNumericalSemigroup_mulFrobMinSemigroup (m F : ℕ) :
    (mulFrobMinSemigroup m F).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr ⟨F + 1, fun _ hn ↦ Or.inr (by omega)⟩

/-- For `2 ≤ m` and `m ≤ F + 1`, `mulFrobMinSemigroup m F` has multiplicity `m`. -/
theorem numericalMultiplicity_mulFrobMinSemigroup {m F : ℕ} (hm : 2 ≤ m) (hmF : m ≤ F + 1) :
    (mulFrobMinSemigroup m F).numericalMultiplicity = m := by
  have hS := isNumericalSemigroup_mulFrobMinSemigroup m F
  refine le_antisymm (numericalMultiplicity_le (Or.inl dvd_rfl) (by omega)) ?_
  have hmem := numericalMultiplicity_mem hS; have hpos := numericalMultiplicity_pos hS
  rw [mem_mulFrobMinSemigroup_iff] at hmem
  rcases hmem with hdvd | hlt
  · exact Nat.le_of_dvd hpos hdvd
  · omega

/-- Whenever `¬ m ∣ F`, `mulFrobMinSemigroup m F` has Frobenius number `F`. -/
theorem numericalFrobenius_mulFrobMinSemigroup {m F : ℕ} (hdvd : ¬ m ∣ F) :
    (mulFrobMinSemigroup m F).numericalFrobenius = F :=
  (numericalFrobenius_eq_natCast_iff _ F).mpr ⟨by simp [hdvd], fun _ hk ↦ Or.inr hk⟩

end CanonicalSemigroups

section FrobeniusVarieties

/-- A set `𝒱` of additive submonoids of `ℕ` is a *Frobenius variety* if it is a nonempty family
of numerical semigroups closed under finite intersections (`S ⊓ T`) and Frobenius insertion
(`S.insertFrobenius` for `S ≠ ⊤`). -/
def IsFrobeniusVariety (𝒱 : Set (AddSubmonoid ℕ)) : Prop :=
  (∀ S ∈ 𝒱, S.IsNumericalSemigroup) ∧ 𝒱.Nonempty ∧
    (∀ S ∈ 𝒱, ∀ T ∈ 𝒱, S ⊓ T ∈ 𝒱) ∧ (∀ S ∈ 𝒱, S ≠ ⊤ → S.insertFrobenius ∈ 𝒱)

/-- Definitional unfolding of `AddSubmonoid.IsFrobeniusVariety`. -/
lemma isFrobeniusVariety_def (𝒱 : Set (AddSubmonoid ℕ)) :
    IsFrobeniusVariety 𝒱 =
      ((∀ S ∈ 𝒱, S.IsNumericalSemigroup) ∧ 𝒱.Nonempty ∧
        (∀ S ∈ 𝒱, ∀ T ∈ 𝒱, S ⊓ T ∈ 𝒱) ∧ (∀ S ∈ 𝒱, S ≠ ⊤ → S.insertFrobenius ∈ 𝒱)) := rfl

/-- Characterization of `AddSubmonoid.IsFrobeniusVariety`. -/
@[grind =]
theorem isFrobeniusVariety_iff {𝒱 : Set (AddSubmonoid ℕ)} :
    IsFrobeniusVariety 𝒱 ↔
      (∀ S ∈ 𝒱, S.IsNumericalSemigroup) ∧ 𝒱.Nonempty ∧
        (∀ S ∈ 𝒱, ∀ T ∈ 𝒱, S ⊓ T ∈ 𝒱) ∧ (∀ S ∈ 𝒱, S ≠ ⊤ → S.insertFrobenius ∈ 𝒱) := .rfl

/-- Every Frobenius variety contains `⊤`. -/
theorem IsFrobeniusVariety.top_mem {𝒱 : Set (AddSubmonoid ℕ)} (h𝒱 : IsFrobeniusVariety 𝒱) :
    (⊤ : AddSubmonoid ℕ) ∈ 𝒱 := by
  have hstep : ∀ g : ℕ, ∀ S ∈ 𝒱, S.numericalGenus = g → (⊤ : AddSubmonoid ℕ) ∈ 𝒱 := by
    intro g; induction g with
    | zero => intro S hS hg0; exact (numericalGenus_eq_zero_iff (h𝒱.1 S hS)).mp hg0 ▸ hS
    | succ k ih =>
      intro S hS hgk; have hne : S ≠ ⊤ := fun htop ↦ by simp [htop] at hgk
      have hgen := numericalGenus_insertFrobenius (h𝒱.1 S hS) hne
      exact ih S.insertFrobenius (h𝒱.2.2.2 S hS hne) (by omega)
  obtain ⟨S, hS⟩ := h𝒱.2.1; exact hstep S.numericalGenus S hS rfl

/-- The parent-oriented digraph on a family `𝒱` of additive submonoids, with an arc `S → T`
whenever `T` (embedded in `ℤ`) equals `S` with `S.numericalFrobenius` adjoined. -/
def frobeniusVarietyDigraph (𝒱 : Set (AddSubmonoid ℕ)) : Digraph {S : AddSubmonoid ℕ // S ∈ 𝒱} where
  Adj S T :=
    (Nat.cast '' (T.val : Set ℕ) : Set ℤ) =
        insert S.val.numericalFrobenius (Nat.cast '' (S.val : Set ℕ))

/-- Definitional unfolding of `AddSubmonoid.frobeniusVarietyDigraph`. -/
lemma frobeniusVarietyDigraph_def (𝒱 : Set (AddSubmonoid ℕ)) :
    frobeniusVarietyDigraph 𝒱 = ⟨fun S T ↦
      (Nat.cast '' (T.val : Set ℕ) : Set ℤ) =
        insert S.val.numericalFrobenius (Nat.cast '' (S.val : Set ℕ))⟩ := rfl

/-- Adjacency characterization for `AddSubmonoid.frobeniusVarietyDigraph`. -/
@[simp, grind =]
theorem frobeniusVarietyDigraph_adj {𝒱 : Set (AddSubmonoid ℕ)}
    (S T : {S : AddSubmonoid ℕ // S ∈ 𝒱}) :
    (frobeniusVarietyDigraph 𝒱).Adj S T ↔
      (Nat.cast '' (T.val : Set ℕ) : Set ℤ) =
        insert S.val.numericalFrobenius (Nat.cast '' (S.val : Set ℕ)) := .rfl

/-- In a Frobenius variety `𝒱`, `(frobeniusVarietyDigraph 𝒱).Adj S T` holds if and only if
`S.1 ≠ ⊤` and `T.1 = S.1.insertFrobenius`. -/
theorem frobeniusVarietyDigraph_adj_iff {𝒱 : Set (AddSubmonoid ℕ)} (h𝒱 : IsFrobeniusVariety 𝒱)
    {S T : {S : AddSubmonoid ℕ // S ∈ 𝒱}} :
    (frobeniusVarietyDigraph 𝒱).Adj S T ↔ S.val ≠ ⊤ ∧ T.val = S.val.insertFrobenius := by
  rw [frobeniusVarietyDigraph_adj]
  exact natCast_image_eq_insert_numericalFrobenius_iff (h𝒱.1 S.val S.property)

private lemma frobenius_inTree {𝒱 : Set (AddSubmonoid ℕ)} (h𝒱 : IsFrobeniusVariety 𝒱) :
    (frobeniusVarietyDigraph 𝒱).IsStrictRootedInTree ⟨⊤, h𝒱.top_mem⟩ ∧
      ∀ S : {S // S ∈ 𝒱}, (frobeniusVarietyDigraph 𝒱).inTreeDepth ⟨⊤, h𝒱.top_mem⟩ S =
        S.val.numericalGenus :=
  inTree_of_next (frobeniusVarietyDigraph 𝒱) ⟨⊤, h𝒱.top_mem⟩
    (fun S hne ↦ ⟨S.val.insertFrobenius, h𝒱.2.2.2 S.val S.property fun h ↦ hne (Subtype.ext h)⟩)
    (fun S ↦ S.val.numericalGenus)
    (fun S hne T ↦ by
      rw [frobeniusVarietyDigraph_adj_iff h𝒱, Subtype.ext_iff]
      have htop : S.val ≠ ⊤ := fun h ↦ hne (Subtype.ext h)
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨htop, h⟩⟩)
    (fun T h ↦ ((frobeniusVarietyDigraph_adj_iff h𝒱).mp h).1 rfl) numericalGenus_top
    fun S hne ↦ numericalGenus_insertFrobenius (h𝒱.1 S.val S.property) fun h ↦ hne (Subtype.ext h)

/-- For any Frobenius variety `𝒱`, `frobeniusVarietyDigraph 𝒱` is a strict rooted in-tree at `⊤`.
-/
theorem IsFrobeniusVariety.isStrictRootedInTree {𝒱 : Set (AddSubmonoid ℕ)}
    (h𝒱 : IsFrobeniusVariety 𝒱) :
    (frobeniusVarietyDigraph 𝒱).IsStrictRootedInTree ⟨⊤, h𝒱.top_mem⟩ :=
  (frobenius_inTree h𝒱).1

/-- For any Frobenius variety `𝒱`, `frobeniusVarietyDigraph 𝒱` is a rooted in-tree at `⊤`. -/
theorem IsFrobeniusVariety.isRootedInTree {𝒱 : Set (AddSubmonoid ℕ)} (h𝒱 : IsFrobeniusVariety 𝒱) :
    (frobeniusVarietyDigraph 𝒱).IsRootedInTree ⟨⊤, h𝒱.top_mem⟩ :=
  h𝒱.isStrictRootedInTree.isRootedInTree

/-- Reversing the arcs of `frobeniusVarietyDigraph 𝒱` yields a `Digraph.IsRootedTree`. -/
theorem IsFrobeniusVariety.isRootedTree_reverse {𝒱 : Set (AddSubmonoid ℕ)}
    (h𝒱 : IsFrobeniusVariety 𝒱) : (frobeniusVarietyDigraph 𝒱).reverse.IsRootedTree :=
  h𝒱.isStrictRootedInTree.isRootedTree_reverse

/-- The inclusive underlying simple graph of `frobeniusVarietyDigraph 𝒱` is an undirected tree. -/
theorem IsFrobeniusVariety.isTree_toSimpleGraphInclusive {𝒱 : Set (AddSubmonoid ℕ)}
    (h𝒱 : IsFrobeniusVariety 𝒱) : (frobeniusVarietyDigraph 𝒱).toSimpleGraphInclusive.IsTree :=
  h𝒱.isStrictRootedInTree.isTree_toSimpleGraphInclusive

/-- In `frobeniusVarietyDigraph 𝒱`, the in-tree depth of `S` relative to `⊤` is `g(S)`. -/
theorem IsFrobeniusVariety.inTreeDepth_eq_numericalGenus {𝒱 : Set (AddSubmonoid ℕ)}
    (h𝒱 : IsFrobeniusVariety 𝒱) (S : {S : AddSubmonoid ℕ // S ∈ 𝒱}) :
    (frobeniusVarietyDigraph 𝒱).inTreeDepth ⟨⊤, h𝒱.top_mem⟩ S = S.val.numericalGenus :=
  (frobenius_inTree h𝒱).2 S

/-- In `frobeniusVarietyDigraph 𝒱`, `S` lies in depth level `k` relative to `⊤` iff `g(S) = k`.
-/
theorem IsFrobeniusVariety.mem_inTreeLevel_iff {𝒱 : Set (AddSubmonoid ℕ)}
    (h𝒱 : IsFrobeniusVariety 𝒱) {S : {S : AddSubmonoid ℕ // S ∈ 𝒱}} {k : ℕ} :
    S ∈ (frobeniusVarietyDigraph 𝒱).inTreeLevel ⟨⊤, h𝒱.top_mem⟩ k ↔ S.val.numericalGenus = k := by
  rw [Digraph.mem_inTreeLevel_iff, h𝒱.inTreeDepth_eq_numericalGenus S]

/-- In `frobeniusVarietyDigraph 𝒱`, `Q` is a child of `S` if and only if `Q.1 = S.1.eraseMinGen x`
for some minimal generator `x > F(S)` with `S.1.eraseMinGen x ∈ 𝒱`. -/
theorem IsFrobeniusVariety.mem_childrenSet_iff {𝒱 : Set (AddSubmonoid ℕ)}
    (h𝒱 : IsFrobeniusVariety 𝒱) {S Q : {S : AddSubmonoid ℕ // S ∈ 𝒱}} :
    Q ∈ (frobeniusVarietyDigraph 𝒱).childrenSet S ↔
      ∃ x ∈ S.val.minimalGenerators, S.val.numericalFrobenius < (x : ℤ) ∧
        S.val.eraseMinGen x ∈ 𝒱 ∧ Q.val = S.val.eraseMinGen x := by
  rw [Digraph.mem_childrenSet_iff, frobeniusVarietyDigraph_adj_iff h𝒱,
    insertFrobenius_eq_iff_exists_eraseMinGen (h𝒱.1 S.val S.property) (h𝒱.1 Q.val Q.property)]
  exact ⟨fun ⟨x, hx, hgt, hQ⟩ ↦ ⟨x, hx, hgt, hQ ▸ Q.property, hQ⟩,
    fun ⟨x, hx, hgt, _, hQ⟩ ↦ ⟨x, hx, hgt, hQ⟩⟩

end FrobeniusVarieties

section Covarieties

/-- A set `𝒞` of additive submonoids of `ℕ` is a *covariety* if it is a family of numerical
semigroups having a least element `M`, closed under finite intersections (`S ⊓ T`), and closed under
multiplicity erasure (`S.eraseMultiplicity` for `S ≠ M`). -/
def IsCovariety (𝒞 : Set (AddSubmonoid ℕ)) : Prop :=
  (∀ S ∈ 𝒞, S.IsNumericalSemigroup) ∧ (∃ M, IsLeast 𝒞 M) ∧
    (∀ S ∈ 𝒞, ∀ T ∈ 𝒞, S ⊓ T ∈ 𝒞) ∧
    (∀ S ∈ 𝒞, ∀ M, IsLeast 𝒞 M → S ≠ M → S.eraseMultiplicity ∈ 𝒞)

/-- Definitional unfolding of `AddSubmonoid.IsCovariety`. -/
lemma isCovariety_def (𝒞 : Set (AddSubmonoid ℕ)) :
    IsCovariety 𝒞 =
      ((∀ S ∈ 𝒞, S.IsNumericalSemigroup) ∧ (∃ M, IsLeast 𝒞 M) ∧
        (∀ S ∈ 𝒞, ∀ T ∈ 𝒞, S ⊓ T ∈ 𝒞) ∧
        (∀ S ∈ 𝒞, ∀ M, IsLeast 𝒞 M → S ≠ M → S.eraseMultiplicity ∈ 𝒞)) := rfl

/-- Characterization of `AddSubmonoid.IsCovariety`. -/
@[grind =]
theorem isCovariety_iff {𝒞 : Set (AddSubmonoid ℕ)} :
    IsCovariety 𝒞 ↔
      (∀ S ∈ 𝒞, S.IsNumericalSemigroup) ∧ (∃ M, IsLeast 𝒞 M) ∧
        (∀ S ∈ 𝒞, ∀ T ∈ 𝒞, S ⊓ T ∈ 𝒞) ∧
        (∀ S ∈ 𝒞, ∀ M, IsLeast 𝒞 M → S ≠ M → S.eraseMultiplicity ∈ 𝒞) := .rfl

/-- In a covariety `𝒞` with minimum `M`, every member `S ∈ 𝒞` satisfies `S.numericalGenus ≤
M.numericalGenus`. -/
theorem IsCovariety.numericalGenus_le {𝒞 : Set (AddSubmonoid ℕ)} (h𝒞 : IsCovariety 𝒞)
    {M : AddSubmonoid ℕ} (hM : IsLeast 𝒞 M) {S : AddSubmonoid ℕ} (hS : S ∈ 𝒞) :
    S.numericalGenus ≤ M.numericalGenus :=
  numericalGenus_le_of_le (h𝒞.1 M hM.1) (hM.2 hS)

/-- The parent-oriented digraph on a family `𝒞` of additive submonoids, with an arc `S → T`
whenever `T = S \ {m(S)}`. -/
def covarietyDigraph (𝒞 : Set (AddSubmonoid ℕ)) : Digraph {S : AddSubmonoid ℕ // S ∈ 𝒞} where
  Adj S T := (T.val : Set ℕ) = (S.val : Set ℕ) \ {S.val.numericalMultiplicity}

/-- Definitional unfolding of `AddSubmonoid.covarietyDigraph`. -/
lemma covarietyDigraph_def (𝒞 : Set (AddSubmonoid ℕ)) :
    covarietyDigraph 𝒞 =
      ⟨fun S T ↦ (T.val : Set ℕ) = (S.val : Set ℕ) \ {S.val.numericalMultiplicity}⟩ := rfl

/-- Adjacency characterization for `AddSubmonoid.covarietyDigraph`. -/
@[simp, grind =]
theorem covarietyDigraph_adj {𝒞 : Set (AddSubmonoid ℕ)} (S T : {S : AddSubmonoid ℕ // S ∈ 𝒞}) :
    (covarietyDigraph 𝒞).Adj S T ↔
      (T.val : Set ℕ) = (S.val : Set ℕ) \ {S.val.numericalMultiplicity} := .rfl

/-- In a covariety `𝒞` with minimum `M`, `(covarietyDigraph 𝒞).Adj S T` holds if and only if
`S.1 ≠ M` and `T.1 = S.1.eraseMultiplicity`. -/
theorem IsCovariety.adj_iff {𝒞 : Set (AddSubmonoid ℕ)} (h𝒞 : IsCovariety 𝒞) {M : AddSubmonoid ℕ}
    (hM : IsLeast 𝒞 M) {S T : {S : AddSubmonoid ℕ // S ∈ 𝒞}} :
    (covarietyDigraph 𝒞).Adj S T ↔ S.val ≠ M ∧ T.val = S.val.eraseMultiplicity := by
  have hS := h𝒞.1 S.val S.property
  rw [covarietyDigraph_adj, ← coe_eraseMultiplicity hS, SetLike.coe_set_eq]
  refine ⟨fun hT ↦ ⟨fun hSM ↦ ?_, hT⟩, fun h ↦ h.2⟩
  have hM_ns := h𝒞.1 M hM.1
  have hm_mem : M.numericalMultiplicity ∈ T.val := hM.2 T.property (numericalMultiplicity_mem hM_ns)
  rw [hT, hSM, mem_eraseMultiplicity_iff hM_ns] at hm_mem; exact hm_mem.2 rfl

private lemma covariety_inTree {𝒞 : Set (AddSubmonoid ℕ)} (h𝒞 : IsCovariety 𝒞)
    {M : AddSubmonoid ℕ} (hM : IsLeast 𝒞 M) :
    (covarietyDigraph 𝒞).IsStrictRootedInTree ⟨M, hM.1⟩ ∧
      ∀ S : {S // S ∈ 𝒞}, (covarietyDigraph 𝒞).inTreeDepth ⟨M, hM.1⟩ S =
        M.numericalGenus - S.val.numericalGenus :=
  inTree_of_next (covarietyDigraph 𝒞) ⟨M, hM.1⟩
    (fun S hne ↦ ⟨S.val.eraseMultiplicity, h𝒞.2.2.2 S.val S.property M hM fun h ↦ hne
        (Subtype.ext h)⟩)
    (fun S ↦ M.numericalGenus - S.val.numericalGenus)
    (fun S hne T ↦ by
      rw [h𝒞.adj_iff hM, Subtype.ext_iff]
      have hSM : S.val ≠ M := fun h ↦ hne (Subtype.ext h)
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSM, h⟩⟩)
    (fun T h ↦ ((h𝒞.adj_iff hM).mp h).1 rfl) (Nat.sub_self _)
    fun S hne ↦ by
      have hSM : S.val ≠ M := fun h ↦ hne (Subtype.ext h)
      have hgen := numericalGenus_eraseMultiplicity (h𝒞.1 S.val S.property)
      have hle := h𝒞.numericalGenus_le hM (h𝒞.2.2.2 S.val S.property M hM hSM); dsimp only; omega

/-- For any covariety `𝒞` with minimum `M`, `covarietyDigraph 𝒞` is a strict rooted in-tree at `M`.
-/
theorem IsCovariety.isStrictRootedInTree {𝒞 : Set (AddSubmonoid ℕ)} (h𝒞 : IsCovariety 𝒞)
    {M : AddSubmonoid ℕ} (hM : IsLeast 𝒞 M) :
    (covarietyDigraph 𝒞).IsStrictRootedInTree ⟨M, hM.1⟩ := (covariety_inTree h𝒞 hM).1

/-- For any covariety `𝒞` with minimum `M`, `covarietyDigraph 𝒞` is a rooted in-tree at `M`. -/
theorem IsCovariety.isRootedInTree {𝒞 : Set (AddSubmonoid ℕ)} (h𝒞 : IsCovariety 𝒞)
    {M : AddSubmonoid ℕ} (hM : IsLeast 𝒞 M) :
    (covarietyDigraph 𝒞).IsRootedInTree ⟨M, hM.1⟩ := (h𝒞.isStrictRootedInTree hM).isRootedInTree

/-- Reversing the arcs of `covarietyDigraph 𝒞` yields a `Digraph.IsRootedTree`. -/
theorem IsCovariety.isRootedTree_reverse {𝒞 : Set (AddSubmonoid ℕ)} (h𝒞 : IsCovariety 𝒞)
    {M : AddSubmonoid ℕ} (hM : IsLeast 𝒞 M) : (covarietyDigraph 𝒞).reverse.IsRootedTree :=
  (h𝒞.isStrictRootedInTree hM).isRootedTree_reverse

/-- The inclusive underlying simple graph of `covarietyDigraph 𝒞` is an undirected tree. -/
theorem IsCovariety.isTree_toSimpleGraphInclusive {𝒞 : Set (AddSubmonoid ℕ)} (h𝒞 : IsCovariety 𝒞)
    {M : AddSubmonoid ℕ} (hM : IsLeast 𝒞 M) : (covarietyDigraph 𝒞).toSimpleGraphInclusive.IsTree :=
  (h𝒞.isStrictRootedInTree hM).isTree_toSimpleGraphInclusive

/-- In `covarietyDigraph 𝒞`, the in-tree depth of `S` relative to `M` is `g(M) - g(S)`. -/
theorem IsCovariety.inTreeDepth_eq {𝒞 : Set (AddSubmonoid ℕ)} (h𝒞 : IsCovariety 𝒞)
    {M : AddSubmonoid ℕ} (hM : IsLeast 𝒞 M) (S : {S : AddSubmonoid ℕ // S ∈ 𝒞}) :
    (covarietyDigraph 𝒞).inTreeDepth ⟨M, hM.1⟩ S = M.numericalGenus - S.val.numericalGenus :=
  (covariety_inTree h𝒞 hM).2 S

/-- In `covarietyDigraph 𝒞`, `S` lies in depth level `k` relative to `M` iff `g(M) - g(S) = k`.
-/
theorem IsCovariety.mem_inTreeLevel_iff {𝒞 : Set (AddSubmonoid ℕ)} (h𝒞 : IsCovariety 𝒞)
    {M : AddSubmonoid ℕ} (hM : IsLeast 𝒞 M) {S : {S : AddSubmonoid ℕ // S ∈ 𝒞}} {k : ℕ} :
    S ∈ (covarietyDigraph 𝒞).inTreeLevel ⟨M, hM.1⟩ k ↔
      M.numericalGenus - S.val.numericalGenus = k := by
  rw [Digraph.mem_inTreeLevel_iff, h𝒞.inTreeDepth_eq hM S]

/-- In `covarietyDigraph 𝒞`, `Q` is a child of `S` if and only if `Q.1 = S.1.insertSpecialGap x`
for some special gap `x < m(S)` with `S.1.insertSpecialGap x ∈ 𝒞`. -/
theorem IsCovariety.mem_childrenSet_iff {𝒞 : Set (AddSubmonoid ℕ)} (h𝒞 : IsCovariety 𝒞)
    {S Q : {S : AddSubmonoid ℕ // S ∈ 𝒞}} :
    Q ∈ (covarietyDigraph 𝒞).childrenSet S ↔
      ∃ x ∈ S.val.specialGaps, x < S.val.numericalMultiplicity ∧
        S.val.insertSpecialGap x ∈ 𝒞 ∧ Q.val = S.val.insertSpecialGap x := by
  rw [Digraph.mem_childrenSet_iff, covarietyDigraph_adj]
  have hS := h𝒞.1 S.val S.property; have hQ := h𝒞.1 Q.val Q.property
  constructor
  · intro hcoe
    let x := Q.val.numericalMultiplicity
    have hx_not : x ∉ S.val := by rw [← SetLike.mem_coe, hcoe]; exact fun h ↦ h.2 rfl
    have hQ_ins : (Q.val : Set ℕ) = insert x (S.val : Set ℕ) := by
      rw [hcoe, Set.insert_sdiff_singleton, Set.insert_eq_of_mem (numericalMultiplicity_mem hQ)]
    have hx_sg : x ∈ S.val.specialGaps := mem_specialGaps_iff.mpr ⟨hx_not, Q.val, hQ, hQ_ins⟩
    have hx_lt : x < S.val.numericalMultiplicity := by
      have hm_in_Q : S.val.numericalMultiplicity ∈ (Q.val : Set ℕ) := by
        rw [hQ_ins]; exact Set.mem_insert_of_mem _ (numericalMultiplicity_mem hS)
      have hle := numericalMultiplicity_le hm_in_Q (numericalMultiplicity_pos hS)
      exact lt_of_le_of_ne hle fun heq ↦ hx_not (heq ▸ numericalMultiplicity_mem hS)
    have hQ_eq : Q.val = S.val.insertSpecialGap x :=
      SetLike.coe_injective (by rw [coe_insertSpecialGap hx_sg, hQ_ins])
    exact ⟨x, hx_sg, hx_lt, hQ_eq ▸ Q.property, hQ_eq⟩
  · rintro ⟨x, hx_sg, hx_lt, _, hQ_eq⟩
    rw [hQ_eq, numericalMultiplicity_insertSpecialGap_of_lt hS hx_sg hx_lt,
      coe_insertSpecialGap hx_sg, Set.insert_sdiff_self_of_notMem hx_sg.1]

end Covarieties

section FrobeniusPseudoVarieties

/-- A set `P` of additive submonoids of `ℕ` is a *Frobenius pseudo-variety* if it is a family of
numerical semigroups having a greatest element `M`, closed under finite intersections (`S ⊓ T`),
and closed under Frobenius insertion (`S.insertFrobenius` for `S ≠ M`). -/
def IsFrobeniusPseudoVariety (P : Set (AddSubmonoid ℕ)) : Prop :=
  (∀ S ∈ P, S.IsNumericalSemigroup) ∧ (∃ M, IsGreatest P M) ∧
    (∀ S ∈ P, ∀ T ∈ P, S ⊓ T ∈ P) ∧
    (∀ S ∈ P, ∀ M, IsGreatest P M → S ≠ M → S.insertFrobenius ∈ P)

/-- Definitional unfolding of `AddSubmonoid.IsFrobeniusPseudoVariety`. -/
lemma isFrobeniusPseudoVariety_def (P : Set (AddSubmonoid ℕ)) :
    IsFrobeniusPseudoVariety P =
      ((∀ S ∈ P, S.IsNumericalSemigroup) ∧ (∃ M, IsGreatest P M) ∧
        (∀ S ∈ P, ∀ T ∈ P, S ⊓ T ∈ P) ∧
        (∀ S ∈ P, ∀ M, IsGreatest P M → S ≠ M → S.insertFrobenius ∈ P)) := rfl

/-- Characterization of `AddSubmonoid.IsFrobeniusPseudoVariety`. -/
@[grind =]
theorem isFrobeniusPseudoVariety_iff {P : Set (AddSubmonoid ℕ)} :
    IsFrobeniusPseudoVariety P ↔
      (∀ S ∈ P, S.IsNumericalSemigroup) ∧ (∃ M, IsGreatest P M) ∧
        (∀ S ∈ P, ∀ T ∈ P, S ⊓ T ∈ P) ∧
        (∀ S ∈ P, ∀ M, IsGreatest P M → S ≠ M → S.insertFrobenius ∈ P) := .rfl

/-- In a Frobenius pseudo-variety `P` with maximum `M`, `M.numericalGenus ≤ S.numericalGenus`. -/
theorem IsFrobeniusPseudoVariety.numericalGenus_le {P : Set (AddSubmonoid ℕ)}
    (hP : IsFrobeniusPseudoVariety P) {M : AddSubmonoid ℕ} (hM : IsGreatest P M)
    {S : AddSubmonoid ℕ} (hS : S ∈ P) : M.numericalGenus ≤ S.numericalGenus :=
  numericalGenus_le_of_le (hP.1 S hS) (hM.2 hS)

/-- Every Frobenius variety has `⊤` as its greatest element. -/
theorem IsFrobeniusVariety.isGreatest_top {𝒱 : Set (AddSubmonoid ℕ)}
    (h𝒱 : IsFrobeniusVariety 𝒱) : IsGreatest 𝒱 ⊤ := ⟨h𝒱.top_mem, fun _ _ ↦ le_top⟩

/-- Every Frobenius variety is a Frobenius pseudo-variety (with greatest element `⊤`). -/
theorem IsFrobeniusVariety.isFrobeniusPseudoVariety {𝒱 : Set (AddSubmonoid ℕ)}
    (h𝒱 : IsFrobeniusVariety 𝒱) : IsFrobeniusPseudoVariety 𝒱 :=
  ⟨h𝒱.1, ⟨⊤, h𝒱.isGreatest_top⟩, h𝒱.2.2.1, fun S hS M hM hne ↦ by
    have hMtop : M = ⊤ := hM.unique h𝒱.isGreatest_top
    exact h𝒱.2.2.2 S hS (hMtop ▸ hne)⟩

/-- The parent-oriented digraph on a family `P` of additive submonoids, with an arc `S → T`
whenever `T` (embedded in `ℤ`) equals `S` with `S.numericalFrobenius` adjoined. -/
def frobeniusPseudoVarietyDigraph (P : Set (AddSubmonoid ℕ)) :
    Digraph {S : AddSubmonoid ℕ // S ∈ P} where
  Adj S T :=
    (Nat.cast '' (T.val : Set ℕ) : Set ℤ) =
        insert S.val.numericalFrobenius (Nat.cast '' (S.val : Set ℕ))

/-- Definitional unfolding of `AddSubmonoid.frobeniusPseudoVarietyDigraph`. -/
lemma frobeniusPseudoVarietyDigraph_def (P : Set (AddSubmonoid ℕ)) :
    frobeniusPseudoVarietyDigraph P = ⟨fun S T ↦
      (Nat.cast '' (T.val : Set ℕ) : Set ℤ) =
        insert S.val.numericalFrobenius (Nat.cast '' (S.val : Set ℕ))⟩ := rfl

/-- Adjacency characterization for `AddSubmonoid.frobeniusPseudoVarietyDigraph`. -/
@[simp, grind =]
theorem frobeniusPseudoVarietyDigraph_adj {P : Set (AddSubmonoid ℕ)}
    (S T : {S : AddSubmonoid ℕ // S ∈ P}) :
    (frobeniusPseudoVarietyDigraph P).Adj S T ↔
      (Nat.cast '' (T.val : Set ℕ) : Set ℤ) =
        insert S.val.numericalFrobenius (Nat.cast '' (S.val : Set ℕ)) := .rfl

private lemma pseudo_ne_top_of_ne_greatest {P : Set (AddSubmonoid ℕ)} {M : AddSubmonoid ℕ}
    (hM : IsGreatest P M) {S : AddSubmonoid ℕ} (hS : S ∈ P) (hne : S ≠ M) : S ≠ ⊤ :=
  fun htop ↦ hne (le_antisymm (hM.2 hS) (htop ▸ le_top))

/-- In a Frobenius pseudo-variety `P` with maximum `M`, `(frobeniusPseudoVarietyDigraph P).Adj S T`
holds if and only if `S.1 ≠ M` and `T.1 = S.1.insertFrobenius`. -/
theorem IsFrobeniusPseudoVariety.adj_iff {P : Set (AddSubmonoid ℕ)}
    (hP : IsFrobeniusPseudoVariety P) {M : AddSubmonoid ℕ} (hM : IsGreatest P M)
    {S T : {S : AddSubmonoid ℕ // S ∈ P}} :
    (frobeniusPseudoVarietyDigraph P).Adj S T ↔ S.val ≠ M ∧ T.val = S.val.insertFrobenius := by
  have hS := hP.1 S.val S.property
  rw [frobeniusPseudoVarietyDigraph_adj, natCast_image_eq_insert_numericalFrobenius_iff hS]
  refine ⟨fun ⟨hne_top, hT⟩ ↦ ⟨fun hSM ↦ ?_, hT⟩,
    fun ⟨hne_M, hT⟩ ↦ ⟨pseudo_ne_top_of_ne_greatest hM S.property hne_M, hT⟩⟩
  have hM_ns := hP.1 M hM.1; have hMne : M ≠ ⊤ := hSM ▸ hne_top
  have hf_mem : M.numericalFrobenius.toNat ∈ T.val := by
    rw [hT, hSM, mem_insertFrobenius_iff hM_ns hMne]; exact Or.inl rfl
  exact numericalFrobenius_toNat_notMem hM_ns hMne (hM.2 T.property hf_mem)

private lemma pseudo_inTree {P : Set (AddSubmonoid ℕ)} (hP : IsFrobeniusPseudoVariety P)
    {M : AddSubmonoid ℕ} (hM : IsGreatest P M) :
    (frobeniusPseudoVarietyDigraph P).IsStrictRootedInTree ⟨M, hM.1⟩ ∧
      ∀ S : {S // S ∈ P}, (frobeniusPseudoVarietyDigraph P).inTreeDepth ⟨M, hM.1⟩ S =
        S.val.numericalGenus - M.numericalGenus :=
  inTree_of_next (frobeniusPseudoVarietyDigraph P) ⟨M, hM.1⟩
    (fun S hne ↦ ⟨S.val.insertFrobenius, hP.2.2.2 S.val S.property M hM fun h ↦ hne
        (Subtype.ext h)⟩)
    (fun S ↦ S.val.numericalGenus - M.numericalGenus)
    (fun S hne T ↦ by
      rw [hP.adj_iff hM, Subtype.ext_iff]
      have hSM : S.val ≠ M := fun h ↦ hne (Subtype.ext h)
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSM, h⟩⟩)
    (fun T h ↦ ((hP.adj_iff hM).mp h).1 rfl) (Nat.sub_self _)
    fun S hne ↦ by
      have hSM : S.val ≠ M := fun h ↦ hne (Subtype.ext h)
      have htop := pseudo_ne_top_of_ne_greatest hM S.property hSM
      have hgen := numericalGenus_insertFrobenius (hP.1 S.val S.property) htop
      have hle := hP.numericalGenus_le hM (hP.2.2.2 S.val S.property M hM hSM); dsimp only; omega

/-- For any Frobenius pseudo-variety `P` with maximum `M`, `frobeniusPseudoVarietyDigraph P` is a
strict rooted in-tree at `⟨M, hM.1⟩`. -/
theorem IsFrobeniusPseudoVariety.isStrictRootedInTree {P : Set (AddSubmonoid ℕ)}
    (hP : IsFrobeniusPseudoVariety P) {M : AddSubmonoid ℕ} (hM : IsGreatest P M) :
    (frobeniusPseudoVarietyDigraph P).IsStrictRootedInTree ⟨M, hM.1⟩ := (pseudo_inTree hP hM).1

/-- For any Frobenius pseudo-variety `P` with maximum `M`, `frobeniusPseudoVarietyDigraph P` is a
rooted in-tree at `M`. -/
theorem IsFrobeniusPseudoVariety.isRootedInTree {P : Set (AddSubmonoid ℕ)}
    (hP : IsFrobeniusPseudoVariety P) {M : AddSubmonoid ℕ} (hM : IsGreatest P M) :
    (frobeniusPseudoVarietyDigraph P).IsRootedInTree ⟨M, hM.1⟩ :=
  (hP.isStrictRootedInTree hM).isRootedInTree

/-- Reversing the arcs of `frobeniusPseudoVarietyDigraph P` yields a `Digraph.IsRootedTree`. -/
theorem IsFrobeniusPseudoVariety.isRootedTree_reverse {P : Set (AddSubmonoid ℕ)}
    (hP : IsFrobeniusPseudoVariety P) {M : AddSubmonoid ℕ} (hM : IsGreatest P M) :
    (frobeniusPseudoVarietyDigraph P).reverse.IsRootedTree :=
  (hP.isStrictRootedInTree hM).isRootedTree_reverse

/-- The inclusive underlying simple graph of `frobeniusPseudoVarietyDigraph P` is a tree. -/
theorem IsFrobeniusPseudoVariety.isTree_toSimpleGraphInclusive {P : Set (AddSubmonoid ℕ)}
    (hP : IsFrobeniusPseudoVariety P) {M : AddSubmonoid ℕ} (hM : IsGreatest P M) :
    (frobeniusPseudoVarietyDigraph P).toSimpleGraphInclusive.IsTree :=
  (hP.isStrictRootedInTree hM).isTree_toSimpleGraphInclusive

/-- In `frobeniusPseudoVarietyDigraph P`, the depth of `S` relative to `M` is `g(S) - g(M)`. -/
theorem IsFrobeniusPseudoVariety.inTreeDepth_eq {P : Set (AddSubmonoid ℕ)}
    (hP : IsFrobeniusPseudoVariety P) {M : AddSubmonoid ℕ} (hM : IsGreatest P M)
    (S : {S : AddSubmonoid ℕ // S ∈ P}) :
    (frobeniusPseudoVarietyDigraph P).inTreeDepth ⟨M, hM.1⟩ S =
      S.val.numericalGenus - M.numericalGenus :=
  (pseudo_inTree hP hM).2 S

/-- In `frobeniusPseudoVarietyDigraph P`, `S` lies in level `k` relative to `M` iff
`g(S) - g(M) = k`. -/
theorem IsFrobeniusPseudoVariety.mem_inTreeLevel_iff {P : Set (AddSubmonoid ℕ)}
    (hP : IsFrobeniusPseudoVariety P) {M : AddSubmonoid ℕ} (hM : IsGreatest P M)
    {S : {S : AddSubmonoid ℕ // S ∈ P}} {k : ℕ} :
    S ∈ (frobeniusPseudoVarietyDigraph P).inTreeLevel ⟨M, hM.1⟩ k ↔
      S.val.numericalGenus - M.numericalGenus = k := by
  rw [Digraph.mem_inTreeLevel_iff, hP.inTreeDepth_eq hM S]

/-- In `frobeniusPseudoVarietyDigraph P`, `Q` is a child of `S` if and only if
`Q.1 = S.1.eraseMinGen x` for some minimal generator `x > F(S)` with `S.1.eraseMinGen x ∈ P`. -/
theorem IsFrobeniusPseudoVariety.mem_childrenSet_iff {P : Set (AddSubmonoid ℕ)}
    (hP : IsFrobeniusPseudoVariety P) {S Q : {S : AddSubmonoid ℕ // S ∈ P}} :
    Q ∈ (frobeniusPseudoVarietyDigraph P).childrenSet S ↔
      ∃ x ∈ S.val.minimalGenerators, S.val.numericalFrobenius < (x : ℤ) ∧
        S.val.eraseMinGen x ∈ P ∧ Q.val = S.val.eraseMinGen x := by
  rw [Digraph.mem_childrenSet_iff, frobeniusPseudoVarietyDigraph_adj,
    natCast_image_eq_insert_numericalFrobenius_iff (hP.1 Q.val Q.property),
    insertFrobenius_eq_iff_exists_eraseMinGen (hP.1 S.val S.property) (hP.1 Q.val Q.property)]
  exact ⟨fun ⟨x, hx, hgt, hQ⟩ ↦ ⟨x, hx, hgt, hQ ▸ Q.property, hQ⟩,
    fun ⟨x, hx, hgt, _, hQ⟩ ↦ ⟨x, hx, hgt, hQ⟩⟩

end FrobeniusPseudoVarieties

section RatioCovarieties

/-- A set `ℛ` of additive submonoids of `ℕ` is a *ratio-covariety* if every member is a proper
numerical semigroup (`S ≠ ⊤`), `ℛ` has a least element `M`, `ℛ` is closed under finite intersections
(`S ⊓ T`), and `ℛ` is closed under ratio erasure (`S.eraseRatio` for `S ≠ M`). -/
def IsRatioCovariety (ℛ : Set (AddSubmonoid ℕ)) : Prop :=
  (∀ S ∈ ℛ, S.IsNumericalSemigroup ∧ S ≠ ⊤) ∧ (∃ M, IsLeast ℛ M) ∧
    (∀ S ∈ ℛ, ∀ T ∈ ℛ, S ⊓ T ∈ ℛ) ∧
    (∀ S ∈ ℛ, ∀ M, IsLeast ℛ M → S ≠ M → S.eraseRatio ∈ ℛ)

/-- Definitional unfolding of `AddSubmonoid.IsRatioCovariety`. -/
lemma isRatioCovariety_def (ℛ : Set (AddSubmonoid ℕ)) :
    IsRatioCovariety ℛ =
      ((∀ S ∈ ℛ, S.IsNumericalSemigroup ∧ S ≠ ⊤) ∧ (∃ M, IsLeast ℛ M) ∧
        (∀ S ∈ ℛ, ∀ T ∈ ℛ, S ⊓ T ∈ ℛ) ∧
        (∀ S ∈ ℛ, ∀ M, IsLeast ℛ M → S ≠ M → S.eraseRatio ∈ ℛ)) := rfl

/-- Characterization of `AddSubmonoid.IsRatioCovariety`. -/
@[grind =]
theorem isRatioCovariety_iff {ℛ : Set (AddSubmonoid ℕ)} :
    IsRatioCovariety ℛ ↔
      (∀ S ∈ ℛ, S.IsNumericalSemigroup ∧ S ≠ ⊤) ∧ (∃ M, IsLeast ℛ M) ∧
        (∀ S ∈ ℛ, ∀ T ∈ ℛ, S ⊓ T ∈ ℛ) ∧
        (∀ S ∈ ℛ, ∀ M, IsLeast ℛ M → S ≠ M → S.eraseRatio ∈ ℛ) := .rfl

/-- In a ratio-covariety `ℛ` with minimum `M`, every member `S ∈ ℛ` satisfies `S.numericalGenus ≤
M.numericalGenus`. -/
theorem IsRatioCovariety.numericalGenus_le {ℛ : Set (AddSubmonoid ℕ)} (hℛ : IsRatioCovariety ℛ)
    {M : AddSubmonoid ℕ} (hM : IsLeast ℛ M) {S : AddSubmonoid ℕ} (hS : S ∈ ℛ) :
    S.numericalGenus ≤ M.numericalGenus :=
  numericalGenus_le_of_le (hℛ.1 M hM.1).1 (hM.2 hS)

/-- The parent-oriented digraph on a family `ℛ` of additive submonoids, with an arc `S → T`
whenever `T = S \ {r(S)}`. -/
def ratioCovarietyDigraph (ℛ : Set (AddSubmonoid ℕ)) : Digraph {S : AddSubmonoid ℕ // S ∈ ℛ} where
  Adj S T := (T.val : Set ℕ) = (S.val : Set ℕ) \ {S.val.numericalRatio}

/-- Definitional unfolding of `AddSubmonoid.ratioCovarietyDigraph`. -/
lemma ratioCovarietyDigraph_def (ℛ : Set (AddSubmonoid ℕ)) :
    ratioCovarietyDigraph ℛ =
      ⟨fun S T ↦ (T.val : Set ℕ) = (S.val : Set ℕ) \ {S.val.numericalRatio}⟩ := rfl

/-- Adjacency characterization for `AddSubmonoid.ratioCovarietyDigraph`. -/
@[simp, grind =]
theorem ratioCovarietyDigraph_adj {ℛ : Set (AddSubmonoid ℕ)}
    (S T : {S : AddSubmonoid ℕ // S ∈ ℛ}) :
    (ratioCovarietyDigraph ℛ).Adj S T ↔
      (T.val : Set ℕ) = (S.val : Set ℕ) \ {S.val.numericalRatio} := .rfl

/-- In a ratio-covariety `ℛ` with minimum `M`, `(ratioCovarietyDigraph ℛ).Adj S T` holds if and
only if `S.1 ≠ M` and `T.1 = S.1.eraseRatio`. -/
theorem IsRatioCovariety.adj_iff {ℛ : Set (AddSubmonoid ℕ)} (hℛ : IsRatioCovariety ℛ)
    {M : AddSubmonoid ℕ} (hM : IsLeast ℛ M) {S T : {S : AddSubmonoid ℕ // S ∈ ℛ}} :
    (ratioCovarietyDigraph ℛ).Adj S T ↔ S.val ≠ M ∧ T.val = S.val.eraseRatio := by
  have ⟨hS, hSne⟩ := hℛ.1 S.val S.property
  rw [ratioCovarietyDigraph_adj, ← coe_eraseRatio hS hSne, SetLike.coe_set_eq]
  refine ⟨fun hT ↦ ⟨fun hSM ↦ ?_, hT⟩, fun h ↦ h.2⟩
  have ⟨hM_ns, hMne⟩ := hℛ.1 M hM.1
  have hr_mem : M.numericalRatio ∈ T.val := hM.2 T.property (numericalRatio_mem hM_ns hMne)
  rw [hT, hSM, mem_eraseRatio_iff hM_ns hMne] at hr_mem; exact hr_mem.2 rfl

private lemma ratio_inTree {ℛ : Set (AddSubmonoid ℕ)} (hℛ : IsRatioCovariety ℛ)
    {M : AddSubmonoid ℕ} (hM : IsLeast ℛ M) :
    (ratioCovarietyDigraph ℛ).IsStrictRootedInTree ⟨M, hM.1⟩ ∧
      ∀ S : {S // S ∈ ℛ}, (ratioCovarietyDigraph ℛ).inTreeDepth ⟨M, hM.1⟩ S =
        M.numericalGenus - S.val.numericalGenus :=
  inTree_of_next (ratioCovarietyDigraph ℛ) ⟨M, hM.1⟩
    (fun S hne ↦ ⟨S.val.eraseRatio, hℛ.2.2.2 S.val S.property M hM fun h ↦ hne (Subtype.ext h)⟩)
    (fun S ↦ M.numericalGenus - S.val.numericalGenus)
    (fun S hne T ↦ by
      rw [hℛ.adj_iff hM, Subtype.ext_iff]
      have hSM : S.val ≠ M := fun h ↦ hne (Subtype.ext h)
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSM, h⟩⟩)
    (fun T h ↦ ((hℛ.adj_iff hM).mp h).1 rfl) (Nat.sub_self _)
    fun S hne ↦ by
      have hSM : S.val ≠ M := fun h ↦ hne (Subtype.ext h)
      have ⟨hS, hSne⟩ := hℛ.1 S.val S.property
      have hgen : S.val.eraseRatio.numericalGenus = S.val.numericalGenus + 1 := by
        rw [eraseRatio_def]
        exact numericalGenus_eraseMinGen hS (numericalRatio_mem_minimalGenerators hS hSne)
      have hle := hℛ.numericalGenus_le hM (hℛ.2.2.2 S.val S.property M hM hSM); dsimp only; omega

/-- For any ratio-covariety `ℛ` with minimum `M`, `ratioCovarietyDigraph ℛ` is a strict rooted
in-tree at `⟨M, hM.1⟩`. -/
theorem IsRatioCovariety.isStrictRootedInTree {ℛ : Set (AddSubmonoid ℕ)} (hℛ : IsRatioCovariety ℛ)
    {M : AddSubmonoid ℕ} (hM : IsLeast ℛ M) :
    (ratioCovarietyDigraph ℛ).IsStrictRootedInTree ⟨M, hM.1⟩ := (ratio_inTree hℛ hM).1

/-- For any ratio-covariety `ℛ` with minimum `M`, `ratioCovarietyDigraph ℛ` is a rooted in-tree at
`M`. -/
theorem IsRatioCovariety.isRootedInTree {ℛ : Set (AddSubmonoid ℕ)} (hℛ : IsRatioCovariety ℛ)
    {M : AddSubmonoid ℕ} (hM : IsLeast ℛ M) :
    (ratioCovarietyDigraph ℛ).IsRootedInTree ⟨M, hM.1⟩ :=
  (hℛ.isStrictRootedInTree hM).isRootedInTree

/-- Reversing the arcs of `ratioCovarietyDigraph ℛ` yields a `Digraph.IsRootedTree`. -/
theorem IsRatioCovariety.isRootedTree_reverse {ℛ : Set (AddSubmonoid ℕ)} (hℛ : IsRatioCovariety ℛ)
    {M : AddSubmonoid ℕ} (hM : IsLeast ℛ M) : (ratioCovarietyDigraph ℛ).reverse.IsRootedTree :=
  (hℛ.isStrictRootedInTree hM).isRootedTree_reverse

/-- The inclusive underlying simple graph of `ratioCovarietyDigraph ℛ` is an undirected tree. -/
theorem IsRatioCovariety.isTree_toSimpleGraphInclusive {ℛ : Set (AddSubmonoid ℕ)}
    (hℛ : IsRatioCovariety ℛ) {M : AddSubmonoid ℕ} (hM : IsLeast ℛ M) :
    (ratioCovarietyDigraph ℛ).toSimpleGraphInclusive.IsTree :=
  (hℛ.isStrictRootedInTree hM).isTree_toSimpleGraphInclusive

/-- In `ratioCovarietyDigraph ℛ`, the in-tree depth of `S` relative to `M` is `g(M) - g(S)`. -/
theorem IsRatioCovariety.inTreeDepth_eq {ℛ : Set (AddSubmonoid ℕ)} (hℛ : IsRatioCovariety ℛ)
    {M : AddSubmonoid ℕ} (hM : IsLeast ℛ M) (S : {S : AddSubmonoid ℕ // S ∈ ℛ}) :
    (ratioCovarietyDigraph ℛ).inTreeDepth ⟨M, hM.1⟩ S = M.numericalGenus - S.val.numericalGenus :=
  (ratio_inTree hℛ hM).2 S

/-- In `ratioCovarietyDigraph ℛ`, `S` lies in level `k` relative to `M` iff `g(M) - g(S) = k`. -/
theorem IsRatioCovariety.mem_inTreeLevel_iff {ℛ : Set (AddSubmonoid ℕ)} (hℛ : IsRatioCovariety ℛ)
    {M : AddSubmonoid ℕ} (hM : IsLeast ℛ M) {S : {S : AddSubmonoid ℕ // S ∈ ℛ}} {k : ℕ} :
    S ∈ (ratioCovarietyDigraph ℛ).inTreeLevel ⟨M, hM.1⟩ k ↔
      M.numericalGenus - S.val.numericalGenus = k := by
  rw [Digraph.mem_inTreeLevel_iff, hℛ.inTreeDepth_eq hM S]

/-- In `ratioCovarietyDigraph ℛ`, `Q` is a child of `S` if and only if `Q.1 = S.1.insertSpecialGap
x` for some special gap `x` satisfying `m(S) < x < r(S)` and `S.1.insertSpecialGap x ∈ ℛ`. -/
theorem IsRatioCovariety.mem_childrenSet_iff {ℛ : Set (AddSubmonoid ℕ)} (hℛ : IsRatioCovariety ℛ)
    {S Q : {S : AddSubmonoid ℕ // S ∈ ℛ}} :
    Q ∈ (ratioCovarietyDigraph ℛ).childrenSet S ↔
      ∃ x ∈ S.val.specialGaps, S.val.numericalMultiplicity < x ∧ x < S.val.numericalRatio ∧
        S.val.insertSpecialGap x ∈ ℛ ∧ Q.val = S.val.insertSpecialGap x := by
  rw [Digraph.mem_childrenSet_iff, ratioCovarietyDigraph_adj]
  have ⟨hS, hSne⟩ := hℛ.1 S.val S.property; have ⟨hQ, hQne⟩ := hℛ.1 Q.val Q.property
  constructor
  · intro hcoe
    let x := Q.val.numericalRatio
    have hS_er : S.val = Q.val.eraseRatio :=
      SetLike.coe_injective (by rw [coe_eraseRatio hQ hQne, hcoe])
    have hx_not : x ∉ S.val := by rw [← SetLike.mem_coe, hcoe]; exact fun h ↦ h.2 rfl
    have hQ_ins : (Q.val : Set ℕ) = insert x (S.val : Set ℕ) := by
      rw [hcoe, Set.insert_sdiff_singleton, Set.insert_eq_of_mem (numericalRatio_mem hQ hQne)]
    have hx_sg : x ∈ S.val.specialGaps := mem_specialGaps_iff.mpr ⟨hx_not, Q.val, hQ, hQ_ins⟩
    have hm_lt : S.val.numericalMultiplicity < x := by
      rw [hS_er, numericalMultiplicity_eraseRatio hQ hQne]
      exact numericalMultiplicity_lt_numericalRatio hQ hQne
    have hr_lt : x < S.val.numericalRatio := by
      rw [hS_er]; exact numericalRatio_lt_eraseRatio hQ hQne
    have hQ_eq : Q.val = S.val.insertSpecialGap x :=
      SetLike.coe_injective (by rw [coe_insertSpecialGap hx_sg, hQ_ins])
    exact ⟨x, hx_sg, hm_lt, hr_lt, hQ_eq ▸ Q.property, hQ_eq⟩
  · rintro ⟨x, hx_sg, hm_lt, hr_lt, _, hQ_eq⟩
    rw [← eraseRatio_insertSpecialGap hS hx_sg hm_lt hr_lt, ← hQ_eq, coe_eraseRatio hQ hQne]

end RatioCovarieties

section AmbientExamplesAndWitnesses

/-- The set `{S : AddSubmonoid ℕ | S.IsNumericalSemigroup}` of all numerical semigroups is a
Frobenius variety. -/
theorem isFrobeniusVariety_numericalSemigroups :
    IsFrobeniusVariety {S : AddSubmonoid ℕ | S.IsNumericalSemigroup} :=
  ⟨fun _ hS ↦ hS, ⟨⊤, isNumericalSemigroup_top⟩,
    fun _ hS _ hT ↦ isNumericalSemigroup_inf hS hT,
    fun _ hS _ ↦ isNumericalSemigroup_insertFrobenius hS⟩

/-- For `0 < F`, `deltaSemigroup F` is the least numerical semigroup with Frobenius number `F`. -/
theorem isLeast_fixedFrobenius_deltaSemigroup {F : ℕ} (hF : 0 < F) :
    IsLeast {S : AddSubmonoid ℕ | S.IsNumericalSemigroup ∧ S.numericalFrobenius = F}
      (deltaSemigroup F) := by
  refine ⟨⟨isNumericalSemigroup_deltaSemigroup F, numericalFrobenius_deltaSemigroup hF⟩,
    fun S ⟨hS, hSF⟩ n hn ↦ ?_⟩
  rw [mem_deltaSemigroup_iff] at hn
  rcases hn with rfl | hFn <;> [exact S.zero_mem; exact mem_of_numericalFrobenius_lt hS (by omega)]

/-- For `0 < F`, the set of numerical semigroups with Frobenius number `F` is a covariety. -/
theorem isCovariety_fixedFrobenius {F : ℕ} (hF : 0 < F) :
    IsCovariety {S : AddSubmonoid ℕ | S.IsNumericalSemigroup ∧ S.numericalFrobenius = F} := by
  refine ⟨fun _ h ↦ h.1, ⟨deltaSemigroup F, isLeast_fixedFrobenius_deltaSemigroup hF⟩,
    fun _ hS _ hT ↦ ⟨isNumericalSemigroup_inf hS.1 hT.1, by
      rw [numericalFrobenius_inf hS.1 hT.1, hS.2, hT.2, max_self]⟩,
    fun S ⟨hS, hSF⟩ M hM hne ↦ ⟨isNumericalSemigroup_eraseMultiplicity hS, ?_⟩⟩
  have hM_eq : M = deltaSemigroup F := hM.unique (isLeast_fixedFrobenius_deltaSemigroup hF)
  have hSne : S ≠ ⊤ := fun htop ↦ by simp [htop] at hSF
  have hm_lt : (S.numericalMultiplicity : ℤ) < S.numericalFrobenius := by
    by_contra! hle
    have hm_ne : S.numericalMultiplicity ≠ F := fun hmF ↦
      numericalFrobenius_toNat_notMem hS hSne (by
        have hnat : S.numericalFrobenius.toNat = S.numericalMultiplicity := by omega
        rw [hnat]; exact numericalMultiplicity_mem hS)
    have hS_le : S ≤ deltaSemigroup F := fun n hnS ↦ by
      rw [mem_deltaSemigroup_iff]
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inl rfl
      · have hmn := numericalMultiplicity_le hnS (Nat.pos_of_ne_zero hn0); exact Or.inr (by omega)
    exact hne (le_antisymm (hM_eq ▸ hS_le) (hM.2 ⟨hS, hSF⟩))
  rw [eraseMultiplicity_def]
  exact (numericalFrobenius_eraseMinGen_of_lt hS
    (numericalMultiplicity_mem_minimalGenerators hS) hm_lt).trans hSF

/-- For `2 ≤ m`, `deltaSemigroup (m - 1)` is the greatest numerical semigroup with multiplicity
`m`. -/
theorem isGreatest_fixedMultiplicity_deltaSemigroup {m : ℕ} (hm : 2 ≤ m) :
    IsGreatest {S : AddSubmonoid ℕ | S.IsNumericalSemigroup ∧ S.numericalMultiplicity = m}
      (deltaSemigroup (m - 1)) := by
  refine ⟨⟨isNumericalSemigroup_deltaSemigroup (m - 1), ?_⟩, fun S ⟨_, hSm⟩ n hn ↦ ?_⟩
  · rw [numericalMultiplicity_deltaSemigroup]; omega
  · rw [mem_deltaSemigroup_iff]
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Or.inl rfl
    · have hle := numericalMultiplicity_le hn (Nat.pos_of_ne_zero hn0); exact Or.inr (by omega)

/-- For `2 ≤ m`, the set of numerical semigroups with multiplicity `m` is a Frobenius
pseudo-variety. -/
theorem isFrobeniusPseudoVariety_fixedMultiplicity {m : ℕ} (hm : 2 ≤ m) :
    IsFrobeniusPseudoVariety
      {S : AddSubmonoid ℕ | S.IsNumericalSemigroup ∧ S.numericalMultiplicity = m} := by
  refine ⟨fun _ h ↦ h.1, ⟨deltaSemigroup (m - 1), isGreatest_fixedMultiplicity_deltaSemigroup hm⟩,
    fun _ hS _ hT ↦ ⟨isNumericalSemigroup_inf hS.1 hT.1,
      (numericalMultiplicity_inf hS.1 hT.1 (hS.2.trans hT.2.symm)).trans hS.2⟩,
    fun S ⟨hS, hSm⟩ M hM hne ↦ ⟨isNumericalSemigroup_insertFrobenius hS, ?_⟩⟩
  have hM_eq : M = deltaSemigroup (m - 1) :=
    hM.unique (isGreatest_fixedMultiplicity_deltaSemigroup hm)
  have hSne : S ≠ ⊤ := fun htop ↦ by simp [htop] at hSm; omega
  have hm_lt : (S.numericalMultiplicity : ℤ) < S.numericalFrobenius := by
    by_contra! hle
    have hm_ne : S.numericalFrobenius ≠ (m : ℤ) := fun hFm ↦
      numericalFrobenius_toNat_notMem hS hSne (by
        have hnat : S.numericalFrobenius.toNat = S.numericalMultiplicity := by omega
        rw [hnat]; exact numericalMultiplicity_mem hS)
    have hdelta_le : deltaSemigroup (m - 1) ≤ S := fun n hn ↦ by
      rw [mem_deltaSemigroup_iff] at hn
      rcases hn with rfl | hlt
      · exact S.zero_mem
      · exact mem_of_numericalFrobenius_lt hS (by omega)
    exact hne (le_antisymm (hM.2 ⟨hS, hSm⟩) (hM_eq ▸ hdelta_le))
  exact (numericalMultiplicity_insertFrobenius hS hSne hm_lt).trans hSm

/-- For `2 ≤ m`, `m ≤ F + 1`, and `¬ m ∣ F`, `mulFrobMinSemigroup m F` is the least numerical
semigroup with multiplicity `m` and Frobenius number `F`. -/
theorem isLeast_fixedMultiplicity_fixedFrobenius {m F : ℕ} (hm : 2 ≤ m) (hmF : m ≤ F + 1)
    (hdvd : ¬ m ∣ F) :
    IsLeast
      {S : AddSubmonoid ℕ |
        S.IsNumericalSemigroup ∧ S.numericalMultiplicity = m ∧ S.numericalFrobenius = F}
      (mulFrobMinSemigroup m F) := by
  refine ⟨⟨isNumericalSemigroup_mulFrobMinSemigroup m F,
    numericalMultiplicity_mulFrobMinSemigroup hm hmF,
    numericalFrobenius_mulFrobMinSemigroup hdvd⟩, fun S ⟨hS, hSm, hSF⟩ n hn ↦ ?_⟩
  rw [mem_mulFrobMinSemigroup_iff] at hn
  rcases hn with ⟨k, rfl⟩ | hFn
  · have hk : k • m ∈ S := S.nsmul_mem (hSm ▸ numericalMultiplicity_mem hS) k
    simpa [smul_eq_mul, mul_comm] using hk
  · exact mem_of_numericalFrobenius_lt hS (by omega)

/-- For `2 ≤ m`, `m ≤ F + 1`, and `¬ m ∣ F`, the set of numerical semigroups with multiplicity `m`
and Frobenius number `F` is a ratio-covariety. -/
theorem isRatioCovariety_fixedMultiplicity_fixedFrobenius {m F : ℕ} (hm : 2 ≤ m)
    (hmF : m ≤ F + 1) (hdvd : ¬ m ∣ F) :
    IsRatioCovariety
      {S : AddSubmonoid ℕ |
        S.IsNumericalSemigroup ∧ S.numericalMultiplicity = m ∧ S.numericalFrobenius = F} := by
  refine ⟨fun S ⟨hS, hSm, _⟩ ↦ ⟨hS, fun htop ↦ by simp [htop] at hSm; omega⟩,
    ⟨mulFrobMinSemigroup m F, isLeast_fixedMultiplicity_fixedFrobenius hm hmF hdvd⟩,
    fun _ hS _ hT ↦ ⟨isNumericalSemigroup_inf hS.1 hT.1,
      (numericalMultiplicity_inf hS.1 hT.1 (hS.2.1.trans hT.2.1.symm)).trans hS.2.1,
      by rw [numericalFrobenius_inf hS.1 hT.1, hS.2.2, hT.2.2, max_self]⟩,
    fun S ⟨hS, hSm, hSF⟩ M hM hne ↦ ⟨isNumericalSemigroup_eraseRatio hS, ?_, ?_⟩⟩
  · have hSne : S ≠ ⊤ := fun htop ↦ by simp [htop] at hSm; omega
    exact (numericalMultiplicity_eraseRatio hS hSne).trans hSm
  · have hM_eq : M = mulFrobMinSemigroup m F :=
      hM.unique (isLeast_fixedMultiplicity_fixedFrobenius hm hmF hdvd)
    have hSne : S ≠ ⊤ := fun htop ↦ by simp [htop] at hSm; omega
    have hr_lt : (S.numericalRatio : ℤ) < S.numericalFrobenius := by
      by_contra! hle
      have hr_ne : S.numericalRatio ≠ F := fun hrF ↦
        numericalFrobenius_toNat_notMem hS hSne (by
          have hnat : S.numericalFrobenius.toNat = S.numericalRatio := by omega
          rw [hnat]; exact numericalRatio_mem hS hSne)
      have hS_le : S ≤ mulFrobMinSemigroup m F := fun s hs ↦ by
        rw [mem_mulFrobMinSemigroup_iff]
        by_cases hd : m ∣ s
        · exact Or.inl hd
        · have hndvd : ¬ S.numericalMultiplicity ∣ s := by rwa [hSm]
          have hrs : S.numericalRatio ≤ s := by
            rw [numericalRatio_def]; exact Nat.sInf_le ⟨hs, hndvd⟩
          exact Or.inr (by omega)
      exact hne (le_antisymm (hM_eq ▸ hS_le) (hM.2 ⟨hS, hSm, hSF⟩))
    exact (numericalFrobenius_eraseRatio hS hSne hr_lt).trans hSF

/-- Separation non-example: for every `F : ℕ`, the set of numerical semigroups with Frobenius number
`F` is not a Frobenius variety, since it omits `⊤`. -/
theorem not_isFrobeniusVariety_fixedFrobenius (F : ℕ) :
    ¬ IsFrobeniusVariety
      {S : AddSubmonoid ℕ | S.IsNumericalSemigroup ∧ S.numericalFrobenius = F} := by
  intro h𝒱; have htop := h𝒱.top_mem; simp at htop

/-- Separation non-example at `F = 5`: `{S | S.IsNumericalSemigroup ∧ S.numericalFrobenius = 5}`
is not a Frobenius variety. -/
theorem not_isFrobeniusVariety_fixedFrobenius_five :
    ¬ IsFrobeniusVariety
      {S : AddSubmonoid ℕ | S.IsNumericalSemigroup ∧ S.numericalFrobenius = 5} := by
  simpa using not_isFrobeniusVariety_fixedFrobenius 5

/-- Separation non-example: the set of all numerical semigroups is not a covariety, since it has
no least element. -/
theorem not_isCovariety_numericalSemigroups :
    ¬ IsCovariety {S : AddSubmonoid ℕ | S.IsNumericalSemigroup} := by
  rintro ⟨-, ⟨M, hM⟩, -⟩
  have hmem : M.numericalConductor ∈ M := mem_of_numericalConductor_le hM.1 le_rfl
  have hc := hM.2 (isNumericalSemigroup_deltaSemigroup (M.numericalConductor + 1)) hmem
  rw [mem_deltaSemigroup_iff] at hc
  rcases hc with hc0 | hlt
  · have htop : M = ⊤ := (numericalConductor_eq_zero_iff hM.1).mp hc0
    have h1 : (1 : ℕ) ∈ deltaSemigroup 1 :=
      hM.2 (isNumericalSemigroup_deltaSemigroup 1) (by rw [htop]; trivial)
    rw [mem_deltaSemigroup_iff] at h1; omega
  · omega

/-- Separation non-example: the set of all numerical semigroups is not a ratio-covariety, since it
contains `⊤`. -/
theorem not_isRatioCovariety_numericalSemigroups :
    ¬ IsRatioCovariety {S : AddSubmonoid ℕ | S.IsNumericalSemigroup} := fun hℛ ↦
  (hℛ.1 ⊤ isNumericalSemigroup_top).2 rfl

private lemma mem_closure_of_ge {s : Set ℕ} {a c : ℕ} (ha : a ∈ s) (hapos : 0 < a)
    (hbase : ∀ k, c ≤ k → k < c + a → k ∈ closure s) {n : ℕ} (hn : c ≤ n) : n ∈ closure s := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k (c + a) with hk | hk
    · exact hbase k hn hk
    · simpa [Nat.sub_add_cancel (by omega : a ≤ k)] using
        add_mem (ih (k - a) (by omega) (by omega)) (subset_closure ha)

private lemma mem_closure_two_five_iff (n : ℕ) :
    n ∈ closure ({2, 5} : Set ℕ) ↔ n = 0 ∨ n = 2 ∨ 4 ≤ n := by
  constructor
  · intro hn; induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ ihx ihy => omega
  · rintro (rfl | rfl | hn)
    · exact zero_mem _
    · exact subset_closure (by simp)
    · refine mem_closure_of_ge (a := 2) (c := 4) (by simp) (by decide) (fun k _ _ ↦ ?_) hn
      interval_cases k
      · simpa using nsmul_mem (subset_closure (by simp : (2 : ℕ) ∈ ({2, 5} : Set ℕ))) 2
      · exact subset_closure (by simp)

private lemma numericalGenus_closure_two_five :
    (closure ({2, 5} : Set ℕ)).numericalGenus = 2 := by
  have hgaps : (closure ({2, 5} : Set ℕ)).numericalGaps = ({1, 3} : Finset ℕ) := by
    ext n; simp only [mem_numericalGaps, mem_closure_two_five_iff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]; omega
  rw [numericalGenus_def, hgaps, Set.ncard_coe_finset]; decide

/-- Concrete pseudo-variety witness: in the Frobenius pseudo-variety of multiplicity `2`,
`⟨2, 5⟩` is a child of the root `deltaSemigroup 1` via minimal-generator erasure at `3`. -/
theorem mem_childrenSet_fixedMultiplicity_two_five :
    let P := {S : AddSubmonoid ℕ | S.IsNumericalSemigroup ∧ S.numericalMultiplicity = 2}
    ∃ (S R : {S // S ∈ P}), S.val = closure ({2, 5} : Set ℕ) ∧ R.val = deltaSemigroup 1 ∧
      S ∈ (frobeniusPseudoVarietyDigraph P).childrenSet R := by
  intro P
  have hP := isFrobeniusPseudoVariety_fixedMultiplicity (m := 2) le_rfl
  have hM := isGreatest_fixedMultiplicity_deltaSemigroup (m := 2) le_rfl
  have hS : (closure ({2, 5} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff 2 5).mpr (by decide)
  have hm : (closure ({2, 5} : Set ℕ)).numericalMultiplicity = 2 := by
    apply le_antisymm (numericalMultiplicity_le (subset_closure (by simp)) (by decide))
    have hmem := numericalMultiplicity_mem hS; have hpos := numericalMultiplicity_pos hS
    rw [mem_closure_two_five_iff] at hmem; omega
  let S : {S // S ∈ P} := ⟨closure ({2, 5} : Set ℕ), ⟨hS, hm⟩⟩
  refine ⟨S, ⟨deltaSemigroup 1, hM.1⟩, rfl, rfl, ?_⟩
  rw [hP.mem_childrenSet_iff]
  have h3 : (3 : ℕ) ∈ (deltaSemigroup 1).minimalGenerators := by
    rw [minimalGenerators_deltaSemigroup]; simp
  have h3_gt : (deltaSemigroup 1).numericalFrobenius < (3 : ℤ) := by
    rw [numericalFrobenius_deltaSemigroup (by decide)]; omega
  have herase : (deltaSemigroup 1).eraseMinGen 3 = closure ({2, 5} : Set ℕ) := by
    apply SetLike.coe_injective; ext n
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_eraseMinGen_iff h3, mem_deltaSemigroup_iff,
      mem_closure_two_five_iff]; omega
  exact ⟨3, h3, h3_gt, herase ▸ S.property, herase.symm⟩

/-- Concrete covariety depth witness: in the covariety of Frobenius number `3`, `⟨2, 5⟩` has
in-tree depth `1` relative to the minimum `deltaSemigroup 3`. -/
theorem inTreeDepth_fixedFrobenius_three_two_five :
    let 𝒞 := {S : AddSubmonoid ℕ | S.IsNumericalSemigroup ∧ S.numericalFrobenius = (3 : ℕ)}
    ∃ (S R : {S // S ∈ 𝒞}), S.val = closure ({2, 5} : Set ℕ) ∧ R.val = deltaSemigroup 3 ∧
      (covarietyDigraph 𝒞).inTreeDepth R S = 1 := by
  intro 𝒞
  have h𝒞 := isCovariety_fixedFrobenius (F := 3) (by decide)
  have hM := isLeast_fixedFrobenius_deltaSemigroup (F := 3) (by decide)
  have hF : (closure ({2, 5} : Set ℕ)).numericalFrobenius = 3 :=
    (numericalFrobenius_eq_natCast_iff _ 3).mpr ⟨by rw [mem_closure_two_five_iff]; omega,
      fun _ hk ↦ (mem_closure_two_five_iff _).mpr (Or.inr (Or.inr (by omega)))⟩
  let S : {S // S ∈ 𝒞} :=
    ⟨closure ({2, 5} : Set ℕ), ⟨(isNumericalSemigroup_closure_pair_iff 2 5).mpr (by decide), hF⟩⟩
  refine ⟨S, ⟨deltaSemigroup 3, hM.1⟩, rfl, rfl, ?_⟩
  rw [h𝒞.inTreeDepth_eq hM, numericalGenus_deltaSemigroup, numericalGenus_closure_two_five]

/-- Concrete ratio-covariety witness: in the ratio-covariety with multiplicity `3` and Frobenius
number `7`, `⟨3, 5⟩` is a child of the minimum `mulFrobMinSemigroup 3 7` via special-gap
insertion at `5`. -/
theorem mem_childrenSet_fixedMultiplicity_fixedFrobenius_three_five :
    let ℛ := {S : AddSubmonoid ℕ |
      S.IsNumericalSemigroup ∧ S.numericalMultiplicity = 3 ∧ S.numericalFrobenius = (7 : ℕ)}
    ∃ (S R : {S // S ∈ ℛ}), S.val = closure ({3, 5} : Set ℕ) ∧ R.val = mulFrobMinSemigroup 3 7 ∧
      S ∈ (ratioCovarietyDigraph ℛ).childrenSet R := by
  intro ℛ
  have hℛ := isRatioCovariety_fixedMultiplicity_fixedFrobenius (m := 3) (F := 7)
    (by decide) (by decide) (by decide)
  have hM := isLeast_fixedMultiplicity_fixedFrobenius (m := 3) (F := 7)
    (by decide) (by decide) (by decide)
  have hS : (closure ({3, 5} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide)
  have hm : (closure ({3, 5} : Set ℕ)).numericalMultiplicity = 3 := by
    apply le_antisymm (numericalMultiplicity_le (subset_closure (by simp)) (by decide))
    have hge : ∀ n ∈ closure ({3, 5} : Set ℕ), n = 0 ∨ 3 ≤ n := fun n hn ↦ by
      induction hn using closure_induction with
      | mem x hx => rcases hx with rfl | rfl <;> omega
      | zero => exact Or.inl rfl
      | add _ _ _ _ ihx ihy => omega
    have := hge _ (numericalMultiplicity_mem hS); have := numericalMultiplicity_pos hS; omega
  have hF : (closure ({3, 5} : Set ℕ)).numericalFrobenius = (7 : ℕ) := by
    have h1 := numericalFrobenius_add_one (closure ({3, 5} : Set ℕ))
    rw [numericalConductor_closure_three_five] at h1; omega
  let S : {S // S ∈ ℛ} := ⟨closure ({3, 5} : Set ℕ), ⟨hS, hm, hF⟩⟩
  let R : {S // S ∈ ℛ} := ⟨mulFrobMinSemigroup 3 7, hM.1⟩
  refine ⟨S, R, rfl, rfl, ?_⟩
  rw [hℛ.mem_childrenSet_iff]
  have hM_ns := isNumericalSemigroup_mulFrobMinSemigroup 3 7
  have hM_m : (mulFrobMinSemigroup 3 7).numericalMultiplicity = 3 :=
    numericalMultiplicity_mulFrobMinSemigroup (by decide) (by decide)
  have h5_sg : (5 : ℕ) ∈ (mulFrobMinSemigroup 3 7).specialGaps := by
    rw [mem_specialGaps_iff_add hM_ns]; refine ⟨by simp, by simp, fun s hs hspos ↦ ?_⟩
    rw [mem_mulFrobMinSemigroup_iff] at hs ⊢
    rcases hs with ⟨k, rfl⟩ | h7
    · rcases k with _ | _ | k <;> [simp at hspos; exact Or.inr (by decide); exact Or.inr (by omega)]
    · exact Or.inr (by omega)
  have h5_lt_r : 5 < (mulFrobMinSemigroup 3 7).numericalRatio := by
    have hMne : mulFrobMinSemigroup 3 7 ≠ ⊤ := fun htop ↦ by simp [htop] at hM_m
    have hrm := numericalRatio_mem hM_ns hMne
    have hrnd := not_numericalMultiplicity_dvd_numericalRatio hM_ns hMne
    rw [mem_mulFrobMinSemigroup_iff] at hrm; rw [hM_m] at hrnd
    rcases hrm with hdvd | h7 <;> [exact absurd hdvd hrnd; omega]
  have hins : (mulFrobMinSemigroup 3 7).insertSpecialGap 5 = closure ({3, 5} : Set ℕ) := by
    refine le_antisymm (fun n hn ↦ ?_) (closure_le.mpr ?_)
    · rw [mem_insertSpecialGap_iff h5_sg, mem_mulFrobMinSemigroup_iff] at hn
      rcases hn with rfl | (⟨k, rfl⟩ | h7)
      · exact subset_closure (by simp)
      · simpa [smul_eq_mul, mul_comm] using
          nsmul_mem (subset_closure (by simp : (3 : ℕ) ∈ ({3, 5} : Set ℕ))) k
      · refine mem_closure_of_ge (a := 3) (c := 8) (by simp) (by decide) (fun k _ _ ↦ ?_) h7
        interval_cases k
        · rw [show (8 : ℕ) = 3 + 5 by decide]
          exact add_mem (subset_closure (by simp)) (subset_closure (by simp))
        · simpa using nsmul_mem (subset_closure (by simp : (3 : ℕ) ∈ ({3, 5} : Set ℕ))) 3
        · simpa using nsmul_mem (subset_closure (by simp : (5 : ℕ) ∈ ({3, 5} : Set ℕ))) 2
    · intro x hx; rcases hx with rfl | rfl <;> simp [mem_insertSpecialGap_iff h5_sg]
  dsimp only [R, S]; rw [hM_m]
  exact ⟨5, h5_sg, by omega, h5_lt_r, hins ▸ S.property, hins.symm⟩

end AmbientExamplesAndWitnesses

end AddSubmonoid
