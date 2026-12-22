module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Universal Hash Families

This module develops $2$-universal hash families (Carter–Wegman) for randomness extraction under
standard Lean axioms, providing both indexed hash families `H : S → U → V` over a finite nonempty
seed type `S` and explicit finite hash collections `ℋ : Finset (U → V)` of dyadic cardinality
`2 ^ d`, together with concrete algebraic constructions over finite fields and `GaloisField 2 n`
(both indexed and as dyadic `Finset` families on bitstrings) as well as positive and seedless
negative benchmark witnesses.

## Main declarations

* `PaperLib.InformationTheory.IsUniversalHashFamily`: $2$-universality predicate on indexed
  families `H : S → U → V`, with `PaperLib.InformationTheory.isUniversalHashFamily_def`,
  `PaperLib.InformationTheory.isUniversalHashFamily_iff`,
  `PaperLib.InformationTheory.isUniversalHashFamily_iff_div_le`,
  `PaperLib.InformationTheory.isUniversalHashFamily_iff_two_pow`, and equivalence transport
  (`PaperLib.InformationTheory.IsUniversalHashFamily.comp_equiv`,
  `PaperLib.InformationTheory.IsUniversalHashFamily.comp_right_equiv`,
  `PaperLib.InformationTheory.IsUniversalHashFamily.equiv_comp`).
* `PaperLib.InformationTheory.IsUniversalHashFinset`: dyadic finite hash family predicate on
  `ℋ : Finset (U → V)` of cardinality `2 ^ d`, with
  `PaperLib.InformationTheory.isUniversalHashFinset_def`,
  `PaperLib.InformationTheory.isUniversalHashFinset_iff`,
  `PaperLib.InformationTheory.isUniversalHashFinset_iff_two_pow`,
  `PaperLib.InformationTheory.isUniversalHashFinset_iff_div_le`,
  `PaperLib.InformationTheory.IsUniversalHashFinset.isUniversalHashFamily_of_equiv`, and
  `PaperLib.InformationTheory.IsUniversalHashFinset.exists_equiv_isUniversalHashFamily`.
* `PaperLib.InformationTheory.addHomMulHash`,
  `PaperLib.InformationTheory.isUniversalHashFamily_addHomMulHash`,
  `PaperLib.InformationTheory.addHomAffineHash`,
  `PaperLib.InformationTheory.isUniversalHashFamily_addHomAffineHash`:
  finite-field multiplicative and Carter–Wegman affine universal hash families composed with any
  surjective additive group homomorphism `π : K →+ V`.
* `PaperLib.InformationTheory.gfLinearHashProj`,
  `PaperLib.InformationTheory.isUniversalHashFamily_gfLinearHashProj`,
  `PaperLib.InformationTheory.injective_gfLinearHashProj`,
  `PaperLib.InformationTheory.gfBitstringHashFinset`,
  `PaperLib.InformationTheory.isUniversalHashFinset_gfBitstringHashFinset`: concrete universal
  hash family from `GaloisField 2 n` (and `Fin n → Bool`) to `Fin m → Bool` (`{0, 1}^m`) for
  `n ≠ 0` and `m ≤ n`, plus seed injectivity and the induced `2 ^ n`-element `Finset` when
  `1 ≤ m`.
* `PaperLib.InformationTheory.not_isUniversalHashFamily_of_unique`,
  `PaperLib.InformationTheory.exists_not_isUniversalHashFamily_fin`,
  `PaperLib.InformationTheory.exists_isUniversalHashFamily_fin`,
  `PaperLib.InformationTheory.exists_isUniversalHashFinset_bool`: impossibility of nontrivial
  universal hashing with a singleton (`Unique`) seed space, concrete `Fin` sharpness
  counterexample, and concrete positive witnesses for both `IsUniversalHashFamily` and
  `IsUniversalHashFinset`.

## References

* Hayder Tirmazi, *Random Number Generation from Pulsars*, arXiv:2502.18430 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.InformationTheory

/-! ### Indexed Universal Hash Families -/

section IndexedFamily

/-- A family of hash functions `H : S → U → V` indexed by a finite seed type `S` is a
*universal hash family* if for all distinct `x, y : U`, the collision count satisfies
`#{s : S | H s x = H s y} * |V| ≤ |S|` (equivalently, collision probability at most `1 / |V|`
when `S` is nonempty). -/
def IsUniversalHashFamily {S U V : Type*} [Fintype S] [Fintype V]
    (H : S → U → V) : Prop :=
  let _ := Classical.decEq V
  ∀ x y : U, x ≠ y →
    (Finset.univ.filter fun s : S ↦ H s x = H s y).card * Fintype.card V ≤ Fintype.card S

/-- Definitional unfolding equation for `IsUniversalHashFamily`. -/
theorem isUniversalHashFamily_def {S U V : Type*} [Fintype S] [Fintype V]
    (H : S → U → V) :
    IsUniversalHashFamily H =
      (let _ := Classical.decEq V
      ∀ x y : U, x ≠ y →
        (Finset.univ.filter fun s : S ↦ H s x = H s y).card * Fintype.card V ≤
          Fintype.card S) := by
  rfl

/-- Characterization of `IsUniversalHashFamily` using a computable `[DecidableEq V]` instance. -/
@[grind =]
theorem isUniversalHashFamily_iff {S U V : Type*} [Fintype S] [Fintype V]
    [DecidableEq V] {H : S → U → V} :
    IsUniversalHashFamily H ↔
      ∀ x y : U, x ≠ y →
        (Finset.univ.filter fun s : S ↦ H s x = H s y).card * Fintype.card V ≤
          Fintype.card S := by
  classical
  rw [isUniversalHashFamily_def]
  convert Iff.rfl

/-- Probability-ratio characterization of `IsUniversalHashFamily`: `H : S → U → V` on a nonempty
seed type `S` is universal if and only if for all distinct `x, y : U`, the collision fraction
`(#{s : S | H s x = H s y} : ℝ) / Fintype.card S ≤ 1 / Fintype.card V`. -/
theorem isUniversalHashFamily_iff_div_le {S U V : Type*} [Fintype S] [Nonempty S] [Fintype V]
    [DecidableEq V] {H : S → U → V} :
    IsUniversalHashFamily H ↔
      ∀ x y : U, x ≠ y →
        ((Finset.univ.filter fun s : S ↦ H s x = H s y).card : ℝ) / Fintype.card S ≤
          1 / Fintype.card V := by
  rw [isUniversalHashFamily_iff]
  by_cases hV : IsEmpty V
  · constructor
    · intro _ x
      obtain ⟨s₀⟩ := ‹Nonempty S›
      exact hV.elim (H s₀ x)
    · intro _ x
      obtain ⟨s₀⟩ := ‹Nonempty S›
      exact hV.elim (H s₀ x)
  · rw [not_isEmpty_iff] at hV
    have hS_pos : (0 : ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
    have hV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    refine forall_congr' fun x ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
    rw [div_le_div_iff₀ hS_pos hV_pos, one_mul]
    exact_mod_cast Iff.rfl

/-- Dyadic-codomain characterization of `IsUniversalHashFamily` when `Fintype.card V = 2 ^ m`. -/
theorem isUniversalHashFamily_iff_two_pow {S U V : Type*} [Fintype S] [Fintype V]
    [DecidableEq V] {H : S → U → V} {m : ℕ} (hV : Fintype.card V = 2 ^ m) :
    IsUniversalHashFamily H ↔
      ∀ x y : U, x ≠ y →
        (Finset.univ.filter fun s : S ↦ H s x = H s y).card * 2 ^ m ≤ Fintype.card S := by
  rw [isUniversalHashFamily_iff, hV]

/-- Reindexing the seed space along an equivalence `e : S' ≃ S` preserves
`IsUniversalHashFamily`. -/
theorem IsUniversalHashFamily.comp_equiv {S S' U V : Type*} [Fintype S]
    [Fintype S'] [Fintype V] {H : S → U → V}
    (hH : IsUniversalHashFamily H) (e : S' ≃ S) :
    IsUniversalHashFamily (H ∘ e) := by
  classical
  rw [isUniversalHashFamily_iff] at hH ⊢
  intro x y hxy
  have hcard :
      (Finset.univ.filter fun s' : S' ↦ (H ∘ e) s' x = (H ∘ e) s' y).card =
        (Finset.univ.filter fun s : S ↦ H s x = H s y).card := by
    refine Finset.card_bij
      (fun s' _ ↦ e s')
      (fun s' hs' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs').2⟩)
      (fun s₁ _ s₂ _ hEq ↦ e.injective hEq)
      (fun s hs ↦ ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hs).2⟩, e.apply_symm_apply s⟩)
  rw [hcard, Fintype.card_congr e]
  exact hH x y hxy

/-- Precomposing the input space along an equivalence `e : U' ≃ U` preserves
`IsUniversalHashFamily`. -/
theorem IsUniversalHashFamily.comp_right_equiv {S U U' V : Type*} [Fintype S]
    [Fintype V] {H : S → U → V} (hH : IsUniversalHashFamily H) (e : U' ≃ U) :
    IsUniversalHashFamily (fun s u' ↦ H s (e u')) := by
  classical
  rw [isUniversalHashFamily_iff] at hH ⊢
  intro x' y' hxy'
  exact hH (e x') (e y') (fun hEq ↦ hxy' (e.injective hEq))

/-- Postcomposing the output space along an equivalence `e : V ≃ V'` preserves
`IsUniversalHashFamily`. -/
theorem IsUniversalHashFamily.equiv_comp {S U V V' : Type*} [Fintype S]
    [Fintype V] [Fintype V'] {H : S → U → V} (hH : IsUniversalHashFamily H) (e : V ≃ V') :
    IsUniversalHashFamily (fun s u ↦ e (H s u)) := by
  classical
  rw [isUniversalHashFamily_iff] at hH ⊢
  intro x y hxy
  have hfilt :
      (Finset.univ.filter fun s : S ↦ e (H s x) = e (H s y)) =
        Finset.univ.filter fun s : S ↦ H s x = H s y := by
    ext s
    simp [e.apply_eq_iff_eq]
  rw [hfilt, ← Fintype.card_congr e]
  exact hH x y hxy

end IndexedFamily

/-! ### Dyadic Finite Universal Hash Collections -/

section FinsetFamily

/-- A finite collection `ℋ : Finset (U → V)` is a *dyadic universal hash family* of seed length
`d` if `ℋ.card = 2 ^ d` and for all distinct `x, y : U`,
`#{h ∈ ℋ | h x = h y} * |V| ≤ |ℋ|`. -/
def IsUniversalHashFinset {U V : Type*} [DecidableEq V] [Fintype V]
    (d : ℕ) (ℋ : Finset (U → V)) : Prop :=
  ℋ.card = 2 ^ d ∧
    ∀ x y : U, x ≠ y → (ℋ.filter fun h ↦ h x = h y).card * Fintype.card V ≤ ℋ.card

/-- Definitional unfolding equation for `IsUniversalHashFinset`. -/
theorem isUniversalHashFinset_def {U V : Type*} [DecidableEq V] [Fintype V]
    (d : ℕ) (ℋ : Finset (U → V)) :
    IsUniversalHashFinset d ℋ =
      (ℋ.card = 2 ^ d ∧
        ∀ x y : U, x ≠ y → (ℋ.filter fun h ↦ h x = h y).card * Fintype.card V ≤ ℋ.card) := by
  rfl

/-- Characterization of `IsUniversalHashFinset`. -/
@[grind =]
theorem isUniversalHashFinset_iff {U V : Type*} [DecidableEq V] [Fintype V]
    {d : ℕ} {ℋ : Finset (U → V)} :
    IsUniversalHashFinset d ℋ ↔
      ℋ.card = 2 ^ d ∧
        ∀ x y : U, x ≠ y → (ℋ.filter fun h ↦ h x = h y).card * Fintype.card V ≤ ℋ.card := by
  rfl

/-- Dyadic-codomain characterization of `IsUniversalHashFinset` when `Fintype.card V = 2 ^ m`. -/
theorem isUniversalHashFinset_iff_two_pow {U V : Type*} [DecidableEq V]
    [Fintype V] {d m : ℕ} (hV : Fintype.card V = 2 ^ m) {ℋ : Finset (U → V)} :
    IsUniversalHashFinset d ℋ ↔
      ℋ.card = 2 ^ d ∧
        ∀ x y : U, x ≠ y → (ℋ.filter fun h ↦ h x = h y).card * 2 ^ m ≤ 2 ^ d := by
  rw [isUniversalHashFinset_iff, hV]
  refine and_congr_right fun hcard ↦ ?_
  rw [hcard]

/-- Uniform collision-probability characterization of `IsUniversalHashFinset` when
`Fintype.card V = 2 ^ m`: `ℋ.card = 2 ^ d` and `#{h ∈ ℋ | h x = h y} / |ℋ| ≤ 2 ^ (-m)` for all
`x ≠ y`. -/
theorem isUniversalHashFinset_iff_div_le {U V : Type*} [DecidableEq V]
    [Fintype V] {d m : ℕ} (hV : Fintype.card V = 2 ^ m) {ℋ : Finset (U → V)} :
    IsUniversalHashFinset d ℋ ↔
      ℋ.card = 2 ^ d ∧
        ∀ x y : U, x ≠ y →
          ((ℋ.filter fun h ↦ h x = h y).card : ℝ) / ℋ.card ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [isUniversalHashFinset_iff_two_pow hV]
  refine and_congr_right fun hcard ↦ ?_
  have hH_pos : (0 : ℝ) < ℋ.card := by
    rw [hcard]
    positivity
  have hV_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hrpow : (2 : ℝ) ^ (-(m : ℝ)) = 1 / ((2 ^ m : ℕ) : ℝ) := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div, Nat.cast_pow, Nat.cast_ofNat]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  rw [hrpow, div_le_div_iff₀ hH_pos hV_pos, one_mul, hcard]
  exact_mod_cast Iff.rfl

/-- Any equivalence `e : S ≃ ℋ` from a finite seed type `S` onto a dyadic universal hash
collection `ℋ` yields an indexed `IsUniversalHashFamily`. -/
theorem IsUniversalHashFinset.isUniversalHashFamily_of_equiv {S U V : Type*} [Fintype S]
    [DecidableEq V] [Fintype V] {d : ℕ} {ℋ : Finset (U → V)}
    (hℋ : IsUniversalHashFinset d ℋ) (e : S ≃ ℋ) :
    IsUniversalHashFamily (fun s ↦ (e s).val) := by
  rw [isUniversalHashFamily_iff]
  intro x y hxy
  have hcard :
      (Finset.univ.filter fun s : S ↦ (e s).val x = (e s).val y).card =
        (ℋ.filter fun h ↦ h x = h y).card := by
    refine Finset.card_bij
      (fun s _ ↦ (e s).val)
      (fun s hs ↦ Finset.mem_filter.mpr ⟨(e s).property, (Finset.mem_filter.mp hs).2⟩)
      (fun s₁ _ s₂ _ hEq ↦ e.injective (Subtype.ext hEq))
      (fun h hh ↦ by
        rcases Finset.mem_filter.mp hh with ⟨hhℋ, hhxy⟩
        exact ⟨e.symm ⟨h, hhℋ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hhxy]⟩,
          by simp⟩)
  rw [hcard, Fintype.card_congr e, Fintype.card_coe]
  exact hℋ.2 x y hxy

/-- Every dyadic universal hash collection `ℋ` of size `2 ^ d` admits a seed-bit equivalence
`e : (Fin d → Bool) ≃ ℋ` inducing an indexed `IsUniversalHashFamily`. -/
theorem IsUniversalHashFinset.exists_equiv_isUniversalHashFamily {U V : Type*}
    [DecidableEq V] [Fintype V] {d : ℕ} {ℋ : Finset (U → V)}
    (hℋ : IsUniversalHashFinset d ℋ) :
    ∃ e : (Fin d → Bool) ≃ ℋ, IsUniversalHashFamily (fun s ↦ (e s).val) := by
  have hcard : Fintype.card (Fin d → Bool) = Fintype.card ℋ := by
    simp [hℋ.1]
  let e : (Fin d → Bool) ≃ ℋ := Fintype.equivOfCardEq hcard
  exact ⟨e, hℋ.isUniversalHashFamily_of_equiv e⟩

end FinsetFamily

/-! ### Finite-Field Linear, Affine, and Galois-Field Constructions -/

section FiniteFieldConstructions

/-- Multiplicative finite-field hash family composed with an additive group homomorphism
`π : K →+ V`, sending `(a, x) ↦ π (a * x)`. -/
def addHomMulHash {K V : Type*} [Field K] [AddCommGroup V] (π : K →+ V) (a x : K) : V :=
  π (a * x)

/-- Evaluation equation for `addHomMulHash`. -/
@[simp, grind =]
theorem addHomMulHash_apply {K V : Type*} [Field K] [AddCommGroup V]
    (π : K →+ V) (a x : K) :
    addHomMulHash π a x = π (a * x) := by
  rfl

/-- For any finite field `K`, finite additive commutative group `V`, and surjective additive
homomorphism `π : K →+ V`, the multiplicative family `addHomMulHash π` is universal. -/
theorem isUniversalHashFamily_addHomMulHash {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Fintype V] {π : K →+ V} (hπ : Function.Surjective π) :
    IsUniversalHashFamily (addHomMulHash π) := by
  classical
  rw [isUniversalHashFamily_iff]
  intro x y hxy
  have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hker_card :
      (Finset.univ.filter fun a : K ↦ addHomMulHash π a x = addHomMulHash π a y).card =
        Fintype.card π.ker := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun a ha ↦ ⟨a * (x - y), by
        have ha' : π (a * x) = π (a * y) := (Finset.mem_filter.mp ha).2
        rw [AddMonoidHom.mem_ker, mul_sub, map_sub, ha', sub_self]⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ hEq ↦ mul_right_cancel₀ hd (Subtype.ext_iff.mp hEq))
      (fun ⟨z, hz⟩ _ ↦ by
        refine ⟨z * (x - y)⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hzx : z * (x - y)⁻¹ * (x - y) = z := inv_mul_cancel_right₀ hd z
          rw [addHomMulHash_apply, addHomMulHash_apply, ← sub_eq_zero, ← map_sub, ← mul_sub, hzx]
          exact AddMonoidHom.mem_ker.mp hz
        · exact Subtype.ext (inv_mul_cancel_right₀ hd z))
  let σ : V → K := Function.surjInv hπ
  have hσ : ∀ v : V, π (σ v) = v := Function.surjInv_eq hπ
  let e : π.ker × V ≃ K :=
    { toFun := fun p ↦ p.1.val + σ p.2
      invFun := fun k ↦
        (⟨k - σ (π k), by rw [AddMonoidHom.mem_ker, map_sub, hσ, sub_self]⟩, π k)
      left_inv := fun ⟨⟨z, hz⟩, v⟩ ↦ by
        have hz0 : π z = 0 := AddMonoidHom.mem_ker.mp hz
        ext
        · simp [map_add, hz0, hσ]
        · simp [map_add, hz0, hσ]
      right_inv := fun k ↦ sub_add_cancel k (σ (π k)) }
  have hprod : Fintype.card π.ker * Fintype.card V = Fintype.card K := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  rw [hker_card, hprod]

/-- Carter–Wegman affine finite-field hash family composed with an additive group homomorphism
`π : K →+ V`, sending `((a, b), x) ↦ π (a * x + b)`. -/
def addHomAffineHash {K V : Type*} [Field K] [AddCommGroup V]
    (π : K →+ V) (ab : K × K) (x : K) : V :=
  π (ab.1 * x + ab.2)

/-- Evaluation equation for `addHomAffineHash`. -/
@[simp, grind =]
theorem addHomAffineHash_apply {K V : Type*} [Field K] [AddCommGroup V]
    (π : K →+ V) (ab : K × K) (x : K) :
    addHomAffineHash π ab x = π (ab.1 * x + ab.2) := by
  rfl

/-- For any finite field `K`, finite additive commutative group `V`, and surjective additive
homomorphism `π : K →+ V`, the Carter–Wegman affine family `addHomAffineHash π` is universal. -/
theorem isUniversalHashFamily_addHomAffineHash {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Fintype V] {π : K →+ V} (hπ : Function.Surjective π) :
    IsUniversalHashFamily (addHomAffineHash π) := by
  classical
  rw [isUniversalHashFamily_iff]
  intro x y hxy
  have hfilt :
      (Finset.univ.filter fun ab : K × K ↦
        addHomAffineHash π ab x = addHomAffineHash π ab y) =
        (Finset.univ.filter fun a : K ↦ addHomMulHash π a x = addHomMulHash π a y) ×ˢ
          (Finset.univ : Finset K) := by
    ext ⟨a, b⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter]
    simp [addHomAffineHash_apply, addHomMulHash_apply, map_add]
  have hmul := (isUniversalHashFamily_iff.mp (isUniversalHashFamily_addHomMulHash hπ)) x y hxy
  rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  calc
    (Finset.univ.filter fun a : K ↦ addHomMulHash π a x = addHomMulHash π a y).card *
        Fintype.card K * Fintype.card V
      = (Finset.univ.filter fun a : K ↦ addHomMulHash π a x = addHomMulHash π a y).card *
          Fintype.card V * Fintype.card K := by ring
    _ ≤ Fintype.card K * Fintype.card K :=
      Nat.mul_le_mul_right (Fintype.card K) hmul

private def zmodTwoEquivBool : ZMod 2 ≃ Bool where
  toFun z := decide (z = 1)
  invFun b := if b then 1 else 0
  left_inv z := by fin_cases z <;> rfl
  right_inv b := by cases b <;> rfl

private noncomputable def gfEquivBool (n : ℕ) (hn : n ≠ 0) :
    GaloisField 2 n ≃ (Fin n → Bool) :=
  ((Module.finBasis (ZMod 2) (GaloisField 2 n)).repr.toEquiv.trans Finsupp.equivFunOnFinite).trans
    ((Equiv.piCongrLeft' (fun _ ↦ ZMod 2) (finCongr (GaloisField.finrank 2 hn))).trans
      (Equiv.piCongrRight fun _ ↦ zmodTwoEquivBool))

private noncomputable def gfProjAddHom (n m : ℕ) (hn : n ≠ 0) (hmn : m ≤ n) :
    GaloisField 2 n →+ (Fin m → ZMod 2) where
  toFun z i :=
    (Module.finBasis (ZMod 2) (GaloisField 2 n)).repr z
      ⟨i.val, (lt_of_lt_of_le i.isLt hmn).trans_eq (GaloisField.finrank 2 hn).symm⟩
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

private lemma surjective_gfProjAddHom (n m : ℕ) (hn : n ≠ 0) (hmn : m ≤ n) :
    Function.Surjective (gfProjAddHom n m hn hmn) := by
  intro v
  let b := Module.finBasis (ZMod 2) (GaloisField 2 n)
  let w : Fin (Module.finrank (ZMod 2) (GaloisField 2 n)) →₀ ZMod 2 :=
    Finsupp.equivFunOnFinite.symm fun j ↦
      if hj : j.val < m then v ⟨j.val, hj⟩ else 0
  refine ⟨b.repr.symm w, ?_⟩
  ext i
  simp [gfProjAddHom, b, w, i.isLt]

/-- Concrete Galois-field universal hash family from `GaloisField 2 n` to `Fin m → Bool`
(`{0, 1}^m`) for any `n ≠ 0` and `m ≤ n`, formed by multiplying the input `x : GaloisField 2 n`
by the seed `a : GaloisField 2 n` and projecting the first `m` coordinates in
`Module.finBasis (ZMod 2) (GaloisField 2 n)`. -/
noncomputable def gfLinearHashProj (n m : ℕ) (hn : n ≠ 0) (hmn : m ≤ n) :
    GaloisField 2 n → GaloisField 2 n → (Fin m → Bool) :=
  fun a x i ↦
    decide
      ((Module.finBasis (ZMod 2) (GaloisField 2 n)).repr (a * x)
        ⟨i.val, (lt_of_lt_of_le i.isLt hmn).trans_eq (GaloisField.finrank 2 hn).symm⟩ = 1)

/-- Evaluation equation for `gfLinearHashProj`. -/
@[simp, grind =]
theorem gfLinearHashProj_apply (n m : ℕ) (hn : n ≠ 0) (hmn : m ≤ n)
    (a x : GaloisField 2 n) (i : Fin m) :
    gfLinearHashProj n m hn hmn a x i =
      decide
        ((Module.finBasis (ZMod 2) (GaloisField 2 n)).repr (a * x)
          ⟨i.val, (lt_of_lt_of_le i.isLt hmn).trans_eq (GaloisField.finrank 2 hn).symm⟩ = 1) := by
  rfl

/-- For any `n ≠ 0` and `m ≤ n`, `gfLinearHashProj n m hn hmn` is a universal hash family from
`GaloisField 2 n` to `Fin m → Bool`. -/
theorem isUniversalHashFamily_gfLinearHashProj (n m : ℕ) (hn : n ≠ 0) (hmn : m ≤ n)
    [Fintype (GaloisField 2 n)] :
    IsUniversalHashFamily (gfLinearHashProj n m hn hmn) := by
  have hmul : IsUniversalHashFamily (addHomMulHash (gfProjAddHom n m hn hmn)) :=
    isUniversalHashFamily_addHomMulHash (surjective_gfProjAddHom n m hn hmn)
  exact hmul.equiv_comp (Equiv.piCongrRight fun _ ↦ zmodTwoEquivBool)

/-- Whenever `1 ≤ m` (`m ≤ n`, `n ≠ 0`), distinct seeds in `GaloisField 2 n` define distinct hash
functions in `gfLinearHashProj n m hn hmn`. -/
theorem injective_gfLinearHashProj (n m : ℕ) (hn : n ≠ 0) (hm : 1 ≤ m) (hmn : m ≤ n) :
    Function.Injective (gfLinearHashProj n m hn hmn) := by
  intro a₁ a₂ hEq
  by_contra hne
  have hd : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
  let i₀ : Fin m := ⟨0, hm⟩
  let v : Fin m → ZMod 2 := fun i ↦ if i = i₀ then 1 else 0
  obtain ⟨z, hz⟩ := surjective_gfProjAddHom n m hn hmn v
  let x : GaloisField 2 n := (a₁ - a₂)⁻¹ * z
  have hprod : (a₁ - a₂) * x = z := mul_inv_cancel_left₀ hd z
  have hval := congrArg (fun f ↦ f x i₀) hEq
  have hcoord :
      gfProjAddHom n m hn hmn (a₁ * x) i₀ = gfProjAddHom n m hn hmn (a₂ * x) i₀ :=
    zmodTwoEquivBool.injective hval
  have hzero : gfProjAddHom n m hn hmn z i₀ = 0 := by
    rw [← hprod, sub_mul, map_sub]
    simp [hcoord]
  have hone : gfProjAddHom n m hn hmn z i₀ = 1 := by
    rw [hz]
    simp [v]
  exact zero_ne_one (hzero.symm.trans hone)

/-- Explicit dyadic `Finset` of `2 ^ n` hash functions `(Fin n → Bool) → (Fin m → Bool)`
induced by `gfLinearHashProj n m hn hmn` for `n ≠ 0` and `1 ≤ m ≤ n`. -/
noncomputable def gfBitstringHashFinset (n m : ℕ) (hn : n ≠ 0) (hmn : m ≤ n)
    [Fintype (GaloisField 2 n)] : Finset ((Fin n → Bool) → (Fin m → Bool)) := by
  classical
  exact Finset.univ.image fun a : GaloisField 2 n ↦
    fun u : Fin n → Bool ↦ gfLinearHashProj n m hn hmn a ((gfEquivBool n hn).symm u)

/-- For `n ≠ 0` and `1 ≤ m ≤ n`, `gfBitstringHashFinset n m hn hmn` is a dyadic universal hash
collection of size `2 ^ n` (`IsUniversalHashFinset n`). -/
theorem isUniversalHashFinset_gfBitstringHashFinset (n m : ℕ) (hn : n ≠ 0) (hm : 1 ≤ m)
    (hmn : m ≤ n) [Fintype (GaloisField 2 n)] :
    IsUniversalHashFinset n (gfBitstringHashFinset n m hn hmn) := by
  classical
  let f : GaloisField 2 n → (Fin n → Bool) → (Fin m → Bool) :=
    fun a u ↦ gfLinearHashProj n m hn hmn a ((gfEquivBool n hn).symm u)
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ hEq
    apply injective_gfLinearHashProj n m hn hm hmn
    ext x i
    have hx := congrArg (fun g ↦ g (gfEquivBool n hn x) i) hEq
    simpa [f] using hx
  have hf_univ : IsUniversalHashFamily f :=
    (isUniversalHashFamily_gfLinearHashProj n m hn hmn).comp_right_equiv
      (gfEquivBool n hn).symm
  have hcardK : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 n hn]
  have hH_eq : gfBitstringHashFinset n m hn hmn = Finset.univ.image f := by
    simp [gfBitstringHashFinset, f]
  rw [isUniversalHashFinset_iff, hH_eq]
  refine ⟨by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, hcardK], ?_⟩
  intro x y hxy
  have hfilt : (Finset.univ.image f).filter (fun h ↦ h x = h y) =
      (Finset.univ.filter fun a : GaloisField 2 n ↦ f a x = f a y).image f := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, ha⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, rfl⟩, ha⟩
  rw [hfilt, Finset.card_image_of_injective _ hf_inj,
    Finset.card_image_of_injective _ hf_inj, Finset.card_univ]
  exact (isUniversalHashFamily_iff.mp hf_univ) x y hxy

end FiniteFieldConstructions

/-! ### Sharpness Counterexamples and Concrete Benchmarks -/

section Sharpness

/-- No family `H : S → U → V` with a singleton (`Unique`) seed type can be universal whenever
`Fintype.card V < Fintype.card U` and `1 < Fintype.card V`. -/
theorem not_isUniversalHashFamily_of_unique {S U V : Type*} [Fintype S] [Unique S]
    [Fintype U] [Fintype V] (hVU : Fintype.card V < Fintype.card U) (hV : 1 < Fintype.card V)
    (H : S → U → V) :
    ¬ IsUniversalHashFamily H := by
  classical
  rw [isUniversalHashFamily_iff]
  intro hH
  obtain ⟨x, y, hxy, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt (H default) hVU
  have hfilt : (Finset.univ.filter fun s : S ↦ H s x = H s y) = Finset.univ := by
    ext s
    rw [Unique.eq_default s]
    simp [hEq]
  have hle := hH x y hxy
  rw [hfilt, Finset.card_univ, Fintype.card_unique, one_mul] at hle
  omega

/-- Concrete sharpness witness on `Fin`: no family `Fin 1 → Fin 3 → Fin 2` is universal,
witnessed explicitly by `(s, x) ↦ ⟨x.1 % 2, ...⟩`. -/
theorem exists_not_isUniversalHashFamily_fin :
    ∃ H : Fin 1 → Fin 3 → Fin 2, ¬ IsUniversalHashFamily H :=
  ⟨fun _ x ↦ ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩,
    not_isUniversalHashFamily_of_unique (by simp) (by simp) _⟩

/-- Concrete positive witness on `Fin 2`: the modular addition family
`(s, x) ↦ ⟨(s.1 + x.1) % 2, ...⟩` on `Fin 2 → Fin 2 → Fin 2` is universal. -/
theorem exists_isUniversalHashFamily_fin :
    ∃ H : Fin 2 → Fin 2 → Fin 2, IsUniversalHashFamily H := by
  refine ⟨fun s x ↦ ⟨(s.val + x.val) % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
  rw [isUniversalHashFamily_iff]
  decide

/-- Concrete positive witness for `IsUniversalHashFinset`: `{id, not}` on `Bool → Bool` is a
dyadic universal hash collection of seed length `1` (`2 ^ 1 = 2`). -/
theorem exists_isUniversalHashFinset_bool :
    ∃ ℋ : Finset (Bool → Bool), IsUniversalHashFinset 1 ℋ := by
  refine ⟨{id, not}, ?_⟩
  rw [isUniversalHashFinset_iff]
  refine ⟨by decide, fun x y hxy ↦ ?_⟩
  have h0 : ({id, not} : Finset (Bool → Bool)).filter (fun h ↦ h x = h y) = ∅ := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (rfl | rfl) hEq
    · exact hxy hEq
    · exact hxy (Bool.not_inj hEq)
  rw [h0, Finset.card_empty, zero_mul]
  exact Nat.zero_le _

end Sharpness

end PaperLib.InformationTheory
