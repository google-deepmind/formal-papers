module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Universal Hash Families and Carter--Wegman Linear Hashing

Foundational definitions, equivalent characterizations, explicit finite-field linear algebraic
constructions, negative witnesses, and product-preimage fiber lemmas for `2`-universal hash
families.

A universal hash family from a key universe `U` into a finite codomain `β` is modeled canonically
as a finite set `H : Finset (U → β)` that is nonempty, has nonempty codomain `β`, and satisfies the
pairwise collision bound `# {h ∈ H | h x = h y} / #H ≤ 1 / #β` for all distinct `x, y : U`.

## Main declarations

* `PaperLib.HashFamily.IsUniversalHashFamily`: `2`-universal hash family predicate on
  `H : Finset (U → β)`, with `isUniversalHashFamily_def`, `isUniversalHashFamily_iff`,
  `IsUniversalHashFamily.nonempty`, `IsUniversalHashFamily.nonempty_codomain`,
  `isUniversalHashFamily_iff_mul_le`, `isUniversalHashFamily_fin_iff`,
  `isUniversalHashFamily_iff_uniformMeasure`, and `isUniversalHashFamily_image_equiv_iff`.
* `PaperLib.HashFamily.linearHashFamily`: Carter--Wegman `k × n` matrix hash family `x ↦ M *ᵥ x`
  over an arbitrary finite field `K`, with `matrix_mulVec_injective`, `card_linearHashFamily`,
  `card_linearHashFamily_filter_eq`, `card_linearHashFamily_filter_eq_mul`,
  `card_filter_div_card_linearHashFamily`, and `isUniversalHashFamily_linearHashFamily`.
* `PaperLib.HashFamily.boolEquivZModTwo` and `PaperLib.HashFamily.f2LinearHashFamily`:
  specialization over Boolean strings `(Fin n → Bool) → (Fin k → Bool)`, with
  `isUniversalHashFamily_f2LinearHashFamily`, `fintype_card_fin_bool_lt`, and
  `exists_universalHashFamily_bool_shrink`.
* `PaperLib.HashFamily.not_isUniversalHashFamily_singleton_const`: refutation showing singleton
  constant families fail universality whenever `U` is nontrivial and `2 ≤ Fintype.card β`.
* `PaperLib.HashFamily.preimage_pi_eq_iInter`, `PaperLib.HashFamily.finset_filter_pi_eq_eq_biInter`,
  `PaperLib.HashFamily.card_div_pow_two_eq_inv`, and
  `PaperLib.HashFamily.card_div_pow_two_eq_one_div_eight`: product-valued preimage intersection
  decompositions and uniform fiber selection ratios.

## References

* J. L. Carter and M. N. Wegman, *Universal classes of hash functions*, J. Comput. Syst. Sci.
  **18** (1979), 143–154, doi:10.1016/0022-0000(79)90044-8.
* D. R. Stinson, *Universal hashing and authentication codes*, Des. Codes Cryptogr. **4** (1994),
  369–380, doi:10.1007/bf01388651.
* D. R. Stinson, *Combinatorial techniques for universal hashing*, J. Comput. Syst. Sci. **48**
  (1994), 337–346, doi:10.1016/s0022-0000(05)80007-8.
* M. Dietzfelbinger, *Universal hashing and k-wise independent random variables via integer
  arithmetic without primes*, STACS 1996, LNCS **1046**, 567–580, doi:10.1007/3-540-60922-9_46.
* M. Mitzenmacher and E. Upfal, *Probability and Computing*, Cambridge Univ. Press, 2005,
  doi:10.1017/cbo9780511813603.
* D. P. Dubhashi and A. Panconesi, *Concentration of Measure for the Analysis of Randomized
  Algorithms*, Cambridge Univ. Press, 2009, doi:10.1017/cbo9780511581274.
* Mandar Juvekar, David E. Narváez, Melissa Welsh, *On Arroyo-Figueroa's Proof that $\mathrm{P}
  \neq \mathrm{NP}$*, arXiv:2103.15246 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset Function
open scoped ENNReal

namespace PaperLib.HashFamily

/-! ### Universal hash families and equivalent characterizations -/

section CoreDefs

/-- A finite collection `H` of functions `U → β` into a finite codomain `β` is a (`2`-)universal
hash family if `H` and `β` are nonempty and for every pair of distinct keys `x ≠ y` in `U`, the
fraction of `h ∈ H` colliding on `x` and `y` is at most `1 / Fintype.card β`. -/
def IsUniversalHashFamily {U β : Type*} [Fintype β] [DecidableEq β]
    (H : Finset (U → β)) : Prop :=
  H.Nonempty ∧ Nonempty β ∧
    ∀ x y : U, x ≠ y →
      ((H.filter fun h ↦ h x = h y).card : ℝ) / H.card ≤ 1 / Fintype.card β

/-- Unfolding equality for `PaperLib.HashFamily.IsUniversalHashFamily`. -/
theorem isUniversalHashFamily_def {U β : Type*} [Fintype β] [DecidableEq β]
    (H : Finset (U → β)) :
    IsUniversalHashFamily H =
      (H.Nonempty ∧ Nonempty β ∧
        ∀ x y : U, x ≠ y →
          ((H.filter fun h ↦ h x = h y).card : ℝ) / H.card ≤ 1 / Fintype.card β) := by
  rfl

/-- Equivalence characterization of `PaperLib.HashFamily.IsUniversalHashFamily`. -/
theorem isUniversalHashFamily_iff {U β : Type*} [Fintype β] [DecidableEq β]
    (H : Finset (U → β)) :
    IsUniversalHashFamily H ↔
      H.Nonempty ∧ Nonempty β ∧
        ∀ x y : U, x ≠ y →
          ((H.filter fun h ↦ h x = h y).card : ℝ) / H.card ≤ 1 / Fintype.card β :=
  Iff.rfl

/-- Every universal hash family is nonempty. -/
theorem IsUniversalHashFamily.nonempty {U β : Type*} [Fintype β] [DecidableEq β]
    {H : Finset (U → β)} (hH : IsUniversalHashFamily H) : H.Nonempty :=
  hH.1

/-- The codomain of every universal hash family is nonempty. -/
theorem IsUniversalHashFamily.nonempty_codomain {U β : Type*} [Fintype β] [DecidableEq β]
    {H : Finset (U → β)} (hH : IsUniversalHashFamily H) : Nonempty β :=
  hH.2.1

/-- Pairwise collision probability bound for a universal hash family. -/
theorem IsUniversalHashFamily.collision_prob_le {U β : Type*} [Fintype β] [DecidableEq β]
    {H : Finset (U → β)} (hH : IsUniversalHashFamily H) {x y : U} (hxy : x ≠ y) :
    ((H.filter fun h ↦ h x = h y).card : ℝ) / H.card ≤ 1 / Fintype.card β :=
  hH.2.2 x y hxy

/-- Natural-number counting characterization of `IsUniversalHashFamily`. -/
theorem isUniversalHashFamily_iff_mul_le {U β : Type*} [Fintype β] [DecidableEq β]
    (H : Finset (U → β)) :
    IsUniversalHashFamily H ↔
      H.Nonempty ∧ Nonempty β ∧
        ∀ x y : U, x ≠ y → (H.filter fun h ↦ h x = h y).card * Fintype.card β ≤ H.card := by
  refine ⟨fun ⟨hH, hβ, hprob⟩ ↦ ⟨hH, hβ, fun x y hxy ↦ ?_⟩,
    fun ⟨hH, hβ, hmul⟩ ↦ ⟨hH, hβ, fun x y hxy ↦ ?_⟩⟩
  · have hHpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr hH.card_pos
    have hβpos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
    have hle := (div_le_div_iff₀ hHpos hβpos).mp (hprob x y hxy)
    rw [one_mul] at hle
    exact_mod_cast hle
  · have hHpos : (0 : ℝ) < H.card := Nat.cast_pos.mpr hH.card_pos
    have hβpos : (0 : ℝ) < Fintype.card β := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_div_iff₀ hHpos hβpos, one_mul]
    exact_mod_cast hmul x y hxy

/-- Finite-codomain `Fin m` characterization of `IsUniversalHashFamily`. -/
theorem isUniversalHashFamily_fin_iff {U : Type*} {m : ℕ} (H : Finset (U → Fin m)) :
    IsUniversalHashFamily H ↔
      H.Nonempty ∧ 0 < m ∧
        ∀ x y : U, x ≠ y → ((H.filter fun h ↦ h x = h y).card : ℝ) / H.card ≤ 1 / (m : ℝ) := by
  simp only [isUniversalHashFamily_iff, Fintype.card_fin]
  exact and_congr_right fun _ ↦ and_congr_left' Fin.pos_iff_nonempty.symm

/-- Uniform-measure characterization of `IsUniversalHashFamily` on a nonempty family `H` via
`MeasureTheory.Measure.uniformOfFinset`. -/
theorem isUniversalHashFamily_iff_uniformMeasure {U β : Type*} [Fintype β] [DecidableEq β]
    [MeasurableSpace (U → β)] [MeasurableSingletonClass (U → β)]
    {H : Finset (U → β)} (hH : H.Nonempty) :
    IsUniversalHashFamily H ↔
      Nonempty β ∧ ∀ x y : U, x ≠ y →
        MeasureTheory.Measure.uniformOfFinset H {h | h x = h y} ≤ 1 / Fintype.card β := by
  rw [isUniversalHashFamily_iff_mul_le]
  have hcard_eq : ∀ (x y : U) {d : DecidablePred (fun h : U → β ↦ h ∈ {h | h x = h y})},
      (@Finset.filter (U → β) (fun h ↦ h ∈ {h | h x = h y}) d H).card =
      (H.filter (fun h ↦ h x = h y)).card := fun x y _ ↦ by
    congr 1
  have hH0 : (H.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hH.card_ne_zero
  have hHtop : (H.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine ⟨fun ⟨_, hβ, hmul⟩ ↦ ⟨hβ, fun x y hxy ↦ ?_⟩,
    fun ⟨hβ, hmeas⟩ ↦ ⟨hH, hβ, fun x y hxy ↦ ?_⟩⟩
  · have hβ0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hβtop : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [MeasureTheory.Measure.uniformOfFinset_apply, hcard_eq x y, one_div,
      ENNReal.div_le_iff hH0 hHtop, mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl hβ0) (Or.inl hβtop), ← Nat.cast_mul]
    convert (Nat.cast_le (α := ℝ≥0∞)).mpr (hmul x y hxy)
  · have hβ0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hβtop : (Fintype.card β : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hm := hmeas x y hxy
    rw [MeasureTheory.Measure.uniformOfFinset_apply, hcard_eq x y, one_div,
      ENNReal.div_le_iff hH0 hHtop, mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl hβ0) (Or.inl hβtop), ← Nat.cast_mul] at hm
    convert (Nat.cast_le (α := ℝ≥0∞)).mp hm

/-- Conjugating a hash family along equivalences on the domain and codomain preserves
`2`-universality. -/
theorem isUniversalHashFamily_image_equiv_iff {U U' β β' : Type*}
    [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    [DecidableEq (U' → β')]
    (eU : U' ≃ U) (eβ : β ≃ β') (H : Finset (U → β)) :
    IsUniversalHashFamily (H.image fun h x ↦ eβ (h (eU x))) ↔ IsUniversalHashFamily H := by
  let φ : (U → β) → (U' → β') := fun h x ↦ eβ (h (eU x))
  have hφ_inj : Function.Injective φ := fun h₁ h₂ hEq ↦ by
    funext x
    have hx := congrFun hEq (eU.symm x)
    simp only [φ, Equiv.apply_symm_apply] at hx
    exact eβ.injective hx
  have hcard_eq : Fintype.card β' = Fintype.card β := Fintype.card_congr eβ.symm
  have hnonempty_eq : Nonempty β' ↔ Nonempty β := eβ.symm.nonempty_congr
  rw [isUniversalHashFamily_iff_mul_le, isUniversalHashFamily_iff_mul_le]
  change (H.image φ).Nonempty ∧ Nonempty β' ∧ _ ↔ _
  rw [Finset.image_nonempty, Finset.card_image_of_injective H hφ_inj, hcard_eq, hnonempty_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_,
    fun h x' y' hx'y' ↦ ?_⟩
  · have hxy' : eU.symm x ≠ eU.symm y := eU.symm.injective.ne hxy
    have hfilt : ((H.image φ).filter fun g ↦ g (eU.symm x) = g (eU.symm y)) =
        (H.filter fun f ↦ f x = f y).image φ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_image, φ]
      constructor
      · rintro ⟨⟨f, hf, rfl⟩, hg⟩
        simp only [Equiv.apply_symm_apply, eβ.injective.eq_iff] at hg
        exact ⟨f, ⟨hf, hg⟩, rfl⟩
      · rintro ⟨f, ⟨hf, hfxy⟩, rfl⟩
        refine ⟨⟨f, hf, rfl⟩, ?_⟩
        simp only [Equiv.apply_symm_apply, hfxy]
    have hstep := h (eU.symm x) (eU.symm y) hxy'
    rw [hfilt, Finset.card_image_of_injective _ hφ_inj] at hstep
    exact hstep
  · have hxy : eU x' ≠ eU y' := eU.injective.ne hx'y'
    have hfilt : ((H.image φ).filter fun g ↦ g x' = g y') =
        (H.filter fun f ↦ f (eU x') = f (eU y')).image φ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_image, φ]
      constructor
      · rintro ⟨⟨f, hf, rfl⟩, hg⟩
        exact ⟨f, ⟨hf, eβ.injective hg⟩, rfl⟩
      · rintro ⟨f, ⟨hf, hfxy⟩, rfl⟩
        exact ⟨⟨f, hf, rfl⟩, congrArg eβ hfxy⟩
    rw [hfilt, Finset.card_image_of_injective _ hφ_inj]
    exact h (eU x') (eU y') hxy

end CoreDefs

/-! ### Carter--Wegman linear matrix hash families and negative witnesses -/

section LinearConstructions

/-- The Carter--Wegman linear hash family of all `k × n` matrix-vector multiplication maps
`x ↦ M *ᵥ x` over a finite field `K`. -/
def linearHashFamily (K : Type*) [Field K] [Fintype K] [DecidableEq K] (n k : ℕ) :
    Finset ((Fin n → K) → (Fin k → K)) :=
  Finset.univ.image (fun M : Matrix (Fin k) (Fin n) K ↦ M.mulVec)

/-- Unfolding equality for `PaperLib.HashFamily.linearHashFamily`. -/
theorem linearHashFamily_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] (n k : ℕ) :
    linearHashFamily K n k = Finset.univ.image (fun M : Matrix (Fin k) (Fin n) K ↦ M.mulVec) := by
  rfl

/-- Distinct `k × n` matrices induce distinct multiplication maps `K^n → K^k`, proved by
evaluating on the standard basis vectors `Pi.single j 1`. -/
theorem matrix_mulVec_injective (K : Type*) [Field K] (n k : ℕ) :
    Function.Injective (fun M : Matrix (Fin k) (Fin n) K ↦ M.mulVec) := by
  intro M₁ M₂ hEq
  ext i j
  have hcol : M₁.mulVec (Pi.single j 1) = M₂.mulVec (Pi.single j 1) := congrFun hEq _
  simpa [Matrix.mulVec_single_one] using congrFun hcol i

/-- The Carter--Wegman linear hash family over `K` has cardinality `|K|^(k * n)`. -/
theorem card_linearHashFamily (K : Type*) [Field K] [Fintype K] [DecidableEq K] (n k : ℕ) :
    (linearHashFamily K n k).card = Fintype.card K ^ (k * n) := by
  rw [linearHashFamily, Finset.card_image_of_injective _ (matrix_mulVec_injective K n k),
    Finset.card_univ]
  change Fintype.card (Fin k → Fin n → K) = _
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]
  rw [mul_comm]

/-- The Carter--Wegman linear hash family is always nonempty. -/
theorem linearHashFamily_nonempty (K : Type*) [Field K] [Fintype K] [DecidableEq K] (n k : ℕ) :
    (linearHashFamily K n k).Nonempty :=
  ⟨(0 : Matrix (Fin k) (Fin n) K).mulVec,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- For distinct `x ≠ y` in `Fin n → K`, the number of functions in `linearHashFamily K n k`
colliding on `x` and `y` is `|K|^(k * (n - 1))`. -/
theorem card_linearHashFamily_filter_eq (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (n k : ℕ) {x y : Fin n → K} (hxy : x ≠ y) :
    ((linearHashFamily K n k).filter fun h ↦ h x = h y).card = Fintype.card K ^ (k * (n - 1)) := by
  let v : Fin n → K := x - y
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hxy
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
  let S : Finset (Matrix (Fin k) (Fin n) K) :=
    Finset.univ.filter fun M ↦ M.mulVec x = M.mulVec y
  have himg : S.image (fun M : Matrix (Fin k) (Fin n) K ↦ M.mulVec) =
      (linearHashFamily K n k).filter fun h ↦ h x = h y := by
    ext h
    simp only [S, linearHashFamily, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨M, hM, hEq⟩ ↦ ⟨⟨M, hEq⟩, hEq ▸ hM⟩,
      fun ⟨⟨M, hEq⟩, hh⟩ ↦ ⟨M, hEq.symm ▸ hh, hEq⟩⟩
  rw [← himg, Finset.card_image_of_injective S (matrix_mulVec_injective K n k)]
  let J : Finset (Fin n) := Finset.univ.erase j₀
  let mkMat : (Fin k → J → K) → Matrix (Fin k) (Fin n) K :=
    fun A ↦ Matrix.of fun i j ↦
      if hj : j ∈ J then A i ⟨j, hj⟩ else -(∑ j' : J, A i j' * v j'.val) * (v j₀)⁻¹
  have hmkMat_eq : ∀ A, (mkMat A).mulVec x = (mkMat A).mulVec y := fun A ↦ by
    rw [← sub_eq_zero, ← Matrix.mulVec_sub]
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    change ∑ j ∈ (Finset.univ : Finset (Fin n)), mkMat A i j * v j = 0
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ mkMat A i j * v j) (Finset.mem_univ j₀)]
    have h0 : mkMat A i j₀ * v j₀ = -(∑ j' : J, A i j' * v j'.val) := by
      dsimp only [mkMat, Matrix.of_apply]
      split_ifs with hj
      · exact absurd hj (Finset.notMem_erase j₀ Finset.univ)
      · rw [mul_assoc, inv_mul_cancel₀ hj₀, mul_one]
    have h1 : (∑ j ∈ J, mkMat A i j * v j) = ∑ j' : J, A i j' * v j'.val := by
      rw [← Finset.sum_attach J (fun j ↦ mkMat A i j * v j), ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      dsimp only [mkMat, Matrix.of_apply]
      split_ifs with hj
      · rfl
      · exact absurd j'.property hj
    change mkMat A i j₀ * v j₀ + ∑ j ∈ J, mkMat A i j * v j = 0
    rw [h0, h1, neg_add_cancel]
  let e : {M : Matrix (Fin k) (Fin n) K // M.mulVec x = M.mulVec y} ≃ (Fin k → J → K) :=
    { toFun := fun M i j ↦ M.val i j.val
      invFun := fun A ↦ ⟨mkMat A, hmkMat_eq A⟩
      left_inv := fun ⟨M, hM⟩ ↦ by
        ext i j
        change mkMat (fun i' j' ↦ M i' j'.val) i j = M i j
        dsimp only [mkMat, Matrix.of_apply]
        split_ifs with hj
        · rfl
        · have hj_eq : j = j₀ := by
            by_contra hne
            exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
          subst hj_eq
          have hMv : M.mulVec v = 0 := by
            dsimp only [v]
            rw [Matrix.mulVec_sub, sub_eq_zero]
            exact hM
          have hi : ∑ j' ∈ (Finset.univ : Finset (Fin n)), M i j' * v j' = 0 := by
            have := congrFun hMv i
            simpa [Matrix.mulVec, dotProduct] using this
          rw [← Finset.add_sum_erase Finset.univ (fun j' ↦ M i j' * v j') (Finset.mem_univ j)]
            at hi
          change M i j * v j + ∑ j' ∈ J, M i j' * v j' = 0 at hi
          rw [← Finset.sum_attach J (fun j' ↦ M i j' * v j'), ← Finset.univ_eq_attach] at hi
          have hmul : M i j * v j = -(∑ j' : J, M i j'.val * v j'.val) :=
            eq_neg_of_add_eq_zero_left hi
          rw [← hmul, mul_inv_cancel_right₀ hj₀]
      right_inv := fun A ↦ by
        funext i j
        change mkMat A i j.val = A i j
        dsimp only [mkMat, Matrix.of_apply]
        split_ifs with hj
        · rfl
        · exact absurd j.property hj }
  have hS_eq : S.card = Fintype.card {M : Matrix (Fin k) (Fin n) K // M.mulVec x = M.mulVec y} := by
    rw [Fintype.card_subtype]
  have hJ_card : Fintype.card J = n - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
      Fintype.card_fin]
  rw [hS_eq, Fintype.card_congr e]
  simp only [Fintype.card_fun, Fintype.card_fin, hJ_card, ← pow_mul]
  rw [mul_comm]

/-- Product-form counting identity for collisions in `linearHashFamily`: for distinct `x ≠ y`,
`#{h ∈ linearHashFamily K n k | h x = h y} * |K|^k = |K|^(k * n)`. -/
theorem card_linearHashFamily_filter_eq_mul (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (n k : ℕ) {x y : Fin n → K} (hxy : x ≠ y) :
    ((linearHashFamily K n k).filter fun h ↦ h x = h y).card * Fintype.card K ^ k =
      Fintype.card K ^ (k * n) := by
  have hn : 1 ≤ n := by
    by_contra hn0
    have hn_zero : n = 0 := by omega
    subst hn_zero
    exact hxy (Subsingleton.elim x y)
  rw [card_linearHashFamily_filter_eq K n k hxy, ← pow_add]
  congr 1
  calc k * (n - 1) + k = k * ((n - 1) + 1) := by rw [mul_add, mul_one]
    _ = k * n := by congr 1; omega

/-- Exact pairwise collision probability `1 / |K^k|` for `linearHashFamily K n k`. -/
theorem card_filter_div_card_linearHashFamily (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (n k : ℕ) {x y : Fin n → K} (hxy : x ≠ y) :
    (((linearHashFamily K n k).filter fun h ↦ h x = h y).card : ℝ) /
        (linearHashFamily K n k).card =
      1 / Fintype.card (Fin k → K) := by
  have hcard_fam : (linearHashFamily K n k).card = Fintype.card K ^ (k * n) :=
    card_linearHashFamily K n k
  have hcard_cod : Fintype.card (Fin k → K) = Fintype.card K ^ k := by
    simp [Fintype.card_fin]
  have hmul_nat := card_linearHashFamily_filter_eq_mul K n k hxy
  have hfam_pos : (0 : ℝ) < (linearHashFamily K n k).card :=
    Nat.cast_pos.mpr (linearHashFamily_nonempty K n k).card_pos
  have hcod_pos : (0 : ℝ) < Fintype.card (Fin k → K) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [div_eq_div_iff hfam_pos.ne' hcod_pos.ne', one_mul]
  exact_mod_cast (by rw [hcard_cod, hcard_fam]; exact hmul_nat)

/-- The Carter--Wegman linear matrix family over any finite field `K` is a universal hash
family. -/
theorem isUniversalHashFamily_linearHashFamily (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (n k : ℕ) : IsUniversalHashFamily (linearHashFamily K n k) := by
  refine ⟨linearHashFamily_nonempty K n k, ⟨0⟩, fun x y hxy ↦ ?_⟩
  rw [card_filter_div_card_linearHashFamily K n k hxy]

/-- Canonical equivalence between `Bool` and `ZMod 2`, mapping `false ↦ 0` and `true ↦ 1`. -/
def boolEquivZModTwo : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv x := by
    fin_cases x
    · rfl
    · rfl

/-- Unfolding equality for `PaperLib.HashFamily.boolEquivZModTwo`. -/
theorem boolEquivZModTwo_def :
    (boolEquivZModTwo : Bool → ZMod 2) = fun b ↦ if b then 1 else 0 := by
  rfl

/-- Evaluation formula for `PaperLib.HashFamily.boolEquivZModTwo`. -/
@[simp, grind =]
theorem boolEquivZModTwo_apply (b : Bool) :
    boolEquivZModTwo b = if b then 1 else 0 := by
  rfl

/-- Inverse evaluation formula for `PaperLib.HashFamily.boolEquivZModTwo`. -/
@[simp, grind =]
theorem boolEquivZModTwo_symm_apply (x : ZMod 2) :
    boolEquivZModTwo.symm x = decide (x = 1) := by
  rfl

/-- Binary Carter--Wegman linear hash family `(Fin n → Bool) → (Fin k → Bool)` obtained by
conjugating `linearHashFamily (ZMod 2) n k` along `boolEquivZModTwo`. -/
def f2LinearHashFamily (n k : ℕ) : Finset ((Fin n → Bool) → (Fin k → Bool)) :=
  (linearHashFamily (ZMod 2) n k).image
    fun h x i ↦ boolEquivZModTwo.symm (h (fun j ↦ boolEquivZModTwo (x j)) i)

/-- Unfolding equality for `PaperLib.HashFamily.f2LinearHashFamily`. -/
theorem f2LinearHashFamily_def (n k : ℕ) :
    f2LinearHashFamily n k =
      (linearHashFamily (ZMod 2) n k).image
        fun h x i ↦ boolEquivZModTwo.symm (h (fun j ↦ boolEquivZModTwo (x j)) i) := by
  rfl

/-- The binary Carter--Wegman linear hash family has cardinality `2^(k * n)`. -/
theorem card_f2LinearHashFamily (n k : ℕ) :
    (f2LinearHashFamily n k).card = 2 ^ (k * n) := by
  let eU : (Fin n → Bool) ≃ (Fin n → ZMod 2) := Equiv.piCongrRight fun _ ↦ boolEquivZModTwo
  let eβ : (Fin k → ZMod 2) ≃ (Fin k → Bool) := Equiv.piCongrRight fun _ ↦ boolEquivZModTwo.symm
  let φ : ((Fin n → ZMod 2) → (Fin k → ZMod 2)) → ((Fin n → Bool) → (Fin k → Bool)) :=
    fun h x ↦ eβ (h (eU x))
  have hφ_inj : Function.Injective φ := fun h₁ h₂ hEq ↦ by
    funext x
    have hx := congrFun hEq (eU.symm x)
    simp only [φ, Equiv.apply_symm_apply] at hx
    exact eβ.injective hx
  have hcard_eq : (f2LinearHashFamily n k).card = (linearHashFamily (ZMod 2) n k).card :=
    Finset.card_image_of_injective _ hφ_inj
  rw [hcard_eq, card_linearHashFamily, ZMod.card]

/-- The binary Carter--Wegman linear hash family is nonempty. -/
theorem f2LinearHashFamily_nonempty (n k : ℕ) : (f2LinearHashFamily n k).Nonempty :=
  (linearHashFamily_nonempty (ZMod 2) n k).image _

/-- For distinct `x ≠ y` in `Fin n → Bool`, the number of functions in `f2LinearHashFamily n k`
colliding on `x` and `y` is `2^(k * (n - 1))`. -/
theorem card_f2LinearHashFamily_filter_eq (n k : ℕ) {x y : Fin n → Bool} (hxy : x ≠ y) :
    ((f2LinearHashFamily n k).filter fun h ↦ h x = h y).card = 2 ^ (k * (n - 1)) := by
  let eU : (Fin n → Bool) ≃ (Fin n → ZMod 2) := Equiv.piCongrRight fun _ ↦ boolEquivZModTwo
  let eβ : (Fin k → ZMod 2) ≃ (Fin k → Bool) := Equiv.piCongrRight fun _ ↦ boolEquivZModTwo.symm
  let φ : ((Fin n → ZMod 2) → (Fin k → ZMod 2)) → ((Fin n → Bool) → (Fin k → Bool)) :=
    fun h a ↦ eβ (h (eU a))
  have hφ_inj : Function.Injective φ := fun h₁ h₂ hEq ↦ by
    funext a
    have ha := congrFun hEq (eU.symm a)
    simp only [φ, Equiv.apply_symm_apply] at ha
    exact eβ.injective ha
  have hfilt : ((f2LinearHashFamily n k).filter fun h ↦ h x = h y) =
      ((linearHashFamily (ZMod 2) n k).filter fun h ↦ h (eU x) = h (eU y)).image φ := by
    ext g
    simp only [f2LinearHashFamily, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨h, hh, rfl⟩, hg⟩
      exact ⟨h, ⟨hh, eβ.injective hg⟩, rfl⟩
    · rintro ⟨h, ⟨hh, hxy'⟩, rfl⟩
      exact ⟨⟨h, hh, rfl⟩, congrArg eβ hxy'⟩
  rw [hfilt, Finset.card_image_of_injective _ hφ_inj,
    card_linearHashFamily_filter_eq (ZMod 2) n k (eU.injective.ne hxy), ZMod.card]

/-- Exact pairwise collision probability `1 / 2^k` for `f2LinearHashFamily n k`. -/
theorem card_filter_div_card_f2LinearHashFamily (n k : ℕ) {x y : Fin n → Bool} (hxy : x ≠ y) :
    (((f2LinearHashFamily n k).filter fun h ↦ h x = h y).card : ℝ) /
        (f2LinearHashFamily n k).card =
      1 / Fintype.card (Fin k → Bool) := by
  rw [card_f2LinearHashFamily_filter_eq n k hxy, card_f2LinearHashFamily]
  have hn : 1 ≤ n := by
    by_contra hn0
    have hn_zero : n = 0 := by omega
    subst hn_zero
    exact hxy (Subsingleton.elim x y)
  have hcod : Fintype.card (Fin k → Bool) = 2 ^ k := by simp [Fintype.card_fin]
  have hmul : 2 ^ (k * (n - 1)) * 2 ^ k = 2 ^ (k * n) := by
    rw [← pow_add]
    congr 1
    calc k * (n - 1) + k = k * ((n - 1) + 1) := by rw [mul_add, mul_one]
      _ = k * n := by congr 1; omega
  have hfam_pos : (0 : ℝ) < (2 ^ (k * n) : ℕ) := by positivity
  have hcod_pos : (0 : ℝ) < Fintype.card (Fin k → Bool) := by positivity
  rw [div_eq_div_iff hfam_pos.ne' hcod_pos.ne', one_mul]
  exact_mod_cast (by rw [hcod]; exact hmul)

/-- The binary Carter--Wegman linear hash family `f2LinearHashFamily n k` is universal. -/
theorem isUniversalHashFamily_f2LinearHashFamily (n k : ℕ) :
    IsUniversalHashFamily (f2LinearHashFamily n k) := by
  let eU : (Fin n → Bool) ≃ (Fin n → ZMod 2) := Equiv.piCongrRight fun _ ↦ boolEquivZModTwo
  let eβ : (Fin k → ZMod 2) ≃ (Fin k → Bool) := Equiv.piCongrRight fun _ ↦ boolEquivZModTwo.symm
  exact (isUniversalHashFamily_image_equiv_iff eU eβ (linearHashFamily (ZMod 2) n k)).mpr
    (isUniversalHashFamily_linearHashFamily (ZMod 2) n k)

/-- When `k < n`, the Boolean vector space `Fin k → Bool` has strictly smaller cardinality than
`Fin n → Bool`. -/
theorem fintype_card_fin_bool_lt {n k : ℕ} (hkn : k < n) :
    Fintype.card (Fin k → Bool) < Fintype.card (Fin n → Bool) := by
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hkn

/-- Whenever `k < n`, there exists a universal hash family compressing `Fin n → Bool` into the
strictly smaller codomain `Fin k → Bool`. -/
theorem exists_universalHashFamily_bool_shrink {n k : ℕ} (hkn : k < n) :
    ∃ H : Finset ((Fin n → Bool) → (Fin k → Bool)),
      IsUniversalHashFamily H ∧ Fintype.card (Fin k → Bool) < Fintype.card (Fin n → Bool) :=
  ⟨f2LinearHashFamily n k, isUniversalHashFamily_f2LinearHashFamily n k,
    fintype_card_fin_bool_lt hkn⟩

/-- Non-degenerate concrete positive witness: `f2LinearHashFamily 2 1` is a universal hash family
of cardinality `4` mapping `Fin 2 → Bool` into `Fin 1 → Bool`. -/
theorem exists_universalHashFamily_nontrivial :
    ∃ H : Finset ((Fin 2 → Bool) → (Fin 1 → Bool)),
      2 ≤ H.card ∧ IsUniversalHashFamily H :=
  ⟨f2LinearHashFamily 2 1, by rw [card_f2LinearHashFamily]; decide,
    isUniversalHashFamily_f2LinearHashFamily 2 1⟩

/-- If `U` has at least two elements and `2 ≤ Fintype.card β`, then no singleton constant family
`{fun _ ↦ b₀}` is universal. -/
theorem not_isUniversalHashFamily_singleton_const {U β : Type*} [Fintype β] [DecidableEq β]
    [Nontrivial U] (hβ : 2 ≤ Fintype.card β) (b₀ : β) :
    ¬ IsUniversalHashFamily ({fun _ : U ↦ b₀} : Finset (U → β)) := by
  rw [isUniversalHashFamily_iff_mul_le]
  rintro ⟨_, _, hmul⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne U
  have h := hmul x y hxy
  have hfilt : ({fun _ : U ↦ b₀} : Finset (U → β)).filter (fun h ↦ h x = h y) =
      {fun _ : U ↦ b₀} := by
    simp
  rw [hfilt, Finset.card_singleton, one_mul] at h
  omega

/-- Concrete negative witness on `(Fin 2 → Bool) → (Fin 1 → Bool)`: a singleton constant family
fails `IsUniversalHashFamily`. -/
theorem exists_not_isUniversalHashFamily_nontrivial :
    ∃ H : Finset ((Fin 2 → Bool) → (Fin 1 → Bool)), ¬ IsUniversalHashFamily H :=
  ⟨{fun _ _ ↦ false},
    not_isUniversalHashFamily_singleton_const (by simp) (fun _ ↦ false)⟩

end LinearConstructions

/-! ### Preimage intersection decomposition and uniform fiber ratios -/

section PreimageAndFibers

/-- A singleton preimage under a product-valued map decomposes as the intersection of the
coordinatewise preimages. -/
theorem preimage_pi_eq_iInter {A ι : Type*} {α : ι → Type*}
    (τ : A → ∀ i : ι, α i) (y : ∀ i : ι, α i) :
    τ ⁻¹' {y} = ⋂ i : ι, {a : A | τ a i = y i} := by
  ext a
  simp [funext_iff]

/-- Over a finite domain `A` and finite index set `ι`, the filtered finset `{a | τ a = y}`
coincides as a set with the bounded coordinatewise intersection over `Finset.univ`. -/
theorem finset_filter_pi_eq_eq_biInter {A ι : Type*} {α : ι → Type*}
    [Fintype A] [Fintype ι] [DecidableEq (∀ i : ι, α i)]
    (τ : A → ∀ i : ι, α i) (y : ∀ i : ι, α i) :
    ((Finset.univ.filter fun a ↦ τ a = y : Finset A) : Set A) =
      ⋂ i ∈ (Finset.univ : Finset ι), {a : A | τ a i = y i} := by
  ext a
  simp [funext_iff]

/-- Subset form of `finset_filter_pi_eq_eq_biInter` for a finite subset `S : Finset A`. -/
theorem finset_filter_pi_eq_eq_inter_biInter {A ι : Type*} {α : ι → Type*}
    [Fintype ι] [DecidableEq (∀ i : ι, α i)]
    (S : Finset A) (τ : A → ∀ i : ι, α i) (y : ∀ i : ι, α i) :
    ((S.filter fun a ↦ τ a = y : Finset A) : Set A) =
      (S : Set A) ∩ ⋂ i ∈ (Finset.univ : Finset ι), {a : A | τ a i = y i} := by
  ext a
  simp [funext_iff]

/-- Over a finite domain `A`, the uniform measure of the singleton preimage `τ ⁻¹' {y}` equals the
uniform measure of the coordinatewise intersection and equals `# {a | τ a = y} / Fintype.card A`. -/
theorem uniformOfFinset_preimage_pi_eq {A ι : Type*} {α : ι → Type*}
    [Fintype A] [Fintype ι] [DecidableEq (∀ i : ι, α i)]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    (τ : A → ∀ i : ι, α i) (y : ∀ i : ι, α i) :
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset A) (τ ⁻¹' {y}) =
        MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset A)
          (⋂ i ∈ (Finset.univ : Finset ι), {a : A | τ a i = y i}) ∧
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset A) (τ ⁻¹' {y}) =
        ((Finset.univ.filter fun a ↦ τ a = y).card : ℝ≥0∞) / Fintype.card A := by
  have hset : τ ⁻¹' {y} = ⋂ i ∈ (Finset.univ : Finset ι), {a : A | τ a i = y i} := by
    ext a
    simp [funext_iff]
  have hcard_eq : ∀ {d : DecidablePred (fun a : A ↦ a ∈ τ ⁻¹' {y})},
      (@Finset.filter A (fun a : A ↦ a ∈ τ ⁻¹' {y}) d Finset.univ).card =
      (Finset.univ.filter fun a : A ↦ τ a = y).card := by
    intro d
    congr 1
    ext a
    simp
  refine ⟨by rw [hset], ?_⟩
  rw [MeasureTheory.Measure.uniformOfFinset_apply, Finset.card_univ, hcard_eq]

/-- If `S` has cardinality `2 ^ n / k` where `0 < k` and `k ∣ 2 ^ n`, then its uniform selection
ratio over a set of size `2 ^ n` is `1 / k`. -/
theorem card_div_pow_two_eq_inv {α : Type*} {S : Finset α} {n k : ℕ}
    (hk : 0 < k) (hdvd : k ∣ 2 ^ n) (hcard : S.card = 2 ^ n / k) :
    (S.card : ℝ) / (2 : ℝ) ^ n = 1 / (k : ℝ) := by
  have hmul : k * S.card = 2 ^ n := by
    rw [hcard]
    exact Nat.mul_div_cancel' hdvd
  have hmulR : (k : ℝ) * (S.card : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hmul
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hpowR : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  rw [div_eq_div_iff hpowR hkR, one_mul, mul_comm, hmulR]

/-- Special case of `card_div_pow_two_eq_inv` for `k = 8` when `3 ≤ n`. -/
theorem card_div_pow_two_eq_one_div_eight {α : Type*} {S : Finset α} {n : ℕ}
    (hn : 3 ≤ n) (hcard : S.card = 2 ^ n / 8) :
    (S.card : ℝ) / (2 : ℝ) ^ n = 1 / 8 := by
  have hdvd : 8 ∣ 2 ^ n := by
    change 2 ^ 3 ∣ 2 ^ n
    exact Nat.pow_dvd_pow 2 hn
  have h := card_div_pow_two_eq_inv (by omega : 0 < 8) hdvd hcard
  norm_num at h ⊢
  exact h

end PreimageAndFibers

end PaperLib.HashFamily
