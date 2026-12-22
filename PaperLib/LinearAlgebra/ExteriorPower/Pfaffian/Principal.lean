module

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Congruence
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Principal Sub-Pfaffians, Generic Partial Derivatives, Block-Diagonal Pfaffians, and Borderings

Building on `Matrix.pfaffian` (`PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Congruence`),
`Matrix.IsAlternating` (`PaperLib.LinearAlgebra.Determinant.Pfaffian`), and
`Matrix.ofStrictUpper` (`TauCeti.LinearAlgebra.Matrix.Alternating`), this module develops the
characteristic-free calculus of principal sub-Pfaffians over arbitrary commutative rings `R`:

* **Even-cardinality index subsets (`Matrix.EvenFinset`)**: subsets of `Fin h` of even cardinality,
  exact cardinality `if h = 0 then 1 else 2 ^ (h - 1)`, constructors (`empty`, `pair`, `quad`,
  `mapCastSucc`, `erasePair`), and canonical order embeddings `EvenFinset.orderEmb`.
* **Strictly upper-triangular coordinates (`Matrix.StrictUpperIdx`)**: strict-upper index pairs of
  cardinality `h * (h - 1) / 2`, extraction `Matrix.strictUpperOfMatrix`, the characteristic-free
  submodule `Matrix.alternatingSubmodule`, its coordinate isomorphism
  `Matrix.strictUpperLinearEquivAlternating`, and dimension `h * (h - 1) / 2`.
* **Principal sub-Pfaffians (`Matrix.principalSubPfaffian`)**: low-degree evaluations (`empty`,
  `pair`, `quad`), zero-matrix evaluation, base change `RingHom.map_principalSubPfaffian`,
  `Fin.castSucc` restriction, and vanishing on alternating matrices with a zero row.
* **Generic skew-symmetric polynomial matrices and exact partial derivatives**:
  `Matrix.genericSkewMatrix`, `Matrix.genericPrincipalSubPfaffian`, evaluation specialization, and
  the exact signed closed-form partial derivative identity for all `i < j`.
* **Weighted `2 × 2` block-diagonal alternating matrices and symplectic symmetric-product space**:
  `Matrix.blockDiagSkew2` (specializing to `Matrix.symplecticBlockDiag`), principal sub-Pfaffian
  factorization on pair-closed subsets `Matrix.pairClosedOfBlockSet` and vanishing off them,
  `J * J = -1`, and the linear isomorphism from `Matrix.symplecticSymmSubmodule` to
  `Matrix.symmMatrixSubmodule` of dimension `m * (2 * m + 1)`.
* **Bordered skew-symmetric matrices (`Matrix.borderSkewMatrix`)**: preservation of
  `Matrix.IsAlternating`, vanishing at `y = 0` on subsets containing `Fin.last s`, and exact
  first-order border-derivative evaluations on size-`2` and size-`4` subsets.

## Main declarations

* `Matrix.EvenFinset`, `Matrix.EvenFinset.empty`, `Matrix.EvenFinset.pair`,
  `Matrix.EvenFinset.quad`, `Matrix.EvenFinset.mapCastSucc`, `Matrix.EvenFinset.erasePair`,
  `Matrix.EvenFinset.orderEmb`, `Matrix.card_evenFinset`, `Matrix.card_evenFinset_of_pos`.
* `Matrix.StrictUpperIdx`, `Matrix.card_strictUpperIdx`, `Matrix.strictUpperOfMatrix`,
  `Matrix.ofStrictUpper_smul`, `Matrix.alternatingSubmodule`,
  `Matrix.strictUpperLinearEquivAlternating`, `Matrix.finrank_alternatingSubmodule`.
* `Matrix.principalSubPfaffian`, `Matrix.principalSubPfaffian_def`,
  `Matrix.principalSubPfaffian_empty`, `Matrix.principalSubPfaffian_pair`,
  `Matrix.principalSubPfaffian_quad`, `Matrix.principalSubPfaffian_zero`,
  `RingHom.map_principalSubPfaffian`, `Matrix.principalSubPfaffian_submatrix_castSucc`,
  `Matrix.pfaffian_eq_zero_of_row_zero`.
* `Matrix.genericSkewMatrix`, `Matrix.genericPrincipalSubPfaffian`,
  `Matrix.eval_genericPrincipalSubPfaffian`, `Matrix.pderiv_genericPrincipalSubPfaffian_of_notMem`,
  `Matrix.pderiv_genericPrincipalSubPfaffian_of_mem`,
  `Matrix.eval_pderiv_genericPrincipalSubPfaffian_of_mem`,
  `Matrix.pderiv_genericPrincipalSubPfaffian_empty`,
  `Matrix.pderiv_genericPrincipalSubPfaffian_pair`,
  `Matrix.pderiv_genericPrincipalSubPfaffian_quad`.
* `Matrix.blockDiagSkew2`, `Matrix.isAlternating_blockDiagSkew2`,
  `Matrix.blockDiagSkew2_ones_eq_symplecticBlockDiag`,
  `Matrix.symplecticBlockDiag_mul_symplecticBlockDiag`, `Matrix.isUnit_det_symplecticBlockDiag`,
  `Matrix.pfaffian_blockDiagSkew2`, `Matrix.pairClosedOfBlockSet`,
  `Matrix.principalSubPfaffian_blockDiagSkew2_pairClosed`,
  `Matrix.principalSubPfaffian_blockDiagSkew2_of_not_pairClosed`,
  `Matrix.symmMatrixSubmodule`, `Matrix.upperTriLinearEquivSymm`,
  `Matrix.finrank_symmMatrixSubmodule`, `Matrix.symplecticSymmSubmodule`,
  `Matrix.symplecticSymmLinearEquiv`, `Matrix.finrank_symplecticSymmSubmodule`.
* `Matrix.borderSkewMatrix`, `Matrix.isAlternating_borderSkewMatrix`,
  `Matrix.principalSubPfaffian_borderSkewMatrix_mapCastSucc`,
  `Matrix.principalSubPfaffian_borderSkewMatrix_zero_of_last_mem`,
  `Matrix.eval_pderiv_borderSkewMatrix_pair_last`,
  `Matrix.eval_pderiv_borderSkewMatrix_quad_last`,
  `Matrix.eval_pderiv_borderSkewMatrix_zero_castSucc_of_last_mem`.
* `Matrix.exists_principalSubPfaffian_ne_zero_and_eq_zero`,
  `Matrix.exists_mem_symplecticSymmSubmodule_ne_zero`,
  `Matrix.exists_notMem_symplecticSymmSubmodule`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Even-Cardinality Index Subsets -/

section EvenFinset

/-- The type of even-cardinality subsets of `Fin h`. -/
abbrev EvenFinset (h : ℕ) : Type :=
  {s : Finset (Fin h) // Even s.card}

namespace EvenFinset

/-- The empty subset of `Fin h`, which has even cardinality `0`. -/
def empty {h : ℕ} : EvenFinset h :=
  ⟨∅, Even.zero⟩

@[simp, grind =]
theorem val_empty {h : ℕ} : (empty (h := h)).val = ∅ := rfl

/-- The two-element subset `{i, j} ⊆ Fin h` associated to a strictly increasing pair `i < j`. -/
def pair {h : ℕ} {i j : Fin h} (hij : i < j) : EvenFinset h :=
  ⟨{i, j}, by rw [Finset.card_pair hij.ne]; exact even_two⟩

@[simp, grind =]
theorem val_pair {h : ℕ} {i j : Fin h} (hij : i < j) : (pair hij).val = {i, j} := rfl

/-- The four-element subset `{a, b, c, d} ⊆ Fin h` associated to `a < b < c < d`. -/
def quad {h : ℕ} {a b c d : Fin h} (hab : a < b) (hbc : b < c) (hcd : c < d) : EvenFinset h :=
  ⟨{a, b, c, d}, by
    have hcard : ({a, b, c, d} : Finset (Fin h)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcd.ne]
      · simp [hbc.ne, (hbc.trans hcd).ne]
      · simp [hab.ne, (hab.trans hbc).ne, ((hab.trans hbc).trans hcd).ne]
    rw [hcard]; exact ⟨2, rfl⟩⟩

@[simp, grind =]
theorem val_quad {h : ℕ} {a b c d : Fin h} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (quad hab hbc hcd).val = {a, b, c, d} := rfl

/-- Embeds an even-cardinality subset of `Fin s` into `Fin (s + 1)` via `Fin.castSucc`. -/
def mapCastSucc {s : ℕ} (S : EvenFinset s) : EvenFinset (s + 1) :=
  ⟨S.val.map Fin.castSuccEmb, by simpa using S.property⟩

@[simp, grind =]
theorem val_mapCastSucc {s : ℕ} (S : EvenFinset s) :
    S.mapCastSucc.val = S.val.map Fin.castSuccEmb := rfl

@[simp]
theorem mapCastSucc_empty {s : ℕ} : (empty (h := s)).mapCastSucc = empty :=
  Subtype.ext (by simp)

/-- `Fin.last s` never belongs to the image of `Matrix.EvenFinset.mapCastSucc`. -/
theorem last_notMem_mapCastSucc {s : ℕ} (S : EvenFinset s) : Fin.last s ∉ S.mapCastSucc.val := by
  simp [Fin.castSucc_ne_last]

/-- `Matrix.EvenFinset.mapCastSucc` is injective. -/
theorem mapCastSucc_injective {s : ℕ} : Function.Injective (mapCastSucc (s := s)) := fun _ _ h ↦
  Subtype.ext (Finset.map_injective Fin.castSuccEmb (congrArg Subtype.val h))

/-- Removes two distinct elements `i, j ∈ S` from an even-cardinality subset `S`, yielding an
even-cardinality subset of cardinality `S.1.card - 2`. -/
def erasePair {h : ℕ} (S : EvenFinset h) {i j : Fin h}
    (hi : i ∈ S.val) (hj : j ∈ S.val) (hij : i ≠ j) : EvenFinset h :=
  ⟨(S.val.erase i).erase j, by
    have hj' : j ∈ S.val.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
    have hcard : ((S.val.erase i).erase j).card = S.val.card - 2 := by
      rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, Nat.sub_sub]
    have h2 : 2 ≤ S.val.card :=
      (Finset.card_pair hij).symm.trans_le (Finset.card_le_card
        (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩))
    obtain ⟨m, hm⟩ := S.property
    rw [hcard]; exact ⟨m - 1, by omega⟩⟩

@[simp, grind =]
theorem val_erasePair {h : ℕ} (S : EvenFinset h) {i j : Fin h}
    (hi : i ∈ S.val) (hj : j ∈ S.val) (hij : i ≠ j) :
    (S.erasePair hi hj hij).val = (S.val.erase i).erase j := rfl

/-- Removing a pair of distinct elements reduces the cardinality of an `EvenFinset` by `2`. -/
theorem card_erasePair {h : ℕ} (S : EvenFinset h) {i j : Fin h}
    (hi : i ∈ S.val) (hj : j ∈ S.val) (hij : i ≠ j) :
    (S.erasePair hi hj hij).val.card = S.val.card - 2 := by
  have hj' : j ∈ S.val.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  rw [val_erasePair, Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi, Nat.sub_sub]

/-- The canonical strictly increasing enumeration `Fin (2 * (S.1.card / 2)) ↪o Fin h` of an
even-cardinality subset `S : EvenFinset h`. -/
def orderEmb {h : ℕ} (S : EvenFinset h) : Fin (2 * (S.val.card / 2)) ↪o Fin h :=
  S.val.orderEmbOfFin (Nat.mul_div_cancel' (even_iff_two_dvd.mp S.property)).symm

/-- Definitional unfolding of `Matrix.EvenFinset.orderEmb` via `Finset.orderEmbOfFin`. -/
theorem orderEmb_def {h : ℕ} (S : EvenFinset h) :
    S.orderEmb = S.val.orderEmbOfFin (Nat.mul_div_cancel'
        (even_iff_two_dvd.mp S.property)).symm := rfl

@[simp]
theorem orderEmb_mem {h : ℕ} (S : EvenFinset h) (k : Fin (2 * (S.val.card / 2))) :
    S.orderEmb k ∈ S.val := Finset.orderEmbOfFin_mem S.val _ k

@[simp]
theorem range_orderEmb {h : ℕ} (S : EvenFinset h) :
    Set.range S.orderEmb = (S.val : Set (Fin h)) := Finset.range_orderEmbOfFin S.val _

end EvenFinset

/-- **Cardinality of `Matrix.EvenFinset h`**: there is `1` even-cardinality subset of `Fin 0`, and
`2 ^ (h - 1)` even-cardinality subsets of `Fin h` for every `h ≥ 1`. -/
theorem card_evenFinset (h : ℕ) :
    Fintype.card (EvenFinset h) = if h = 0 then 1 else 2 ^ (h - 1) := by
  cases h with
  | zero =>
    simp only [↓reduceIte]
    have : Unique (EvenFinset 0) :=
      ⟨⟨EvenFinset.empty⟩, fun S ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    exact Fintype.card_unique
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    let e : Finset (Fin n) ≃ EvenFinset (n + 1) :=
      { toFun := fun t ↦
          if ht : Even t.card then ⟨t.map Fin.castSuccEmb, by simpa using ht⟩
          else ⟨insert (Fin.last n) (t.map Fin.castSuccEmb), by
            have hnot : Fin.last n ∉ t.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
            rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
            exact (Nat.not_even_iff_odd.mp ht).add_one⟩
        invFun := fun S ↦ S.val.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
        left_inv := fun t ↦ by
          dsimp only; split_ifs <;> ext x <;> simp [Fin.castSucc_ne_last]
        right_inv := fun S ↦ by
          apply Subtype.ext; dsimp only
          set t := S.val.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
          have hmap : t.map Fin.castSuccEmb = S.val.erase (Fin.last n) := by
            ext x
            refine Fin.lastCases (by simp [Fin.castSucc_ne_last]) (fun a ↦ ?_) x
            simp only [Finset.mem_map, Fin.castSuccEmb_apply, Finset.mem_erase,
              Fin.castSucc_ne_last, ne_eq, not_false_eq_true, true_and]
            constructor
            · rintro ⟨b, hb, hba⟩
              have := Fin.castSucc_injective n hba
              subst this; exact Finset.mem_preimage.mp hb
            · intro ha
              exact ⟨a, Finset.mem_preimage.mpr ha, rfl⟩
          have hcard_t : t.card = (S.val.erase (Fin.last n)).card := by
            rw [← Finset.card_map Fin.castSuccEmb, hmap]
          by_cases hlast : Fin.last n ∈ S.val
          · have hodd : ¬ Even t.card := by
              rw [hcard_t, Finset.card_erase_of_mem hlast, Nat.not_even_iff_odd]
              obtain ⟨k, hk⟩ := S.property
              have hpos : 1 ≤ S.val.card := Finset.card_pos.mpr ⟨Fin.last n, hlast⟩
              exact ⟨k - 1, by omega⟩
            rw [dite_eq_right hodd]; dsimp only; rw [hmap, Finset.insert_erase hlast]
          · have heven : Even t.card := by
              rw [hcard_t, Finset.erase_eq_of_notMem hlast]; exact S.property
            rw [dite_eq_left heven]; dsimp only; rw [hmap, Finset.erase_eq_of_notMem hlast] }
    rw [← Fintype.card_congr e, Fintype.card_finset, Fintype.card_fin]

/-- For `1 ≤ h`, the number of even-cardinality subsets of `Fin h` is `2 ^ (h - 1)`. -/
theorem card_evenFinset_of_pos {h : ℕ} (hh : 1 ≤ h) :
    Fintype.card (EvenFinset h) = 2 ^ (h - 1) := by
  rw [card_evenFinset, ite_eq_right (by omega)]

end EvenFinset

/-! ### 2. Strictly Upper-Triangular Coordinates and Alternating Matrix Submodule -/

section StrictUpperCoordinates

/-- Strictly upper-triangular index pairs `(i, j) : Fin h × Fin h` with `i < j`. -/
abbrev StrictUpperIdx (h : ℕ) : Type :=
  {p : Fin h × Fin h // p.1 < p.2}

/-- The cardinality of `Matrix.StrictUpperIdx h` is `h * (h - 1) / 2`. -/
theorem card_strictUpperIdx (h : ℕ) :
    Fintype.card (StrictUpperIdx h) = h * (h - 1) / 2 := by
  rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin, Nat.choose_two_right]

/-- Extracts the strictly upper-triangular entries of a square matrix on a linearly ordered index
type. -/
def strictUpperOfMatrix {n R : Type*} [LinearOrder n] (U : Matrix n n R) :
    {p : n × n // p.1 < p.2} → R := fun e ↦ U e.val.1 e.val.2

/-- Definitional unfolding of `Matrix.strictUpperOfMatrix`. -/
theorem strictUpperOfMatrix_def {n R : Type*} [LinearOrder n] (U : Matrix n n R) :
    strictUpperOfMatrix U = fun e ↦ U e.val.1 e.val.2 := rfl

@[simp, grind =]
theorem strictUpperOfMatrix_apply {n R : Type*} [LinearOrder n] (U : Matrix n n R)
    (e : {p : n × n // p.1 < p.2}) : strictUpperOfMatrix U e = U e.val.1 e.val.2 := rfl

@[simp]
theorem strictUpperOfMatrix_zero {n R : Type*} [LinearOrder n] [Zero R] :
    strictUpperOfMatrix (0 : Matrix n n R) = 0 := rfl

@[simp]
theorem strictUpperOfMatrix_ofStrictUpper {n R : Type*} [LinearOrder n] [AddGroup R]
    (u : {p : n × n // p.1 < p.2} → R) : strictUpperOfMatrix (ofStrictUpper u) = u := by
  ext e; exact ofStrictUpper_apply_of_lt u e

/-- An alternating matrix is recovered from its strictly upper-triangular coordinates via
`Matrix.ofStrictUpper`. -/
theorem ofStrictUpper_strictUpperOfMatrix {n R : Type*} [LinearOrder n] [AddGroup R]
    {U : Matrix n n R} (hU : U.IsAlternating) : ofStrictUpper (strictUpperOfMatrix U) = U :=
  hU.ofStrictUpper_eq

/-- Strict-upper completion commutes with scalar multiplication. -/
@[simp]
theorem ofStrictUpper_smul {n R M : Type*} [LinearOrder n] [Monoid R] [AddGroup M]
    [DistribMulAction R M] (c : R) (u : {p : n × n // p.1 < p.2} → M) :
    ofStrictUpper (c • u) = c • ofStrictUpper u := by
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [ofStrictUpper_apply, hij]
  · simp
  · simp [ofStrictUpper_apply, hji, hji.not_gt]

/-- Entrywise mapping commutes with `Matrix.strictUpperOfMatrix`. -/
theorem strictUpperOfMatrix_map {n R S : Type*} [LinearOrder n] (f : R → S) (U : Matrix n n R) :
    strictUpperOfMatrix (U.map f) = f ∘ strictUpperOfMatrix U := rfl

/-- The `R`-submodule of alternating `n × n` matrices (`Uᵀ = -U` and `∀ i, U i i = 0`) over an
arbitrary commutative ring `R`. -/
def alternatingSubmodule (n R : Type*) [CommRing R] : Submodule R (Matrix n n R) where
  carrier := {U : Matrix n n R | U.IsAlternating}
  add_mem' hU hV := hU.add hV
  zero_mem' := isAlternating_zero
  smul_mem' c _ hU := hU.smul c

/-- Definitional unfolding of `Matrix.alternatingSubmodule`. -/
theorem alternatingSubmodule_def (n R : Type*) [CommRing R] :
    (alternatingSubmodule n R : Set (Matrix n n R)) = {U : Matrix n n R | U.IsAlternating} := rfl

@[simp, grind =]
theorem mem_alternatingSubmodule_iff {n R : Type*} [CommRing R] {U : Matrix n n R} :
    U ∈ alternatingSubmodule n R ↔ U.IsAlternating := Iff.rfl

/-- Characteristic-free `R`-linear equivalence identifying strictly upper-triangular coordinate
functions `{p : n × n // p.1 < p.2} → R` with `Matrix.alternatingSubmodule n R`. -/
def strictUpperLinearEquivAlternating (n R : Type*) [LinearOrder n] [CommRing R] :
    ({p : n × n // p.1 < p.2} → R) ≃ₗ[R] alternatingSubmodule n R where
  toFun u := ⟨ofStrictUpper u, isAlternating_ofStrictUpper u⟩
  map_add' u v := Subtype.ext (ofStrictUpper_add u v)
  map_smul' c u := Subtype.ext (ofStrictUpper_smul c u)
  invFun U := strictUpperOfMatrix U.val
  left_inv u := strictUpperOfMatrix_ofStrictUpper u
  right_inv U := Subtype.ext (ofStrictUpper_strictUpperOfMatrix U.property)

@[simp, grind =]
theorem strictUpperLinearEquivAlternating_apply {n R : Type*} [LinearOrder n] [CommRing R]
    (u : {p : n × n // p.1 < p.2} → R) :
    (strictUpperLinearEquivAlternating n R u : Matrix n n R) = ofStrictUpper u := rfl

@[simp, grind =]
theorem strictUpperLinearEquivAlternating_symm_apply {n R : Type*} [LinearOrder n] [CommRing R]
    (U : alternatingSubmodule n R) :
    (strictUpperLinearEquivAlternating n R).symm U = strictUpperOfMatrix U.val := rfl

/-- Over any field `K` (of arbitrary characteristic), the space of alternating `h × h` matrices has
dimension `h * (h - 1) / 2`. -/
theorem finrank_alternatingSubmodule (h : ℕ) (K : Type*) [Field K] :
    Module.finrank K (alternatingSubmodule (Fin h) K) = h * (h - 1) / 2 := by
  rw [← (strictUpperLinearEquivAlternating (Fin h) K).finrank_eq, Module.finrank_pi,
    card_strictUpperIdx]

end StrictUpperCoordinates

/-! ### 3. Principal Sub-Pfaffians -/

section PrincipalSubPfaffian

variable {h : ℕ} {R : Type*} [CommRing R]

/-- The **principal sub-Pfaffian** of an `h × h` matrix `U` on an even-cardinality index subset
`S : EvenFinset h`, defined as the characteristic-free Pfaffian of the principal submatrix indexed
by `S.orderEmb`. -/
noncomputable def principalSubPfaffian (U : Matrix (Fin h) (Fin h) R) (S : EvenFinset h) : R :=
  (U.submatrix S.orderEmb S.orderEmb).pfaffian

/-- Definitional unfolding of `Matrix.principalSubPfaffian`. -/
theorem principalSubPfaffian_def (U : Matrix (Fin h) (Fin h) R) (S : EvenFinset h) :
    principalSubPfaffian U S = (U.submatrix S.orderEmb S.orderEmb).pfaffian := rfl

private theorem pfaffian_submatrix_orderEmbOfFin_eq {m₁ m₂ : ℕ} (U : Matrix (Fin h) (Fin h) R)
    (s : Finset (Fin h)) (h₁ : s.card = 2 * m₁) (h₂ : s.card = 2 * m₂) :
    (U.submatrix (s.orderEmbOfFin h₁) (s.orderEmbOfFin h₁)).pfaffian =
      (U.submatrix (s.orderEmbOfFin h₂) (s.orderEmbOfFin h₂)).pfaffian := by
  have hm : m₁ = m₂ := by omega
  subst hm; rfl

/-- Computing `Matrix.principalSubPfaffian U S` from any strictly increasing enumeration
`f : Fin (2 * m) → Fin h` onto `S.1`. -/
theorem principalSubPfaffian_eq_of_strictMono {m : ℕ} (U : Matrix (Fin h) (Fin h) R)
    (S : EvenFinset h) {f : Fin (2 * m) → Fin h}
    (hf : StrictMono f) (hrange : ∀ k, f k ∈ S.val) (hcard : S.val.card = 2 * m) :
    principalSubPfaffian U S = (U.submatrix f f).pfaffian := by
  rw [principalSubPfaffian_def, EvenFinset.orderEmb_def,
    pfaffian_submatrix_orderEmbOfFin_eq U S.val _ hcard,
    Finset.orderEmbOfFin_unique hcard hrange hf]

/-- The principal sub-Pfaffian on the empty subset is `1`. -/
@[simp, grind =]
theorem principalSubPfaffian_empty (U : Matrix (Fin h) (Fin h) R) :
    principalSubPfaffian U EvenFinset.empty = 1 := by
  rw [principalSubPfaffian_eq_of_strictMono U EvenFinset.empty (m := 0) (f := Fin.elim0)
    (fun a _ _ ↦ Fin.elim0 a) (fun a ↦ Fin.elim0 a) rfl]
  exact pfaffian_zero_dim _

/-- The principal sub-Pfaffian on a two-element subset `{i, j}` (`i < j`) is `U i j`. -/
@[simp, grind =]
theorem principalSubPfaffian_pair (U : Matrix (Fin h) (Fin h) R) {i j : Fin h} (hij : i < j) :
    principalSubPfaffian U (EvenFinset.pair hij) = U i j := by
  have hcard : (EvenFinset.pair hij).val.card = 2 * 1 := by
    rw [EvenFinset.val_pair, Finset.card_pair hij.ne]
  rw [principalSubPfaffian_eq_of_strictMono U (EvenFinset.pair hij) (f := ![i, j])
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
    (fun k ↦ by fin_cases k <;> simp) hcard, pfaffian_fin_two]
  rfl

/-- The principal sub-Pfaffian on a four-element subset `{a, b, c, d}` (`a < b < c < d`) is
`U a b * U c d - U a c * U b d + U a d * U b c`. -/
theorem principalSubPfaffian_quad (U : Matrix (Fin h) (Fin h) R) {a b c d : Fin h}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    principalSubPfaffian U (EvenFinset.quad hab hbc hcd) =
      U a b * U c d - U a c * U b d + U a d * U b c := by
  have hcard : (EvenFinset.quad hab hbc hcd).val.card = 2 * 2 := by
    rw [EvenFinset.val_quad, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hcd.ne]
    · simp [hbc.ne, (hbc.trans hcd).ne]
    · simp [hab.ne, (hab.trans hbc).ne, ((hab.trans hbc).trans hcd).ne]
  rw [principalSubPfaffian_eq_of_strictMono U (EvenFinset.quad hab hbc hcd) (f := ![a, b, c, d])
    (fun x y hxy ↦ by
      have hac := hab.trans hbc; have had := hac.trans hcd; have hbd := hbc.trans hcd
      fin_cases x <;> fin_cases y <;> simp_all)
    (fun k ↦ by fin_cases k <;> simp) hcard, pfaffian_fin_four]
  rfl

/-- Principal sub-Pfaffians of the zero matrix evaluate to `1` on `EvenFinset.empty` and `0` on
every nonempty even subset. -/
@[simp, grind =]
theorem principalSubPfaffian_zero (S : EvenFinset h) :
    principalSubPfaffian (0 : Matrix (Fin h) (Fin h) R) S =
      if S = EvenFinset.empty then 1 else 0 := by
  by_cases hS : S = EvenFinset.empty
  · subst hS; simp
  · rw [ite_eq_right hS, principalSubPfaffian_def]
    have hpos : 0 < S.val.card := Finset.card_pos.mpr
      (Finset.ne_empty_iff_nonempty.mp fun hemp ↦ hS (Subtype.ext hemp))
    obtain ⟨k, hk⟩ := S.property
    have hcard : S.val.card = 2 * ((k - 1) + 1) := by omega
    rw [EvenFinset.orderEmb_def,
      pfaffian_submatrix_orderEmbOfFin_eq (0 : Matrix (Fin h) (Fin h) R) S.val _ hcard]
    exact pfaffian_zero_succ (k - 1)

/-- `Matrix.principalSubPfaffian U S` depends only on the strictly upper-triangular entries of `U`,
so it agrees with `principalSubPfaffian (ofStrictUpper (strictUpperOfMatrix U)) S`. -/
theorem principalSubPfaffian_ofStrictUpper_strictUpperOfMatrix
    (U : Matrix (Fin h) (Fin h) R) (S : EvenFinset h) :
    principalSubPfaffian (ofStrictUpper (strictUpperOfMatrix U)) S = principalSubPfaffian U S := by
  rw [principalSubPfaffian_def, principalSubPfaffian_def, pfaffian_def, pfaffian_def]
  refine LinearMap.IsAlt.pfaffian_congr _ _ ?_ _
  apply LinearMap.BilinForm.toMatrix'.injective
  ext a b
  simp only [LinearMap.BilinForm.toMatrix'_apply, upperAltBilinForm_single_single, submatrix_apply]
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp only [hab, ↓reduceIte]
    exact ofStrictUpper_apply_of_lt _ ⟨(S.orderEmb a, S.orderEmb b), S.orderEmb.lt_iff_lt.mpr hab⟩
  · simp
  · simp only [hba.not_gt, ↓reduceIte, hba]
    exact congrArg Neg.neg
      (ofStrictUpper_apply_of_lt _ ⟨(S.orderEmb b, S.orderEmb a), S.orderEmb.lt_iff_lt.mpr hba⟩)

/-- Restricting an `(s + 1) × (s + 1)` matrix along `Fin.castSucc` computes the same principal
sub-Pfaffians as `EvenFinset.mapCastSucc`. -/
theorem principalSubPfaffian_submatrix_castSucc {s : ℕ}
    (U : Matrix (Fin (s + 1)) (Fin (s + 1)) R) (S : EvenFinset s) :
    (U.submatrix Fin.castSucc Fin.castSucc).principalSubPfaffian S =
      U.principalSubPfaffian S.mapCastSucc := by
  symm
  have hcard : S.mapCastSucc.val.card = 2 * (S.val.card / 2) := by
    rw [EvenFinset.val_mapCastSucc, Finset.card_map]
    exact (Nat.mul_div_cancel' (even_iff_two_dvd.mp S.property)).symm
  rw [principalSubPfaffian_eq_of_strictMono U S.mapCastSucc
    (Fin.strictMono_castSucc.comp S.orderEmb.strictMono)
    (fun k ↦ Finset.mem_map.mpr ⟨S.orderEmb k, S.orderEmb_mem k, rfl⟩) hcard,
    principalSubPfaffian_def]
  rfl

/-- If an alternating `2(m + 1) × 2(m + 1)` matrix has a zero row, then its Pfaffian vanishes. -/
theorem pfaffian_eq_zero_of_row_zero {m : ℕ}
    {A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R}
    (hA : A.IsAlternating) (p : Fin (2 * (m + 1))) (hp : ∀ j, A p j = 0) :
    A.pfaffian = 0 := by
  let σ : Equiv.Perm (Fin (2 * (m + 1))) := p.cycleRange.symm
  have hperm := pfaffian_submatrix_perm_of_isAlt hA.transpose_eq_neg hA.diag_eq_zero σ
  have hzero : (A.submatrix σ σ).pfaffian = 0 := by
    rw [pfaffian_succ]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [submatrix_apply, Fin.cycleRange_symm_zero, hp, mul_zero, zero_mul]
  rw [hzero] at hperm
  have hunit : ((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R) = 1 := by
    have hz : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [← Int.cast_mul, hz, Int.cast_one]
  calc A.pfaffian
      = (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign σ : ℤ) : R)) * A.pfaffian := by
          rw [hunit, one_mul]
    _ = ((Equiv.Perm.sign σ : ℤ) : R) * (((Equiv.Perm.sign σ : ℤ) : R) * A.pfaffian) :=
          mul_assoc _ _ _
    _ = 0 := by rw [← hperm, mul_zero]

end PrincipalSubPfaffian

end Matrix

namespace RingHom

/-- **Base-change naturality of principal sub-Pfaffians**: every ring homomorphism commutes with
`Matrix.principalSubPfaffian`. -/
theorem map_principalSubPfaffian {h : ℕ} {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (U : Matrix (Fin h) (Fin h) R) (T : Matrix.EvenFinset h) :
    φ (U.principalSubPfaffian T) = (U.map φ).principalSubPfaffian T := by
  rw [Matrix.principalSubPfaffian_def, Matrix.principalSubPfaffian_def, φ.map_pfaffian]; rfl

end RingHom

/-! ### 4. Generic Skew-Symmetric Polynomial Matrix and Exact Partial Derivatives -/

namespace Matrix

section GenericPrincipalSubPfaffian

/-- The universal alternating `h × h` matrix over `MvPolynomial (StrictUpperIdx h) R`, with
strictly upper-triangular entries `MvPolynomial.X e`. -/
noncomputable def genericSkewMatrix (R : Type*) [CommRing R] (h : ℕ) :
    Matrix (Fin h) (Fin h) (MvPolynomial (StrictUpperIdx h) R) :=
  ofStrictUpper MvPolynomial.X

/-- Definitional unfolding of `Matrix.genericSkewMatrix`. -/
theorem genericSkewMatrix_def (R : Type*) [CommRing R] (h : ℕ) :
    genericSkewMatrix R h = ofStrictUpper MvPolynomial.X := rfl

/-- `Matrix.genericSkewMatrix R h` is alternating. -/
theorem isAlternating_genericSkewMatrix (R : Type*) [CommRing R] (h : ℕ) :
    (genericSkewMatrix R h).IsAlternating := isAlternating_ofStrictUpper MvPolynomial.X

@[simp, grind =]
theorem genericSkewMatrix_apply_of_lt {R : Type*} [CommRing R] {h : ℕ} {i j : Fin h}
    (hij : i < j) : genericSkewMatrix R h i j = MvPolynomial.X ⟨(i, j), hij⟩ :=
  ofStrictUpper_apply_of_lt MvPolynomial.X ⟨(i, j), hij⟩

@[simp, grind =]
theorem genericSkewMatrix_apply_of_gt {R : Type*} [CommRing R] {h : ℕ} {i j : Fin h}
    (hji : j < i) : genericSkewMatrix R h i j = -MvPolynomial.X ⟨(j, i), hji⟩ :=
  ofStrictUpper_apply_of_gt MvPolynomial.X ⟨(j, i), hji⟩

@[simp, grind =]
theorem genericSkewMatrix_apply_diag {R : Type*} [CommRing R] {h : ℕ} (i : Fin h) :
    genericSkewMatrix R h i i = 0 := ofStrictUpper_apply_diag MvPolynomial.X i

/-- The generic principal sub-Pfaffian polynomial in `MvPolynomial (StrictUpperIdx h) R` indexed
by `S : EvenFinset h`. -/
noncomputable def genericPrincipalSubPfaffian (R : Type*) [CommRing R] (h : ℕ) (S : EvenFinset h) :
    MvPolynomial (StrictUpperIdx h) R :=
  principalSubPfaffian (genericSkewMatrix R h) S

/-- Definitional unfolding of `Matrix.genericPrincipalSubPfaffian`. -/
theorem genericPrincipalSubPfaffian_def (R : Type*) [CommRing R] (h : ℕ) (S : EvenFinset h) :
    genericPrincipalSubPfaffian R h S = principalSubPfaffian (genericSkewMatrix R h) S := rfl

@[simp, grind =]
theorem genericPrincipalSubPfaffian_empty (R : Type*) [CommRing R] (h : ℕ) :
    genericPrincipalSubPfaffian R h EvenFinset.empty = 1 := principalSubPfaffian_empty _

@[simp, grind =]
theorem genericPrincipalSubPfaffian_pair (R : Type*) [CommRing R] {h : ℕ}
    {i j : Fin h} (hij : i < j) :
    genericPrincipalSubPfaffian R h (EvenFinset.pair hij) = MvPolynomial.X ⟨(i, j), hij⟩ := by
  rw [genericPrincipalSubPfaffian_def, principalSubPfaffian_pair, genericSkewMatrix_apply_of_lt]

/-- Explicit four-index polynomial formula for `Matrix.genericPrincipalSubPfaffian`. -/
theorem genericPrincipalSubPfaffian_quad (R : Type*) [CommRing R] {h : ℕ}
    {a b c d : Fin h} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    genericPrincipalSubPfaffian R h (EvenFinset.quad hab hbc hcd) =
      MvPolynomial.X ⟨(a, b), hab⟩ * MvPolynomial.X ⟨(c, d), hcd⟩ -
        MvPolynomial.X ⟨(a, c), hab.trans hbc⟩ * MvPolynomial.X ⟨(b, d), hbc.trans hcd⟩ +
        MvPolynomial.X ⟨(a, d), (hab.trans hbc).trans hcd⟩ * MvPolynomial.X ⟨(b, c), hbc⟩ := by
  rw [genericPrincipalSubPfaffian_def, principalSubPfaffian_quad,
    genericSkewMatrix_apply_of_lt hab, genericSkewMatrix_apply_of_lt hcd,
    genericSkewMatrix_apply_of_lt (hab.trans hbc), genericSkewMatrix_apply_of_lt (hbc.trans hcd),
    genericSkewMatrix_apply_of_lt ((hab.trans hbc).trans hcd), genericSkewMatrix_apply_of_lt hbc]

/-- Specializing `genericPrincipalSubPfaffian R h S` at `u : StrictUpperIdx h → R` yields the
principal sub-Pfaffian of `ofStrictUpper u`. -/
theorem eval_genericPrincipalSubPfaffian {R : Type*} [CommRing R] {h : ℕ}
    (u : StrictUpperIdx h → R) (S : EvenFinset h) :
    MvPolynomial.eval u (genericPrincipalSubPfaffian R h S) =
      principalSubPfaffian (ofStrictUpper u) S := by
  rw [genericPrincipalSubPfaffian_def, (MvPolynomial.eval u).map_principalSubPfaffian]
  congr 1; ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [ofStrictUpper_apply, hij]
  · simp
  · simp [ofStrictUpper_apply, hji, hji.not_gt]

/-- Specializing `genericPrincipalSubPfaffian R h S` at `strictUpperOfMatrix U` recovers
`principalSubPfaffian U S` for every matrix `U : Matrix (Fin h) (Fin h) R`. -/
theorem eval_genericPrincipalSubPfaffian_strictUpperOfMatrix {R : Type*} [CommRing R] {h : ℕ}
    (U : Matrix (Fin h) (Fin h) R) (S : EvenFinset h) :
    MvPolynomial.eval (strictUpperOfMatrix U) (genericPrincipalSubPfaffian R h S) =
      principalSubPfaffian U S := by
  rw [eval_genericPrincipalSubPfaffian, principalSubPfaffian_ofStrictUpper_strictUpperOfMatrix]

/-- Base change along `φ : R →+* S` maps `genericPrincipalSubPfaffian R h T` to
`genericPrincipalSubPfaffian S h T`. -/
theorem map_genericPrincipalSubPfaffian {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (h : ℕ) (T : EvenFinset h) :
    MvPolynomial.map φ (genericPrincipalSubPfaffian R h T) =
      genericPrincipalSubPfaffian S h T := by
  rw [genericPrincipalSubPfaffian_def, genericPrincipalSubPfaffian_def,
    (MvPolynomial.map φ).map_principalSubPfaffian]
  congr 1; ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · simp
  · simp [hji]

private theorem pderiv_neg_one_pow {R : Type*} [CommRing R] {h : ℕ}
    (e : StrictUpperIdx h) (k : ℕ) :
    MvPolynomial.pderiv e ((-1 : MvPolynomial (StrictUpperIdx h) R) ^ k) = 0 := by
  have hC : (-1 : MvPolynomial (StrictUpperIdx h) R) ^ k = MvPolynomial.C ((-1 : R) ^ k) := by simp
  rw [hC, MvPolynomial.pderiv_C]

private theorem pderiv_genericSkewMatrix_eq_zero_of_ne {R : Type*} [CommRing R] {h : ℕ}
    (e : StrictUpperIdx h) (a b : Fin h) (hne : (a, b) ≠ e.val ∧ (b, a) ≠ e.val) :
    MvPolynomial.pderiv e (genericSkewMatrix R h a b) = 0 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [genericSkewMatrix_apply_of_lt hab]
    exact MvPolynomial.pderiv_X_of_ne (fun heq ↦ hne.1 (congrArg Subtype.val heq))
  · rw [genericSkewMatrix_apply_diag, map_zero]
  · rw [genericSkewMatrix_apply_of_gt hba, map_neg,
      MvPolynomial.pderiv_X_of_ne (fun heq ↦ hne.2 (congrArg Subtype.val heq)), neg_zero]

private theorem pderiv_pfaffian_submatrix_genericSkew_eq_zero {R : Type*} [CommRing R] {h : ℕ} :
    ∀ {m : ℕ} (e : StrictUpperIdx h) (f : Fin (2 * m) → Fin h),
      (e.val.1 ∉ Set.range f ∨ e.val.2 ∉ Set.range f) →
      MvPolynomial.pderiv e (((genericSkewMatrix R h).submatrix f f).pfaffian) = 0
  | 0, _, _, _ => by simp [pfaffian_zero_dim]
  | m + 1, e, f, hnot => by
    rw [pfaffian_succ, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hentry : MvPolynomial.pderiv e (genericSkewMatrix R h (f 0) (f k.succ)) = 0 := by
      refine pderiv_genericSkewMatrix_eq_zero_of_ne e (f 0) (f k.succ) ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · rcases hnot with h1 | h2
        · exact h1 ⟨0, congrArg Prod.fst heq⟩
        · exact h2 ⟨k.succ, congrArg Prod.snd heq⟩
      · rcases hnot with h1 | h2
        · exact h1 ⟨k.succ, congrArg Prod.fst heq⟩
        · exact h2 ⟨0, congrArg Prod.snd heq⟩
    have hsub : MvPolynomial.pderiv e
        ((((genericSkewMatrix R h).submatrix f f).submatrix
          (Fin.succ ∘ k.succAbove) (Fin.succ ∘ k.succAbove)).pfaffian) = 0 := by
      refine pderiv_pfaffian_submatrix_genericSkew_eq_zero e (f ∘ Fin.succ ∘ k.succAbove) ?_
      rcases hnot with h1 | h2
      · exact Or.inl fun ⟨r, hr⟩ ↦ h1 ⟨(k.succAbove r).succ, hr⟩
      · exact Or.inr fun ⟨r, hr⟩ ↦ h2 ⟨(k.succAbove r).succ, hr⟩
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, submatrix_apply, pderiv_neg_one_pow,
      hentry, hsub]
    simp

/-- If `i ∉ S.1` or `j ∉ S.1`, then the partial derivative of `genericPrincipalSubPfaffian R h S`
with respect to `⟨(i, j), hij⟩` vanishes identically. -/
theorem pderiv_genericPrincipalSubPfaffian_of_notMem {R : Type*} [CommRing R] {h : ℕ}
    (S : EvenFinset h) (e : StrictUpperIdx h) (hnot : e.val.1 ∉ S.val ∨ e.val.2 ∉ S.val) :
    MvPolynomial.pderiv e (genericPrincipalSubPfaffian R h S) = 0 := by
  rw [genericPrincipalSubPfaffian_def, principalSubPfaffian_def]
  exact pderiv_pfaffian_submatrix_genericSkew_eq_zero e S.orderEmb
    (by rwa [EvenFinset.range_orderEmb])

private theorem card_filter_lt_orderEmbOfFin {h k : ℕ} (s : Finset (Fin h)) (hcard : s.card = k)
    (p : Fin k) : (s.filter (· < s.orderEmbOfFin hcard p)).card = (p : ℕ) := by
  let emb := s.orderEmbOfFin hcard
  have hbij : (Finset.Iio p).card = (s.filter (· < emb p)).card := by
    refine Finset.card_bij (fun r _ ↦ emb r)
      (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem s hcard r,
        emb.lt_iff_lt.mpr (Finset.mem_Iio.mp hr)⟩)
      (fun _ _ _ _ heq ↦ emb.injective heq) (fun x hx ↦ ?_)
    have hx' := Finset.mem_filter.mp hx
    have hmem : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hx'.1
    obtain ⟨r, rfl⟩ := hmem
    exact ⟨r, Finset.mem_Iio.mpr (emb.lt_iff_lt.mp hx'.2), rfl⟩
  rw [← hbij, Fin.card_Iio]

/-- **Exact closed-form partial derivative of a generic principal sub-Pfaffian.** For any
`S : EvenFinset h` and `i < j` with `i, j ∈ S.1`, differentiating `genericPrincipalSubPfaffian`
with respect to `X_{i, j}` gives the signed generic principal sub-Pfaffian on `S \ {i, j}` with
sign `(-1) ^ (|{x ∈ S | x < j}| - |{x ∈ S | x < i}| - 1)`. -/
theorem pderiv_genericPrincipalSubPfaffian_of_mem {R : Type*} [CommRing R] {h : ℕ}
    (S : EvenFinset h) {i j : Fin h} (hij : i < j) (hi : i ∈ S.val) (hj : j ∈ S.val) :
    MvPolynomial.pderiv (⟨(i, j), hij⟩ : StrictUpperIdx h)
        (genericPrincipalSubPfaffian R h S) =
      (-1 : MvPolynomial (StrictUpperIdx h) R) ^
          ((S.val.filter (· < j)).card - (S.val.filter (· < i)).card - 1) *
        genericPrincipalSubPfaffian R h (S.erasePair hi hj hij.ne) := by
  have h2le : 2 ≤ S.val.card :=
    (Finset.card_pair hij.ne).symm.trans_le (Finset.card_le_card
      (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩))
  obtain ⟨m, hm⟩ : ∃ m, S.val.card = 2 * (m + 1) := by
    obtain ⟨k, hk⟩ := S.property; exact ⟨k - 1, by omega⟩
  let emb : Fin (2 * (m + 1)) ↪o Fin h := S.val.orderEmbOfFin hm
  have hS_pf : genericPrincipalSubPfaffian R h S =
      ((genericSkewMatrix R h).submatrix emb emb).pfaffian :=
    principalSubPfaffian_eq_of_strictMono _ S emb.strictMono
      (fun k ↦ Finset.orderEmbOfFin_mem S.val hm k) hm
  obtain ⟨p, hp⟩ : ∃ p : Fin (2 * (m + 1)), emb p = i := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hi
  obtain ⟨q, hq⟩ : ∃ q : Fin (2 * (m + 1)), emb q = j := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hj
  have hpq : p < q := emb.lt_iff_lt.mp (by rw [hp, hq]; exact hij)
  have hfp : (S.val.filter (· < i)).card = (p : ℕ) := hp ▸ card_filter_lt_orderEmbOfFin S.val hm p
  have hfq : (S.val.filter (· < j)).card = (q : ℕ) := hq ▸ card_filter_lt_orderEmbOfFin S.val hm q
  let A := (genericSkewMatrix R h).submatrix emb emb
  have hA : A.IsAlternating := (isAlternating_genericSkewMatrix R h).submatrix emb
  let σ : Equiv.Perm (Fin (2 * (m + 1))) := p.cycleRange.symm
  have hperm := pfaffian_submatrix_perm_of_isAlt hA.transpose_eq_neg hA.diag_eq_zero σ
  have hsign_σ : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (StrictUpperIdx h) R) =
      (-1 : MvPolynomial (StrictUpperIdx h) R) ^ (p : ℕ) := by
    rw [show Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (p : ℕ) by
      rw [Equiv.Perm.sign_symm, Fin.sign_cycleRange]]
    simp
  have hA_eq : A.pfaffian =
      (-1 : MvPolynomial (StrictUpperIdx h) R) ^ (p : ℕ) * (A.submatrix σ σ).pfaffian := by
    rw [hperm, hsign_σ, ← mul_assoc, ← pow_add, show (p : ℕ) + (p : ℕ) = 2 * (p : ℕ) by omega,
      pow_mul, neg_one_sq, one_pow, one_mul]
  let e : StrictUpperIdx h := ⟨(i, j), hij⟩
  rw [hS_pf, show ((genericSkewMatrix R h).submatrix emb emb).pfaffian = A.pfaffian from rfl,
    hA_eq, MvPolynomial.pderiv_mul, pderiv_neg_one_pow, zero_mul, zero_add, pfaffian_succ, map_sum]
  let k₀ : Fin (2 * m + 1) :=
    ⟨(q : ℕ) - 1, by have := q.isLt; have : (p : ℕ) < (q : ℕ) := hpq; omega⟩
  have hk₀_succAbove : p.succAbove k₀ = q := by
    have hle : p ≤ k₀.castSucc := by
      rw [Fin.le_def, Fin.val_castSucc]; change (p : ℕ) ≤ (q : ℕ) - 1
      have : (p : ℕ) < (q : ℕ) := hpq; omega
    rw [Fin.succAbove_of_le_castSucc p k₀ hle]
    ext; change (q : ℕ) - 1 + 1 = (q : ℕ); have : (p : ℕ) < (q : ℕ) := hpq; omega
  rw [Finset.sum_eq_single k₀]
  · have h0k₀ : (A.submatrix σ σ) 0 k₀.succ = MvPolynomial.X e := by
      rw [submatrix_apply, Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ, hk₀_succAbove]
      change genericSkewMatrix R h (emb p) (emb q) = MvPolynomial.X e
      rw [hp, hq, genericSkewMatrix_apply_of_lt hij]
    have hminor_eq :
        ((A.submatrix σ σ).submatrix (Fin.succ ∘ k₀.succAbove)
          (Fin.succ ∘ k₀.succAbove)).pfaffian =
          genericPrincipalSubPfaffian R h (S.erasePair hi hj hij.ne) := by
      symm
      let g : Fin (2 * m) → Fin h := emb ∘ p.succAbove ∘ k₀.succAbove
      have hg_mono : StrictMono g :=
        emb.strictMono.comp ((Fin.strictMono_succAbove p).comp (Fin.strictMono_succAbove k₀))
      have hg_mem : ∀ r : Fin (2 * m), g r ∈ (S.erasePair hi hj hij.ne).val := fun r ↦ by
        rw [EvenFinset.val_erasePair, Finset.mem_erase, Finset.mem_erase]
        refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, Finset.orderEmbOfFin_mem S.val hm _⟩
        · have : p.succAbove (k₀.succAbove r) = q := emb.injective (heq.trans hq.symm)
          rw [← hk₀_succAbove] at this
          exact Fin.succAbove_ne k₀ r (Fin.succAbove_right_injective this)
        · exact Fin.succAbove_ne p (k₀.succAbove r) (emb.injective (heq.trans hp.symm))
      rw [genericPrincipalSubPfaffian_def, principalSubPfaffian_eq_of_strictMono _ _ hg_mono hg_mem
        (by rw [S.card_erasePair hi hj hij.ne, hm]; omega)]
      congr 1; ext a b; simp [A, g, σ, Fin.cycleRange_symm_succ]
    have hminor_deriv : MvPolynomial.pderiv e
        (((A.submatrix σ σ).submatrix (Fin.succ ∘ k₀.succAbove)
          (Fin.succ ∘ k₀.succAbove)).pfaffian) = 0 := by
      rw [hminor_eq]; exact pderiv_genericPrincipalSubPfaffian_of_notMem _ e (Or.inl (by simp [e]))
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, pderiv_neg_one_pow, h0k₀,
      MvPolynomial.pderiv_X_self, hminor_deriv, hminor_eq]
    simp only [zero_mul, mul_one, zero_add, mul_zero, add_zero, ← mul_assoc, ← pow_add]
    congr 1; rw [hfp, hfq]
    have hqp : (p : ℕ) < (q : ℕ) := hpq
    have hexp : (p : ℕ) + (k₀ : ℕ) = 2 * (p : ℕ) + ((q : ℕ) - (p : ℕ) - 1) := by
      change (p : ℕ) + ((q : ℕ) - 1) = _; omega
    rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  · intro k _ hk
    have hentry_k : MvPolynomial.pderiv e ((A.submatrix σ σ) 0 k.succ) = 0 := by
      rw [submatrix_apply, Fin.cycleRange_symm_zero, Fin.cycleRange_symm_succ]
      change MvPolynomial.pderiv e (genericSkewMatrix R h (emb p) (emb (p.succAbove k))) = 0
      rw [hp]
      refine pderiv_genericSkewMatrix_eq_zero_of_ne e i (emb (p.succAbove k))
        ⟨fun heq ↦ hk (Fin.succAbove_right_injective
            (by rw [hk₀_succAbove]; exact emb.injective ((congrArg Prod.snd heq).trans hq.symm))),
         fun heq ↦ hij.ne (congrArg Prod.snd heq)⟩
    have hminor_k : MvPolynomial.pderiv e
        (((A.submatrix σ σ).submatrix (Fin.succ ∘ k.succAbove)
          (Fin.succ ∘ k.succAbove)).pfaffian) = 0 := by
      have hsub_eq :
          (A.submatrix σ σ).submatrix (Fin.succ ∘ k.succAbove) (Fin.succ ∘ k.succAbove) =
            (genericSkewMatrix R h).submatrix (emb ∘ p.succAbove ∘ k.succAbove)
              (emb ∘ p.succAbove ∘ k.succAbove) := by
        ext a b; simp [A, σ, Fin.cycleRange_symm_succ]
      rw [hsub_eq]
      refine pderiv_pfaffian_submatrix_genericSkew_eq_zero e _ (Or.inl fun ⟨r, hr⟩ ↦ ?_)
      exact Fin.succAbove_ne p (k.succAbove r) (emb.injective (hr.trans hp.symm))
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, pderiv_neg_one_pow, hentry_k, hminor_k]
    simp
  · intro hmem; exact (hmem (Finset.mem_univ k₀)).elim

/-- Evaluating the partial derivative of `genericPrincipalSubPfaffian R h S` with respect to
`⟨(i, j), hij⟩` (`i, j ∈ S.1`) at `strictUpperOfMatrix U` gives the signed principal sub-Pfaffian
of `U` on `S \ {i, j}`. -/
theorem eval_pderiv_genericPrincipalSubPfaffian_of_mem {R : Type*} [CommRing R] {h : ℕ}
    (U : Matrix (Fin h) (Fin h) R) (S : EvenFinset h)
    {i j : Fin h} (hij : i < j) (hi : i ∈ S.val) (hj : j ∈ S.val) :
    MvPolynomial.eval (strictUpperOfMatrix U)
        (MvPolynomial.pderiv (⟨(i, j), hij⟩ : StrictUpperIdx h)
          (genericPrincipalSubPfaffian R h S)) =
      (-1 : R) ^ ((S.val.filter (· < j)).card - (S.val.filter (· < i)).card - 1) *
        principalSubPfaffian U (S.erasePair hi hj hij.ne) := by
  rw [pderiv_genericPrincipalSubPfaffian_of_mem S hij hi hj, map_mul, map_pow, map_neg, map_one,
    eval_genericPrincipalSubPfaffian_strictUpperOfMatrix]

/-- Every partial derivative of `genericPrincipalSubPfaffian R h EvenFinset.empty` vanishes. -/
theorem pderiv_genericPrincipalSubPfaffian_empty {R : Type*} [CommRing R] {h : ℕ}
    (e : StrictUpperIdx h) :
    MvPolynomial.pderiv e (genericPrincipalSubPfaffian R h EvenFinset.empty) = 0 := by
  rw [genericPrincipalSubPfaffian_empty, MvPolynomial.pderiv_one]

/-- Partial derivative of `genericPrincipalSubPfaffian R h (EvenFinset.pair hij)`: equals `1` if
`e = ⟨(i, j), hij⟩` and `0` otherwise. -/
theorem pderiv_genericPrincipalSubPfaffian_pair {R : Type*} [CommRing R] {h : ℕ}
    (e : StrictUpperIdx h) {i j : Fin h} (hij : i < j) :
    MvPolynomial.pderiv e (genericPrincipalSubPfaffian R h (EvenFinset.pair hij)) =
      if (⟨(i, j), hij⟩ : StrictUpperIdx h) = e then 1 else 0 := by
  rw [genericPrincipalSubPfaffian_pair]
  by_cases he : (⟨(i, j), hij⟩ : StrictUpperIdx h) = e
  · subst he; simp
  · rw [MvPolynomial.pderiv_X_of_ne he, ite_eq_right he]

/-- Explicit partial derivative of a four-index generic principal sub-Pfaffian. -/
theorem pderiv_genericPrincipalSubPfaffian_quad {R : Type*} [CommRing R] {h : ℕ}
    (e : StrictUpperIdx h) {a b c d : Fin h} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    MvPolynomial.pderiv e (genericPrincipalSubPfaffian R h (EvenFinset.quad hab hbc hcd)) =
      (if (⟨(a, b), hab⟩ : StrictUpperIdx h) = e then MvPolynomial.X ⟨(c, d), hcd⟩ else 0) +
      (if (⟨(c, d), hcd⟩ : StrictUpperIdx h) = e then MvPolynomial.X ⟨(a, b), hab⟩ else 0) -
      ((if (⟨(a, c), hab.trans hbc⟩ : StrictUpperIdx h) = e then
          MvPolynomial.X ⟨(b, d), hbc.trans hcd⟩ else 0) +
       (if (⟨(b, d), hbc.trans hcd⟩ : StrictUpperIdx h) = e then
          MvPolynomial.X ⟨(a, c), hab.trans hbc⟩ else 0)) +
      ((if (⟨(a, d), (hab.trans hbc).trans hcd⟩ : StrictUpperIdx h) = e then
          MvPolynomial.X ⟨(b, c), hbc⟩ else 0) +
       (if (⟨(b, c), hbc⟩ : StrictUpperIdx h) = e then
          MvPolynomial.X ⟨(a, d), (hab.trans hbc).trans hcd⟩ else 0)) := by
  rw [genericPrincipalSubPfaffian_quad, map_add, map_sub, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
  have hX (p : StrictUpperIdx h) :
      MvPolynomial.pderiv e (MvPolynomial.X p : MvPolynomial (StrictUpperIdx h) R) =
        if p = e then 1 else 0 := by
    by_cases hpe : p = e
    · subst hpe; simp
    · rw [MvPolynomial.pderiv_X_of_ne hpe, ite_eq_right hpe]
  simp only [hX, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero]

end GenericPrincipalSubPfaffian

/-! ### 5. Block-Diagonal Alternating Matrices and Symplectic Symmetric Dimension -/

section BlockDiagSkew2

/-- The `2m × 2m` weighted block-diagonal alternating matrix with `2 × 2` diagonal blocks
`[[0, w k], [-w k, 0]]` for `k : Fin m`. -/
def blockDiagSkew2 {m : ℕ} {R : Type*} [Zero R] [Neg R] (w : Fin m → R) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.of fun (i j : Fin (2 * m)) ↦
    if (i : ℕ) / 2 = (j : ℕ) / 2 then
      if (i : ℕ) % 2 = 0 ∧ (j : ℕ) % 2 = 1 then w ⟨(i : ℕ) / 2, by omega⟩
      else if (i : ℕ) % 2 = 1 ∧ (j : ℕ) % 2 = 0 then -w ⟨(i : ℕ) / 2, by omega⟩
      else 0
    else 0

/-- Definitional unfolding of `Matrix.blockDiagSkew2`. -/
theorem blockDiagSkew2_def {m : ℕ} {R : Type*} [Zero R] [Neg R] (w : Fin m → R) :
    blockDiagSkew2 w =
      Matrix.of fun (i j : Fin (2 * m)) ↦
        if (i : ℕ) / 2 = (j : ℕ) / 2 then
          if (i : ℕ) % 2 = 0 ∧ (j : ℕ) % 2 = 1 then w ⟨(i : ℕ) / 2, by omega⟩
          else if (i : ℕ) % 2 = 1 ∧ (j : ℕ) % 2 = 0 then -w ⟨(i : ℕ) / 2, by omega⟩
          else 0
        else 0 := rfl

@[simp, grind =]
theorem blockDiagSkew2_apply {m : ℕ} {R : Type*} [Zero R] [Neg R] (w : Fin m → R)
    (i j : Fin (2 * m)) :
    blockDiagSkew2 w i j =
      if (i : ℕ) / 2 = (j : ℕ) / 2 then
        if (i : ℕ) % 2 = 0 ∧ (j : ℕ) % 2 = 1 then w ⟨(i : ℕ) / 2, by omega⟩
        else if (i : ℕ) % 2 = 1 ∧ (j : ℕ) % 2 = 0 then -w ⟨(i : ℕ) / 2, by omega⟩
        else 0
      else 0 := rfl

/-- Every weighted `2 × 2` block-diagonal matrix `Matrix.blockDiagSkew2 w` is alternating. -/
theorem isAlternating_blockDiagSkew2 {m : ℕ} {R : Type*} [AddGroup R] (w : Fin m → R) :
    (blockDiagSkew2 w).IsAlternating := by
  refine isAlternating_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · ext i j
    simp only [transpose_apply, Matrix.neg_apply, blockDiagSkew2_apply]
    by_cases hdiv : (i : ℕ) / 2 = (j : ℕ) / 2
    · have hfin : (⟨(j : ℕ) / 2, by omega⟩ : Fin m) = ⟨(i : ℕ) / 2, by omega⟩ :=
        Fin.ext hdiv.symm
      rw [ite_eq_left hdiv.symm, ite_eq_left hdiv, hfin]
      rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with hi | hi <;>
        rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with hj | hj <;>
        simp [hi, hj]
    · rw [ite_eq_right (Ne.symm hdiv), ite_eq_right hdiv, neg_zero]
  · simp only [blockDiagSkew2_apply, ↓reduceIte]
    split_ifs <;> first | rfl | omega

/-- Setting all block weights equal to `1` in `Matrix.blockDiagSkew2` recovers
`Matrix.symplecticBlockDiag m R`. -/
theorem blockDiagSkew2_ones_eq_symplecticBlockDiag (m : ℕ) (R : Type*) [AddGroupWithOne R] :
    blockDiagSkew2 (fun _ : Fin m ↦ (1 : R)) = symplecticBlockDiag m R := by
  ext i j; simp [blockDiagSkew2_apply, symplecticBlockDiag_apply]

/-- The block-diagonal standard symplectic matrix satisfies `J * J = -1`. -/
theorem symplecticBlockDiag_mul_symplecticBlockDiag (m : ℕ) (R : Type*) [Ring R] :
    symplecticBlockDiag m R * symplecticBlockDiag m R = -1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  let k₀ : Fin (2 * m) := ⟨2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2), by omega⟩
  rw [Finset.sum_eq_single k₀]
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, symplecticBlockDiag_apply]
      have hdiv : (i : ℕ) / 2 = (k₀ : ℕ) / 2 := by change _ = (2 * ((i : ℕ) / 2) + _) / 2; omega
      have hdiv' : (k₀ : ℕ) / 2 = (i : ℕ) / 2 := hdiv.symm
      rw [ite_eq_left hdiv, ite_eq_left hdiv']
      rcases Nat.mod_two_eq_zero_or_one (i : ℕ) with h0 | h1
      · have hk1 : (k₀ : ℕ) % 2 = 1 := by
          change (2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2)) % 2 = 1; omega
        simp [h0, hk1]
      · have hk0 : (k₀ : ℕ) % 2 = 0 := by
          change (2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2)) % 2 = 0; omega
        simp [h1, hk0]
    · rw [ite_eq_right hij, neg_zero]
      have h0 : symplecticBlockDiag m R k₀ j = 0 := by
        by_cases hkj : k₀ = j
        · subst hkj; exact (isAlternating_symplecticBlockDiag m R).diag_eq_zero k₀
        · have hne_div : (k₀ : ℕ) / 2 ≠ (j : ℕ) / 2 := by
            have hij' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
            have hkj' : (k₀ : ℕ) ≠ (j : ℕ) := fun h ↦ hkj (Fin.ext h)
            change (2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2)) / 2 ≠ (j : ℕ) / 2
            change 2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2) ≠ (j : ℕ) at hkj'
            omega
          rw [symplecticBlockDiag_apply, ite_eq_right hne_div]
      rw [h0, mul_zero]
  · intro k _ hk
    have hne : (k : ℕ) ≠ 2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2) := fun h ↦ hk (Fin.ext h)
    have h0 : symplecticBlockDiag m R i k = 0 := by
      rw [symplecticBlockDiag_apply]; split_ifs <;> first | rfl | omega
    rw [h0, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ k₀)).elim

/-- The block-diagonal standard symplectic matrix has unit determinant (`1`). -/
theorem isUnit_det_symplecticBlockDiag (m : ℕ) (R : Type*) [CommRing R] :
    IsUnit (symplecticBlockDiag m R).det := by
  rw [det_symplecticBlockDiag]; exact isUnit_one

/-- **Pfaffian of a weighted `2 × 2` block-diagonal alternating matrix**: equals the product of
the block weights `∏ k : Fin m, w k`. -/
theorem pfaffian_blockDiagSkew2 {m : ℕ} {R : Type*} [CommRing R] (w : Fin m → R) :
    (blockDiagSkew2 w).pfaffian = ∏ k : Fin m, w k := by
  induction m with
  | zero => simp [pfaffian_zero_dim]
  | succ m ih =>
    rw [pfaffian_succ, Fin.prod_univ_succ, Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, pow_zero, one_mul]
      have h01 : blockDiagSkew2 w 0 (0 : Fin (2 * m + 1)).succ = w 0 := by
        simp only [blockDiagSkew2_apply, Fin.val_zero, Fin.val_succ]
        rfl
      have hsub : (blockDiagSkew2 w).submatrix (Fin.succ ∘ (0 : Fin (2 * m + 1)).succAbove)
          (Fin.succ ∘ (0 : Fin (2 * m + 1)).succAbove) = blockDiagSkew2 (w ∘ Fin.succ) := by
        ext a b
        simp only [submatrix_apply, Function.comp_apply, Fin.succAbove_zero, blockDiagSkew2_apply,
          Fin.val_succ]
        have hda : ((a : ℕ) + 1 + 1) / 2 = (a : ℕ) / 2 + 1 := by omega
        have hdb : ((b : ℕ) + 1 + 1) / 2 = (b : ℕ) / 2 + 1 := by omega
        have hma : ((a : ℕ) + 1 + 1) % 2 = (a : ℕ) % 2 := by omega
        have hmb : ((b : ℕ) + 1 + 1) % 2 = (b : ℕ) % 2 := by omega
        simp only [hda, hdb, hma, hmb, Nat.add_right_cancel_iff]
        split_ifs <;> rfl
      rw [h01, hsub, ih]; rfl
    · intro k _ hk0
      have hkpos : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h ↦ hk0 (Fin.ext h)
      have h0k : blockDiagSkew2 w 0 k.succ = 0 := by
        simp only [blockDiagSkew2_apply, Fin.val_zero, Fin.val_succ]
        split_ifs <;> first | rfl | omega
      rw [h0k, mul_zero, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ 0)).elim

private theorem card_filter_pairClosed {m : ℕ} (B : Finset (Fin m)) :
    (Finset.univ.filter fun i : Fin (2 * m) ↦ (⟨(i : ℕ) / 2, by omega⟩ : Fin m) ∈ B).card =
      2 * B.card := by
  have hbij : (B ×ˢ (Finset.univ : Finset (Fin 2))).card =
      (Finset.univ.filter fun i : Fin (2 * m) ↦ (⟨(i : ℕ) / 2, by omega⟩ : Fin m) ∈ B).card := by
    refine Finset.card_bij (fun p _ ↦ (⟨2 * (p.1 : ℕ) + (p.2 : ℕ), by omega⟩ : Fin (2 * m)))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hdiv : (⟨(2 * (p.1 : ℕ) + (p.2 : ℕ)) / 2, by omega⟩ : Fin m) = p.1 :=
          Fin.ext (by dsimp; omega)
        simpa [hdiv] using (Finset.mem_product.mp hp).1⟩)
      (fun p₁ _ p₂ _ heq ↦ by
        have hv : 2 * (p₁.1 : ℕ) + (p₁.2 : ℕ) = 2 * (p₂.1 : ℕ) + (p₂.2 : ℕ) :=
          congrArg Fin.val heq
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (fun i hi ↦ ⟨(⟨(i : ℕ) / 2, by omega⟩, ⟨(i : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩),
        Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.mem_univ _⟩,
        Fin.ext (by dsimp; omega)⟩)
  rw [← hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- The pair-closed even-cardinality subset of `Fin (2 * m)` consisting of both indices
`{2k, 2k + 1}` for every block `k ∈ B`. -/
def pairClosedOfBlockSet {m : ℕ} (B : Finset (Fin m)) : EvenFinset (2 * m) :=
  ⟨Finset.univ.filter fun i : Fin (2 * m) ↦ (⟨(i : ℕ) / 2, by omega⟩ : Fin m) ∈ B,
    by rw [card_filter_pairClosed B]; exact ⟨B.card, by omega⟩⟩

/-- Definitional unfolding of `Matrix.pairClosedOfBlockSet`. -/
theorem pairClosedOfBlockSet_def {m : ℕ} (B : Finset (Fin m)) :
    (pairClosedOfBlockSet B).val =
      Finset.univ.filter fun i : Fin (2 * m) ↦ (⟨(i : ℕ) / 2, by omega⟩ : Fin m) ∈ B := rfl

@[simp, grind =]
theorem mem_pairClosedOfBlockSet_iff {m : ℕ} (B : Finset (Fin m)) (i : Fin (2 * m)) :
    i ∈ (pairClosedOfBlockSet B).val ↔ (⟨(i : ℕ) / 2, by omega⟩ : Fin m) ∈ B := by
  simp [pairClosedOfBlockSet_def]

/-- **Principal sub-Pfaffian of `blockDiagSkew2 w` on a pair-closed subset**: equals the product
of the weights over the selected blocks `∏ k ∈ B, w k`. -/
theorem principalSubPfaffian_blockDiagSkew2_pairClosed {m : ℕ} {R : Type*} [CommRing R]
    (w : Fin m → R) (B : Finset (Fin m)) :
    principalSubPfaffian (blockDiagSkew2 w) (pairClosedOfBlockSet B) = ∏ k ∈ B, w k := by
  let eB : Fin B.card ↪o Fin m := B.orderEmbOfFin rfl
  let f : Fin (2 * B.card) → Fin (2 * m) := fun r ↦
    ⟨2 * (eB ⟨(r : ℕ) / 2, by omega⟩ : ℕ) + (r : ℕ) % 2, by
      have := (eB ⟨(r : ℕ) / 2, by omega⟩).isLt; omega⟩
  have hf_mono : StrictMono f := fun a b hab ↦ by
    change 2 * (eB ⟨(a : ℕ) / 2, _⟩ : ℕ) + (a : ℕ) % 2 <
      2 * (eB ⟨(b : ℕ) / 2, _⟩ : ℕ) + (b : ℕ) % 2
    by_cases hdiv : (a : ℕ) / 2 = (b : ℕ) / 2
    · have hfeq : (⟨(a : ℕ) / 2, by omega⟩ : Fin B.card) = ⟨(b : ℕ) / 2, by omega⟩ := Fin.ext hdiv
      rw [hfeq]; have : (a : ℕ) < (b : ℕ) := hab; omega
    · have hlt : (⟨(a : ℕ) / 2, by omega⟩ : Fin B.card) < ⟨(b : ℕ) / 2, by omega⟩ := by
        rw [Fin.lt_def]; have : (a : ℕ) < (b : ℕ) := hab; dsimp; omega
      have helt : (eB ⟨(a : ℕ) / 2, by omega⟩ : ℕ) < (eB ⟨(b : ℕ) / 2, by omega⟩ : ℕ) :=
        eB.lt_iff_lt.mpr hlt
      omega
  have hf_mem : ∀ r, f r ∈ (pairClosedOfBlockSet B).val := fun r ↦ by
    rw [mem_pairClosedOfBlockSet_iff]
    have hdiv : (⟨(f r : ℕ) / 2, by omega⟩ : Fin m) = eB ⟨(r : ℕ) / 2, by omega⟩ :=
      Fin.ext (by simp [f]; omega)
    rw [hdiv]; exact Finset.orderEmbOfFin_mem B rfl _
  have hsub : (blockDiagSkew2 w).submatrix f f = blockDiagSkew2 (w ∘ eB) := by
    ext a b
    simp only [submatrix_apply, blockDiagSkew2_apply, Function.comp_apply]
    have hfa_div : (f a : ℕ) / 2 = (eB ⟨(a : ℕ) / 2, by omega⟩ : ℕ) := by dsimp [f]; omega
    have hfb_div : (f b : ℕ) / 2 = (eB ⟨(b : ℕ) / 2, by omega⟩ : ℕ) := by dsimp [f]; omega
    have hfa_mod : (f a : ℕ) % 2 = (a : ℕ) % 2 := by dsimp [f]; omega
    have hfb_mod : (f b : ℕ) % 2 = (b : ℕ) % 2 := by dsimp [f]; omega
    have heq_iff : (f a : ℕ) / 2 = (f b : ℕ) / 2 ↔ (a : ℕ) / 2 = (b : ℕ) / 2 := by
      rw [hfa_div, hfb_div]
      exact ⟨fun h ↦ congrArg Fin.val (eB.injective (Fin.ext h)),
        fun h ↦ congrArg (fun x : Fin B.card ↦ (eB x : ℕ)) (Fin.ext h)⟩
    by_cases hab : (a : ℕ) / 2 = (b : ℕ) / 2
    · rw [ite_eq_left (heq_iff.mpr hab), ite_eq_left hab, hfa_mod, hfb_mod]
      have hfin : (⟨(f a : ℕ) / 2, by omega⟩ : Fin m) = eB ⟨(a : ℕ) / 2, by omega⟩ :=
        Fin.ext hfa_div
      rw [hfin]
    · rw [ite_eq_right (mt heq_iff.mp hab), ite_eq_right hab]
  rw [principalSubPfaffian_eq_of_strictMono _ _ hf_mono hf_mem (card_filter_pairClosed B), hsub,
    pfaffian_blockDiagSkew2]
  change (∏ k ∈ Finset.univ, w (eB.toEmbedding k)) = ∏ k ∈ B, w k
  rw [← Finset.prod_map, Finset.map_orderEmbOfFin_univ]

/-- **Vanishing of `blockDiagSkew2 w` on non-pair-closed subsets**: if `S : EvenFinset (2 * m)`
is not of the form `pairClosedOfBlockSet B`, then `principalSubPfaffian (blockDiagSkew2 w) S = 0`.
-/
theorem principalSubPfaffian_blockDiagSkew2_of_not_pairClosed {m : ℕ} {R : Type*} [CommRing R]
    (w : Fin m → R) {S : EvenFinset (2 * m)}
    (hnot : ∀ B : Finset (Fin m), S ≠ pairClosedOfBlockSet B) :
    principalSubPfaffian (blockDiagSkew2 w) S = 0 := by
  let B : Finset (Fin m) :=
    Finset.univ.filter fun k : Fin m ↦ (⟨2 * (k : ℕ), by omega⟩ : Fin (2 * m)) ∈ S.val
  have hne : S.val ≠ (pairClosedOfBlockSet B).val := fun h ↦ hnot B (Subtype.ext h)
  have hex : ∃ x ∈ S.val,
      (⟨2 * ((x : ℕ) / 2) + (1 - (x : ℕ) % 2), by omega⟩ : Fin (2 * m)) ∉ S.val := by
    by_contra hall; push Not at hall; apply hne; ext i
    simp only [mem_pairClosedOfBlockSet_iff, B, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      by_cases hm : (i : ℕ) % 2 = 0
      · have h1 : (⟨2 * ((i : ℕ) / 2), by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp; omega)
        rwa [h1]
      · have h1 : (⟨2 * ((i : ℕ) / 2), by omega⟩ : Fin (2 * m)) =
            ⟨2 * ((i : ℕ) / 2) + (1 - (i : ℕ) % 2), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1]; exact hall i hi
    · intro h0
      by_cases hm : (i : ℕ) % 2 = 0
      · have h1 : i = ⟨2 * ((i : ℕ) / 2), by omega⟩ := Fin.ext (by dsimp; omega)
        rwa [h1]
      · have hp := hall ⟨2 * ((i : ℕ) / 2), by omega⟩ h0
        have h1 : i = ⟨2 * ((2 * ((i : ℕ) / 2)) / 2) + (1 - (2 * ((i : ℕ) / 2)) % 2), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [h1]
  obtain ⟨x, hxS, hx'⟩ := hex
  have hpos : 0 < S.val.card := Finset.card_pos.mpr ⟨x, hxS⟩
  obtain ⟨k, hk⟩ : ∃ k, S.val.card = 2 * (k + 1) := by
      obtain ⟨r, hr⟩ := S.property; exact ⟨r - 1, by omega⟩
  let emb : Fin (2 * (k + 1)) ↪o Fin (2 * m) := S.val.orderEmbOfFin hk
  obtain ⟨p, hp⟩ : ∃ p : Fin (2 * (k + 1)), emb p = x := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hxS
  rw [principalSubPfaffian_eq_of_strictMono _ S emb.strictMono
    (fun r ↦ Finset.orderEmbOfFin_mem S.val hk r) hk]
  refine pfaffian_eq_zero_of_row_zero ((isAlternating_blockDiagSkew2 w).submatrix emb) p fun q ↦ ?_
  rw [submatrix_apply, hp, blockDiagSkew2_apply]
  have hneq_val : (emb q : ℕ) ≠ 2 * ((x : ℕ) / 2) + (1 - (x : ℕ) % 2) := fun h ↦
    hx' ((Fin.ext h : emb q = ⟨2 * ((x : ℕ) / 2) + (1 - (x : ℕ) % 2), by omega⟩) ▸
      Finset.orderEmbOfFin_mem S.val hk q)
  split_ifs <;> first | rfl | omega

/-- The `R`-submodule of symmetric `n × n` matrices (`Sᵀ = S`) over a commutative semiring `R`. -/
def symmMatrixSubmodule (n R : Type*) [CommSemiring R] : Submodule R (Matrix n n R) where
  carrier := {S : Matrix n n R | S.IsSymm}
  add_mem' hS hT := hS.add hT
  zero_mem' := isSymm_zero
  smul_mem' c _ hS := hS.smul c

/-- Definitional unfolding of `Matrix.symmMatrixSubmodule`. -/
theorem symmMatrixSubmodule_def (n R : Type*) [CommSemiring R] :
    (symmMatrixSubmodule n R : Set (Matrix n n R)) = {S : Matrix n n R | S.IsSymm} := rfl

@[simp, grind =]
theorem mem_symmMatrixSubmodule_iff {n R : Type*} [CommSemiring R] {S : Matrix n n R} :
    S ∈ symmMatrixSubmodule n R ↔ S.IsSymm := Iff.rfl

/-- `R`-linear equivalence identifying weakly upper-triangular coordinate functions
`{p : n × n // p.1 ≤ p.2} → R` with `Matrix.symmMatrixSubmodule n R`. -/
def upperTriLinearEquivSymm (n R : Type*) [LinearOrder n] [CommSemiring R] :
    ({p : n × n // p.1 ≤ p.2} → R) ≃ₗ[R] symmMatrixSubmodule n R where
  toFun u :=
    ⟨Matrix.of fun i j ↦ if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), le_of_not_ge h⟩, by
      ext i j; rw [transpose_apply, of_apply, of_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij.le, hij.not_ge]
      · simp
      · simp [hji.le, hji.not_ge]⟩
  map_add' _ _ := Subtype.ext <| Matrix.ext fun i j ↦ by by_cases h : i ≤ j <;> simp [h]
  map_smul' _ _ := Subtype.ext <| Matrix.ext fun i j ↦ by by_cases h : i ≤ j <;> simp [h]
  invFun S p := S.val p.val.1 p.val.2
  left_inv u := by ext ⟨⟨i, j⟩, hij⟩; simp [hij]
  right_inv S := Subtype.ext <| Matrix.ext fun i j ↦ by
    simp only [of_apply]; split_ifs with hij
    · rfl
    · exact S.property.apply i j

@[simp, grind =]
theorem upperTriLinearEquivSymm_symm_apply {n R : Type*} [LinearOrder n] [CommSemiring R]
    (S : symmMatrixSubmodule n R) (p : {p : n × n // p.1 ≤ p.2}) :
    (upperTriLinearEquivSymm n R).symm S p = S.val p.val.1 p.val.2 := rfl

/-- Over any field `K`, the space of symmetric `h × h` matrices has dimension `h * (h + 1) / 2`. -/
theorem finrank_symmMatrixSubmodule (h : ℕ) (K : Type*) [Field K] :
    Module.finrank K (symmMatrixSubmodule (Fin h) K) = h * (h + 1) / 2 := by
  rw [← (upperTriLinearEquivSymm (Fin h) K).finrank_eq, Module.finrank_pi, Fintype.card_subtype]
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin h × Fin h))) (fun p : Fin h × Fin h ↦ p.1 ≤ p.2)
  have hswap : (Finset.univ.filter fun p : Fin h × Fin h ↦ ¬ p.1 ≤ p.2).card =
      Fintype.card (StrictUpperIdx h) := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by simp_all [not_le]) (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h)
        (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1), by simp_all [not_le], rfl⟩)
  rw [hswap, card_strictUpperIdx, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcompl
  have h2 : 2 * (h * (h - 1) / 2) = h * (h - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self h).two_dvd
  have h2' : 2 * (h * (h + 1) / 2) = h * (h + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self h).two_dvd
  cases h with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel] at hcompl h2
    have hmul : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
    have hmul2 : (n + 1) * (n + 1 + 1) = (n + 1) * n + 2 * (n + 1) := by ring
    omega

/-- The `R`-submodule of `2m × 2m` matrices `A` whose left product with `symplecticBlockDiag m R`
is symmetric: `(symplecticBlockDiag m R * A).IsSymm`. -/
def symplecticSymmSubmodule (m : ℕ) (R : Type*) [CommRing R] :
    Submodule R (Matrix (Fin (2 * m)) (Fin (2 * m)) R) where
  carrier := {A | (symplecticBlockDiag m R * A).IsSymm}
  add_mem' {A B} hA hB := by
    change (symplecticBlockDiag m R * (A + B)).IsSymm; rw [mul_add]; exact hA.add hB
  zero_mem' := by
    change (symplecticBlockDiag m R * 0).IsSymm; rw [mul_zero]; exact isSymm_zero
  smul_mem' c {A} hA := by
    change (symplecticBlockDiag m R * (c • A)).IsSymm; rw [Matrix.mul_smul]; exact hA.smul c

/-- Definitional unfolding of `Matrix.symplecticSymmSubmodule`. -/
theorem symplecticSymmSubmodule_def (m : ℕ) (R : Type*) [CommRing R] :
    (symplecticSymmSubmodule m R : Set (Matrix (Fin (2 * m)) (Fin (2 * m)) R)) =
      {A | (symplecticBlockDiag m R * A).IsSymm} := rfl

@[simp, grind =]
theorem mem_symplecticSymmSubmodule_iff {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} :
    A ∈ symplecticSymmSubmodule m R ↔ (symplecticBlockDiag m R * A).IsSymm := Iff.rfl

/-- Left multiplication by `symplecticBlockDiag m R` gives an `R`-linear isomorphism from
`Matrix.symplecticSymmSubmodule m R` onto `Matrix.symmMatrixSubmodule (Fin (2 * m)) R`. -/
def symplecticSymmLinearEquiv (m : ℕ) (R : Type*) [CommRing R] :
    symplecticSymmSubmodule m R ≃ₗ[R] symmMatrixSubmodule (Fin (2 * m)) R where
  toFun A := ⟨symplecticBlockDiag m R * A.val, A.property⟩
  map_add' A B := Subtype.ext (mul_add _ A.val B.val)
  map_smul' c A := Subtype.ext (Matrix.mul_smul _ c A.val)
  invFun S :=
    ⟨-(symplecticBlockDiag m R * S.val), by
      rw [mem_symplecticSymmSubmodule_iff, mul_neg, ← Matrix.mul_assoc,
        symplecticBlockDiag_mul_symplecticBlockDiag, neg_mul, one_mul, neg_neg]
      exact S.property⟩
  left_inv A := Subtype.ext <| by
    dsimp only
    rw [← Matrix.mul_assoc, symplecticBlockDiag_mul_symplecticBlockDiag, neg_mul, one_mul, neg_neg]
  right_inv S := Subtype.ext <| by
    dsimp only
    rw [mul_neg, ← Matrix.mul_assoc, symplecticBlockDiag_mul_symplecticBlockDiag, neg_mul, one_mul,
      neg_neg]

@[simp, grind =]
theorem symplecticSymmLinearEquiv_apply {m : ℕ} {R : Type*} [CommRing R]
    (A : symplecticSymmSubmodule m R) :
    (symplecticSymmLinearEquiv m R A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) =
      symplecticBlockDiag m R * A.val := rfl

@[simp, grind =]
theorem symplecticSymmLinearEquiv_symm_apply {m : ℕ} {R : Type*} [CommRing R]
    (S : symmMatrixSubmodule (Fin (2 * m)) R) :
    ((symplecticSymmLinearEquiv m R).symm S : Matrix (Fin (2 * m)) (Fin (2 * m)) R) =
      -(symplecticBlockDiag m R * S.val) := rfl

/-- **Symplectic symmetric-product dimension**: over any field `K`, the space of `2m × 2m` matrices
`A` satisfying `(symplecticBlockDiag m K * A)ᵀ = symplecticBlockDiag m K * A` has dimension
`m * (2 * m + 1)`. -/
theorem finrank_symplecticSymmSubmodule (m : ℕ) (K : Type*) [Field K] :
    Module.finrank K (symplecticSymmSubmodule m K) = m * (2 * m + 1) := by
  rw [(symplecticSymmLinearEquiv m K).finrank_eq, finrank_symmMatrixSubmodule,
    show 2 * m * (2 * m + 1) = 2 * (m * (2 * m + 1)) by ring,
    Nat.mul_div_cancel_left _ (by norm_num)]

end BlockDiagSkew2

/-! ### 6. Bordered Skew-Symmetric Matrices and First-Order Border Derivatives -/

section BorderSkewMatrix

/-- Borders an `s × s` matrix `U` by a last column `y : Fin s → R`, a last row `-y`, and a zero
bottom-right corner entry, yielding an `(s + 1) × (s + 1)` matrix. -/
def borderSkewMatrix {s : ℕ} {R : Type*} [Zero R] [Neg R]
    (U : Matrix (Fin s) (Fin s) R) (y : Fin s → R) :
    Matrix (Fin (s + 1)) (Fin (s + 1)) R :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases 0 (fun b ↦ -y b) j)
      (fun a ↦ Fin.lastCases (y a) (fun b ↦ U a b) j) i

/-- Definitional unfolding of `Matrix.borderSkewMatrix`. -/
theorem borderSkewMatrix_def {s : ℕ} {R : Type*} [Zero R] [Neg R]
    (U : Matrix (Fin s) (Fin s) R) (y : Fin s → R) :
    borderSkewMatrix U y =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases 0 (fun b ↦ -y b) j)
          (fun a ↦ Fin.lastCases (y a) (fun b ↦ U a b) j) i := rfl

@[simp, grind =]
theorem borderSkewMatrix_castSucc_castSucc {s : ℕ} {R : Type*} [Zero R] [Neg R]
    (U : Matrix (Fin s) (Fin s) R) (y : Fin s → R) (a b : Fin s) :
    borderSkewMatrix U y a.castSucc b.castSucc = U a b := by simp [borderSkewMatrix]

@[simp, grind =]
theorem borderSkewMatrix_castSucc_last {s : ℕ} {R : Type*} [Zero R] [Neg R]
    (U : Matrix (Fin s) (Fin s) R) (y : Fin s → R) (a : Fin s) :
    borderSkewMatrix U y a.castSucc (Fin.last s) = y a := by simp [borderSkewMatrix]

@[simp, grind =]
theorem borderSkewMatrix_last_castSucc {s : ℕ} {R : Type*} [Zero R] [Neg R]
    (U : Matrix (Fin s) (Fin s) R) (y : Fin s → R) (b : Fin s) :
    borderSkewMatrix U y (Fin.last s) b.castSucc = -y b := by simp [borderSkewMatrix]

@[simp, grind =]
theorem borderSkewMatrix_last_last {s : ℕ} {R : Type*} [Zero R] [Neg R]
    (U : Matrix (Fin s) (Fin s) R) (y : Fin s → R) :
    borderSkewMatrix U y (Fin.last s) (Fin.last s) = 0 := by simp [borderSkewMatrix]

/-- Bordering an alternating matrix `U` by any vector `y` produces an alternating matrix. -/
theorem isAlternating_borderSkewMatrix {s : ℕ} {R : Type*} [AddGroup R]
    {U : Matrix (Fin s) (Fin s) R} (hU : U.IsAlternating) (y : Fin s → R) :
    (borderSkewMatrix U y).IsAlternating := by
  refine isAlternating_iff.mpr ⟨?_, fun i ↦ ?_⟩
  · ext i j
    refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j
    · simp
    · simp
    · simp
    · simpa using hU.apply_symm a b
  · refine Fin.lastCases (by simp) (fun a ↦ by simpa using hU.diag_eq_zero a) i

/-- On subsets avoiding `Fin.last s`, the principal sub-Pfaffian of `borderSkewMatrix U y` agrees
with that of `U`. -/
theorem principalSubPfaffian_borderSkewMatrix_mapCastSucc {s : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin s) (Fin s) R) (y : Fin s → R) (S : EvenFinset s) :
    (borderSkewMatrix U y).principalSubPfaffian S.mapCastSucc = U.principalSubPfaffian S := by
  rw [← principalSubPfaffian_submatrix_castSucc]; congr 1; ext a b; simp

/-- At `y = 0`, every principal sub-Pfaffian of `borderSkewMatrix U 0` containing `Fin.last s`
vanishes. -/
theorem principalSubPfaffian_borderSkewMatrix_zero_of_last_mem {s : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin s) (Fin s) R) {S : EvenFinset (s + 1)} (hlast : Fin.last s ∈ S.val) :
    (borderSkewMatrix U 0).principalSubPfaffian S = 0 := by
  rw [← principalSubPfaffian_ofStrictUpper_strictUpperOfMatrix]
  let V := ofStrictUpper (strictUpperOfMatrix (borderSkewMatrix U 0))
  have hV : V.IsAlternating := isAlternating_ofStrictUpper _
  have hV_last : ∀ j : Fin (s + 1), V (Fin.last s) j = 0 := fun j ↦ by
    refine Fin.lastCases (ofStrictUpper_apply_diag _ _) (fun b ↦ ?_) j
    change ofStrictUpper (strictUpperOfMatrix (borderSkewMatrix U 0)) (Fin.last s) b.castSucc = 0
    rw [ofStrictUpper_apply_of_gt _ ⟨(b.castSucc, Fin.last s), Fin.castSucc_lt_last b⟩,
      strictUpperOfMatrix_apply, borderSkewMatrix_castSucc_last, Pi.zero_apply, neg_zero]
  have hpos : 0 < S.val.card := Finset.card_pos.mpr ⟨Fin.last s, hlast⟩
  obtain ⟨k, hk⟩ : ∃ k, S.val.card = 2 * (k + 1) := by
      obtain ⟨r, hr⟩ := S.property; exact ⟨r - 1, by omega⟩
  let emb : Fin (2 * (k + 1)) ↪o Fin (s + 1) := S.val.orderEmbOfFin hk
  obtain ⟨p, hp⟩ : ∃ p : Fin (2 * (k + 1)), emb p = Fin.last s := by
    rw [← Set.mem_range, Finset.range_orderEmbOfFin]; exact hlast
  rw [principalSubPfaffian_eq_of_strictMono V S emb.strictMono
    (fun r ↦ Finset.orderEmbOfFin_mem S.val hk r) hk]
  exact pfaffian_eq_zero_of_row_zero (hV.submatrix emb) p fun q ↦ by
    rw [submatrix_apply, hp, hV_last]

/-- First-order border derivative at `borderSkewMatrix U y` on a size-`2` border subset
`{a.castSucc, Fin.last s}`: equals `1` if `a = b` and `0` otherwise. -/
theorem eval_pderiv_borderSkewMatrix_pair_last {s : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin s) (Fin s) R) (y : Fin s → R) (a b : Fin s) :
    MvPolynomial.eval (strictUpperOfMatrix (borderSkewMatrix U y))
        (MvPolynomial.pderiv (⟨(b.castSucc, Fin.last s), Fin.castSucc_lt_last b⟩ :
            StrictUpperIdx (s + 1))
          (genericPrincipalSubPfaffian R (s + 1) (EvenFinset.pair (Fin.castSucc_lt_last a)))) =
      if a = b then 1 else 0 := by
  rw [pderiv_genericPrincipalSubPfaffian_pair]
  have heq : (⟨(a.castSucc, Fin.last s), Fin.castSucc_lt_last a⟩ : StrictUpperIdx (s + 1)) =
      ⟨(b.castSucc, Fin.last s), Fin.castSucc_lt_last b⟩ ↔ a = b :=
    ⟨fun h ↦ Fin.castSucc_injective s (congrArg (fun p : StrictUpperIdx (s + 1) ↦ p.val.1) h),
      fun h ↦ by subst h; rfl⟩
  by_cases hab : a = b
  · rw [ite_eq_left (heq.mpr hab), ite_eq_left hab, map_one]
  · rw [ite_eq_right (mt heq.mp hab), ite_eq_right hab, map_zero]

/-- First-order border derivative at `borderSkewMatrix U y` on a size-`4` border subset
`{i.castSucc, j.castSucc, k.castSucc, Fin.last s}` (`i < j < k`): equals `U j k` at `b = i`,
`-U i k` at `b = j`, `U i j` at `b = k`, and `0` otherwise. -/
theorem eval_pderiv_borderSkewMatrix_quad_last {s : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin s) (Fin s) R) (y : Fin s → R) {i j k : Fin s}
    (hij : i < j) (hjk : j < k) (b : Fin s) :
    MvPolynomial.eval (strictUpperOfMatrix (borderSkewMatrix U y))
        (MvPolynomial.pderiv (⟨(b.castSucc, Fin.last s), Fin.castSucc_lt_last b⟩ :
            StrictUpperIdx (s + 1))
          (genericPrincipalSubPfaffian R (s + 1)
            (EvenFinset.quad (Fin.castSucc_lt_castSucc_iff.mpr hij)
              (Fin.castSucc_lt_castSucc_iff.mpr hjk) (Fin.castSucc_lt_last k)))) =
      if b = i then U j k else if b = j then -U i k else if b = k then U i j else 0 := by
  rw [pderiv_genericPrincipalSubPfaffian_quad]
  have hne_cc (x z : Fin s) (hxz : x.castSucc < z.castSucc) :
      (⟨(x.castSucc, z.castSucc), hxz⟩ : StrictUpperIdx (s + 1)) ≠
        ⟨(b.castSucc, Fin.last s), Fin.castSucc_lt_last b⟩ :=
    fun h ↦ Fin.castSucc_ne_last z (congrArg (fun p : StrictUpperIdx (s + 1) ↦ p.val.2) h)
  have heq_cl (x : Fin s) :
      (⟨(x.castSucc, Fin.last s), Fin.castSucc_lt_last x⟩ : StrictUpperIdx (s + 1)) =
        ⟨(b.castSucc, Fin.last s), Fin.castSucc_lt_last b⟩ ↔ b = x :=
    ⟨fun h ↦ (Fin.castSucc_injective s (congrArg (fun p : StrictUpperIdx (s +
        1) ↦ p.val.1) h)).symm,
      fun h ↦ by subst h; rfl⟩
  simp only [hne_cc, ↓reduceIte, heq_cl, zero_add, add_zero, map_add, map_sub]
  by_cases hbi : b = i
  · subst hbi; simp [hij.ne, (hij.trans hjk).ne]
  · by_cases hbj : b = j
    · subst hbj; simp [hij.ne', hjk.ne]
    · by_cases hbk : b = k
      · subst hbk; simp [(hij.trans hjk).ne', hjk.ne']
      · simp [hbi, hbj, hbk]

/-- At `borderSkewMatrix U 0`, every derivative with respect to an interior coordinate
`⟨(a.castSucc, b.castSucc), _⟩` of a principal sub-Pfaffian containing `Fin.last s` vanishes. -/
theorem eval_pderiv_borderSkewMatrix_zero_castSucc_of_last_mem {s : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin s) (Fin s) R) {a b : Fin s} (hab : a < b)
    {S : EvenFinset (s + 1)} (hlast : Fin.last s ∈ S.val) :
    MvPolynomial.eval (strictUpperOfMatrix (borderSkewMatrix U 0))
        (MvPolynomial.pderiv
          (⟨(a.castSucc, b.castSucc), Fin.castSucc_lt_castSucc_iff.mpr hab⟩ :
            StrictUpperIdx (s + 1))
          (genericPrincipalSubPfaffian R (s + 1) S)) = 0 := by
  by_cases ha : a.castSucc ∈ S.val
  · by_cases hb : b.castSucc ∈ S.val
    · rw [eval_pderiv_genericPrincipalSubPfaffian_of_mem _ S
        (Fin.castSucc_lt_castSucc_iff.mpr hab) ha hb]
      have hlast' : Fin.last s ∈
          (S.erasePair ha hb (Fin.castSucc_lt_castSucc_iff.mpr hab).ne).val := by
        rw [EvenFinset.val_erasePair, Finset.mem_erase, Finset.mem_erase]
        exact ⟨(Fin.castSucc_ne_last b).symm, (Fin.castSucc_ne_last a).symm, hlast⟩
      rw [principalSubPfaffian_borderSkewMatrix_zero_of_last_mem U hlast', mul_zero]
    · rw [pderiv_genericPrincipalSubPfaffian_of_notMem S _ (Or.inr hb), map_zero]
  · rw [pderiv_genericPrincipalSubPfaffian_of_notMem S _ (Or.inl ha), map_zero]

end BorderSkewMatrix

/-! ### 7. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Over any nontrivial commutative ring `R`, `symplecticBlockDiag 2 R` witnesses both a nonzero
principal sub-Pfaffian (`1` on `Finset.univ`) and a zero principal sub-Pfaffian (`0` on `{0, 2}`).
-/
theorem exists_principalSubPfaffian_ne_zero_and_eq_zero {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ (U : Matrix (Fin 4) (Fin 4) R) (S₁ S₂ : EvenFinset 4),
      U.IsAlternating ∧ U.principalSubPfaffian S₁ ≠ 0 ∧ U.principalSubPfaffian S₂ = 0 := by
  refine ⟨symplecticBlockDiag 2 R, pairClosedOfBlockSet (m := 2) Finset.univ,
    EvenFinset.pair (show (0 : Fin 4) < 2 by decide), isAlternating_symplecticBlockDiag 2 R, ?_, ?_⟩
  · rw [← blockDiagSkew2_ones_eq_symplecticBlockDiag,
      principalSubPfaffian_blockDiagSkew2_pairClosed]
    simp
  · rw [principalSubPfaffian_pair, symplecticBlockDiag_apply]; norm_num

/-- Positive non-vacuity witness for `Matrix.symplecticSymmSubmodule`: over any nontrivial
commutative ring `R`, `symplecticBlockDiag 1 R` is a nonzero member. -/
theorem exists_mem_symplecticSymmSubmodule_ne_zero {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R,
      A ∈ symplecticSymmSubmodule 1 R ∧ A ≠ 0 := by
  refine ⟨symplecticBlockDiag 1 R, ?_, fun h0 ↦ ?_⟩
  · rw [mem_symplecticSymmSubmodule_iff, symplecticBlockDiag_mul_symplecticBlockDiag]
    exact isSymm_one.neg
  · have h01 : symplecticBlockDiag 1 R 0 1 = 0 := by rw [h0]; rfl
    have h1 : symplecticBlockDiag 1 R 0 1 = 1 := by rw [symplecticBlockDiag_apply]; norm_num
    exact one_ne_zero (h1.symm.trans h01)

/-- Negative non-tautology witness for `Matrix.symplecticSymmSubmodule`: over any nontrivial
commutative ring `R`, the elementary matrix `Matrix.single 0 0 1` fails to belong to
`symplecticSymmSubmodule 1 R`. -/
theorem exists_notMem_symplecticSymmSubmodule {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ A : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R, A ∉ symplecticSymmSubmodule 1 R := by
  let E : Matrix (Fin (2 * 1)) (Fin (2 * 1)) R := Matrix.single 0 0 1
  refine ⟨E, fun h ↦ ?_⟩
  have hsymm := (mem_symplecticSymmSubmodule_iff.mp h).apply 0 1
  have hlhs : (symplecticBlockDiag 1 R * E) 1 0 = -1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [E, symplecticBlockDiag_apply]
  have hrhs : (symplecticBlockDiag 1 R * E) 0 1 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [E, symplecticBlockDiag_apply]
  rw [hlhs, hrhs] at hsymm
  exact one_ne_zero (neg_eq_zero.mp hsymm)

end Witnesses

end Matrix
