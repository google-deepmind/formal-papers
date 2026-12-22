module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Data.Fin.StrictAnti

/-!
# Strict-Exponent Bijections, Ordered Set Partitions, and Partial Schur Polynomials

This module develops three closely linked pieces of symmetric-function infrastructure on top of
`TauCeti.diagramSchurPoly`, `TauCeti.alternant`, and Jacobi's bialternant formula
(`TauCeti.diagramSchurPoly_mul_alternant`):

1. **Strict-exponent to Young-diagram correspondence**: every strictly increasing sequence
   $z : \mathrm{Fin}\, c \hookrightarrow_o \mathrm{Fin}\, d$ determines a Young diagram
   $\mu = \mathrm{ofOrderEmb}(z)$ fitting inside the $c \times (d - c)$ rectangle, with row lengths
   $\mu_i = z_{c - 1 - i} - (c - 1 - i)$ for $i < c$. This defines an explicit bijection
   `YoungDiagram.orderEmbEquivBox` between `Fin c ↪o Fin d` and diagrams with at most $c$ rows and
   at most $d - c$ columns, and identifies the generalized Vandermonde determinant
   $\det(x_i^{z_j})_{i,j}$ with $\det(x_i^j)_{i,j} \cdot s_{\mathrm{ofOrderEmb}(z)}(x)$ over every
   commutative ring `R`.
2. **Positivity of Schur polynomials**: over any strictly ordered commutative semiring,
   $s_\mu(x) \ge 0$ whenever $x_i \ge 0$, and $s_\mu(x) > 0$ whenever $\mu$ has at most $c$ rows and
   $x_i > 0$ for all $i$.
3. **Ordered set partitions and partial Schur polynomials**: for an ordered set partition
   $P : \kappa \to \mathrm{Finset}\,\iota$ (allowing empty blocks) and a family of Young diagrams
   $\Lambda : \kappa \to \mathrm{YoungDiagram}$, the block-restricted Schur polynomial
   $s_{\mu, J} \in R[(x_i)_{i \in \iota}]$ and the partial Schur polynomial
   $S_{\Lambda, P} := \prod_{k \in \kappa} s_{\Lambda_k, P_k}$ are invariant under the Young
   subgroup of block-preserving permutations $\prod_{k \in \kappa} \mathfrak{S}_{P_k} \le
   \mathfrak{S}_\iota$, and inherit nonnegativity and strict positivity on nonnegative and positive
   inputs.

## Main declarations

* `YoungDiagram.ofOrderEmb`, `YoungDiagram.rowLen_ofOrderEmb`,
  `YoungDiagram.rowLen_ofOrderEmb_eq_zero`, `YoungDiagram.betaNumber_ofOrderEmb`,
  `YoungDiagram.colLen_ofOrderEmb_le`, `YoungDiagram.rowLen_ofOrderEmb_le`,
  `YoungDiagram.ofOrderEmb_injective`, `YoungDiagram.orderEmbEquivBox`.
* `TauCeti.det_pow_orderEmb_eq_det_vandermonde_mul_eval_diagramSchurPoly`,
  `TauCeti.eval_diagramSchurPoly_nonneg`, `TauCeti.eval_diagramSchurPoly_pos`.
* `TauCeti.IsOrderedSetPartition`, `TauCeti.isOrderedSetPartition_iff`,
  `TauCeti.IsOrderedSetPartition.existsUnique_mem`,
  `TauCeti.IsOrderedSetPartition.sum_card_eq_card`.
* `TauCeti.schurPolyOn`, `TauCeti.schurPolyOn_def`, `TauCeti.eval_schurPolyOn`,
  `TauCeti.rename_schurPolyOn_of_perm`, `TauCeti.schurPolyOn_bot`,
  `TauCeti.schurPolyOn_empty_bot`, `TauCeti.schurPolyOn_empty_of_ne_bot`,
  `TauCeti.eval_schurPolyOn_nonneg`, `TauCeti.eval_schurPolyOn_pos`.
* `TauCeti.IsBlockPreservingPerm`, `TauCeti.isBlockPreservingPerm_iff`,
  `TauCeti.blockPreservingSubgroup`, `TauCeti.blockPreservingSubgroupEquiv`.
* `TauCeti.partialSchurPoly`, `TauCeti.partialSchurPoly_def`,
  `TauCeti.eval_partialSchurPoly`, `TauCeti.rename_partialSchurPoly_of_isBlockPreservingPerm`,
  `TauCeti.eval_partialSchurPoly_nonneg`, `TauCeti.eval_partialSchurPoly_pos`,
  `TauCeti.exists_partialSchurPoly_symmetry_witness`.
-/

public section

namespace YoungDiagram

/-! ### Strict-exponent to Young-diagram correspondence -/

/-- Auxiliary monotonicity bound: a strictly increasing map `z : Fin c ↪o Fin d` satisfies
`(j : ℕ) ≤ z j` for every `j : Fin c`. -/
private theorem val_le_orderEmb {c d : ℕ} (z : Fin c ↪o Fin d) (j : Fin c) :
    (j : ℕ) ≤ (z j : ℕ) := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : (⟨k, by omega⟩ : Fin c) < ⟨k + 1, hj⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
    have hzk : (z ⟨k, by omega⟩ : ℕ) < (z ⟨k + 1, hj⟩ : ℕ) := z.strictMono hlt
    have hk : k ≤ (z ⟨k, by omega⟩ : ℕ) := ih (by omega)
    change k + 1 ≤ (z ⟨k + 1, hj⟩ : ℕ)
    omega

/-- Auxiliary antitone property for the row lengths induced by `z : Fin c ↪o Fin d`. -/
private theorem antitone_rowLen_ofOrderEmb {c d : ℕ} (z : Fin c ↪o Fin d) :
    Antitone fun i : Fin c ↦ (z i.rev : ℕ) - (c - 1 - (i : ℕ)) := by
  intro i j hij
  dsimp only
  have hanti : StrictAnti fun k : Fin c ↦ (z k.rev : ℕ) :=
    fun a b hab ↦ z.strictMono (Fin.rev_lt_rev.mpr hab)
  have hgap := hanti.add_sub_le_nat hij
  have hi := val_le_orderEmb z i.rev
  have hj := val_le_orderEmb z j.rev
  simp only [Fin.val_rev] at hi hj
  have hij' : (i : ℕ) ≤ (j : ℕ) := Fin.le_def.mp hij
  have hjlt : (j : ℕ) < c := j.isLt
  omega

/-- The Young diagram associated to a strictly increasing exponent sequence `z : Fin c ↪o Fin d`,
whose `i`-th row (`i < c`) has length `(z i.rev : ℕ) - (c - 1 - i)` and which has no rows beyond
`c`. Its beta-numbers relative to `c` are precisely the reversed values `z i.rev`. -/
def ofOrderEmb {c d : ℕ} (z : Fin c ↪o Fin d) : YoungDiagram :=
  ofRowLensFin (fun i : Fin c ↦ (z i.rev : ℕ) - (c - 1 - (i : ℕ))) (antitone_rowLen_ofOrderEmb z)

/-- The `i`-th row (`i : Fin c`) of `ofOrderEmb z` has length `(z i.rev : ℕ) - (c - 1 - i)`. -/
@[simp, grind =]
theorem rowLen_ofOrderEmb {c d : ℕ} (z : Fin c ↪o Fin d) (i : Fin c) :
    (ofOrderEmb z).rowLen i = (z i.rev : ℕ) - (c - 1 - (i : ℕ)) :=
  rowLen_ofRowLensFin _ _ i

/-- Every row of `ofOrderEmb z` at index `i ≥ c` is empty. -/
@[simp, grind =]
theorem rowLen_ofOrderEmb_eq_zero {c d : ℕ} (z : Fin c ↪o Fin d) {i : ℕ} (hi : c ≤ i) :
    (ofOrderEmb z).rowLen i = 0 :=
  rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- The `i`-th beta-number of `ofOrderEmb z` relative to `c` is the reversed exponent `z i.rev`. -/
@[simp, grind =]
theorem betaNumber_ofOrderEmb {c d : ℕ} (z : Fin c ↪o Fin d) (i : Fin c) :
    (ofOrderEmb z).betaNumber c i = (z i.rev : ℕ) := by
  rw [betaNumber_def, rowLen_ofOrderEmb]
  have hi := val_le_orderEmb z i.rev
  simp only [Fin.val_rev] at hi
  omega

/-- `ofOrderEmb z` has at most `c` rows. -/
@[simp]
theorem colLen_ofOrderEmb_le {c d : ℕ} (z : Fin c ↪o Fin d) :
    (ofOrderEmb z).colLen 0 ≤ c :=
  colLen_zero_ofRowLensFin_le _ _

/-- `ofOrderEmb z` has at most `d - c` columns (so it fits inside the `c × (d - c)` box). -/
@[simp]
theorem rowLen_ofOrderEmb_le {c d : ℕ} (z : Fin c ↪o Fin d) :
    (ofOrderEmb z).rowLen 0 ≤ d - c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [rowLen_ofOrderEmb_eq_zero z (Nat.zero_le 0)]
    exact Nat.zero_le _
  · let i0 : Fin c := ⟨0, hc⟩
    have hrow : (ofOrderEmb z).rowLen 0 = (z i0.rev : ℕ) - (c - 1) := by
      simpa [i0] using rowLen_ofOrderEmb z i0
    have hlt := (z i0.rev).isLt
    rw [hrow]
    omega

/-- Distinct strictly increasing maps `Fin c ↪o Fin d` produce distinct Young diagrams. -/
theorem ofOrderEmb_injective {c d : ℕ} :
    Function.Injective (@ofOrderEmb c d) := by
  intro z₁ z₂ h
  ext j
  have h1 := betaNumber_ofOrderEmb z₁ j.rev
  have h2 := betaNumber_ofOrderEmb z₂ j.rev
  rw [h, Fin.rev_rev] at h1
  rw [Fin.rev_rev] at h2
  exact h1.symm.trans h2

/-- Helper bound: for `c ≤ d` and a Young diagram `μ` with `μ.rowLen 0 ≤ d - c`, the reversed
beta-numbers `μ.betaNumber c j.rev` lie strictly below `d`. -/
private theorem betaNumber_rev_lt_of_box {c d : ℕ} (hcd : c ≤ d) {μ : YoungDiagram}
    (hrow : μ.rowLen 0 ≤ d - c) (j : Fin c) :
    μ.betaNumber c j.rev < d := by
  have hjrow : μ.rowLen j.rev ≤ d - c := (μ.rowLen_anti 0 j.rev (Nat.zero_le _)).trans hrow
  have hj := j.isLt
  rw [betaNumber_def]
  rw [Fin.val_rev] at hjrow ⊢
  omega

/-- Auxiliary inverse map for `YoungDiagram.orderEmbEquivBox`: builds `Fin c ↪o Fin d` from a Young
diagram fitting inside the `c × (d - c)` box when `c ≤ d`. -/
private def toOrderEmbOfBox {c d : ℕ} (hcd : c ≤ d)
    (μ : {μ : YoungDiagram // μ.colLen 0 ≤ c ∧ μ.rowLen 0 ≤ d - c}) : Fin c ↪o Fin d :=
  OrderEmbedding.ofStrictMono
    (fun j : Fin c ↦ ⟨μ.val.betaNumber c j.rev, betaNumber_rev_lt_of_box hcd μ.property.2 j⟩)
    (by
      intro a b hab
      change μ.val.betaNumber c a.rev < μ.val.betaNumber c b.rev
      exact μ.val.betaNumber_lt_betaNumber (Fin.rev_lt_rev.mpr hab) a.rev.isLt)

/-- Explicit bijection between strictly increasing maps `z : Fin c ↪o Fin d` and Young diagrams
fitting inside the `c × (d - c)` box (`μ.colLen 0 ≤ c ∧ μ.rowLen 0 ≤ d - c`), assuming `c ≤ d`.
When `d < c`, `Fin c ↪o Fin d` is empty while the box still contains `⊥`. -/
def orderEmbEquivBox {c d : ℕ} (hcd : c ≤ d) :
    (Fin c ↪o Fin d) ≃ {μ : YoungDiagram // μ.colLen 0 ≤ c ∧ μ.rowLen 0 ≤ d - c} where
  toFun z := ⟨ofOrderEmb z, colLen_ofOrderEmb_le z, rowLen_ofOrderEmb_le z⟩
  invFun := toOrderEmbOfBox hcd
  left_inv z := by
    ext j
    change (ofOrderEmb z).betaNumber c j.rev = (z j : ℕ)
    rw [betaNumber_ofOrderEmb, Fin.rev_rev]
  right_inv μ := by
    refine Subtype.ext (eq_of_betaNumber_eq (colLen_ofOrderEmb_le _) μ.property.1 fun i hi ↦ ?_)
    have h := betaNumber_ofOrderEmb (toOrderEmbOfBox hcd μ) ⟨i, hi⟩
    change (ofOrderEmb (toOrderEmbOfBox hcd μ)).betaNumber c (⟨i, hi⟩ : Fin c) =
      μ.val.betaNumber c (⟨i, hi⟩ : Fin c)
    rw [h]
    change μ.val.betaNumber c (⟨i, hi⟩ : Fin c).rev.rev = μ.val.betaNumber c (⟨i, hi⟩ : Fin c)
    rw [Fin.rev_rev]

@[simp]
theorem orderEmbEquivBox_apply_coe {c d : ℕ} (hcd : c ≤ d) (z : Fin c ↪o Fin d) :
    (orderEmbEquivBox hcd z : YoungDiagram) = ofOrderEmb z := (rfl)

@[simp]
theorem orderEmbEquivBox_symm_apply_val {c d : ℕ} (hcd : c ≤ d)
    (μ : {μ : YoungDiagram // μ.colLen 0 ≤ c ∧ μ.rowLen 0 ≤ d - c}) (j : Fin c) :
    ((orderEmbEquivBox hcd).symm μ j : ℕ) = μ.val.betaNumber c j.rev := (rfl)

end YoungDiagram

namespace TauCeti

open MvPolynomial

/-! ### Cleared-denominator bialternant identity for `OrderEmb` -/

/-- **Cleared-denominator bialternant identity for strictly increasing exponents**: for any
commutative ring `R`, `x : Fin c → R`, and `z : Fin c ↪o Fin d`, the generalized Vandermonde
determinant `det (x_i ^ z_j)` equals `det (vandermonde x) * s_{ofOrderEmb z}(x)`.

Both `det (x_i ^ z_j)` and `det (vandermonde x)` change by the same reversal sign when their
columns are reversed along `Fin.revPerm`, so Jacobi's bialternant formula
`TauCeti.diagramSchurPoly_mul_alternant` applies directly. -/
theorem det_pow_orderEmb_eq_det_vandermonde_mul_eval_diagramSchurPoly
    {R : Type*} [CommRing R] {c d : ℕ} (x : Fin c → R) (z : Fin c ↪o Fin d) :
    (Matrix.of fun i j : Fin c ↦ x i ^ (z j : ℕ)).det =
      (Matrix.vandermonde x).det * eval x (diagramSchurPoly c R (YoungDiagram.ofOrderEmb z)) := by
  have hbialt := congrArg (eval x)
    (diagramSchurPoly_mul_alternant (R := R) c (YoungDiagram.ofOrderEmb z)
      (YoungDiagram.colLen_ofOrderEmb_le z))
  rw [map_mul] at hbialt
  have heval_alt : ∀ α : Fin c → ℕ,
      eval x (alternant (Fin c) R α) = (Matrix.of fun i j : Fin c ↦ x i ^ α j).det := by
    intro α
    rw [alternant_def, RingHom.map_det]
    congr 1
    ext i j
    simp
  rw [heval_alt, heval_alt] at hbialt
  have hrev_van :
      (Matrix.of fun i j : Fin c ↦ x i ^ (c - 1 - (j : ℕ))).det =
        (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin c)) : ℤ) * (Matrix.vandermonde x).det := by
    have hmat :
        (Matrix.of fun i j : Fin c ↦ x i ^ (c - 1 - (j : ℕ))) =
          (Matrix.vandermonde x).submatrix id Fin.revPerm := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.vandermonde_apply,
        Fin.revPerm_apply, Fin.val_rev]
      have hj := j.isLt
      congr 1
      omega
    rw [hmat, Matrix.det_permute']
  have hrev_z :
      (Matrix.of fun i j : Fin c ↦ x i ^ (YoungDiagram.ofOrderEmb z).betaNumber c j).det =
        (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin c)) : ℤ) *
          (Matrix.of fun i j : Fin c ↦ x i ^ (z j : ℕ)).det := by
    have hmat :
        (Matrix.of fun i j : Fin c ↦ x i ^ (YoungDiagram.ofOrderEmb z).betaNumber c j) =
          (Matrix.of fun i j : Fin c ↦ x i ^ (z j : ℕ)).submatrix id Fin.revPerm := by
      ext i j
      simp
    rw [hmat, Matrix.det_permute']
  rw [hrev_van, hrev_z] at hbialt
  have hsign : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin c)) : ℤ) : R) *
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin c)) : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  calc
    (Matrix.of fun i j : Fin c ↦ x i ^ (z j : ℕ)).det
        = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin c)) : ℤ) : R) *
            (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin c)) : ℤ) : R) *
              (Matrix.of fun i j : Fin c ↦ x i ^ (z j : ℕ)).det) := by
          rw [← mul_assoc, hsign, one_mul]
    _ = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin c)) : ℤ) : R) *
          (eval x (diagramSchurPoly c R (YoungDiagram.ofOrderEmb z)) *
            (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin c)) : ℤ) : R) *
              (Matrix.vandermonde x).det)) := by
          rw [← hbialt]
    _ = (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin c)) : ℤ) : R) *
            ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin c)) : ℤ) : R)) *
          ((Matrix.vandermonde x).det *
            eval x (diagramSchurPoly c R (YoungDiagram.ofOrderEmb z))) := by
          ring
    _ = (Matrix.vandermonde x).det *
          eval x (diagramSchurPoly c R (YoungDiagram.ofOrderEmb z)) := by
          rw [hsign, one_mul]

/-! ### Positivity and nonnegativity of Schur polynomials -/

/-- Over an ordered commutative semiring, evaluating a Schur polynomial at nonnegative entries
yields a nonnegative value. -/
theorem eval_diagramSchurPoly_nonneg {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {c : ℕ} {μ : YoungDiagram} {x : Fin c → R} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval x (diagramSchurPoly c R μ) := by
  rw [eval_diagramSchurPoly]
  exact Finset.sum_nonneg fun T _ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _

/-- Over a strictly ordered commutative semiring, evaluating the Schur polynomial of a Young
diagram with at most `c` rows at strictly positive entries yields a strictly positive value. -/
theorem eval_diagramSchurPoly_pos {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {c : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ c)
    {x : Fin c → R} (hx : ∀ i, 0 < x i) :
    0 < eval x (diagramSchurPoly c R μ) := by
  rw [eval_diagramSchurPoly]
  let T₀ : BoundedSSYT c μ :=
    ⟨_root_.SemistandardYoungTableau.highestWeight μ, fun i j hij ↦ by
      rw [_root_.SemistandardYoungTableau.highestWeight_apply, ite_eq_left hij]
      exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl j.zero_le hij))
        hμ⟩
  exact Finset.sum_pos
    (fun T _ ↦ Finset.prod_pos fun i _ ↦ pow_pos (hx i) _)
    ⟨T₀, Finset.mem_univ T₀⟩

/-! ### Ordered set partitions (allowing empty blocks) -/

/-- A family of finite subsets `P : κ → Finset ι` is an **ordered set partition** of `ι` (with
empty blocks permitted) if its blocks are pairwise disjoint and their union is all of `ι`. -/
def IsOrderedSetPartition {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (P : κ → Finset ι) : Prop :=
  Pairwise (Function.onFun Disjoint P) ∧ Finset.univ.biUnion P = Finset.univ

@[simp, grind =]
theorem isOrderedSetPartition_iff {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (P : κ → Finset ι) :
    IsOrderedSetPartition P ↔
      Pairwise (Function.onFun Disjoint P) ∧ Finset.univ.biUnion P = Finset.univ :=
  Iff.rfl

namespace IsOrderedSetPartition

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {P : κ → Finset ι}

/-- Distinct blocks of an ordered set partition are disjoint. -/
theorem disjoint (hP : IsOrderedSetPartition P) {k₁ k₂ : κ} (h : k₁ ≠ k₂) :
    Disjoint (P k₁) (P k₂) :=
  hP.1 h

/-- Every element of `ι` belongs to a unique block of an ordered set partition `P`. -/
theorem existsUnique_mem (hP : IsOrderedSetPartition P) (i : ι) :
    ∃! k : κ, i ∈ P k := by
  have hi : i ∈ Finset.univ.biUnion P := by
    rw [hP.2]
    exact Finset.mem_univ i
  rw [Finset.mem_biUnion] at hi
  obtain ⟨k, _, hik⟩ := hi
  refine ⟨k, hik, fun k' hik' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hP.1 hne) hik' hik

/-- If `i` lies in both `P k₁` and `P k₂`, then `k₁ = k₂`. -/
theorem eq_of_mem (hP : IsOrderedSetPartition P) {k₁ k₂ : κ} {i : ι}
    (h₁ : i ∈ P k₁) (h₂ : i ∈ P k₂) : k₁ = k₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (hP.1 hne) h₁ h₂

/-- The cardinalities of the blocks of an ordered set partition sum to `Fintype.card ι`. -/
theorem sum_card_eq_card (hP : IsOrderedSetPartition P) :
    ∑ k : κ, (P k).card = Fintype.card ι := by
  rw [← Finset.card_biUnion fun k₁ _ k₂ _ hne ↦ hP.1 hne, hP.2, Finset.card_univ]

/-- Transporting an ordered set partition along a bijection of the ground set yields an ordered set
partition. -/
theorem map_equiv (hP : IsOrderedSetPartition P) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') :
    IsOrderedSetPartition (fun k ↦ (P k).map e.toEmbedding) := by
  refine ⟨fun k₁ k₂ hne ↦ (Finset.disjoint_map e.toEmbedding).mpr (hP.1 hne), ?_⟩
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding,
    iff_true]
  obtain ⟨k, hk, _⟩ := hP.existsUnique_mem (e.symm x)
  exact ⟨k, e.symm x, hk, e.apply_symm_apply x⟩

end IsOrderedSetPartition

/-! ### Block-restricted Schur polynomials -/

/-- The **block-restricted Schur polynomial** `s_{μ, J}` of a Young diagram `μ` in the variables
indexed by a finite subset `J : Finset ι` of a linearly ordered alphabet `ι`, defined by renaming
`TauCeti.diagramSchurPoly J.card R μ` along the order embedding `J.orderEmbOfFin rfl`. -/
noncomputable def schurPolyOn (R : Type*) [CommSemiring R] {ι : Type*} [LinearOrder ι]
    (J : Finset ι) (μ : YoungDiagram) : MvPolynomial ι R :=
  rename (J.orderEmbOfFin rfl) (diagramSchurPoly J.card R μ)

/-- Definitional equation for `TauCeti.schurPolyOn`. -/
theorem schurPolyOn_def (R : Type*) [CommSemiring R] {ι : Type*} [LinearOrder ι]
    (J : Finset ι) (μ : YoungDiagram) :
    schurPolyOn R J μ = rename (J.orderEmbOfFin rfl) (diagramSchurPoly J.card R μ) := (rfl)

/-- Evaluating `schurPolyOn R J μ` at `x : ι → R` evaluates `diagramSchurPoly J.card R μ` at the
restricted family `x ∘ J.orderEmbOfFin rfl`. -/
@[simp]
theorem eval_schurPolyOn {R : Type*} [CommSemiring R] {ι : Type*} [LinearOrder ι]
    (J : Finset ι) (μ : YoungDiagram) (x : ι → R) :
    eval x (schurPolyOn R J μ) =
      eval (fun j : Fin J.card ↦ x (J.orderEmbOfFin rfl j)) (diagramSchurPoly J.card R μ) := by
  rw [schurPolyOn_def, eval_rename]
  rfl

/-- Any bijection `e : Fin J.card ≃ J` induces the same renamed Schur polynomial as
`J.orderEmbOfFin rfl`, because `diagramSchurPoly` is symmetric. -/
theorem schurPolyOn_eq_rename_equiv {R : Type*} [CommSemiring R] {ι : Type*} [LinearOrder ι]
    (J : Finset ι) (μ : YoungDiagram) (e : Fin J.card ≃ J) :
    schurPolyOn R J μ = rename (fun j : Fin J.card ↦ (e j : ι)) (diagramSchurPoly J.card R μ) := by
  let σ : Equiv.Perm (Fin J.card) := (J.orderIsoOfFin rfl).toEquiv.trans e.symm
  have hcomp :
      (fun j : Fin J.card ↦ (e (σ j) : ι)) = ⇑(J.orderEmbOfFin rfl) := by
    funext j
    simp [σ, Finset.coe_orderIsoOfFin_apply]
  calc
    schurPolyOn R J μ
        = rename (J.orderEmbOfFin rfl) (diagramSchurPoly J.card R μ) := rfl
    _ = rename ((fun j : Fin J.card ↦ (e j : ι)) ∘ σ) (diagramSchurPoly J.card R μ) := by
          rw [← hcomp]; rfl
    _ = rename (fun j : Fin J.card ↦ (e j : ι)) (rename σ (diagramSchurPoly J.card R μ)) := by
          rw [rename_rename]
    _ = rename (fun j : Fin J.card ↦ (e j : ι)) (diagramSchurPoly J.card R μ) := by
          rw [isSymmetric_diagramSchurPoly J.card R μ σ]

/-- **Block permutation invariance**: if a permutation `π : Equiv.Perm ι` preserves the block `J`
(`∀ i, π i ∈ J ↔ i ∈ J`), then renaming variables by `π` fixes `schurPolyOn R J μ`. -/
theorem rename_schurPolyOn_of_perm {R : Type*} [CommSemiring R] {ι : Type*} [LinearOrder ι]
    (J : Finset ι) (μ : YoungDiagram) (π : Equiv.Perm ι) (hπ : ∀ i, π i ∈ J ↔ i ∈ J) :
    rename π (schurPolyOn R J μ) = schurPolyOn R J μ := by
  let e : Equiv.Perm J :=
    { toFun := fun x ↦ ⟨π x.val, (hπ x.val).mpr x.property⟩
      invFun := fun x ↦ ⟨π.symm x.val, (hπ (π.symm x.val)).mp (by simp [x.property])⟩
      left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.val)
      right_inv := fun x ↦ Subtype.ext (π.apply_symm_apply x.val) }
  let τ : Equiv.Perm (Fin J.card) :=
    (J.orderIsoOfFin rfl).toEquiv.trans (e.trans (J.orderIsoOfFin rfl).toEquiv.symm)
  have hcomp : (⇑π ∘ ⇑(J.orderEmbOfFin rfl)) = ⇑(J.orderEmbOfFin rfl) ∘ ⇑τ := by
    funext j
    change π (J.orderEmbOfFin rfl j) =
      ((J.orderIsoOfFin rfl) ((J.orderIsoOfFin rfl).symm (e (J.orderIsoOfFin rfl j))) : ι)
    rw [OrderIso.apply_symm_apply]
    simp [e, Finset.coe_orderIsoOfFin_apply]
  rw [schurPolyOn_def, rename_rename, hcomp, ← rename_rename,
    isSymmetric_diagramSchurPoly J.card R μ τ]

/-- The block-restricted Schur polynomial of the empty Young diagram is `1`. -/
@[simp]
theorem schurPolyOn_bot (R : Type*) [CommSemiring R] {ι : Type*} [LinearOrder ι] (J : Finset ι) :
    schurPolyOn R J (⊥ : YoungDiagram) = 1 := by
  rw [schurPolyOn_def, diagramSchurPoly_bot, map_one]

/-- On the empty block `∅`, the Schur polynomial of the empty diagram `⊥` is `1`. -/
theorem schurPolyOn_empty_bot (R : Type*) [CommSemiring R] {ι : Type*} [LinearOrder ι] :
    schurPolyOn R (∅ : Finset ι) (⊥ : YoungDiagram) = 1 :=
  schurPolyOn_bot R ∅

/-- On the empty block `∅`, the Schur polynomial of any nonempty Young diagram `μ ≠ ⊥` is `0`. -/
theorem schurPolyOn_empty_of_ne_bot (R : Type*) [CommSemiring R] {ι : Type*} [LinearOrder ι]
    {μ : YoungDiagram} (hμ : μ ≠ ⊥) :
    schurPolyOn R (∅ : Finset ι) μ = 0 := by
  have hcol : 0 < μ.colLen 0 := by
    by_contra h
    have h0 : μ.colLen 0 = 0 := Nat.eq_zero_of_not_pos h
    apply hμ
    ext c
    refine ⟨fun hij ↦ ?_, fun hbot ↦ absurd hbot (YoungDiagram.notMem_bot c)⟩
    have hi : c.1 < μ.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl c.2.zero_le hij)
    omega
  rw [schurPolyOn_def,
    diagramSchurPoly_eq_zero_of_lt_colLen (by rw [Finset.card_empty]; exact hcol), map_zero]

/-- Evaluating `schurPolyOn R J μ` at nonnegative inputs on `J` yields a nonnegative value. -/
theorem eval_schurPolyOn_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {ι : Type*} [LinearOrder ι] {J : Finset ι} {μ : YoungDiagram} {x : ι → R}
    (hx : ∀ i ∈ J, 0 ≤ x i) :
    0 ≤ eval x (schurPolyOn R J μ) := by
  rw [eval_schurPolyOn]
  exact eval_diagramSchurPoly_nonneg fun j ↦ hx _ (J.orderEmbOfFin_mem rfl j)

/-- Evaluating `schurPolyOn R J μ` at strictly positive inputs on `J` yields a strictly positive
value whenever `μ` has at most `J.card` rows. -/
theorem eval_schurPolyOn_pos {R : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    {ι : Type*} [LinearOrder ι] {J : Finset ι} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ J.card)
    {x : ι → R} (hx : ∀ i ∈ J, 0 < x i) :
    0 < eval x (schurPolyOn R J μ) := by
  rw [eval_schurPolyOn]
  exact eval_diagramSchurPoly_pos hμ fun j ↦ hx _ (J.orderEmbOfFin_mem rfl j)

/-! ### Block-preserving permutations and Young subgroups -/

/-- A permutation `π : Equiv.Perm ι` is **block-preserving** for `P : κ → Finset ι` if it maps
each block `P k` onto itself (`∀ k i, π i ∈ P k ↔ i ∈ P k`). -/
def IsBlockPreservingPerm {ι κ : Type*} (P : κ → Finset ι) (π : Equiv.Perm ι) : Prop :=
  ∀ k i, π i ∈ P k ↔ i ∈ P k

@[simp, grind =]
theorem isBlockPreservingPerm_iff {ι κ : Type*} (P : κ → Finset ι) (π : Equiv.Perm ι) :
    IsBlockPreservingPerm P π ↔ ∀ k i, π i ∈ P k ↔ i ∈ P k :=
  Iff.rfl

/-- The Young subgroup of `Equiv.Perm ι` consisting of all permutations preserving every block of
`P : κ → Finset ι`. -/
def blockPreservingSubgroup {ι κ : Type*} (P : κ → Finset ι) : Subgroup (Equiv.Perm ι) where
  carrier := {π | IsBlockPreservingPerm P π}
  mul_mem' {π₁ π₂} h₁ h₂ k i := by
    rw [Equiv.Perm.mul_apply, h₁ k (π₂ i), h₂ k i]
  one_mem' k i := by
    simp
  inv_mem' {π} h k i := by
    simpa [Equiv.Perm.inv_def] using (h k (π⁻¹ i)).symm

@[simp, grind =]
theorem mem_blockPreservingSubgroup {ι κ : Type*} (P : κ → Finset ι) (π : Equiv.Perm ι) :
    π ∈ blockPreservingSubgroup P ↔ IsBlockPreservingPerm P π :=
  Iff.rfl

/-- Auxiliary block-index helper for an ordered set partition `P`. -/
private noncomputable def blockIndex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {P : κ → Finset ι} (hP : IsOrderedSetPartition P) (i : ι) : κ :=
  Classical.choose (hP.existsUnique_mem i)

private theorem mem_blockIndex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {P : κ → Finset ι} (hP : IsOrderedSetPartition P) (i : ι) :
    i ∈ P (blockIndex hP i) :=
  (Classical.choose_spec (hP.existsUnique_mem i)).1

private theorem blockIndex_eq_of_mem {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {P : κ → Finset ι} (hP : IsOrderedSetPartition P) {k : κ} {i : ι} (hi : i ∈ P k) :
    blockIndex hP i = k :=
  hP.eq_of_mem (mem_blockIndex hP i) hi

private theorem perm_val_congr {ι κ : Type*} {P : κ → Finset ι}
    (τ : ∀ k : κ, Equiv.Perm (P k)) {k₁ k₂ : κ} (hk : k₁ = k₂)
    (x : P k₁) (y : P k₂) (hxy : x.val = y.val) :
    (τ k₁ x : ι) = (τ k₂ y : ι) := by
  subst hk
  exact congrArg Subtype.val (congrArg (τ k₁) (Subtype.ext hxy))

/-- For an ordered set partition `P : κ → Finset ι`, the block-preserving subgroup
`blockPreservingSubgroup P` is canonically isomorphic as a group to the product
`∀ k : κ, Equiv.Perm (P k)` of symmetric groups on the blocks. -/
noncomputable def blockPreservingSubgroupEquiv {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {P : κ → Finset ι} (hP : IsOrderedSetPartition P) :
    blockPreservingSubgroup P ≃* ∀ k : κ, Equiv.Perm (P k) where
  toFun π k :=
    { toFun := fun x ↦ ⟨π.val x.val, (π.property k x.val).mpr x.property⟩
      invFun := fun x ↦ ⟨π.val.symm x.val,
        (π.property k (π.val.symm x.val)).mp (by simp [x.property])⟩
      left_inv := fun x ↦ Subtype.ext (π.val.symm_apply_apply x.val)
      right_inv := fun x ↦ Subtype.ext (π.val.apply_symm_apply x.val) }
  invFun τ :=
    ⟨{ toFun := fun i ↦ (τ (blockIndex hP i) ⟨i, mem_blockIndex hP i⟩).val
       invFun := fun i ↦ ((τ (blockIndex hP i)).symm ⟨i, mem_blockIndex hP i⟩).val
       left_inv := fun i ↦ by
         let y := τ (blockIndex hP i) ⟨i, mem_blockIndex hP i⟩
         have hk : blockIndex hP y.val = blockIndex hP i := blockIndex_eq_of_mem hP y.property
         have h := perm_val_congr (fun k ↦ (τ k).symm) hk ⟨y.val, mem_blockIndex hP y.val⟩ y rfl
         simpa [y] using h
       right_inv := fun i ↦ by
         let y := (τ (blockIndex hP i)).symm ⟨i, mem_blockIndex hP i⟩
         have hk : blockIndex hP y.val = blockIndex hP i := blockIndex_eq_of_mem hP y.property
         have h := perm_val_congr τ hk ⟨y.val, mem_blockIndex hP y.val⟩ y rfl
         simpa [y] using h },
     fun k i ↦ by
       constructor
       · intro h
         have hk : blockIndex hP i = k :=
           hP.eq_of_mem (τ (blockIndex hP i) ⟨i, mem_blockIndex hP i⟩).property h
         exact hk ▸ mem_blockIndex hP i
       · intro h
         have hk : blockIndex hP i = k := blockIndex_eq_of_mem hP h
         exact hk ▸ (τ (blockIndex hP i) ⟨i, mem_blockIndex hP i⟩).property⟩
  left_inv π := by
    refine Subtype.ext (Equiv.ext fun i ↦ ?_)
    rfl
  right_inv τ := by
    funext k
    ext ⟨i, hi⟩
    exact perm_val_congr τ (blockIndex_eq_of_mem hP hi) ⟨i, mem_blockIndex hP i⟩ ⟨i, hi⟩ rfl
  map_mul' π₁ π₂ := by
    funext k
    ext ⟨i, hi⟩
    rfl

@[simp]
theorem blockPreservingSubgroupEquiv_apply_val {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {P : κ → Finset ι} (hP : IsOrderedSetPartition P)
    (π : blockPreservingSubgroup P) (k : κ) (x : P k) :
    (blockPreservingSubgroupEquiv hP π k x : ι) = π.val x.val := (rfl)

@[simp]
theorem blockPreservingSubgroupEquiv_symm_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {P : κ → Finset ι} (hP : IsOrderedSetPartition P)
    (τ : ∀ k : κ, Equiv.Perm (P k)) {k : κ} (x : P k) :
    ((blockPreservingSubgroupEquiv hP).symm τ).val x.val = (τ k x : ι) := by
  have h := congrArg (fun f ↦ (f k x : ι)) ((blockPreservingSubgroupEquiv hP).apply_symm_apply τ)
  exact h

/-! ### Partial Schur polynomials -/

/-- The **partial Schur polynomial** `S_{Λ, P} := ∏ k, s_{Λ k, P k}` associated to a family of
blocks `P : κ → Finset ι` and a family of Young diagrams `Λ : κ → YoungDiagram`. -/
noncomputable def partialSchurPoly (R : Type*) [CommSemiring R] {ι κ : Type*} [LinearOrder ι]
    [Fintype κ] (P : κ → Finset ι) (Λ : κ → YoungDiagram) : MvPolynomial ι R :=
  ∏ k : κ, schurPolyOn R (P k) (Λ k)

/-- Definitional product expansion of `TauCeti.partialSchurPoly`. -/
theorem partialSchurPoly_def (R : Type*) [CommSemiring R] {ι κ : Type*} [LinearOrder ι]
    [Fintype κ] (P : κ → Finset ι) (Λ : κ → YoungDiagram) :
    partialSchurPoly R P Λ = ∏ k : κ, schurPolyOn R (P k) (Λ k) := (rfl)

/-- Evaluating `partialSchurPoly R P Λ` at `x : ι → R` is the product of the block Schur
evaluations. -/
@[simp]
theorem eval_partialSchurPoly {R : Type*} [CommSemiring R] {ι κ : Type*} [LinearOrder ι]
    [Fintype κ] (P : κ → Finset ι) (Λ : κ → YoungDiagram) (x : ι → R) :
    eval x (partialSchurPoly R P Λ) = ∏ k : κ, eval x (schurPolyOn R (P k) (Λ k)) := by
  rw [partialSchurPoly_def, map_prod]

/-- **Young-subgroup invariance of partial Schur polynomials**: every permutation preserving each
block of `P` fixes `partialSchurPoly R P Λ`. -/
theorem rename_partialSchurPoly_of_isBlockPreservingPerm {R : Type*} [CommSemiring R]
    {ι κ : Type*} [LinearOrder ι] [Fintype κ] (P : κ → Finset ι) (Λ : κ → YoungDiagram)
    {π : Equiv.Perm ι} (hπ : IsBlockPreservingPerm P π) :
    rename π (partialSchurPoly R P Λ) = partialSchurPoly R P Λ := by
  rw [partialSchurPoly_def, map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  exact rename_schurPolyOn_of_perm (P k) (Λ k) π (hπ k)

/-- Over an ordered commutative semiring, `partialSchurPoly R P Λ` evaluates nonnegatively on
nonnegative inputs. -/
theorem eval_partialSchurPoly_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {ι κ : Type*} [LinearOrder ι] [Fintype κ] {P : κ → Finset ι} {Λ : κ → YoungDiagram}
    {x : ι → R} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ eval x (partialSchurPoly R P Λ) := by
  rw [eval_partialSchurPoly]
  exact Finset.prod_nonneg fun k _ ↦ eval_schurPolyOn_nonneg fun i _ ↦ hx i

/-- Over a strictly ordered commutative semiring, `partialSchurPoly R P Λ` evaluates strictly
positively on strictly positive inputs whenever each diagram `Λ k` has at most `(P k).card` rows. -/
theorem eval_partialSchurPoly_pos {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {ι κ : Type*} [LinearOrder ι] [Fintype κ]
    {P : κ → Finset ι} {Λ : κ → YoungDiagram} (hΛ : ∀ k, (Λ k).colLen 0 ≤ (P k).card)
    {x : ι → R} (hx : ∀ i, 0 < x i) :
    0 < eval x (partialSchurPoly R P Λ) := by
  rw [eval_partialSchurPoly]
  exact Finset.prod_pos fun k _ ↦ eval_schurPolyOn_pos (hΛ k) fun i _ ↦ hx i

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Auxiliary evaluation of `diagramSchurPoly 2 R` on the single-cell diagram `(1)` at
`x : Fin 2 → R`. -/
private theorem eval_diagramSchurPoly_oneBox {R : Type*} [CommSemiring R] (x : Fin 2 → R) :
    eval x (diagramSchurPoly 2 R (YoungDiagram.ofRowLens [1] (by decide))) = x 0 + x 1 := by
  let μ : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)
  have hmem : ∀ c : ℕ × ℕ, c ∈ μ ↔ c = (0, 0) := by
    rintro ⟨i, j⟩
    simp only [μ, YoungDiagram.mem_ofRowLens, List.length_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hi, hj⟩
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [List.getElem_cons_zero] at hj
      exact ⟨rfl, by omega⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩
  let Tval (v : Fin 2) : BoundedSSYT 2 μ :=
    ⟨{ entry := fun i j ↦ if (i, j) = (0, 0) then (v : ℕ) else 0
       row_weak' := by
         intro i j₁ j₂ hlt h2
         have h2' := (hmem (i, j₂)).mp h2
         rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
         exact absurd hlt (Nat.not_lt_zero j₁)
       col_strict' := by
         intro i₁ i₂ j hlt h2
         have h2' := (hmem (i₂, j)).mp h2
         rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
         exact absurd hlt (Nat.not_lt_zero i₁)
       zeros' := by
         intro i j hij
         have hne : (i, j) ≠ (0, 0) := fun h ↦ hij ((hmem (i, j)).mpr h)
         simp [hne] },
     fun i j hij ↦ by
       have h0 := (hmem (i, j)).mp hij
       rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩
       exact v.isLt⟩
  have hbij : Function.Bijective Tval := by
    refine ⟨fun v₁ v₂ h ↦ ?_, fun T ↦ ?_⟩
    · have h0 : (Tval v₁).val 0 0 = (Tval v₂).val 0 0 :=
      congrArg (fun S : BoundedSSYT 2 μ ↦ S.val 0 0) h
      exact Fin.ext h0
    · refine ⟨⟨T.val 0 0, T.property 0 0 ((hmem (0, 0)).mpr rfl)⟩, ?_⟩
      refine Subtype.ext (_root_.SemistandardYoungTableau.ext fun i j ↦ ?_)
      by_cases hij : (i, j) = (0, 0)
      · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
        rfl
      · have hnot : (i, j) ∉ μ := fun h ↦ hij ((hmem (i, j)).mp h)
        rw [T.val.zeros hnot]
        change (if (i, j) = (0, 0) then T.val 0 0 else 0) = 0
        simp [hij]
  have hwt : ∀ v i : Fin 2, BoundedSSYT.weight (Tval v) i = if i = v then 1 else 0 := by
    intro v i
    rw [BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
    have hcells : μ.cells = {(0, 0)} := by
      ext c
      simp [YoungDiagram.mem_cells, hmem]
    rw [hcells, Finset.filter_singleton]
    have hT0 : (Tval v).val 0 0 = (v : ℕ) := rfl
    rw [hT0]
    by_cases hiv : i = v
    · subst hiv
      simp
    · have hval : (v : ℕ) ≠ (i : ℕ) := fun h ↦ hiv (Fin.ext h.symm)
      simp [hiv, hval]
  rw [eval_diagramSchurPoly]
  rw [← Fintype.sum_bijective Tval hbij _ _ (fun _ ↦ rfl)]
  rw [Fin.sum_univ_two]
  have hprod : ∀ v : Fin 2, (∏ i : Fin 2, x i ^ BoundedSSYT.weight (Tval v) i) = x v := by
    intro v
    rw [Fin.prod_univ_two, hwt v 0, hwt v 1]
    fin_cases v <;> simp
  rw [hprod 0, hprod 1]

/-- **Concrete non-vacuity and non-tautology witness**: for `ι = Fin 4`, the ordered set partition
`P = ({0, 2}, {1, 3})`, and shapes `Λ = (⊥, (1))` over any nontrivial commutative ring `R`,
`IsOrderedSetPartition P` holds, `Equiv.swap 0 2` preserves `P` and fixes
`partialSchurPoly R P Λ`, whereas `Equiv.swap 0 1` does not preserve `P` and does not fix
`partialSchurPoly R P Λ`. -/
theorem exists_partialSchurPoly_symmetry_witness (R : Type*) [CommRing R] [Nontrivial R] :
    let P : Fin 2 → Finset (Fin 4) := fun k ↦ if k = 0 then {0, 2} else {1, 3}
    let Λ : Fin 2 → YoungDiagram := fun k ↦
      if k = 0 then ⊥ else YoungDiagram.ofRowLens [1] (by decide)
    IsOrderedSetPartition P ∧
      IsBlockPreservingPerm P (Equiv.swap (0 : Fin 4) 2) ∧
      ¬ IsBlockPreservingPerm P (Equiv.swap (0 : Fin 4) 1) ∧
      rename (Equiv.swap (0 : Fin 4) 2) (partialSchurPoly R P Λ) = partialSchurPoly R P Λ ∧
      rename (Equiv.swap (0 : Fin 4) 1) (partialSchurPoly R P Λ) ≠ partialSchurPoly R P Λ := by
  intro P Λ
  have hP : IsOrderedSetPartition P := by
    refine ⟨fun k₁ k₂ hne ↦ ?_, ?_⟩
    · fin_cases k₁ <;> fin_cases k₂
      · exact absurd rfl hne
      · change Disjoint ({0, 2} : Finset (Fin 4)) {1, 3}; decide
      · change Disjoint ({1, 3} : Finset (Fin 4)) {0, 2}; decide
      · exact absurd rfl hne
    · ext i
      fin_cases i <;> simp [P, Fin.exists_fin_two]
  have hswap02 : IsBlockPreservingPerm P (Equiv.swap (0 : Fin 4) 2) := by
    intro k i
    fin_cases k <;> fin_cases i <;> decide
  have hswap01 : ¬ IsBlockPreservingPerm P (Equiv.swap (0 : Fin 4) 1) := by
    intro h
    have h0 := (h 0 0).mpr (by simp [P])
    simp [P] at h0
  refine ⟨hP, hswap02, hswap01,
    rename_partialSchurPoly_of_isBlockPreservingPerm P Λ hswap02, ?_⟩
  intro heq
  let x : Fin 4 → R := fun i ↦ if i = 0 then 1 else 0
  have heval := congrArg (eval x) heq
  have hP1 : P 1 = ({1, 3} : Finset (Fin 4)) := by simp [P]
  have hcard1 : (P 1).card = 2 := by rw [hP1]; decide
  have hval_eval : ∀ y : Fin 4 → R, eval y (partialSchurPoly R P Λ) = y 1 + y 3 := by
    intro y
    rw [eval_partialSchurPoly, Fin.prod_univ_two]
    have h0 : Λ 0 = ⊥ := rfl
    have h1 : Λ 1 = YoungDiagram.ofRowLens [1] (by decide) := rfl
    rw [h0, schurPolyOn_bot, map_one, one_mul, h1, eval_schurPolyOn]
    have hcast :
        eval (fun j : Fin (P 1).card ↦ y ((P 1).orderEmbOfFin rfl j))
          (diagramSchurPoly (P 1).card R (YoungDiagram.ofRowLens [1] (by decide))) =
        eval (fun j : Fin 2 ↦ y ((P 1).orderEmbOfFin hcard1 j))
          (diagramSchurPoly 2 R (YoungDiagram.ofRowLens [1] (by decide))) := by
      have hrw := congrArg
        (eval (fun j : Fin 2 ↦ y ((P 1).orderEmbOfFin hcard1 j)))
        (rename_diagramSchurPoly (R := R) (YoungDiagram.ofRowLens [1] (by decide))
          (finCongr hcard1))
      rw [eval_rename] at hrw
      rw [← hrw]
      refine congrArg (fun f ↦ eval f _) (funext fun j ↦ ?_)
      have harg : (P 1).orderEmbOfFin hcard1 (finCongr hcard1 j) = (P 1).orderEmbOfFin rfl j :=
        (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (h := hcard1) (h' := rfl)).mpr rfl
      exact congrArg y harg.symm
    rw [hcast, eval_diagramSchurPoly_oneBox]
    have h0' : (P 1).orderEmbOfFin hcard1 0 = 1 := by
      have h := Finset.orderEmbOfFin_zero hcard1 (by omega)
      simpa [P] using h
    have h1' : (P 1).orderEmbOfFin hcard1 1 = 3 := by
      have h := Finset.orderEmbOfFin_last hcard1 (by omega)
      simpa [P] using h
    rw [h0', h1']
  rw [eval_rename] at heval
  rw [hval_eval (x ∘ Equiv.swap (0 : Fin 4) 1), hval_eval x] at heval
  have hsw1 : Equiv.swap (0 : Fin 4) 1 1 = 0 := Equiv.swap_apply_right 0 1
  have hsw3 : Equiv.swap (0 : Fin 4) 1 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp only [Function.comp_apply, hsw1, hsw3, x, ite_true] at heval
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  simp only [h10, h30, ite_false, add_zero] at heval
  exact one_ne_zero heval

end TauCeti
