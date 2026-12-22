module

public import PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur
public import Mathlib.Data.Int.Interval

import TauCeti.Data.Fin.StrictAnti
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri

/-!
# Extended Pieri Rules and Linear Independence for Extended Schur Laurent Polynomials

This module develops the truncated positive and negative complete homogeneous Laurent polynomials
`hPlusLaurent` and `hMinusLaurent`, proves contragredient duality `invertLaurent_schurLaurent` for
extended Schur Laurent polynomials, defines the snake interlacing predicate `SnakeInterlaces` and
explicit Pieri summation index sets `pieriPlusFinset` and `pieriMinusFinset`, establishes the
extended Pieri rules `hPlusLaurent_mul_schurLaurent` and `hMinusLaurent_mul_schurLaurent`, and
proves `R`-linear independence `linearIndependent_schurLaurent` of the weakly decreasing family
`(schurLaurent n R lam)_{lam antitone}`.

## Main declarations

- `ExtendedSchur.hPlusLaurent`, `ExtendedSchur.hMinusLaurent`: positive-truncated (`k ≥ 0`)
  complete homogeneous Laurent polynomials `h^+_k` and their contragredient duals
  `h^-_k = h^+_k(X⁻¹)`.
- `ExtendedSchur.hPlusLaurent_eq_schurLaurent_single`: identification of `h^+_k` (`k : ℕ`, `1 ≤ n`)
  with the single-row extended Schur Laurent polynomial `s_{(k, 0, ..., 0)}`.
- `ExtendedSchur.hsymmLaurent_of_le_neg_eq_hMinusLaurent`: negative-degree reciprocity relation
  expressing `hsymmLaurent n R (-k - n)` (`k ≥ 0`, `1 ≤ n`) in terms of `hMinusLaurent n R k`.
- `ExtendedSchur.invertLaurent_schurLaurent`: contragredient duality
  `invertLaurent (schurLaurent n R lam) = schurLaurent n R (fun i ↦ -lam (Fin.rev i))`.
- `ExtendedSchur.SnakeInterlaces`: alternating interlacing relation `μ_0 ≥ lam_0 ≥ μ_1 ≥ lam_1 ≥ ⋯`
  for `Fin n → ℤ`.
- `ExtendedSchur.pieriPlusFinset`, `ExtendedSchur.pieriMinusFinset`: explicit finite index sets for
  the `h^+_k` and `h^-_k` Pieri rules.
- `ExtendedSchur.hPlusLaurent_mul_schurLaurent`, `ExtendedSchur.hMinusLaurent_mul_schurLaurent`:
  extended Pieri multiplication rules for `Antitone lam` and arbitrary `k : ℤ`.
- `ExtendedSchur.linearIndependent_schurLaurent`: `R`-linear independence of
  `{schurLaurent n R lam | Antitone lam}` over any commutative ring `R`.
- `ExtendedSchur.exists_pieri_neg_part_witness`,
  `ExtendedSchur.exists_pieri_antitone_sharpness_witness`: concrete non-vacuity and
  `Antitone`-sharpness witnesses.

## References

* Darij Grinberg, *The Pelletier-Ressayre hidden symmetry for Littlewood-Richardson
  coefficients*, arXiv:2008.06128 (2020) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace ExtendedSchur

open Finset MvPolynomial TauCeti

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-! ### Auxiliary Laurent Involution and Ring-Change Lemmas -/

private theorem renameLaurent_invertLaurent (σ : Equiv.Perm (Fin n))
    (f : AddMonoidAlgebra R (Fin n →₀ ℤ)) :
    renameLaurent σ (invertLaurent f) = invertLaurent (renameLaurent σ f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg]
  | single d r =>
    simp only [invertLaurent_single, renameLaurent_single]
    congr 1
    exact map_neg (Finsupp.domCongr σ) d

private theorem mapRingHom_invertLaurent (f : R →+* S)
    (x : AddMonoidAlgebra R (Fin n →₀ ℤ)) :
    AddMonoidAlgebra.mapRingHom (Fin n →₀ ℤ) f (invertLaurent x) =
      invertLaurent (AddMonoidAlgebra.mapRingHom (Fin n →₀ ℤ) f x) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single d r => simp [AddMonoidAlgebra.mapRingHom_single]

private theorem invertLaurent_antisymmetrizer (f : AddMonoidAlgebra R (Fin n →₀ ℤ)) :
    invertLaurent (antisymmetrizer f) = antisymmetrizer (invertLaurent f) := by
  rw [antisymmetrizer_apply, antisymmetrizer_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul, renameLaurent_invertLaurent]

/-! ### Truncated Positive and Negative Complete Homogeneous Laurent Polynomials -/

variable (n R) in
/-- **Positive-truncated complete homogeneous symmetric Laurent polynomial** `h^+_k(X_0, ...,
X_{n-1})`: the canonical Laurent image of `hsymmInt (Fin n) R k`, equal to `h_k` for `k ≥ 0` and
`0` for `k < 0`. -/
noncomputable def hPlusLaurent (k : ℤ) : AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  toLaurentAlgHom (hsymmInt (Fin n) R k)

variable (n R) in
/-- **Negative-truncated contragredient complete homogeneous Laurent polynomial**
`h^-_k(X_0, ..., X_{n-1}) = h^+_k(X_0⁻¹, ..., X_{n-1}⁻¹)`, obtained from `hPlusLaurent` via the
involution `invertLaurent`. -/
noncomputable def hMinusLaurent (k : ℤ) : AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  invertLaurent (hPlusLaurent n R k)

variable (n R) in
/-- Unfolding lemma for `hPlusLaurent`. -/
theorem hPlusLaurent_def (k : ℤ) :
    hPlusLaurent n R k = toLaurentAlgHom (hsymmInt (Fin n) R k) :=
  rfl

variable (n R) in
/-- Unfolding lemma for `hMinusLaurent`. -/
theorem hMinusLaurent_def (k : ℤ) :
    hMinusLaurent n R k = invertLaurent (hPlusLaurent n R k) :=
  rfl

/-- For `k < 0`, `hPlusLaurent n R k = 0`. -/
theorem hPlusLaurent_of_neg {k : ℤ} (hk : k < 0) :
    hPlusLaurent n R k = 0 := by
  rw [hPlusLaurent_def, hsymmInt_of_neg hk, map_zero]

/-- For `0 ≤ k`, `hPlusLaurent n R k` agrees with `hsymmLaurent n R k` (for all `n : ℕ`, including
`n = 0`). -/
theorem hPlusLaurent_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    hPlusLaurent n R k = hsymmLaurent n R k := by
  rw [hPlusLaurent_def, hsymmInt_of_nonneg hk, hsymmLaurent_eq_toLaurentAlgHom_hsymm hk]

/-- Natural-degree specialization of `hPlusLaurent`. -/
theorem hPlusLaurent_natCast (d : ℕ) :
    hPlusLaurent n R d = toLaurentAlgHom (MvPolynomial.hsymm (Fin n) R d) := by
  rw [hPlusLaurent_def, hsymmInt_natCast]

/-- At degree `0`, `hPlusLaurent n R 0 = 1`. -/
@[simp, grind =]
theorem hPlusLaurent_zero : hPlusLaurent n R 0 = 1 := by
  rw [hPlusLaurent_def, hsymmInt_zero, map_one]

/-- Applying `invertLaurent` to `hPlusLaurent n R k` produces `hMinusLaurent n R k`. -/
theorem invertLaurent_hPlusLaurent (k : ℤ) :
    invertLaurent (hPlusLaurent n R k) = hMinusLaurent n R k :=
  rfl

/-- Applying `invertLaurent` to `hMinusLaurent n R k` recovers `hPlusLaurent n R k`. -/
@[simp, grind =]
theorem invertLaurent_hMinusLaurent (k : ℤ) :
    invertLaurent (hMinusLaurent n R k) = hPlusLaurent n R k := by
  rw [hMinusLaurent_def, invertLaurent_invertLaurent]

/-- For `k < 0`, `hMinusLaurent n R k = 0`. -/
theorem hMinusLaurent_of_neg {k : ℤ} (hk : k < 0) :
    hMinusLaurent n R k = 0 := by
  rw [hMinusLaurent_def, hPlusLaurent_of_neg hk, map_zero]

/-- At degree `0`, `hMinusLaurent n R 0 = 1`. -/
@[simp, grind =]
theorem hMinusLaurent_zero : hMinusLaurent n R 0 = 1 := by
  rw [hMinusLaurent_def, hPlusLaurent_zero, map_one]

/-- `hPlusLaurent n R k` is symmetric under all variable permutations `σ : Equiv.Perm (Fin n)`. -/
@[simp]
theorem renameLaurent_hPlusLaurent (σ : Equiv.Perm (Fin n)) (k : ℤ) :
    renameLaurent σ (hPlusLaurent n R k) = hPlusLaurent n R k := by
  rw [hPlusLaurent_def, renameLaurent_toLaurentAlgHom, rename_hsymmInt]

/-- `hMinusLaurent n R k` is symmetric under all variable permutations `σ : Equiv.Perm (Fin n)`. -/
@[simp]
theorem renameLaurent_hMinusLaurent (σ : Equiv.Perm (Fin n)) (k : ℤ) :
    renameLaurent σ (hMinusLaurent n R k) = hMinusLaurent n R k := by
  rw [hMinusLaurent_def, renameLaurent_invertLaurent, renameLaurent_hPlusLaurent]

/-- Change of coefficient ring preserves `hPlusLaurent`. -/
@[simp, grind =]
theorem mapRingHom_hPlusLaurent (f : R →+* S) (k : ℤ) :
    AddMonoidAlgebra.mapRingHom (Fin n →₀ ℤ) f (hPlusLaurent n R k) = hPlusLaurent n S k := by
  rw [hPlusLaurent_def, hPlusLaurent_def, mapRingHom_toLaurentAlgHom, map_hsymmInt]

/-- Change of coefficient ring preserves `hMinusLaurent`. -/
@[simp, grind =]
theorem mapRingHom_hMinusLaurent (f : R →+* S) (k : ℤ) :
    AddMonoidAlgebra.mapRingHom (Fin n →₀ ℤ) f (hMinusLaurent n R k) = hMinusLaurent n S k := by
  rw [hMinusLaurent_def, hMinusLaurent_def, mapRingHom_invertLaurent, mapRingHom_hPlusLaurent]

/-- For `1 ≤ n` and `k : ℕ`, `hPlusLaurent n R k` equals the single-row extended Schur Laurent
polynomial `schurLaurent n R (fun i ↦ if (i : ℕ) = 0 then k else 0)`. -/
theorem hPlusLaurent_eq_schurLaurent_single (hn : 1 ≤ n) (k : ℕ) :
    hPlusLaurent n R k = schurLaurent n R fun i ↦ if (i : ℕ) = 0 then (k : ℤ) else 0 := by
  let f : Fin n → ℕ := fun i ↦ if (i : ℕ) = 0 then k else 0
  have hf_anti : Antitone f := fun i j hij ↦ by
    dsimp only [f]
    split_ifs with hj hi
    · exact le_rfl
    · exfalso; apply hi; have := Fin.le_def.mp hij; omega
    · exact Nat.zero_le _
    · exact le_rfl
  let μ := YoungDiagram.ofRowLensFin f hf_anti
  have hμ_col : μ.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le f hf_anti
  have hμ_col1 : μ.colLen 0 ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have hmem : ((1, 0) : ℕ × ℕ) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    have hrow : 0 < μ.rowLen 1 := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    by_cases h1 : 1 < n
    · have hval : μ.rowLen 1 = f ⟨1, h1⟩ := YoungDiagram.rowLen_ofRowLensFin f hf_anti ⟨1, h1⟩
      simp [f] at hval
      omega
    · have hzero : μ.rowLen 1 = 0 :=
        YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le f hf_anti (by omega)
      omega
  have hμ_card : μ.card = k := by
    rw [YoungDiagram.card_ofRowLensFin f hf_anti, Finset.sum_eq_single ⟨0, hn⟩]
    · simp [f]
    · intro i _ hi
      have hi0 : (i : ℕ) ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [f, hi0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hlam : (fun i : Fin n ↦ if (i : ℕ) = 0 then (k : ℤ) else 0) =
      fun i : Fin n ↦ (μ.rowLen i : ℤ) := by
    ext i
    rw [YoungDiagram.rowLen_ofRowLensFin]
    dsimp only [f]
    split_ifs <;> simp
  rw [hlam, schurLaurent_of_youngDiagram μ hμ_col,
    diagramSchurPoly_eq_hsymm_of_colLen_le_one hμ_col1, hμ_card, hPlusLaurent_natCast]

/-- **Negative-degree reciprocity in terms of `hMinusLaurent`**: for `1 ≤ n` and `0 ≤ k`,
`hsymmLaurent n R (-k - n) = (-1)^{n+1} • (∏ i, X_i⁻¹) * hMinusLaurent n R k`. -/
theorem hsymmLaurent_of_le_neg_eq_hMinusLaurent (hn : 1 ≤ n) {k : ℤ} (hk : 0 ≤ k) :
    hsymmLaurent n R (-k - (n : ℤ)) =
      ((-1 : R) ^ (n + 1)) •
        ((∏ i : Fin n, laurentVar (R := R) i (-1)) * hMinusLaurent n R k) := by
  rw [hsymmLaurent_reciprocity hn]
  have harg : -(-k - (n : ℤ)) - (n : ℤ) = k := by omega
  rw [harg, ← hPlusLaurent_of_nonneg hk, hMinusLaurent_def]

/-! ### Ring Change and Contragredient Duality for Extended Schur Laurent Polynomials -/

/-- Change of coefficient ring preserves `schurLaurent`. -/
theorem mapRingHom_schurLaurent (f : R →+* S) (lam : Fin n → ℤ) :
    AddMonoidAlgebra.mapRingHom (Fin n →₀ ℤ) f (schurLaurent n R lam) = schurLaurent n S lam := by
  rw [schurLaurent_eq_det_hsymmLaurent, schurLaurent_eq_det_hsymmLaurent, RingHom.map_det]
  congr 1
  refine Matrix.ext fun a b ↦ ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, mapRingHom_hsymmLaurent]

private theorem prod_laurentVar_pred_mul_vandermonde_inv (n : ℕ) :
    (∏ i : Fin n, laurentVar (R := ℤ) i ((n - 1 : ℕ) : ℤ)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (laurentVar (R := ℤ) i (-1) - laurentVar j (-1))) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (laurentVar (R := ℤ) j 1 - laurentVar i 1) := by
  have hfac : ∀ i j : Fin n,
      laurentVar (R := ℤ) i (-1) - laurentVar j (-1) =
        (laurentVar (R := ℤ) i (-1) * laurentVar j (-1)) *
          (laurentVar (R := ℤ) j 1 - laurentVar i 1) := fun i j ↦ by
    calc laurentVar (R := ℤ) i (-1) - laurentVar j (-1)
        = laurentVar i (-1) * (laurentVar j (-1) * laurentVar j 1) -
            (laurentVar i (-1) * laurentVar i 1) * laurentVar j (-1) := by
          rw [laurentVar_neg_mul_self, mul_one, laurentVar_neg_mul_self, one_mul]
      _ = (laurentVar i (-1) * laurentVar j (-1)) * (laurentVar j 1 - laurentVar i 1) := by ring
  calc (∏ i : Fin n, laurentVar (R := ℤ) i ((n - 1 : ℕ) : ℤ)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (laurentVar (R := ℤ) i (-1) - laurentVar j (-1)))
      = (∏ i : Fin n, laurentVar (R := ℤ) i ((n - 1 : ℕ) : ℤ)) *
          ((∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              (laurentVar (R := ℤ) i (-1) * laurentVar j (-1))) *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (laurentVar (R := ℤ) j 1 - laurentVar i 1))) := by
        congr 1
        simp_rw [fun i ↦ Finset.prod_congr rfl fun j _ ↦ hfac i j, Finset.prod_mul_distrib]
    _ = ((∏ i : Fin n, laurentVar (R := ℤ) i ((n - 1 : ℕ) : ℤ)) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (laurentVar (R := ℤ) i (-1) * laurentVar j (-1)))) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (laurentVar (R := ℤ) j 1 - laurentVar i 1)) := by
        ring
    _ = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (laurentVar (R := ℤ) j 1 - laurentVar i 1) := by
        suffices hcancel : (∏ i : Fin n, laurentVar (R := ℤ) i ((n - 1 : ℕ) : ℤ)) *
            (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
              (laurentVar (R := ℤ) i (-1) * laurentVar j (-1))) = 1 by
          rw [hcancel, one_mul]
        have hswap : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, laurentVar (R := ℤ) j (-1)) =
            ∏ j : Fin n, ∏ _ ∈ Finset.Iio j, laurentVar (R := ℤ) j (-1) := by
          rw [Finset.prod_sigma' Finset.univ (fun i : Fin n ↦ Finset.Ioi i)
                (fun _ j ↦ laurentVar (R := ℤ) j (-1)),
              Finset.prod_sigma' Finset.univ (fun j : Fin n ↦ Finset.Iio j)
                (fun j _ ↦ laurentVar (R := ℤ) j (-1))]
          refine Finset.prod_nbij' (fun x ↦ ⟨x.2, x.1⟩) (fun x ↦ ⟨x.2, x.1⟩)
            ?_ ?_ ?_ ?_ ?_ <;>
            simp +contextual [Finset.mem_sigma, Finset.mem_Ioi, Finset.mem_Iio]
        have hsplit : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
            (laurentVar (R := ℤ) i (-1) * laurentVar j (-1))) =
            (∏ i : Fin n, laurentVar (R := ℤ) i (-1) ^ #(Finset.Ioi i)) *
              (∏ j : Fin n, laurentVar (R := ℤ) j (-1) ^ #(Finset.Iio j)) := by
          simp_rw [Finset.prod_mul_distrib, hswap, Finset.prod_const]
        rw [hsplit, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun i _ ↦ ?_
        have hcard : #(Finset.Ioi i) + #(Finset.Iio i) = n - 1 := by
          have hunion : Finset.Ioi i ∪ Finset.Iio i = Finset.univ.erase i := by
            ext k
            simp only [Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, Finset.mem_erase,
              Finset.mem_univ, and_true]
            exact ⟨fun hk ↦ hk.elim ne_of_gt ne_of_lt, fun hk ↦ lt_or_gt_of_ne hk.symm⟩
          have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) :=
            Finset.disjoint_left.mpr fun k hk1 hk2 ↦
              lt_asymm (Finset.mem_Ioi.mp hk1) (Finset.mem_Iio.mp hk2)
          rw [← Finset.card_union_of_disjoint hdisj, hunion,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [← pow_add, hcard, laurentVar_pow, mul_neg_one, laurentVar_mul_neg_self]

private theorem invertLaurent_schurLaurent_int (n : ℕ) (lam : Fin n → ℤ) :
    invertLaurent (schurLaurent n ℤ lam) = schurLaurent n ℤ (fun i ↦ -lam (Fin.rev i)) := by
  have hvand_ne : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
      (laurentVar (R := ℤ) j 1 - laurentVar i 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    intro hzero
    have hc := congrArg (fun f : AddMonoidAlgebra ℤ (Fin n →₀ ℤ) ↦
      f.coeff (Finsupp.single j 1)) hzero
    have hcoeff : (laurentVar (R := ℤ) j 1 - laurentVar i 1).coeff (Finsupp.single j 1) =
        (laurentVar (R := ℤ) j 1).coeff (Finsupp.single j 1) -
          (laurentVar (R := ℤ) i 1).coeff (Finsupp.single j 1) :=
      sub_apply _ _ _
    have hne_single : Finsupp.single i (1 : ℤ) ≠ Finsupp.single j 1 := fun h ↦ by
      have hi1 := congrArg (fun d : Fin n →₀ ℤ ↦ d i) h
      simp [hij] at hi1
    rw [hcoeff, laurentVar_def, laurentVar_def, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply] at hc
    simp [hne_single.symm] at hc
  refine mul_right_cancel₀ hvand_ne ?_
  have h0 := congrArg invertLaurent (schurLaurent_mul_vandermonde (R := ℤ) lam)
  rw [map_mul, map_prod] at h0
  simp_rw [map_prod, map_sub, invertLaurent_laurentVar] at h0
  have h1 := congrArg (fun x ↦ (∏ i : Fin n, laurentVar (R := ℤ) i ((n - 1 : ℕ) : ℤ)) * x) h0
  have hlhs : (∏ i : Fin n, laurentVar (R := ℤ) i ((n - 1 : ℕ) : ℤ)) *
      (invertLaurent (schurLaurent n ℤ lam) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (laurentVar (R := ℤ) i (-1) - laurentVar j (-1))) =
      invertLaurent (schurLaurent n ℤ lam) *
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (laurentVar (R := ℤ) j 1 - laurentVar i 1) := by
    rw [mul_left_comm, prod_laurentVar_pred_mul_vandermonde_inv]
  have hrhs : (∏ i : Fin n, laurentVar (R := ℤ) i ((n - 1 : ℕ) : ℤ)) *
      invertLaurent (antisymmetrizer (∏ i : Fin n, laurentVar (R := ℤ) i (schurBeta lam i))) =
      antisymmetrizer (∏ i : Fin n, laurentVar (R := ℤ) i (-lam i + (i : ℤ))) := by
    rw [invertLaurent_antisymmetrizer, map_prod, antisymmetrizer_apply, antisymmetrizer_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_smul_comm, map_prod, map_prod]
    congr 1
    have hperm : (∏ i : Fin n, laurentVar (R := ℤ) i ((n - 1 : ℕ) : ℤ)) =
        ∏ i : Fin n, laurentVar (R := ℤ) (σ i) ((n - 1 : ℕ) : ℤ) :=
      (Equiv.prod_comp σ fun j ↦ laurentVar (R := ℤ) j ((n - 1 : ℕ) : ℤ)).symm
    rw [hperm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [invertLaurent_laurentVar, renameLaurent_laurentVar, renameLaurent_laurentVar,
      ← laurentVar_add, schurBeta_apply]
    congr 1
    have hi := i.isLt
    omega
  rw [hlhs, hrhs] at h1
  rw [h1]
  exact (schurLaurent_comp_rev_mul_vandermonde (R := ℤ) fun i ↦ -lam i).symm

/-- **Contragredient duality for extended Schur Laurent polynomials**: for every `lam : Fin n → ℤ`
and any commutative ring `R`,
`invertLaurent (schurLaurent n R lam) = schurLaurent n R (fun i ↦ -lam (Fin.rev i))`. -/
theorem invertLaurent_schurLaurent (lam : Fin n → ℤ) :
    invertLaurent (schurLaurent n R lam) = schurLaurent n R (fun i ↦ -lam (Fin.rev i)) := by
  rw [← mapRingHom_schurLaurent (Int.castRingHom R), ← mapRingHom_invertLaurent,
    invertLaurent_schurLaurent_int, mapRingHom_schurLaurent]

/-! ### Snake Interlacing and Explicit Pieri Index Sets -/

/-- **Snake interlacing** on `Fin n → ℤ`: `SnakeInterlaces μ lam` holds when `μ` and `lam`
alternate as `μ_0 ≥ lam_0 ≥ μ_1 ≥ lam_1 ≥ ⋯`, i.e., `lam i ≤ μ i` for all `i` and
`μ (i + 1) ≤ lam i` whenever `i + 1 < n`. -/
def SnakeInterlaces (μ lam : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, lam i ≤ μ i) ∧
    (∀ i : Fin n, (h : (i : ℕ) + 1 < n) → μ ⟨(i : ℕ) + 1, h⟩ ≤ lam i)

/-- Unfolding characterization for `SnakeInterlaces`. -/
theorem snakeInterlaces_iff (μ lam : Fin n → ℤ) :
    SnakeInterlaces μ lam ↔
      (∀ i : Fin n, lam i ≤ μ i) ∧
        (∀ i : Fin n, (h : (i : ℕ) + 1 < n) → μ ⟨(i : ℕ) + 1, h⟩ ≤ lam i) :=
  Iff.rfl

/-- If `SnakeInterlaces μ lam`, then `μ` is weakly decreasing (`Antitone`). -/
theorem SnakeInterlaces.antitone_left {μ lam : Fin n → ℤ} (h : SnakeInterlaces μ lam) :
    Antitone μ := by
  intro i j hij
  obtain ⟨j, hj⟩ := j
  simp only [Fin.le_def] at hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    have hk_lt : k < n := by omega
    have hstep1 : μ ⟨k + 1, hj⟩ ≤ lam ⟨k, hk_lt⟩ := h.2 ⟨k, hk_lt⟩ hj
    have hstep2 : lam ⟨k, hk_lt⟩ ≤ μ ⟨k, hk_lt⟩ := h.1 ⟨k, hk_lt⟩
    have ih' : μ ⟨k, hk_lt⟩ ≤ μ i := ih hk_lt
    omega

/-- If `SnakeInterlaces μ lam`, then `lam` is weakly decreasing (`Antitone`). -/
theorem SnakeInterlaces.antitone_right {μ lam : Fin n → ℤ} (h : SnakeInterlaces μ lam) :
    Antitone lam := by
  intro i j hij
  obtain ⟨j, hj⟩ := j
  simp only [Fin.le_def] at hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih =>
    have hk_lt : k < n := by omega
    have hstep1 : lam ⟨k + 1, hj⟩ ≤ μ ⟨k + 1, hj⟩ := h.1 ⟨k + 1, hj⟩
    have hstep2 : μ ⟨k + 1, hj⟩ ≤ lam ⟨k, hk_lt⟩ := h.2 ⟨k, hk_lt⟩ hj
    have ih' : lam ⟨k, hk_lt⟩ ≤ lam i := ih hk_lt
    omega

/-- Adding a constant `c : ℤ` to both tuples preserves `SnakeInterlaces`. -/
theorem snakeInterlaces_add_const_iff (μ lam : Fin n → ℤ) (c : ℤ) :
    SnakeInterlaces (fun i ↦ μ i + c) (fun i ↦ lam i + c) ↔ SnakeInterlaces μ lam := by
  simp [snakeInterlaces_iff]

/-- Reversing and negating tuples swaps the two arguments of `SnakeInterlaces`. -/
theorem snakeInterlaces_rev_neg_iff (μ lam : Fin n → ℤ) :
    SnakeInterlaces (fun i ↦ -lam (Fin.rev i)) (fun i ↦ -μ (Fin.rev i)) ↔
      SnakeInterlaces μ lam := by
  simp only [snakeInterlaces_iff, neg_le_neg_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · simpa using h1 (Fin.rev i)
    · have hj_lt : n - 1 - ((i : ℕ) + 1) < n := by omega
      let j : Fin n := ⟨n - 1 - ((i : ℕ) + 1), hj_lt⟩
      have hj_succ : (j : ℕ) + 1 < n := by simp [j]; omega
      have hj_rev : Fin.rev j = ⟨(i : ℕ) + 1, hi⟩ := by
        ext; simp [j, Fin.val_rev]; omega
      have hj_succ_rev : Fin.rev ⟨(j : ℕ) + 1, hj_succ⟩ = i := by
        ext; simp [j, Fin.val_rev]; omega
      have hstep := h2 j hj_succ
      rwa [hj_rev, hj_succ_rev] at hstep
  · rintro ⟨h1, h2⟩
    refine ⟨fun i ↦ h1 (Fin.rev i), fun i hi ↦ ?_⟩
    have hj_succ : (Fin.rev ⟨(i : ℕ) + 1, hi⟩ : ℕ) + 1 < n := by
      simp [Fin.val_rev]; omega
    have hrev_eq : ⟨(Fin.rev ⟨(i : ℕ) + 1, hi⟩ : ℕ) + 1, hj_succ⟩ = Fin.rev i := by
      ext; simp [Fin.val_rev]; have := i.isLt; omega
    have hstep := h2 (Fin.rev ⟨(i : ℕ) + 1, hi⟩) hj_succ
    rwa [hrev_eq] at hstep

/-- On Young diagrams with at most `n` rows, `SnakeInterlaces` of row-length vectors coincides
with `YoungDiagram.InterlacedBy`. -/
theorem snakeInterlaces_of_youngDiagram_iff (μD νD : YoungDiagram)
    (hμ : μD.colLen 0 ≤ n) (hν : νD.colLen 0 ≤ n) :
    SnakeInterlaces (fun i : Fin n ↦ (μD.rowLen i : ℤ)) (fun i : Fin n ↦ (νD.rowLen i : ℤ)) ↔
      μD.InterlacedBy νD := by
  simp only [snakeInterlaces_iff, YoungDiagram.interlacedBy_iff]
  constructor
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i < n
    · refine ⟨?_, Int.ofNat_le.mp (h1 ⟨i, hi⟩)⟩
      by_cases hi1 : i + 1 < n
      · exact Int.ofNat_le.mp (h2 ⟨i, hi⟩ hi1)
      · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hμ.trans (by omega))]
        exact Nat.zero_le _
    · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hμ.trans (by omega)),
        YoungDiagram.rowLen_eq_zero_iff.mpr (hν.trans (by omega))]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · intro h
    exact ⟨fun i ↦ Int.ofNat_le.mpr (h i).2, fun i _ ↦ Int.ofNat_le.mpr (h i).1⟩

/-- Explicit finite index set for the `+`-Pieri expansion
`hPlusLaurent n R k * schurLaurent n R lam`: all tuples `μ : Fin n → ℤ` satisfying
`SnakeInterlaces μ lam` and `∑ i, μ i = ∑ i, lam i + k`. -/
noncomputable def pieriPlusFinset (lam : Fin n → ℤ) (k : ℤ) : Finset (Fin n → ℤ) := by
  classical
  exact (Fintype.piFinset fun i : Fin n ↦ Finset.Icc (lam i) (lam i + k)).filter
    fun μ ↦ SnakeInterlaces μ lam ∧ ∑ i : Fin n, μ i = ∑ i : Fin n, lam i + k

/-- Membership characterization for `pieriPlusFinset`. -/
@[simp]
theorem mem_pieriPlusFinset {lam μ : Fin n → ℤ} {k : ℤ} :
    μ ∈ pieriPlusFinset lam k ↔
      SnakeInterlaces μ lam ∧ ∑ i : Fin n, μ i = ∑ i : Fin n, lam i + k := by
  classical
  rw [pieriPlusFinset, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun ⟨hsnake, hsum⟩ ↦ ⟨fun j ↦ Finset.mem_Icc.mpr ⟨hsnake.1 j, ?_⟩,
    hsnake, hsum⟩⟩
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℤ) ≤ μ i - lam i := fun i _ ↦ by
    have := hsnake.1 i; omega
  have hsingle : μ j - lam j ≤ ∑ i : Fin n, (μ i - lam i) :=
    Finset.single_le_sum hnonneg (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib, hsum] at hsingle
  omega

/-- Explicit finite index set for the `-`-Pieri expansion
`hMinusLaurent n R k * schurLaurent n R lam`: all tuples `μ : Fin n → ℤ` satisfying
`SnakeInterlaces lam μ` and `∑ i, lam i - ∑ i, μ i = k`. -/
noncomputable def pieriMinusFinset (lam : Fin n → ℤ) (k : ℤ) : Finset (Fin n → ℤ) := by
  classical
  exact (Fintype.piFinset fun i : Fin n ↦ Finset.Icc (lam i - k) (lam i)).filter
    fun μ ↦ SnakeInterlaces lam μ ∧ ∑ i : Fin n, lam i - ∑ i : Fin n, μ i = k

/-- Membership characterization for `pieriMinusFinset`. -/
@[simp]
theorem mem_pieriMinusFinset {lam μ : Fin n → ℤ} {k : ℤ} :
    μ ∈ pieriMinusFinset lam k ↔
      SnakeInterlaces lam μ ∧ ∑ i : Fin n, lam i - ∑ i : Fin n, μ i = k := by
  classical
  rw [pieriMinusFinset, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun ⟨hsnake, hsum⟩ ↦ ⟨fun j ↦ Finset.mem_Icc.mpr ⟨?_, hsnake.1 j⟩,
    hsnake, hsum⟩⟩
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), (0 : ℤ) ≤ lam i - μ i := fun i _ ↦ by
    have := hsnake.1 i; omega
  have hsingle : lam j - μ j ≤ ∑ i : Fin n, (lam i - μ i) :=
    Finset.single_le_sum hnonneg (Finset.mem_univ j)
  rw [Finset.sum_sub_distrib, hsum] at hsingle
  omega

/-! ### Extended Pieri Rules -/

private theorem sum_neg_rev (μ : Fin n → ℤ) : ∑ i : Fin n, -μ (Fin.rev i) = -∑ i : Fin n, μ i := by
  rw [Finset.sum_neg_distrib]
  congr 1
  exact Fintype.sum_equiv Fin.revPerm _ _ fun _ ↦ rfl

/-- **Extended `+`-Pieri rule**: for any weakly decreasing `lam : Fin n → ℤ` and any `k : ℤ`,
`hPlusLaurent n R k * schurLaurent n R lam = ∑ μ ∈ pieriPlusFinset lam k, schurLaurent n R μ`. -/
theorem hPlusLaurent_mul_schurLaurent {lam : Fin n → ℤ} (hlam : Antitone lam) (k : ℤ) :
    hPlusLaurent n R k * schurLaurent n R lam =
      ∑ μ ∈ pieriPlusFinset lam k, schurLaurent n R μ := by
  classical
  by_cases hk : k < 0
  · rw [hPlusLaurent_of_neg hk, zero_mul]
    have hemp : pieriPlusFinset lam k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro μ hμ
      obtain ⟨hsnake, hsum⟩ := mem_pieriPlusFinset.mp hμ
      have hle : ∑ i : Fin n, lam i ≤ ∑ i : Fin n, μ i :=
        Finset.sum_le_sum fun i _ ↦ hsnake.1 i
      omega
    rw [hemp, Finset.sum_empty]
  · push Not at hk
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · by_cases hk0 : k = 0
      · subst hk0
        have huniv : pieriPlusFinset lam 0 = {lam} := by
          ext μ
          simp [Subsingleton.elim μ lam, snakeInterlaces_iff]
        rw [hPlusLaurent_zero, one_mul, huniv, Finset.sum_singleton]
      · have hemp : pieriPlusFinset lam k = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro μ hμ
          have hsum := (mem_pieriPlusFinset.mp hμ).2
          simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hsum
          exact hk0 hsum.symm
        rw [hPlusLaurent_of_nonneg hk, hsymmLaurent_def,
          show (Finset.univ : Finset (Fin 0)) = ∅ from rfl, hsymmFinset_empty,
          ite_eq_right hk0, zero_mul, hemp, Finset.sum_empty]
    · let last : Fin n := ⟨n - 1, by omega⟩
      let p : ℕ := (-lam last).toNat
      have hnonneg : ∀ i : Fin n, 0 ≤ lam i + (p : ℤ) := fun i ↦ by
        have hi_le : (i : ℕ) ≤ (last : ℕ) := by dsimp [last]; have := i.isLt; omega
        have hle : lam last ≤ lam i := hlam (Fin.le_def.mpr hi_le)
        omega
      let f : Fin n → ℕ := fun i ↦ (lam i + (p : ℤ)).toNat
      have hf_anti : Antitone f := fun i j hij ↦ by
        have hle := hlam hij
        dsimp only [f]
        omega
      let ν : YoungDiagram := YoungDiagram.ofRowLensFin f hf_anti
      have hν_col : ν.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le f hf_anti
      have hν_row : ∀ i : Fin n, (ν.rowLen i : ℤ) = lam i + (p : ℤ) := fun i ↦ by
        rw [YoungDiagram.rowLen_ofRowLensFin]
        exact Int.toNat_of_nonneg (hnonneg i)
      have hν_card : (ν.card : ℤ) = ∑ i : Fin n, (lam i + (p : ℤ)) := by
        rw [YoungDiagram.card_ofRowLensFin f hf_anti, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hnonneg i)
      have hpieri := congrArg (toLaurentAlgHom (R := R) (n := n))
        (hsymm_mul_diagramSchurPoly (R := R) (N := n) ν k.toNat)
      rw [map_mul, map_sum] at hpieri
      have hlhs : toLaurentAlgHom (MvPolynomial.hsymm (Fin n) R k.toNat) *
          toLaurentAlgHom (diagramSchurPoly n R ν) =
          hPlusLaurent n R k *
            ((∏ i : Fin n, laurentVar (R := R) i (p : ℤ)) * schurLaurent n R lam) := by
        rw [← hsymmInt_of_nonneg hk, ← hPlusLaurent_def, ← schurLaurent_of_youngDiagram ν hν_col,
          show (fun i : Fin n ↦ (ν.rowLen i : ℤ)) = fun i : Fin n ↦ lam i + (p : ℤ) from
            funext hν_row,
          schurLaurent_add_const]
      have hrhs_filter :
          (∑ μ : (ν.card + k.toNat).Partition with (YoungDiagram.ofPartition μ).InterlacedBy ν,
            toLaurentAlgHom (diagramSchurPoly n R (YoungDiagram.ofPartition μ))) =
            ∑ μ ∈ Finset.univ.filter (fun μ : (ν.card + k.toNat).Partition ↦
              (YoungDiagram.ofPartition μ).InterlacedBy ν ∧
                (YoungDiagram.ofPartition μ).colLen 0 ≤ n),
              schurLaurent n R (fun i : Fin n ↦ ((YoungDiagram.ofPartition μ).rowLen i : ℤ)) := by
        rw [← Finset.sum_filter_of_ne (p := fun μ : (ν.card + k.toNat).Partition ↦
          (YoungDiagram.ofPartition μ).colLen 0 ≤ n) fun μ _ hcol ↦ by
            by_contra hlt
            exact hcol (by rw [diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hlt), map_zero])]
        rw [Finset.filter_filter]
        refine Finset.sum_congr rfl fun μ hμ ↦ ?_
        exact (schurLaurent_of_youngDiagram _ (Finset.mem_filter.mp hμ).2.2).symm
      have hrhs_bij :
          (∑ μ ∈ Finset.univ.filter (fun μ : (ν.card + k.toNat).Partition ↦
            (YoungDiagram.ofPartition μ).InterlacedBy ν ∧
              (YoungDiagram.ofPartition μ).colLen 0 ≤ n),
            schurLaurent n R (fun i : Fin n ↦ ((YoungDiagram.ofPartition μ).rowLen i : ℤ))) =
            ∑ μ ∈ pieriPlusFinset (fun i ↦ lam i + (p : ℤ)) k, schurLaurent n R μ := by
        refine Finset.sum_bij (fun μ _ i ↦ ((YoungDiagram.ofPartition μ).rowLen i : ℤ))
          ?_ ?_ ?_ fun _ _ ↦ rfl
        · intro μ hμ
          obtain ⟨hint, hcol⟩ := (Finset.mem_filter.mp hμ).2
          rw [mem_pieriPlusFinset]
          refine ⟨?_, ?_⟩
          · have hs := (snakeInterlaces_of_youngDiagram_iff _ ν hcol hν_col).mpr hint
            simpa only [funext hν_row] using hs
          · have hcard : (YoungDiagram.ofPartition μ).card =
                ∑ i : Fin n, (YoungDiagram.ofPartition μ).rowLen i := by
              rw [YoungDiagram.card_eq_sum_range_rowLen _ hcol, ← Fin.sum_univ_eq_sum_range]
            have htot : ((YoungDiagram.ofPartition μ).card : ℤ) =
                (ν.card : ℤ) + (k.toNat : ℤ) := by
              rw [YoungDiagram.card_ofPartition]; push_cast; rfl
            rw [hcard, Nat.cast_sum] at htot
            omega
        · intro μ₁ hμ₁ μ₂ hμ₂ heq
          have hcol1 := (Finset.mem_filter.mp hμ₁).2.2
          have hcol2 := (Finset.mem_filter.mp hμ₂).2.2
          refine YoungDiagram.ofPartition_injective
            (YoungDiagram.rowLen_injective (funext fun i ↦ ?_))
          by_cases hi : i < n
          · exact Int.ofNat.inj (congrFun heq ⟨i, hi⟩)
          · rw [YoungDiagram.rowLen_eq_zero_iff.mpr (hcol1.trans (by omega)),
              YoungDiagram.rowLen_eq_zero_iff.mpr (hcol2.trans (by omega))]
        · intro μ hμ
          obtain ⟨hsnake, hsum⟩ := mem_pieriPlusFinset.mp hμ
          have hμ_nonneg : ∀ i : Fin n, 0 ≤ μ i := fun i ↦
            (hnonneg i).trans (hsnake.1 i)
          let g : Fin n → ℕ := fun i ↦ (μ i).toNat
          have hg_anti : Antitone g := fun i j hij ↦ by
            have hle := hsnake.antitone_left hij
            dsimp only [g]
            omega
          let μD := YoungDiagram.ofRowLensFin g hg_anti
          have hμD_col : μD.colLen 0 ≤ n := YoungDiagram.colLen_zero_ofRowLensFin_le g hg_anti
          have hμD_row : ∀ i : Fin n, (μD.rowLen i : ℤ) = μ i := fun i ↦ by
            rw [YoungDiagram.rowLen_ofRowLensFin]
            exact Int.toNat_of_nonneg (hμ_nonneg i)
          have hμD_card : μD.card = ν.card + k.toNat := by
            have hc : (μD.card : ℤ) = ∑ i : Fin n, μ i := by
              rw [YoungDiagram.card_ofRowLensFin g hg_anti, Nat.cast_sum]
              exact Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hμ_nonneg i)
            omega
          refine ⟨μD.toPartition hμD_card, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · rw [YoungDiagram.ofPartition_toPartition]
            refine (snakeInterlaces_of_youngDiagram_iff μD ν hμD_col hν_col).mp ?_
            simpa only [funext hμD_row, funext hν_row] using hsnake
          · rwa [YoungDiagram.ofPartition_toPartition]
          · ext i
            rw [YoungDiagram.ofPartition_toPartition]
            exact hμD_row i
      have hrhs_unshift :
          (∑ μ ∈ pieriPlusFinset (fun i ↦ lam i + (p : ℤ)) k, schurLaurent n R μ) =
            (∏ i : Fin n, laurentVar (R := R) i (p : ℤ)) *
              ∑ μ ∈ pieriPlusFinset lam k, schurLaurent n R μ := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun μ i ↦ μ i - (p : ℤ)) (fun μ i ↦ μ i + (p : ℤ))
          (fun μ hμ ↦ ?_) (fun μ hμ ↦ ?_) (fun μ _ ↦ funext fun i ↦ by ring)
          (fun μ _ ↦ funext fun i ↦ by ring) (fun μ _ ↦ ?_)
        · obtain ⟨hsnake, hsum⟩ := mem_pieriPlusFinset.mp hμ
          rw [mem_pieriPlusFinset]
          have hshifted : SnakeInterlaces (fun i ↦ μ i + -(p : ℤ))
              (fun i ↦ (lam i + (p : ℤ)) + -(p : ℤ)) :=
            (snakeInterlaces_add_const_iff _ _ (-(p : ℤ))).mpr hsnake
          refine ⟨by simpa only [← sub_eq_add_neg, add_sub_cancel_right] using hshifted, ?_⟩
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul] at hsum
          omega
        · obtain ⟨hsnake, hsum⟩ := mem_pieriPlusFinset.mp hμ
          rw [mem_pieriPlusFinset]
          refine ⟨(snakeInterlaces_add_const_iff _ _ (p : ℤ)).mpr hsnake, ?_⟩
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          omega
        · rw [← schurLaurent_add_const]
          congr 1
          ext i
          ring
      rw [hlhs, hrhs_filter, hrhs_bij, hrhs_unshift] at hpieri
      have hinv : (∏ i : Fin n, laurentVar (R := R) i (-(p : ℤ))) *
          (∏ i : Fin n, laurentVar (R := R) i (p : ℤ)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ ↦ laurentVar_neg_mul_self i (p : ℤ)
      calc hPlusLaurent n R k * schurLaurent n R lam
          = hPlusLaurent n R k *
              (((∏ i : Fin n, laurentVar (R := R) i (-(p : ℤ))) *
                (∏ i : Fin n, laurentVar (R := R) i (p : ℤ))) * schurLaurent n R lam) := by
            rw [hinv, one_mul]
        _ = (∏ i : Fin n, laurentVar (R := R) i (-(p : ℤ))) *
              (hPlusLaurent n R k *
                ((∏ i : Fin n, laurentVar (R := R) i (p : ℤ)) * schurLaurent n R lam)) := by
            ring
        _ = (∏ i : Fin n, laurentVar (R := R) i (-(p : ℤ))) *
              ((∏ i : Fin n, laurentVar (R := R) i (p : ℤ)) *
                ∑ μ ∈ pieriPlusFinset lam k, schurLaurent n R μ) := by rw [hpieri]
        _ = ((∏ i : Fin n, laurentVar (R := R) i (-(p : ℤ))) *
              (∏ i : Fin n, laurentVar (R := R) i (p : ℤ))) *
              ∑ μ ∈ pieriPlusFinset lam k, schurLaurent n R μ := by ring
        _ = ∑ μ ∈ pieriPlusFinset lam k, schurLaurent n R μ := by rw [hinv, one_mul]

/-- **Extended `-`-Pieri rule**: for any weakly decreasing `lam : Fin n → ℤ` and any `k : ℤ`,
`hMinusLaurent n R k * schurLaurent n R lam = ∑ μ ∈ pieriMinusFinset lam k, schurLaurent n R μ`. -/
theorem hMinusLaurent_mul_schurLaurent {lam : Fin n → ℤ} (hlam : Antitone lam) (k : ℤ) :
    hMinusLaurent n R k * schurLaurent n R lam =
      ∑ μ ∈ pieriMinusFinset lam k, schurLaurent n R μ := by
  let lam' : Fin n → ℤ := fun i ↦ -lam (Fin.rev i)
  have hlam' : Antitone lam' := fun i j hij ↦
    neg_le_neg (hlam (Fin.rev_le_rev.mpr hij))
  have hplus := congrArg (invertLaurent (R := R) (n := n))
    (hPlusLaurent_mul_schurLaurent (R := R) hlam' k)
  rw [map_mul, invertLaurent_hPlusLaurent, invertLaurent_schurLaurent, map_sum] at hplus
  have hrev_lam : (fun i : Fin n ↦ -lam' (Fin.rev i)) = lam := funext fun i ↦ by
    dsimp only [lam']; simp
  rw [hrev_lam] at hplus
  rw [hplus]
  refine Finset.sum_nbij' (fun μ i ↦ -μ (Fin.rev i)) (fun μ i ↦ -μ (Fin.rev i))
    (fun μ hμ ↦ ?_) (fun μ hμ ↦ ?_) (fun μ _ ↦ funext fun i ↦ by simp)
    (fun μ _ ↦ funext fun i ↦ by simp) (fun μ _ ↦ invertLaurent_schurLaurent μ)
  · obtain ⟨hsnake, hsum⟩ := mem_pieriPlusFinset.mp hμ
    rw [mem_pieriMinusFinset]
    refine ⟨?_, ?_⟩
    · rw [← snakeInterlaces_rev_neg_iff]
      convert hsnake using 1
      ext i
      simp
    · have h1 := sum_neg_rev μ
      have h2 : ∑ i : Fin n, lam' i = -∑ i : Fin n, lam i := sum_neg_rev lam
      omega
  · obtain ⟨hsnake, hsum⟩ := mem_pieriMinusFinset.mp hμ
    rw [mem_pieriPlusFinset]
    refine ⟨(snakeInterlaces_rev_neg_iff lam μ).mpr hsnake, ?_⟩
    have h1 := sum_neg_rev μ
    have h2 : ∑ i : Fin n, lam' i = -∑ i : Fin n, lam i := sum_neg_rev lam
    omega

/-! ### Linear Independence of Extended Schur Laurent Polynomials -/

private theorem strictAnti_schurBeta {lam : Fin n → ℤ} (hlam : Antitone lam) :
    StrictAnti (schurBeta lam) := by
  intro i j hij
  have hle : lam j ≤ lam i := hlam hij.le
  have hj := j.isLt
  have hij_nat : (i : ℕ) < (j : ℕ) := hij
  simp only [schurBeta_apply]
  omega

private theorem coeff_antisymmetrizer_prod_schurBeta {lam₀ lam : Fin n → ℤ}
    (hlam₀ : Antitone lam₀) (hlam : Antitone lam) :
    (antisymmetrizer (∏ i : Fin n, laurentVar (R := R) i (schurBeta lam i))).coeff
        (Finsupp.equivFunOnFinite.symm (schurBeta lam₀)) =
      if lam = lam₀ then 1 else 0 := by
  rw [antisymmetrizer_apply, AddMonoidAlgebra.coeff_sum, sum_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ • renameLaurent σ
        (∏ i : Fin n, laurentVar (R := R) i (schurBeta lam i))).coeff
          (Finsupp.equivFunOnFinite.symm (schurBeta lam₀)) =
        if schurBeta lam ∘ σ.symm = schurBeta lam₀ then ((Equiv.Perm.sign σ : ℤ) : R) else 0 := by
    intro σ
    have hren : renameLaurent σ (∏ i : Fin n, laurentVar (R := R) i (schurBeta lam i)) =
        AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm (schurBeta lam ∘ σ.symm))
          (1 : R) := by
      rw [map_prod]
      simp_rw [renameLaurent_laurentVar]
      rw [← Equiv.prod_comp σ.symm fun j ↦ laurentVar (R := R) (σ j) (schurBeta lam j)]
      simp_rw [Equiv.apply_symm_apply]
      exact prod_laurentVar (schurBeta lam ∘ σ.symm)
    rw [hren, Units.smul_def, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
      smul_apply, Finsupp.single_apply]
    simp only [Equiv.apply_eq_iff_eq, eq_comm (a := schurBeta lam₀)]
    split_ifs <;> simp
  simp_rw [hterm]
  split_ifs with heq
  · subst heq
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · have hcomp : schurBeta lam ∘ (1 : Equiv.Perm (Fin n)).symm = schurBeta lam := rfl
      simp [hcomp]
    · intro σ _ hne
      refine ite_eq_right fun hσ ↦ False.elim (hne ?_)
      have h1 : StrictAnti (schurBeta lam ∘ (1 : Equiv.Perm (Fin n))) :=
        strictAnti_schurBeta hlam
      have h2 : StrictAnti (schurBeta lam ∘ σ.symm) := by
        rw [hσ]; exact strictAnti_schurBeta hlam
      exact inv_eq_one.mp (StrictAnti.perm_eq h2 h1)
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun σ _ ↦ ite_eq_right fun hσ ↦ False.elim (heq ?_)
    have h1 : StrictAnti (schurBeta lam₀ ∘ (1 : Equiv.Perm (Fin n))) :=
      strictAnti_schurBeta hlam₀
    have h2 : StrictAnti (schurBeta lam₀ ∘ σ) := by
      have heq_comp : schurBeta lam₀ ∘ σ = schurBeta lam := by
        ext i; have := congrFun hσ (σ i); simpa using this.symm
      rw [heq_comp]; exact strictAnti_schurBeta hlam
    have hσ1 : σ = 1 := StrictAnti.perm_eq h2 h1
    subst hσ1
    ext i
    have hβ := congrFun hσ i
    have h1i : (1 : Equiv.Perm (Fin n)).symm i = i := rfl
    rw [Function.comp_apply, h1i, schurBeta_apply, schurBeta_apply] at hβ
    omega

/-- **Linear independence of extended Schur Laurent polynomials**: over any commutative ring `R`,
the family `(schurLaurent n R lam)` indexed by weakly decreasing `lam : Fin n → ℤ` is
`R`-linearly independent in `AddMonoidAlgebra R (Fin n →₀ ℤ)`. -/
theorem linearIndependent_schurLaurent :
    LinearIndependent R fun lam : {lam : Fin n → ℤ // Antitone lam} ↦ schurLaurent n R lam.val := by
  rw [linearIndependent_iff']
  intro s c hsum lam₀ hlam₀
  let V : AddMonoidAlgebra R (Fin n →₀ ℤ) :=
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (laurentVar (R := R) i 1 - laurentVar j 1)
  have hmul := congrArg (fun x ↦ x * V) hsum
  rw [Finset.sum_mul, zero_mul] at hmul
  have hcoeff := congrArg (fun f : AddMonoidAlgebra R (Fin n →₀ ℤ) ↦
    f.coeff (Finsupp.equivFunOnFinite.symm (schurBeta lam₀.val))) hmul
  rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_sum, sum_apply,
    zero_apply] at hcoeff
  have hstep : ∀ lam ∈ s,
      ((c lam • schurLaurent n R lam.val) * V).coeff
          (Finsupp.equivFunOnFinite.symm (schurBeta lam₀.val)) =
        if lam = lam₀ then c lam else 0 := by
    intro lam _
    rw [smul_mul_assoc, schurLaurent_mul_vandermonde, AddMonoidAlgebra.coeff_smul,
      smul_apply, coeff_antisymmetrizer_prod_schurBeta lam₀.property lam.property,
          smul_eq_mul]
    by_cases heq : lam = lam₀
    · have h1 : lam.val = lam₀.val := congrArg Subtype.val heq
      rw [ite_eq_left heq, ite_eq_left h1, mul_one]
    · have h1 : lam.val ≠ lam₀.val := fun h ↦ heq (Subtype.ext h)
      rw [ite_eq_right heq, ite_eq_right h1, mul_zero]
  rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq', ite_eq_left hlam₀] at hcoeff
  exact hcoeff

/-! ### Non-Vacuity and Sharpness Witnesses -/

private theorem antitone_two {a b : ℤ} (hab : b ≤ a) : Antitone (![a, b] : Fin 2 → ℤ) :=
  fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hab
    · exact absurd hij (by decide)
    · exact le_rfl

private theorem snakeInterlaces_two {a b c d : ℤ} (h0 : c ≤ a) (h1 : d ≤ b) (h2 : b ≤ c) :
    SnakeInterlaces (![a, b] : Fin 2 → ℤ) (![c, d] : Fin 2 → ℤ) := by
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i
    · exact h2
    · simp at hi

private theorem linearIndependent_two_ne_zero [Nontrivial R] {a b : Fin 2 → ℤ} (ha : Antitone a)
    (hb : Antitone b) (hab : a ≠ b) : schurLaurent 2 R a + schurLaurent 2 R b ≠ 0 := by
  intro hzero
  let sa : {lam : Fin 2 → ℤ // Antitone lam} := ⟨a, ha⟩
  let sb : {lam : Fin 2 → ℤ // Antitone lam} := ⟨b, hb⟩
  have hsab : sa ≠ sb := fun h ↦ hab (congrArg Subtype.val h)
  have hli := (linearIndependent_iff'.mp (linearIndependent_schurLaurent (n := 2) (R := R)))
    ({sa, sb} : Finset _) (fun _ ↦ 1) (by
      rw [Finset.sum_pair hsab, one_smul, one_smul]
      exact hzero) sa (Finset.mem_insert_self _ _)
  exact one_ne_zero hli

/-- Non-vacuity witness: explicit `+`- and `-`-Pieri expansions for the negative-part weight
`lam = ![0, -1]` in `2` variables, which are nonzero over any nontrivial commutative ring `R`. -/
theorem exists_pieri_neg_part_witness [Nontrivial R] :
    (hPlusLaurent 2 R 1 * schurLaurent 2 R ![0, -1] =
        schurLaurent 2 R ![1, -1] + schurLaurent 2 R ![0, 0] ∧
      hPlusLaurent 2 R 1 * schurLaurent 2 R ![0, -1] ≠ 0) ∧
    (hMinusLaurent 2 R 1 * schurLaurent 2 R ![0, -1] =
        schurLaurent 2 R ![0, -2] + schurLaurent 2 R ![-1, -1] ∧
      hMinusLaurent 2 R 1 * schurLaurent 2 R ![0, -1] ≠ 0) := by
  have hanti : Antitone (![0, -1] : Fin 2 → ℤ) := antitone_two (by decide)
  have hplus_set : pieriPlusFinset (![0, -1] : Fin 2 → ℤ) 1 = {![1, -1], ![0, 0]} := by
    ext μ
    simp only [mem_pieriPlusFinset, snakeInterlaces_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hsum⟩
      have h0 := h1 0
      have h1' := h1 1
      have h2' := h2 0 (by decide)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1' h2'
      have hμ1 : μ 1 = -1 ∨ μ 1 = 0 := by omega
      rcases hμ1 with h | h
      · left; ext i; fin_cases i <;> simp <;> omega
      · right; ext i; fin_cases i <;> simp <;> omega
    · rintro (rfl | rfl)
      · exact ⟨snakeInterlaces_two (by decide) (by decide) (by decide), by decide⟩
      · exact ⟨snakeInterlaces_two (by decide) (by decide) (by decide), by decide⟩
  have hminus_set : pieriMinusFinset (![0, -1] : Fin 2 → ℤ) 1 = {![0, -2], ![-1, -1]} := by
    ext μ
    simp only [mem_pieriMinusFinset, snakeInterlaces_iff, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, h2⟩, hsum⟩
      have h0 := h1 0
      have h1' := h1 1
      have h2' := h2 0 (by decide)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1' h2'
      have hμ0 : μ 0 = 0 ∨ μ 0 = -1 := by omega
      rcases hμ0 with h | h
      · left; ext i; fin_cases i <;> simp <;> omega
      · right; ext i; fin_cases i <;> simp <;> omega
    · rintro (rfl | rfl)
      · exact ⟨snakeInterlaces_two (by decide) (by decide) (by decide), by decide⟩
      · exact ⟨snakeInterlaces_two (by decide) (by decide) (by decide), by decide⟩
  have hplus_eq : hPlusLaurent 2 R 1 * schurLaurent 2 R ![0, -1] =
      schurLaurent 2 R ![1, -1] + schurLaurent 2 R ![0, 0] := by
    rw [hPlusLaurent_mul_schurLaurent hanti 1, hplus_set, Finset.sum_pair (by decide)]
  have hminus_eq : hMinusLaurent 2 R 1 * schurLaurent 2 R ![0, -1] =
      schurLaurent 2 R ![0, -2] + schurLaurent 2 R ![-1, -1] := by
    rw [hMinusLaurent_mul_schurLaurent hanti 1, hminus_set, Finset.sum_pair (by decide)]
  have hplus_ne : hPlusLaurent 2 R 1 * schurLaurent 2 R ![0, -1] ≠ 0 := by
    rw [hplus_eq]
    exact linearIndependent_two_ne_zero (antitone_two (by decide)) (antitone_two (by decide))
      (by decide)
  have hminus_ne : hMinusLaurent 2 R 1 * schurLaurent 2 R ![0, -1] ≠ 0 := by
    rw [hminus_eq]
    exact linearIndependent_two_ne_zero (antitone_two (by decide)) (antitone_two (by decide))
      (by decide)
  exact ⟨⟨hplus_eq, hplus_ne⟩, ⟨hminus_eq, hminus_ne⟩⟩

/-- Hypothesis-sharpness witness: `Antitone lam` cannot be dropped from
`hPlusLaurent_mul_schurLaurent` or `hMinusLaurent_mul_schurLaurent`. At `lam = ![0, 2]`,
`¬ Antitone lam`, both Pieri index sets are empty (giving RHS `0`), whereas the LHS products are
nonzero over any nontrivial commutative ring `R`. -/
theorem exists_pieri_antitone_sharpness_witness [Nontrivial R] :
    ¬ Antitone (![0, 2] : Fin 2 → ℤ) ∧
      hPlusLaurent 2 R 1 * schurLaurent 2 R ![0, 2] ≠
        ∑ μ ∈ pieriPlusFinset (![0, 2] : Fin 2 → ℤ) 1, schurLaurent 2 R μ ∧
      hMinusLaurent 2 R 1 * schurLaurent 2 R ![0, 2] ≠
        ∑ μ ∈ pieriMinusFinset (![0, 2] : Fin 2 → ℤ) 1, schurLaurent 2 R μ := by
  have hnot : ¬ Antitone (![0, 2] : Fin 2 → ℤ) := fun h ↦ by
    have := h (by decide : (0 : Fin 2) ≤ 1)
    simp at this
  have hp0 : pieriPlusFinset (![0, 2] : Fin 2 → ℤ) 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro μ hμ
    exact hnot (mem_pieriPlusFinset.mp hμ).1.antitone_right
  have hm0 : pieriMinusFinset (![0, 2] : Fin 2 → ℤ) 1 = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro μ hμ
    exact hnot (mem_pieriMinusFinset.mp hμ).1.antitone_left
  have hschur : schurLaurent 2 R ![0, 2] = -schurLaurent 2 R ![1, 1] := by
    have hβ : schurBeta (![0, 2] : Fin 2 → ℤ) =
        schurBeta (![1, 1] : Fin 2 → ℤ) ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext i; fin_cases i <;> decide
    rw [schurLaurent_of_schurBeta_comp_perm (Equiv.swap (0 : Fin 2) 1) hβ,
      Equiv.Perm.sign_swap (by decide), Units.smul_def, Units.val_neg, Units.val_one,
      neg_one_zsmul]
  have h11 : schurLaurent 2 R ![1, 1] = laurentVar 0 1 * laurentVar 1 1 := by
    have hshift := schurLaurent_add_const (R := R) (n := 2) (fun _ ↦ (0 : ℤ)) 1
    have hlam0 : (fun _ : Fin 2 ↦ (0 : ℤ)) =
        fun i : Fin 2 ↦ ((⊥ : YoungDiagram).rowLen i : ℤ) := by ext i; simp
    have hlam1 : (fun i : Fin 2 ↦ (0 : ℤ) + 1) = (![1, 1] : Fin 2 → ℤ) := by
      ext i; fin_cases i <;> rfl
    rw [hlam0, hlam1, schurLaurent_of_youngDiagram ⊥ (by simp), diagramSchurPoly_bot, map_one,
      mul_one, Fin.prod_univ_two] at hshift
    exact hshift
  have hplus_ne : hPlusLaurent 2 R 1 * schurLaurent 2 R ![0, 2] ≠
      ∑ μ ∈ pieriPlusFinset (![0, 2] : Fin 2 → ℤ) 1, schurLaurent 2 R μ := by
    rw [hp0, Finset.sum_empty, hschur, h11, mul_neg, neg_ne_zero]
    intro h0
    have hmul := congrArg
      (fun x ↦ x * (laurentVar (R := R) (1 : Fin 2) (-1) * laurentVar (0 : Fin 2) (-1))) h0
    have hunit : (laurentVar (R := R) (0 : Fin 2) 1 * laurentVar (1 : Fin 2) 1) *
        (laurentVar (R := R) (1 : Fin 2) (-1) * laurentVar (0 : Fin 2) (-1)) = 1 := by
      rw [mul_assoc, ← mul_assoc (laurentVar (R := R) (1 : Fin 2) 1), laurentVar_mul_neg_self,
        one_mul, laurentVar_mul_neg_self]
    rw [zero_mul, mul_assoc, hunit, mul_one] at hmul
    have h10 : hPlusLaurent 2 R 1 = schurLaurent 2 R ![1, 0] := by
      convert hPlusLaurent_eq_schurLaurent_single (R := R) (n := 2) (by decide) 1 using 2
      ext i; fin_cases i <;> rfl
    rw [h10] at hmul
    let s0 : {lam : Fin 2 → ℤ // Antitone lam} := ⟨![1, 0], antitone_two (by decide)⟩
    have hli := (linearIndependent_iff'.mp (linearIndependent_schurLaurent (n := 2) (R := R)))
      ({s0} : Finset _) (fun _ ↦ 1) (by rw [Finset.sum_singleton, one_smul]; exact hmul)
      s0 (Finset.mem_singleton_self _)
    exact one_ne_zero hli
  have hminus_ne : hMinusLaurent 2 R 1 * schurLaurent 2 R ![0, 2] ≠
      ∑ μ ∈ pieriMinusFinset (![0, 2] : Fin 2 → ℤ) 1, schurLaurent 2 R μ := by
    rw [hm0, Finset.sum_empty]
    intro h0
    have hinv := congrArg (invertLaurent (R := R) (n := 2)) h0
    rw [map_mul, invertLaurent_hMinusLaurent, invertLaurent_schurLaurent, map_zero] at hinv
    have hrev1 : (fun i : Fin 2 ↦ -((![0, 2] : Fin 2 → ℤ) (Fin.rev i))) = ![-2, 0] := by
      ext i; fin_cases i <;> rfl
    rw [hrev1] at hinv
    have hmul := congrArg (fun x ↦ (laurentVar (R := R) 0 2 * laurentVar 1 2) * x) hinv
    have hshift := schurLaurent_add_const (R := R) (n := 2) ![-2, 0] 2
    have hlam_eq : (fun i : Fin 2 ↦ (![-2, 0] : Fin 2 → ℤ) i + 2) = ![0, 2] := by
      ext i; fin_cases i <;> rfl
    rw [hlam_eq, Fin.prod_univ_two] at hshift
    rw [mul_zero, mul_left_comm, ← hshift] at hmul
    exact hplus_ne (by rw [hp0, Finset.sum_empty]; exact hmul)
  exact ⟨hnot, hplus_ne, hminus_ne⟩

end ExtendedSchur
