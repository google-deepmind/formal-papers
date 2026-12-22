module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Scheme
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Affine and Projective Schwartz–Zippel Bounds and Extremal Witnesses

Over a finite integral domain or finite field $L$, this module proves the arbitrary-index affine
Schwartz–Zippel bound $\lvert \{v \in L^\sigma : f(v) = 0\} \rvert \le \deg(f)\, q^{\lvert \sigma
\rvert - 1}$, the unconditional projective Schwartz–Zippel bound
$\lvert V_{\mathbb{P}}(F)(L) \rvert \le d \sum_{j = 0}^{n - 1} q^j$ (both on
`MvPolynomial.projectiveZeroSet` and on `TauCeti.AlgebraicGeometry.projectiveHypersurface`), and
extremal sharpness and emptiness witnesses: coordinate hyperplanes ($d = 1$, arbitrary $n$),
split binary forms on $\mathbb{P}^1(L)$ of arbitrary degree, and the empty norm quadric
$X_0^2 + X_0 X_1 + X_1^2$ over $\mathbb{Z}/2\mathbb{Z}$.

## Main declarations

- `MvPolynomial.natCard_affineZero_le_totalDegree_mul_pow`,
  `MvPolynomial.card_affineZero_le_totalDegree_mul_pow`,
  `MvPolynomial.IsHomogeneous.natCard_projectiveZeroSet_le`.
- `TauCeti.AlgebraicGeometry.projectiveHypersurface.numberOfRationalPoints_le`,
  `TauCeti.AlgebraicGeometry.projectiveHypersurface.numberOfRationalPoints_self_le`.
- `MvPolynomial.natCard_projectiveZeroSet_X_zero`,
  `MvPolynomial.nonempty_projectiveZeroSet_X_zero`,
  `MvPolynomial.splitBinaryForm`, `MvPolynomial.natCard_projectiveZeroSet_splitBinaryForm`,
  `MvPolynomial.binaryNormQuadric`, `MvPolynomial.projectiveZeroSet_binaryNormQuadric_zmodTwo`,
  `MvPolynomial.natCard_projectiveZeroSet_binaryNormQuadric_zmodTwo`,
  `MvPolynomial.exists_nonempty_and_exists_empty_projectiveZeroSet_zmodTwo`.
-/

public section

open AlgebraicGeometry MvPolynomial

/-! ### 1. Affine and projective Schwartz–Zippel bounds -/

namespace MvPolynomial

section SchwartzZippel

private lemma natCard_affineZero_fin_le {L : Type*} [CommRing L] [IsDomain L] [Fintype L]
    {m : ℕ} {g : MvPolynomial (Fin m) L} (hg : g ≠ 0) :
    Nat.card {w : Fin m → L // eval w g = 0} ≤ g.totalDegree * Fintype.card L ^ (m - 1) := by
  classical
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · have : IsEmpty (Fin m) := hm0 ▸ inferInstance
    rw [g.eq_C_of_isEmpty] at hg ⊢
    have hc : g.coeff 0 ≠ 0 := fun hc0 ↦ hg (by rw [hc0, map_zero])
    have hempty : IsEmpty {w : Fin m → L // eval w (C (g.coeff 0)) = 0} :=
      ⟨fun w ↦ hc (by simpa using w.property)⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hempty)]; exact Nat.zero_le _
  · have hq_pos : 0 < Fintype.card L := Fintype.card_pos
    have hpi : (Fintype.piFinset fun _ : Fin m ↦ (Finset.univ : Finset L)) = Finset.univ := by
      ext w; simp
    have hsz := schwartz_zippel_totalDegree hg (Finset.univ : Finset L)
    rw [hpi, Finset.card_univ] at hsz
    have hcard_finset : (Finset.univ.filter fun w : Fin m → L ↦ eval w g = 0).card =
        Nat.card {w : Fin m → L // eval w g = 0} := by
      rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
    rw [hcard_finset] at hsz
    have hq_rat : (0 : ℚ≥0) < (Fintype.card L : ℚ≥0) := Nat.cast_pos.mpr hq_pos
    have hqm_ne : ((Fintype.card L : ℚ≥0) ^ m) ≠ 0 := pow_ne_zero m hq_rat.ne'
    have hpow : (Fintype.card L : ℚ≥0) ^ m =
        (Fintype.card L : ℚ≥0) ^ (m - 1) * (Fintype.card L : ℚ≥0) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    have hmul := mul_le_mul_of_nonneg_right hsz (pow_nonneg hq_rat.le m)
    rw [div_mul_cancel₀ _ hqm_ne, hpow,
      div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hq_rat.ne'] at hmul
    exact_mod_cast hmul

/-- **Arbitrary-index `ℕ` affine Schwartz–Zippel bound (`Nat.card` form).** Over a finite integral
domain `L` (in particular any finite field) and any finite index type `σ`, every nonzero polynomial
`f ∈ L[X_α : α ∈ σ]` satisfies
`Nat.card {v : σ → L // eval v f = 0} ≤ f.totalDegree * Nat.card L ^ (Nat.card σ - 1)`. -/
theorem natCard_affineZero_le_totalDegree_mul_pow {L σ : Type*} [CommRing L] [IsDomain L]
    [Finite L] [Finite σ] {f : MvPolynomial σ L} (hf : f ≠ 0) :
    Nat.card {v : σ → L // eval v f = 0} ≤
      f.totalDegree * Nat.card L ^ (Nat.card σ - 1) := by
  have : Fintype L := Fintype.ofFinite L
  have : Fintype σ := Fintype.ofFinite σ
  have : DecidableEq σ := Classical.decEq σ
  obtain ⟨e⟩ := Fintype.truncEquivFin σ
  let g : MvPolynomial (Fin (Fintype.card σ)) L := rename e f
  have hg : g ≠ 0 := fun hg0 ↦ hf (rename_injective _ e.injective (hg0.trans (map_zero _).symm))
  have hdeg : g.totalDegree = f.totalDegree := totalDegree_renameEquiv e f
  have hcard_eq : Nat.card {v : σ → L // eval v f = 0} =
      Nat.card {w : Fin (Fintype.card σ) → L // eval w g = 0} :=
    Nat.card_congr
      { toFun := fun v ↦ ⟨v.val ∘ e.symm, by simp [g, eval_rename, Function.comp_def, v.property]⟩
        invFun := fun w ↦ ⟨w.val ∘ e, by
          have hw := w.property; simp only [g, eval_rename] at hw; simpa [Function.comp_def] using
              hw⟩
        left_inv := fun v ↦ Subtype.ext (_root_.funext fun i ↦ by simp)
        right_inv := fun w ↦ Subtype.ext (_root_.funext fun i ↦ by simp) }
  rw [hcard_eq, ← hdeg, ← Fintype.card_eq_nat_card (α := L), ← Fintype.card_eq_nat_card (α := σ)]
  exact natCard_affineZero_fin_le hg

/-- **Arbitrary-index `ℕ` affine Schwartz–Zippel bound (`Fintype.card` form).** Over a finite
integral domain `L` and finite index set `σ`, `Fintype.card {v : σ → L // eval v f = 0}` is at most
`f.totalDegree * Fintype.card L ^ (Fintype.card σ - 1)` for every `f ≠ 0`. -/
theorem card_affineZero_le_totalDegree_mul_pow {L σ : Type*} [CommRing L] [IsDomain L] [Fintype L]
    [DecidableEq L] [Fintype σ] [DecidableEq σ] {f : MvPolynomial σ L} (hf : f ≠ 0) :
    Fintype.card {v : σ → L // eval v f = 0} ≤
      f.totalDegree * Fintype.card L ^ (Fintype.card σ - 1) := by
  simpa only [Fintype.card_eq_nat_card] using natCard_affineZero_le_totalDegree_mul_pow hf

/-- **Projective Schwartz–Zippel bound.** For any finite field `L` and any nonzero homogeneous
polynomial `F ∈ L[X_0, …, X_n]` of degree `d`,
`Nat.card (F.projectiveZeroSet L) ≤ d * ∑ j ∈ Finset.range n, Nat.card L ^ j`. -/
theorem IsHomogeneous.natCard_projectiveZeroSet_le {L : Type*} [Field L] [Finite L]
    {n d : ℕ} {F : MvPolynomial (Fin (n + 1)) L} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    Nat.card (F.projectiveZeroSet L) ≤ d * ∑ j ∈ Finset.range n, Nat.card L ^ j := by
  induction n generalizing d with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.le_zero, Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨x, hx⟩ ↦ hF0 ?_⟩
    have hx0 : eval x.rep F = 0 := by simpa using (hF.mem_projectiveZeroSet_iff_aeval_rep x).mp hx
    have hx_ne : x.rep 0 ≠ 0 := fun h0 ↦
      x.rep_ne_zero (_root_.funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
    have hsingle : x.rep = (x.rep 0) • Pi.single (0 : Fin 1) (1 : L) := _root_.funext fun i ↦ by
      rw [Fin.eq_zero i]; simp
    have hval := hF.eval_smul (x.rep 0) (Pi.single (0 : Fin 1) (1 : L))
    rw [← hsingle, hx0] at hval
    have hev0 : eval (Pi.single 0 1) F = 0 :=
      (mul_eq_zero.mp hval.symm).resolve_left (pow_ne_zero d hx_ne)
    ext s
    by_cases hs : s = Finsupp.single 0 d
    · subst hs; rw [hF.coeff_single_eq_eval 0, hev0]; simp
    · have hdeg_ne : s.degree ≠ d := fun hdeg ↦ hs <| by
        ext i; rw [Fin.eq_zero i, Finsupp.single_eq_same]
        simpa [Finsupp.degree_eq_sum] using hdeg
      rw [hF.coeff_eq_zero hdeg_ne]; simp
  | succ m ih =>
    rw [hF.natCard_projectiveZeroSet_eq_add L 0]
    have h_dehom_ne : TauCeti.dehomogenize 0 F ≠ 0 := fun h0 ↦ hF0 <|
      TauCeti.dehomogenize_injOn (R := L) 0 d hF (isHomogeneous_zero _ _ d)
        (h0.trans (map_zero _).symm)
    by_cases hρ : TauCeti.restrictCoordZero 0 F = 0
    · obtain ⟨G, hFG⟩ := (TauCeti.restrictCoordZero_eq_zero_iff_X_dvd 0 F).mp hρ
      have hG0 : G ≠ 0 := right_ne_zero_of_mul (hFG ▸ hF0)
      have htot_eq : G.totalDegree + 1 = d := by
        have htot := hF.totalDegree hF0
        rw [hFG, totalDegree_mul_of_isDomain (X_ne_zero 0) hG0, totalDegree_X] at htot; omega
      have hd_pos : 0 < d := by omega
      have hG_hom : G.IsHomogeneous (d - 1) := by
        have hG1 := IsHomogeneous.of_mul_right (hFG ▸ hF) (X_ne_zero 0)
        rwa [show G.totalDegree = d - 1 by omega] at hG1
      have hdeg_le : (TauCeti.dehomogenize 0 F).totalDegree ≤ d - 1 := by
        rw [hFG, map_mul, TauCeti.dehomogenize_X, Fin.insertNth_apply_same, one_mul]
        exact (TauCeti.totalDegree_dehomogenize_le 0 G).trans (hG_hom.totalDegree hG0).le
      have haff : Nat.card {a : Fin (m + 1) → L //
          _root_.MvPolynomial.aeval a (TauCeti.dehomogenize 0 F) = 0} ≤
          (d - 1) * Nat.card L ^ m := by
        simpa [aeval_eq_eval, Nat.card_fin] using
          (natCard_affineZero_le_totalDegree_mul_pow h_dehom_ne).trans
            (Nat.mul_le_mul_right _ hdeg_le)
      have hinf : Nat.card ((TauCeti.restrictCoordZero 0 F).projectiveZeroSet L) =
          ∑ j ∈ Finset.range (m + 1), Nat.card L ^ j := by
        rw [hρ, projectiveZeroSet_zero, Nat.card_coe_set_eq, Set.ncard_univ,
          Projectivization.card_of_finrank L (Fin (m + 1) → L) (Module.finrank_fin_fun L)]
      calc
        Nat.card {a : Fin (m + 1) → L //
            _root_.MvPolynomial.aeval a (TauCeti.dehomogenize 0 F) = 0} +
            Nat.card ((TauCeti.restrictCoordZero 0 F).projectiveZeroSet L)
          ≤ (d - 1) * Nat.card L ^ m + ∑ j ∈ Finset.range (m + 1), Nat.card L ^ j :=
            Nat.add_le_add haff hinf.le
        _ = d * Nat.card L ^ m + ∑ j ∈ Finset.range m, Nat.card L ^ j := by
            rw [Finset.sum_range_succ]
            have hd1 : (d - 1) * Nat.card L ^ m + Nat.card L ^ m = d * Nat.card L ^ m := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel hd_pos]
            omega
        _ ≤ d * Nat.card L ^ m + d * ∑ j ∈ Finset.range m, Nat.card L ^ j :=
            Nat.add_le_add_left (by simpa using Nat.le_mul_of_pos_left _ hd_pos) _
        _ = d * ∑ j ∈ Finset.range (m + 1), Nat.card L ^ j := by
            rw [Finset.sum_range_succ, mul_add, add_comm]
    · have hdeg_le : (TauCeti.dehomogenize 0 F).totalDegree ≤ d :=
        (TauCeti.totalDegree_dehomogenize_le 0 F).trans (hF.totalDegree hF0).le
      have haff : Nat.card {a : Fin (m + 1) → L //
          _root_.MvPolynomial.aeval a (TauCeti.dehomogenize 0 F) = 0} ≤
          d * Nat.card L ^ m := by
        simpa [aeval_eq_eval, Nat.card_fin] using
          (natCard_affineZero_le_totalDegree_mul_pow h_dehom_ne).trans
            (Nat.mul_le_mul_right _ hdeg_le)
      calc
        Nat.card {a : Fin (m + 1) → L //
            _root_.MvPolynomial.aeval a (TauCeti.dehomogenize 0 F) = 0} +
            Nat.card ((TauCeti.restrictCoordZero 0 F).projectiveZeroSet L)
          ≤ d * Nat.card L ^ m + d * ∑ j ∈ Finset.range m, Nat.card L ^ j :=
            Nat.add_le_add haff (ih (hF.restrictCoordZero 0) hρ)
        _ = d * ∑ j ∈ Finset.range (m + 1), Nat.card L ^ j := by
            rw [Finset.sum_range_succ, mul_add, add_comm]

end SchwartzZippel
end MvPolynomial

namespace TauCeti.AlgebraicGeometry.projectiveHypersurface
universe u

/-- **Scheme-level projective Schwartz–Zippel bound.** For any finite field `L` over a commutative
ring `R` and homogeneous `G ∈ R[X_0, …, X_n]` of degree `d` with nonzero image in `L[X_0, …, X_n]`,
`(projectiveHypersurface hG ↘ Spec (.of R)).numberOfRationalPoints L ≤
  d * ∑ j ∈ Finset.range n, Nat.card L ^ j`. -/
theorem numberOfRationalPoints_le {R L : Type u} [CommRing R] [Field L] [Finite L] [Algebra R L]
    {n d : ℕ} {G : MvPolynomial (Fin (n + 1)) R} (hG : G.IsHomogeneous d)
    (hGL : MvPolynomial.map (algebraMap R L) G ≠ 0) :
    (projectiveHypersurface hG ↘ Spec (.of R)).numberOfRationalPoints L ≤
      d * ∑ j ∈ Finset.range n, Nat.card L ^ j := by
  rw [numberOfRationalPoints_eq_natCard_projectiveZeroSet hG L,
    ← projectiveZeroSet_algebraMap L G]
  exact (hG.map (algebraMap R L)).natCard_projectiveZeroSet_le hGL

/-- Over a finite field `L`, for any nonzero homogeneous `G ∈ L[X_0, …, X_n]` of degree `d`,
`(projectiveHypersurface hG ↘ Spec (.of L)).numberOfRationalPoints L ≤
  d * ∑ j ∈ Finset.range n, Nat.card L ^ j`. -/
theorem numberOfRationalPoints_self_le {L : Type u} [Field L] [Finite L] {n d : ℕ}
    {G : MvPolynomial (Fin (n + 1)) L} (hG : G.IsHomogeneous d) (hG0 : G ≠ 0) :
    (projectiveHypersurface hG ↘ Spec (.of L)).numberOfRationalPoints L ≤
      d * ∑ j ∈ Finset.range n, Nat.card L ^ j :=
  numberOfRationalPoints_le hG (by rwa [Algebra.algebraMap_self, MvPolynomial.map_id])

end TauCeti.AlgebraicGeometry.projectiveHypersurface

/-! ### 2. Extremal sharpness and emptiness witnesses -/

namespace MvPolynomial

section ExtremalWitnesses

/-- **Sharpness witness 1 (coordinate hyperplane, `d = 1`, `n ≥ 1`).** Over any finite field `L`,
`X 0 ∈ L[X_0, …, X_n]` achieves exact equality
`Nat.card ((X 0).projectiveZeroSet L) = ∑ j ∈ Finset.range n, Nat.card L ^ j`. -/
theorem natCard_projectiveZeroSet_X_zero (L : Type*) [Field L] [Finite L] (n : ℕ) :
    Nat.card ((X 0 : MvPolynomial (Fin (n + 1)) L).projectiveZeroSet L) =
      ∑ j ∈ Finset.range n, Nat.card L ^ j := by
  rw [(isHomogeneous_X L (0 : Fin (n + 1))).natCard_projectiveZeroSet_eq_add L 0]
  have h_aff : IsEmpty {a : Fin n → L //
      _root_.MvPolynomial.aeval a (TauCeti.dehomogenize 0 (X 0 : MvPolynomial (Fin (n + 1)) L)) =
        0} := ⟨fun ⟨_, ha⟩ ↦ one_ne_zero (α := L) (by simp at ha)⟩
  have h_inf : TauCeti.restrictCoordZero 0 (X 0 : MvPolynomial (Fin (n + 1)) L) = 0 := by simp
  rw [Nat.card_eq_zero.mpr (Or.inl h_aff), zero_add, h_inf, projectiveZeroSet_zero,
    Nat.card_coe_set_eq, Set.ncard_univ,
    Projectivization.card_of_finrank L (Fin n → L) (Module.finrank_fin_fun L)]

/-- For `n ≥ 1`, `(X 0 : MvPolynomial (Fin (n + 1)) L).projectiveZeroSet L` is nonempty. -/
theorem nonempty_projectiveZeroSet_X_zero (L : Type*) [Field L] {n : ℕ} (hn : 1 ≤ n) :
    ((X 0 : MvPolynomial (Fin (n + 1)) L).projectiveZeroSet L).Nonempty := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  let v : Fin (m + 2) → L := Pi.single (Fin.last (m + 1)) 1
  have hv : v ≠ 0 := fun h0 ↦
    one_ne_zero (α := L) (by simpa [v] using congr_fun h0 (Fin.last (m + 1)))
  exact ⟨Projectivization.mk L v hv,
    ((isHomogeneous_X L (0 : Fin (m + 2))).mem_projectiveZeroSet_mk_iff hv).mpr (by simp [v])⟩

/-- The homogeneous split binary form `∏ c ∈ S, (X 1 - C c * X 0) ∈ R[X_0, X_1]` associated to a
finite subset `S : Finset R`. -/
@[expose] noncomputable def splitBinaryForm {R : Type*} [CommRing R] (S : Finset R) :
    MvPolynomial (Fin 2) R := ∏ c ∈ S, (X 1 - C c * X 0)

/-- Unfolding formula for `MvPolynomial.splitBinaryForm`. -/
theorem splitBinaryForm_def {R : Type*} [CommRing R] (S : Finset R) :
    splitBinaryForm S = ∏ c ∈ S, (X 1 - C c * X 0) := rfl

@[simp, grind =] theorem splitBinaryForm_empty {R : Type*} [CommRing R] :
    splitBinaryForm (∅ : Finset R) = 1 := Finset.prod_empty

@[simp, grind =] theorem eval_splitBinaryForm {R : Type*} [CommRing R] (S : Finset R)
    (v : Fin 2 → R) : eval v (splitBinaryForm S) = ∏ c ∈ S, (v 1 - c * v 0) := by
  simp [splitBinaryForm_def]

@[simp, grind =] theorem aeval_splitBinaryForm {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (S : Finset R) (v : Fin 2 → A) :
    aeval v (splitBinaryForm S) = ∏ c ∈ S, (v 1 - algebraMap R A c * v 0) := by
  simp [splitBinaryForm_def]

/-- `splitBinaryForm S` is homogeneous of degree `S.card`. -/
theorem isHomogeneous_splitBinaryForm {R : Type*} [CommRing R] (S : Finset R) :
    (splitBinaryForm S).IsHomogeneous S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [splitBinaryForm_empty, Finset.card_empty]; exact isHomogeneous_one _ _
  | insert a T ha ih =>
    rw [splitBinaryForm_def, Finset.prod_insert ha, ← splitBinaryForm_def,
      Finset.card_insert_of_notMem ha, add_comm]
    exact ((isHomogeneous_X R (1 : Fin 2)).sub (isHomogeneous_C_mul_X a 0)).mul ih

/-- Over an integral domain `R`, `splitBinaryForm S` is nonzero. -/
theorem splitBinaryForm_ne_zero {R : Type*} [CommRing R] [IsDomain R] (S : Finset R) :
    splitBinaryForm S ≠ 0 := by
  rw [splitBinaryForm_def]
  refine Finset.prod_ne_zero_iff.mpr fun c _ h0 ↦ one_ne_zero (α := R) ?_
  have hev := congrArg (eval ![0, 1]) h0; simp at hev

/-- **Sharpness witness 2 (split binary form on `ℙ¹(L)`).** Over any field `L` and any finite
subset `S : Finset L`, `splitBinaryForm S` is homogeneous of degree `S.card` and achieves exact
equality `Nat.card ((splitBinaryForm S).projectiveZeroSet L) = S.card`. -/
theorem natCard_projectiveZeroSet_splitBinaryForm {L : Type*} [Field L] (S : Finset L) :
    Nat.card ((splitBinaryForm S).projectiveZeroSet L) = S.card := by
  let eStrat := (isHomogeneous_splitBinaryForm S).chartStratificationEquiv L 0
  have hρ : (TauCeti.restrictCoordZero 0 (splitBinaryForm S)).projectiveZeroSet L = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
    have hx0 := (((isHomogeneous_splitBinaryForm S).restrictCoordZero 0
      ).mem_projectiveZeroSet_iff_aeval_rep x).mp hx
    rw [TauCeti.aeval_restrictCoordZero, aeval_eq_eval, splitBinaryForm_def, map_prod] at hx0
    obtain ⟨c, _, hc0⟩ := Finset.prod_eq_zero_iff.mp hx0
    have hx1 : x.rep 0 ≠ 0 := fun h0 ↦
      x.rep_ne_zero (_root_.funext fun i ↦ by rw [Fin.eq_zero i]; exact h0)
    exact hx1 (by simpa [Fin.insertNth_zero] using hc0)
  have hempty : IsEmpty
      ((TauCeti.restrictCoordZero 0 (splitBinaryForm S)).projectiveZeroSet L) := by
    rw [hρ]; infer_instance
  let eChart : S ≃ {a : Fin 1 → L //
      _root_.MvPolynomial.aeval a (TauCeti.dehomogenize 0 (splitBinaryForm S)) = 0} :=
    { toFun := fun c ↦ ⟨fun _ ↦ c.val, by
        rw [TauCeti.aeval_dehomogenize, aeval_eq_eval, splitBinaryForm_def, map_prod]
        exact Finset.prod_eq_zero c.property (by simp)⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨a 0, by
        rw [TauCeti.aeval_dehomogenize, aeval_eq_eval, splitBinaryForm_def, map_prod] at ha
        obtain ⟨c, hcS, hc0⟩ := Finset.prod_eq_zero_iff.mp ha
        have hval : eval (Fin.insertNth (α := fun _ ↦ L) 0 1 a) (X 1 - C c * X 0) = a 0 - c := by
          simp
        rw [hval, sub_eq_zero] at hc0; rwa [hc0]⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (_root_.funext fun i ↦ by rw [Fin.eq_zero i]) }
  rw [← Nat.card_congr
    (((Equiv.sumEmpty S _).symm.trans (Equiv.sumCongr eChart (Equiv.refl _))).trans eStrat)]
  simp

/-- The binary quadratic norm form `X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 ∈ R[X_0, X_1]`. -/
@[expose]
noncomputable def binaryNormQuadric (R : Type*) [CommSemiring R] : MvPolynomial (Fin 2) R :=
  X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2

/-- Unfolding formula for `MvPolynomial.binaryNormQuadric`. -/
theorem binaryNormQuadric_def (R : Type*) [CommSemiring R] :
    binaryNormQuadric R = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2 := rfl

@[simp, grind =] theorem eval_binaryNormQuadric {R : Type*} [CommSemiring R] (v : Fin 2 → R) :
    eval v (binaryNormQuadric R) = v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2 := by
  simp [binaryNormQuadric_def]

@[simp, grind =] theorem aeval_binaryNormQuadric {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (v : Fin 2 → A) :
    aeval v (binaryNormQuadric R) = v 0 ^ 2 + v 0 * v 1 + v 1 ^ 2 := by
  simp [binaryNormQuadric_def]

/-- `binaryNormQuadric R` is homogeneous of degree `2`. -/
theorem isHomogeneous_binaryNormQuadric (R : Type*) [CommSemiring R] :
    (binaryNormQuadric R).IsHomogeneous 2 :=
  ((isHomogeneous_X_pow (R := R) (0 : Fin 2) 2).add
    ((isHomogeneous_X R (0 : Fin 2)).mul (isHomogeneous_X R (1 : Fin 2)))).add
    (isHomogeneous_X_pow 1 2)

/-- Over any nontrivial commutative semiring `R`, `binaryNormQuadric R` is nonzero. -/
theorem binaryNormQuadric_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] :
    binaryNormQuadric R ≠ 0 := fun h0 ↦ by
  have hev := congrArg (eval ![1, 0]) h0; simp [binaryNormQuadric_def] at hev

/-- **Emptiness witness (`L = ZMod 2`).** Over `ZMod 2`, the nonzero degree-`2` homogeneous norm
form `binaryNormQuadric (ZMod 2) = X 0 ^ 2 + X 0 * X 1 + X 1 ^ 2` has empty projective zero set. -/
@[simp] theorem projectiveZeroSet_binaryNormQuadric_zmodTwo :
    (binaryNormQuadric (ZMod 2)).projectiveZeroSet (ZMod 2) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  induction x using Projectivization.ind with | h v hv =>
  have hv0 : eval v (binaryNormQuadric (ZMod 2)) = 0 := by
    simpa using ((isHomogeneous_binaryNormQuadric (ZMod 2)).mem_projectiveZeroSet_mk_iff hv).mp hx
  rw [binaryNormQuadric_def, map_add, map_add, map_pow, map_pow, map_mul, eval_X, eval_X] at hv0
  have hcheck : ∀ a b : ZMod 2, a ^ 2 + a * b + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  obtain ⟨h0, h1⟩ := hcheck (v 0) (v 1) hv0
  exact hv (_root_.funext fun i ↦ by fin_cases i <;> assumption)

/-- Over `ZMod 2`, `binaryNormQuadric (ZMod 2)` has `0` projective zeros. -/
theorem natCard_projectiveZeroSet_binaryNormQuadric_zmodTwo :
    Nat.card ((binaryNormQuadric (ZMod 2)).projectiveZeroSet (ZMod 2)) = 0 := by simp

/-- Non-vacuity and non-tautology witness on the nontrivial projective line
`Projectivization (ZMod 2) (Fin 2 → ZMod 2)`: `X 0` has a nonempty projective zero set while the
nonzero homogeneous quadric `binaryNormQuadric (ZMod 2)` has an empty projective zero set. -/
theorem exists_nonempty_and_exists_empty_projectiveZeroSet_zmodTwo :
    (∃ F : MvPolynomial (Fin 2) (ZMod 2), F ≠ 0 ∧ F.IsHomogeneous 1 ∧
      (F.projectiveZeroSet (ZMod 2)).Nonempty) ∧
    (∃ Q : MvPolynomial (Fin 2) (ZMod 2), Q ≠ 0 ∧ Q.IsHomogeneous 2 ∧
      Q.projectiveZeroSet (ZMod 2) = ∅) :=
  ⟨⟨X 0, X_ne_zero 0, isHomogeneous_X _ 0, nonempty_projectiveZeroSet_X_zero (ZMod 2) le_rfl⟩,
    ⟨binaryNormQuadric (ZMod 2), binaryNormQuadric_ne_zero (ZMod 2),
      isHomogeneous_binaryNormQuadric (ZMod 2), projectiveZeroSet_binaryNormQuadric_zmodTwo⟩⟩

end ExtremalWitnesses
end MvPolynomial
