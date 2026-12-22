module

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.InformationTheory.Coding.RankMetric
public import PaperLib.LinearAlgebra.SesquilinearForm.SigmaHermitian

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Index

/-!
# Hermitian Form Fiber Counts, Additive Characters, and Linear Rank-Distance Bounds

This module develops the finite-field counting and additive-character theory of $\sigma$-Hermitian
matrices $H_n(\mathbb{F}_{q^2}) = \mathrm{hermitianAddSubgroup}\,\sigma\,(\mathrm{Fin}\,n)$
associated with a quadratic finite-field involution $\sigma : E \to+* E$
(`FiniteField.IsQuadraticInvolution σ`), building on
`PaperLib.FieldTheory.Finite.QuadraticInvolution` and
`PaperLib.LinearAlgebra.SesquilinearForm.SigmaHermitian`:

1. **Hermitian form fiber counts $N_h(a)$**:
   - `hermitianFiberCount σ h a`: the cardinality $\#\{w \in E^n \mid h(w) = a\}$, where
     $h(w) = \sigma(w) \cdot (h w) \in F = \mathrm{Fix}(\sigma)$.
   - Congruence invariance (`hermitianFiberCount_sigmaCongruence_of_isUnit`) and reduction to the
     canonical diagonal projector `Matrix.canonicalHermitianProj E n k` via
     `Matrix.exists_sigmaCongruence_eq_canonicalHermitianProj`.
   - Exact closed-form formulas in `ℤ` (**Lemma 3**): for $h \in H_n(E, \sigma)$ of rank $k$ over
     $E$ with $q = |\mathrm{Fix}(\sigma)|$,
     $$q \cdot N_h(0) = q^{2n - k}(q^k + (-1)^k (q - 1)), \qquad
       q \cdot N_h(a) = q^{2n - k}(q^k - (-1)^k) \quad (a \ne 0),$$
     and $N_h(0) = q^{2n - k - 1}(q^k + (-1)^k (q - 1))$,
     $N_h(a) = q^{2n - k - 1}(q^k - (-1)^k)$ (for $n \ge 1$).
2. **Additive characters $\chi_w$ and $\chi = \sum_w \chi_w$**:
   - Using the canonical primitive additive character `AddChar.FiniteField.stdAddChar` on the fixed
     field $F = \mathrm{Fix}(\sigma)$ (`σ.eqLocusField (RingHom.id E)`):
     - `hermitianPointChar σ w`: the linear additive character
       $H_n(E, \sigma) \to \mathbb{C}$, $h \mapsto \psi(h(w))$.
     - `hermitianTotalChar σ`: the character $\chi(h) = \sum_{w \in E^n} \chi_w(h)$.
   - Exact evaluation (**Lemma 4**): for every $h \in H_n(E, \sigma)$ of rank $k$,
     $$\chi(h) = (-1)^k \cdot q^{2n - k}.$$
3. **Subgroup orthogonality, rank-count integrality, and linear constant rank-distance bounds**:
   - **Integrality & nonnegativity** (**Lemma 5**): for EVERY additive subgroup
     $U \le H_n(E, \sigma)$ (with $A_k$ elements of rank $k$), there exists $m \in \mathbb{N}$
     such that $\sum_{k = 0}^n (-1)^k A_k q^{2n - k} = |U| \cdot m$.
   - **Linear constant rank-distance bounds** (**Theorem 1**): for EVERY additive subgroup
     $U \le H_n(E, \sigma)$ whose nonzero elements all have rank $k \ge 1$,
     - if $k$ is odd, $|U| \le q^k$;
     - if $k$ is even, $|U| \le q^{2n - k}$.
     No auxiliary prime-power hypotheses $|U| = p^d$ or $q = p^e$ are needed: $p$-power
     divisibility follows automatically from Lagrange's theorem ($|U| \mid |H_n| = q^{n^2}$).

## Main declarations

* `Matrix.fixedFieldCard`, `Matrix.hermitianFiberCount`, `Matrix.hermitianFiberCount_def`,
  `Matrix.hermitianFiberCount_sigmaCongruence_of_isUnit`,
  `Matrix.mul_hermitianFiberCount_zero_int`, `Matrix.mul_hermitianFiberCount_of_ne_zero_int`,
  `Matrix.hermitianFiberCount_zero_int`, `Matrix.hermitianFiberCount_of_ne_zero_int`:
  fiber counts $N_h(a)$ of Hermitian forms over $\mathbb{F}_{q^2}$.
* `Matrix.hermitianPointChar`, `Matrix.hermitianTotalChar`,
  `Matrix.hermitianTotalChar_eq_neg_one_pow_mul_pow`:
  additive characters $\chi_w$ and $\chi = \sum_w \chi_w$ with evaluation
  $\chi(h) = (-1)^k q^{2n - k}$.
* `Matrix.sum_hermitianTotalChar_addSubgroup_eq_mul_card`,
  `Matrix.exists_nat_mul_eq_sum_rankCount_hermitianAddSubgroup`,
  `Matrix.natCard_hermitianAddSubgroup`,
  `Matrix.card_le_pow_of_isConstantRankDistSet_odd`,
  `Matrix.card_le_pow_of_isConstantRankDistSet_even`:
  subgroup character orthogonality, rank-count integrality, $|H_n(E, \sigma)| = q^{n^2}$,
  and linear constant rank-distance bounds for odd and even $k$.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

section FiberCounts

/-- The fixed-field cardinality $q = |\mathrm{Fix}(\sigma)|$ associated with
$\sigma : E \to+* E$. -/
noncomputable abbrev fixedFieldCard {E : Type*} [Field E] (σ : E →+* E) : ℕ :=
  Nat.card (σ.eqLocusField (RingHom.id E))

/-- The fiber count $N_h(a) = \#\{w \in E^n \mid h(w) = a\}$ of a matrix $h \in M_n(E)$ at
$a \in E$, where $h(w) = \sigma(w) \cdot (h w) = \mathrm{hermitianFormEval}\,\sigma\,h\,w$. -/
noncomputable def hermitianFiberCount {E n : Type*} [Field E] [Fintype n] (σ : E →+* E)
    (h : Matrix n n E) (a : E) : ℕ :=
  Nat.card {w : n → E // Matrix.hermitianFormEval σ h w = a}

/-- Unfolding characterization of `Matrix.hermitianFiberCount`. -/
lemma hermitianFiberCount_def {E n : Type*} [Field E] [Fintype n] (σ : E →+* E)
    (h : Matrix n n E) (a : E) :
    hermitianFiberCount σ h a = Nat.card {w : n → E // Matrix.hermitianFormEval σ h w = a} := rfl

/-- `hermitianFiberCount` expressed as a `Finset.filter` cardinality when `[Fintype E]`. -/
lemma hermitianFiberCount_eq_card_filter {E n : Type*} [Field E] [Fintype n] [DecidableEq n]
    [Fintype E] [DecidableEq E] (σ : E →+* E) (h : Matrix n n E) (a : E) :
    hermitianFiberCount σ h a =
      (Finset.univ.filter fun w : n → E ↦ Matrix.hermitianFormEval σ h w = a).card := by
  classical
  rw [hermitianFiberCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

variable {E : Type*} [Field E] [Finite E]

/-- **Congruence invariance of fiber counts**: for any invertible $P \in \mathrm{GL}_n(E)$,
$N_{P^* h P}(a) = N_h(a)$. -/
theorem hermitianFiberCount_sigmaCongruence_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    (σ : E →+* E) {P : Matrix n n E} (hP : IsUnit P) (h : Matrix n n E) (a : E) :
    hermitianFiberCount σ (Matrix.sigmaCongruence σ P h) a = hermitianFiberCount σ h a := by
  classical
  have hP_bij : Function.Bijective P.mulVec :=
    Finite.injective_iff_bijective.mp (Matrix.mulVec_injective_iff_isUnit.mpr hP)
  let e : (n → E) ≃ (n → E) := Equiv.ofBijective P.mulVec hP_bij
  refine Nat.card_congr ?_
  exact
    { toFun := fun ⟨w, hw⟩ ↦ ⟨e w, by
        change Matrix.hermitianFormEval σ h (P *ᵥ w) = a
        rw [← Matrix.hermitianFormEval_sigmaCongruence σ P h w]
        exact hw⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨e.symm u, by
        rw [Matrix.hermitianFormEval_sigmaCongruence σ P h (e.symm u)]
        have hu' : P *ᵥ e.symm u = u := e.apply_symm_apply u
        rw [hu']
        exact hu⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.symm_apply_apply w)
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (e.apply_symm_apply u) }

/-- Helper: fiber count of `canonicalHermitianProj E n k` equals $q^{2(n - k)}$ times the fiber
count of the identity matrix `1 : Matrix (Fin k) (Fin k) E` (when $k \le n$). -/
private lemma hermitianFiberCount_canonicalHermitianProj_eq_mul
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ) {n k : ℕ} (hk : k ≤ n) (a : E) :
    hermitianFiberCount σ (Matrix.canonicalHermitianProj E n k) a =
      fixedFieldCard σ ^ (2 * (n - k)) *
        hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) a := by
  classical
  let eIdx : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let eVec : (Fin n → E) ≃ (Fin k → E) × (Fin (n - k) → E) :=
    (Equiv.arrowCongr eIdx (Equiv.refl E)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have heval : ∀ w : Fin n → E,
      Matrix.hermitianFormEval σ (Matrix.canonicalHermitianProj E n k) w =
        Matrix.hermitianFormEval σ (1 : Matrix (Fin k) (Fin k) E) (eVec w).1 := fun w ↦ by
    have hdiag := Matrix.hermitianFormEval_diagonal (n := Fin n) (σ := σ)
      (fun i : Fin n ↦ if (i : ℕ) < k then (1 : E) else 0) w
    change Matrix.hermitianFormEval σ
      (Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < k then (1 : E) else 0) w = _
    rw [hdiag]
    have h1 : Matrix.hermitianFormEval σ (1 : Matrix (Fin k) (Fin k) E) (eVec w).1 =
        ∑ i : Fin k, σ ((eVec w).1 i) * (eVec w).1 i := by
      rw [show (1 : Matrix (Fin k) (Fin k) E) = Matrix.diagonal (fun _ ↦ (1 : E)) from
        Matrix.diagonal_one.symm, Matrix.hermitianFormEval_diagonal]
      simp [mul_one]
    rw [h1, ← Equiv.sum_comp eIdx, Fintype.sum_sum_type]
    have hright : ∑ j : Fin (n - k),
        (σ (w (eIdx (Sum.inr j))) * (if (eIdx (Sum.inr j) : ℕ) < k then (1 : E) else 0)) *
          w (eIdx (Sum.inr j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hge : ¬ (eIdx (Sum.inr j) : ℕ) < k := by
        simp only [eIdx, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
          Fin.val_cast, Fin.val_natAdd]
        omega
      simp [hge]
    rw [hright, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlt : (eIdx (Sum.inl i) : ℕ) < k := by
      simp only [eIdx, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply,
        Fin.val_cast, Fin.val_castAdd]
      exact i.isLt
    simp [hlt, eVec]
  have hbij : {w : Fin n → E // Matrix.hermitianFormEval σ
        (Matrix.canonicalHermitianProj E n k) w = a} ≃
      {u : Fin k → E // Matrix.hermitianFormEval σ (1 : Matrix (Fin k) (Fin k) E) u = a} ×
        (Fin (n - k) → E) :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨⟨(eVec w).1, by rw [← heval w]; exact hw⟩, (eVec w).2⟩
      invFun := fun ⟨⟨u, hu⟩, v⟩ ↦ ⟨eVec.symm (u, v), by
        rw [heval, eVec.apply_symm_apply]; exact hu⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (eVec.symm_apply_apply w)
      right_inv := fun ⟨⟨u, _⟩, v⟩ ↦ by
        simp only [eVec.apply_symm_apply] }
  rw [hermitianFiberCount_def, hermitianFiberCount_def, Nat.card_congr hbij, Nat.card_prod,
    mul_comm]
  congr 1
  rw [Nat.card_fun, hσ.natCard_eq_natCard_eqLocusField_sq,
    Nat.card_eq_fintype_card (α := Fin (n - k)), Fintype.card_fin, ← pow_mul, mul_comm]

/-- Diagonal norm-sum fiber count recurrence: for $k \in \mathbb{N}$ and
$a \in \mathrm{Fix}(\sigma)$,
let $I_k(a) = N_{I_k}(a) = \#\{w \in E^k \mid \sum_{i = 1}^k N_{E/F}(w_i) = a\}$.
Then in $\mathbb{Z}$:
$$q \cdot I_k(0) = q^k (q^k + (-1)^k (q - 1)), \qquad
  q \cdot I_k(a) = q^k (q^k - (-1)^k) \quad (a \ne 0).$$ -/
private lemma mul_hermitianFiberCount_one_int [DecidableEq E]
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ) (k : ℕ)
    (a : σ.eqLocusField (RingHom.id E)) :
    (fixedFieldCard σ : ℤ) *
        (hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (a : E) : ℤ) =
      if a = 0 then (fixedFieldCard σ : ℤ) ^ k *
          ((fixedFieldCard σ : ℤ) ^ k + (-1 : ℤ) ^ k * ((fixedFieldCard σ : ℤ) - 1))
      else (fixedFieldCard σ : ℤ) ^ k * ((fixedFieldCard σ : ℤ) ^ k - (-1 : ℤ) ^ k) := by
  let _ : Fintype E := Fintype.ofFinite E
  let F := σ.eqLocusField (RingHom.id E)
  let _ : Fintype F := Fintype.ofFinite F
  set q : ℕ := fixedFieldCard σ
  have hE_card : Fintype.card E = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, hσ.natCard_eq_natCard_eqLocusField_sq]
  have hnorm0 : (Finset.univ.filter fun x : E ↦ σ x * x = 0).card = 1 := by
    have hfilt : (Finset.univ.filter fun x : E ↦ σ x * x = 0) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, mul_eq_zero,
        map_eq_zero, or_self]
    rw [hfilt, Finset.card_singleton]
  have hnorm_ne : ∀ b : F, b ≠ 0 →
      (Finset.univ.filter fun x : E ↦ σ x * x = (b : E)).card = q + 1 := fun b hb ↦ by
    have hcard := hσ.natCard_relNorm_fiber_of_ne_zero hb
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
    convert hcard using 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff,
      RingHom.coe_relNorm_apply, mul_comm (σ x) x]
  induction k generalizing a with
  | zero =>
    have h0 : hermitianFiberCount σ (1 : Matrix (Fin 0) (Fin 0) E) (a : E) =
        if a = 0 then 1 else 0 := by
      rw [hermitianFiberCount_eq_card_filter]
      by_cases ha : a = 0
      · subst ha
        have hfilt : (Finset.univ.filter fun w : Fin 0 → E ↦
            Matrix.hermitianFormEval σ (1 : Matrix (Fin 0) (Fin 0) E) w = (0 : E)) =
            Finset.univ := by
          ext w; simp [Matrix.hermitianFormEval_def]
        rw [ite_eq_left rfl, ZeroMemClass.coe_zero, hfilt, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, pow_zero]
      · have hfilt : (Finset.univ.filter fun w : Fin 0 → E ↦
            Matrix.hermitianFormEval σ (1 : Matrix (Fin 0) (Fin 0) E) w = (a : E)) = ∅ := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, Matrix.hermitianFormEval_def, dotProduct, Finset.univ_eq_empty,
            Finset.sum_empty]
          exact fun h ↦ ha (Subtype.ext h.symm)
        rw [ite_eq_right ha, hfilt, Finset.card_empty]
    rw [h0]
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte, Nat.cast_one, mul_one, pow_zero, one_mul]
      ring
    · simp only [ha, ↓reduceIte, Nat.cast_zero, mul_zero, pow_zero, sub_self]
  | succ k ih =>
    have hrec : hermitianFiberCount σ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) E) (a : E) =
        ∑ b : F, (Finset.univ.filter fun x : E ↦ σ x * x = (b : E)).card *
          hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) ((a - b : F) : E) := by
      simp_rw [hermitianFiberCount_eq_card_filter]
      let eSplit : (Fin (k + 1) → E) ≃ E × (Fin k → E) :=
        { toFun := fun w ↦ (w 0, Fin.tail w)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun w ↦ Fin.cons_self_tail w
          right_inv := fun ⟨x, u⟩ ↦ Prod.ext (by simp) (by simp) }
      have heval_succ : ∀ w : Fin (k + 1) → E,
          Matrix.hermitianFormEval σ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) E) w =
            σ (w 0) * w 0 +
              Matrix.hermitianFormEval σ (1 : Matrix (Fin k) (Fin k) E) (Fin.tail w) := fun w ↦ by
        simp only [Matrix.hermitianFormEval_def, Matrix.one_mulVec, dotProduct, Function.comp_apply,
          Fin.sum_univ_succ, Fin.tail]
      have hcard_eq : (Finset.univ.filter fun w : Fin (k + 1) → E ↦
            Matrix.hermitianFormEval σ
              (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) E) w = (a : E)).card =
          (Finset.univ.filter fun p : E × (Fin k → E) ↦
            σ p.1 * p.1 +
              Matrix.hermitianFormEval σ (1 : Matrix (Fin k) (Fin k) E) p.2 = (a : E)).card := by
        refine Finset.card_bij (fun w _ ↦ eSplit w) ?_ ?_ ?_
        · intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
          simpa [eSplit, heval_succ] using hw
        · intro w₁ _ w₂ _ h; exact eSplit.injective h
        · intro p hp
          refine ⟨eSplit.symm p, ?_, eSplit.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          rw [heval_succ]
          simpa [eSplit] using hp
      rw [hcard_eq]
      have hpart : (Finset.univ.filter fun p : E × (Fin k → E) ↦
            σ p.1 * p.1 +
              Matrix.hermitianFormEval σ (1 : Matrix (Fin k) (Fin k) E) p.2 = (a : E)) =
          Finset.univ.biUnion fun b : F ↦
            (Finset.univ.filter fun x : E ↦ σ x * x = (b : E)) ×ˢ
            (Finset.univ.filter fun u : Fin k → E ↦
              Matrix.hermitianFormEval σ (1 : Matrix (Fin k) (Fin k) E) u = ((a - b : F) : E)) := by
        ext ⟨x, u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_product, Subfield.coe_sub]
        constructor
        · intro hsum
          refine ⟨σ.relNorm hσ.involutive x, ?_, ?_⟩
          · rw [RingHom.coe_relNorm_apply, mul_comm]
          · rw [RingHom.coe_relNorm_apply, mul_comm]
            exact eq_sub_of_add_eq' hsum
        · rintro ⟨b, hb, hu⟩
          rw [hb, hu, add_sub_cancel]
      rw [hpart, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun b _ ↦ Finset.card_product _ _
      · intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        rintro ⟨x, u⟩ h₁ h₂
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact hne (Subtype.ext (h₁.1.symm.trans h₂.1))
    have hsplit : hermitianFiberCount σ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) E) (a : E) =
        hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (a : E) +
          (q + 1) * ∑ b ∈ Finset.univ.erase (0 : F),
            hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) ((a - b : F) : E) := by
      rw [hrec, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), ZeroMemClass.coe_zero,
        hnorm0, one_mul, sub_zero, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hnorm_ne b (Finset.ne_of_mem_erase hb)]
    have hsum_all : ∑ c : F,
        hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (c : E) = q ^ (2 * k) := by
      simp_rw [hermitianFiberCount_eq_card_filter]
      have hpart : (Finset.univ : Finset (Fin k → E)) =
          Finset.univ.biUnion fun c : F ↦
            Finset.univ.filter fun u : Fin k → E ↦
              Matrix.hermitianFormEval σ (1 : Matrix (Fin k) (Fin k) E) u = (c : E) := by
        ext u
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        have hmem := Matrix.hermitianFormEval_mem_eqLocusField hσ.involutive
          (Matrix.isSigmaHermitian_one σ) u
        exact ⟨⟨_, hmem⟩, rfl⟩
      have hcard := congrArg Finset.card hpart
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hE_card, ← pow_mul, mul_comm,
        Finset.card_biUnion] at hcard
      · convert hcard.symm using 1
        rw [mul_comm]
      · intro c₁ _ c₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro u h₁ h₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact hne (Subtype.ext (h₁.symm.trans h₂))
    have hsum_erase : ∑ b ∈ Finset.univ.erase (0 : F),
        hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) ((a - b : F) : E) +
        hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (a : E) = q ^ (2 * k) := by
      have hsub_bij : ∑ b : F,
          hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) ((a - b : F) : E) =
          ∑ c : F, hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (c : E) :=
        Equiv.sum_comp (Equiv.subLeft a)
          (fun c : F ↦ hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (c : E))
      rw [← hsum_all, ← hsub_bij, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
        sub_zero, add_comm]
    have hstepZ : (hermitianFiberCount σ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) E) (a : E) : ℤ) =
        ((q : ℤ) + 1) * (q : ℤ) ^ (2 * k) -
          (q : ℤ) * (hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (a : E) : ℤ) := by
      set S : ℕ := ∑ b ∈ Finset.univ.erase (0 : F),
        hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) ((a - b : F) : E)
      have h1 : (hermitianFiberCount σ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) E) (a : E) : ℤ) =
          (hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (a : E) : ℤ) +
          ((q : ℤ) + 1) * (S : ℤ) := by
        exact_mod_cast hsplit
      have h2 : (S : ℤ) + (hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (a : E) : ℤ) =
          (q : ℤ) ^ (2 * k) := by
        exact_mod_cast hsum_erase
      linear_combination h1 + ((q : ℤ) + 1) * h2
    rw [hstepZ]
    have hih := ih a
    have hpow2 : (q : ℤ) ^ (2 * k) = (q : ℤ) ^ k * (q : ℤ) ^ k := by rw [two_mul, pow_add]
    by_cases ha : a = 0
    · simp only [ha, ↓reduceIte, ZeroMemClass.coe_zero] at hih ⊢
      calc (q : ℤ) * (((q : ℤ) + 1) * (q : ℤ) ^ (2 * k) -
              (q : ℤ) * (hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (0 : E) : ℤ))
          = (q : ℤ) * (((q : ℤ) + 1) * ((q : ℤ) ^ k * (q : ℤ) ^ k)) -
              (q : ℤ) * ((q : ℤ) *
                (hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (0 : E) : ℤ)) := by
              rw [hpow2]; ring
        _ = (q : ℤ) * (((q : ℤ) + 1) * ((q : ℤ) ^ k * (q : ℤ) ^ k)) -
              (q : ℤ) * ((q : ℤ) ^ k * ((q : ℤ) ^ k + (-1 : ℤ) ^ k * ((q : ℤ) - 1))) := by
              rw [hih]
        _ = (q : ℤ) ^ (k + 1) * ((q : ℤ) ^ (k + 1) + (-1 : ℤ) ^ (k + 1) * ((q : ℤ) - 1)) := by
              rw [pow_succ, pow_succ]; ring
    · simp only [ha, ↓reduceIte] at hih ⊢
      calc (q : ℤ) * (((q : ℤ) + 1) * (q : ℤ) ^ (2 * k) -
              (q : ℤ) * (hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (a : E) : ℤ))
          = (q : ℤ) * (((q : ℤ) + 1) * ((q : ℤ) ^ k * (q : ℤ) ^ k)) -
              (q : ℤ) * ((q : ℤ) *
                (hermitianFiberCount σ (1 : Matrix (Fin k) (Fin k) E) (a : E) : ℤ)) := by
              rw [hpow2]; ring
        _ = (q : ℤ) * (((q : ℤ) + 1) * ((q : ℤ) ^ k * (q : ℤ) ^ k)) -
              (q : ℤ) * ((q : ℤ) ^ k * ((q : ℤ) ^ k - (-1 : ℤ) ^ k)) := by
              rw [hih]
        _ = (q : ℤ) ^ (k + 1) * ((q : ℤ) ^ (k + 1) - (-1 : ℤ) ^ (k + 1)) := by
              rw [pow_succ, pow_succ]; ring

/-- **Lemma 3 (multiplied form, $a = 0$)**: for any $\sigma$-Hermitian matrix $h \in H_n(E, \sigma)$
of rank $k$ over a finite field $E$ with quadratic involution $\sigma$ and fixed field of size $q$,
$$q \cdot N_h(0) = q^{2n - k} \bigl(q^k + (-1)^k (q - 1)\bigr).$$ -/
theorem mul_hermitianFiberCount_zero_int {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    {h : Matrix (Fin n) (Fin n) E} (hh : h.IsSigmaHermitian σ) :
    (fixedFieldCard σ : ℤ) * (hermitianFiberCount σ h 0 : ℤ) =
      (fixedFieldCard σ : ℤ) ^ (2 * n - h.rank) *
        ((fixedFieldCard σ : ℤ) ^ h.rank + (-1 : ℤ) ^ h.rank * ((fixedFieldCard σ : ℤ) - 1)) := by
  classical
  obtain ⟨P, hP, hcong⟩ :=
    Matrix.exists_sigmaCongruence_eq_canonicalHermitianProj hσ.involutive hσ.ne_id hh
  have hle : h.rank ≤ n := by simpa using Matrix.rank_le_width h
  have hfc : hermitianFiberCount σ h 0 =
      hermitianFiberCount σ (Matrix.canonicalHermitianProj E n h.rank) 0 := by
    rw [← hcong, ← Matrix.sigmaCongruence_def,
      hermitianFiberCount_sigmaCongruence_of_isUnit σ hP]
  rw [hfc, hermitianFiberCount_canonicalHermitianProj_eq_mul hσ hle]
  push_cast
  have h1 := mul_hermitianFiberCount_one_int hσ h.rank 0
  simp only [↓reduceIte, ZeroMemClass.coe_zero] at h1
  calc (fixedFieldCard σ : ℤ) *
        ((fixedFieldCard σ : ℤ) ^ (2 * (n - h.rank)) *
          (hermitianFiberCount σ (1 : Matrix (Fin h.rank) (Fin h.rank) E) 0 : ℤ))
      = (fixedFieldCard σ : ℤ) ^ (2 * (n - h.rank)) *
          ((fixedFieldCard σ : ℤ) *
            (hermitianFiberCount σ (1 : Matrix (Fin h.rank) (Fin h.rank) E) 0 : ℤ)) := by ring
    _ = (fixedFieldCard σ : ℤ) ^ (2 * (n - h.rank)) *
          ((fixedFieldCard σ : ℤ) ^ h.rank *
            ((fixedFieldCard σ : ℤ) ^ h.rank +
              (-1 : ℤ) ^ h.rank * ((fixedFieldCard σ : ℤ) - 1))) := by rw [h1]
    _ = (fixedFieldCard σ : ℤ) ^ (2 * (n - h.rank) + h.rank) *
          ((fixedFieldCard σ : ℤ) ^ h.rank +
            (-1 : ℤ) ^ h.rank * ((fixedFieldCard σ : ℤ) - 1)) := by rw [pow_add]; ring
    _ = _ := by congr 2; omega

/-- **Lemma 3 (multiplied form, $a \in \mathrm{Fix}(\sigma)^\times$)**: for any $\sigma$-Hermitian
matrix $h \in H_n(E, \sigma)$ of rank $k$ and any nonzero $a \in \mathrm{Fix}(\sigma)^\times$,
$$q \cdot N_h(a) = q^{2n - k} \bigl(q^k - (-1)^k\bigr).$$ -/
theorem mul_hermitianFiberCount_of_ne_zero_int {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    {h : Matrix (Fin n) (Fin n) E} (hh : h.IsSigmaHermitian σ)
    {a : σ.eqLocusField (RingHom.id E)} (ha : a ≠ 0) :
    (fixedFieldCard σ : ℤ) * (hermitianFiberCount σ h (a : E) : ℤ) =
      (fixedFieldCard σ : ℤ) ^ (2 * n - h.rank) *
        ((fixedFieldCard σ : ℤ) ^ h.rank - (-1 : ℤ) ^ h.rank) := by
  classical
  obtain ⟨P, hP, hcong⟩ :=
    Matrix.exists_sigmaCongruence_eq_canonicalHermitianProj hσ.involutive hσ.ne_id hh
  have hle : h.rank ≤ n := by simpa using Matrix.rank_le_width h
  have hfc : hermitianFiberCount σ h (a : E) =
      hermitianFiberCount σ (Matrix.canonicalHermitianProj E n h.rank) (a : E) := by
    rw [← hcong, ← Matrix.sigmaCongruence_def,
      hermitianFiberCount_sigmaCongruence_of_isUnit σ hP]
  rw [hfc, hermitianFiberCount_canonicalHermitianProj_eq_mul hσ hle]
  push_cast
  have h1 := mul_hermitianFiberCount_one_int hσ h.rank a
  simp only [ha, ↓reduceIte] at h1
  calc (fixedFieldCard σ : ℤ) *
        ((fixedFieldCard σ : ℤ) ^ (2 * (n - h.rank)) *
          (hermitianFiberCount σ (1 : Matrix (Fin h.rank) (Fin h.rank) E) (a : E) : ℤ))
      = (fixedFieldCard σ : ℤ) ^ (2 * (n - h.rank)) *
          ((fixedFieldCard σ : ℤ) *
            (hermitianFiberCount σ (1 : Matrix (Fin h.rank) (Fin h.rank) E) (a : E) : ℤ)) := by
          ring
    _ = (fixedFieldCard σ : ℤ) ^ (2 * (n - h.rank)) *
          ((fixedFieldCard σ : ℤ) ^ h.rank *
            ((fixedFieldCard σ : ℤ) ^ h.rank - (-1 : ℤ) ^ h.rank)) := by rw [h1]
    _ = (fixedFieldCard σ : ℤ) ^ (2 * (n - h.rank) + h.rank) *
          ((fixedFieldCard σ : ℤ) ^ h.rank - (-1 : ℤ) ^ h.rank) := by rw [pow_add]; ring
    _ = _ := by congr 2; omega

/-- **Lemma 3 (divided form, $a = 0$, $n \ge 1$)**: for $n \ge 1$ and $h \in H_n(E, \sigma)$ of
rank $k$,
$$N_h(0) = q^{2n - k - 1}\bigl(q^k + (-1)^k (q - 1)\bigr).$$ -/
theorem hermitianFiberCount_zero_int {n : ℕ} (hn : 1 ≤ n) {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    {h : Matrix (Fin n) (Fin n) E} (hh : h.IsSigmaHermitian σ) :
    (hermitianFiberCount σ h 0 : ℤ) =
      (fixedFieldCard σ : ℤ) ^ (2 * n - h.rank - 1) *
        ((fixedFieldCard σ : ℤ) ^ h.rank + (-1 : ℤ) ^ h.rank * ((fixedFieldCard σ : ℤ) - 1)) := by
  have hq_pos : (fixedFieldCard σ : ℤ) ≠ 0 := by
    have hq_gt : 1 < fixedFieldCard σ :=
      FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
    omega
  have hle : h.rank ≤ n := by simpa using Matrix.rank_le_width h
  have hmul := mul_hermitianFiberCount_zero_int hσ hh
  have hexp : 2 * n - h.rank = (2 * n - h.rank - 1) + 1 := by omega
  rw [hexp, pow_succ] at hmul
  exact mul_left_cancel₀ hq_pos (by linear_combination hmul)

/-- **Lemma 3 (divided form, $a \in \mathrm{Fix}(\sigma)^\times$, $n \ge 1$)**: for $n \ge 1$,
$h \in H_n(E, \sigma)$ of rank $k$, and $a \in \mathrm{Fix}(\sigma)^\times$,
$$N_h(a) = q^{2n - k - 1}\bigl(q^k - (-1)^k\bigr).$$ -/
theorem hermitianFiberCount_of_ne_zero_int {n : ℕ} (hn : 1 ≤ n) {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    {h : Matrix (Fin n) (Fin n) E} (hh : h.IsSigmaHermitian σ)
    {a : σ.eqLocusField (RingHom.id E)} (ha : a ≠ 0) :
    (hermitianFiberCount σ h (a : E) : ℤ) =
      (fixedFieldCard σ : ℤ) ^ (2 * n - h.rank - 1) *
        ((fixedFieldCard σ : ℤ) ^ h.rank - (-1 : ℤ) ^ h.rank) := by
  have hq_pos : (fixedFieldCard σ : ℤ) ≠ 0 := by
    have hq_gt : 1 < fixedFieldCard σ :=
      FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
    omega
  have hle : h.rank ≤ n := by simpa using Matrix.rank_le_width h
  have hmul := mul_hermitianFiberCount_of_ne_zero_int hσ hh ha
  have hexp : 2 * n - h.rank = (2 * n - h.rank - 1) + 1 := by omega
  rw [hexp, pow_succ] at hmul
  exact mul_left_cancel₀ hq_pos (by linear_combination hmul)

end FiberCounts

section AdditiveCharacters

variable {E : Type*} [Field E] [Finite E]

/-- The linear additive character $\chi_w : H_n(E, \sigma) \to \mathbb{C}^\times$ associated with
a vector $w \in E^n$:
$$\chi_w(h) = \psi\bigl(\sigma(w) \cdot (h w)\bigr),$$
where $\psi = \mathrm{stdAddChar}(\mathrm{Fix}(\sigma))$ is the canonical primitive additive
character on the fixed field $\mathrm{Fix}(\sigma)$. -/
noncomputable def hermitianPointChar {n : Type*} [Fintype n] {σ : E →+* E}
    (hσ : Function.Involutive σ) (w : n → E) :
    AddChar (Matrix.hermitianAddSubgroup σ n) ℂ :=
  (AddChar.FiniteField.stdAddChar (σ.eqLocusField (RingHom.id E))).compAddMonoidHom
    { toFun := fun h ↦
        ⟨Matrix.hermitianFormEval σ h.val w,
          Matrix.hermitianFormEval_mem_eqLocusField hσ h.property w⟩
      map_zero' := Subtype.ext (Matrix.hermitianFormEval_zero_matrix σ w)
      map_add' := fun h₁ h₂ ↦ Subtype.ext (Matrix.hermitianFormEval_add_matrix σ h₁.val h₂.val w) }

/-- Definitional evaluation of `Matrix.hermitianPointChar`. -/
@[simp] lemma hermitianPointChar_apply {n : Type*} [Fintype n] {σ : E →+* E}
    (hσ : Function.Involutive σ) (w : n → E) (h : Matrix.hermitianAddSubgroup σ n) :
    hermitianPointChar hσ w h =
      AddChar.FiniteField.stdAddChar (σ.eqLocusField (RingHom.id E))
        ⟨Matrix.hermitianFormEval σ h.val w,
          Matrix.hermitianFormEval_mem_eqLocusField hσ h.property w⟩ := rfl

/-- The total Hermitian character $\chi : H_n(E, \sigma) \to \mathbb{C}$ defined by
$$\chi(h) = \sum_{w \in E^n} \chi_w(h).$$ -/
noncomputable def hermitianTotalChar {n : Type*} [Fintype n] {σ : E →+* E}
    (hσ : Function.Involutive σ) (h : Matrix.hermitianAddSubgroup σ n) : ℂ :=
  ∑ᶠ w : n → E, hermitianPointChar hσ w h

end AdditiveCharacters

/-- Definitional unfolding of `Matrix.hermitianTotalChar` as a finite sum over `n → E`. -/
lemma hermitianTotalChar_def {E n : Type*} [Field E] [Fintype E] [Fintype n] [DecidableEq n]
    {σ : E →+* E} (hσ : Function.Involutive σ) (h : Matrix.hermitianAddSubgroup σ n) :
    hermitianTotalChar hσ h = ∑ w : n → E, hermitianPointChar hσ w h := by
  unfold hermitianTotalChar
  exact finsum_eq_sum_of_fintype _

section AdditiveCharactersEval

variable {E : Type*} [Field E] [Finite E]

/-- Fiber decomposition: $\chi(h) = \sum_{a \in \mathrm{Fix}(\sigma)} N_h(a)\,\psi(a)$. -/
theorem hermitianTotalChar_eq_sum_fiberCount {n : Type*} [Fintype n]
    {σ : E →+* E} (hσ : Function.Involutive σ) (h : Matrix.hermitianAddSubgroup σ n) :
    hermitianTotalChar hσ h =
      ∑ᶠ a : σ.eqLocusField (RingHom.id E),
        (hermitianFiberCount σ h.val (a : E) : ℂ) *
          AddChar.FiniteField.stdAddChar (σ.eqLocusField (RingHom.id E)) a := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let F := σ.eqLocusField (RingHom.id E)
  let _ : Fintype F := Fintype.ofFinite F
  rw [hermitianTotalChar_def, finsum_eq_sum_of_fintype]
  have hpart : (Finset.univ : Finset (n → E)) =
      Finset.univ.biUnion fun a : F ↦
        Finset.univ.filter fun w : n → E ↦ Matrix.hermitianFormEval σ h.val w = (a : E) := by
    ext w
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨⟨_, Matrix.hermitianFormEval_mem_eqLocusField hσ h.property w⟩, rfl⟩
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hermitianFiberCount_eq_card_filter, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [hermitianPointChar_apply]
    congr 1
    exact Subtype.ext hw
  · intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w h₁ h₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    exact hne (Subtype.ext (h₁.symm.trans h₂))

/-- **Lemma 4 (exact evaluation of $\chi$)**: for every $\sigma$-Hermitian matrix
$h \in H_n(E, \sigma)$ of rank $k$,
$$\chi(h) = (-1)^k \cdot q^{2n - k},$$
where $q = |\mathrm{Fix}(\sigma)|$. Holds unconditionally for ALL $n \in \mathbb{N}$ (including
$n = 0$!). -/
theorem hermitianTotalChar_eq_neg_one_pow_mul_pow {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    (h : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianTotalChar hσ.involutive h =
      (-1 : ℂ) ^ h.val.rank * (fixedFieldCard σ : ℂ) ^ (2 * n - h.val.rank) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let F := σ.eqLocusField (RingHom.id E)
  let _ : Fintype F := Fintype.ofFinite F
  have hq_ne : (fixedFieldCard σ : ℂ) ≠ 0 := by
    have hq_gt : 1 < fixedFieldCard σ :=
      FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
    exact_mod_cast (by omega : fixedFieldCard σ ≠ 0)
  apply mul_left_cancel₀ hq_ne
  rw [hermitianTotalChar_eq_sum_fiberCount, finsum_eq_sum_of_fintype, Finset.mul_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  have h0 : (fixedFieldCard σ : ℂ) *
      ((hermitianFiberCount σ h.val ((0 : F) : E) : ℂ) *
        AddChar.FiniteField.stdAddChar F 0) =
      (fixedFieldCard σ : ℂ) ^ (2 * n - h.val.rank) *
        ((fixedFieldCard σ : ℂ) ^ h.val.rank +
          (-1 : ℂ) ^ h.val.rank * ((fixedFieldCard σ : ℂ) - 1)) := by
    rw [AddChar.map_zero_eq_one, mul_one]
    have hZ := mul_hermitianFiberCount_zero_int hσ h.property
    exact_mod_cast hZ
  have hne : ∑ a ∈ Finset.univ.erase (0 : F),
      (fixedFieldCard σ : ℂ) *
        ((hermitianFiberCount σ h.val (a : E) : ℂ) * AddChar.FiniteField.stdAddChar F a) =
      -((fixedFieldCard σ : ℂ) ^ (2 * n - h.val.rank) *
        ((fixedFieldCard σ : ℂ) ^ h.val.rank - (-1 : ℂ) ^ h.val.rank)) := by
    have hconst : ∀ a ∈ Finset.univ.erase (0 : F),
        (fixedFieldCard σ : ℂ) *
          ((hermitianFiberCount σ h.val (a : E) : ℂ) * AddChar.FiniteField.stdAddChar F a) =
        ((fixedFieldCard σ : ℂ) ^ (2 * n - h.val.rank) *
          ((fixedFieldCard σ : ℂ) ^ h.val.rank - (-1 : ℂ) ^ h.val.rank)) *
          AddChar.FiniteField.stdAddChar F a := fun a ha ↦ by
      rw [← mul_assoc]
      congr 1
      have hZ := mul_hermitianFiberCount_of_ne_zero_int hσ h.property (Finset.ne_of_mem_erase ha)
      exact_mod_cast hZ
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum,
      AddChar.sum_erase_zero_of_ne_one (AddChar.FiniteField.stdAddChar_ne_one F),
      mul_neg_one]
  rw [h0, hne]
  ring

end AdditiveCharactersEval

section SubgroupOrthogonalityAndBounds

variable {E : Type*} [Field E] [Finite E]

/-- **Subgroup orthogonality for $\chi$**: for ANY additive subgroup
$U \le \mathrm{hermitianAddSubgroup}\,\sigma\,n$, the sum $\sum_{h \in U} \chi(h)$ equals
$|U| \cdot m$ for a nonnegative integer $m$ (specifically
$m = \#\{w \in E^n \mid \forall h \in U,\; \chi_w(h) = 1\}$). -/
theorem sum_hermitianTotalChar_addSubgroup_eq_mul_card {n : Type*} [Fintype n]
    {σ : E →+* E} (hσ : Function.Involutive σ)
    (U : AddSubgroup (Matrix.hermitianAddSubgroup σ n)) :
    ∃ m : ℕ, (∑ᶠ h : U, hermitianTotalChar hσ h.val) = (Nat.card U : ℂ) * (m : ℂ) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype U := Fintype.ofFinite U
  refine ⟨(Finset.univ.filter fun w : n → E ↦ ∀ h ∈ U, hermitianPointChar hσ w h = 1).card, ?_⟩
  rw [finsum_eq_sum_of_fintype]
  simp_rw [hermitianTotalChar_def]
  rw [Finset.sum_comm]
  have hinner : ∀ w : n → E,
      ∑ h : U, hermitianPointChar hσ w h.val =
        if (∀ h ∈ U, hermitianPointChar hσ w h = 1) then (Nat.card U : ℂ) else 0 := fun w ↦ by
    rw [AddChar.sum_addSubgroup_eq_ite U (hermitianPointChar hσ w), Nat.card_eq_fintype_card]
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Lemma 5 (rank-count integrality & nonnegativity)**: for ANY additive subgroup
$U \le H_n(E, \sigma)$, writing $A_k = \#\{h \in U \mid \mathrm{rank}(h) = k\}$ for $0 \le k \le n$,
there exists $m \in \mathbb{N}$ such that
$$\sum_{k = 0}^n (-1)^k A_k q^{2n - k} = |U| \cdot m.$$ -/
theorem exists_nat_mul_eq_sum_rankCount_hermitianAddSubgroup {n : ℕ}
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    (U : AddSubgroup (Matrix.hermitianAddSubgroup σ (Fin n))) :
    ∃ m : ℕ,
      (∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ k *
          (Nat.card {h : U // h.val.val.rank = k} : ℤ) *
          (fixedFieldCard σ : ℤ) ^ (2 * n - k)) =
      (Nat.card U : ℤ) * (m : ℤ) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype U := Fintype.ofFinite U
  obtain ⟨m, hm⟩ := sum_hermitianTotalChar_addSubgroup_eq_mul_card hσ.involutive U
  refine ⟨m, ?_⟩
  have hC : (∑ k ∈ Finset.range (n + 1),
      ((-1 : ℤ) ^ k * (Nat.card {h : U // h.val.val.rank = k} : ℤ) *
        (fixedFieldCard σ : ℤ) ^ (2 * n - k) : ℤ) : ℂ) =
      ((Nat.card U : ℤ) * (m : ℤ) : ℂ) := by
    push_cast
    rw [finsum_eq_sum_of_fintype] at hm
    rw [← hm]
    have hpart : (Finset.univ : Finset U) =
        (Finset.range (n + 1)).biUnion fun k ↦
          Finset.univ.filter fun h : U ↦ h.val.val.rank = k := by
      ext h
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
        true_and, true_iff]
      refine ⟨h.val.val.rank, Nat.lt_succ_of_le ?_, rfl⟩
      simpa using Matrix.rank_le_width h.val.val
    conv_rhs => rw [hpart]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcard : (Nat.card {h : U // h.val.val.rank = k} : ℂ) =
          ((Finset.univ.filter fun h : U ↦ h.val.val.rank = k).card : ℂ) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hcard]
      have hterm : ∀ h ∈ Finset.univ.filter (fun h : U ↦ h.val.val.rank = k),
          hermitianTotalChar hσ.involutive h.val =
            (-1 : ℂ) ^ k * (fixedFieldCard σ : ℂ) ^ (2 * n - k) := fun h hh ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        rw [hermitianTotalChar_eq_neg_one_pow_mul_pow hσ, hh]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro h h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (h₁.symm.trans h₂)
  exact_mod_cast hC

/-- Cardinality of the full Hermitian matrix space: $|H_n(E, \sigma)| = q^{n^2}$. -/
theorem natCard_hermitianAddSubgroup {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ) :
    Nat.card (Matrix.hermitianAddSubgroup σ (Fin n)) = fixedFieldCard σ ^ (n ^ 2) := by
  classical
  let F := σ.eqLocusField (RingHom.id E)
  let Upper := {p : Fin n × Fin n // p.1 < p.2}
  let e : Matrix.hermitianAddSubgroup σ (Fin n) ≃ (Fin n → F) × (Upper → E) :=
    { toFun := fun h ↦
        (fun i ↦ ⟨h.val i i, RingHom.mem_eqLocusField.mpr (h.property.apply i i)⟩,
         fun p ↦ h.val p.val.1 p.val.2)
      invFun := fun ⟨d, u⟩ ↦
        ⟨Matrix.of fun i j ↦
          if hlt : i < j then u ⟨(i, j), hlt⟩
          else if heq : i = j then (d i : E)
          else σ (u ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)⟩),
        Matrix.IsSigmaHermitian.ext fun i j ↦ by
          simp only [Matrix.of_apply]
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · have hnot : ¬ j < i := not_lt.mpr hlt.le
            have hne : j ≠ i := hlt.ne'
            simp only [hlt, ↓reduceDIte, hnot, hne]
            exact hσ.involutive _
          · simp only [lt_irrefl, ↓reduceDIte]
            exact RingHom.mem_eqLocusField.mp (d i).property
          · have hnot : ¬ i < j := not_lt.mpr hgt.le
            have hne : i ≠ j := hgt.ne'
            simp only [hgt, ↓reduceDIte, hnot, hne]⟩
      left_inv := fun ⟨A, hA⟩ ↦ by
        ext i j
        simp only [Matrix.of_apply]
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt]
        · simp
        · have hnot : ¬ i < j := not_lt.mpr hgt.le
          have hne : i ≠ j := hgt.ne'
          simp only [hnot, hne, ↓reduceDIte]
          exact hA.apply i j
      right_inv := fun ⟨d, u⟩ ↦ by
        refine Prod.ext (funext fun i ↦ Subtype.ext ?_) (funext fun ⟨⟨i, j⟩, hij⟩ ↦ ?_)
        · simp
        · simp [hij] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    hσ.natCard_eq_natCard_eqLocusField_sq, Nat.card_eq_fintype_card (α := Fin n),
    Fintype.card_fin, ← pow_mul, ← pow_add]
  congr 1
  have hupper : 2 * Nat.card Upper + n = n * n := by
    rw [Nat.card_eq_fintype_card]
    have hsplit : (Finset.univ : Finset (Fin n × Fin n)).card =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card +
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card +
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1).card := by
      have h1 := (Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n × Fin n)))
        (p := fun p ↦ p.1 < p.2)).symm
      have h2 := (Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 < p.2)
        (p := fun p ↦ p.1 = p.2)).symm
      rw [Finset.filter_filter, Finset.filter_filter] at h2
      have hA : (Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 < p.2 ∧ p.1 = p.2) =
          Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2 := by
        ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        rintro rfl; exact lt_irrefl i
      have hB : (Finset.univ.filter fun p : Fin n × Fin n ↦ ¬ p.1 < p.2 ∧ ¬ p.1 = p.2) =
          Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1 := by
        ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2),
          fun h ↦ ⟨not_lt.mpr h.le, h.ne'⟩⟩
      rw [hA, hB] at h2
      omega
    have hdiag : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card = n := by
      have hbij : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 = p.2).card =
          (Finset.univ : Finset (Fin n)).card :=
        Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            exact Prod.ext heq (h₁.symm.trans (heq.trans h₂)))
          (fun i _ ↦ ⟨(i, i), by simp, rfl⟩)
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    have hsym : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.2 < p.1).card =
        (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card :=
      Finset.card_bij (fun p _ ↦ p.swap)
        (fun ⟨i, j⟩ h ↦ by simpa using h)
        (fun p₁ _ p₂ _ h ↦ Prod.swap_injective h)
        (fun ⟨i, j⟩ h ↦ ⟨(j, i), by simpa using h, rfl⟩)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag, hsym,
      ← Fintype.card_subtype] at hsplit
    change n * n = Fintype.card Upper + n + Fintype.card Upper at hsplit
    omega
  rw [sq]
  omega

/-- **Theorem 1 (odd $k$)**: if $U \le H_n(E, \sigma)$ is an additive subgroup (in particular any
$\mathbb{F}_p$-subspace or $\mathbb{F}_q$-subspace) whose nonzero elements all have odd rank
$k \ge 1$, then $|U| \le q^k$. -/
theorem card_le_pow_of_isConstantRankDistSet_odd {n k : ℕ} (hk_odd : Odd k)
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    (U : AddSubgroup (Matrix.hermitianAddSubgroup σ (Fin n)))
    (hU : ∀ h ∈ U, h ≠ 0 → h.val.rank = k) :
    Nat.card U ≤ fixedFieldCard σ ^ k := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype U := Fintype.ofFinite U
  have hq_gt : 1 < fixedFieldCard σ :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  obtain ⟨m, hm⟩ := exists_nat_mul_eq_sum_rankCount_hermitianAddSubgroup hσ U
  have hcard_pos : 1 ≤ Nat.card U := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨0⟩
  rcases eq_or_lt_of_le hcard_pos with h1 | hgt
  · rw [← h1]; exact Nat.one_le_pow k _ (by omega)
  have hkn : k ≤ n := by
    have hnt : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp
      (by rwa [← Nat.card_eq_fintype_card])
    obtain ⟨h, hh0⟩ := exists_ne (0 : U)
    have hr : h.val.val.rank = k := hU h.val h.property (fun h0 ↦ hh0 (Subtype.ext h0))
    rw [← hr]; simpa using Matrix.rank_le_width h.val.val
  have hk_ne : k ≠ 0 := by rcases hk_odd with ⟨t, rfl⟩; omega
  have hA0 : Nat.card {h : U // h.val.val.rank = 0} = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun h : U ↦ h.val.val.rank = 0) = {0} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hr0
        by_contra hne
        have := hU h.val h.property (fun h0 ↦ hne (Subtype.ext h0))
        omega
      · rintro rfl; simp
    rw [hfilt, Finset.card_singleton]
  have hAk : Nat.card {h : U // h.val.val.rank = k} = Nat.card U - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun h : U ↦ h.val.val.rank = k) =
        Finset.univ.erase (0 : U) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hr h0; subst h0; simp at hr; exact hk_ne hr.symm
      · intro hne; exact hU h.val h.property (fun h0 ↦ hne (Subtype.ext h0))
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hAother : ∀ j ∈ Finset.range (n + 1), j ≠ 0 → j ≠ k →
      Nat.card {h : U // h.val.val.rank = j} = 0 := fun j _ hj0 hjk ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun h : U ↦ h.val.val.rank = j) = ∅ := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      by_cases h0 : h = 0
      · subst h0; simp [hj0.symm]
      · rw [hU h.val h.property (fun hh ↦ h0 (Subtype.ext hh))]; exact hjk.symm
    rw [hfilt, Finset.card_empty]
  have hsum_eval : (∑ j ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ j * (Nat.card {h : U // h.val.val.rank = j} : ℤ) *
        (fixedFieldCard σ : ℤ) ^ (2 * n - j)) =
      (fixedFieldCard σ : ℤ) ^ (2 * n - k) *
        ((fixedFieldCard σ : ℤ) ^ k - ((Nat.card U : ℤ) - 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ n))]
    have hk_mem : k ∈ (Finset.range (n + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)⟩
    rw [← Finset.add_sum_erase _ _ hk_mem]
    have hrest : ∑ j ∈ ((Finset.range (n + 1)).erase 0).erase k,
        (-1 : ℤ) ^ j * (Nat.card {h : U // h.val.val.rank = j} : ℤ) *
          (fixedFieldCard σ : ℤ) ^ (2 * n - j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      rw [hAother j hj.2.2 hj.2.1 hj.1]; simp
    rw [hrest, add_zero, hA0, hAk, Odd.neg_one_pow hk_odd, pow_zero, one_mul, Nat.sub_zero,
      Nat.cast_one, one_mul, Nat.cast_sub hcard_pos, Nat.cast_one]
    have hexp : (fixedFieldCard σ : ℤ) ^ (2 * n) =
        (fixedFieldCard σ : ℤ) ^ (2 * n - k) * (fixedFieldCard σ : ℤ) ^ k := by
      rw [← pow_add]; congr 1; omega
    rw [hexp]; ring
  rw [hsum_eval] at hm
  have hnonneg : 0 ≤ (fixedFieldCard σ : ℤ) ^ (2 * n - k) *
      ((fixedFieldCard σ : ℤ) ^ k - ((Nat.card U : ℤ) - 1)) := by
    rw [hm]; positivity
  have hpow_pos : (0 : ℤ) < (fixedFieldCard σ : ℤ) ^ (2 * n - k) := by positivity
  have hge : 0 ≤ (fixedFieldCard σ : ℤ) ^ k - ((Nat.card U : ℤ) - 1) :=
    nonneg_of_mul_nonneg_right hnonneg hpow_pos
  have hle1 : Nat.card U ≤ fixedFieldCard σ ^ k + 1 := by
    have hZ : (Nat.card U : ℤ) ≤ ((fixedFieldCard σ ^ k + 1 : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast hZ
  have hdvd : Nat.card U ∣ fixedFieldCard σ ^ (n ^ 2) := by
    rw [← natCard_hermitianAddSubgroup hσ]
    exact ⟨U.index, by rw [mul_comm]; exact (AddSubgroup.index_mul_card U).symm⟩
  rcases eq_or_lt_of_le hle1 with heq | hlt
  · exfalso
    have hcop1 : Nat.Coprime (fixedFieldCard σ ^ k + 1) (fixedFieldCard σ) := by
      have hdvdq : fixedFieldCard σ ∣ fixedFieldCard σ ^ k := dvd_pow_self _ hk_ne
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : Nat.gcd (fixedFieldCard σ ^ k + 1) (fixedFieldCard σ) ∣ 1 := by
        have hda := Nat.gcd_dvd_left (fixedFieldCard σ ^ k + 1) (fixedFieldCard σ)
        have hdb := Nat.gcd_dvd_right (fixedFieldCard σ ^ k + 1) (fixedFieldCard σ)
        exact (Nat.dvd_add_right (dvd_trans hdb hdvdq)).mp hda
      exact Nat.dvd_one.mp h1
    have hcop_pow : Nat.Coprime (fixedFieldCard σ ^ k + 1) (fixedFieldCard σ ^ (n ^ 2)) :=
      hcop1.pow_right (n ^ 2)
    rw [heq] at hdvd
    have h1 : fixedFieldCard σ ^ k + 1 = 1 :=
      Nat.dvd_one.mp (hcop_pow.dvd_of_dvd_mul_right (by simpa using hdvd))
    have : 1 ≤ fixedFieldCard σ ^ k := Nat.one_le_pow k _ (by omega)
    omega
  · omega

/-- **Theorem 1 (even $k \ge 1$)**: if $U \le H_n(E, \sigma)$ is an additive subgroup whose
nonzero elements all have even rank $k \ge 1$, then $|U| \le q^{2n - k}$. -/
theorem card_le_pow_of_isConstantRankDistSet_even {n k : ℕ} (hk_pos : 0 < k) (hk_even : Even k)
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    (U : AddSubgroup (Matrix.hermitianAddSubgroup σ (Fin n)))
    (hU : ∀ h ∈ U, h ≠ 0 → h.val.rank = k) :
    Nat.card U ≤ fixedFieldCard σ ^ (2 * n - k) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype U := Fintype.ofFinite U
  have hq_gt : 1 < fixedFieldCard σ :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  obtain ⟨m, hm⟩ := exists_nat_mul_eq_sum_rankCount_hermitianAddSubgroup hσ U
  have hcard_pos : 1 ≤ Nat.card U := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨0⟩
  rcases eq_or_lt_of_le hcard_pos with h1 | hgt
  · rw [← h1]; exact Nat.one_le_pow _ _ (by omega)
  have hkn : k ≤ n := by
    have hnt : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp
      (by rwa [← Nat.card_eq_fintype_card])
    obtain ⟨h, hh0⟩ := exists_ne (0 : U)
    have hr : h.val.val.rank = k := hU h.val h.property (fun h0 ↦ hh0 (Subtype.ext h0))
    rw [← hr]; simpa using Matrix.rank_le_width h.val.val
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hA0 : Nat.card {h : U // h.val.val.rank = 0} = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun h : U ↦ h.val.val.rank = 0) = {0} := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hr0
        by_contra hne
        have := hU h.val h.property (fun h0 ↦ hne (Subtype.ext h0))
        omega
      · rintro rfl; simp
    rw [hfilt, Finset.card_singleton]
  have hAk : Nat.card {h : U // h.val.val.rank = k} = Nat.card U - 1 := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun h : U ↦ h.val.val.rank = k) =
        Finset.univ.erase (0 : U) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hr h0; subst h0; simp at hr; exact hk_ne hr.symm
      · intro hne; exact hU h.val h.property (fun h0 ↦ hne (Subtype.ext h0))
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hAother : ∀ j ∈ Finset.range (n + 1), j ≠ 0 → j ≠ k →
      Nat.card {h : U // h.val.val.rank = j} = 0 := fun j _ hj0 hjk ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : (Finset.univ.filter fun h : U ↦ h.val.val.rank = j) = ∅ := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      by_cases h0 : h = 0
      · subst h0; simp [hj0.symm]
      · rw [hU h.val h.property (fun hh ↦ h0 (Subtype.ext hh))]; exact hjk.symm
    rw [hfilt, Finset.card_empty]
  have hsum_eval : (∑ j ∈ Finset.range (n + 1),
      (-1 : ℤ) ^ j * (Nat.card {h : U // h.val.val.rank = j} : ℤ) *
        (fixedFieldCard σ : ℤ) ^ (2 * n - j)) =
      (fixedFieldCard σ : ℤ) ^ (2 * n - k) *
        ((fixedFieldCard σ : ℤ) ^ k + ((Nat.card U : ℤ) - 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ n))]
    have hk_mem : k ∈ (Finset.range (n + 1)).erase 0 :=
      Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)⟩
    rw [← Finset.add_sum_erase _ _ hk_mem]
    have hrest : ∑ j ∈ ((Finset.range (n + 1)).erase 0).erase k,
        (-1 : ℤ) ^ j * (Nat.card {h : U // h.val.val.rank = j} : ℤ) *
          (fixedFieldCard σ : ℤ) ^ (2 * n - j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hj
      rw [hAother j hj.2.2 hj.2.1 hj.1]; simp
    rw [hrest, add_zero, hA0, hAk, Even.neg_one_pow hk_even, pow_zero, one_mul, Nat.sub_zero,
      Nat.cast_one, one_mul, Nat.cast_sub hcard_pos, Nat.cast_one]
    have hexp : (fixedFieldCard σ : ℤ) ^ (2 * n) =
        (fixedFieldCard σ : ℤ) ^ (2 * n - k) * (fixedFieldCard σ : ℤ) ^ k := by
      rw [← pow_add]; congr 1; omega
    rw [hexp]; ring
  rw [hsum_eval] at hm
  have hNat : fixedFieldCard σ ^ (2 * n - k) * (fixedFieldCard σ ^ k + (Nat.card U - 1)) =
      Nat.card U * m := by
    have hZ : ((fixedFieldCard σ ^ (2 * n - k) *
        (fixedFieldCard σ ^ k + (Nat.card U - 1)) : ℕ) : ℤ) = ((Nat.card U * m : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hcard_pos]
      exact hm
    exact_mod_cast hZ
  have hdvd_prod : Nat.card U ∣
      fixedFieldCard σ ^ (2 * n - k) * (fixedFieldCard σ ^ k + (Nat.card U - 1)) :=
    ⟨m, hNat⟩
  have hdvd_qn2 : Nat.card U ∣ fixedFieldCard σ ^ (n ^ 2) := by
    rw [← natCard_hermitianAddSubgroup hσ]
    exact ⟨U.index, by rw [mul_comm]; exact (AddSubgroup.index_mul_card U).symm⟩
  have hcop : Nat.Coprime (Nat.card U) (fixedFieldCard σ ^ k + (Nat.card U - 1)) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hr_U : r ∣ Nat.card U := dvd_trans hr_dvd (Nat.gcd_dvd_left _ _)
    have hr_rhs : r ∣ fixedFieldCard σ ^ k + (Nat.card U - 1) :=
      dvd_trans hr_dvd (Nat.gcd_dvd_right _ _)
    have hr_q : r ∣ fixedFieldCard σ := hr_prime.dvd_of_dvd_pow (dvd_trans hr_U hdvd_qn2)
    have hr_qk : r ∣ fixedFieldCard σ ^ k := dvd_trans hr_q (dvd_pow_self _ hk_ne)
    have hr_sum : r ∣ fixedFieldCard σ ^ k + Nat.card U := dvd_add hr_qk hr_U
    have heq_add : fixedFieldCard σ ^ k + (Nat.card U - 1) + 1 =
        fixedFieldCard σ ^ k + Nat.card U := by omega
    have hr_one : r ∣ 1 := by
      rw [← heq_add] at hr_sum
      exact (Nat.dvd_add_right hr_rhs).mp hr_sum
    exact hr_prime.not_dvd_one hr_one
  have hdvd_pow : Nat.card U ∣ fixedFieldCard σ ^ (2 * n - k) :=
    hcop.dvd_of_dvd_mul_right hdvd_prod
  exact Nat.le_of_dvd (pow_pos (by omega) _) hdvd_pow

end SubgroupOrthogonalityAndBounds

section Witnesses

/-- Concrete non-vacuity witness on $\mathbb{F}_4 = \mathrm{GaloisField}\,2\,2$ with Frobenius
involution $\sigma(x) = x^2$ ($q = 2$, $n = 2$): for $h = I_2$ (rank $2$),
$N_{I_2}(0) = 2^{4 - 2 - 1}(2^2 + (2 - 1)) = 10$ and $\chi(I_2) = (-1)^2 \cdot 2^{4 - 2} = 4$. -/
theorem hermitianFiberCount_and_totalChar_witness_galoisField_two_two :
    let E := GaloisField 2 2
    let σ := (FiniteField.frobeniusAlgHom (ZMod 2) E).toRingHom
    ∃ hσ : FiniteField.IsQuadraticInvolution σ,
      fixedFieldCard σ = 2 ∧
      hermitianFiberCount σ (1 : Matrix (Fin 2) (Fin 2) E) 0 = 10 ∧
      hermitianTotalChar hσ.involutive
        (⟨(1 : Matrix (Fin 2) (Fin 2) E),
          Matrix.isSigmaHermitian_one σ⟩ : Matrix.hermitianAddSubgroup σ (Fin 2)) = 4 := by
  let E := GaloisField 2 2
  let σ := (FiniteField.frobeniusAlgHom (ZMod 2) E).toRingHom
  have hσ : FiniteField.IsQuadraticInvolution σ := by
    have hq := FiniteField.isQuadraticInvolution_iterateFrobenius (E := E) (p := 2) (n := 1) (by
      rw [GaloisField.card 2 2 two_ne_zero])
    have heq : iterateFrobenius E 2 1 = σ := by
      ext x
      simp [σ, frobenius_def]
    exact heq ▸ hq
  have hq : fixedFieldCard σ = 2 := by
    have hsq := hσ.natCard_eq_natCard_eqLocusField_sq
    have hcard : Nat.card E = 4 := by
      have := GaloisField.card 2 2 two_ne_zero
      norm_num at this
      exact this
    rw [hcard] at hsq
    have hpos : 1 < fixedFieldCard σ :=
      FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
    change 4 = fixedFieldCard σ ^ 2 at hsq
    nlinarith
  refine ⟨hσ, hq, ?_, ?_⟩
  · have hZ := hermitianFiberCount_zero_int (n := 2) (by omega) hσ
      (Matrix.isSigmaHermitian_one (n := Fin 2) σ)
    have hr : (1 : Matrix (Fin 2) (Fin 2) E).rank = 2 := by
      rw [Matrix.rank_one, Fintype.card_fin]
    rw [hq, hr] at hZ
    norm_num at hZ
    exact_mod_cast hZ
  · have hC := hermitianTotalChar_eq_neg_one_pow_mul_pow hσ
      (⟨(1 : Matrix (Fin 2) (Fin 2) E),
        Matrix.isSigmaHermitian_one σ⟩ :
        Matrix.hermitianAddSubgroup σ (Fin 2))
    have hr : (1 : Matrix (Fin 2) (Fin 2) E).rank = 2 := by
      rw [Matrix.rank_one, Fintype.card_fin]
    rw [hq, hr] at hC
    rw [hC]
    norm_num

end Witnesses

end Matrix
