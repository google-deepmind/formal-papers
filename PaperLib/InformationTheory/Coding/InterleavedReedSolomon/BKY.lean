module

public import PaperLib.InformationTheory.Coding.InterleavedReedSolomon.Basic
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Bleichenbacher–Kiayias–Yung Unique-Kernel Decoding Bound

This module proves the **Bleichenbacher–Kiayias–Yung (2003)** unique-kernel decoding bound for
`r`-interleaved Reed–Solomon codes up to `(r + 1) * E.card ≤ r * (Fintype.card ι - k)`:
by constructing a planted unique-kernel error assignment across an `r`-part cover of `E` and
applying the Schwartz–Zippel lemma to a full-rank minor of the truncated key-equation matrix, the
failure probability of an ambiguous kernel (`1 < finrank`) is at most `E.card / Fintype.card F`
both for a fixed message tuple and averaged uniformly over all degree-`< k` message tuples.

## Main declarations

* `Coding.exists_finrank_ker_sprKeyEquationMatrix_eq_one`: deterministic existence of a planted
  error assignment `yE₀` yielding a `1`-dimensional key-equation kernel whenever
  `(r + 1) * E.card ≤ r * (Fintype.card ι - k)`.
* `Coding.compl_finrank_ker_sprKeyEquationMatrix_eq_one`: complement identity relating the
  ambiguous-kernel locus (`1 < finrank`) and the unique-kernel locus (`finrank = 1`).
* `Coding.prob_finrank_ker_sprKeyEquationMatrix_gt_one_le_bky`: fixed-message BKY upper bound
  `E.card / Fintype.card F` on ambiguous kernels and lower bound `1 - E.card / Fintype.card F` on
  unique-kernel recovery.
* `Coding.prob_finrank_ker_sprKeyEquationMatrix_gt_one_le_bky_uniform_msg`: message-averaged BKY
  bound over uniformly random messages and error matrices.

## References

* E. Guerrini, R. Lebreton, I. Zappatore, *Polynomial Linear System Solving with Errors by
  Simultaneous Polynomial Reconstruction of Interleaved Reed-Solomon Codes*, arXiv:1907.04401
  (2019) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial TauCeti Coding
open scoped ENNReal Matrix

namespace Coding

section BKY

private lemma exists_cover_card_le_of_card_le_mul {ι : Type*} [DecidableEq ι]
    (r : ℕ) : ∀ (E : Finset ι) (m : ℕ), E.card ≤ r * m →
    ∃ I : Fin r → Finset ι,
      (∀ i, I i ⊆ E) ∧ (∀ i, (I i).card ≤ m) ∧ (Finset.univ.biUnion I = E) := by
  induction r with
  | zero =>
    intro E m hE
    have hE0 : E = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hE0
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  | succ r ih =>
    intro E m hE
    by_cases hEm : E.card ≤ m
    · refine ⟨fun i ↦ if i = 0 then E else ∅, fun i ↦ by dsimp only; split_ifs <;> simp,
        fun i ↦ by dsimp only; split_ifs <;> simp [hEm], ?_⟩
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi⟩
        split_ifs at hi
        · exact hi
        · simp at hi
      · intro hx
        exact ⟨0, by simp [hx]⟩
    · have hmE : m ≤ E.card := by omega
      obtain ⟨A, hAE, hAm⟩ := Finset.exists_subset_card_eq hmE
      have hdiff : (E \ A).card ≤ r * m := by
        rw [Finset.card_sdiff_of_subset hAE, hAm]
        rw [Nat.succ_mul] at hE
        omega
      obtain ⟨I', hI'sub, hI'card, hI'cov⟩ := ih (E \ A) m hdiff
      refine ⟨Fin.cons A I', ?_, ?_, ?_⟩
      · exact Fin.cases hAE (fun j ↦ (hI'sub j).trans Finset.sdiff_subset)
      · exact Fin.cases hAm.le hI'card
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Fin.exists_fin_succ,
          Fin.cons_zero, Fin.cons_succ]
        constructor
        · rintro (hx | ⟨j, hj⟩)
          · exact hAE hx
          · exact Finset.sdiff_subset (hI'sub j hj)
        · intro hx
          by_cases hxA : x ∈ A
          · exact Or.inl hxA
          · refine Or.inr ?_
            have hxs : x ∈ E \ A := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
            rw [← hI'cov, Finset.mem_biUnion] at hxs
            obtain ⟨j, _, hj⟩ := hxs
            exact ⟨j, hj⟩

/-- Existence of a planted error matrix `yE₀` with unique (`1`-dimensional) key-equation kernel
under the BKY threshold `(r + 1) * E.card ≤ r * (Fintype.card ι - k)`. -/
theorem exists_finrank_ker_sprKeyEquationMatrix_eq_one {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq ι] {α : ι → F} (hα : Function.Injective α) {r k : ℕ} (hr : 1 ≤ r)
    (hk : k ≤ Fintype.card ι) {E : Finset ι}
    (hbound : (r + 1) * E.card ≤ r * (Fintype.card ι - k))
    {f : Fin r → F[X]} (hf : ∀ i, f i ∈ Polynomial.degreeLT F k) :
    ∃ yE₀ : Fin r → E → F,
      Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE₀)).mulVecLin) =
        1 := by
  have hke : k + E.card ≤ Fintype.card ι := by
    by_contra hlt
    have h1 : Fintype.card ι - k < E.card := by omega
    have h2 : r * (Fintype.card ι - k) < r * E.card := Nat.mul_lt_mul_of_pos_left h1 hr
    have h3 : r * E.card ≤ (r + 1) * E.card := Nat.mul_le_mul_right E.card (Nat.le_succ r)
    linarith
  set m := Fintype.card ι - (k + E.card)
  have hcov_bound : E.card ≤ r * m := by
    have hsub : Fintype.card ι - k = E.card + m := by omega
    rw [hsub, mul_add, add_mul, one_mul] at hbound
    linarith
  obtain ⟨I, _, hIcard, hIcov⟩ := exists_cover_card_le_of_card_le_mul r E m hcov_bound
  let yE₀ : Fin r → E → F := fun i j ↦
    if j.val ∈ I i then (f i).eval (α j.val) + 1 else (f i).eval (α j.val)
  refine ⟨yE₀, ?_⟩
  rw [(kerSprKeyEquationEquiv α r k E.card (sprSpliceY α E f yE₀)).finrank_eq]
  let sol : sprKeyEquationPolyKer α r k E.card (sprSpliceY α E f yE₀) :=
    ⟨(fun i ↦ ⟨sprErrorLocator α E * f i, sprErrorLocator_mul_mem_degreeLT α le_rfl (hf i)⟩,
      ⟨sprErrorLocator α E, sprErrorLocator_mem_degreeLT α le_rfl⟩),
      fun i j ↦ by
        by_cases hj : j ∈ E
        · simp [eval_sprErrorLocator_eq_zero_of_mem α hj]
        · rw [sprSpliceY_apply_notMem α f yE₀ i hj]; simp [mul_comm]⟩
  have hsol0 : sol ≠ 0 := fun h0 ↦
    sprErrorLocator_ne_zero α E (congrArg (fun p ↦ (p.val.2 : F[X])) h0)
  have hspan : (⊤ : Submodule F (sprKeyEquationPolyKer α r k E.card (sprSpliceY α E f yE₀))) =
      Submodule.span F {sol} := by
    refine (Submodule.eq_top_iff'.mpr fun ⟨⟨mPoly, Λ⟩, hm⟩ ↦ ?_).symm
    have hm_eq_Λf : ∀ i, (mPoly i).val = Λ.val * f i := fun i ↦ by
      let p : F[X] := (mPoly i).val - Λ.val * f i
      have hp_deg : p ∈ Polynomial.degreeLT F (k + E.card) :=
        (Polynomial.degreeLT F (k + E.card)).sub_mem (mPoly i).property
          (sprMul_mem_degreeLT_add Λ.property (hf i))
      let S : Finset ι := Finset.univ \ I i
      have hS_roots : ∀ j ∈ S, p.eval (α j) = 0 := fun j hj ↦ by
        have hjI : j ∉ I i := (Finset.mem_sdiff.mp hj).2
        have hmij := hm i j
        have hyij : sprSpliceY α E f yE₀ i j = (f i).eval (α j) := by
          by_cases hjE : j ∈ E
          · rw [sprSpliceY_apply_mem α f yE₀ i hjE]; simp [yE₀, hjI]
          · exact sprSpliceY_apply_notMem α f yE₀ i hjE
        rw [hyij] at hmij
        simp [p, hmij, mul_comm]
      have hS_card : k + E.card ≤ S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have := hIcard i
        omega
      have hlt : p.degree < ↑S.card :=
        (Polynomial.mem_degreeLT.mp hp_deg).trans_le (Nat.cast_le.mpr hS_card)
      exact sub_eq_zero.mp
        (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero S hα.injOn hlt hS_roots)
    have hΛ_roots : ∀ j ∈ E, Λ.val.eval (α j) = 0 := fun j hjE ↦ by
      have hjcov : j ∈ Finset.univ.biUnion I := hIcov ▸ hjE
      rw [Finset.mem_biUnion] at hjcov
      obtain ⟨i, _, hjI⟩ := hjcov
      have hmij := hm i j
      rw [hm_eq_Λf i, Polynomial.eval_mul, sprSpliceY_apply_mem α f yE₀ i hjE] at hmij
      have hy0 : yE₀ i ⟨j, hjE⟩ - (f i).eval (α j) = 1 := by simp [yE₀, hjI]
      have hprod : (yE₀ i ⟨j, hjE⟩ - (f i).eval (α j)) * Λ.val.eval (α j) = 0 := by
        rw [sub_mul, ← hmij, mul_comm]; exact sub_self _
      rwa [hy0, one_mul] at hprod
    obtain ⟨c, hc⟩ := eq_smul_sprErrorLocator_of_eval_eq_zero hα Λ.property hΛ_roots
    rw [Submodule.mem_span_singleton]
    refine ⟨c, Subtype.ext (Prod.ext (funext fun i ↦ Subtype.ext ?_) (Subtype.ext ?_))⟩
    · simp [sol, hm_eq_Λf i, hc, Polynomial.smul_eq_C_mul, mul_assoc]
    · simp [sol, hc]
  rw [← finrank_top F (sprKeyEquationPolyKer α r k E.card (sprSpliceY α E f yE₀)), hspan,
    finrank_span_singleton hsol0]

section BKYProbability

private lemma ennreal_div_le_div_of_mul_le {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d ≤ c * b) : (a : ℝ≥0∞) / (b : ℝ≥0∞) ≤ (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
  have hb0 : (b : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl (ENNReal.natCast_ne_top _)),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast h

/-- Complement identity equating the complement of the ambiguous key-equation locus (`1 < finrank`)
with the unique-kernel locus (`finrank = 1`) whenever `∀ i, f i ∈ degreeLT F k`. -/
theorem compl_finrank_ker_sprKeyEquationMatrix_eq_one {F ι : Type*} [Field F] [DecidableEq ι]
    {α : ι → F} {r k : ℕ} {E : Finset ι} {f : Fin r → F[X]}
    (hf : ∀ i, f i ∈ Polynomial.degreeLT F k) :
    {yE : Fin r → E → F | 1 < Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin)}ᶜ =
      {yE : Fin r → E → F | Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card
          (sprSpliceY α E f yE)).mulVecLin) = 1} := by
  ext yE
  have hge := one_le_finrank_ker_sprKeyEquationMatrix_of_isSPRInstance
    (isSPRInstance_sprSpliceY α k hf yE)
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  omega

private lemma bky_finset_card_bound {F ι : Type*} [Field F] [Fintype F] [Fintype ι] [DecidableEq ι]
    {α : ι → F} (hα : Function.Injective α) {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ Fintype.card ι)
    {E : Finset ι} (hbound : (r + 1) * E.card ≤ r * (Fintype.card ι - k))
    {f : Fin r → F[X]} (hf : ∀ i, f i ∈ Polynomial.degreeLT F k) :
    (Finset.univ.filter fun yE : Fin r → E → F ↦
      1 < Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin)).card
      * Fintype.card F ≤ E.card * Fintype.card (Fin r → E → F) := by
  by_cases hE0 : E.card = 0
  · have hflt : (Finset.univ.filter fun yE : Fin r → E → F ↦
        1 < Module.finrank F (LinearMap.ker (sprKeyEquationMatrix α r k E.card
          (sprSpliceY α E f yE)).mulVecLin)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro yE hyE
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyE
      have h1 : Module.finrank F (LinearMap.ker (sprKeyEquationMatrix α r k E.card
          (sprSpliceY α E f yE)).mulVecLin) = 1 := by
        have hEempty : E = ∅ := Finset.card_eq_zero.mp hE0
        subst hEempty
        exact finrank_ker_sprKeyEquationMatrix_eq_one_of_empty hα hk hf yE
      omega
    rw [hflt, Finset.card_empty, hE0, zero_mul, zero_mul]
  · classical
    obtain ⟨yE₀, hyE₀⟩ := exists_finrank_ker_sprKeyEquationMatrix_eq_one hα hr hk hbound hf
    let e := E.card
    let nVar := r * e
    let colFull := (Fin r × Fin (k + e)) ⊕ Fin (e + 1)
    let colTrunc := (Fin r × Fin (k + e)) ⊕ Fin e
    let truncEmb : colTrunc ↪ colFull :=
      { toFun := Sum.elim Sum.inl (fun d ↦ Sum.inr d.castSucc)
        inj' := by
          rintro (a | a) (b | b) h
          · exact congrArg Sum.inl (Sum.inl.inj h)
          · exact absurd h Sum.inl_ne_inr
          · exact absurd h.symm Sum.inl_ne_inr
          · exact congrArg Sum.inr (Fin.castSucc_injective _ (Sum.inr.inj h)) }
    have htrunc_inl : ∀ p, truncEmb (Sum.inl p) = Sum.inl p := fun _ ↦ rfl
    have htrunc_inr : ∀ d, truncEmb (Sum.inr d) = Sum.inr d.castSucc := fun _ ↦ rfl
    let B (yE : Fin r → E → F) : Matrix (Fin r × ι) colTrunc F :=
      (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE)).submatrix id truncEmb
    have hB_rank₀ : (B yE₀).rank = Fintype.card colTrunc := by
      rw [Matrix.rank_eq_card_iff_mulVec_injective, ← Matrix.coe_mulVecLin,
        injective_iff_map_eq_zero]
      intro w hw
      let w' : colFull → F := fun c ↦
        match c with
        | Sum.inl p => w (Sum.inl p)
        | Sum.inr d => if hd : d.val < e then w (Sum.inr ⟨d.val, hd⟩) else 0
      have hw'_ker : w' ∈
          LinearMap.ker (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE₀)).mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext ⟨i, j⟩
        have hwi := congrFun hw (i, j)
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply,
          Pi.zero_apply] at hwi ⊢
        rw [← hwi]
        dsimp only [colFull, colTrunc, B]
        simp only [Fintype.sum_sum_type, Fin.sum_univ_castSucc, Matrix.submatrix_apply, id_eq,
          htrunc_inl, htrunc_inr]
        congr 1
        have hlast : w' (Sum.inr (Fin.last e)) = 0 := by simp [w']
        rw [hlast, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        simp [w', d.isLt]
      let v₀ := sprErrorLocatorSolution α k e E f
      have hv₀_ker : v₀ ∈
          LinearMap.ker (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE₀)).mulVecLin :=
        sprErrorLocatorSolution_mem_ker (isSPRInstance_sprSpliceY α k hf yE₀)
      have hv₀_ne : (⟨v₀, hv₀_ker⟩ :
          LinearMap.ker (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE₀)).mulVecLin) ≠ 0 :=
        fun h0 ↦ sprErrorLocatorSolution_ne_zero α k e le_rfl f (congrArg Subtype.val h0)
      have htop : (⊤ : Submodule F
          (LinearMap.ker (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE₀)).mulVecLin)) =
          Submodule.span F {⟨v₀, hv₀_ker⟩} :=
        (Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀_ne, hyE₀])).symm
      have hw'_mem : (⟨w', hw'_ker⟩ :
          LinearMap.ker (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE₀)).mulVecLin) ∈
          Submodule.span F {⟨v₀, hv₀_ker⟩} := by rw [← htop]; trivial
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw'_mem
      have ha_last := congrArg (fun x ↦ x.val (Sum.inr (Fin.last e))) ha
      have hv₀_last : v₀ (Sum.inr (Fin.last e)) = 1 :=
        sprErrorLocatorSolution_inr_card α k e le_rfl f
      simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, hv₀_last, mul_one,
        show w' (Sum.inr (Fin.last e)) = 0 from by simp [w']] at ha_last
      subst ha_last
      rw [zero_smul] at ha
      ext c
      rcases c with p | d
      · exact congrArg (fun x ↦ x.val (Sum.inl p)) ha.symm
      · simpa [w', d.isLt] using congrArg (fun x ↦ x.val (Sum.inr d.castSucc)) ha.symm
    obtain ⟨rowEmb, colEmb, hdet0⟩ :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_of_eq hB_rank₀.symm)
    let idxEquiv : (Fin r × E) ≃ Fin nVar :=
      (Equiv.prodCongrRight fun _ ↦
        (Fintype.equivFin E).trans (finCongr (Fintype.card_coe E))).trans finProdFinEquiv
    let varEquiv : (Fin r → E → F) ≃ (Fin nVar → F) :=
      (Equiv.curry (Fin r) E F).symm.trans (Equiv.piCongrLeft' (fun _ ↦ F) idxEquiv)
    let Pmat : Matrix (Fin r × ι) colTrunc (MvPolynomial (Fin nVar) F) :=
      Matrix.of fun (i, j) c ↦
        match c with
        | Sum.inl (i', d) => if i = i' then MvPolynomial.C ((α j) ^ (d : ℕ)) else 0
        | Sum.inr d =>
          if hj : j ∈ E then
            -(MvPolynomial.X (idxEquiv (i, ⟨j, hj⟩)) * MvPolynomial.C ((α j) ^ (d : ℕ)))
          else
            -(MvPolynomial.C ((f i).eval (α j) * (α j) ^ (d : ℕ)))
    let P : MvPolynomial (Fin nVar) F := (Pmat.submatrix rowEmb colEmb).det
    have hP_eval : ∀ yE : Fin r → E → F,
        MvPolynomial.eval (varEquiv yE) P = ((B yE).submatrix rowEmb colEmb).det := by
      intro yE
      change (MvPolynomial.eval (varEquiv yE)) (Pmat.submatrix rowEmb colEmb).det = _
      rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]
      congr 1
      ext a b
      simp only [Matrix.submatrix_apply, Matrix.map_apply, B, id_eq]
      rcases rowEmb a with ⟨i, j⟩
      rcases colEmb b with ⟨i', d⟩ | d
      · dsimp only [Pmat]
        simp only [Matrix.of_apply, htrunc_inl, sprKeyEquationMatrix_apply_inl]
        split_ifs <;> simp
      · dsimp only [Pmat]
        simp only [Matrix.of_apply, htrunc_inr, sprKeyEquationMatrix_apply_inr, Fin.val_castSucc]
        by_cases hj : j ∈ E
        · simp only [hj, ↓reduceDIte, map_neg, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
          rw [sprSpliceY_apply_mem α f yE i hj]
          simp [varEquiv, Equiv.piCongrLeft'_apply]
        · simp only [hj, ↓reduceDIte, map_neg, MvPolynomial.eval_C]
          rw [sprSpliceY_apply_notMem α f yE i hj]
    have hP_ne0 : P ≠ 0 := fun h0 ↦ by
      have h := hP_eval yE₀
      rw [h0, map_zero] at h
      exact hdet0 h.symm
    have hP_deg : P.totalDegree ≤ e := by
      rw [show P = (Pmat.submatrix rowEmb colEmb).det from rfl, Matrix.det_apply]
      refine MvPolynomial.totalDegree_finsetSum_le fun σ _ ↦
        (MvPolynomial.totalDegree_smul_le _ _).trans
          ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
      have hterm : ∀ b : Fin (Fintype.card colTrunc),
          ((Pmat.submatrix rowEmb colEmb) (σ b) b).totalDegree ≤
            if (colEmb b).isRight then 1 else 0 := fun b ↦ by
        simp only [Matrix.submatrix_apply]
        rcases rowEmb (σ b) with ⟨i, j⟩
        rcases colEmb b with ⟨i', d⟩ | d
        · simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, Pmat, Matrix.of_apply]
          split_ifs
          · simp only [MvPolynomial.totalDegree_C, le_refl]
          · simp only [MvPolynomial.totalDegree_zero, le_refl]
        · simp only [Sum.isRight_inr, ↓reduceIte, Pmat, Matrix.of_apply]
          split_ifs
          · rw [MvPolynomial.totalDegree_neg]
            exact (MvPolynomial.totalDegree_mul _ _).trans
              (by simp only [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C,
                add_zero, le_refl])
          · rw [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_C]
            exact Nat.zero_le 1
      calc ∑ b : Fin (Fintype.card colTrunc),
              ((Pmat.submatrix rowEmb colEmb) (σ b) b).totalDegree
          ≤ ∑ b : Fin (Fintype.card colTrunc), if (colEmb b).isRight then 1 else 0 :=
            Finset.sum_le_sum fun b _ ↦ hterm b
        _ = (Finset.univ.filter fun b : Fin (Fintype.card colTrunc) ↦ (colEmb b).isRight).card := by
            rw [Finset.card_filter]
        _ = ((Finset.univ.filter fun b : Fin (Fintype.card colTrunc) ↦
              (colEmb b).isRight).image colEmb).card :=
            (Finset.card_image_of_injective _ colEmb.injective).symm
        _ ≤ (Finset.univ.filter fun c : colTrunc ↦ c.isRight).card := by
            refine Finset.card_le_card fun c hc ↦ ?_
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
            simpa using hb
        _ = e := by
            have hflt : (Finset.univ.filter fun c : colTrunc ↦ c.isRight) =
                (Finset.univ : Finset (Fin e)).image Sum.inr := by
              ext c; rcases c with p | d <;> simp
            rw [hflt, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
              Fintype.card_fin]
    have hbad_sub : (Finset.univ.filter fun yE : Fin r → E → F ↦
        1 < Module.finrank F
          (LinearMap.ker (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE)).mulVecLin)).image
        varEquiv ⊆
        (Fintype.piFinset fun _ : Fin nVar ↦ (Finset.univ : Finset F)).filter
          fun x ↦ MvPolynomial.eval x P = 0 := by
      intro x hx
      obtain ⟨yE, hyE, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyE
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun _ ↦ Finset.mem_univ _, ?_⟩
      rw [hP_eval]
      by_contra hdet_ne
      have hrank_B : Fintype.card colTrunc ≤ (B yE).rank :=
        Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨rowEmb, colEmb, hdet_ne⟩
      have hrank_A : Fintype.card colTrunc ≤
          (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE)).rank := by
        have hcol_le : LinearMap.range (B yE).mulVecLin ≤
            LinearMap.range (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE)).mulVecLin := by
          rintro z ⟨w, rfl⟩
          refine ⟨fun c ↦ if h : ∃ c', truncEmb c' = c then w h.choose else 0, ?_⟩
          ext ⟨i, j⟩
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_apply, dotProduct, Matrix.row_apply, B]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image truncEmb)),
            Finset.sum_image (fun a _ b _ h ↦ truncEmb.injective h)]
          · refine Finset.sum_congr rfl fun c' _ ↦ ?_
            have hex : ∃ a, truncEmb a = truncEmb c' := ⟨c', rfl⟩
            have hch : hex.choose = c' := truncEmb.injective hex.choose_spec
            split_ifs
            rw [hch]; rfl
          · intro c _ hc
            have hnot : ¬ ∃ c', truncEmb c' = c := fun ⟨c', hc'⟩ ↦
              hc (Finset.mem_image.mpr ⟨c', Finset.mem_univ _, hc'⟩)
            simp [hnot]
        rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin] at hcol_le
        exact hrank_B.trans (Submodule.finrank_mono hcol_le)
      have hnull :=
        (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE)).mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fintype_fun_eq_card, Matrix.range_mulVecLin,
        Matrix.finrank_span_range_col] at hnull
      change (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE)).rank +
          Module.finrank F
            (LinearMap.ker (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE)).mulVecLin) =
          Fintype.card colFull at hnull
      have hcards : Fintype.card colFull = Fintype.card colTrunc + 1 := by
        simp [colFull, colTrunc]; omega
      omega
    have hsz := MvPolynomial.schwartz_zippel_totalDegree hP_ne0 (Finset.univ : Finset F)
    have hcard_bad : (Finset.univ.filter fun yE : Fin r → E → F ↦
        1 < Module.finrank F
          (LinearMap.ker (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE)).mulVecLin)).card ≤
        ((Fintype.piFinset fun _ : Fin nVar ↦ (Finset.univ : Finset F)).filter
          fun x ↦ MvPolynomial.eval x P = 0).card := by
      rw [← Finset.card_image_of_injective _ varEquiv.injective]
      exact Finset.card_le_card hbad_sub
    have hqpos : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) := by
      exact_mod_cast (Fintype.card_pos (α := F))
    have hqNpos : (0 : ℚ≥0) < ((Fintype.card F : ℚ≥0) ^ nVar) := pow_pos hqpos nVar
    have hsz' : (((Finset.univ.filter fun yE : Fin r → E → F ↦ 1 < Module.finrank F
          (LinearMap.ker (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE)).mulVecLin)).card :
          ℕ) : ℚ≥0) * (Fintype.card F : ℚ≥0) ≤
        (e : ℚ≥0) * ((Fintype.card F : ℚ≥0) ^ nVar) := by
      have h1 : (((Finset.univ.filter fun yE : Fin r → E → F ↦ 1 < Module.finrank F
            (LinearMap.ker (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE)).mulVecLin)).card :
            ℕ) : ℚ≥0) / ((Fintype.card F : ℚ≥0) ^ nVar) ≤
          (e : ℚ≥0) / (Fintype.card F : ℚ≥0) :=
        calc (((Finset.univ.filter fun yE : Fin r → E → F ↦ 1 < Module.finrank F
                (LinearMap.ker (sprKeyEquationMatrix α r k e
                  (sprSpliceY α E f yE)).mulVecLin)).card : ℕ) : ℚ≥0) /
                ((Fintype.card F : ℚ≥0) ^ nVar)
            ≤ (((Fintype.piFinset fun _ : Fin nVar ↦ (Finset.univ : Finset F)).filter
                (fun x ↦ MvPolynomial.eval x P = 0)).card : ℚ≥0) /
                ((Fintype.card F : ℚ≥0) ^ nVar) := by gcongr
          _ ≤ (P.totalDegree : ℚ≥0) / (Fintype.card F : ℚ≥0) := by
              simpa [Finset.card_univ] using hsz
          _ ≤ (e : ℚ≥0) / (Fintype.card F : ℚ≥0) := by gcongr
      rwa [div_le_div_iff₀ hqNpos hqpos] at h1
    have hnat : (Finset.univ.filter fun yE : Fin r → E → F ↦ 1 < Module.finrank F
          (LinearMap.ker (sprKeyEquationMatrix α r k e (sprSpliceY α E f yE)).mulVecLin)).card *
          Fintype.card F ≤
        e * (Fintype.card F) ^ nVar := by exact_mod_cast hsz'
    have hcard_dom : Fintype.card (Fin r → E → F) = (Fintype.card F) ^ nVar := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ← pow_mul,
        mul_comm e r]
    rwa [hcard_dom]

/-- **Bleichenbacher–Kiayias–Yung (2003) Unique-Kernel Bound**: for a fixed degree-`< k` polynomial
tuple `f` and a uniformly random error matrix `yE : Fin r → E → F` supported on `E` with
`(r + 1) * E.card ≤ r * (Fintype.card ι - k)`, the probability that the SPR key-equation kernel has
dimension strictly greater than `1` is at most `E.card / Fintype.card F`, and the unique-kernel
(`finrank = 1`) success probability is at least `1 - E.card / Fintype.card F`. -/
theorem prob_finrank_ker_sprKeyEquationMatrix_gt_one_le_bky {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι] {α : ι → F} (hα : Function.Injective α) {r k : ℕ}
    (hr : 1 ≤ r) (hk : k ≤ Fintype.card ι) {E : Finset ι}
    (hbound : (r + 1) * E.card ≤ r * (Fintype.card ι - k))
    {f : Fin r → F[X]} (hf : ∀ i, f i ∈ Polynomial.degreeLT F k) :
    let _mSpace : MeasurableSpace (Fin r → E → F) := ⊤
    let μ : MeasureTheory.Measure (Fin r → E → F) :=
      MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin r → E → F))
    μ {yE | 1 < Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin)} ≤
        (E.card : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ∧
      1 - (E.card : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ≤
        μ {yE | Module.finrank F
          (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin) =
            1} := by
  let _mSpace : MeasurableSpace (Fin r → E → F) := ⊤
  have _ : MeasurableSingletonClass (Fin r → E → F) := ⟨fun _ ↦ trivial⟩
  let μ : MeasureTheory.Measure (Fin r → E → F) :=
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Fin r → E → F))
  have hbad_le : μ {yE | 1 < Module.finrank F
      (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin)} ≤
      (E.card : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
    classical
    rw [MeasureTheory.Measure.uniformOfFinset_apply, Finset.card_univ]
    simp only [Set.mem_ofPred_eq]
    exact ennreal_div_le_div_of_mul_le Finset.univ_nonempty.card_pos.ne'
      Fintype.card_pos.ne' (bky_finset_card_bound hα hr hk hbound hf)
  refine ⟨hbad_le, ?_⟩
  have _ : MeasureTheory.IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformOfFinset_univ
  have hsum :
      μ {yE | 1 < Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin)} +
      μ {yE | Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin) =
          1} = 1 := by
    rw [← compl_finrank_ker_sprKeyEquationMatrix_eq_one hf,
      MeasureTheory.measure_add_measure_compl (s := _)]
    · exact MeasureTheory.measure_univ
    · trivial
  have h1 : 1 - (E.card : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ≤
      1 - μ {yE | 1 < Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin)} :=
    tsub_le_tsub_left hbad_le 1
  have h2 : 1 - μ {yE | 1 < Module.finrank F
      (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin)} =
      μ {yE | Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card (sprSpliceY α E f yE)).mulVecLin) =
          1} := by
    rw [← hsum, ENNReal.add_sub_cancel_left (MeasureTheory.measure_ne_top μ _)]
  exact h1.trans_eq h2

/-- **Averaged BKY Unique-Kernel Bound** over uniformly random messages
`f : Fin r → Polynomial.degreeLT F k` and uniformly random error matrices `yE : Fin r → E → F`:
the joint probability of an ambiguous key-equation kernel (`1 < finrank`) is at most
`E.card / Fintype.card F`. -/
theorem prob_finrank_ker_sprKeyEquationMatrix_gt_one_le_bky_uniform_msg {F ι : Type*} [Field F]
    [Fintype F] [Fintype ι] [DecidableEq ι] {α : ι → F} (hα : Function.Injective α) {r k : ℕ}
    (hr : 1 ≤ r) (hk : k ≤ Fintype.card ι) {E : Finset ι}
    (hbound : (r + 1) * E.card ≤ r * (Fintype.card ι - k)) :
    let _fDeg : Fintype (Polynomial.degreeLT F k) :=
      Fintype.ofEquiv (Fin k → F) (Polynomial.degreeLTEquiv F k).symm.toEquiv
    let _mSpace : MeasurableSpace ((Fin r → Polynomial.degreeLT F k) × (Fin r → E → F)) := ⊤
    let μ : MeasureTheory.Measure ((Fin r → Polynomial.degreeLT F k) × (Fin r → E → F)) :=
      MeasureTheory.Measure.uniformOfFinset Finset.univ
    μ {p | 1 < Module.finrank F
      (LinearMap.ker (sprKeyEquationMatrix α r k E.card
        (sprSpliceY α E (fun i ↦ (p.1 i).val) p.2)).mulVecLin)} ≤
      (E.card : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  dsimp only
  let _fDeg : Fintype (Polynomial.degreeLT F k) :=
    Fintype.ofEquiv (Fin k → F) (Polynomial.degreeLTEquiv F k).symm.toEquiv
  let _mSpace : MeasurableSpace ((Fin r → Polynomial.degreeLT F k) × (Fin r → E → F)) := ⊤
  have _ : MeasurableSingletonClass ((Fin r → Polynomial.degreeLT F k) × (Fin r → E → F)) :=
    ⟨fun _ ↦ trivial⟩
  rw [MeasureTheory.Measure.uniformOfFinset_apply]
  simp only [Set.mem_ofPred_eq]
  have hfib : (Finset.univ.filter fun p : (Fin r → Polynomial.degreeLT F k) × (Fin r → E → F) ↦
      1 < Module.finrank F
        (LinearMap.ker (sprKeyEquationMatrix α r k E.card
          (sprSpliceY α E (fun i ↦ (p.1 i).val) p.2)).mulVecLin)).card =
      ∑ f : Fin r → Polynomial.degreeLT F k,
        (Finset.univ.filter fun yE : Fin r → E → F ↦ 1 < Module.finrank F
          (LinearMap.ker (sprKeyEquationMatrix α r k E.card
            (sprSpliceY α E (fun i ↦ (f i).val) yE)).mulVecLin)).card := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.card_filter]
  have hsum_nat :
      (Finset.univ.filter fun p : (Fin r → Polynomial.degreeLT F k) × (Fin r → E → F) ↦
        1 < Module.finrank F
          (LinearMap.ker (sprKeyEquationMatrix α r k E.card
            (sprSpliceY α E (fun i ↦ (p.1 i).val) p.2)).mulVecLin)).card * Fintype.card F ≤
      E.card * (Finset.univ :
        Finset ((Fin r → Polynomial.degreeLT F k) × (Fin r → E → F))).card := by
    rw [hfib, Finset.sum_mul, Finset.card_univ, Fintype.card_prod]
    calc ∑ f : Fin r → Polynomial.degreeLT F k,
          (Finset.univ.filter fun yE : Fin r → E → F ↦ 1 < Module.finrank F
            (LinearMap.ker (sprKeyEquationMatrix α r k E.card
              (sprSpliceY α E (fun i ↦ (f i).val) yE)).mulVecLin)).card * Fintype.card F
        ≤ ∑ _f : Fin r → Polynomial.degreeLT F k, E.card * Fintype.card (Fin r → E → F) :=
          Finset.sum_le_sum fun f _ ↦ bky_finset_card_bound hα hr hk hbound (fun i ↦ (f i).property)
      _ = E.card * (Fintype.card (Fin r → Polynomial.degreeLT F k) *
            Fintype.card (Fin r → E → F)) := by
          simp [Finset.sum_const, mul_left_comm]
  exact ennreal_div_le_div_of_mul_le Finset.univ_nonempty.card_pos.ne'
    Fintype.card_pos.ne' hsum_nat

end BKYProbability

end BKY

end Coding
