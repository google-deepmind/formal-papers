module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AffineDichotomy
import PaperLib.AlgebraicGeometry.LangWeilHypersurface.UltraproductZeroLocus
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import TauCeti.RingTheory.Derivation.FormallyEtale
import TauCeti.RingTheory.Derivation.Localization

/-!
# Jacobian-Smooth Dimension-to-Point-Count Bounds over Prime Fields

Proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the Jacobian
rank versus transcendence dimension inequality in characteristic zero and the resulting uniform
point-count upper bound for smooth locally closed affine loci over prime fields
$\mathbb{Z}/p\mathbb{Z}$.

## Main declarations

* `MvPolynomial.trdeg_quotient_add_rank_jacobiMatrixAt_le`: for any prime ideal
  $\mathfrak{p} \subseteq K[X_0, \dots, X_{n-1}]$ over a characteristic-zero field $K$ containing
  $P_0, \dots, P_{m-1}$,
  \[
    \mathrm{trdeg}_K(K[X_0, \dots, X_{n-1}] / \mathfrak{p}) + \mathrm{rank}\, J_P(x) \le n,
  \]
  where $x_i$ are the coordinate images in $\mathrm{Frac}(K[X]/\mathfrak{p})$.
* `MvPolynomial.exists_card_zeroLocus_open_le_pow_of_jacobianRank_param`: uniform parametric bound
  $|Z_{\mathbb{Z}/p\mathbb{Z}}(P(a, \cdot)) \cap D(g(a, \cdot))| \le C p^{n - r}$ whenever the
  fiber Jacobian over every characteristic-zero field has rank at least $r$ on $Z(P) \cap D(g)$.
* `MvPolynomial.exists_card_zeroLocus_open_le_pow_of_jacobianRank`: non-parametric specialization
  $|Z_{\mathbb{Z}/p\mathbb{Z}}(P) \cap D(g)| \le C p^{n - r}$.
* `MvPolynomial.hyperbola_jacobianRank_and_uniform_bound`,
  `MvPolynomial.zmod_two_sq_pderiv_zero_witness`: positive hyperbola witness (`r = 1` in `Fin 2`)
  and characteristic-$2$ Frobenius sharpness witness (`X 0 ^ 2` over `ZMod 2`).

## References

* Zi Li Lim, *Uniform nonlinear Szemer\'{e}di theorem for corners in finite fields*,
  arXiv:2501.04887 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Cardinal IntermediateField.algebraAdjoinAdjoin

namespace MvPolynomial

/-! ### 1. Characteristic-zero Jacobian rank vs. transcendence dimension -/

section JacobianTrdegBound

private lemma aeval_quotient_X {K : Type*} [Field K] {n : ℕ}
    (𝔭 : Ideal (MvPolynomial (Fin n) K)) (f : MvPolynomial (Fin n) K) :
    aeval (fun i ↦ algebraMap (MvPolynomial (Fin n) K ⧸ 𝔭)
      (FractionRing (MvPolynomial (Fin n) K ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 (X i))) f =
      algebraMap (MvPolynomial (Fin n) K ⧸ 𝔭)
        (FractionRing (MvPolynomial (Fin n) K ⧸ 𝔭)) (Ideal.Quotient.mk 𝔭 f) :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext (R := K)
    (g := (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K ⧸ 𝔭) _).comp
      (Ideal.Quotient.mkₐ K 𝔭)) fun _ ↦ by simp) f

private lemma trdeg_fractionRing_eq_quotient {K : Type*} [Field K] {n : ℕ}
    (𝔭 : Ideal (MvPolynomial (Fin n) K)) [𝔭.IsPrime] :
    Algebra.trdeg K (FractionRing (MvPolynomial (Fin n) K ⧸ 𝔭)) =
      Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ 𝔭) := by
  let A := MvPolynomial (Fin n) K ⧸ 𝔭
  let L := FractionRing A
  have : Algebra.IsAlgebraic A L := ⟨fun z ↦ by
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hzb⟩ := IsLocalization.surj (nonZeroDivisors A) z
    refine ⟨Polynomial.C b * Polynomial.X - Polynomial.C a, fun h0 ↦ ?_, by
      simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rw [mul_comm, hzb, sub_self]⟩
    exact nonZeroDivisors.ne_zero hb
      (by simpa using congrArg (fun p : Polynomial A ↦ p.coeff 1) h0)⟩
  have hadd : Algebra.trdeg K A + Algebra.trdeg A L = Algebra.trdeg K L := trdeg_add_eq K A
  rw [trdeg_eq_zero (R := A) (A := L), add_zero] at hadd
  exact hadd.symm

private lemma derivation_aeval_eq_sum_pderiv {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (D : Derivation K L L) (x : Fin n → L) (f : MvPolynomial (Fin n) K) :
    D (aeval x f) = ∑ k : Fin n, aeval x (pderiv k f) * D (x k) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, D.map_algebraMap, pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, D.leibniz, hp, smul_eq_mul, smul_eq_mul]
    have hsplit : ∑ k : Fin n, aeval x (pderiv k (p * X i)) * D (x k) =
        ∑ k : Fin n, (aeval x (pderiv k p) * x i * D (x k) +
          aeval x p * (if k = i then 1 else 0) * D (x k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X, pderiv_X, Pi.single_apply]
      by_cases hki : k = i
      · simp [hki, add_mul]
      · simp [hki, Ne.symm hki]
    rw [hsplit, Finset.sum_add_distrib]
    have hfirst : ∑ k : Fin n, aeval x (pderiv k p) * x i * D (x k) =
        x i * ∑ k : Fin n, aeval x (pderiv k p) * D (x k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsecond : ∑ k : Fin n, aeval x p * (if k = i then (1 : L) else 0) * D (x k) =
        aeval x p * D (x i) := by
      rw [Finset.sum_eq_single i (fun k _ hne ↦ by simp [hne])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      simp
    rw [hfirst, hsecond, add_comm]

/-- **Jacobian--transcendence dimension inequality in characteristic zero**: for any prime ideal
$\mathfrak{p} \subseteq K[X_0, \dots, X_{n-1}]$ over a field $K$ of characteristic zero
containing $P_0, \dots, P_{m-1}$, the transcendence degree of $K[X_0, \dots, X_{n-1}] /
\mathfrak{p}$ over $K$ plus the rank of the Jacobian matrix of $P$ at the generic point
$x_i = \overline{X}_i \in \mathrm{Frac}(K[X_0, \dots, X_{n-1}]/\mathfrak{p})$ is at most $n$. -/
theorem trdeg_quotient_add_rank_jacobiMatrixAt_le {K : Type*} [Field K] [CharZero K] {n m : ℕ}
    (P : Fin m → MvPolynomial (Fin n) K) (𝔭 : Ideal (MvPolynomial (Fin n) K))
    (h𝔭 : 𝔭.IsPrime) (hmem : ∀ j, P j ∈ 𝔭) :
    (Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ 𝔭)).toNat +
      (TauCeti.jacobiMatrixAt
        (fun j ↦ (P j).map (algebraMap K (FractionRing (MvPolynomial (Fin n) K ⧸ 𝔭))))
        (fun i ↦ algebraMap (MvPolynomial (Fin n) K ⧸ 𝔭)
          (FractionRing (MvPolynomial (Fin n) K ⧸ 𝔭))
          (Ideal.Quotient.mk 𝔭 (X i)))).rank ≤ n := by
  classical
  have : 𝔭.IsPrime := h𝔭
  let A := MvPolynomial (Fin n) K ⧸ 𝔭
  let L := FractionRing A
  let x : Fin n → L := fun i ↦ algebraMap A L (Ideal.Quotient.mk 𝔭 (X i))
  have hCharA : CharZero A := ⟨fun a b hab ↦ Nat.cast_injective <|
    (algebraMap K A).injective (by simpa only [map_natCast] using hab)⟩
  have hCharL : CharZero L := ⟨fun a b hab ↦ Nat.cast_injective <|
    (IsFractionRing.injective A L) (by simpa only [map_natCast] using hab)⟩
  have h_alg_BL : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) L := by
    let B := Algebra.adjoin K (Set.range x)
    have hmemB : ∀ a : A, algebraMap A L a ∈ B := fun a ↦ by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hax : algebraMap A L (Ideal.Quotient.mk 𝔭 f) = aeval x f :=
        (aeval_quotient_X 𝔭 f).symm
      rw [hax, show B = (aeval x).range from Algebra.adjoin_range_eq_range_aeval K x]
      exact ⟨f, rfl⟩
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hzb⟩ := IsLocalization.surj (nonZeroDivisors A) z
    let aB : B := ⟨algebraMap A L a, hmemB a⟩
    let bB : B := ⟨algebraMap A L b, hmemB b⟩
    have hbB : bB ≠ 0 := fun h0 ↦ nonZeroDivisors.ne_zero hb <|
      (IsFractionRing.injective A L) (by simpa [bB] using congrArg Subtype.val h0)
    refine ⟨Polynomial.C bB * Polynomial.X - Polynomial.C aB, fun h0 ↦ ?_, ?_⟩
    · exact hbB (by simpa using congrArg (fun p : Polynomial B ↦ p.coeff 1) h0)
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Subalgebra.algebraMap_apply]
      change bB.val * z - aB.val = 0
      rw [mul_comm, hzb, sub_self]
  obtain ⟨t, ht_sub, ht_tb⟩ :=
    exists_isTranscendenceBasis_subset (R := K) (A := L) (Set.range x)
  have ht_fin : t.Finite := (Set.finite_range x).subset ht_sub
  let _ : Fintype t := ht_fin.fintype
  choose idx hidx using fun z : t ↦ ht_sub z.property
  have hidx_inj : Function.Injective idx := fun z₁ z₂ h ↦
    Subtype.ext <| by rw [← hidx z₁, ← hidx z₂, h]
  let I : Finset (Fin n) := Finset.univ.image idx
  let e_I : t ≃ I := (Equiv.ofInjective idx hidx_inj).trans
    (Equiv.subtypeEquivRight fun i ↦ by simp [I])
  let xI : I → L := fun j ↦ x j.val
  have hcomp_eq : xI ∘ e_I = ((↑) : t → L) := funext fun z ↦ hidx z
  have ht_I : IsTranscendenceBasis K xI := (isTranscendenceBasis_equiv' e_I hcomp_eq).mp ht_tb
  have hI_card : I.card = (Algebra.trdeg K A).toNat := by
    have hcard := ht_I.lift_cardinalMk_eq_trdeg
    rw [Cardinal.mk_coe_finset, Cardinal.lift_natCast, Cardinal.lift_id',
      trdeg_fractionRing_eq_quotient 𝔭] at hcard
    have htoNat := congrArg Cardinal.toNat hcard
    simpa using htoNat
  let B_sub := Algebra.adjoin K (Set.range xI)
  let E := IntermediateField.adjoin K (Set.range xI)
  have hCharE : CharZero E := ⟨fun a b hab ↦ Nat.cast_injective <| by
    simpa only [map_natCast] using congrArg (algebraMap E L) hab⟩
  have : PerfectField E := PerfectField.ofCharZero
  have : Algebra.IsAlgebraic E L := ht_I.isAlgebraic_field
  have : Algebra.FormallyEtale E L := Algebra.FormallyEtale.of_isSeparable E L
  let eqB : MvPolynomial I K ≃ₐ[K] B_sub := ht_I.1.aevalEquiv
  let dB : I → Derivation K B_sub L := fun i ↦
    { toLinearMap := (IsScalarTower.toAlgHom K B_sub L).toLinearMap.comp
        (eqB.toLinearMap.comp ((pderiv i).toLinearMap.comp eqB.symm.toLinearMap))
      map_one_eq_zero' := by simp
      leibniz' := fun a b ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
          AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe, map_mul, Derivation.leibniz,
          smul_eq_mul, map_add, IsScalarTower.coe_toAlgHom', Algebra.smul_def,
          Subalgebra.algebraMap_apply]
        rw [eqB.apply_symm_apply, eqB.apply_symm_apply] }
  let D : I → Derivation K L L := fun i ↦
    ((dB i).extendOfIsLocalization (T := E) (nonZeroDivisors B_sub)).extendOfFormallyEtale L
  have hD_diag : ∀ i j : I, D i (x j.val) = if j = i then 1 else 0 := fun i j ↦ by
    have hx_eq : algebraMap B_sub L (eqB (X j)) = x j.val :=
      (ht_I.1.algebraMap_aevalEquiv (X j)).trans (aeval_X xI j)
    have hxj : x j.val = algebraMap E L (algebraMap B_sub E (eqB (X j))) :=
      hx_eq.symm.trans (IsScalarTower.algebraMap_apply B_sub E L (eqB (X j)))
    rw [hxj, Derivation.extendOfFormallyEtale_algebraMap,
      Derivation.extendOfIsLocalization_algebraMap]
    change algebraMap B_sub L (eqB (pderiv i (eqB.symm (eqB (X j))))) = _
    rw [eqB.symm_apply_apply]
    by_cases hji : j = i
    · subst hji
      rw [pderiv_X_self, map_one, map_one, ite_eq_left rfl]
    · rw [pderiv_X_of_ne hji, map_zero, map_zero, ite_eq_right hji]
  let J := TauCeti.jacobiMatrixAt (fun j ↦ (P j).map (algebraMap K L)) x
  let v : I → (Fin n → L) := fun i k ↦ D i (x k)
  have hv_ker : ∀ i : I, v i ∈ LinearMap.ker J.mulVecLin := fun i ↦ by
    rw [LinearMap.mem_ker]
    ext j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, J, TauCeti.jacobiMatrixAt_apply,
      pderiv_map, eval_map, ← aeval_def, Pi.zero_apply, v]
    rw [← derivation_aeval_eq_sum_pderiv (D i) x (P j), aeval_quotient_X 𝔭 (P j),
      Ideal.Quotient.eq_zero_iff_mem.mpr (hmem j), map_zero, (D i).map_zero]
  have hv_li : LinearIndependent L v := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    have hj := congrFun hc j.val
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at hj
    have hsum : ∑ i : I, c i * D i (x j.val) = c j := by
      rw [Finset.sum_eq_single j
        (fun i _ hne ↦ by rw [hD_diag i j, ite_eq_right hne.symm, mul_zero])
        (fun hj' ↦ (hj' (Finset.mem_univ j)).elim), hD_diag j j, ite_eq_left rfl, mul_one]
    rwa [hsum] at hj
  let v_ker : I → LinearMap.ker J.mulVecLin := fun i ↦ ⟨v i, hv_ker i⟩
  have hv_ker_li : LinearIndependent L v_ker :=
    LinearIndependent.of_comp (LinearMap.ker J.mulVecLin).subtype hv_li
  have hI_le_ker : I.card ≤ Module.finrank L (LinearMap.ker J.mulVecLin) := by
    simpa only [Fintype.card_coe] using hv_ker_li.fintype_card_le_finrank
  have h_rank_ker := LinearMap.finrank_range_add_finrank_ker J.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Matrix.finrank_range_mulVecLin] at h_rank_ker
  change (Algebra.trdeg K A).toNat + J.rank ≤ n
  omega

end JacobianTrdegBound

/-! ### 2. Ultraproduct specialization and Jacobian-smooth point-count bounds -/

section SmoothZeroLocusBound

private def elimConst (D : ℕ) : ℕ → ℕ → ℕ
  | 0, n => max 1 (D ^ n)
  | _ + 1, 0 => 1
  | d' + 1, m + 1 =>
    if m + 1 ≤ d' + 1 then 1 else elimConst D (d' + 1) m * D + elimConst D d' m

private lemma card_le_elimConst_zero {F : Type*} [Field F] [Fintype F] {D n : ℕ}
    (Z : Finset (Fin n → F))
    (h : ∀ ι : Fin 1 ↪ Fin n, ∃ P : MvPolynomial (Fin 1) F,
      P ≠ 0 ∧ P.totalDegree ≤ D ∧ ∀ x ∈ Z, eval (x ∘ ι) P = 0) :
    Z.card ≤ elimConst D 0 n * Fintype.card F ^ 0 := by
  classical
  have hFin0 : ∀ r : MvPolynomial (Fin 0) F, r = C (eval Fin.elim0 r) := fun r ↦ by
    induction r using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]
    | mul_X _ k _ => exact Fin.elim0 k
  let ι : Fin n → (Fin 1 ↪ Fin n) := fun i ↦ ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
  choose P hP_ne hP_deg hP_van using fun i ↦ h (ι i)
  let q : Fin n → Polynomial F := fun i ↦ Polynomial.map (eval Fin.elim0) (finSuccEquiv F 0 (P i))
  have hq_ne : ∀ i, q i ≠ 0 := fun i h0 ↦
    hP_ne i <| (finSuccEquiv F 0).injective <| by
      rw [map_zero]; refine AddMonoidAlgebra.ext (DFunLike.ext _ _ fun k ↦ ?_)
      rw [Polynomial.coeff_zero, hFin0 ((finSuccEquiv F 0 (P i)).coeff k), ← Polynomial.coeff_map]
      change C ((q i).coeff k) = 0; rw [h0, Polynomial.coeff_zero, map_zero]
  have hq_deg : ∀ i, (q i).natDegree ≤ D := fun i ↦
    Polynomial.natDegree_map_le.trans <| (natDegree_finSuccEquiv (P i)).le.trans <|
      (degreeOf_le_totalDegree (P i) 0).trans (hP_deg i)
  have hZ_sub : Z ⊆ Fintype.piFinset fun i : Fin n ↦ (q i).roots.toFinset := fun x hx ↦ by
    rw [Fintype.mem_piFinset]; intro i
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hq_ne i), Polynomial.IsRoot.def]
    have hcons : (Fin.cons (x i) Fin.elim0 : Fin 1 → F) = x ∘ ι i := by ext t; fin_cases t; rfl
    rw [show (q i).eval (x i) = eval (Fin.cons (x i) Fin.elim0) (P i) from
      (eval_eq_eval_mv_eval' Fin.elim0 (x i) (P i)).symm, hcons]
    exact hP_van i x hx
  calc Z.card
    _ ≤ (Fintype.piFinset fun i : Fin n ↦ (q i).roots.toFinset).card := Finset.card_le_card hZ_sub
    _ = ∏ i : Fin n, (q i).roots.toFinset.card := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin n, D := Finset.prod_le_prod fun i _ ↦
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hq_deg i))
    _ = D ^ n := by simp
    _ ≤ elimConst D 0 n * Fintype.card F ^ 0 := by simp [elimConst]

private lemma card_le_elimConst_mul_pow {F : Type*} [Field F] [Fintype F] (D d n : ℕ)
    (Z : Finset (Fin n → F))
    (h : ∀ ι : Fin (d + 1) ↪ Fin n, ∃ P : MvPolynomial (Fin (d + 1)) F,
      P ≠ 0 ∧ P.totalDegree ≤ D ∧ ∀ x ∈ Z, eval (x ∘ ι) P = 0) :
    Z.card ≤ elimConst D d n * Fintype.card F ^ d := by
  classical
  induction d generalizing n with
  | zero => exact card_le_elimConst_zero Z h
  | succ d' ih_d =>
    induction n with
    | zero =>
      simpa [elimConst] using
        (Z.card_le_univ.trans (by simp)).trans (one_le_pow₀ Fintype.card_pos (n := d' + 1))
    | succ m ih_n =>
      by_cases hmn : m + 1 ≤ d' + 1
      · simp only [elimConst, hmn, ↓reduceIte, one_mul]
        exact (Z.card_le_univ.trans (by simp)).trans (Nat.pow_le_pow_right Fintype.card_pos hmn)
      · set q := Fintype.card F
        let A : Finset (Fin m → F) := Z.image Fin.tail
        let fiber : (Fin m → F) → Finset F := fun y ↦ Finset.univ.filter fun t ↦ Fin.cons t y ∈ Z
        let B : Finset (Fin m → F) := A.filter fun y ↦ D < (fiber y).card
        have hA_card : A.card ≤ elimConst D (d' + 1) m * q ^ (d' + 1) := by
          refine ih_n A fun ι' ↦ ?_
          obtain ⟨P, hP0, hPdeg, hPvan⟩ := h (ι'.trans (Fin.succEmb m))
          exact ⟨P, hP0, hPdeg, fun y hy ↦ by
            obtain ⟨x, hxZ, rfl⟩ := Finset.mem_image.mp hy; exact hPvan x hxZ⟩
        have hB_card : B.card ≤ elimConst D d' m * q ^ d' := by
          refine ih_d m B fun κ ↦ ?_
          let ι : Fin (d' + 2) ↪ Fin (m + 1) :=
            ⟨Fin.cases 0 (fun j ↦ (κ j).succ), fun a b hab ↦ by
              induction a using Fin.cases <;> induction b using Fin.cases
              · rfl
              · simp at hab; exact absurd hab.symm (Fin.succ_ne_zero _)
              · simp at hab
              · exact congrArg Fin.succ (κ.injective (Fin.succ_inj.mp (by simpa using hab)))⟩
          obtain ⟨P, hP0, hPdeg, hPvan⟩ := h ι
          let Q := finSuccEquiv F (d' + 1) P
          have hQ_ne : Q ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv F (d' + 1)).injective).mpr hP0
          have hlc_ne : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
          have hdeg_sum : (Q.coeff Q.natDegree).totalDegree + Q.natDegree ≤ D :=
            (totalDegree_coeff_finSuccEquiv_add_le P Q.natDegree hlc_ne).trans hPdeg
          refine ⟨Q.coeff Q.natDegree, hlc_ne, by omega, fun y hy ↦ ?_⟩
          have hyB : D < (fiber y).card := (Finset.mem_filter.mp hy).2
          let qy : Polynomial F := Polynomial.map (eval (y ∘ κ)) Q
          have hqy_zero : qy = 0 := by
            by_contra hqy_ne
            have hsub : fiber y ⊆ qy.roots.toFinset := fun t ht ↦ by
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hqy_ne, Polynomial.IsRoot.def]
              have hcons : Fin.cons t y ∘ ι = Fin.cons t (y ∘ κ) := by
                ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
              rw [show qy.eval t = eval (Fin.cons t (y ∘ κ)) P from
                (eval_eq_eval_mv_eval' (y ∘ κ) t P).symm, ← hcons]
              exact hPvan _ (Finset.mem_filter.mp ht).2
            have hcard_le : (fiber y).card ≤ D :=
              (Finset.card_le_card hsub).trans <| (Multiset.toFinset_card_le _).trans <|
                (Polynomial.card_roots' _).trans <| Polynomial.natDegree_map_le.trans (by omega)
            omega
          have hc0 : qy.coeff Q.natDegree = 0 := by rw [hqy_zero, Polynomial.coeff_zero]
          rwa [Polynomial.coeff_map] at hc0
        have hZ_sub : Z ⊆ A.biUnion fun y ↦ (fiber y).image (fun t ↦ Fin.cons t y) := fun x hx ↦
          Finset.mem_biUnion.mpr ⟨Fin.tail x, Finset.mem_image_of_mem _ hx,
            Finset.mem_image.mpr ⟨x 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simpa only [Fin.cons_self_tail] using hx⟩, Fin.cons_self_tail x⟩⟩
        have hZ_sum : Z.card ≤ ∑ y ∈ A, (fiber y).card :=
          (Finset.card_le_card hZ_sub).trans (Finset.card_biUnion_le.trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le))
        have hsplit := (Finset.sum_filter_add_sum_filter_not A (fun y ↦ D < (fiber y).card)
          (fun y ↦ (fiber y).card)).symm
        have hsum_B : ∑ y ∈ B, (fiber y).card ≤ B.card * q :=
          (Finset.sum_le_sum fun y _ ↦ (fiber y).card_le_univ).trans (by simp [q])
        have hsum_notB :
            ∑ y ∈ A.filter (fun y ↦ ¬ D < (fiber y).card), (fiber y).card ≤ A.card * D :=
          (Finset.sum_le_card_nsmul _ _ D fun _ hy ↦ not_lt.mp (Finset.mem_filter.mp hy).2).trans
            (by simpa only [smul_eq_mul] using
              Nat.mul_le_mul_right D (Finset.card_le_card (Finset.filter_subset _ A)))
        rw [hsplit] at hZ_sum
        simp only [elimConst, hmn, ↓reduceIte]
        calc Z.card
          _ ≤ B.card * q + A.card * D := hZ_sum.trans (Nat.add_le_add hsum_B hsum_notB)
          _ ≤ (elimConst D d' m * q ^ d') * q + (elimConst D (d' + 1) m * q ^ (d' + 1)) * D :=
              Nat.add_le_add (Nat.mul_le_mul_right q hB_card) (Nat.mul_le_mul_right D hA_card)
          _ = (elimConst D (d' + 1) m * D + elimConst D d' m) * q ^ (d' + 1) := by
              rw [pow_succ]; ring

private lemma embedPoly_eq_coe_of_eventually_supp {u : Ultrafilter ℕ} {F : ℕ → Type}
    [∀ k, CommRing (F k)] {σ : Type*}
    {p : MvPolynomial σ ((u : Filter ℕ).Product F)} {pk : (k : ℕ) → MvPolynomial σ (F k)}
    (hcoeff : ∀ m, p.coeff m =
      (((fun k ↦ (pk k).coeff m : (k : ℕ) → F k) : (u : Filter ℕ).Product F)))
    (hsupp : ∀ᶠ k in (u : Filter ℕ), (pk k).support ⊆ p.support) :
    UltraMvPoly.embedPoly (u := u) p =
      (pk : (u : Filter ℕ).Product (fun k ↦ MvPolynomial σ (F k))) := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.sum_congr rfl fun m (_ : m ∈ p.support) ↦ by
    rw [hcoeff m, UltraMvPoly.embedPoly_monomial], ← Filter.Product.coe_sum]
  refine Filter.Product.coe_eq.mpr (hsupp.mono fun k hk ↦ ?_)
  simp only [Finset.sum_apply]
  rw [← Finset.sum_subset hk fun m _ hnot ↦ by rw [notMem_support_iff.mp hnot, map_zero],
    ← (pk k).as_sum]

private lemma exists_elim_poly_of_trdeg_le {K : Type*} [Field K] {n m d : ℕ}
    (P : Fin m → MvPolynomial (Fin n) K)
    (htrdeg : ∀ 𝔭 : Ideal (MvPolynomial (Fin n) K), 𝔭.IsPrime → (∀ j, P j ∈ 𝔭) →
      (Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ 𝔭)).toNat ≤ d)
    (ι : Fin (d + 1) ↪ Fin n) :
    ∃ (G : MvPolynomial (Fin (d + 1)) K) (Q : Fin m → MvPolynomial (Fin n) K),
      G ≠ 0 ∧ rename ι G = ∑ j : Fin m, Q j * P j := by
  classical
  let I : Ideal (MvPolynomial (Fin n) K) := Ideal.span (Set.range P)
  let minP := (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).toFinset
  have hex_f : ∀ 𝔭 ∈ minP, ∃ f : MvPolynomial (Fin (d + 1)) K,
      f ≠ 0 ∧ rename ι f ∈ 𝔭 := fun 𝔭 h𝔭 ↦ by
    have h𝔭_min : 𝔭 ∈ I.minimalPrimes := (Set.Finite.mem_toFinset _).mp h𝔭
    have : 𝔭.IsPrime := h𝔭_min.1.1
    have htoNat := htrdeg 𝔭 h𝔭_min.1.1 fun j ↦ h𝔭_min.1.2 (Ideal.subset_span ⟨j, rfl⟩)
    have htr_lt : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ 𝔭) < Cardinal.aleph0 :=
      (trdeg_le_of_surjective (Ideal.Quotient.mkₐ K 𝔭) Ideal.Quotient.mk_surjective).trans_lt
        (by rw [MvPolynomial.trdeg_of_isDomain]; simp)
    have htr_le_d : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ 𝔭) ≤ d := by
      rw [← Cardinal.cast_toNat_of_lt_aleph0 htr_lt]; exact Nat.cast_le.mpr htoNat
    have hnot_indep :
        ¬ AlgebraicIndependent K (fun i : Fin (d + 1) ↦ Ideal.Quotient.mk 𝔭 (X (ι i))) := by
      intro hind; have hcard := hind.lift_cardinalMk_le_trdeg
      simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast,
        Cardinal.lift_id'] at hcard
      exact absurd (Nat.cast_le.mp (hcard.trans htr_le_d)) (by omega)
    rw [algebraicIndependent_iff] at hnot_indep; push Not at hnot_indep
    obtain ⟨f, hf0, hf_ne⟩ := hnot_indep
    have haev : aeval (fun i : Fin (d + 1) ↦ Ideal.Quotient.mk 𝔭 (X (ι i))) f =
        Ideal.Quotient.mk 𝔭 (rename ι f) :=
      AlgHom.congr_fun (MvPolynomial.algHom_ext (R := K)
        (g := (Ideal.Quotient.mkₐ K 𝔭).comp (rename ι)) fun _ ↦ by simp) f
    exact ⟨f, hf_ne, Ideal.Quotient.eq_zero_iff_mem.mp (haev ▸ hf0)⟩
  choose f hf_ne hf_mem using hex_f
  let F₀ : MvPolynomial (Fin (d + 1)) K := ∏ 𝔭 ∈ minP.attach, f 𝔭.val 𝔭.property
  have hF₀_ne : F₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun 𝔭 _ ↦ hf_ne 𝔭.val 𝔭.property
  have hF₀_rad : rename ι F₀ ∈ I.radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]; intro 𝔭 h𝔭
    have h𝔭_fin : 𝔭 ∈ minP := (Set.Finite.mem_toFinset _).mpr h𝔭
    obtain ⟨q, hq⟩ := (rename (R := K) ι).toRingHom.map_dvd
      (Finset.dvd_prod_of_mem _ (Finset.mem_attach minP ⟨𝔭, h𝔭_fin⟩))
    exact hq ▸ 𝔭.mul_mem_right q (hf_mem 𝔭 h𝔭_fin)
  obtain ⟨M, hM⟩ := Ideal.mem_radical_iff.mp hF₀_rad
  let G : MvPolynomial (Fin (d + 1)) K := F₀ ^ M
  have hG_mem : rename ι G ∈ I := by rwa [show rename ι G = (rename ι F₀) ^ M from map_pow _ _ _]
  obtain ⟨Q, hQ⟩ := Ideal.mem_span_range_iff_exists_fun.mp hG_mem
  exact ⟨G, Q, pow_ne_zero M hF₀_ne, hQ.symm⟩

private lemma exists_affineCommonZeroCard_le_pow_of_ultra_primeDim_le (n m deg d : ℕ)
    (Cond : ∀ (F : Type) [Field F] [Fintype F], (Fin m → MvPolynomial (Fin n) F) → Prop)
    (hUltra : ∀ (u : Ultrafilter ℕ) (F : ℕ → Type) [∀ k, Field (F k)] [∀ k, Fintype (F k)]
      (Pk : (k : ℕ) → Fin m → MvPolynomial (Fin n) (F k))
      (Q : Fin m → MvPolynomial (Fin n) ((u : Filter ℕ).Product F)),
      (∀ N : ℕ, ∀ᶠ k in (u : Filter ℕ), N ≤ Fintype.card (F k)) → (∀ k, Cond (F k) (Pk k)) →
      ((∀ j e, (Q j).coeff e =
          (((fun k ↦ (Pk k j).coeff e : (k : ℕ) → F k) : (u : Filter ℕ).Product F))) ∧
        ∀ j, ∀ᶠ k in (u : Filter ℕ), (Pk k j).support ⊆ (Q j).support) →
      ∀ 𝔭 : Ideal (MvPolynomial (Fin n) ((u : Filter ℕ).Product F)), 𝔭.IsPrime →
        (∀ j, Q j ∈ 𝔭) →
        (Algebra.trdeg ((u : Filter ℕ).Product F)
          (MvPolynomial (Fin n) ((u : Filter ℕ).Product F) ⧸ 𝔭)).toNat ≤ d) :
    ∃ C : ℕ, ∀ (F : Type) [Field F] [Fintype F] (P : Fin m → MvPolynomial (Fin n) F),
      (∀ j, (P j).totalDegree ≤ deg) → Cond F P →
      affineCommonZeroCard F P ≤ C * Fintype.card F ^ d := by
  classical
  by_contra! hfail
  have hstep : ∀ k : ℕ, ∃ (Fk : Type) (_ : Field Fk) (_ : Fintype Fk)
      (Pk : Fin m → MvPolynomial (Fin n) Fk),
      k + 1 ≤ Fintype.card Fk ∧ (∀ j, (Pk j).totalDegree ≤ deg) ∧ Cond Fk Pk ∧
      (k + 1) * Fintype.card Fk ^ d < affineCommonZeroCard Fk Pk := fun k ↦ by
    let Ck := max (k + 1) ((k + 1) ^ n)
    obtain ⟨Fk, _, _, Pk, hdeg, hcond, hgt⟩ := hfail Ck
    have hcard_le : affineCommonZeroCard Fk Pk ≤ Fintype.card Fk ^ n := by
      rw [affineCommonZeroCard_eq_card_finset]
      exact (affineCommonZeroFinset Fk Pk).card_le_univ.trans (by simp)
    have hk_card : k + 1 ≤ Fintype.card Fk := by
      by_contra! hlt
      have hpow_le : Fintype.card Fk ^ n ≤ Ck :=
        (Nat.pow_le_pow_left hlt.le n).trans (le_max_right _ _)
      have hle : affineCommonZeroCard Fk Pk ≤ Ck * Fintype.card Fk ^ d :=
        (hcard_le.trans hpow_le).trans
          (by simpa using Nat.mul_le_mul_left Ck (one_le_pow₀ Fintype.card_pos (n := d)))
      omega
    exact ⟨Fk, inferInstance, inferInstance, Pk, hk_card, hdeg, hcond,
      (Nat.mul_le_mul_right _ (le_max_left _ _)).trans_lt hgt⟩
  choose F hField hFintype Pk hFcard hPdeg hPcond hZgt using hstep
  let : ∀ k, Field (F k) := hField; let : ∀ k, Fintype (F k) := hFintype
  let u : Ultrafilter ℕ := Ultrafilter.of cofinite
  have hu_ge : ∀ N : ℕ, ∀ᶠ k in (u : Filter ℕ), N ≤ k := fun N ↦
    Ultrafilter.of_le cofinite
      (Filter.mem_cofinite.mpr ((Set.finite_lt_nat N).subset fun k hk ↦ by simpa using hk))
  have hCard : ∀ N : ℕ, ∀ᶠ k in (u : Filter ℕ), N ≤ Fintype.card (F k) := fun N ↦
    (hu_ge N).mono fun k hk ↦ hk.trans ((Nat.le_succ k).trans (hFcard k))
  let K := (u : Filter ℕ).Product F
  let P : Fin m → MvPolynomial (Fin n) K :=
    fun j ↦ UltraMvPoly.ofMvPoly (u := u) deg (fun k ↦ Pk k j)
  have hP_coeff : ∀ j e, (P j).coeff e = (((fun k ↦ (Pk k j).coeff e : (k : ℕ) → F k) : K)) :=
    fun j e ↦ UltraMvPoly.coeff_ofMvPoly (fun k ↦ Pk k j) (fun k ↦ hPdeg k j) e
  have hP_supp : ∀ j, ∀ᶠ k in (u : Filter ℕ), (Pk k j).support ⊆ (P j).support := fun j ↦ by
    refine ((Finset.eventually_all
        ((boundedMonomials n deg).filter fun e ↦ e ∉ (P j).support)).mpr fun e he ↦
      Filter.Product.coe_eq.mp ((hP_coeff j e).symm.trans
        ((notMem_support_iff.mp (Finset.mem_filter.mp he).2).trans
          Filter.Product.coe_zero.symm))).mono fun k hk e he ↦ ?_
    by_contra hnot
    exact mem_support_iff.mp he (hk e (Finset.mem_filter.mpr
      ⟨mem_boundedMonomials_of_sum_le ((le_totalDegree he).trans (hPdeg k j)), hnot⟩))
  have htrdeg := hUltra u F Pk P hCard hPcond ⟨hP_coeff, hP_supp⟩
  choose G Q hG_ne hGQ using fun ι : Fin (d + 1) ↪ Fin n ↦ exists_elim_poly_of_trdeg_le P htrdeg ι
  choose Gk hG_c hG_s hG_d using fun ι ↦ UltraMvPoly.exists_lift_mvPoly (G ι)
  choose Qk hQ_c hQ_s _ using fun (ι : Fin (d + 1) ↪ Fin n) (j : Fin m) ↦
    UltraMvPoly.exists_lift_mvPoly (Q ι j)
  let D : ℕ := (Finset.univ : Finset (Fin (d + 1) ↪ Fin n)).sup fun ι ↦ (G ι).totalDegree
  let ProdN := (u : Filter ℕ).Product (fun k ↦ MvPolynomial (Fin n) (F k))
  have hemP : ∀ j, UltraMvPoly.embedPoly (u := u) (P j) = ((fun k ↦ Pk k j) : ProdN) :=
    fun j ↦ embedPoly_eq_coe_of_eventually_supp (hP_coeff j) (hP_supp j)
  have hι_ev : ∀ ι : Fin (d + 1) ↪ Fin n, ∀ᶠ k in (u : Filter ℕ),
      Gk ι k ≠ 0 ∧ rename ι (Gk ι k) = ∑ j : Fin m, Qk ι j k * Pk k j := fun ι ↦ by
    obtain ⟨e₀, he₀⟩ := support_nonempty.mpr (hG_ne ι)
    have hne_ev : ∀ᶠ k in (u : Filter ℕ), Gk ι k ≠ 0 :=
      ((u.eventually_not (p := fun k ↦ (Gk ι k).coeff e₀ = 0)).mpr fun h0 ↦
        mem_support_iff.mp he₀ ((hG_c ι e₀).trans (Filter.Product.coe_eq.mpr h0))).mono
        fun k hk h0 ↦ hk (by simp [h0])
    have hemG : UltraMvPoly.embedPoly (u := u) (rename ι (G ι)) =
        (((fun k ↦ rename ι (Gk ι k)) : (k : ℕ) → MvPolynomial (Fin n) (F k)) : ProdN) := by
      rw [UltraMvPoly.embedPoly_rename, UltraMvPoly.embedPoly_eq_coe_of_lift (hG_c ι) (hG_s ι),
        UltraMvPoly.mapRingHom_coe]; rfl
    have h := congrArg (UltraMvPoly.embedPoly (u := u)) (hGQ ι)
    have hrhs : UltraMvPoly.embedPoly (u := u) (∑ j : Fin m, Q ι j * P j) =
        (((fun k ↦ ∑ j : Fin m, Qk ι j k * Pk k j) :
          (k : ℕ) → MvPolynomial (Fin n) (F k)) : ProdN) := by
      rw [map_sum, Finset.sum_congr rfl fun j _ ↦ by
        rw [map_mul, UltraMvPoly.embedPoly_eq_coe_of_lift (hQ_c ι j) (hQ_s ι j), hemP j,
          ← Filter.Product.coe_mul], ← Filter.Product.coe_sum]
      congr 1; ext k; simp [Finset.sum_apply]
    rw [hemG, hrhs, Filter.Product.coe_eq] at h
    exact hne_ev.and h
  obtain ⟨k, hk_ge, hk_all⟩ :=
    ((hu_ge (elimConst D d n)).and (Filter.eventually_all.mpr hι_ev)).exists
  have hZ_le : (affineCommonZeroFinset (F k) (Pk k)).card ≤
      elimConst D d n * Fintype.card (F k) ^ d := by
    refine card_le_elimConst_mul_pow D d n (affineCommonZeroFinset (F k) (Pk k)) fun ι ↦
      ⟨Gk ι k, (hk_all ι).1,
        (hG_d ι k).trans (Finset.le_sup (f := fun κ ↦ (G κ).totalDegree) (Finset.mem_univ ι)),
        fun x hx ↦ ?_⟩
    have hx0 := (mem_affineCommonZeroFinset_iff (F := F k)).mp hx
    rw [← eval_rename, (hk_all ι).2, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [map_mul, hx0 j, mul_zero]
  rw [card_affineCommonZeroFinset] at hZ_le
  have hlt : elimConst D d n * Fintype.card (F k) ^ d < (k + 1) * Fintype.card (F k) ^ d :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hk_ge) (pow_pos Fintype.card_pos d)
  have hZk := hZgt k
  omega

private noncomputable def specPoly {R : Type*} [CommRing R] {pdim n : ℕ}
    (a : Fin pdim → R) (f : MvPolynomial (Fin pdim ⊕ Fin n) ℤ) : MvPolynomial (Fin (n + 1)) R :=
  aeval (Sum.elim (fun i ↦ C (a i)) (fun i ↦ X i.castSucc)) f

private lemma specPoly_C {R : Type*} [CommRing R] {pdim n : ℕ} (a : Fin pdim → R) (z : ℤ) :
    specPoly (n := n) a (C z) = C (z : R) := by simp [specPoly]

private lemma aeval_specPoly {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {pdim n : ℕ} (a : Fin pdim → R) (x : Fin (n + 1) → S)
    (f : MvPolynomial (Fin pdim ⊕ Fin n) ℤ) :
    aeval x (specPoly a f) =
      aeval (Sum.elim (fun i ↦ algebraMap R S (a i)) (x ∘ Fin.castSucc)) f := by
  induction f using MvPolynomial.induction_on with
  | C z => simp [specPoly]
  | add p q hp hq => simp only [specPoly, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p s hp =>
    simp only [specPoly, map_mul, aeval_X] at hp ⊢; cases s <;> simp [hp]

private lemma eval_specPoly {R : Type*} [CommRing R] {pdim n : ℕ}
    (a : Fin pdim → R) (x : Fin (n + 1) → R) (f : MvPolynomial (Fin pdim ⊕ Fin n) ℤ) :
    eval x (specPoly a f) =
      eval (Sum.elim a (x ∘ Fin.castSucc)) (map (Int.castRingHom R) f) := by
  rw [← aeval_eq_eval, aeval_specPoly, eval_map,
    Subsingleton.elim (Int.castRingHom R) (algebraMap ℤ R), ← aeval_def]; congr 1

private lemma map_specPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {pdim n : ℕ} (a : Fin pdim → R) (f : MvPolynomial (Fin pdim ⊕ Fin n) ℤ) :
    (specPoly a f).map φ = specPoly (φ ∘ a) f := by
  induction f using MvPolynomial.induction_on with
  | C z => rw [specPoly_C, specPoly_C, map_C, map_intCast]
  | add p q hp hq => simp only [specPoly, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p s hp =>
    simp only [specPoly, map_mul, aeval_X] at hp ⊢; cases s <;> simp [hp]

private lemma totalDegree_specPoly_le {R : Type*} [CommRing R] {pdim n : ℕ}
    (a : Fin pdim → R) (f : MvPolynomial (Fin pdim ⊕ Fin n) ℤ) :
    (specPoly a f).totalDegree ≤ f.totalDegree := by
  classical
  let v : Fin pdim ⊕ Fin n → MvPolynomial (Fin (n + 1)) R :=
    Sum.elim (fun i ↦ C (a i)) (fun i ↦ X i.castSucc)
  have hv_deg : ∀ s, (v s).totalDegree ≤ 1 := fun s ↦ by
    cases s with
    | inl i => simp [v]
    | inr i =>
      change (monomial (Finsupp.single i.castSucc 1) (1 : R)).totalDegree ≤ 1
      exact (totalDegree_monomial_le _ _).trans_eq (by simp)
  conv_lhs => arg 1; rw [specPoly, f.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [aeval_monomial]
  have h1 : (algebraMap ℤ (MvPolynomial (Fin (n + 1)) R) (f.coeff d)).totalDegree = 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial (Fin (n + 1)) R)]; exact totalDegree_C _
  refine (totalDegree_mul _ _).trans ?_
  rw [h1, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ s ∈ d.support, (v s ^ d s).totalDegree
    _ ≤ ∑ s ∈ d.support, d s * (v s).totalDegree := Finset.sum_le_sum fun _ _ ↦ totalDegree_pow _ _
    _ ≤ ∑ s ∈ d.support, d s * 1 := Finset.sum_le_sum fun s _ ↦ Nat.mul_le_mul_left (d s) (hv_deg s)
    _ = d.sum (fun _ k ↦ k) := by simp [Finsupp.sum]
    _ ≤ f.totalDegree := le_totalDegree hd

private lemma pderiv_castSucc_specPoly {R : Type*} [CommRing R] {pdim n : ℕ}
    (a : Fin pdim → R) (i : Fin n) (f : MvPolynomial (Fin pdim ⊕ Fin n) ℤ) :
    pderiv i.castSucc (specPoly a f) = specPoly a (pderiv (Sum.inr i) f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C z => rw [specPoly_C, pderiv_C, pderiv_C, specPoly, map_zero]
  | add p q hp hq => simp only [specPoly, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p s hp =>
    simp only [specPoly, map_mul, aeval_X, pderiv_mul, map_add] at hp ⊢; rw [hp]
    cases s with
    | inl k => simp
    | inr k =>
      simp only [pderiv_X, Pi.single_apply, Sum.inr.injEq]; split_ifs with hki <;> simp [hki]

private lemma pderiv_last_specPoly {R : Type*} [CommRing R] {pdim n : ℕ}
    (a : Fin pdim → R) (f : MvPolynomial (Fin pdim ⊕ Fin n) ℤ) :
    pderiv (Fin.last n) (specPoly a f) = 0 := by
  classical
  induction f using MvPolynomial.induction_on with
  | C z => rw [specPoly_C, pderiv_C]
  | add p q hp hq => simp only [specPoly, map_add] at hp hq ⊢; rw [hp, hq, add_zero]
  | mul_X p s hp =>
    simp only [specPoly, map_mul, aeval_X, pderiv_mul] at hp ⊢
    rw [hp, zero_mul, zero_add]
    cases s with
    | inl k => simp
    | inr k => simp [pderiv_X_of_ne (Fin.castSucc_ne_last k)]

private noncomputable def augSystem (R : Type*) [CommRing R] {pdim n m : ℕ}
    (P : Fin m → MvPolynomial (Fin pdim ⊕ Fin n) ℤ)
    (g : MvPolynomial (Fin pdim ⊕ Fin n) ℤ) (a : Fin pdim → R) :
    Fin (m + 1) → MvPolynomial (Fin (n + 1)) R :=
  Fin.snoc (fun j ↦ specPoly a (P j)) (X (Fin.last n) * specPoly a g - 1)

private lemma augSystem_castSucc {R : Type*} [CommRing R] {pdim n m : ℕ}
    (P : Fin m → MvPolynomial (Fin pdim ⊕ Fin n) ℤ)
    (g : MvPolynomial (Fin pdim ⊕ Fin n) ℤ) (a : Fin pdim → R) (j : Fin m) :
    augSystem R P g a j.castSucc = specPoly a (P j) := by simp [augSystem]

private lemma augSystem_last {R : Type*} [CommRing R] {pdim n m : ℕ}
    (P : Fin m → MvPolynomial (Fin pdim ⊕ Fin n) ℤ)
    (g : MvPolynomial (Fin pdim ⊕ Fin n) ℤ) (a : Fin pdim → R) :
    augSystem R P g a (Fin.last m) = X (Fin.last n) * specPoly a g - 1 := by simp [augSystem]

private lemma map_augSystem {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {pdim n m : ℕ} (P : Fin m → MvPolynomial (Fin pdim ⊕ Fin n) ℤ)
    (g : MvPolynomial (Fin pdim ⊕ Fin n) ℤ) (a : Fin pdim → R) (j : Fin (m + 1)) :
    (augSystem R P g a j).map φ = augSystem S P g (φ ∘ a) j := by
  induction j using Fin.lastCases with
  | cast j₀ => rw [augSystem_castSucc, augSystem_castSucc, map_specPoly]
  | last => rw [augSystem_last, augSystem_last, map_sub, map_mul, map_X, map_one, map_specPoly]

private lemma rank_small_add_one_le_rank_aug {K L : Type*} [Field K] [Field L] [Algebra K L]
    {pdim n m : ℕ} (P : Fin m → MvPolynomial (Fin pdim ⊕ Fin n) ℤ)
    (g : MvPolynomial (Fin pdim ⊕ Fin n) ℤ) (param : Fin pdim → K) (yL : Fin (n + 1) → L)
    (hg_ne : aeval (Sum.elim (fun i ↦ algebraMap K L (param i)) (yL ∘ Fin.castSucc)) g ≠ 0) :
    (Matrix.of fun j i ↦
      aeval (Sum.elim (fun k ↦ algebraMap K L (param k)) (yL ∘ Fin.castSucc))
        (pderiv (Sum.inr i) (P j))).rank + 1 ≤
    (TauCeti.jacobiMatrixAt
      (fun j ↦ (augSystem K P g param j).map (algebraMap K L)) yL).rank := by
  let J_small : Matrix (Fin m) (Fin n) L := Matrix.of fun j i ↦
    aeval (Sum.elim (fun k ↦ algebraMap K L (param k)) (yL ∘ Fin.castSucc))
      (pderiv (Sum.inr i) (P j))
  let J_big : Matrix (Fin (m + 1)) (Fin (n + 1)) L :=
    TauCeti.jacobiMatrixAt (fun j ↦ (augSystem K P g param j).map (algebraMap K L)) yL
  have hEntry_cast : ∀ (j : Fin m) (i : Fin n), J_big j.castSucc i.castSucc = J_small j i :=
    fun j i ↦ by simp only [J_big, J_small, TauCeti.jacobiMatrixAt_apply, Matrix.of_apply,
      pderiv_map, eval_map, ← aeval_def, augSystem_castSucc, pderiv_castSucc_specPoly,
      aeval_specPoly]
  have hEntry_last_col : ∀ j : Fin m, J_big j.castSucc (Fin.last n) = 0 := fun j ↦ by
    simp only [J_big, TauCeti.jacobiMatrixAt_apply, pderiv_map, augSystem_castSucc,
      pderiv_last_specPoly, map_zero]
  have hEntry_corner : J_big (Fin.last m) (Fin.last n) =
      aeval (Sum.elim (fun k ↦ algebraMap K L (param k)) (yL ∘ Fin.castSucc)) g := by
    simp only [J_big, TauCeti.jacobiMatrixAt_apply, pderiv_map, eval_map, ← aeval_def,
      augSystem_last, map_sub, pderiv_mul, pderiv_X_self, pderiv_last_specPoly,
      pderiv_one, mul_zero, add_zero, one_mul, aeval_specPoly, map_zero, sub_zero]
  let ι : (Fin n → L) →ₗ[L] (Fin (n + 1) → L) :=
    { toFun := fun v ↦ Fin.snoc v 0
      map_add' := fun u v ↦ by ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
      map_smul' := fun c v ↦ by ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i }
  have hι_inj : Function.Injective ι := fun u v h ↦ funext fun i ↦ by
    simpa [ι] using congrFun h i.castSucc
  have hι_row : ∀ j : Fin m, ι (J_small.row j) = J_big.row j.castSucc := fun j ↦ by
    ext i; induction i using Fin.lastCases with
    | cast k =>
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Matrix.row_apply]
      exact (hEntry_cast j k).symm
    | last =>
      simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, Matrix.row_apply]
      exact (hEntry_last_col j).symm
  let W_small := (Submodule.span L (Set.range J_small.row)).map ι
  let W_big := Submodule.span L (Set.range J_big.row)
  have hW_le : W_small ≤ W_big := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, hι_row j]
    exact Submodule.subset_span ⟨j.castSucc, rfl⟩
  have hlast_mem : J_big.row (Fin.last m) ∈ W_big := Submodule.subset_span ⟨Fin.last m, rfl⟩
  have hlast_not : J_big.row (Fin.last m) ∉ W_small := by
    rintro ⟨v, _, hv⟩; have hcoord := congrFun hv (Fin.last n)
    simp only [ι, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, Matrix.row_apply,
      hEntry_corner] at hcoord
    exact hg_ne hcoord.symm
  have hW_lt : W_small < W_big := lt_of_le_of_ne hW_le fun hEq ↦ hlast_not (hEq ▸ hlast_mem)
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt hW_lt
  have hfin_eq : Module.finrank L W_small = J_small.rank :=
    (Submodule.equivMapOfInjective ι hι_inj _).symm.finrank_eq.trans
      (Matrix.finrank_span_range_row J_small)
  have hfin_big : Module.finrank L W_big = J_big.rank :=
    Matrix.finrank_span_range_row J_big
  change J_small.rank + 1 ≤ J_big.rank; omega

private lemma rank_add_one_le_rank_aug_of_aeval_eq_zero {K L : Type} [Field K] [Field L]
    [Algebra K L] {pdim n m r : ℕ} (P : Fin m → MvPolynomial (Fin pdim ⊕ Fin n) ℤ)
    (g : MvPolynomial (Fin pdim ⊕ Fin n) ℤ) (param : Fin pdim → K) (yL : Fin (n + 1) → L)
    (hy_van : ∀ j : Fin (m + 1), aeval yL (augSystem K P g param j) = 0)
    (hRank : ∀ (a : Fin pdim → L) (x : Fin n → L),
      (∀ j, aeval (Sum.elim a x) (P j) = 0) → aeval (Sum.elim a x) g ≠ 0 →
      r ≤ (Matrix.of fun j i ↦ aeval (Sum.elim a x) (pderiv (Sum.inr i) (P j))).rank) :
    r + 1 ≤ (TauCeti.jacobiMatrixAt
      (fun j ↦ (augSystem K P g param j).map (algebraMap K L)) yL).rank := by
  let paramL : Fin pdim → L := fun i ↦ algebraMap K L (param i)
  have hP_zero : ∀ j : Fin m, aeval (Sum.elim paramL (yL ∘ Fin.castSucc)) (P j) = 0 := fun j ↦ by
    have h0 := hy_van j.castSucc; rwa [augSystem_castSucc, aeval_specPoly] at h0
  have hg_ne : aeval (Sum.elim paramL (yL ∘ Fin.castSucc)) g ≠ 0 := fun hg0 ↦ by
    have hlast := hy_van (Fin.last m)
    rw [augSystem_last, map_sub, map_mul, aeval_X, map_one, aeval_specPoly] at hlast
    change yL (Fin.last n) * aeval (Sum.elim paramL (yL ∘ Fin.castSucc)) g - 1 = 0 at hlast
    rw [hg0, mul_zero, zero_sub, neg_eq_zero] at hlast; exact one_ne_zero hlast
  exact Nat.le_trans (Nat.add_le_add_right (hRank paramL (yL ∘ Fin.castSucc) hP_zero hg_ne) 1)
    (rank_small_add_one_le_rank_aug P g param yL hg_ne)

/-- **Parametric Jacobian-smooth affine point-count bound over prime fields**:
if $P_0, \dots, P_{m-1}, g \in \mathbb{Z}[A_0, \dots, A_{p_{\dim}-1}, X_0, \dots, X_{n-1}]$
satisfy that over every characteristic-zero field $L$ and every parameter choice
$a \in L^{p_{\dim}}$, the $X$-Jacobian matrix of $P(a, \cdot)$ has rank at least $r$ at every
point of $\{x \in L^n \mid P(a, x) = 0 \wedge g(a, x) \ne 0\}$, then there exists a uniform
constant $C$ such that for every prime $p$ and every $a \in (\mathbb{Z}/p\mathbb{Z})^{p_{\dim}}$,
\[
  \bigl|\{x \in (\mathbb{Z}/p\mathbb{Z})^n \mid P(a, x) = 0 \wedge g(a, x) \ne 0\}\bigr|
  \;\le\; C \, p^{n - r}.
\] -/
theorem exists_card_zeroLocus_open_le_pow_of_jacobianRank_param (pdim n m r : ℕ)
    (P : Fin m → MvPolynomial (Fin pdim ⊕ Fin n) ℤ) (g : MvPolynomial (Fin pdim ⊕ Fin n) ℤ)
    (hRank : ∀ (L : Type) [Field L] [CharZero L] (a : Fin pdim → L) (x : Fin n → L),
      (∀ j, aeval (Sum.elim a x) (P j) = 0) → aeval (Sum.elim a x) g ≠ 0 →
      r ≤ (Matrix.of fun j i ↦ aeval (Sum.elim a x) (pderiv (Sum.inr i) (P j))).rank) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime] (param : Fin pdim → ZMod p),
      Nat.card {x : Fin n → ZMod p //
        (∀ j, eval (Sum.elim param x) (map (Int.castRingHom (ZMod p)) (P j)) = 0) ∧
        eval (Sum.elim param x) (map (Int.castRingHom (ZMod p)) g) ≠ 0} ≤ C * p ^ (n - r) := by
  classical
  let deg := max (Finset.univ.sup fun j : Fin m ↦ (P j).totalDegree) (1 + g.totalDegree)
  let Cond : ∀ (F : Type) [Field F] [Fintype F],
      (Fin (m + 1) → MvPolynomial (Fin (n + 1)) F) → Prop :=
    fun F _ _ Q ↦ ringChar F = Fintype.card F ∧ ∃ param : Fin pdim → F, Q = augSystem F P g param
  have hUltra : ∀ (u : Ultrafilter ℕ) (F : ℕ → Type) [∀ k, Field (F k)] [∀ k, Fintype (F k)]
      (Pk : (k : ℕ) → Fin (m + 1) → MvPolynomial (Fin (n + 1)) (F k))
      (Q : Fin (m + 1) → MvPolynomial (Fin (n + 1)) ((u : Filter ℕ).Product F)),
      (∀ N : ℕ, ∀ᶠ k in (u : Filter ℕ), N ≤ Fintype.card (F k)) → (∀ k, Cond (F k) (Pk k)) →
      ((∀ j e, (Q j).coeff e =
          (((fun k ↦ (Pk k j).coeff e : (k : ℕ) → F k) : (u : Filter ℕ).Product F))) ∧
        ∀ j, ∀ᶠ k in (u : Filter ℕ), (Pk k j).support ⊆ (Q j).support) →
      ∀ 𝔭 : Ideal (MvPolynomial (Fin (n + 1)) ((u : Filter ℕ).Product F)), 𝔭.IsPrime →
        (∀ j, Q j ∈ 𝔭) →
        (Algebra.trdeg ((u : Filter ℕ).Product F)
          (MvPolynomial (Fin (n + 1)) ((u : Filter ℕ).Product F) ⧸ 𝔭)).toNat ≤ n - r := by
    intro u F _ _ Pk Q hCard hCond hLift 𝔭 h𝔭 hmem
    let K := (u : Filter ℕ).Product F
    have hCharK : CharZero K := ⟨fun a b hab ↦ by
      have hlt_ne : ∀ {x y : ℕ}, x < y → ((x : K) ≠ (y : K)) := fun {x y} hxy heq ↦ by
        have hsub0 : (((y - x : ℕ) : K)) = 0 := by rw [Nat.cast_sub hxy.le, sub_eq_zero, heq]
        rw [← Filter.Product.coe_natCast, ← Filter.Product.coe_zero,
          Filter.Product.coe_eq] at hsub0
        obtain ⟨k, hk0, hk_card⟩ := (hsub0.and (hCard (y - x + 1))).exists
        have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) ((ringChar.spec (F k) (y - x)).mp hk0)
        have hrc := (hCond k).1; omega
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (hlt_ne hlt)
      · rfl
      · exact absurd hab.symm (hlt_ne hgt)⟩
    choose param_k hPk_eq using fun k ↦ (hCond k).2
    let param : Fin pdim → K := fun i ↦ ((fun k ↦ param_k k i : (k : ℕ) → F k) : K)
    let Fprod := (k : ℕ) → F k
    let coeHom : Fprod →+* K := Filter.Product.coeRingHom (u : Filter ℕ) F
    let paramProd : Fin pdim → Fprod := fun i k ↦ param_k k i
    have hQ_eq : ∀ j : Fin (m + 1), Q j = augSystem K P g param j := fun j ↦ by
      ext e; rw [hLift.1 j e]
      have hk_coeff : ∀ k : ℕ, (Pk k j).coeff e =
          ((augSystem Fprod P g paramProd j).coeff e) k := fun k ↦ by
        rw [hPk_eq k, show param_k k = (Pi.evalRingHom F k) ∘ paramProd from rfl,
          ← map_augSystem (Pi.evalRingHom F k) P g paramProd j, coeff_map]; rfl
      simp_rw [hk_coeff]; change coeHom ((augSystem Fprod P g paramProd j).coeff e) = _
      rw [← coeff_map, map_augSystem coeHom P g paramProd j]; rfl
    have hmem_aug : ∀ j, augSystem K P g param j ∈ 𝔭 := fun j ↦ hQ_eq j ▸ hmem j
    have : 𝔭.IsPrime := h𝔭
    let A := MvPolynomial (Fin (n + 1)) K ⧸ 𝔭; let L := FractionRing A
    have hCharA : CharZero A := ⟨fun a b hab ↦ Nat.cast_injective <|
      (algebraMap K A).injective (by simpa only [map_natCast] using hab)⟩
    have hCharL : CharZero L := ⟨fun a b hab ↦ Nat.cast_injective <|
      (IsFractionRing.injective A L) (by simpa only [map_natCast] using hab)⟩
    let yL : Fin (n + 1) → L := fun i ↦ algebraMap A L (Ideal.Quotient.mk 𝔭 (X i))
    have hy_van : ∀ j : Fin (m + 1), aeval yL (augSystem K P g param j) = 0 := fun j ↦ by
      rw [aeval_quotient_X 𝔭 (augSystem K P g param j),
        Ideal.Quotient.eq_zero_iff_mem.mpr (hmem_aug j), map_zero]
    have hbig := rank_add_one_le_rank_aug_of_aeval_eq_zero P g param yL hy_van (hRank L)
    have htrdeg := trdeg_quotient_add_rank_jacobiMatrixAt_le (augSystem K P g param) 𝔭 h𝔭 hmem_aug
    dsimp only [yL, A, L] at hbig
    change (Algebra.trdeg K (MvPolynomial (Fin (n + 1)) K ⧸ 𝔭)).toNat ≤ n - r; omega
  obtain ⟨C, hC⟩ := exists_affineCommonZeroCard_le_pow_of_ultra_primeDim_le
    (n + 1) (m + 1) deg (n - r) Cond hUltra
  refine ⟨C, fun p _ param ↦ ?_⟩
  let Q := augSystem (ZMod p) P g param
  have hQ_deg : ∀ j : Fin (m + 1), (Q j).totalDegree ≤ deg := fun j ↦ by
    induction j using Fin.lastCases with
    | cast j₀ =>
      rw [show Q j₀.castSucc = specPoly param (P j₀) from augSystem_castSucc P g param j₀]
      exact (totalDegree_specPoly_le param (P j₀)).trans
        ((Finset.le_sup (f := fun k ↦ (P k).totalDegree) (Finset.mem_univ j₀)).trans
          (le_max_left _ _))
    | last =>
      rw [show Q (Fin.last m) = X (Fin.last n) * specPoly param g - 1 from augSystem_last P g param]
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (by simp))
      exact (Nat.add_le_add (totalDegree_X _).le (totalDegree_specPoly_le param g)).trans
        (le_max_right _ _)
  have hQ_cond : Cond (ZMod p) Q := ⟨by rw [ZMod.ringChar_zmod_n, ZMod.card], ⟨param, rfl⟩⟩
  have hcard_Q := hC (ZMod p) Q hQ_deg hQ_cond
  rw [ZMod.card p, affineCommonZeroCard_eq_natCard] at hcard_Q
  let f : {x : Fin n → ZMod p //
      (∀ j, eval (Sum.elim param x) (map (Int.castRingHom (ZMod p)) (P j)) = 0) ∧
      eval (Sum.elim param x) (map (Int.castRingHom (ZMod p)) g) ≠ 0} →
      {y : Fin (n + 1) → ZMod p // ∀ j, eval y (Q j) = 0} :=
    fun x ↦ ⟨Fin.snoc x.val (eval (Sum.elim param x.val) (map (Int.castRingHom (ZMod p)) g))⁻¹,
      fun j ↦ by
        have hcomp : Fin.snoc x.val (eval (Sum.elim param x.val)
            (map (Int.castRingHom (ZMod p)) g))⁻¹ ∘ Fin.castSucc = x.val := by ext i; simp
        induction j using Fin.lastCases with
        | cast j₀ =>
          rw [show Q j₀.castSucc = specPoly param (P j₀) from augSystem_castSucc P g param j₀,
            eval_specPoly, hcomp]; exact x.property.1 j₀
        | last =>
          rw [show Q (Fin.last m) = X (Fin.last n) * specPoly param g - 1 from
              augSystem_last P g param,
            map_sub, map_mul, eval_X, Fin.snoc_last, eval_specPoly, hcomp,
            inv_mul_cancel₀ x.property.2, map_one, sub_self]⟩
  have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ Subtype.ext <| funext fun i ↦ by
    simpa [f] using congrFun (congrArg Subtype.val h) i.castSucc
  exact (Nat.card_le_card_of_injective f hf_inj).trans hcard_Q

/-- **Jacobian-smooth affine point-count bound over prime fields**:
if $P_0, \dots, P_{m-1}, g \in \mathbb{Z}[X_0, \dots, X_{n-1}]$ satisfy that over every
characteristic-zero field $L$ the Jacobian matrix of $P$ has rank at least $r$ at every point of
$\{x \in L^n \mid P(x) = 0 \wedge g(x) \ne 0\}$, then there exists a constant $C$ such that for
every prime $p$,
\[
  \bigl|\{x \in (\mathbb{Z}/p\mathbb{Z})^n \mid P(x) = 0 \wedge g(x) \ne 0\}\bigr|
  \;\le\; C \, p^{n - r}.
\] -/
theorem exists_card_zeroLocus_open_le_pow_of_jacobianRank (n m r : ℕ)
    (P : Fin m → MvPolynomial (Fin n) ℤ) (g : MvPolynomial (Fin n) ℤ)
    (hRank : ∀ (L : Type) [Field L] [CharZero L] (x : Fin n → L),
      (∀ j, aeval x (P j) = 0) → aeval x g ≠ 0 →
      r ≤ (Matrix.of fun j i ↦ aeval x (pderiv i (P j))).rank) :
    ∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      Nat.card {x : Fin n → ZMod p //
        (∀ j, eval x (map (Int.castRingHom (ZMod p)) (P j)) = 0) ∧
        eval x (map (Int.castRingHom (ZMod p)) g) ≠ 0} ≤ C * p ^ (n - r) := by
  let P' : Fin m → MvPolynomial (Fin 0 ⊕ Fin n) ℤ := fun j ↦ rename Sum.inr (P j)
  let g' : MvPolynomial (Fin 0 ⊕ Fin n) ℤ := rename Sum.inr g
  have hRank' : ∀ (L : Type) [Field L] [CharZero L] (a : Fin 0 → L) (x : Fin n → L),
      (∀ j, aeval (Sum.elim a x) (P' j) = 0) → aeval (Sum.elim a x) g' ≠ 0 →
      r ≤ (Matrix.of fun j i ↦ aeval (Sum.elim a x) (pderiv (Sum.inr i) (P' j))).rank := by
    intro L _ _ a x hP hg
    simp only [P', g', aeval_rename, pderiv_rename Sum.inr_injective] at hP hg ⊢
    exact hRank L x hP hg
  obtain ⟨C, hC⟩ := exists_card_zeroLocus_open_le_pow_of_jacobianRank_param 0 n m r P' g' hRank'
  refine ⟨C, fun p _ ↦ ?_⟩
  have heq : {x : Fin n → ZMod p //
      (∀ j, eval x (map (Int.castRingHom (ZMod p)) (P j)) = 0) ∧
      eval x (map (Int.castRingHom (ZMod p)) g) ≠ 0} =
      {x : Fin n → ZMod p //
        (∀ j, eval (Sum.elim Fin.elim0 x) (map (Int.castRingHom (ZMod p)) (P' j)) = 0) ∧
        eval (Sum.elim Fin.elim0 x) (map (Int.castRingHom (ZMod p)) g') ≠ 0} := by
    simp only [P', g', map_rename, eval_rename]
    rfl
  rw [heq]
  exact hC p Fin.elim0

end SmoothZeroLocusBound

/-! ### 3. Concrete positive and characteristic-`2` sharpness witnesses -/

section SmoothBoundWitnesses

/-- Positive witness: the smooth hyperbola $X_0 X_1 - 1 = 0$ on the open locus $X_0 \ne 0$ in
$\mathbb{A}^2$ has Jacobian rank $r = 1$ in every characteristic-zero field, satisfies the uniform
bound from `MvPolynomial.exists_card_zeroLocus_open_le_pow_of_jacobianRank`, and has exact point
count $p - 1 \le 1 \cdot p$ over $\mathbb{Z}/p\mathbb{Z}$ for every prime $p$. -/
theorem hyperbola_jacobianRank_and_uniform_bound :
    let P : Fin 1 → MvPolynomial (Fin 2) ℤ := ![X 0 * X 1 - 1]
    let g : MvPolynomial (Fin 2) ℤ := X 0
    (∃ C : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      Nat.card {x : Fin 2 → ZMod p //
        (∀ j, eval x (map (Int.castRingHom (ZMod p)) (P j)) = 0) ∧
        eval x (map (Int.castRingHom (ZMod p)) g) ≠ 0} ≤ C * p ^ (2 - 1)) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      Nat.card {x : Fin 2 → ZMod p //
        eval x (X 0 * X 1 - 1) = 0 ∧ eval x (X 0) ≠ 0} = p - 1 ∧
      Nat.card {x : Fin 2 → ZMod p //
        eval x (X 0 * X 1 - 1) = 0 ∧ eval x (X 0) ≠ 0} ≤ 1 * p) := by
  intro P g
  have hRank : ∀ (L : Type) [Field L] [CharZero L] (x : Fin 2 → L),
      (∀ j, aeval x (P j) = 0) → aeval x g ≠ 0 →
      1 ≤ (Matrix.of fun j i ↦ aeval x (pderiv i (P j))).rank := by
    intro L _ _ x _ hx0
    have hx0' : x 0 ≠ 0 := by simpa [g] using hx0
    have hsurj : (Matrix.of fun j i ↦ aeval x (pderiv i (P j))).mulVec.Surjective := by
      intro y
      refine ⟨![0, y 0 * (x 0)⁻¹], funext fun j ↦ ?_⟩
      fin_cases j
      have hp0 : pderiv (0 : Fin 2) (P 0) = X 1 := by simp [P]
      have hp1 : pderiv (1 : Fin 2) (P 0) = X 0 := by simp [P]
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change aeval x (pderiv (0 : Fin 2) (P 0)) * 0 +
        aeval x (pderiv (1 : Fin 2) (P 0)) * (y 0 * (x 0)⁻¹) = y 0
      rw [hp0, hp1, aeval_X, aeval_X, mul_zero, zero_add, mul_comm (y 0), ← mul_assoc,
        mul_inv_cancel₀ hx0', one_mul]
    rw [Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj, Fintype.card_fin]
  refine ⟨exists_card_zeroLocus_open_le_pow_of_jacobianRank 2 1 1 P g hRank, fun p _ ↦ ?_⟩
  let e : {x : Fin 2 → ZMod p // eval x (X 0 * X 1 - 1) = 0 ∧ eval x (X 0) ≠ 0} ≃
      {a : ZMod p // a ≠ 0} :=
    { toFun := fun x ↦ ⟨x.val 0, by simpa using x.property.2⟩
      invFun := fun a ↦ ⟨![a.val, a.val⁻¹], by
        simp [mul_inv_cancel₀ a.property], by simpa using a.property⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        have hmul : x 0 * x 1 = 1 := by simpa [sub_eq_zero] using hx.1
        have hx1 : x 1 = (x 0)⁻¹ := eq_inv_of_mul_eq_one_right hmul
        apply Subtype.ext; ext i
        fin_cases i <;> simp [hx1]
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hcard : Nat.card {x : Fin 2 → ZMod p // eval x (X 0 * X 1 - 1) = 0 ∧ eval x (X 0) ≠ 0} =
      p - 1 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ZMod.card p,
      Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨a, ha⟩ ↦ Subtype.ext ha⟩]
  exact ⟨hcard, hcard ▸ (Nat.sub_le p 1).trans (by omega)⟩

/-- Characteristic-`2` sharpness witness: over `ZMod 2`, the polynomial `X 0 ^ 2` has identically
vanishing partial derivative `pderiv 0 (X 0 ^ 2) = 0`, so its Jacobian matrix has rank `0` at
every point, in contrast to characteristic `0` (`ℚ`) where the Jacobian matrix at `![1]` has
rank `1`. -/
theorem zmod_two_sq_pderiv_zero_witness :
    pderiv (0 : Fin 1) ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2) = 0 ∧
    (∀ x : Fin 1 → ZMod 2,
      (TauCeti.jacobiMatrixAt (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) (ZMod 2)) x).rank = 0) ∧
    (TauCeti.jacobiMatrixAt (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) ℚ) ![1]).rank = 1 := by
  have hp2 : pderiv (0 : Fin 1) ((X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ 2) = 0 := by
    rw [pderiv_pow, pderiv_X_self, mul_one, pow_one,
      show ((2 : ℕ) : MvPolynomial (Fin 1) (ZMod 2)) = 0 by
        rw [← C_eq_natCast, show ((2 : ℕ) : ZMod 2) = 0 from rfl, map_zero], zero_mul]
  refine ⟨hp2, fun x ↦ ?_, ?_⟩
  · have hmat : TauCeti.jacobiMatrixAt
        (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) (ZMod 2)) x = 0 := by
      ext j i
      fin_cases j; fin_cases i
      simp [TauCeti.jacobiMatrixAt_apply, hp2]
    rw [hmat, Matrix.rank_zero]
  · have hsurj : (TauCeti.jacobiMatrixAt
        (![X 0 ^ 2] : Fin 1 → MvPolynomial (Fin 1) ℚ) ![1]).mulVec.Surjective := by
      rw [TauCeti.mulVec_surjective_jacobiMatrixAt_iff_exists_eval_pderiv_ne_zero]
      refine ⟨0, ?_⟩
      change eval ![1] (pderiv (0 : Fin 1) (X 0 ^ 2)) ≠ 0
      rw [pderiv_pow, pderiv_X_self]
      simp
    rw [Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj, Fintype.card_fin]

end SmoothBoundWitnesses

end MvPolynomial
