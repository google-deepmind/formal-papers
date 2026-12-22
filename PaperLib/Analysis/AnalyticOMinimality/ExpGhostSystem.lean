/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.RexpDim
public import PaperLib.Analysis.AnalyticOMinimality.RexpTangents

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Nonsingular Exponential Systems and `L_rexp`-Definable Generation

Provides the algebraic and `L_rexp`-reflection engine for Wilkie's Part III (no ghost solutions):

1. **Rank-zero reflection (`Real.exists_preimage_of_rank_zero`)**: if every coordinate `b j` of a
   nonsingular solution to `H(ι a, b, exp(ι a), exp b) = 0` is finitely close to `Set.range ι`,
   then `b j ∈ Set.range ι` for all `j`.
2. **Bounded `rexpDcl`-generation (`Real.exists_finset_rexpDcl_of_linear_deps`)**: if `b` admits
   `m - r` `ℚ`-linear dependencies modulo `Set.range ι + O_N`, then augmenting `H = 0` by the
   linear and multiplicative-exponential equations produces a full-row-rank `(3m - 2r) × (3m - r)`
   system whose column-basis extension reflects all coordinates `(b, exp b)` into
   `rexpDcl (Set.range ι ∪ T)` for a finset `T` of cardinality at most `r`.
-/

open FirstOrder FirstOrder.Language
open scoped Matrix

namespace Real

/-! ### Section 1: Polynomial Differentiation and Matrix Column-Basis Helpers -/

private lemma expOp_nsmul {M : Type*} [(realExpansion expFunctionFamily).Structure M]
    [M ⊨ realExpansionTheory expFunctionFamily] (n : ℕ) (x : RexpCarrier (ExpToRexp M)) :
    expOp (n • x) = (expOp x) ^ n := by
  induction n with
  | zero => simp [expOp_zero]
  | succ k ih => rw [succ_nsmul, expOp_add, ih, pow_succ]

private lemma pderiv_X_eq_ite {σ : Type*} [DecidableEq σ] (v u : σ) :
    MvPolynomial.pderiv v (MvPolynomial.X u : MvPolynomial σ ℝ) = if u = v then 1 else 0 := by
  by_cases h : u = v
  · subst h; simp
  · rw [MvPolynomial.pderiv_X, Pi.single_eq_of_ne h]; simp [h]

private lemma fin_castAdd_ne_natAdd {k m : ℕ} (i : Fin k) (j : Fin m) :
    Fin.castAdd m i ≠ Fin.natAdd k j := fun h ↦ by
  have hv := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
  omega

private lemma pderiv_X_pow {σ : Type*} [DecidableEq σ] (u v : σ) (d : ℕ) :
    MvPolynomial.pderiv v ((MvPolynomial.X u : MvPolynomial σ ℝ) ^ d) =
      if u = v then MvPolynomial.C (d : ℝ) * (MvPolynomial.X u) ^ (d - 1) else 0 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, ih, pderiv_X_eq_ite, smul_eq_mul, smul_eq_mul]
    split_ifs with h
    · subst h
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one, pow_succ]
        ring
    · simp

private lemma eval₂Hom_pderiv_prod {σ ι R : Type*} [CommRing R] [DecidableEq ι]
    (φ : ℝ →+* R) (val : σ → R) (s : Finset ι) (g : ι → MvPolynomial σ ℝ) (v : σ) :
    MvPolynomial.eval₂Hom φ val (MvPolynomial.pderiv v (∏ i ∈ s, g i)) =
      ∑ i ∈ s, MvPolynomial.eval₂Hom φ val (MvPolynomial.pderiv v (g i)) *
        ∏ j ∈ s.erase i, MvPolynomial.eval₂Hom φ val (g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul,
      map_mul, ih, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, map_prod,
      add_comm]
    congr 1
    · rw [mul_comm]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
      have ha_erase : a ∉ s.erase i := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert ha_erase]
      ring

private lemma nat_mul_pow_sub_one_mul {R : Type*} [CommRing R] (d : ℕ) (y : R) :
    (d : R) * y ^ (d - 1) * y = (d : R) * y ^ d := by
  cases d with
  | zero => simp
  | succ k => simp [pow_succ]; ring

private lemma eval₂Hom_pderiv_prod_X_pow_mul {σ R : Type*} [CommRing R] {r : ℕ}
    (φ : ℝ →+* R) (val : σ → R) (f : Fin r → σ) (hf : Function.Injective f)
    (e : Fin r → ℕ) (i₀ : Fin r) :
    MvPolynomial.eval₂Hom φ val
        (MvPolynomial.pderiv (f i₀) (∏ i : Fin r, (MvPolynomial.X (f i)) ^ e i)) *
        val (f i₀) =
      (e i₀ : R) * ∏ i : Fin r, (val (f i)) ^ e i := by
  classical
  rw [eval₂Hom_pderiv_prod, Finset.sum_mul]
  have hterm : ∀ i : Fin r,
      MvPolynomial.eval₂Hom φ val (MvPolynomial.pderiv (f i₀) ((MvPolynomial.X (f i)) ^ e i)) *
          (∏ j ∈ Finset.univ.erase i,
            MvPolynomial.eval₂Hom φ val ((MvPolynomial.X (f j)) ^ e j)) *
          val (f i₀) =
        if i = i₀ then (e i₀ : R) * ∏ j : Fin r, (val (f j)) ^ e j else 0 := fun i ↦ by
    rw [pderiv_X_pow]
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, map_mul, map_pow, MvPolynomial.eval₂Hom_X', map_natCast]
      have hprod := Finset.mul_prod_erase (Finset.univ : Finset (Fin r))
        (fun j ↦ (val (f j)) ^ e j) (Finset.mem_univ i)
      calc
        (e i : R) * val (f i) ^ (e i - 1) *
            (∏ j ∈ Finset.univ.erase i, val (f j) ^ e j) * val (f i)
          = ((e i : R) * val (f i) ^ (e i - 1) * val (f i)) *
              (∏ j ∈ Finset.univ.erase i, val (f j) ^ e j) := by ring
        _ = (e i : R) * (val (f i) ^ e i *
              ∏ j ∈ Finset.univ.erase i, val (f j) ^ e j) := by
            rw [nat_mul_pow_sub_one_mul]; ring
        _ = (e i : R) * ∏ j : Fin r, val (f j) ^ e j := by rw [hprod]
    · have hne : f i ≠ f i₀ := fun h ↦ hi (hf h)
      simp [hi, hne]
  simp_rw [hterm]
  simp

private lemma eval₂Hom_pderiv_prod_X_pow_of_ne {σ R : Type*} [CommRing R] {r : ℕ}
    (φ : ℝ →+* R) (val : σ → R) (f : Fin r → σ) (e : Fin r → ℕ) {v : σ}
    (hv : ∀ i : Fin r, f i ≠ v) :
    MvPolynomial.eval₂Hom φ val
      (MvPolynomial.pderiv v (∏ i : Fin r, (MvPolynomial.X (f i)) ^ e i)) = 0 := by
  classical
  rw [eval₂Hom_pderiv_prod]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [pderiv_X_pow]
  simp [hv i]

private lemma exists_col_basis_extending {F : Type*} [Field F] {E V : Type*}
    [Fintype E] [Finite V]
    (M : Matrix E V F) (s : ℕ) (ι₀ : Fin s ↪ V)
    (hrow : ∀ v : E → F, v ᵥ* M = 0 → v = 0)
    (hcol₀ : LinearIndependent F (fun j : Fin s ↦ fun e : E ↦ M e (ι₀ j))) :
    ∃ B : Finset V,
      (∀ j : Fin s, ι₀ j ∈ B) ∧
      B.card = Fintype.card E ∧
      LinearIndependent F (fun b : B ↦ fun e : E ↦ M e b.val) := by
  classical
  cases nonempty_fintype V
  let col : V → (E → F) := fun v e ↦ M e v
  let 𝒞 : Finset (Finset V) :=
    Finset.univ.filter fun B : Finset V ↦
      (∀ j : Fin s, ι₀ j ∈ B) ∧ LinearIndependent F (fun b : B ↦ col b.val)
  have hB₀_mem : Finset.univ.image ι₀ ∈ 𝒞 := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩
    let eqv : (Finset.univ.image ι₀ : Finset V) ≃ Fin s :=
      (Equiv.ofBijective
        (fun j : Fin s ↦
          (⟨ι₀ j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩ :
            (Finset.univ.image ι₀ : Finset V)))
        ⟨fun _ _ h ↦ ι₀.injective (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
          exact ⟨j, rfl⟩⟩).symm
    have hcomp : (fun b : (Finset.univ.image ι₀ : Finset V) ↦ col b.val) =
        (fun j : Fin s ↦ col (ι₀ j)) ∘ eqv := by
      ext ⟨v, hv⟩ e
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have heq : eqv ⟨ι₀ j, hv⟩ = j := by
        apply eqv.symm.injective
        rw [Equiv.symm_apply_apply]
        rfl
      simp [heq]
    rw [hcomp]
    exact hcol₀.comp eqv eqv.injective
  obtain ⟨B, hB_mem, hB_max⟩ := 𝒞.exists_max_image Finset.card ⟨_, hB₀_mem⟩
  rw [Finset.mem_filter] at hB_mem
  obtain ⟨_, hB_sub, hB_ind⟩ := hB_mem
  let S : Submodule F (E → F) := Submodule.span F (Set.range fun b : B ↦ col b.val)
  have hcol_mem : ∀ v : V, col v ∈ S := fun v ↦ by
    by_cases hvB : v ∈ B
    · exact Submodule.subset_span ⟨⟨v, hvB⟩, rfl⟩
    · by_contra hnot
      have hB'_ind : LinearIndependent F (fun b : (insert v B : Finset V) ↦ col b.val) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hsum_split : c ⟨v, Finset.mem_insert_self v B⟩ • col v +
            ∑ b : B, c ⟨b.val, Finset.mem_insert_of_mem b.property⟩ • col b.val = 0 := by
          rw [← hc]
          have h1 : (∑ b : (insert v B : Finset V), c b • col b.val) =
              ∑ x ∈ insert v B,
                (if hx : x ∈ insert v B then c ⟨x, hx⟩ • col x else 0) := by
            rw [← Finset.sum_attach (insert v B)]
            refine Finset.sum_congr rfl fun b _ ↦ by simp
          rw [h1, Finset.sum_insert hvB]
          simp only [Finset.mem_insert_self, ↓reduceDIte]
          congr 1
          rw [← Finset.sum_attach B]
          refine Finset.sum_congr rfl fun b _ ↦ by
            simp [Finset.mem_insert_of_mem b.property]
        have hcv : c ⟨v, Finset.mem_insert_self v B⟩ = 0 := by
          by_contra hcv_ne
          have hmem : col v ∈ S := by
            have heq : col v = -(c ⟨v, Finset.mem_insert_self v B⟩)⁻¹ •
                ∑ b : B, c ⟨b.val, Finset.mem_insert_of_mem b.property⟩ • col b.val := by
              have h2 : c ⟨v, Finset.mem_insert_self v B⟩ • col v =
                  -∑ b : B, c ⟨b.val, Finset.mem_insert_of_mem b.property⟩ • col b.val :=
                eq_neg_of_add_eq_zero_left hsum_split
              calc
                col v = (c ⟨v, Finset.mem_insert_self v B⟩)⁻¹ •
                    (c ⟨v, Finset.mem_insert_self v B⟩ • col v) := by
                  rw [inv_smul_smul₀ hcv_ne]
                _ = -(c ⟨v, Finset.mem_insert_self v B⟩)⁻¹ •
                    ∑ b : B, c ⟨b.val, Finset.mem_insert_of_mem b.property⟩ • col b.val := by
                  rw [h2, smul_neg, neg_smul]
            rw [heq]
            exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ ↦
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))
          exact hnot hmem
        rw [hcv, zero_smul, zero_add] at hsum_split
        have hcb := Fintype.linearIndependent_iff.mp hB_ind
          (fun b : B ↦ c ⟨b.val, Finset.mem_insert_of_mem b.property⟩) hsum_split
        intro b
        rcases Finset.mem_insert.mp b.property with hbv | hbB
        · have hbv' : b = ⟨v, Finset.mem_insert_self v B⟩ := Subtype.ext hbv
          exact hbv' ▸ hcv
        · exact hcb ⟨b.val, hbB⟩
      have hB'_mem : insert v B ∈ 𝒞 := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun j ↦ Finset.mem_insert_of_mem (hB_sub j), hB'_ind⟩
      have hle := hB_max (insert v B) hB'_mem
      rw [Finset.card_insert_of_notMem hvB] at hle
      omega
  have hS_top : S = ⊤ := by
    by_contra hne
    have hnt : Nontrivial ((E → F) ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr hne
    obtain ⟨qx, hqx_ne⟩ := exists_ne (0 : (E → F) ⧸ S)
    let bQ := Module.Basis.ofVectorSpace F ((E → F) ⧸ S)
    have hrepr_ne : bQ.repr qx ≠ 0 := fun h ↦ hqx_ne (bQ.repr.injective (by simp [h]))
    obtain ⟨idx, hidx⟩ := Finsupp.support_nonempty_iff.mpr hrepr_ne
    let φ : (E → F) →ₗ[F] F := (bQ.coord idx).comp (Submodule.mkQ S)
    let w : E → F := fun e ↦ φ (Pi.single e 1)
    have hφ_eq : ∀ u : E → F, φ u = ∑ e : E, w e * u e := fun u ↦ by
      have hu : u = ∑ e : E, u e • Pi.single e (1 : F) := by
        ext e'
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hw_zero : w ᵥ* M = 0 := by
      ext v
      change ∑ e : E, w e * col v e = 0
      rw [← hφ_eq (col v)]
      change bQ.coord idx (Submodule.Quotient.mk (col v)) = 0
      rw [(Submodule.Quotient.mk_eq_zero S).mpr (hcol_mem v), map_zero]
    have hw0 : w = 0 := hrow w hw_zero
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective S qx
    have hnz : φ u ≠ 0 := Finsupp.mem_support_iff.mp hidx
    rw [hφ_eq u, hw0] at hnz
    exact hnz (by simp)
  let basisB : Module.Basis B F (E → F) := Module.Basis.mk hB_ind hS_top.ge
  have hcard : B.card = Fintype.card E := by
    have h1 := Module.finrank_eq_card_basis basisB
    rw [Module.finrank_pi, Fintype.card_coe] at h1
    exact h1.symm
  exact ⟨B, hB_sub, hcard, hB_ind⟩

private lemma det_ne_zero_of_linearIndependent_cols {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (hcol : LinearIndependent F (fun j i ↦ A i j)) :
    A.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv_ne
  ext j
  exact Fintype.linearIndependent_iff.mp hcol v
    (by
      ext i
      have hi := congrFun hv0 i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        mul_comm, Pi.zero_apply] using hi) j

/-! ### Section 2: Rank-Zero Reflection (`r = 0`) -/

/-- **Rank-Zero Nonsingular Reflection**: if every coordinate `b j` of a nonsingular solution to
`H(ι a, b, exp(ι a), exp b) = 0` is finitely close to `Set.range ι` (where
`ι = rexpCarrierHom (expToRexpEmb f)`), then every `b j` lies in `Set.range ι`. -/
public theorem exists_preimage_of_rank_zero {M N : Type*}
    [(realExpansion expFunctionFamily).Structure M] [M ⊨ realExpansionTheory expFunctionFamily]
    [(realExpansion expFunctionFamily).Structure N] [N ⊨ realExpansionTheory expFunctionFamily]
    (f : M ↪[realExpansion expFunctionFamily] N) {k m : ℕ}
    (H : Fin m → MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) ℝ)
    (a : Fin k → RexpCarrier (ExpToRexp M)) (b : Fin m → RexpCarrier (ExpToRexp N))
    (hzero : ∀ i : Fin m,
      MvPolynomial.eval
        (Sum.elim (Fin.append (rexpCarrierHom (expToRexpEmb f) ∘ a) b)
          (fun idx ↦ expOp (Fin.append (rexpCarrierHom (expToRexpEmb f) ∘ a) b idx)))
        (MvPolynomial.map (rexpRealHom (ExpToRexp N)) (H i)) = 0)
    (hdet :
      MvPolynomial.eval
        (Sum.elim (Fin.append (rexpCarrierHom (expToRexpEmb f) ∘ a) b)
          (fun idx ↦ expOp (Fin.append (rexpCarrierHom (expToRexpEmb f) ∘ a) b idx)))
        (MvPolynomial.map (rexpRealHom (ExpToRexp N))
          (uJacDet (P := k) (k := m) (r := 0) H)) ≠ 0)
    (hfin : ∀ j : Fin m, ∃ c : RexpCarrier (ExpToRexp M),
      isFinite (b j - rexpCarrierHom (expToRexpEmb f) c)) :
    ∀ j : Fin m, b j ∈ Set.range (rexpCarrierHom (expToRexpEmb f)) := by
  classical
  let e := expToRexpEmb f
  let ι := rexpCarrierHom e
  choose c₀ hc₀ using hfin
  let c : Fin m → RexpCarrier (ExpToRexp M) := fun j ↦
    c₀ j + rexpRealHom (ExpToRexp M) (st (b j - ι (c₀ j)))
  let ε : Fin m → RexpCarrier (ExpToRexp N) := fun j ↦ b j - ι (c j)
  have hε_inf : ∀ j : Fin m, isInfinitesimal (ε j) := fun j ↦ by
    have hsub : ε j = (b j - ι (c₀ j)) -
        rexpRealHom (ExpToRexp N) (st (b j - ι (c₀ j))) := by
      simp only [ε, c, ι, map_add, rexpCarrierHom_rexpRealHom]; ring
    rw [hsub]
    exact isInfinitesimal_sub_st (hc₀ j)
  have hε_open : ∀ j : Fin m, -1 < ε j ∧ ε j < 1 := fun j ↦ by
    have hlt := (isInfinitesimal_iff_forall_pos_real.mp (hε_inf j)) 1 zero_lt_one
    rw [map_one] at hlt
    exact abs_lt.mp hlt
  have hrexp_ε : ∀ j : Fin m, rexpOp (ε j) = expOp (ε j) := fun j ↦
    rexpOp_eq_expOp_of_mem_Icc (hε_open j).1.le (hε_open j).2.le
  let p := (k + k) + (m + m)
  let eP : (Fin k ⊕ Fin k) ⊕ (Fin m ⊕ Fin m) ≃ Fin p :=
    (finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv
  let param : Fin p → RexpCarrier (ExpToRexp M) := fun idx ↦
    match eP.symm idx with
    | Sum.inl (Sum.inl i) => a i
    | Sum.inl (Sum.inr i) => expOp (a i)
    | Sum.inr (Sum.inl j) => c j
    | Sum.inr (Sum.inr j) => expOp (c j)
  let xA (i : Fin k) : MvPolynomial (Fin p ⊕ Fin m ⊕ Fin m) ℝ :=
    MvPolynomial.X (Sum.inl (eP (Sum.inl (Sum.inl i))))
  let xEA (i : Fin k) : MvPolynomial (Fin p ⊕ Fin m ⊕ Fin m) ℝ :=
    MvPolynomial.X (Sum.inl (eP (Sum.inl (Sum.inr i))))
  let xC (j : Fin m) : MvPolynomial (Fin p ⊕ Fin m ⊕ Fin m) ℝ :=
    MvPolynomial.X (Sum.inl (eP (Sum.inr (Sum.inl j))))
  let xEC (j : Fin m) : MvPolynomial (Fin p ⊕ Fin m ⊕ Fin m) ℝ :=
    MvPolynomial.X (Sum.inl (eP (Sum.inr (Sum.inr j))))
  let φ₀ : MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) ℝ →ₐ[ℝ]
      MvPolynomial (Fin p ⊕ Fin m ⊕ Fin m) ℝ :=
    MvPolynomial.aeval (Sum.elim
      (Fin.addCases (motive := fun _ ↦ MvPolynomial (Fin p ⊕ Fin m ⊕ Fin m) ℝ)
        (fun i ↦ xA i)
        (fun j ↦ xC j + MvPolynomial.X (Sum.inr (Sum.inl j))))
      (Fin.addCases (motive := fun _ ↦ MvPolynomial (Fin p ⊕ Fin m ⊕ Fin m) ℝ)
        (fun i ↦ xEA i)
        (fun j ↦ xEC j * MvPolynomial.X (Sum.inr (Sum.inr j)))))
  have hφ₀_eval : ∀ Q : MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) ℝ,
      evalParamRexpPoly le_rfl (φ₀ Q) (fun idx ↦ ι (param idx)) ε =
        MvPolynomial.eval
          (Sum.elim (Fin.append (ι ∘ a) b) (fun idx ↦ expOp (Fin.append (ι ∘ a) b idx)))
          (MvPolynomial.map (rexpRealHom (ExpToRexp N)) Q) := fun Q ↦ by
    rw [evalParamRexpPoly_def, MvPolynomial.eval_map, MvPolynomial.eval_map]
    let g_eval : Fin p ⊕ Fin m ⊕ Fin m → RexpCarrier (ExpToRexp N) :=
      Sum.elim (fun idx ↦ ι (param idx))
        (Sum.elim ε (fun j : Fin m ↦ rexpOp (ε (Fin.castLE le_rfl j))))
    change (MvPolynomial.eval₂Hom (rexpRealHom (ExpToRexp N)) g_eval) (φ₀ Q) = _
    simp only [φ₀, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    have hcomp_hom : (MvPolynomial.eval₂Hom (rexpRealHom (ExpToRexp N)) g_eval).comp
        (algebraMap ℝ (MvPolynomial (Fin p ⊕ Fin m ⊕ Fin m) ℝ)) =
        rexpRealHom (ExpToRexp N) := by
      ext r; simp
    rw [hcomp_hom]
    refine congrArg (fun g ↦ MvPolynomial.eval₂ (rexpRealHom (ExpToRexp N)) g Q)
      (funext fun idx ↦ ?_)
    rcases idx with idx | idx
    · cases idx using Fin.addCases with
      | left i => simp [g_eval, xA, param, Fin.append_left]
      | right j =>
        simp only [Sum.elim_inl, Fin.addCases_right, Fin.append_right, xC, map_add,
          MvPolynomial.eval₂Hom_X', g_eval, Sum.elim_inr, Equiv.symm_apply_apply, param, ε]
        ring
    · cases idx using Fin.addCases with
      | left i =>
        simp only [Sum.elim_inr, Fin.addCases_left, Fin.append_left, Function.comp_apply,
          xEA, MvPolynomial.eval₂Hom_X', g_eval, Sum.elim_inl, Equiv.symm_apply_apply,
          param, ι, e]
        exact rexpCarrierHom_expOp f (a i)
      | right j =>
        simp only [Sum.elim_inr, Fin.addCases_right, Fin.append_right, xEC, map_mul,
          MvPolynomial.eval₂Hom_X', g_eval, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply,
          param, ι, e]
        have hcast : Fin.castLE le_rfl j = j := Fin.ext rfl
        rw [hcast, rexpCarrierHom_expOp f (c j), hrexp_ε j, ← expOp_add]
        congr 1; simp only [ε]; ring
  have hφ₀_deriv : ∀ (j : Fin m) (Q : MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) ℝ),
      MvPolynomial.pderiv (Sum.inr (Sum.inl j)) (φ₀ Q) +
        MvPolynomial.X (Sum.inr (Sum.inr j)) *
          MvPolynomial.pderiv (Sum.inr (Sum.inr j)) (φ₀ Q) =
        φ₀ (partialExpPoly (Fin.natAdd k j) Q) := fun j Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C r => simp [partialExpPoly_def]
    | add P₁ P₂ ih₁ ih₂ =>
      have hadd : partialExpPoly (Fin.natAdd k j) (P₁ + P₂) =
          partialExpPoly (Fin.natAdd k j) P₁ + partialExpPoly (Fin.natAdd k j) P₂ := by
        simp only [partialExpPoly_def, (Fin.natAdd k j).isLt, ↓reduceDIte, map_add, mul_add]; ring
      rw [hadd]
      simp only [map_add, mul_add]
      rw [← ih₁, ← ih₂]; ring
    | mul_X P idx ih =>
      simp only [map_mul, Derivation.leibniz, smul_eq_mul]
      have hlhs :
          (φ₀ P * MvPolynomial.pderiv (Sum.inr (Sum.inl j)) (φ₀ (MvPolynomial.X idx)) +
            φ₀ (MvPolynomial.X idx) * MvPolynomial.pderiv (Sum.inr (Sum.inl j)) (φ₀ P)) +
          MvPolynomial.X (Sum.inr (Sum.inr j)) *
            (φ₀ P * MvPolynomial.pderiv (Sum.inr (Sum.inr j)) (φ₀ (MvPolynomial.X idx)) +
              φ₀ (MvPolynomial.X idx) * MvPolynomial.pderiv (Sum.inr (Sum.inr j)) (φ₀ P)) =
          φ₀ P * (MvPolynomial.pderiv (Sum.inr (Sum.inl j)) (φ₀ (MvPolynomial.X idx)) +
            MvPolynomial.X (Sum.inr (Sum.inr j)) *
              MvPolynomial.pderiv (Sum.inr (Sum.inr j)) (φ₀ (MvPolynomial.X idx))) +
          φ₀ (MvPolynomial.X idx) *
            (MvPolynomial.pderiv (Sum.inr (Sum.inl j)) (φ₀ P) +
              MvPolynomial.X (Sum.inr (Sum.inr j)) *
                MvPolynomial.pderiv (Sum.inr (Sum.inr j)) (φ₀ P)) := by ring
      rw [hlhs, ih]
      have hgen :
          MvPolynomial.pderiv (Sum.inr (Sum.inl j)) (φ₀ (MvPolynomial.X idx)) +
            MvPolynomial.X (Sum.inr (Sum.inr j)) *
              MvPolynomial.pderiv (Sum.inr (Sum.inr j)) (φ₀ (MvPolynomial.X idx)) =
            φ₀ (partialExpPoly (Fin.natAdd k j) (MvPolynomial.X idx)) := by
        simp only [partialExpPoly_def, (Fin.natAdd k j).isLt, ↓reduceDIte, Fin.eta]
        rcases idx with idx | idx
        · cases idx using Fin.addCases with
          | left i =>
            simp [φ₀, xA, fin_castAdd_ne_natAdd i j]
          | right l =>
            by_cases hlj : l = j
            · subst hlj; simp [φ₀, xC]
            · have hne : Fin.natAdd k l ≠ Fin.natAdd k j := fun h ↦
                hlj (Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega))
              simp [φ₀, xC, hne, hlj]
        · cases idx using Fin.addCases with
          | left i =>
            simp only [φ₀, xEA, MvPolynomial.aeval_X, Sum.elim_inr, Fin.addCases_left,
              pderiv_X_eq_ite, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
              fin_castAdd_ne_natAdd i j, mul_zero, add_zero, map_zero]
          | right l =>
            by_cases hlj : l = j
            · subst hlj
              simp only [φ₀, xEC, MvPolynomial.aeval_X, Sum.elim_inr, Fin.addCases_right,
                Derivation.leibniz, smul_eq_mul, pderiv_X_eq_ite, Sum.inr.injEq, reduceCtorEq,
                ↓reduceIte, mul_zero, zero_add, add_zero, mul_one]
              ring
            · have hne : Fin.natAdd k l ≠ Fin.natAdd k j := fun h ↦
                hlj (Fin.ext (by have hv := congrArg Fin.val h; simp at hv; omega))
              simp only [φ₀, xEC, MvPolynomial.aeval_X, Sum.elim_inr, Fin.addCases_right,
                Derivation.leibniz, smul_eq_mul, pderiv_X_eq_ite, Sum.inr.injEq, reduceCtorEq,
                ↓reduceIte, hlj, hne, mul_zero, add_zero, map_zero]
      rw [hgen]
      simp only [partialExpPoly_def, (Fin.natAdd k j).isLt, ↓reduceDIte, Derivation.leibniz,
        smul_eq_mul, map_add, map_mul]
      ring
  have hjac_det : (rexpPolyJac le_rfl (fun i ↦ φ₀ (H i))).det =
      φ₀ (uJacDet (P := k) (k := m) (r := 0) H) := by
    rw [uJacDet_def]
    let M₀ : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) ℝ) :=
      Matrix.of fun i c ↦ partialExpPoly (uIdx k m 0 c) (H i)
    change (rexpPolyJac le_rfl (fun i ↦ φ₀ (H i))).det = φ₀.toRingHom M₀.det
    rw [RingHom.map_det]
    congr 1; funext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, rexpPolyJac_apply]
    simp only [M₀, Matrix.of_apply, j.isLt, ↓reduceDIte, Fin.eta]
    have hu : uIdx k m 0 j = Fin.natAdd k j := Fin.ext rfl
    rw [hu]
    exact hφ₀_deriv j (H i)
  obtain ⟨εM, hεM⟩ := exists_mem_range_of_nonsingular_rexpPoly_system e le_rfl
    (fun i ↦ φ₀ (H i)) param ε hε_open
    (fun i ↦ by rw [hφ₀_eval]; exact hzero i)
    (by rw [hjac_det, hφ₀_eval]; exact hdet)
  intro j
  refine ⟨c j + εM j, ?_⟩
  rw [map_add, congrFun hεM j]
  simp only [ε]; ring

/-! ### Section 3: Bounded `rexpDcl`-Generation for Rank `r ≥ 1` -/

/-- **Bounded `rexpDcl`-Generation**: given a nonsingular solution `(ι a, b)` to `H = 0` together
with `m - r` `ℚ`-linear dependencies among `b` modulo `Set.range ι + (-1, 1)`, there exists a
finset `T` of size at most `r` such that every `b l` and every `expOp (b l)` lies in
`rexpDcl (Set.range ι ∪ T)`. -/
public theorem exists_finset_rexpDcl_of_linear_deps {M N : Type*}
    [(realExpansion expFunctionFamily).Structure M] [M ⊨ realExpansionTheory expFunctionFamily]
    [(realExpansion expFunctionFamily).Structure N] [N ⊨ realExpansionTheory expFunctionFamily]
    (f : M ↪[realExpansion expFunctionFamily] N) {k m r : ℕ}
    (σ : Fin r ⊕ Fin (m - r) ≃ Fin m)
    (H : Fin m → MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) ℝ)
    (a : Fin k → RexpCarrier (ExpToRexp M)) (b : Fin m → RexpCarrier (ExpToRexp N))
    (hzero : ∀ i : Fin m,
      MvPolynomial.eval
        (Sum.elim (Fin.append (rexpCarrierHom (expToRexpEmb f) ∘ a) b)
          (fun idx ↦ expOp (Fin.append (rexpCarrierHom (expToRexpEmb f) ∘ a) b idx)))
        (MvPolynomial.map (rexpRealHom (ExpToRexp N)) (H i)) = 0)
    (hdet :
      MvPolynomial.eval
        (Sum.elim (Fin.append (rexpCarrierHom (expToRexpEmb f) ∘ a) b)
          (fun idx ↦ expOp (Fin.append (rexpCarrierHom (expToRexpEmb f) ∘ a) b idx)))
        (MvPolynomial.map (rexpRealHom (ExpToRexp N))
          (uJacDet (P := k) (k := m) (r := 0) H)) ≠ 0)
    (D : ℕ) (hD : 0 < D) (n : Fin (m - r) → Fin r → ℤ)
    (c₀ : Fin (m - r) → RexpCarrier (ExpToRexp M))
    (u : Fin (m - r) → RexpCarrier (ExpToRexp N))
    (hu_open : ∀ j : Fin (m - r), -1 < u j ∧ u j < 1)
    (hlin : ∀ j : Fin (m - r),
      (D : ℕ) • b (σ (Sum.inr j)) - ∑ i : Fin r, n j i • b (σ (Sum.inl i)) =
        rexpCarrierHom (expToRexpEmb f) (c₀ j) + u j) :
    ∃ T : Finset (RexpCarrier (ExpToRexp N)), T.card ≤ r ∧
      (∀ l : Fin m, b l ∈ rexpDcl (Set.range (rexpCarrierHom (expToRexpEmb f)) ∪
        (T : Set (RexpCarrier (ExpToRexp N))))) ∧
      (∀ l : Fin m, expOp (b l) ∈ rexpDcl (Set.range (rexpCarrierHom (expToRexpEmb f)) ∪
        (T : Set (RexpCarrier (ExpToRexp N))))) := by
  classical
  let e := expToRexpEmb f
  let ι := rexpCarrierHom e
  let RC := RexpCarrier (ExpToRexp N)
  let d := m - r
  let b₁ : Fin r → RC := fun i ↦ b (σ (Sum.inl i))
  let b₂ : Fin d → RC := fun j ↦ b (σ (Sum.inr j))
  let posE : Fin d → Fin r → ℕ := fun j i ↦ (n j i).toNat
  let negE : Fin d → Fin r → ℕ := fun j i ↦ (-n j i).toNat
  have hpn : ∀ j i, (posE j i : ℤ) - (negE j i : ℤ) = n j i := fun j i ↦ by
    dsimp only [posE, negE]; omega
  have hpn_rc : ∀ j i, (negE j i : RC) - (posE j i : RC) = -(n j i : RC) := fun j i ↦ by
    have h1 := congrArg (fun z : ℤ ↦ (z : RC)) (hpn j i)
    simp only [Int.cast_sub, Int.cast_natCast] at h1
    linarith
  have hrexp_u : ∀ j : Fin d, rexpOp (u j) = expOp (u j) := fun j ↦
    rexpOp_eq_expOp_of_mem_Icc (hu_open j).1.le (hu_open j).2.le
  -- Exponential equation identity `W_j = R_j` for each `j : Fin d`.
  let W : Fin d → RC := fun j ↦
    (expOp (b₂ j)) ^ D * ∏ i : Fin r, (expOp (b₁ i)) ^ negE j i
  have hW_pos : ∀ j : Fin d, 0 < W j := fun j ↦
    mul_pos (pow_pos (expOp_pos _) _) (Finset.prod_pos fun i _ ↦ pow_pos (expOp_pos _) _)
  have hW_eq : ∀ j : Fin d,
      W j = (∏ i : Fin r, (expOp (b₁ i)) ^ posE j i) * ι (expOp (c₀ j)) * rexpOp (u j) :=
    fun j ↦ by
      have hexp_sum : ∀ (s : Finset (Fin r)) (g : Fin r → RC),
          expOp (∑ i ∈ s, g i) = ∏ i ∈ s, expOp (g i) := fun s g ↦ by
        induction s using Finset.induction_on with
        | empty => simp [expOp_zero]
        | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, expOp_add, ih]
      have harg : D • b₂ j + ∑ i : Fin r, negE j i • b₁ i =
          (∑ i : Fin r, posE j i • b₁ i) + (ι (c₀ j) + u j) := by
        have hlinj :
            (D : RC) * b₂ j - ∑ i : Fin r, (n j i : RC) * b₁ i = ι (c₀ j) + u j := by
          simpa only [nsmul_eq_mul, zsmul_eq_mul] using hlin j
        have hdiff : ∑ i : Fin r, (posE j i : RC) * b₁ i -
            ∑ i : Fin r, (negE j i : RC) * b₁ i = ∑ i : Fin r, (n j i : RC) * b₁ i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 := hpn_rc j i
          linear_combination -b₁ i * h1
        simp only [nsmul_eq_mul]
        linear_combination hlinj - hdiff
      have h1 := congrArg expOp harg
      rw [expOp_add, expOp_add, expOp_add, expOp_nsmul, hexp_sum, hexp_sum,
        ← rexpCarrierHom_expOp f (c₀ j), ← hrexp_u j] at h1
      have h2 : (∏ i : Fin r, expOp (negE j i • b₁ i)) =
          ∏ i : Fin r, (expOp (b₁ i)) ^ negE j i :=
        Finset.prod_congr rfl fun i _ ↦ expOp_nsmul _ _
      have h3 : (∏ i : Fin r, expOp (posE j i • b₁ i)) =
          ∏ i : Fin r, (expOp (b₁ i)) ^ posE j i :=
        Finset.prod_congr rfl fun i _ ↦ expOp_nsmul _ _
      rw [h2, h3] at h1
      simpa only [W, mul_assoc] using h1
  -- Set up the `(3m - 2r)` equations `E` in `(3m - r)` variables `V` with base params `P0`.
  let P0 := (Fin k ⊕ Fin k) ⊕ (Fin d ⊕ Fin d)
  let V := Fin d ⊕ Fin d ⊕ Fin m ⊕ Fin r
  let E := Fin d ⊕ Fin d ⊕ Fin m
  let S_var := P0 ⊕ V ⊕ Fin d
  let vPA (i : Fin k) : S_var := Sum.inl (Sum.inl (Sum.inl i))
  let vPEA (i : Fin k) : S_var := Sum.inl (Sum.inl (Sum.inr i))
  let vPC (j : Fin d) : S_var := Sum.inl (Sum.inr (Sum.inl j))
  let vPEC (j : Fin d) : S_var := Sum.inl (Sum.inr (Sum.inr j))
  let vU (j : Fin d) : S_var := Sum.inr (Sum.inl (Sum.inl j))
  let vE2 (j : Fin d) : S_var := Sum.inr (Sum.inl (Sum.inr (Sum.inl j)))
  let vB (l : Fin m) : S_var := Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl l))))
  let vY1 (i : Fin r) : S_var := Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr i))))
  let vRU (j : Fin d) : S_var := Sum.inr (Sum.inr j)
  let vExpB (l : Fin m) : S_var :=
    match σ.symm l with
    | Sum.inl i => vY1 i
    | Sum.inr j => vE2 j
  let ψH : MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) ℝ →ₐ[ℝ] MvPolynomial S_var ℝ :=
    MvPolynomial.aeval (Sum.elim
      (Fin.addCases (motive := fun _ ↦ MvPolynomial S_var ℝ)
        (fun i ↦ MvPolynomial.X (vPA i)) (fun l ↦ MvPolynomial.X (vB l)))
      (Fin.addCases (motive := fun _ ↦ MvPolynomial S_var ℝ)
        (fun i ↦ MvPolynomial.X (vPEA i)) (fun l ↦ MvPolynomial.X (vExpB l))))
  let F_sys : E → MvPolynomial S_var ℝ := fun row ↦
    match row with
    | Sum.inl j =>
        MvPolynomial.C (D : ℝ) * MvPolynomial.X (vB (σ (Sum.inr j))) -
          (∑ i : Fin r, MvPolynomial.C (n j i : ℝ) * MvPolynomial.X (vB (σ (Sum.inl i)))) -
          MvPolynomial.X (vPC j) - MvPolynomial.X (vU j)
    | Sum.inr (Sum.inl j) =>
        (MvPolynomial.X (vE2 j)) ^ D *
            (∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ negE j i) -
          (∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ posE j i) *
            MvPolynomial.X (vPEC j) * MvPolynomial.X (vRU j)
    | Sum.inr (Sum.inr l) => ψH (H l)
  let valP0 : P0 → RexpCarrier (ExpToRexp M) := fun p ↦
    match p with
    | Sum.inl (Sum.inl i) => a i
    | Sum.inl (Sum.inr i) => expOp (a i)
    | Sum.inr (Sum.inl j) => c₀ j
    | Sum.inr (Sum.inr j) => expOp (c₀ j)
  let valV : V → RC := fun v ↦
    match v with
    | Sum.inl j => u j
    | Sum.inr (Sum.inl j) => expOp (b₂ j)
    | Sum.inr (Sum.inr (Sum.inl l)) => b l
    | Sum.inr (Sum.inr (Sum.inr i)) => expOp (b₁ i)
  let envFull : S_var → RC :=
    Sum.elim (fun p ↦ ι (valP0 p)) (Sum.elim valV (fun j ↦ rexpOp (u j)))
  let ev : MvPolynomial S_var ℝ →+* RC :=
    MvPolynomial.eval₂Hom (rexpRealHom (ExpToRexp N)) envFull
  have hvalExpB : ∀ l : Fin m, envFull (vExpB l) = expOp (b l) := fun l ↦ by
    dsimp only [vExpB]
    cases hσ : σ.symm l with
    | inl i =>
      have hl : l = σ (Sum.inl i) := (Equiv.symm_apply_eq σ).mp hσ
      simp [envFull, valV, vY1, b₁, hl]
    | inr j =>
      have hl : l = σ (Sum.inr j) := (Equiv.symm_apply_eq σ).mp hσ
      simp [envFull, valV, vE2, b₂, hl]
  have hψH_ev : ∀ Q : MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) ℝ,
      ev (ψH Q) =
        MvPolynomial.eval
          (Sum.elim (Fin.append (ι ∘ a) b) (fun idx ↦ expOp (Fin.append (ι ∘ a) b idx)))
          (MvPolynomial.map (rexpRealHom (ExpToRexp N)) Q) := fun Q ↦ by
    rw [MvPolynomial.eval_map]
    dsimp only [ev, ψH]
    rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
    have hcomp_hom : (MvPolynomial.eval₂Hom (rexpRealHom (ExpToRexp N)) envFull).comp
        (algebraMap ℝ (MvPolynomial S_var ℝ)) = rexpRealHom (ExpToRexp N) := by
      ext r; simp
    rw [hcomp_hom]
    refine congrArg (fun g ↦ MvPolynomial.eval₂ (rexpRealHom (ExpToRexp N)) g Q)
      (funext fun idx ↦ ?_)
    rcases idx with idx | idx
    · cases idx using Fin.addCases with
      | left i => simp [envFull, valP0, vPA, Fin.append_left]
      | right l => simp [envFull, valV, vB, Fin.append_right]
    · cases idx using Fin.addCases with
      | left i =>
        simp only [Sum.elim_inr, Fin.addCases_left, Fin.append_left, Function.comp_apply,
          MvPolynomial.eval₂Hom_X', envFull, valP0, vPEA, Sum.elim_inl, ι, e]
        exact rexpCarrierHom_expOp f (a i)
      | right l =>
        simp only [Sum.elim_inr, Fin.addCases_right, Fin.append_right, MvPolynomial.eval₂Hom_X']
        exact hvalExpB l
  have hF_zero : ∀ row : E, ev (F_sys row) = 0 := fun row ↦ by
    rcases row with j | j | l
    · simp only [F_sys, map_sub, map_mul, map_sum, ev,
        MvPolynomial.eval₂Hom_X', envFull, valV, valP0, vB, vPC, vU,
        Sum.elim_inl, Sum.elim_inr, map_natCast, map_intCast]
      have hlinj : (D : RC) * b (σ (Sum.inr j)) -
          ∑ i : Fin r, (n j i : RC) * b (σ (Sum.inl i)) = ι (c₀ j) + u j := by
        simpa only [nsmul_eq_mul, zsmul_eq_mul] using hlin j
      rw [hlinj]; ring
    · simp only [F_sys, map_sub, map_mul, map_pow, map_prod, ev, MvPolynomial.eval₂Hom_X',
        envFull, valV, valP0, vE2, vY1, vPEC, vRU, Sum.elim_inl, Sum.elim_inr]
      have h1 : (expOp (b₂ j)) ^ D * (∏ i : Fin r, (expOp (b₁ i)) ^ negE j i) = W j := rfl
      rw [h1, hW_eq j]; ring
    · rw [hψH_ev]; exact hzero l
  -- Full `(E × V)` Jacobian matrix `M_big` evaluated at `envFull`.
  let jacEntry (row : E) (v : V) : MvPolynomial S_var ℝ :=
    MvPolynomial.pderiv (Sum.inr (Sum.inl v)) (F_sys row) +
      match v with
      | Sum.inl j => MvPolynomial.X (vRU j) * MvPolynomial.pderiv (vRU j) (F_sys row)
      | Sum.inr _ => 0
  let M_big : Matrix E V RC := Matrix.of fun row v ↦ ev (jacEntry row v)
  -- Derivative chain rule for `ψH`.
  have hψH_pderiv_vB : ∀ (t : Fin m) (Q : MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) ℝ),
      MvPolynomial.pderiv (vB t) (ψH Q) = ψH (MvPolynomial.pderiv (Sum.inl (Fin.natAdd k t)) Q) :=
    fun t Q ↦ by
      induction Q using MvPolynomial.induction_on with
      | C r => simp
      | add P₁ P₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X P idx ih =>
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, ih]
        have hgen : MvPolynomial.pderiv (vB t) (ψH (MvPolynomial.X idx)) =
            ψH (MvPolynomial.pderiv (Sum.inl (Fin.natAdd k t)) (MvPolynomial.X idx)) := by
          rcases idx with idx | idx
          · cases idx using Fin.addCases with
            | left i =>
              simp [ψH, vPA, vB, S_var, V, P0, fin_castAdd_ne_natAdd i t]
            | right l =>
              have hne : (Fin.natAdd k l = Fin.natAdd k t) ↔ l = t := by simp [Fin.ext_iff]
              simp only [ψH, MvPolynomial.aeval_X, Sum.elim_inl, Fin.addCases_right,
                pderiv_X_eq_ite, vB, S_var, V, Sum.inr.injEq, Sum.inl.injEq, hne]
              split_ifs <;> simp
          · cases idx using Fin.addCases with
            | left i => simp [ψH, vPEA, vB, S_var, V, P0]
            | right l =>
              have hne : vExpB l ≠ vB t := by
                dsimp only [vExpB]; cases σ.symm l <;> simp [vY1, vE2, vB, S_var, V]
              simp [ψH, hne]
        rw [hgen, map_add, map_mul, map_mul]
  have hψH_pderiv_vExpB : ∀ (t : Fin m) (Q : MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) ℝ),
      MvPolynomial.pderiv (vExpB t) (ψH Q) =
        ψH (MvPolynomial.pderiv (Sum.inr (Fin.natAdd k t)) Q) := fun t Q ↦ by
    have hvExp_inj : Function.Injective vExpB := fun l₁ l₂ h ↦ by
      dsimp only [vExpB] at h
      cases h1 : σ.symm l₁ with
      | inl i₁ =>
        cases h2 : σ.symm l₂ with
        | inl i₂ =>
          rw [h1, h2] at h
          simp only [vY1, S_var, V, Sum.inr.injEq, Sum.inl.injEq] at h
          exact σ.symm.injective (by rw [h1, h2, h])
        | inr j₂ =>
          rw [h1, h2] at h
          simp only [vY1, vE2, S_var, V, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at h
      | inr j₁ =>
        cases h2 : σ.symm l₂ with
        | inl i₂ =>
          rw [h1, h2] at h
          simp only [vY1, vE2, S_var, V, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq] at h
        | inr j₂ =>
          rw [h1, h2] at h
          simp only [vE2, S_var, V, Sum.inr.injEq, Sum.inl.injEq] at h
          exact σ.symm.injective (by rw [h1, h2, h])
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add P₁ P₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X P idx ih =>
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, ih]
      have hgen : MvPolynomial.pderiv (vExpB t) (ψH (MvPolynomial.X idx)) =
          ψH (MvPolynomial.pderiv (Sum.inr (Fin.natAdd k t)) (MvPolynomial.X idx)) := by
        rcases idx with idx | idx
        · cases idx using Fin.addCases with
          | left i =>
            have hne : vPA i ≠ vExpB t := by
              dsimp only [vExpB]; cases σ.symm t <;> simp [vPA, vY1, vE2, S_var, V, P0]
            simp [ψH, hne]
          | right l =>
            have hne : vB l ≠ vExpB t := by
              dsimp only [vExpB]; cases σ.symm t <;> simp [vB, vY1, vE2, S_var, V]
            simp [ψH, hne]
        · cases idx using Fin.addCases with
          | left i =>
            have hne : vPEA i ≠ vExpB t := by
              dsimp only [vExpB]; cases σ.symm t <;> simp [vPEA, vY1, vE2, S_var, V, P0]
            simp [ψH, hne, fin_castAdd_ne_natAdd i t]
          | right l =>
            have hne : (Fin.natAdd k l = Fin.natAdd k t) ↔ l = t := by simp [Fin.ext_iff]
            simp only [ψH, MvPolynomial.aeval_X, Sum.elim_inr, Fin.addCases_right,
              pderiv_X_eq_ite, hvExp_inj.eq_iff, Sum.inr.injEq, hne]
            split_ifs <;> simp
      rw [hgen, map_add, map_mul, map_mul]
  have hψH_pderiv_vU : ∀ (j : Fin d) (Q : MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) ℝ),
      MvPolynomial.pderiv (vU j) (ψH Q) = 0 ∧ MvPolynomial.pderiv (vRU j) (ψH Q) = 0 :=
    fun j Q ↦ by
      induction Q using MvPolynomial.induction_on with
      | C r => simp
      | add P₁ P₂ ih₁ ih₂ =>
        simp only [map_add, ih₁.1, ih₂.1, ih₁.2, ih₂.2, add_zero, and_self]
      | mul_X P idx ih =>
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, ih.1, ih.2, mul_zero, add_zero]
        constructor
        · have h1 : MvPolynomial.pderiv (vU j) (ψH (MvPolynomial.X idx)) = 0 := by
            rcases idx with idx | idx
            · cases idx using Fin.addCases with
              | left i => simp [ψH, vPA, vU, S_var, V, P0]
              | right l => simp [ψH, vB, vU, S_var, V]
            · cases idx using Fin.addCases with
              | left i => simp [ψH, vPEA, vU, S_var, V, P0]
              | right l =>
                have hne : vExpB l ≠ vU j := by
                  dsimp only [vExpB]; cases σ.symm l <;> simp [vY1, vE2, vU, S_var, V]
                simp [ψH, hne]
          rw [h1, mul_zero]
        · have h2 : MvPolynomial.pderiv (vRU j) (ψH (MvPolynomial.X idx)) = 0 := by
            rcases idx with idx | idx
            · cases idx using Fin.addCases with
              | left i => simp [ψH, vPA, vRU, S_var, V, P0]
              | right l => simp [ψH, vB, vRU, S_var, V]
            · cases idx using Fin.addCases with
              | left i => simp [ψH, vPEA, vRU, S_var, V, P0]
              | right l =>
                have hne : vExpB l ≠ vRU j := by
                  dsimp only [vExpB]; cases σ.symm l <;> simp [vY1, vE2, vRU, S_var, V]
                simp [ψH, hne]
          rw [h2, mul_zero]
  -- Explicit entries of `M_big` on `E_L` and `E_Q`.
  have hML_u : ∀ j j' : Fin d, M_big (Sum.inl j) (Sum.inl j') = if j = j' then -1 else 0 :=
    fun j j' ↦ by
      by_cases h : j = j'
      · subst h; simp [M_big, jacEntry, F_sys, vB, vPC, vU, vRU, S_var, V, P0]
      · simp [M_big, jacEntry, F_sys, vB, vPC, vU, vRU, S_var, V, P0, h]
  have hML_e2 : ∀ j j' : Fin d, M_big (Sum.inl j) (Sum.inr (Sum.inl j')) = 0 := fun j j' ↦ by
    simp [M_big, jacEntry, F_sys, vB, vPC, vU, S_var, V, P0]
  have hML_y1 : ∀ (j : Fin d) (i : Fin r),
      M_big (Sum.inl j) (Sum.inr (Sum.inr (Sum.inr i))) = 0 := fun j i ↦ by
    simp [M_big, jacEntry, F_sys, vB, vPC, vU, S_var, V, P0]
  have hML_x : ∀ (j : Fin d) (t : Fin m),
      M_big (Sum.inl j) (Sum.inr (Sum.inr (Sum.inl t))) =
        match σ.symm t with
        | Sum.inl i => -(n j i : RC)
        | Sum.inr j' => if j = j' then (D : RC) else 0 := fun j t ↦ by
    simp only [M_big, Matrix.of_apply, jacEntry, F_sys, map_add, map_sub, map_sum,
      Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, pderiv_X_eq_ite,
      vB, vPC, vU, S_var, V, P0, Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, ↓reduceIte,
      mul_zero, add_zero, sub_zero, map_zero]
    simp only [map_mul, ev, map_natCast, map_intCast]
    cases hσ : σ.symm t with
    | inl i₀ =>
      have ht : t = σ (Sum.inl i₀) := (Equiv.symm_apply_eq σ).mp hσ
      have hne1 : σ (Sum.inr j) ≠ t := by rw [ht]; exact σ.injective.ne Sum.inr_ne_inl
      simp only [hne1, ↓reduceIte, map_zero, mul_zero, zero_sub]
      have hsum : (∑ i : Fin r, (n j i : RC) *
          MvPolynomial.eval₂Hom (rexpRealHom (ExpToRexp N)) envFull
            (if σ (Sum.inl i) = t then (1 : MvPolynomial S_var ℝ) else 0)) =
          (n j i₀ : RC) := by
        rw [Finset.sum_eq_single i₀]
        · simp [ht]
        · intro i _ hi
          have hne : σ (Sum.inl i) ≠ t := by
            rw [ht]; exact σ.injective.ne (fun h ↦ hi (Sum.inl.inj h))
          simp [hne]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      rw [hsum]
    | inr j₀ =>
      have ht : t = σ (Sum.inr j₀) := (Equiv.symm_apply_eq σ).mp hσ
      have hsum : (∑ i : Fin r, (n j i : RC) *
          MvPolynomial.eval₂Hom (rexpRealHom (ExpToRexp N)) envFull
            (if σ (Sum.inl i) = t then (1 : MvPolynomial S_var ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : σ (Sum.inl i) ≠ t := by rw [ht]; exact σ.injective.ne Sum.inl_ne_inr
        simp [hne]
      rw [hsum, sub_zero]
      simp only [ht, σ.injective.eq_iff, Sum.inr.injEq]
      split_ifs <;> simp
  have hMQ_u : ∀ j j' : Fin d,
      M_big (Sum.inr (Sum.inl j)) (Sum.inl j') = if j = j' then -W j else 0 := fun j j' ↦ by
    simp only [M_big, Matrix.of_apply, jacEntry, F_sys, map_add, map_sub, map_mul]
    have hdu1 : ev (MvPolynomial.pderiv (vU j') ((MvPolynomial.X (vE2 j)) ^ D *
        ∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ negE j i)) = 0 := by
      have hne1 : vE2 j ≠ vU j' := by simp [vE2, vU, S_var, V]
      have h0 : ev (MvPolynomial.pderiv (vU j')
          (∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ negE j i)) = 0 :=
        eval₂Hom_pderiv_prod_X_pow_of_ne (rexpRealHom (ExpToRexp N)) envFull vY1 (negE j)
          (v := vU j') (fun i ↦ by simp [vY1, vU, S_var, V])
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X_pow]
      simp [hne1, h0]
    have hdu2 : ev (MvPolynomial.pderiv (vU j')
        ((∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ posE j i) *
          MvPolynomial.X (vPEC j) * MvPolynomial.X (vRU j))) = 0 := by
      have h0 : ev (MvPolynomial.pderiv (vU j')
          (∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ posE j i)) = 0 :=
        eval₂Hom_pderiv_prod_X_pow_of_ne (rexpRealHom (ExpToRexp N)) envFull vY1 (posE j)
          (v := vU j') (fun i ↦ by simp [vY1, vU, S_var, V])
      simp [Derivation.leibniz, smul_eq_mul, vPEC, vRU, vU, S_var, V, P0, h0]
    have hdru1 : ev (MvPolynomial.pderiv (vRU j') ((MvPolynomial.X (vE2 j)) ^ D *
        ∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ negE j i)) = 0 := by
      have hne1 : vE2 j ≠ vRU j' := by simp [vE2, vRU, S_var, V]
      have h0 : ev (MvPolynomial.pderiv (vRU j')
          (∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ negE j i)) = 0 :=
        eval₂Hom_pderiv_prod_X_pow_of_ne (rexpRealHom (ExpToRexp N)) envFull vY1 (negE j)
          (v := vRU j') (fun i ↦ by simp [vY1, vRU, S_var, V])
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X_pow]
      simp [hne1, h0]
    have hdru2 : ev (MvPolynomial.pderiv (vRU j')
        ((∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ posE j i) *
          MvPolynomial.X (vPEC j) * MvPolynomial.X (vRU j))) =
        if j = j' then
          (∏ i : Fin r, (expOp (b₁ i)) ^ posE j i) * ι (expOp (c₀ j))
        else 0 := by
      have h0 : ev (MvPolynomial.pderiv (vRU j')
          (∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ posE j i)) = 0 :=
        eval₂Hom_pderiv_prod_X_pow_of_ne (rexpRealHom (ExpToRexp N)) envFull vY1 (posE j)
          (v := vRU j') (fun i ↦ by simp [vY1, vRU, S_var, V])
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_X_eq_ite, vPEC, vRU, S_var, V, P0,
        reduceCtorEq, Sum.inr.injEq, ↓reduceIte, mul_zero, zero_add, add_zero, map_add, map_mul,
        h0]
      split_ifs with h
      · simp [ev, envFull, valV, valP0, vY1]
      · simp
    change (ev (MvPolynomial.pderiv (vU j') _) - ev (MvPolynomial.pderiv (vU j') _)) +
      ev (MvPolynomial.X (vRU j')) *
        (ev (MvPolynomial.pderiv (vRU j') _) - ev (MvPolynomial.pderiv (vRU j') _)) = _
    rw [hdu1, hdu2, hdru1, hdru2, sub_self, zero_add, zero_sub]
    split_ifs with h
    · subst h
      simp only [ev, MvPolynomial.eval₂Hom_X', envFull, Sum.elim_inr, vRU, hW_eq j]
      ring
    · simp
  have hMQ_e2 : ∀ j j' : Fin d,
      M_big (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j')) =
        if j = j' then (D : RC) * (expOp (b₂ j)) ^ (D - 1) *
          ∏ i : Fin r, (expOp (b₁ i)) ^ negE j i else 0 := fun j j' ↦ by
    simp only [M_big, Matrix.of_apply, jacEntry, F_sys, map_add, map_sub, map_zero, add_zero]
    have hd1 : ev (MvPolynomial.pderiv (vE2 j')
        ((MvPolynomial.X (vE2 j)) ^ D * ∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ negE j i)) =
        if j = j' then (D : RC) * (expOp (b₂ j)) ^ (D - 1) *
          ∏ i : Fin r, (expOp (b₁ i)) ^ negE j i else 0 := by
      have h0 : ev (MvPolynomial.pderiv (vE2 j')
          (∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ negE j i)) = 0 :=
        eval₂Hom_pderiv_prod_X_pow_of_ne (rexpRealHom (ExpToRexp N)) envFull vY1 (negE j)
          (v := vE2 j') (fun i ↦ by simp [vY1, vE2, S_var, V])
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X_pow, map_add, map_mul, map_mul,
        h0, mul_zero, zero_add]
      have hcond : (vE2 j = vE2 j') ↔ j = j' := by
        simp [vE2, S_var, V]
      simp only [hcond]
      split_ifs with h
      · simp [ev, envFull, valV, vE2, vY1]
        ring
      · simp
    have hd2 : ev (MvPolynomial.pderiv (vE2 j')
        ((∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ posE j i) *
          MvPolynomial.X (vPEC j) * MvPolynomial.X (vRU j))) = 0 := by
      have h0 : ev (MvPolynomial.pderiv (vE2 j')
          (∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ posE j i)) = 0 :=
        eval₂Hom_pderiv_prod_X_pow_of_ne (rexpRealHom (ExpToRexp N)) envFull vY1 (posE j)
          (v := vE2 j') (fun i ↦ by simp [vY1, vE2, S_var, V])
      simp [Derivation.leibniz, smul_eq_mul, vPEC, vRU, vE2, S_var, V, P0, h0]
    change ev (MvPolynomial.pderiv (vE2 j') _) - ev (MvPolynomial.pderiv (vE2 j') _) = _
    rw [hd1, hd2, sub_zero]
  have hMQ_x : ∀ (j : Fin d) (t : Fin m),
      M_big (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr (Sum.inl t))) = 0 := fun j t ↦ by
    simp only [M_big, Matrix.of_apply, jacEntry, F_sys, map_add, map_sub, map_zero, add_zero]
    have hd1 : ev (MvPolynomial.pderiv (vB t) ((MvPolynomial.X (vE2 j)) ^ D *
        ∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ negE j i)) = 0 := by
      have hne1 : vE2 j ≠ vB t := by simp [vE2, vB, S_var, V]
      have h0 : ev (MvPolynomial.pderiv (vB t)
          (∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ negE j i)) = 0 :=
        eval₂Hom_pderiv_prod_X_pow_of_ne (rexpRealHom (ExpToRexp N)) envFull vY1 (negE j)
          (v := vB t) (fun i ↦ by simp [vY1, vB, S_var, V])
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X_pow]
      simp [hne1, h0]
    have hd2 : ev (MvPolynomial.pderiv (vB t)
        ((∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ posE j i) *
          MvPolynomial.X (vPEC j) * MvPolynomial.X (vRU j))) = 0 := by
      have h0 : ev (MvPolynomial.pderiv (vB t)
          (∏ i : Fin r, (MvPolynomial.X (vY1 i)) ^ posE j i)) = 0 :=
        eval₂Hom_pderiv_prod_X_pow_of_ne (rexpRealHom (ExpToRexp N)) envFull vY1 (posE j)
          (v := vB t) (fun i ↦ by simp [vY1, vB, S_var, V])
      simp [Derivation.leibniz, smul_eq_mul, vPEC, vRU, vB, S_var, V, P0, h0]
    change ev (MvPolynomial.pderiv (vB t) _) - ev (MvPolynomial.pderiv (vB t) _) = 0
    rw [hd1, hd2, sub_self]
  have hMQ_y1_mul : ∀ (j : Fin d) (i : Fin r),
      M_big (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr (Sum.inr i))) * expOp (b₁ i) =
        -(n j i : RC) * W j := fun j i ↦ by
    have hvY1_inj : Function.Injective vY1 := fun i₁ i₂ h ↦ by
      simp only [vY1, S_var, V, Sum.inr.injEq, Sum.inl.injEq] at h; exact h
    simp only [M_big, Matrix.of_apply, jacEntry, F_sys, map_add, map_sub, map_zero, add_zero]
    have hd1 : ev (MvPolynomial.pderiv (vY1 i)
        ((MvPolynomial.X (vE2 j)) ^ D * ∏ l : Fin r, (MvPolynomial.X (vY1 l)) ^ negE j l)) *
        expOp (b₁ i) = (negE j i : RC) * W j := by
      have hne1 : vE2 j ≠ vY1 i := by simp [vE2, vY1, S_var, V]
      have h0 : ev (MvPolynomial.pderiv (vY1 i)
          (∏ l : Fin r, (MvPolynomial.X (vY1 l)) ^ negE j l)) * envFull (vY1 i) =
          (negE j i : RC) * ∏ l : Fin r, (envFull (vY1 l)) ^ negE j l :=
        eval₂Hom_pderiv_prod_X_pow_mul (rexpRealHom (ExpToRexp N)) envFull vY1 hvY1_inj
          (negE j) i
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X_pow]
      simp only [hne1, ↓reduceIte, mul_zero, add_zero, map_mul]
      have hval : envFull (vY1 i) = expOp (b₁ i) := rfl
      rw [← hval, mul_assoc, h0]
      simp only [ev, map_pow, MvPolynomial.eval₂Hom_X', envFull, valV, vE2, vY1,
        Sum.elim_inl, Sum.elim_inr, W]
      ring
    have hd2 : ev (MvPolynomial.pderiv (vY1 i)
        ((∏ l : Fin r, (MvPolynomial.X (vY1 l)) ^ posE j l) *
          MvPolynomial.X (vPEC j) * MvPolynomial.X (vRU j))) * expOp (b₁ i) =
        (posE j i : RC) * W j := by
      have h0 : ev (MvPolynomial.pderiv (vY1 i)
          (∏ l : Fin r, (MvPolynomial.X (vY1 l)) ^ posE j l)) * envFull (vY1 i) =
          (posE j i : RC) * ∏ l : Fin r, (envFull (vY1 l)) ^ posE j l :=
        eval₂Hom_pderiv_prod_X_pow_mul (rexpRealHom (ExpToRexp N)) envFull vY1 hvY1_inj
          (posE j) i
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_X_eq_ite, vPEC, vRU, vY1, S_var, V, P0,
        Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_zero, zero_add, map_mul]
      have hval : envFull (vY1 i) = expOp (b₁ i) := rfl
      rw [← hval]
      calc
        ev (MvPolynomial.X (vRU j)) * (ev (MvPolynomial.X (vPEC j)) *
            ev (MvPolynomial.pderiv (vY1 i)
              (∏ l : Fin r, (MvPolynomial.X (vY1 l)) ^ posE j l))) * envFull (vY1 i)
          = (ev (MvPolynomial.pderiv (vY1 i)
              (∏ l : Fin r, (MvPolynomial.X (vY1 l)) ^ posE j l)) * envFull (vY1 i)) *
              ev (MvPolynomial.X (vPEC j)) * ev (MvPolynomial.X (vRU j)) := by ring
        _ = (posE j i : RC) * ((∏ l : Fin r, (expOp (b₁ l)) ^ posE j l) *
              ι (expOp (c₀ j)) * rexpOp (u j)) := by
            rw [h0]
            simp only [ev, MvPolynomial.eval₂Hom_X', envFull, valV, valP0, vY1, vPEC, vRU,
              Sum.elim_inl, Sum.elim_inr]
            ring
        _ = (posE j i : RC) * W j := by rw [← hW_eq j]
    change (ev (MvPolynomial.pderiv (vY1 i) _) - ev (MvPolynomial.pderiv (vY1 i) _)) *
      expOp (b₁ i) = _
    rw [sub_mul, hd1, hd2, ← sub_mul, hpn_rc j i]
  -- Define tangent matrix `T_mat : Matrix V (Fin m) RC` and verify `M_big * T_mat`.
  let T_mat : Matrix V (Fin m) RC := Matrix.of fun v t ↦
    match v with
    | Sum.inl j =>
        match σ.symm t with
        | Sum.inl i => -(n j i : RC)
        | Sum.inr j' => if j = j' then (D : RC) else 0
    | Sum.inr (Sum.inl j) => if t = σ (Sum.inr j) then expOp (b₂ j) else 0
    | Sum.inr (Sum.inr (Sum.inl t')) => if t' = t then 1 else 0
    | Sum.inr (Sum.inr (Sum.inr i)) => if t = σ (Sum.inl i) then expOp (b₁ i) else 0
  let J : Matrix (Fin m) (Fin m) RC := Matrix.of fun l t ↦
    MvPolynomial.eval
      (Sum.elim (Fin.append (ι ∘ a) b) (fun idx ↦ expOp (Fin.append (ι ∘ a) b idx)))
      (MvPolynomial.map (rexpRealHom (ExpToRexp N)) (partialExpPoly (Fin.natAdd k t) (H l)))
  have hJ_det : J.det ≠ 0 := by
    have heq : J.det =
        MvPolynomial.eval
          (Sum.elim (Fin.append (ι ∘ a) b) (fun idx ↦ expOp (Fin.append (ι ∘ a) b idx)))
          (MvPolynomial.map (rexpRealHom (ExpToRexp N))
            (uJacDet (P := k) (k := m) (r := 0) H)) := by
      rw [uJacDet_def]
      let M₀ : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (k + m) ⊕ Fin (k + m)) ℝ) :=
        Matrix.of fun l t ↦ partialExpPoly (uIdx k m 0 t) (H l)
      change J.det =
        (MvPolynomial.eval
          (Sum.elim (Fin.append (ι ∘ a) b) (fun idx ↦ expOp (Fin.append (ι ∘ a) b idx))))
          ((MvPolynomial.map (rexpRealHom (ExpToRexp N))) M₀.det)
      rw [RingHom.map_det, RingHom.map_det]
      rfl
    rw [heq]; exact hdet
  have hMT : ∀ (row : E) (t : Fin m),
      (M_big * T_mat) row t = match row with | Sum.inr (Sum.inr l) => J l t | _ => 0 :=
    fun row t ↦ by
      rw [Matrix.mul_apply]
      dsimp only [V]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      rcases row with j | j | l
      · simp_rw [hML_u, hML_e2, hML_y1, hML_x]
        simp only [zero_mul, ite_mul, neg_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte, T_mat, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
        cases σ.symm t <;> simp
      · simp_rw [hMQ_u, hMQ_e2, hMQ_x]
        simp only [zero_mul, Finset.sum_const_zero, zero_add, ite_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, T_mat, Matrix.of_apply]
        cases hσ : σ.symm t with
        | inl i₀ =>
          have ht : t = σ (Sum.inl i₀) := (Equiv.symm_apply_eq σ).mp hσ
          have hne_e2 : t ≠ σ (Sum.inr j) := by rw [ht]; exact σ.injective.ne Sum.inl_ne_inr
          simp only [hne_e2, ↓reduceIte, mul_zero]
          have hsum_y1 : (∑ i : Fin r,
              M_big (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr (Sum.inr i))) *
                if t = σ (Sum.inl i) then expOp (b₁ i) else 0) = -(n j i₀ : RC) * W j := by
            rw [Finset.sum_eq_single i₀]
            · simp only [ht, ↓reduceIte]; exact hMQ_y1_mul j i₀
            · intro i _ hi
              have hne : t ≠ σ (Sum.inl i) := by
                rw [ht]; exact σ.injective.ne (fun h ↦ hi (Sum.inl.inj h).symm)
              simp [hne]
            · intro h; exact (h (Finset.mem_univ i₀)).elim
          rw [hsum_y1]; ring
        | inr j₀ =>
          have ht : t = σ (Sum.inr j₀) := (Equiv.symm_apply_eq σ).mp hσ
          have hsum_y1 : (∑ i : Fin r,
              M_big (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr (Sum.inr i))) *
                if t = σ (Sum.inl i) then expOp (b₁ i) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hne : t ≠ σ (Sum.inl i) := by rw [ht]; exact σ.injective.ne Sum.inr_ne_inl
            simp [hne]
          rw [hsum_y1, add_zero]
          simp only [ht, σ.injective.eq_iff, Sum.inr.injEq]
          by_cases hjj : j = j₀
          · subst hjj
            simp only [↓reduceIte, W]
            calc
              -(expOp (b₂ j) ^ D * ∏ i : Fin r, (expOp (b₁ i)) ^ negE j i) * (D : RC) +
                  (D : RC) * (expOp (b₂ j)) ^ (D - 1) *
                    (∏ i : Fin r, (expOp (b₁ i)) ^ negE j i) * expOp (b₂ j)
                = -(expOp (b₂ j) ^ D *
                      ∏ i : Fin r, (expOp (b₁ i)) ^ negE j i) * (D : RC) +
                    ((D : RC) * (expOp (b₂ j)) ^ (D - 1) * expOp (b₂ j)) *
                      ∏ i : Fin r, (expOp (b₁ i)) ^ negE j i := by ring
              _ = 0 := by rw [nat_mul_pow_sub_one_mul]; ring
          · simp [hjj, Ne.symm hjj]
      · have hu0 : ∀ j : Fin d, M_big (Sum.inr (Sum.inr l)) (Sum.inl j) = 0 := fun j ↦ by
          simp only [M_big, Matrix.of_apply, jacEntry, F_sys]
          rw [(hψH_pderiv_vU j (H l)).1, (hψH_pderiv_vU j (H l)).2]; simp
        simp_rw [hu0]
        simp only [zero_mul, Finset.sum_const_zero, zero_add, T_mat, Matrix.of_apply]
        have hsum_x : (∑ t' : Fin m,
            M_big (Sum.inr (Sum.inr l)) (Sum.inr (Sum.inr (Sum.inl t'))) *
              if t' = t then (1 : RC) else 0) =
            ev (ψH (MvPolynomial.pderiv (Sum.inl (Fin.natAdd k t)) (H l))) := by
          rw [Finset.sum_eq_single t]
          · simp only [↓reduceIte, mul_one, M_big, Matrix.of_apply, jacEntry, F_sys, add_zero]
            exact congrArg ev (hψH_pderiv_vB t (H l))
          · intro t' _ ht'; simp [ht']
          · intro h; exact (h (Finset.mem_univ t)).elim
        have hsum_exp : (∑ j : Fin d, M_big (Sum.inr (Sum.inr l)) (Sum.inr (Sum.inl j)) *
              if t = σ (Sum.inr j) then expOp (b₂ j) else 0) +
            (∑ i : Fin r, M_big (Sum.inr (Sum.inr l)) (Sum.inr (Sum.inr (Sum.inr i))) *
              if t = σ (Sum.inl i) then expOp (b₁ i) else 0) =
            ev (ψH (MvPolynomial.pderiv (Sum.inr (Fin.natAdd k t)) (H l))) * expOp (b t) := by
          cases hσ : σ.symm t with
          | inl i₀ =>
            have ht : t = σ (Sum.inl i₀) := (Equiv.symm_apply_eq σ).mp hσ
            have hs1 : (∑ j : Fin d, M_big (Sum.inr (Sum.inr l)) (Sum.inr (Sum.inl j)) *
                if t = σ (Sum.inr j) then expOp (b₂ j) else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hne : t ≠ σ (Sum.inr j) := by rw [ht]; exact σ.injective.ne Sum.inl_ne_inr
              simp [hne]
            rw [hs1, zero_add, Finset.sum_eq_single i₀]
            · simp only [ht, ↓reduceIte]
              have hv : vExpB t = vY1 i₀ := by simp [vExpB, hσ]
              simp only [M_big, Matrix.of_apply, jacEntry, F_sys, add_zero, b₁, ← ht]
              change ev (MvPolynomial.pderiv (vY1 i₀) (ψH (H l))) * expOp (b t) = _
              rw [← hv, hψH_pderiv_vExpB]
            · intro i _ hi
              have hne : t ≠ σ (Sum.inl i) := by
                rw [ht]; exact σ.injective.ne (fun h ↦ hi (Sum.inl.inj h).symm)
              simp [hne]
            · intro h; exact (h (Finset.mem_univ i₀)).elim
          | inr j₀ =>
            have ht : t = σ (Sum.inr j₀) := (Equiv.symm_apply_eq σ).mp hσ
            have hs2 : (∑ i : Fin r, M_big (Sum.inr (Sum.inr l)) (Sum.inr (Sum.inr (Sum.inr i))) *
                if t = σ (Sum.inl i) then expOp (b₁ i) else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              have hne : t ≠ σ (Sum.inl i) := by rw [ht]; exact σ.injective.ne Sum.inr_ne_inl
              simp [hne]
            rw [hs2, add_zero, Finset.sum_eq_single j₀]
            · simp only [ht, ↓reduceIte]
              have hv : vExpB t = vE2 j₀ := by simp [vExpB, hσ]
              simp only [M_big, Matrix.of_apply, jacEntry, F_sys, add_zero, b₂, ← ht]
              change ev (MvPolynomial.pderiv (vE2 j₀) (ψH (H l))) * expOp (b t) = _
              rw [← hv, hψH_pderiv_vExpB]
            · intro j _ hj
              have hne : t ≠ σ (Sum.inr j) := by
                rw [ht]; exact σ.injective.ne (fun h ↦ hj (Sum.inr.inj h).symm)
              simp [hne]
            · intro h; exact (h (Finset.mem_univ j₀)).elim
        rw [← add_assoc, add_comm _ (∑ t' : Fin m, _), add_assoc, hsum_x, hsum_exp]
        simp only [J, Matrix.of_apply, partialExpPoly_def, (Fin.natAdd k t).isLt, ↓reduceDIte,
          Fin.eta, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.map_X, Sum.elim_inr,
          Fin.append_right]
        rw [hψH_ev, hψH_ev]
        ring
  -- Full row rank of `M_big`.
  have hrow_ind : ∀ w : E → RC, w ᵥ* M_big = 0 → w = 0 := fun w hw ↦ by
    have hwH : (fun l : Fin m ↦ w (Sum.inr (Sum.inr l))) = 0 := by
      have hwJ : (fun l : Fin m ↦ w (Sum.inr (Sum.inr l))) ᵥ* J = 0 := by
        funext t
        have h1 : ((w ᵥ* M_big) ᵥ* T_mat) t = 0 := by rw [hw]; simp
        rw [Matrix.vecMul_vecMul] at h1
        simp only [Matrix.vecMul, dotProduct] at h1
        dsimp only [E] at h1
        simp only [Fintype.sum_sum_type, hMT, mul_zero, Finset.sum_const_zero, zero_add] at h1
        exact h1
      exact (Matrix.Nondegenerate.of_det_ne_zero hJ_det).separatingLeft.eq_zero_of_vecMul_eq_zero
        hwJ
    have hwQ : ∀ j : Fin d, w (Sum.inr (Sum.inl j)) = 0 := fun j ↦ by
      have h1 := congrFun hw (Sum.inr (Sum.inl j))
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h1
      dsimp only [E] at h1
      simp only [Fintype.sum_sum_type, hML_e2, hMQ_e2, mul_zero, Finset.sum_const_zero,
        zero_add, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
      have hH0 : (∑ l : Fin m, w (Sum.inr (Sum.inr l)) *
          M_big (Sum.inr (Sum.inr l)) (Sum.inr (Sum.inl j))) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [congrFun hwH l, Pi.zero_apply, zero_mul]
      rw [hH0, add_zero] at h1
      have hfac_pos : 0 < (D : RC) * (expOp (b₂ j)) ^ (D - 1) *
          ∏ i : Fin r, (expOp (b₁ i)) ^ negE j i :=
        mul_pos (mul_pos (Nat.cast_pos.mpr hD) (pow_pos (expOp_pos _) _))
          (Finset.prod_pos fun i _ ↦ pow_pos (expOp_pos _) _)
      exact (mul_eq_zero.mp h1).resolve_right hfac_pos.ne'
    have hwL : ∀ j : Fin d, w (Sum.inl j) = 0 := fun j ↦ by
      have h1 := congrFun hw (Sum.inl j)
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at h1
      dsimp only [E] at h1
      simp only [Fintype.sum_sum_type, hML_u, mul_ite, mul_neg, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
      have hQ0 : (∑ j' : Fin d, w (Sum.inr (Sum.inl j')) *
          M_big (Sum.inr (Sum.inl j')) (Sum.inl j)) = 0 :=
        Finset.sum_eq_zero fun j' _ ↦ by rw [hwQ j', zero_mul]
      have hH0 : (∑ l : Fin m, w (Sum.inr (Sum.inr l)) *
          M_big (Sum.inr (Sum.inr l)) (Sum.inl j)) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by rw [congrFun hwH l, Pi.zero_apply, zero_mul]
      rw [hQ0, hH0, add_zero, add_zero] at h1
      exact neg_eq_zero.mp h1
    funext row
    rcases row with j | j | l
    · exact hwL j
    · exact hwQ j
    · exact congrFun hwH l
  -- The `d` columns `u : Fin d` are linearly independent.
  have hcol_u : LinearIndependent RC (fun j : Fin d ↦ fun row : E ↦ M_big row (Sum.inl j)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j₀
    have h0 := congrFun hc (Sum.inl j₀)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hML_u,
      mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
    exact neg_eq_zero.mp h0
  -- Extend `u` to a column basis `B ⊆ V` of size `Fintype.card E = d + (d + m)`.
  obtain ⟨B, hB_u, hB_card, hB_ind⟩ :=
    exists_col_basis_extending M_big d ⟨Sum.inl, Sum.inl_injective⟩ hrow_ind hcol_u
  let B₀ : Finset V := Finset.univ.image Sum.inl
  let B₁ : Finset V := B \ B₀
  let C_rem : Finset V := Bᶜ
  let n_tot := d + (d + m)
  let p_base := (k + k) + (d + d)
  have hs_le : d ≤ n_tot := Nat.le_add_right d (d + m)
  have hcardE : Fintype.card E = n_tot := by
    simp only [E, n_tot, Fintype.card_sum, Fintype.card_fin]
  have hB₀_sub : B₀ ⊆ B := fun v hv ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact hB_u j
  have hB₀_card : B₀.card = d := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  have hB₁_card : B₁.card = d + m := by
    have hsum := Finset.card_union_of_disjoint (s := B₀) (t := B₁)
      (Finset.disjoint_sdiff)
    rw [Finset.union_sdiff_of_subset hB₀_sub] at hsum
    omega
  have hC_card : C_rem.card = r := by
    have hcardV : Fintype.card V = n_tot + r := by
      simp only [V, n_tot, Fintype.card_sum, Fintype.card_fin]; omega
    rw [Finset.card_compl, hcardV, hB_card, hcardE]; omega
  -- Construct `eE : Fin n_tot ≃ E`, `eB : Fin n_tot ≃ B`, `eC : Fin r ≃ C_rem`, `eP`.
  let eE : Fin n_tot ≃ E :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let eB₀ : Fin d ≃ B₀ :=
    (Equiv.ofInjective (Sum.inl : Fin d → V) Sum.inl_injective).trans
      (Equiv.subtypeEquivRight fun v ↦ by simp [B₀])
  let eB₁ : Fin (d + m) ≃ B₁ := (Fintype.equivFinOfCardEq (by simp [hB₁_card])).symm
  let eB_sum : B₀ ⊕ B₁ ≃ B :=
    { toFun := Sum.elim (fun x ↦ ⟨x.val, hB₀_sub x.property⟩)
        (fun x ↦ ⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩)
      invFun := fun x ↦ if hx : x.val ∈ B₀ then Sum.inl ⟨x.val, hx⟩
        else Sum.inr ⟨x.val, Finset.mem_sdiff.mpr ⟨x.property, hx⟩⟩
      left_inv := fun x ↦ by
        rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
        · simp [hv]
        · simp [(Finset.mem_sdiff.mp hv).2]
      right_inv := fun ⟨v, hv⟩ ↦ by by_cases h : v ∈ B₀ <;> simp [h] }
  let eB : Fin n_tot ≃ B :=
    finSumFinEquiv.symm.trans ((eB₀.sumCongr eB₁).trans eB_sum)
  have heB_u : ∀ j : Fin d, (eB (Fin.castLE hs_le j)).val = Sum.inl j := fun j ↦ by
    have hcast : Fin.castLE hs_le j = Fin.castAdd (d + m) j := Fin.ext rfl
    have hsymm : (finSumFinEquiv (m := d) (n := d + m)).symm (Fin.castAdd (d + m) j) =
        Sum.inl j := by
      rw [Equiv.symm_apply_eq, finSumFinEquiv_apply_left]
    rw [hcast]
    simp [eB, eB_sum, eB₀, Equiv.sumCongr_apply, hsymm]
  let eC : Fin r ≃ C_rem := (Fintype.equivFinOfCardEq (by simp [hC_card])).symm
  let eP0 : Fin p_base ≃ P0 :=
    finSumFinEquiv.symm.trans (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm)
  let eP : Fin (p_base + r) ≃ P0 ⊕ C_rem :=
    finSumFinEquiv.symm.trans (eP0.sumCongr eC)
  -- Bijection `ρ : S_var ≃ Fin (p_base + r) ⊕ Fin n_tot ⊕ Fin d`.
  let ρ : S_var ≃ Fin (p_base + r) ⊕ Fin n_tot ⊕ Fin d :=
    { toFun := fun s ↦
        match s with
        | Sum.inl p => Sum.inl (eP.symm (Sum.inl p))
        | Sum.inr (Sum.inl v) =>
            if hv : v ∈ B then Sum.inr (Sum.inl (eB.symm ⟨v, hv⟩))
            else Sum.inl (eP.symm (Sum.inr ⟨v, Finset.mem_compl.mpr hv⟩))
        | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)
      invFun := fun s ↦
        match s with
        | Sum.inl p =>
            match eP p with
            | Sum.inl p0 => Sum.inl p0
            | Sum.inr c => Sum.inr (Sum.inl c.val)
        | Sum.inr (Sum.inl idx) => Sum.inr (Sum.inl (eB idx).val)
        | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)
      left_inv := fun s ↦ by
        rcases s with p | (v | j)
        · simp
        · by_cases hv : v ∈ B <;> simp [hv]
        · rfl
      right_inv := fun s ↦ by
        rcases s with p | (idx | j)
        · cases hp : eP p with
          | inl p0 =>
            simp only [hp]
            exact congrArg Sum.inl (by rw [← hp, Equiv.symm_apply_apply])
          | inr c =>
            have hnot : c.val ∉ B := Finset.mem_compl.mp c.property
            simp only [hp, hnot, ↓reduceDIte]
            exact congrArg Sum.inl (by rw [← hp, Equiv.symm_apply_apply])
        · simp [(eB idx).property]
        · rfl }
  -- Form finset `T = C_rem.image valV` (`T.card ≤ r`) and `K = rexpDclSub A`.
  let T : Finset RC := C_rem.image valV
  have hT_card : T.card ≤ r := Finset.card_image_le.trans hC_card.le
  let A : Set RC := Set.range ι ∪ (T : Set RC)
  let embK : rexpDclSub A ↪[realExpansion rexpFunctionFamily] ExpToRexp N := rexpDclSubEmb A
  have hvalP0_mem : ∀ p : P0, ι (valP0 p) ∈ Set.range (rexpCarrierHom embK) := fun p ↦ by
    rw [range_rexpCarrierHom_rexpDclSubEmb]
    exact subset_rexpDcl A (Or.inl ⟨valP0 p, rfl⟩)
  have hvalC_mem : ∀ c : C_rem, valV c.val ∈ Set.range (rexpCarrierHom embK) := fun c ↦ by
    rw [range_rexpCarrierHom_rexpDclSubEmb]
    exact subset_rexpDcl A (Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem valV c.property)))
  let paramK_rc : Fin (p_base + r) → RC := fun p ↦
    match eP p with
    | Sum.inl p0 => ι (valP0 p0)
    | Sum.inr c => valV c.val
  have hparam_mem : ∀ p : Fin (p_base + r), paramK_rc p ∈ Set.range (rexpCarrierHom embK) :=
    fun p ↦ by
      dsimp only [paramK_rc]
      cases eP p with
      | inl p0 => exact hvalP0_mem p0
      | inr c => exact hvalC_mem c
  choose paramK hparamK using hparam_mem
  let zB : Fin n_tot → RC := fun idx ↦ valV (eB idx).val
  let P_fin : Fin n_tot → MvPolynomial (Fin (p_base + r) ⊕ Fin n_tot ⊕ Fin d) ℝ :=
    fun i ↦ MvPolynomial.rename ρ (F_sys (eE i))
  have hopen_zB : ∀ j : Fin d, -1 < zB (Fin.castLE hs_le j) ∧ zB (Fin.castLE hs_le j) < 1 :=
    fun j ↦ by
      simpa only [zB, heB_u j, valV] using hu_open j
  have hrename_eval : ∀ Q : MvPolynomial S_var ℝ,
      evalParamRexpPoly hs_le (MvPolynomial.rename ρ Q)
        (fun p ↦ rexpCarrierHom embK (paramK p)) zB = ev Q := fun Q ↦ by
    rw [evalParamRexpPoly_def, MvPolynomial.eval_map, MvPolynomial.eval₂_rename]
    change MvPolynomial.eval₂ (rexpRealHom (ExpToRexp N)) _ Q =
      MvPolynomial.eval₂ (rexpRealHom (ExpToRexp N)) envFull Q
    refine congrArg (fun g ↦ MvPolynomial.eval₂ (rexpRealHom (ExpToRexp N)) g Q)
      (funext fun s ↦ ?_)
    rcases s with p0 | (v | j)
    · simp only [Function.comp_apply, ρ, Equiv.coe_fn_mk, Sum.elim_inl, hparamK, paramK_rc,
        Equiv.apply_symm_apply, envFull]
    · by_cases hv : v ∈ B
      · simp [ρ, hv, zB, envFull]
      · simp [ρ, hv, hparamK, paramK_rc, envFull]
    · simp [ρ, zB, heB_u j, valV, envFull]
  have hzero_fin : ∀ i : Fin n_tot,
      evalParamRexpPoly hs_le (P_fin i) (fun p ↦ rexpCarrierHom embK (paramK p)) zB = 0 :=
    fun i ↦ by rw [hrename_eval]; exact hF_zero (eE i)
  have hjac_fin : evalParamRexpPoly hs_le (rexpPolyJac hs_le P_fin).det
      (fun p ↦ rexpCarrierHom embK (paramK p)) zB ≠ 0 := by
    let M_sub : Matrix (Fin n_tot) (Fin n_tot) RC := Matrix.of fun i c ↦ M_big (eE i) (eB c).val
    have hdet_eq : evalParamRexpPoly hs_le (rexpPolyJac hs_le P_fin).det
        (fun p ↦ rexpCarrierHom embK (paramK p)) zB = M_sub.det := by
      rw [evalParamRexpPoly_def, RingHom.map_det, RingHom.map_det]
      congr 1; funext i c
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M_sub, Matrix.of_apply,
        ← evalParamRexpPoly_def, rexpPolyJac_apply, P_fin]
      have hρ_c : ρ (Sum.inr (Sum.inl (eB c).val)) = Sum.inr (Sum.inl c) := by
        simp [ρ, (eB c).property]
      rw [← hρ_c, MvPolynomial.pderiv_rename ρ.injective]
      have hsec :
          (if hc : c.val < d then
            MvPolynomial.X (Sum.inr (Sum.inr ⟨c.val, hc⟩)) *
              MvPolynomial.pderiv (Sum.inr (Sum.inr ⟨c.val, hc⟩))
                (MvPolynomial.rename ρ (F_sys (eE i)))
          else 0) =
          MvPolynomial.rename ρ
            (match (eB c).val with
            | Sum.inl j => MvPolynomial.X (vRU j) * MvPolynomial.pderiv (vRU j) (F_sys (eE i))
            | Sum.inr _ => 0) := by
        split_ifs with hc
        · have hc_eq : c = Fin.castLE hs_le ⟨c.val, hc⟩ := Fin.ext rfl
          have heBc : (eB c).val = Sum.inl ⟨c.val, hc⟩ := by
            simpa only [← hc_eq] using heB_u ⟨c.val, hc⟩
          rw [heBc]
          have hρ_ru : ρ (vRU ⟨c.val, hc⟩) = Sum.inr (Sum.inr ⟨c.val, hc⟩) := rfl
          rw [← hρ_ru, MvPolynomial.pderiv_rename ρ.injective,
            map_mul, MvPolynomial.rename_X]
        · have hnot : ∀ j : Fin d, (eB c).val ≠ Sum.inl j := fun j hj ↦ by
            have h1 : (eB c).val = (eB (Fin.castLE hs_le j)).val := by rw [hj, heB_u j]
            have h2 : c = Fin.castLE hs_le j := eB.injective (Subtype.ext h1)
            exact hc (h2 ▸ j.isLt)
          cases hv : (eB c).val with
          | inl j => exact (hnot j hv).elim
          | inr _ => simp
      rw [hsec, ← map_add, hrename_eval]
      rfl
    rw [hdet_eq]
    apply det_ne_zero_of_linearIndependent_cols
    rw [Fintype.linearIndependent_iff]
    intro g hg c₀
    have hg' : ∑ b : B, g (eB.symm b) • (fun row : E ↦ M_big row b.val) = 0 := by
      funext row
      have h1 := congrFun hg (eE.symm row)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        M_sub, Matrix.of_apply, Equiv.apply_symm_apply] at h1 ⊢
      rw [← h1]
      exact Fintype.sum_equiv eB.symm _ _ fun b ↦ by simp
    have h0 := Fintype.linearIndependent_iff.mp hB_ind (fun b ↦ g (eB.symm b)) hg' (eB c₀)
    simpa only [Equiv.symm_apply_apply] using h0
  obtain ⟨zK, hzK⟩ := exists_mem_range_of_nonsingular_rexpPoly_system embK hs_le P_fin paramK zB
    hopen_zB hzero_fin hjac_fin
  have hall_V : ∀ v : V, valV v ∈ rexpDcl A := fun v ↦ by
    by_cases hv : v ∈ B
    · rw [← range_rexpCarrierHom_rexpDclSubEmb A]
      refine ⟨zK (eB.symm ⟨v, hv⟩), ?_⟩
      have h1 := congrFun hzK (eB.symm ⟨v, hv⟩)
      simpa only [zB, Equiv.apply_symm_apply] using h1
    · exact subset_rexpDcl A (Or.inr (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem valV (Finset.mem_compl.mpr hv))))
  refine ⟨T, hT_card, fun l ↦ hall_V (Sum.inr (Sum.inr (Sum.inl l))), fun l ↦ ?_⟩
  cases hσ : σ.symm l with
  | inl i =>
    have hl : l = σ (Sum.inl i) := (Equiv.symm_apply_eq σ).mp hσ
    simpa only [valV, b₁, ← hl] using hall_V (Sum.inr (Sum.inr (Sum.inr i)))
  | inr j =>
    have hl : l = σ (Sum.inr j) := (Equiv.symm_apply_eq σ).mp hσ
    simpa only [valV, b₂, ← hl] using hall_V (Sum.inr (Sum.inl j))

end Real
