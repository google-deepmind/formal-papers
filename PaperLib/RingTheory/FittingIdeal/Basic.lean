module

public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.FittingIdeal.Determinant
public import TauCeti.RingTheory.FittingIdeal.Prod

import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# Span-Cardinality Vanishing, Prime Zero Loci, Graded Direct Products, and Annihilator Bounds

This module develops foundational vanishing criteria, Zariski fiber descriptions, graded
direct-product convolution identities, and annihilator multiplier bounds for submodule minor ideals
(`Submodule.minorsIdeal`) and module Fitting ideals (`TauCeti.fittingIdeal`) over arbitrary
commutative rings:

1. **Span-cardinality and ambient-rank vanishing, and prime zero-locus formula**:
   Whenever $N \le F$ lies in the span of a finite set $s \subseteq F$ with $|s| < p$, its ideal
   of $p \times p$ minors vanishes unconditionally
   (`Submodule.minorsIdeal_eq_bot_of_le_span_finset`), and in particular
   $N.\mathrm{minorsIdeal}(p) = \bot$ whenever $\mathrm{rank}_R(F) < p$ for a finite free module
   $F$ (`Submodule.minorsIdeal_eq_bot_of_finrank_lt`). Globally on $\mathrm{Spec}(R)$, the Zariski
   zero locus $\mathcal{V}(\mathrm{Fitt}_k(M))$ cuts out the primes $\mathfrak{p}$ at which the
   fiber $\kappa(\mathfrak{p}) \otimes_R M$ has dimension strictly greater than $k$
   (`TauCeti.zeroLocus_fittingIdeal`).
2. **Graded direct-product convolution and finite-family multiplicativity**:
   For arbitrary modules $F, G$ and submodules $K \le F$, $L \le G$, the minor ideals of
   $K \times L$ satisfy $(K \times L).\mathrm{minorsIdeal}(p) = \sup_{a + b = p}
   K.\mathrm{minorsIdeal}(a) \cdot L.\mathrm{minorsIdeal}(b)$ (`Submodule.minorsIdeal_prod`),
   yielding $\mathrm{Fitt}_k(M \times N) = \sup_{i + j = k} \mathrm{Fitt}_i(M) \cdot
   \mathrm{Fitt}_j(N)$ (`TauCeti.fittingIdeal_prod`), finite-direct-sum multiplicativity of
   $\mathrm{Fitt}_0$ (`TauCeti.fittingIdeal_directSum_zero`), and
   the concrete evaluation of $\mathrm{Fitt}_k((\mathbb{Z}/2\mathbb{Z}) \times
   (\mathbb{Z}/6\mathbb{Z}))$ (`TauCeti.fittingIdeal_int_quotient_two_prod_six`).
3. **Annihilator-power lower bounds for Fitting ideals**:
   Using `TauCeti.annihilator_pow_mul_fittingIdeal_add_le`, surjections from finite free modules
   and finite generating sets yield
   $\mathrm{Ann}_R(M)^{\mathrm{rank}_R(F) - k} \le \mathrm{Fitt}_k(M)$
   (`TauCeti.annihilator_pow_le_fittingIdeal_of_surjective`,
   `TauCeti.annihilator_pow_card_sub_le_fittingIdeal`).

## Main declarations

- `Submodule.minorsIdeal_eq_bot_of_le_span_finset`, `Submodule.minorsIdeal_span_finset_eq_bot`,
  `Submodule.minorsIdeal_eq_bot_of_finrank_lt`
- `TauCeti.fittingIdeal_quotient_succ`, `TauCeti.fittingIdeal_quotient_of_one_le`,
  `TauCeti.mem_zeroLocus_fittingIdeal_iff`, `TauCeti.zeroLocus_fittingIdeal`
- `Submodule.minorsIdeal_mul_le_iff`, `Submodule.minorsIdeal_prod`,
  `Submodule.minorsIdeal_prod_eq_iSup`, `TauCeti.fittingIdeal_prod`,
  `TauCeti.fittingIdeal_prod_eq_iSup`, `TauCeti.fittingIdeal_directSum_zero`,
  `TauCeti.fittingIdeal_int_quotient_two_prod_six`
- `TauCeti.annihilator_pow_le_fittingIdeal_of_surjective`,
  `TauCeti.annihilator_pow_card_sub_le_fittingIdeal`
-/

public section

noncomputable section

open Function LinearMap Module
open scoped DirectSum

/-! ### Span-cardinality and ambient-rank vanishing, and prime zero-locus formula -/

namespace Submodule

section Vanishing

variable {R F : Type*} [CommRing R] [AddCommGroup F] [Module R F]

/-- If a submodule $N \le F$ is contained in the $R$-span of a finite set $s \subseteq F$ with
$|s| < p$, then its ideal of $p \times p$ minors vanishes over every commutative ring $R$. -/
theorem minorsIdeal_eq_bot_of_le_span_finset {N : Submodule R F} {s : Finset F}
    (hN : N ≤ Submodule.span R (s : Set F)) {p : ℕ} (hp : s.card < p) :
    N.minorsIdeal p = ⊥ := by
  classical
  refine le_bot_iff.1 (minorsIdeal_le_iff.2 fun f v hv ↦ ?_)
  rw [Ideal.mem_bot]
  let ω : F [⋀^Fin p]→ₗ[R] R := Matrix.detRowAlternating.compLinearMap (LinearMap.pi f)
  let c : Fin s.card → F := Subtype.val ∘ s.equivFin.symm
  have hrange : Set.range c = (s : Set F) := by
    rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe]
  have hzero : ω v = 0 :=
    ω.map_eq_zero_of_mem_span (t := Finset.univ) c (by simpa using hp) fun i _ ↦ by
      rw [hrange]
      exact hN (hv i)
  simpa only [ω, AlternatingMap.compLinearMap_apply, Matrix.detRowAlternating_pi_apply] using hzero

/-- The ideal of $p \times p$ minors of the submodule spanned by a finite set $s \subseteq F$
vanishes whenever $|s| < p$. -/
theorem minorsIdeal_span_finset_eq_bot (s : Finset F) {p : ℕ} (hp : s.card < p) :
    (Submodule.span R (s : Set F)).minorsIdeal p = ⊥ :=
  minorsIdeal_eq_bot_of_le_span_finset le_rfl hp

/-- For any submodule $N$ of a finite free $R$-module $F$, the ideal of $p \times p$ minors of $N$
vanishes whenever $\mathrm{rank}_R(F) < p$. -/
theorem minorsIdeal_eq_bot_of_finrank_lt [Module.Free R F] [Module.Finite R F]
    (N : Submodule R F) {p : ℕ} (hp : Module.finrank R F < p) :
    N.minorsIdeal p = ⊥ := by
  nontriviality R
  classical
  let b := Module.finBasis R F
  let s : Finset F := Finset.univ.image b
  have hN : N ≤ Submodule.span R (s : Set F) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, b.span_eq]
    exact le_top
  exact minorsIdeal_eq_bot_of_le_span_finset hN (Finset.card_image_le.trans_lt (by simpa using hp))

end Vanishing

end Submodule

namespace TauCeti

section ZeroLocusAndQuotient

variable {R : Type*} [CommRing R]

/-- For any ideal $I \le R$ and $k \in \mathbb{N}$, the $(k + 1)$-th Fitting ideal of the cyclic
quotient $R / I$ is the unit ideal. -/
@[simp]
theorem fittingIdeal_quotient_succ (I : Ideal R) (k : ℕ) :
    TauCeti.fittingIdeal R (R ⧸ I) (k + 1) = ⊤ := by
  nontriviality R
  refine TauCeti.fittingIdeal_eq_top_of_surjective (Submodule.mkQ_surjective I) ?_
  rw [Module.finrank_self]
  exact Nat.le_add_left 1 k

/-- For any ideal $I \le R$ and $k \ge 1$, the $k$-th Fitting ideal of $R / I$ is $\top$. -/
theorem fittingIdeal_quotient_of_one_le (I : Ideal R) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.fittingIdeal R (R ⧸ I) k = ⊤ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact fittingIdeal_quotient_succ I d

variable {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- A prime $\mathfrak{p} \in \mathrm{Spec}(R)$ belongs to the Zariski zero locus
$\mathcal{V}(\mathrm{Fitt}_k(M))$ if and only if the fiber $\kappa(\mathfrak{p}) \otimes_R M$ has
dimension strictly greater than $k$ over $\kappa(\mathfrak{p})$. -/
theorem mem_zeroLocus_fittingIdeal_iff {k : ℕ} {p : PrimeSpectrum R} :
    p ∈ PrimeSpectrum.zeroLocus (TauCeti.fittingIdeal R M k : Set R) ↔
      k < Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M) := by
  rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, TauCeti.fittingIdeal_le_iff_lt_finrank]

/-- For a finitely generated $R$-module $M$ and $k \in \mathbb{N}$, the Zariski zero locus of the
$k$-th Fitting ideal $\mathrm{Fitt}_k(M)$ in $\mathrm{Spec}(R)$ is the set of primes $\mathfrak{p}$
at which $\dim_{\kappa(\mathfrak{p})}(\kappa(\mathfrak{p}) \otimes_R M) > k$. -/
@[simp]
theorem zeroLocus_fittingIdeal (k : ℕ) :
    PrimeSpectrum.zeroLocus (TauCeti.fittingIdeal R M k : Set R) =
      {p : PrimeSpectrum R |
        k < Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber M)} := by
  ext p
  exact mem_zeroLocus_fittingIdeal_iff

end ZeroLocusAndQuotient

end TauCeti

/-! ### Graded direct-product convolution of minor ideals and Fitting ideals -/

namespace Submodule

section ProdMinors

variable {R F G : Type*} [CommRing R] [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]

/-- For submodules $K \le F$ and $L \le G$ over a commutative ring $R$, the product ideal
$K.\mathrm{minorsIdeal}(a) \cdot L.\mathrm{minorsIdeal}(b)$ is contained in an ideal $I \le R$ if
and only if every product of an $a \times a$ minor of $K$ with a $b \times b$ minor of $L$ lies in
$I$. -/
theorem minorsIdeal_mul_le_iff {K : Submodule R F} {L : Submodule R G}
    {a b : ℕ} {I : Ideal R} :
    K.minorsIdeal a * L.minorsIdeal b ≤ I ↔
      ∀ (f : Fin a → Dual R F) (v : Fin a → F), (∀ i, v i ∈ K) →
        ∀ (g : Fin b → Dual R G) (w : Fin b → G), (∀ j, w j ∈ L) →
          (Matrix.of fun i j ↦ f j (v i)).det *
            (Matrix.of fun i j ↦ g j (w i)).det ∈ I := by
  refine ⟨fun h f v hv g w hw ↦ h (Ideal.mul_mem_mul (det_mem_minorsIdeal f hv)
    (det_mem_minorsIdeal g hw)), fun h ↦ Submodule.mul_le.2 fun x hx ↦ ?_⟩
  have hx' : ∀ (g : Fin b → Dual R G) (w : Fin b → G), (∀ j, w j ∈ L) →
      x * (Matrix.of fun i j ↦ g j (w i)).det ∈ I := fun g w hw ↦ by
    have hle : K.minorsIdeal a ≤
        Submodule.comap (LinearMap.mulRight R (Matrix.of fun i j ↦ g j (w i)).det) I :=
      minorsIdeal_le_iff.2 fun f v hv ↦ h f v hv g w hw
    exact hle hx
  have hL : L.minorsIdeal b ≤ Submodule.comap (LinearMap.mulLeft R x) I :=
    minorsIdeal_le_iff.2 fun g w hw ↦ hx' g w hw
  exact fun y hy ↦ hL hy

private lemma det_pure_blocks_mem_sup_antidiagonal (K : Submodule R F) (L : Submodule R G)
    {p : ℕ} (φ : Fin p → Dual R (F × G)) (u : Fin p → F × G) (hu : ∀ i, u i ∈ K.prod L)
    (w : Fin p → F × G)
    (hw : ∀ i, w i = LinearMap.inl R F G (u i).1 ∨ w i = LinearMap.inr R F G (u i).2)
    (ψ : Fin p → Dual R (F × G))
    (hψ : ∀ j, ψ j = (φ j ∘ₗ LinearMap.inl R F G) ∘ₗ LinearMap.fst R F G ∨
      ψ j = (φ j ∘ₗ LinearMap.inr R F G) ∘ₗ LinearMap.snd R F G) :
    (Matrix.of fun i j ↦ ψ j (w i)).det ∈
      (Finset.antidiagonal p).sup
        (fun ab : ℕ × ℕ ↦ (K.minorsIdeal ab.1 * L.minorsIdeal ab.2 : Ideal R)) := by
  classical
  let fsup : ℕ × ℕ → Ideal R := fun ab ↦ K.minorsIdeal ab.1 * L.minorsIdeal ab.2
  set J : Ideal R := (Finset.antidiagonal p).sup fsup
  let P_row : Fin p → Prop := fun i ↦ w i = LinearMap.inl R F G (u i).1
  let P_col : Fin p → Prop := fun j ↦
    ψ j = (φ j ∘ₗ LinearMap.inl R F G) ∘ₗ LinearMap.fst R F G
  let M : Matrix (Fin p) (Fin p) R := Matrix.of fun i j ↦ ψ j (w i)
  have hzero₁ : ∀ i j, P_row i → ¬ P_col j → M i j = 0 := fun i j hi hj ↦ by
    have hwi : w i = LinearMap.inl R F G (u i).1 := hi
    have hψj : ψ j = (φ j ∘ₗ LinearMap.inr R F G) ∘ₗ LinearMap.snd R F G :=
      (hψ j).resolve_left hj
    simp [M, hwi, hψj, Prod.mk_zero_zero]
  have hzero₂ : ∀ i j, ¬ P_row i → P_col j → M i j = 0 := fun i j hi hj ↦ by
    have hwi : w i = LinearMap.inr R F G (u i).2 := (hw i).resolve_left hi
    have hψj : ψ j = (φ j ∘ₗ LinearMap.inl R F G) ∘ₗ LinearMap.fst R F G := hj
    simp [M, hwi, hψj, Prod.mk_zero_zero]
  set a := (Finset.univ.filter P_row).card
  set c := (Finset.univ.filter P_col).card
  by_cases hac : a = c
  · set b := (Finset.univ.filter (fun i ↦ ¬ P_row i)).card
    have hab : a + b = p := by
      simpa [a, b] using Finset.card_filter_add_card_filter_not P_row (s := Finset.univ)
    have hcb : (Finset.univ.filter (fun j ↦ ¬ P_col j)).card = b := by
      have hcp : c + (Finset.univ.filter (fun j ↦ ¬ P_col j)).card = p := by
        simpa [c] using Finset.card_filter_add_card_filter_not P_col (s := Finset.univ)
      omega
    let er₁ : Fin a ≃ {i : Fin p // P_row i} :=
      (Fintype.equivOfCardEq (by simp [Fintype.card_subtype, a])).symm
    let er₂ : Fin b ≃ {i : Fin p // ¬ P_row i} :=
      (Fintype.equivOfCardEq (by simp [Fintype.card_subtype, b])).symm
    let ec₁ : Fin a ≃ {j : Fin p // P_col j} :=
      (Fintype.equivOfCardEq (by simp [Fintype.card_subtype, c, hac])).symm
    let ec₂ : Fin b ≃ {j : Fin p // ¬ P_col j} :=
      (Fintype.equivOfCardEq (by simp [Fintype.card_subtype, hcb])).symm
    let e_row : Fin a ⊕ Fin b ≃ Fin p := (er₁.sumCongr er₂).trans (Equiv.sumCompl P_row)
    let e_col : Fin a ⊕ Fin b ≃ Fin p := (ec₁.sumCongr ec₂).trans (Equiv.sumCompl P_col)
    let σ : Equiv.Perm (Fin p) := e_col.symm.trans e_row
    have hsub : M.submatrix e_row e_col = (M.submatrix σ _root_.id).submatrix e_col e_col := by
      ext x y
      simp [σ]
    have hdet_sub : (M.submatrix e_row e_col).det =
        ((Equiv.Perm.sign σ : ℤ) : R) * M.det := by
      rw [hsub, Matrix.det_submatrix_equiv_self e_col, Matrix.det_permute]
    have hMdet : M.det = ((Equiv.Perm.sign σ : ℤ) : R) * (M.submatrix e_row e_col).det := by
      rw [hdet_sub, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, Int.cast_one, one_mul]
    let A : Matrix (Fin a) (Fin a) R := Matrix.of fun i j ↦
      (φ (ec₁ j).val ∘ₗ LinearMap.inl R F G) (u (er₁ i).val).1
    let B : Matrix (Fin b) (Fin b) R := Matrix.of fun i j ↦
      (φ (ec₂ j).val ∘ₗ LinearMap.inr R F G) (u (er₂ i).val).2
    have hblocks : M.submatrix e_row e_col = Matrix.fromBlocks A 0 0 B := by
      ext (i | i) (j | j)
      · have hwi : w (er₁ i).val = LinearMap.inl R F G (u (er₁ i).val).1 := (er₁ i).property
        have hψj : ψ (ec₁ j).val =
            (φ (ec₁ j).val ∘ₗ LinearMap.inl R F G) ∘ₗ LinearMap.fst R F G := (ec₁ j).property
        simp [e_row, e_col, M, A, hwi, hψj]
      · exact hzero₁ (er₁ i).val (ec₂ j).val (er₁ i).property (ec₂ j).property
      · exact hzero₂ (er₂ i).val (ec₁ j).val (er₂ i).property (ec₁ j).property
      · have hwi : w (er₂ i).val = LinearMap.inr R F G (u (er₂ i).val).2 :=
          (hw (er₂ i).val).resolve_left (er₂ i).property
        have hψj : ψ (ec₂ j).val =
            (φ (ec₂ j).val ∘ₗ LinearMap.inr R F G) ∘ₗ LinearMap.snd R F G :=
          (hψ (ec₂ j).val).resolve_left (ec₂ j).property
        simp [e_row, e_col, M, B, hwi, hψj]
    have hAdet : A.det ∈ K.minorsIdeal a :=
      det_mem_minorsIdeal (fun j ↦ φ (ec₁ j).val ∘ₗ LinearMap.inl R F G)
        fun i ↦ (mem_prod.1 (hu (er₁ i).val)).1
    have hBdet : B.det ∈ L.minorsIdeal b :=
      det_mem_minorsIdeal (fun j ↦ φ (ec₂ j).val ∘ₗ LinearMap.inr R F G)
        fun i ↦ (mem_prod.1 (hu (er₂ i).val)).2
    have hab_le : fsup (a, b) ≤ J :=
      Finset.le_sup (f := fsup) (b := (a, b)) (Finset.mem_antidiagonal.2 hab)
    have hab_mem : A.det * B.det ∈ J := hab_le (Ideal.mul_mem_mul hAdet hBdet)
    change M.det ∈ J
    rw [hMdet, hblocks, Matrix.det_fromBlocks_zero₂₁]
    exact J.mul_mem_left _ hab_mem
  · change M.det ∈ J
    have hdet0 : M.det = 0 := by
      rw [Matrix.det_apply]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      have hex : ∃ j : Fin p, ¬ (P_row (σ j) ↔ P_col j) := by
        by_contra! hiff
        have hmap : Finset.univ.filter P_col =
            (Finset.univ.filter P_row).map σ.symm.toEmbedding := by
          ext j
          simp [hiff j]
        exact hac (by rw [show c = (Finset.univ.filter P_col).card from rfl, hmap,
          Finset.card_map])
      obtain ⟨j, hj⟩ := hex
      have hMj0 : M (σ j) j = 0 := by
        by_cases hr : P_row (σ j)
        · exact hzero₁ (σ j) j hr fun hc ↦ hj (iff_of_true hr hc)
        · exact hzero₂ (σ j) j hr (by_contra fun hc ↦ hj (iff_of_false hr hc))
      have hprod : (∏ i, M (σ i) i) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hMj0
      rw [hprod, smul_zero]
    rw [hdet0]
    exact J.zero_mem

/-- **Graded direct-product convolution of minor ideals**: for arbitrary modules $F, G$ over a
commutative ring $R$ and submodules $K \le F$, $L \le G$, the ideal of $p \times p$ minors of
$K \times L$ equals $\sup_{a + b = p} K.\mathrm{minorsIdeal}(a) \cdot L.\mathrm{minorsIdeal}(b)$.
No freeness or finiteness assumption on $F$ or $G$ is required. -/
theorem minorsIdeal_prod (K : Submodule R F) (L : Submodule R G) (p : ℕ) :
    (K.prod L).minorsIdeal p =
      (Finset.antidiagonal p).sup fun ab ↦ K.minorsIdeal ab.1 * L.minorsIdeal ab.2 := by
  classical
  refine le_antisymm (minorsIdeal_le_iff.2 fun φ u hu ↦ ?_) (Finset.sup_le fun ab hab ↦ ?_)
  · let s_row : Fin p → Set (F × G) := fun i ↦
      {LinearMap.inl R F G (u i).1, LinearMap.inr R F G (u i).2}
    have hs_row (i : Fin p) : u i ∈ Submodule.span R (s_row i) := by
      rw [← Prod.fst_add_snd (u i)]
      exact add_mem (subset_span (by simp [s_row])) (subset_span (by simp [s_row]))
    let μ_row : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ F × G) R :=
      (Matrix.detRowAlternating.compLinearMap (LinearMap.pi φ)).toMultilinearMap
    rw [← Matrix.detRowAlternating_compLinearMap_pi_apply]
    refine Submodule.span_le.2 ?_ (μ_row.map_mem_span_image_pi s_row hs_row)
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, show μ_row w = (Matrix.of fun i j ↦ φ j (w i)).det from
      Matrix.detRowAlternating_compLinearMap_pi_apply φ w]
    have hw' (i : Fin p) :
        w i = LinearMap.inl R F G (u i).1 ∨ w i = LinearMap.inr R F G (u i).2 := hw i trivial
    let s_col : Fin p → Set (Dual R (F × G)) := fun j ↦
      {(φ j ∘ₗ LinearMap.inl R F G) ∘ₗ LinearMap.fst R F G,
       (φ j ∘ₗ LinearMap.inr R F G) ∘ₗ LinearMap.snd R F G}
    have hs_col (j : Fin p) : φ j ∈ Submodule.span R (s_col j) := by
      have hφj : φ j = (φ j ∘ₗ LinearMap.inl R F G) ∘ₗ LinearMap.fst R F G +
          (φ j ∘ₗ LinearMap.inr R F G) ∘ₗ LinearMap.snd R F G := by
        ext <;> simp [Prod.mk_zero_zero]
      rw [hφj]
      exact add_mem (subset_span (by simp [s_col])) (subset_span (by simp [s_col]))
    let ev : Fin p → Dual R (Dual R (F × G)) := fun i ↦ Dual.eval R (F × G) (w i)
    let μ_col : MultilinearMap (RingHom.id R) (fun _ : Fin p ↦ Dual R (F × G)) R :=
      (Matrix.detRowAlternating.compLinearMap (LinearMap.pi ev)).toMultilinearMap
    have hμ_col (ψ : Fin p → Dual R (F × G)) :
        μ_col ψ = (Matrix.of fun i j ↦ ψ j (w i)).det := by
      simp only [μ_col, ev, Matrix.detRowAlternating_compLinearMap_pi_apply, Dual.eval_apply]
      rw [← Matrix.det_transpose]
      rfl
    rw [← hμ_col φ]
    refine Submodule.span_le.2 ?_ (μ_col.map_mem_span_image_pi s_col hs_col)
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [SetLike.mem_coe, hμ_col]
    exact det_pure_blocks_mem_sup_antidiagonal K L φ u hu w hw' ψ fun j ↦ hψ j trivial
  · rw [Finset.mem_antidiagonal] at hab
    refine minorsIdeal_mul_le_iff.2 fun f v hv g w hw ↦ ?_
    let e : Fin ab.1 ⊕ Fin ab.2 ≃ Fin p := finSumFinEquiv.trans (finCongr hab)
    let Φ : Fin p → Dual R (F × G) := fun j ↦
      Sum.elim (fun j₁ ↦ f j₁ ∘ₗ LinearMap.fst R F G)
        (fun j₂ ↦ g j₂ ∘ₗ LinearMap.snd R F G) (e.symm j)
    let u : Fin p → F × G := fun i ↦
      Sum.elim (fun i₁ ↦ LinearMap.inl R F G (v i₁))
        (fun i₂ ↦ LinearMap.inr R F G (w i₂)) (e.symm i)
    have hu : ∀ i, u i ∈ K.prod L := fun i ↦ by
      dsimp only [u]
      rcases e.symm i with i₁ | i₂
      · simp [hv i₁]
      · simp [hw i₂]
    have hmem := det_mem_minorsIdeal Φ hu
    have hblocks :
        ((Matrix.of fun i j ↦ Φ j (u i)).submatrix e e) =
          Matrix.fromBlocks (Matrix.of fun i j ↦ f j (v i)) 0 0
            (Matrix.of fun i j ↦ g j (w i)) := by
      ext x y
      rw [Matrix.submatrix_apply, Matrix.of_apply]
      dsimp only [Φ, u]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases x with i | i <;> rcases y with j | j <;> simp
    have hdet :
        (Matrix.of fun i j ↦ Φ j (u i)).det =
          (Matrix.of fun i j ↦ f j (v i)).det * (Matrix.of fun i j ↦ g j (w i)).det := by
      rw [← Matrix.det_submatrix_equiv_self e, hblocks, Matrix.det_fromBlocks_zero₂₁]
    rwa [hdet] at hmem

/-- Indexed supremum form of `Submodule.minorsIdeal_prod` over `Fin (p + 1)`. -/
theorem minorsIdeal_prod_eq_iSup (K : Submodule R F) (L : Submodule R G) (p : ℕ) :
    (K.prod L).minorsIdeal p = ⨆ i : Fin (p + 1), K.minorsIdeal i * L.minorsIdeal (p - i) := by
  rw [minorsIdeal_prod]
  let fsup : ℕ × ℕ → Ideal R := fun ab ↦ K.minorsIdeal ab.1 * L.minorsIdeal ab.2
  let fi : Fin (p + 1) → Ideal R := fun j ↦ K.minorsIdeal j * L.minorsIdeal (p - j)
  change (Finset.antidiagonal p).sup fsup = ⨆ j, fi j
  refine le_antisymm (Finset.sup_le fun ab hab ↦ ?_) (iSup_le fun i ↦ ?_)
  · rw [Finset.mem_antidiagonal] at hab
    have hi : ab.1 < p + 1 := by omega
    have hb : ab.2 = p - ab.1 := by omega
    change K.minorsIdeal ab.1 * L.minorsIdeal ab.2 ≤ ⨆ j, fi j
    rw [hb]
    exact le_iSup fi ⟨ab.1, hi⟩
  · have hmem : ((i : ℕ), p - (i : ℕ)) ∈ Finset.antidiagonal p := by
      rw [Finset.mem_antidiagonal]
      omega
    exact Finset.le_sup (f := fsup) (b := ((i : ℕ), p - (i : ℕ))) hmem

end ProdMinors

end Submodule

namespace TauCeti

section ProdFitting

variable {R : Type*} [CommRing R]

/-- **Graded direct-product convolution of Fitting ideals**: for finitely generated $R$-modules
$M$ and $N$ and every $k \in \mathbb{N}$,
$\mathrm{Fitt}_k(M \times N) = \sup_{i + j = k} \mathrm{Fitt}_i(M) \cdot \mathrm{Fitt}_j(N)$. -/
theorem fittingIdeal_prod {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] (k : ℕ) :
    TauCeti.fittingIdeal R (M × N) k =
      (Finset.antidiagonal k).sup fun ij ↦
        TauCeti.fittingIdeal R M ij.1 * TauCeti.fittingIdeal R N ij.2 := by
  nontriviality R
  obtain ⟨m, φ, hφ⟩ := Module.Finite.exists_fin' R M
  obtain ⟨n, ψ, hψ⟩ := Module.Finite.exists_fin' R N
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker (φ := φ.prodMap ψ) (hφ.prodMap hψ),
    LinearMap.ker_prodMap, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
    Submodule.minorsIdeal_prod]
  let fL : ℕ × ℕ → Ideal R := fun ab ↦ (ker φ).minorsIdeal ab.1 * (ker ψ).minorsIdeal ab.2
  let fR : ℕ × ℕ → Ideal R :=
    fun ij ↦ TauCeti.fittingIdeal R M ij.1 * TauCeti.fittingIdeal R N ij.2
  change (Finset.antidiagonal (m + n - k)).sup fL = (Finset.antidiagonal k).sup fR
  refine le_antisymm (Finset.sup_le fun ab hab ↦ ?_) (Finset.sup_le fun ij hij ↦ ?_)
  · rw [Finset.mem_antidiagonal] at hab
    change (ker φ).minorsIdeal ab.1 * (ker ψ).minorsIdeal ab.2 ≤ (Finset.antidiagonal k).sup fR
    by_cases ha : m < ab.1
    · rw [(ker φ).minorsIdeal_eq_bot_of_finrank_lt (by simpa using ha), Submodule.bot_mul]
      exact bot_le
    · by_cases hb : n < ab.2
      · rw [(ker ψ).minorsIdeal_eq_bot_of_finrank_lt (by simpa using hb), Submodule.mul_bot]
        exact bot_le
      · push Not at ha hb
        rcases le_or_gt (m + n) k with hmnk | hkmn
        · have hmem : (m, k - m) ∈ Finset.antidiagonal k := by
            rw [Finset.mem_antidiagonal]
            omega
          have htop_fR : fR (m, k - m) = ⊤ := by
            change TauCeti.fittingIdeal R M m * TauCeti.fittingIdeal R N (k - m) = ⊤
            rw [TauCeti.fittingIdeal_eq_top_of_surjective hφ (by simp),
              TauCeti.fittingIdeal_eq_top_of_surjective hψ
                (by rw [Module.finrank_fin_fun]; omega), Ideal.top_mul]
          have hsup_top : (⊤ : Ideal R) ≤ (Finset.antidiagonal k).sup fR := by
            rw [← htop_fR]
            exact Finset.le_sup (f := fR) (b := (m, k - m)) hmem
          exact le_top.trans hsup_top
        · have hmem : (m - ab.1, n - ab.2) ∈ Finset.antidiagonal k := by
            rw [Finset.mem_antidiagonal]
            omega
          have hM : TauCeti.fittingIdeal R M (m - ab.1) = (ker φ).minorsIdeal ab.1 := by
            rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hφ, Module.finrank_fin_fun]
            congr 1
            omega
          have hN : TauCeti.fittingIdeal R N (n - ab.2) = (ker ψ).minorsIdeal ab.2 := by
            rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hψ, Module.finrank_fin_fun]
            congr 1
            omega
          change (ker φ).minorsIdeal ab.1 * (ker ψ).minorsIdeal ab.2 ≤ _
          rw [← hM, ← hN]
          exact Finset.le_sup (f := fR) (b := (m - ab.1, n - ab.2)) hmem
  · rw [Finset.mem_antidiagonal] at hij
    change TauCeti.fittingIdeal R M ij.1 * TauCeti.fittingIdeal R N ij.2 ≤
      (Finset.antidiagonal (m + n - k)).sup fL
    rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hφ, TauCeti.fittingIdeal_eq_minorsIdeal_ker hψ,
      Module.finrank_fin_fun, Module.finrank_fin_fun]
    set p := m + n - k
    set a := min p (m - ij.1)
    set b := p - a
    have hab : (a, b) ∈ Finset.antidiagonal p := by
      rw [Finset.mem_antidiagonal]
      omega
    have ha : a ≤ m - ij.1 := min_le_right _ _
    have hb : b ≤ n - ij.2 := by omega
    have hmul : (ker φ).minorsIdeal (m - ij.1) * (ker ψ).minorsIdeal (n - ij.2) ≤ fL (a, b) :=
      Ideal.mul_mono ((ker φ).minorsIdeal_antitone ha) ((ker ψ).minorsIdeal_antitone hb)
    exact hmul.trans (Finset.le_sup (f := fL) (b := (a, b)) hab)

/-- Indexed supremum form of `TauCeti.fittingIdeal_prod` over `Fin (k + 1)`. -/
theorem fittingIdeal_prod_eq_iSup {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] (k : ℕ) :
    TauCeti.fittingIdeal R (M × N) k =
      ⨆ i : Fin (k + 1), TauCeti.fittingIdeal R M i * TauCeti.fittingIdeal R N (k - i) := by
  rw [fittingIdeal_prod]
  let fsup : ℕ × ℕ → Ideal R :=
    fun ij ↦ TauCeti.fittingIdeal R M ij.1 * TauCeti.fittingIdeal R N ij.2
  let fi : Fin (k + 1) → Ideal R :=
    fun a ↦ TauCeti.fittingIdeal R M a * TauCeti.fittingIdeal R N (k - a)
  change (Finset.antidiagonal k).sup fsup = ⨆ a, fi a
  refine le_antisymm (Finset.sup_le fun ij hij ↦ ?_) (iSup_le fun i ↦ ?_)
  · rw [Finset.mem_antidiagonal] at hij
    have hi : ij.1 < k + 1 := by omega
    have hj : ij.2 = k - ij.1 := by omega
    change TauCeti.fittingIdeal R M ij.1 * TauCeti.fittingIdeal R N ij.2 ≤ ⨆ a, fi a
    rw [hj]
    exact le_iSup fi ⟨ij.1, hi⟩
  · have hmem : ((i : ℕ), k - (i : ℕ)) ∈ Finset.antidiagonal k := by
      rw [Finset.mem_antidiagonal]
      omega
    exact Finset.le_sup (f := fsup) (b := ((i : ℕ), k - (i : ℕ))) hmem

/-- The zeroth Fitting ideal of a finite direct sum $\bigoplus_{i \in \iota} M_i$ of finitely
generated $R$-modules equals $\prod_{i \in \iota} \mathrm{Fitt}_0(M_i)$. -/
@[simp]
theorem fittingIdeal_directSum_zero {ι : Type*} [Fintype ι] (M : ι → Type*)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Finite R (M i)] :
    TauCeti.fittingIdeal R (⨁ i, M i) 0 = ∏ i, TauCeti.fittingIdeal R (M i) 0 := by
  classical
  rw [TauCeti.fittingIdeal_congr (DirectSum.linearEquivFunOnFintype R ι M) 0, fittingIdeal_pi_zero]

end ProdFitting

/-- Explicit Fitting ideals of $(\mathbb{Z} / 2\mathbb{Z}) \times (\mathbb{Z} / 6\mathbb{Z})$ over
$\mathbb{Z}$: $\mathrm{Fitt}_0 = (12)$, $\mathrm{Fitt}_1 = (2)$, and $\mathrm{Fitt}_2 = \top$. -/
theorem fittingIdeal_int_quotient_two_prod_six :
    TauCeti.fittingIdeal ℤ
        ((ℤ ⧸ Ideal.span {(2 : ℤ)}) × (ℤ ⧸ Ideal.span {(6 : ℤ)})) 0 =
      Ideal.span {(12 : ℤ)} ∧
    TauCeti.fittingIdeal ℤ
        ((ℤ ⧸ Ideal.span {(2 : ℤ)}) × (ℤ ⧸ Ideal.span {(6 : ℤ)})) 1 =
      Ideal.span {(2 : ℤ)} ∧
    TauCeti.fittingIdeal ℤ
        ((ℤ ⧸ Ideal.span {(2 : ℤ)}) × (ℤ ⧸ Ideal.span {(6 : ℤ)})) 2 = ⊤ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [TauCeti.fittingIdeal_prod_zero, TauCeti.fittingIdeal_quotient_zero,
      TauCeti.fittingIdeal_quotient_zero, Ideal.span_singleton_mul_span_singleton]
    norm_num
  · rw [fittingIdeal_prod]
    have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [hant, Finset.sup_insert, Finset.sup_singleton]
    simp only [TauCeti.fittingIdeal_quotient_zero, fittingIdeal_quotient_succ,
      Ideal.mul_top, Ideal.top_mul]
    exact sup_eq_left.2 (Ideal.span_singleton_le_span_singleton.2 ⟨3, by norm_num⟩)
  · rw [fittingIdeal_prod, eq_top_iff]
    let fsup : ℕ × ℕ → Ideal ℤ := fun ij ↦
      TauCeti.fittingIdeal ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) ij.1 *
        TauCeti.fittingIdeal ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)}) ij.2
    have h11 : ((1 : ℕ), (1 : ℕ)) ∈ Finset.antidiagonal 2 := by decide
    have htop : (⊤ : Ideal ℤ) ≤ fsup (1, 1) := by simp [fsup]
    exact htop.trans (Finset.le_sup (f := fsup) (b := (1, 1)) h11)

end TauCeti

/-! ### Annihilator-power lower bounds -/

namespace TauCeti

section AnnihilatorMultiplier

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- If $M$ admits an $R$-linear surjection from a finite free module $F$, then for every
$k \in \mathbb{N}$,
$\mathrm{Ann}_R(M)^{\mathrm{rank}_R(F) - k} \le \mathrm{Fitt}_k(M)$. -/
theorem annihilator_pow_le_fittingIdeal_of_surjective {F : Type*} [AddCommGroup F] [Module R F]
    [Module.Free R F] [Module.Finite R F] {φ : F →ₗ[R] M} (hφ : Function.Surjective φ) (k : ℕ) :
    Module.annihilator R M ^ (Module.finrank R F - k) ≤ TauCeti.fittingIdeal R M k := by
  set d := Module.finrank R F - k
  have htop : TauCeti.fittingIdeal R M (d + k) = ⊤ :=
    TauCeti.fittingIdeal_eq_top_of_surjective hφ (by omega)
  calc Module.annihilator R M ^ d
      = Module.annihilator R M ^ d * ⊤ := by rw [Ideal.mul_top]
    _ = Module.annihilator R M ^ d * TauCeti.fittingIdeal R M (d + k) := by rw [htop]
    _ ≤ TauCeti.fittingIdeal R M k := TauCeti.annihilator_pow_mul_fittingIdeal_add_le d k

/-- If a finite set $s \subseteq M$ spans $M$ over $R$, then for every $k \in \mathbb{N}$,
$\mathrm{Ann}_R(M)^{|s| - k} \le \mathrm{Fitt}_k(M)$. -/
theorem annihilator_pow_card_sub_le_fittingIdeal {s : Finset M}
    (hs : Submodule.span R (s : Set M) = ⊤) (k : ℕ) :
    Module.annihilator R M ^ (s.card - k) ≤ TauCeti.fittingIdeal R M k := by
  nontriviality R
  classical
  let e : (Fin s.card → R) ≃ₗ[R] (s →₀ R) :=
    (Finsupp.linearEquivFunOnFinite R R (Fin s.card)).symm.trans
      (Finsupp.lcongr s.equivFin.symm (.refl R R))
  have hcomb : Function.Surjective (Finsupp.linearCombination R ((↑) : s → M)) := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe_subtype,
      Finset.setOfPred_mem, hs]
  simpa [Module.finrank_fin_fun] using annihilator_pow_le_fittingIdeal_of_surjective
    (φ := Finsupp.linearCombination R ((↑) : s → M) ∘ₗ e.toLinearMap) (hcomb.comp e.surjective) k

end AnnihilatorMultiplier

end TauCeti

end
