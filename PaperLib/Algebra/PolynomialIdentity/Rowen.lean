module

public import PaperLib.Algebra.PolynomialIdentity.Kaplansky
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import TauCeti.Algebra.CentralSimple.Degree

import PaperLib.Algebra.PolynomialIdentity.JacobsonPrime
import PaperLib.Algebra.PolynomialIdentity.MinimalDegree
import PaperLib.Algebra.PolynomialIdentity.PartialLinearization
import PaperLib.RingTheory.OreLocalization.CentralSubmonoid
import PaperLib.RingTheory.OreLocalization.HeightOnePrime
import PaperLib.RingTheory.OreLocalization.NormalElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.Algebra.CentralSimple.Wedderburn

/-!
# Formanek's Central Polynomial on Central Simple Algebras and Rowen's Theorem

This module transfers Formanek's central polynomial from matrix algebras to arbitrary
finite-dimensional central simple algebras via Wedderburn's finite-field theorem and Zariski
density over infinite base fields, and proves Rowen's central ideal intersection theorem for prime
polynomial-identity (`PI`) rings without characteristic or base-field restrictions:

1. **Formanek's central polynomial on central simple algebras**: for any finite-dimensional
   central simple `Z`-algebra `S`, Formanek's degree-`n` polynomial vanishes identically when
   `TauCeti.Algebra.deg Z S < n` (`IsSimpleRing.formanekEval_eq_zero_of_lt`), takes values in
   `Subring.center S` when `TauCeti.Algebra.deg Z S = n` (`IsSimpleRing.formanekEval_mem_center`),
   and takes at least one nonzero value on `S` (`IsSimpleRing.exists_formanekEval_ne_zero`).
2. **Regularity of nonzero central elements in prime rings**: every nonzero central element of a
   prime ring is a two-sided non-zero-divisor
   (`IsPrimeRing.mem_nonZeroDivisors_of_mem_center_of_ne_zero`), making `Subring.center A` an
   integral domain (`IsPrimeRing.instIsDomainCenter`).
3. **Rowen's central ideal intersection theorem**: in every prime `PI`-ring `A` (both over an
   arbitrary field `K` and unconditionally over `ℤ`), every nonzero two-sided ideal `I ≠ ⊥`
   contains a nonzero central element `z ∈ Subring.center A`
   (`IsPrimeRing.exists_mem_center_ne_zero_mem_of_isPI_field`,
   `IsPrimeRing.exists_mem_center_ne_zero_mem_of_isPI`, `IsPrimeRing.inf_center_ne_bot_of_isPI`,
   `IsPrimeRing.inf_center_ne_bot_of_isPI_field`).

## Main declarations

- `IsSimpleRing.formanekEval_eq_zero_of_lt`, `IsSimpleRing.formanekEval_mem_center`,
  `IsSimpleRing.exists_formanekEval_ne_zero`.
- `IsPrimeRing.mem_nonZeroDivisors_of_mem_center_of_ne_zero`,
  `IsPrimeRing.instIsDomainCenter`.
- `IsPrimeRing.exists_mem_center_ne_zero_mem_of_isPI_field`,
  `IsPrimeRing.exists_mem_center_ne_zero_mem_of_isPI`,
  `IsPrimeRing.inf_center_ne_bot_of_isPI`,
  `IsPrimeRing.inf_center_ne_bot_of_isPI_field`.

## References

* Sanu Bera, Sugata Mandal, Soumendu Nandy, *Quantum Heisenberg Enveloping Algebra*,
  arXiv:2402.03793 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u

open scoped TensorProduct Polynomial nonZeroDivisors

/-! ### 1. Formanek's Central Polynomial on Central Simple Algebras -/

section FormanekCentralSimple

/-- On a finite-dimensional central simple `Z`-algebra `S` with `TauCeti.Algebra.deg Z S < n`,
Formanek's degree-`n` polynomial vanishes identically. -/
theorem IsSimpleRing.formanekEval_eq_zero_of_lt {Z S : Type*} [Field Z] [Ring S] [IsSimpleRing S]
    [Algebra Z S] [Algebra.IsCentral Z S] [FiniteDimensional Z S] {n : ℕ}
    (hlt : TauCeti.Algebra.deg Z S < n) (X : S) (Y : Fin n → S) :
    Algebra.formanekEval n X Y = 0 := by
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, TauCeti.Algebra.deg Z S = m := ⟨_, rfl⟩
  have hm_pos : 1 ≤ m := hm_eq ▸ TauCeti.Algebra.deg_pos Z S
  have : NeZero m := ⟨by omega⟩
  obtain ⟨eSplit⟩ :=
    IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed Z (AlgebraicClosure Z) S
  let eMat : AlgebraicClosure Z ⊗[Z] S ≃ₐ[AlgebraicClosure Z]
      Matrix (Fin m) (Fin m) (AlgebraicClosure Z) := hm_eq ▸ eSplit
  let ψ : S →+* Matrix (Fin m) (Fin m) (AlgebraicClosure Z) :=
    eMat.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  refine ψ.injective ?_
  rw [map_zero, ψ.map_formanekEval]
  exact Matrix.formanekEval_eq_zero_of_lt (hm_eq ▸ hlt) _ _

/-- On a finite-dimensional central simple `Z`-algebra `S` of degree
`n = TauCeti.Algebra.deg Z S`, Formanek's degree-`n` polynomial evaluates into
`Subring.center S`. -/
theorem IsSimpleRing.formanekEval_mem_center {Z S : Type*} [Field Z] [Ring S] [IsSimpleRing S]
    [Algebra Z S] [Algebra.IsCentral Z S] [FiniteDimensional Z S] {n : ℕ}
    (hn_eq : TauCeti.Algebra.deg Z S = n) (X : S) (Y : Fin n → S) :
    Algebra.formanekEval n X Y ∈ Subring.center S := by
  have hn_pos : 1 ≤ n := hn_eq ▸ TauCeti.Algebra.deg_pos Z S
  have : NeZero n := ⟨by omega⟩
  obtain ⟨eSplit⟩ :=
    IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed Z (AlgebraicClosure Z) S
  let eMat : AlgebraicClosure Z ⊗[Z] S ≃ₐ[AlgebraicClosure Z]
      Matrix (Fin n) (Fin n) (AlgebraicClosure Z) := hn_eq ▸ eSplit
  let ψ : S →+* Matrix (Fin n) (Fin n) (AlgebraicClosure Z) :=
    eMat.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom
  rw [Subring.mem_center_iff]
  intro s
  refine ψ.injective ?_
  rw [map_mul, map_mul, ψ.map_formanekEval]
  exact Subalgebra.mem_center_iff.mp (Matrix.formanekEval_mem_center (ψ X) (ψ ∘ Y)) (ψ s)

/-- On every finite-dimensional central simple `Z`-algebra `S` of degree
`n = TauCeti.Algebra.deg Z S`, Formanek's degree-`n` polynomial takes at least one nonzero
value. -/
theorem IsSimpleRing.exists_formanekEval_ne_zero (Z S : Type*) [Field Z] [Ring S] [IsSimpleRing S]
    [Algebra Z S] [Algebra.IsCentral Z S] [FiniteDimensional Z S] {n : ℕ}
    (hn_eq : TauCeti.Algebra.deg Z S = n) :
    ∃ (X : S) (Y : Fin n → S), Algebra.formanekEval n X Y ≠ 0 := by
  classical
  have hn : 1 ≤ n := hn_eq ▸ TauCeti.Algebra.deg_pos Z S
  rcases finite_or_infinite Z with hfin | hinf
  · obtain ⟨m, _, hrank, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_finite Z S
    have hmn : m = n := (TauCeti.Algebra.deg_eq_of_finrank_eq_sq hrank).symm.trans hn_eq
    subst hmn
    obtain ⟨X, Y, hne⟩ := Matrix.exists_formanekEval_ne_zero Z hn
    refine ⟨e.symm X, e.symm ∘ Y, fun h0 ↦ hne ?_⟩
    have hm := e.toRingHom.map_formanekEval m (e.symm X) (e.symm ∘ Y)
    rw [h0, map_zero] at hm
    have hX : e.toRingHom (e.symm X) = X := e.apply_symm_apply X
    have hY : e.toRingHom ∘ (e.symm ∘ Y) = Y := funext fun r ↦ e.apply_symm_apply (Y r)
    rw [hX, hY] at hm
    exact hm.symm
  · by_contra! hall
    let L := AlgebraicClosure Z
    obtain ⟨eSplit⟩ := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed Z L S
    let eMat : L ⊗[Z] S ≃ₐ[L] Matrix (Fin n) (Fin n) L := hn_eq ▸ eSplit
    let d := Module.finrank Z S
    let b : Module.Basis (Fin d) Z S := Module.finBasis Z S
    have hspan : ∀ t : L ⊗[Z] S, ∃ c : Fin d → L, t = ∑ i : Fin d, c i • ((1 : L) ⊗ₜ[Z] b i) := by
      intro t; refine TensorProduct.inductionOn t
        (fun l s ↦ ⟨fun i ↦ l * algebraMap Z L (b.repr s i), ?_⟩)
        (by rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
            exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩)
      conv_lhs => rw [← b.sum_repr s, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul L, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    have hLS_zero : ∀ (U : L ⊗[Z] S) (V : Fin n → L ⊗[Z] S), Algebra.formanekEval n U V = 0 := by
      intro U V
      choose cV hcV using fun r ↦ hspan (V r)
      rw [← Algebra.formanekMultilinearMap_apply (R := L), funext hcV, MultilinearMap.map_sum]
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      rw [MultilinearMap.map_smul_univ, Algebra.formanekMultilinearMap_apply]
      obtain ⟨cU, rfl⟩ := hspan U
      let P := MvPolynomial (Fin d) Z
      let U_gen : P ⊗[Z] S := ∑ i : Fin d, MvPolynomial.X i ⊗ₜ[Z] b i
      let Y₀ : Fin n → S := fun r ↦ b (f r)
      let W_gen : P ⊗[Z] S := Algebra.formanekEval n U_gen (fun r ↦ (1 : P) ⊗ₜ[Z] Y₀ r)
      let π : Fin d → (P ⊗[Z] S →ₗ[Z] P) := fun k ↦
        (TensorProduct.rid Z P).toLinearMap.comp (TensorProduct.map LinearMap.id (b.coord k))
      have hdecomp : ∀ w : P ⊗[Z] S, w = ∑ k : Fin d, (π k w) ⊗ₜ[Z] b k := fun w ↦ by
        refine TensorProduct.inductionOn w (fun p s ↦ ?_) fun x y hx hy ↦ by
          simp_rw [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, ← hx, ← hy]
        conv_lhs => rw [← b.sum_repr s, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        exact congrArg (· ⊗ₜ[Z] b k) (by simp [π, Module.Basis.coord_apply, Algebra.smul_def,
          mul_comm])
      have hW_zero : W_gen = 0 := by
        rw [hdecomp W_gen]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        suffices hpk : π k W_gen = 0 by rw [hpk, TensorProduct.zero_tmul]
        refine MvPolynomial.funext fun z : Fin d → Z ↦ ?_
        let evZ : P ⊗[Z] S →ₐ[Z] S := (Algebra.TensorProduct.lid Z S).toAlgHom.comp
          (Algebra.TensorProduct.map (MvPolynomial.aeval z) (AlgHom.id Z S))
        have hlin : (MvPolynomial.aeval z).toLinearMap.comp (π k) =
            (b.coord k).comp evZ.toLinearMap :=
          TensorProduct.ext' fun p s ↦ by
            change MvPolynomial.aeval z ((b.repr s k) • p) =
              b.repr (Algebra.TensorProduct.lid Z S (MvPolynomial.aeval z p ⊗ₜ[Z] s)) k
            rw [Algebra.TensorProduct.lid_tmul, map_smul, map_smul, FunLike.coe_smul,
              Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
        have heval_eq : MvPolynomial.eval z (π k W_gen) = b.coord k (evZ W_gen) := by
          simpa [MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun hlin W_gen
        have hevW : evZ W_gen = Algebra.formanekEval n (∑ i : Fin d, z i • b i) Y₀ := by
          change evZ.toRingHom (Algebra.formanekEval n U_gen _) = _
          rw [evZ.toRingHom.map_formanekEval]
          congr 1
          · change evZ U_gen = _; simp only [U_gen, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            change Algebra.TensorProduct.lid Z S
              (MvPolynomial.aeval z (MvPolynomial.X i) ⊗ₜ[Z] b i) = z i • b i
            rw [MvPolynomial.aeval_X, Algebra.TensorProduct.lid_tmul]
          · ext r; simp [evZ]
        rw [map_zero, heval_eq, hevW, hall, map_zero]
      let evL : P ⊗[Z] S →ₐ[Z] L ⊗[Z] S :=
        Algebra.TensorProduct.map (MvPolynomial.aeval cU) (AlgHom.id Z S)
      have hevL : evL W_gen = Algebra.formanekEval n
          (∑ i : Fin d, cU i • ((1 : L) ⊗ₜ[Z] b i)) (fun r ↦ (1 : L) ⊗ₜ[Z] b (f r)) := by
        change evL.toRingHom (Algebra.formanekEval n U_gen _) = _
        rw [evL.toRingHom.map_formanekEval]
        congr 1
        · change evL U_gen = _; simp only [U_gen, map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [evL, P]
          rw [MvPolynomial.aeval_X, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        · ext r; simp [evL, Y₀]
      rw [← hevL, hW_zero, map_zero, smul_zero]
    obtain ⟨X, Y, hne⟩ := Matrix.exists_formanekEval_ne_zero L hn
    refine hne ?_
    have hm := eMat.toRingHom.map_formanekEval n (eMat.symm X) (eMat.symm ∘ Y)
    rw [hLS_zero, map_zero] at hm
    have hX : eMat.toRingHom (eMat.symm X) = X := eMat.apply_symm_apply X
    have hY : eMat.toRingHom ∘ (eMat.symm ∘ Y) = Y := funext fun r ↦ eMat.apply_symm_apply (Y r)
    rw [hX, hY] at hm
    exact hm.symm

end FormanekCentralSimple

/-! ### 2. Rowen's Central Ideal Intersection Theorem -/

namespace IsPrimeRing

section RowenTheorem

private lemma formanekEval_mem_twoSidedIdeal {R : Type*} [Ring R] {n : ℕ} (hn : 1 ≤ n)
    (I : TwoSidedIdeal R) (x : R) (y : Fin n → R) (hy : ∀ r, y r ∈ I) :
    Algebra.formanekEval n x y ∈ I := by
  rw [Algebra.formanekEval_def]
  refine sum_mem fun k _ ↦ ?_
  rw [Algebra.formanekPolyEval_def]
  refine sum_mem fun e _ ↦ I.zsmul_mem _ ?_
  rw [Algebra.formanekMonomialEval_def]
  have hmem_prod : ∀ l : List R, (∃ u ∈ l, u ∈ I) → l.prod ∈ I := by
    intro l; induction l with
    | nil => rintro ⟨_, hm, _⟩; cases hm
    | cons a as ih =>
      rintro ⟨u, hm, huI⟩; rw [List.prod_cons]
      exact (List.mem_cons.mp hm).elim (fun h ↦ I.mul_mem_right a as.prod (h ▸ huI))
        fun hmas ↦ I.mul_mem_left a as.prod (ih ⟨u, hmas, huI⟩)
  let i0 : Fin n := ⟨0, by omega⟩
  exact I.mul_mem_left _ _ (hmem_prod _ ⟨Algebra.cyclicShift k y i0 * x ^ e i0.succ,
    List.mem_ofFn.mpr ⟨i0, rfl⟩, I.mul_mem_right _ _ (hy _)⟩)

private lemma isSimpleRing_pi_deg_bound {K S : Type*} [Field K] [Ring S] [IsSimpleRing S]
    [Algebra K S] {m : ℕ} {c : Equiv.Perm (Fin m) → K} (hc1 : c 1 = 1)
    (hsatS : Algebra.SatisfiesPoly K S (FreeAlgebra.multilinearPoly K c)) :
    let Z := Subring.center S
    let _ : Field Z := (IsSimpleRing.isField_center S).toField
    Algebra.IsCentral Z S ∧ FiniteDimensional Z S ∧
      1 ≤ TauCeti.Algebra.deg Z S ∧ 2 * TauCeti.Algebra.deg Z S ≤ m := by
  let Z := Subring.center S
  let _ : Field Z := (IsSimpleRing.isField_center S).toField
  have hcentZ : Algebra.IsCentral Z S :=
    ⟨fun x hx ↦ ⟨⟨x, Subring.mem_center_iff.mpr fun g ↦
      Subalgebra.mem_center_iff.mp hx g⟩, rfl⟩⟩
  let φZ : K →+* Z := (algebraMap K S).codRestrict Z fun k ↦
    Subring.mem_center_iff.mpr fun q ↦ (Algebra.commutes k q).symm
  let fZ : FreeAlgebra Z (Fin m) := FreeAlgebra.multilinearPoly Z (φZ ∘ c)
  have hsatZ : Algebra.SatisfiesPoly Z S fZ := fun v ↦ by
    dsimp [fZ]; rw [FreeAlgebra.lift_multilinearPoly]
    have hv := hsatS v; rw [FreeAlgebra.lift_multilinearPoly] at hv
    refine (Finset.sum_congr rfl fun σ _ ↦ ?_).trans hv
    change (φZ (c σ) : Z) • (List.ofFn fun i ↦ v (σ i)).prod =
      c σ • (List.ofFn fun i ↦ v (σ i)).prod
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  obtain ⟨hfdZ, hn1, _, h2n, _⟩ :=
    IsSimpleRing.finiteDimensional_center_of_satisfiesPoly
      (f := fZ)
      (FreeAlgebra.isMonic_multilinearPoly (by simp [hc1])).ne_zero
      (FreeAlgebra.totalDegree_multilinearPoly_of_one (by simp [hc1])).le
      hsatZ
  exact ⟨hcentZ, hfdZ, hn1, h2n⟩

/-- **Rowen's central ideal intersection theorem (field form)**: in a prime `K`-algebra `A` over a
field `K` satisfying `[Algebra.IsPI K A]`, every nonzero two-sided ideal `I ≠ ⊥` contains a
nonzero central element `z ∈ Subring.center A`. -/
theorem exists_mem_center_ne_zero_mem_of_isPI_field (K : Type*) {A : Type u} [Field K] [Ring A]
    [IsPrimeRing A] [Algebra K A] [Algebra.IsPI K A] {I : TwoSidedIdeal A} (hI : I ≠ ⊥) :
    ∃ z ∈ Subring.center A, z ≠ 0 ∧ z ∈ I := by
  classical
  obtain ⟨f₀, hf₀_ne, hsat₀⟩ :=
    (Algebra.isPI_iff_exists_ne_zero (K := K) (A := A)).mp inferInstance
  obtain ⟨⟨c, hc1, hsat_ml⟩, _, hnt_deg⟩ :=
    Algebra.exists_multilinear_satisfiesPoly_of_ne_zero hf₀_ne le_rfl hsat₀
  obtain ⟨hm_pos, _⟩ := hnt_deg inferInstance
  set m := f₀.totalDegree; set B := LaurentPolynomial A; set C := B[X]
  have : IsPrimeRing B := LaurentPolynomial.isPrimeRing
  have : IsPrimeRing C := Polynomial.isPrimeRing
  have hsatC := hsat_ml.laurentPolynomial_of_multilinear.polynomial_of_multilinear
  have hjac : Ring.jacobson C = ⊥ := Ring.jacobson_polynomial_laurent_eq_bot hm_pos hc1 hsat_ml
  obtain ⟨a₀, ha₀I, ha₀_ne⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  rw [TwoSidedIdeal.mem_bot] at ha₀_ne
  let IC : TwoSidedIdeal C := TwoSidedIdeal.mk'
    { p : C | ∀ (j : ℕ) (i : ℤ), (p.coeff j).coeff i ∈ I }
    (fun _ _ ↦ by simp [I.zero_mem])
    (fun hp hq j i ↦ by
      rw [Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, add_apply]
      exact I.add_mem (hp j i) (hq j i))
    (fun hp j i ↦ by
      rw [Polynomial.coeff_neg, AddMonoidAlgebra.coeff_neg, neg_apply]
      exact I.neg_mem (hp j i))
    (fun hp j i ↦ by
      rw [Polynomial.coeff_mul, AddMonoidAlgebra.coeff_sum,
        ← FunLike.evalLinearMap_apply ℕ _ i, map_sum]
      refine sum_mem fun uv _ ↦ ?_; rw [FunLike.evalLinearMap_apply, AddMonoidAlgebra.coeff_mul,
        Finsupp.sum]
      refine sum_mem fun _ _ ↦ ?_; rw [Finsupp.sum]
      refine sum_mem fun k₂ _ ↦ ?_
      split_ifs <;> [exact I.mul_mem_left _ _ (hp uv.2 k₂); exact I.zero_mem])
    (fun hp j i ↦ by
      rw [Polynomial.coeff_mul, AddMonoidAlgebra.coeff_sum,
        ← FunLike.evalLinearMap_apply ℕ _ i, map_sum]
      refine sum_mem fun uv _ ↦ ?_; rw [FunLike.evalLinearMap_apply, AddMonoidAlgebra.coeff_mul,
        Finsupp.sum]
      refine sum_mem fun k₁ _ ↦ ?_; rw [Finsupp.sum]
      refine sum_mem fun _ _ ↦ ?_
      split_ifs <;> [exact I.mul_mem_right _ _ (hp uv.1 k₁); exact I.zero_mem])
  have hmem_IC : ∀ {p : C}, p ∈ IC ↔ ∀ (j : ℕ) (i : ℤ), (p.coeff j).coeff i ∈ I :=
    fun {p} ↦ TwoSidedIdeal.mem_mk' _ _ _ _ _ _ p
  let c₀ : C := Polynomial.C (LaurentPolynomial.C a₀)
  have hc₀_IC : c₀ ∈ IC := hmem_IC.mpr fun j i ↦ by
    rw [Polynomial.coeff_C]; split_ifs
    · rw [LaurentPolynomial.C_apply]; split_ifs <;> [exact ha₀I; exact I.zero_mem]
    · simp [I.zero_mem]
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ ha₀_ne <| by
    have h1 := congrArg (fun p : C ↦ (p.coeff 0).coeff 0) h0
    simpa [c₀] using h1
  have hfm_ne := (FreeAlgebra.isMonic_multilinearPoly hc1).ne_zero
  have hfm_deg := FreeAlgebra.totalDegree_multilinearPoly_of_one hc1
  have hprim_simple : ∀ (P : Ideal C) (hP : P.IsPrimitive),
      let _ := hP.isTwoSided; IsSimpleRing (C ⧸ P) := by
    intro P hP; let _ := hP.isTwoSided
    have : IsLeftPrimitiveRing (C ⧸ P) :=
      (Ideal.Quotient.isLeftPrimitiveRing_iff_isPrimitive P).mpr hP
    have hsatP := hsatC.of_surjective (Ideal.Quotient.mkₐ K P) Ideal.Quotient.mk_surjective
    exact (IsLeftPrimitiveRing.exists_algEquiv_matrix_divisionRing_of_satisfiesPoly
      hfm_ne hfm_deg.le hsatP).1
  have hprim_info : ∀ (P : Ideal C) (hP : P.IsPrimitive),
      let _ := hP.isTwoSided; let _ : IsSimpleRing (C ⧸ P) := hprim_simple P hP
      let ZP := Subring.center (C ⧸ P)
      let _ : Field ZP := (IsSimpleRing.isField_center (C ⧸ P)).toField
      Algebra.IsCentral ZP (C ⧸ P) ∧ FiniteDimensional ZP (C ⧸ P) ∧
        1 ≤ TauCeti.Algebra.deg ZP (C ⧸ P) ∧ 2 * TauCeti.Algebra.deg ZP (C ⧸ P) ≤ m := by
    intro P hP; let _ := hP.isTwoSided; let _ : IsSimpleRing (C ⧸ P) := hprim_simple P hP
    exact isSimpleRing_pi_deg_bound hc1
      (hsatC.of_surjective (Ideal.Quotient.mkₐ K P) Ideal.Quotient.mk_surjective)
  obtain ⟨P_wit, hP_wit, hc₀_not_P⟩ :=
    (TauCeti.Ring.jacobson_eq_bot_iff_forall_ne_zero_exists_isPrimitive_notMem C).mp
      hjac c₀ hc₀_ne
  let degAt : ∀ P : Ideal C, P.IsPrimitive → ℕ := fun P hP ↦
    let _ := hP.isTwoSided; let _ : IsSimpleRing (C ⧸ P) := hprim_simple P hP
    let ZP := Subring.center (C ⧸ P)
    let _ : Field ZP := (IsSimpleRing.isField_center (C ⧸ P)).toField
    TauCeti.Algebra.deg ZP (C ⧸ P)
  let D_set : Set ℕ :=
    { k : ℕ | ∃ (P : Ideal C) (hP : P.IsPrimitive), ¬ (IC.asIdeal ≤ P) ∧ k = degAt P hP }
  have hD_ne : D_set.Nonempty := ⟨degAt P_wit hP_wit, P_wit, hP_wit,
    fun hle ↦ hc₀_not_P (hle (TwoSidedIdeal.mem_asIdeal.mpr hc₀_IC)), rfl⟩
  have hD_bdd : BddAbove D_set := ⟨m, by
    rintro k ⟨P, hP, _, rfl⟩
    have h2 : 2 * degAt P hP ≤ m := (hprim_info P hP).2.2.2
    omega⟩
  set n := sSup D_set
  obtain ⟨P₀, hP₀, hnot_le₀, hn_eq⟩ := Nat.sSup_mem hD_ne hD_bdd
  let _ := hP₀.isTwoSided
  let _ : IsSimpleRing (C ⧸ P₀) := hprim_simple P₀ hP₀
  obtain ⟨hcent₀, hfd₀, hn_pos, _⟩ := hprim_info P₀ hP₀
  let Z₀ := Subring.center (C ⧸ P₀)
  let _ : Field Z₀ := (IsSimpleRing.isField_center (C ⧸ P₀)).toField
  change n = TauCeti.Algebra.deg Z₀ (C ⧸ P₀) at hn_eq
  rw [← hn_eq] at hn_pos
  let π₀ : C →+* C ⧸ P₀ := Ideal.Quotient.mk P₀
  have hsurj_IC : ∀ q : C ⧸ P₀, ∃ x ∈ IC, π₀ x = q := by
    obtain ⟨u₀, hu₀_IC, hu₀_not_P₀⟩ : ∃ u₀ ∈ IC, u₀ ∉ P₀ := by
      by_contra! hall; exact hnot_le₀ fun x hx ↦ hall x (TwoSidedIdeal.mem_asIdeal.mp hx)
    have hmap_top : IC.map π₀ = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top (IC.map π₀)).resolve_left
      fun hbot ↦ hu₀_not_P₀ <| Ideal.Quotient.eq_zero_iff_mem.mp <|
        (TwoSidedIdeal.mem_bot _).mp (hbot ▸ TwoSidedIdeal.subset_span ⟨u₀, hu₀_IC, rfl⟩)
    intro q
    have hq_mem : q ∈ (IC.map π₀ : Set (C ⧸ P₀)) := by rw [hmap_top]; trivial
    rwa [TwoSidedIdeal.coe_map_of_surjective Ideal.Quotient.mk_surjective IC] at hq_mem
  obtain ⟨X₀, Y₀, hform_ne⟩ := IsSimpleRing.exists_formanekEval_ne_zero Z₀ (C ⧸ P₀) hn_eq.symm
  obtain ⟨x, hx_IC, hx_eq⟩ := hsurj_IC X₀
  choose y hy_IC hy_eq using fun r : Fin n ↦ hsurj_IC (Y₀ r)
  let w : C := Algebra.formanekEval n x y
  have hw_IC : w ∈ IC := formanekEval_mem_twoSidedIdeal hn_pos IC x y hy_IC
  have hw_ne : w ≠ 0 := fun h0 ↦ hform_ne <| by
    have hm := π₀.map_formanekEval n x y
    rw [show Algebra.formanekEval n x y = w from rfl, h0, map_zero, hx_eq,
      show π₀ ∘ y = Y₀ from funext hy_eq] at hm
    exact hm.symm
  have hw_cent : w ∈ Subring.center C := Subring.mem_center_iff.mpr fun r ↦ by
    suffices hmem : r * w - w * r ∈ Ring.jacobson C by
      rwa [hjac, Ideal.mem_bot, sub_eq_zero] at hmem
    rw [TauCeti.Ring.mem_jacobson_iff_forall_mem_isPrimitive]
    intro P hP; let _ := hP.isTwoSided; let πP : C →+* C ⧸ P := Ideal.Quotient.mk P
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_mul, map_mul]
    by_cases hle : IC.asIdeal ≤ P
    · rw [show πP w = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        (hle (TwoSidedIdeal.mem_asIdeal.mpr hw_IC)), mul_zero, zero_mul]
    · let _ : IsSimpleRing (C ⧸ P) := hprim_simple P hP
      obtain ⟨hcentP, hfdP, _, _⟩ := hprim_info P hP
      let ZP := Subring.center (C ⧸ P)
      let _ : Field ZP := (IsSimpleRing.isField_center (C ⧸ P)).toField
      have hnP_le : TauCeti.Algebra.deg ZP (C ⧸ P) ≤ n := le_csSup hD_bdd ⟨P, hP, hle, rfl⟩
      rw [show πP w = Algebra.formanekEval n (πP x) (πP ∘ y) from πP.map_formanekEval n x y]
      rcases lt_or_eq_of_le hnP_le with hlt | heq
      · rw [IsSimpleRing.formanekEval_eq_zero_of_lt hlt, mul_zero, zero_mul]
      · exact Subring.mem_center_iff.mp
          (IsSimpleRing.formanekEval_mem_center heq (πP x) (πP ∘ y)) (πP r)
  obtain ⟨j, hj_ne⟩ : ∃ j : ℕ, w.coeff j ≠ 0 := by
    by_contra! hall; exact hw_ne (AddMonoidAlgebra.ext (Finsupp.ext hall))
  obtain ⟨i, hi_ne⟩ : ∃ i : ℤ, (w.coeff j).coeff i ≠ 0 := by
    by_contra! hall; exact hj_ne (LaurentPolynomial.ext hall)
  refine ⟨(w.coeff j).coeff i, Subring.mem_center_iff.mpr fun a ↦ ?_, hi_ne,
    (hmem_IC.mp hw_IC) j i⟩
  have hcj := congrArg (fun p : C ↦ (p.coeff j).coeff i)
    (Subring.mem_center_iff.mp hw_cent (Polynomial.C (LaurentPolynomial.C a)))
  have hCa : LaurentPolynomial.C a = AddMonoidAlgebra.single (0 : ℤ) a := by
    rw [LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.T_zero, mul_one]
  rwa [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, hCa,
    AddMonoidAlgebra.coeff_single_zero_mul, AddMonoidAlgebra.coeff_mul_single_zero] at hcj

/-- Every nonzero central element of a prime ring is a two-sided non-zero-divisor. -/
theorem mem_nonZeroDivisors_of_mem_center_of_ne_zero {A : Type*} [Ring A] [IsPrimeRing A] {z : A}
    (hz : z ∈ Subring.center A) (hne : z ≠ 0) : z ∈ nonZeroDivisors A := by
  rw [mem_nonZeroDivisors_iff]
  have hleft : ∀ a : A, a * z = 0 → a = 0 := fun a haz ↦
    (IsPrimeRing.eq_zero_or_eq_zero (inferInstance : IsPrimeRing A) fun r ↦ by
      rw [mul_assoc, Subring.mem_center_iff.mp hz r, ← mul_assoc, haz, zero_mul]).resolve_right
        hne
  exact ⟨fun a hza ↦ hleft a ((Subring.mem_center_iff.mp hz a).trans hza), hleft⟩

/-- The center `Subring.center A` of any prime ring `A` is an integral domain. -/
instance instIsDomainCenter (A : Type*) [Ring A] [IsPrimeRing A] :
    IsDomain (Subring.center A) := by
  have : NoZeroDivisors (Subring.center A) := ⟨fun {x y} hxy ↦
    (eq_or_ne y 0).elim Or.inr fun hy ↦ Or.inl <| Subtype.ext <|
      (mem_nonZeroDivisors_iff.mp (mem_nonZeroDivisors_of_mem_center_of_ne_zero y.property
        fun h ↦ hy (Subtype.ext h))).2 x.val (congrArg Subtype.val hxy)⟩
  exact NoZeroDivisors.to_isDomain (Subring.center A)

private lemma eq_zero_of_nsmul_pow_sum_eq_zero {M : Type*} [AddCommGroup M]
    (htf : ∀ (k : ℕ) (z : M), k ≠ 0 → k • z = 0 → z = 0) :
    ∀ (D : ℕ) (a : ℕ → M),
      (∀ m : ℕ, ∑ r ∈ Finset.range (D + 1), (m ^ r) • a r = 0) → ∀ r ≤ D, a r = 0 := by
  intro D; induction D with
  | zero =>
    intro a h r hr
    obtain rfl : r = 0 := by omega
    have h1 := h 1; simpa using h1
  | succ D ih =>
    intro a h
    have hstep : ∀ m : ℕ,
        ∑ r ∈ Finset.range (D + 1), (m ^ r) • ((2 ^ (D + 1) - 2 ^ r) • a r) = 0 := fun m ↦ by
      have h1 := h (2 * m)
      have h2 := congrArg (fun x : M ↦ (2 ^ (D + 1)) • x) (h m)
      rw [smul_zero, Finset.smul_sum] at h2; rw [Finset.sum_range_succ] at h1 h2
      have hsub : (∑ x ∈ Finset.range (D + 1), (2 ^ (D + 1)) • (m ^ x) • a x +
            (2 ^ (D + 1)) • (m ^ (D + 1)) • a (D + 1)) -
          (∑ x ∈ Finset.range (D + 1), ((2 * m) ^ x) • a x +
            ((2 * m) ^ (D + 1)) • a (D + 1)) = 0 := by rw [h1, h2, sub_zero]
      rw [mul_pow, ← mul_smul, show ∀ x y z : M, (x + z) - (y + z) = x - y by intros; abel,
        ← Finset.sum_sub_distrib] at hsub
      refine (Finset.sum_congr rfl fun r hr ↦ ?_).trans hsub
      have hle : 2 ^ r ≤ 2 ^ (D + 1) :=
        Nat.pow_le_pow_right (by omega) (by rw [Finset.mem_range] at hr; omega)
      rw [mul_pow, ← mul_smul, ← mul_smul]
      have hnat : 2 ^ (D + 1) * m ^ r = m ^ r * (2 ^ (D + 1) - 2 ^ r) + 2 ^ r * m ^ r := by
        rw [mul_comm (2 ^ r), ← mul_add, Nat.sub_add_cancel hle, mul_comm]
      rw [hnat, add_nsmul, add_sub_cancel_right]
    have hlow : ∀ r ≤ D, a r = 0 := fun r hr ↦
      htf (2 ^ (D + 1) - 2 ^ r) (a r)
        (by have := Nat.pow_lt_pow_right (a := 2) (by omega) (show r < D + 1 by omega); omega)
        (ih _ hstep r hr)
    have htop : a (D + 1) = 0 := by
      have h1 := h 1
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun r hr ↦ by
        rw [hlow r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), smul_zero]] at h1
      simpa using h1
    intro r hr; exact (eq_or_lt_of_le hr).elim (fun e ↦ e ▸ htop)
      fun hlt ↦ hlow r (Nat.lt_succ_iff.mp hlt)

private noncomputable def varDegPart (x deg_x : ℕ) (g : FreeAlgebra ℤ ℕ) : FreeAlgebra ℤ ℕ :=
  ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid g).coeff.support.filter
    (fun w ↦ FreeMonoid.varDegree x w = deg_x),
    FreeAlgebra.wordCoeff g w • (w.toList.map (FreeAlgebra.ι ℤ)).prod

private lemma wordCoeff_varDegPart (x deg_x : ℕ) (g : FreeAlgebra ℤ ℕ) (w : FreeMonoid ℕ) :
    FreeAlgebra.wordCoeff (varDegPart x deg_x g) w =
      if FreeMonoid.varDegree x w = deg_x then FreeAlgebra.wordCoeff g w else 0 := by
  let _ : DecidableEq (FreeMonoid ℕ) := FreeMonoid.toListEquiv.decidableEq
  unfold varDegPart; rw [FreeAlgebra.wordCoeff_sum]
  have hterm : ∀ u : FreeMonoid ℕ,
      FreeAlgebra.wordCoeff
        (FreeAlgebra.wordCoeff g u • (u.toList.map (FreeAlgebra.ι ℤ)).prod) w =
        if u = w then FreeAlgebra.wordCoeff g u else 0 := fun u ↦ by
    have hz : FreeAlgebra.wordCoeff
        (FreeAlgebra.wordCoeff g u • (u.toList.map (FreeAlgebra.ι ℤ)).prod) w =
        FreeAlgebra.wordCoeff g u *
          FreeAlgebra.wordCoeff ((u.toList.map (FreeAlgebra.ι ℤ)).prod) w := by
      rw [FreeAlgebra.wordCoeff_def (FreeAlgebra.wordCoeff g u • _), map_zsmul,
        MonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, ← FreeAlgebra.wordCoeff_def]
    rw [hz, FreeAlgebra.wordCoeff_list_prod_map_ι, mul_ite, mul_one, mul_zero]
    by_cases huw : u = w
    · subst huw; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (FreeMonoid.ext h.symm) huw,
        ite_eq_right_iff.mpr fun h ↦ absurd h huw]
  simp_rw [hterm, Finset.sum_ite_eq']
  by_cases hm : w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid g).coeff.support.filter
      (fun u ↦ FreeMonoid.varDegree x u = deg_x)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hm).2 h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]; symm
    by_cases hx : FreeMonoid.varDegree x w = deg_x
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
      exact Finsupp.notMem_support_iff.mp fun hs ↦ hm (Finset.mem_filter.mpr ⟨hs, hx⟩)
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

private lemma isClosedUnderPartialLinearizations_tIdeal_of_torsionFree {A : Type*} [Ring A]
    (htf : ∀ (k : ℕ) (z : A), k ≠ 0 → k • z = 0 → z = 0) :
    FreeAlgebra.IsClosedUnderPartialLinearizations (Algebra.tIdeal ℤ ℕ A) := by
  classical
  have hT_id : FreeAlgebra.IsTIdeal (Algebra.tIdeal ℤ ℕ A) := fun φ g hg ↦
    Algebra.mem_tIdeal_iff.mpr ((Algebra.mem_tIdeal_iff.mp hg).comp_algHom φ)
  refine FreeAlgebra.IsMultihomogeneous.isClosedUnderPartialLinearizations hT_id fun f hf d ↦ ?_
  have hsingle : ∀ (x r : ℕ) (g : FreeAlgebra ℤ ℕ),
      g ∈ Algebra.tIdeal ℤ ℕ A → varDegPart x r g ∈ Algebra.tIdeal ℤ ℕ A := fun x r g hg ↦ by
    rw [Algebra.mem_tIdeal_iff] at hg ⊢; intro v
    let D := g.varDegree x
    by_cases hrD : r ≤ D
    · refine eq_zero_of_nsmul_pow_sum_eq_zero htf D
        (fun k ↦ FreeAlgebra.lift ℤ v (varDegPart x k g)) (fun m ↦ ?_) r hrD
      have hdecomp : g = ∑ k ∈ Finset.range (D + 1), varDegPart x k g := by
        apply FreeAlgebra.ext; intro w
        rw [FreeAlgebra.wordCoeff_sum]; simp_rw [wordCoeff_varDegPart]
        by_cases hgw : FreeAlgebra.wordCoeff g w = 0
        · simp [hgw]
        · rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr
            (Nat.lt_succ_of_le ((FreeAlgebra.varDegree_le_iff (x := x) (d := D)).mp
              le_rfl w hgw))) h]
      have hhom : ∀ k : ℕ, FreeAlgebra.lift ℤ (Function.update v x (m • v x)) (varDegPart x k g) =
          (m ^ k) • FreeAlgebra.lift ℤ v (varDegPart x k g) := fun k ↦ by
        unfold varDegPart; rw [map_sum, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have hdeg : FreeMonoid.varDegree x w = k := (Finset.mem_filter.mp hw).2
        rw [map_smul, map_smul, smul_comm]; congr 1
        suffices hlist : ∀ l : List ℕ,
            FreeAlgebra.lift ℤ (Function.update v x (m • v x)) ((l.map (FreeAlgebra.ι ℤ)).prod) =
              (m ^ l.count x) • FreeAlgebra.lift ℤ v ((l.map (FreeAlgebra.ι ℤ)).prod) by
          rw [FreeMonoid.varDegree_def] at hdeg; exact hdeg ▸ hlist w.toList
        intro l; induction l with
        | nil => simp
        | cons a as ihl =>
          rw [List.map_cons, List.prod_cons, map_mul, map_mul, ihl, mul_smul_comm]
          by_cases hax : a = x
          · subst hax
            rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, Function.update_self,
              smul_mul_assoc, smul_smul, List.count_cons_self, pow_succ]
          · rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, Function.update_of_ne hax,
              List.count_cons_of_ne hax]
      have hev := hg (Function.update v x (m • v x))
      conv_lhs at hev => rw [hdecomp]
      rw [map_sum] at hev; simp_rw [hhom] at hev; exact hev
    · suffices h0 : varDegPart x r g = 0 by rw [h0, map_zero]
      apply FreeAlgebra.ext; intro w; rw [wordCoeff_varDegPart, FreeAlgebra.wordCoeff_zero]
      by_cases hgw : FreeAlgebra.wordCoeff g w = 0
      · simp [hgw]
      · have := (FreeAlgebra.varDegree_le_iff (x := x) (d := D)).mp le_rfl w hgw
        exact ite_eq_right_iff.mpr fun h ↦ by omega
  let Svars : Finset ℕ := d.support ∪
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support.biUnion (fun w ↦ w.toList.toFinset)
  have hrec : ∀ (L : List ℕ) (g : FreeAlgebra ℤ ℕ), g ∈ Algebra.tIdeal ℤ ℕ A →
      ∃ h ∈ Algebra.tIdeal ℤ ℕ A, ∀ w : FreeMonoid ℕ, FreeAlgebra.wordCoeff h w =
        if (∀ x ∈ L, FreeMonoid.varDegree x w = d x) then FreeAlgebra.wordCoeff g w else 0 := by
    intro L; induction L with
    | nil => exact fun g hg ↦ ⟨g, hg, fun _ ↦ by simp⟩
    | cons x xs ih =>
      intro g hg; obtain ⟨h, hh_mem, hh_wc⟩ := ih (varDegPart x (d x) g) (hsingle x (d x) g hg)
      refine ⟨h, hh_mem, fun w ↦ ?_⟩; rw [hh_wc w, wordCoeff_varDegPart]
      by_cases hx : FreeMonoid.varDegree x w = d x <;>
        by_cases hxs : ∀ z ∈ xs, FreeMonoid.varDegree z w = d z <;> simp [hx, hxs]
  obtain ⟨h, hh_mem, hh_wc⟩ := hrec Svars.toList f hf
  suffices h = FreeAlgebra.multidegreePart f d from this ▸ hh_mem
  apply FreeAlgebra.ext; intro w; rw [hh_wc w, FreeAlgebra.wordCoeff_multidegreePart]
  by_cases hfw : FreeAlgebra.wordCoeff f w = 0
  · simp [hfw]
  · have hw_supp : ∀ z ∈ w.toList, z ∈ Svars := fun z hz ↦ Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨w, Finsupp.mem_support_iff.mpr hfw, List.mem_toFinset.mpr hz⟩)
    have hiff : (∀ x ∈ Svars.toList, FreeMonoid.varDegree x w = d x) ↔ w.wordMultidegree = d := by
      refine ⟨fun hall ↦ ?_, fun hwd x _ ↦ by simpa using congrArg (fun p ↦ p x) hwd⟩
      ext z; rw [FreeMonoid.wordMultidegree_apply]
      by_cases hzS : z ∈ Svars
      · exact hall z (Finset.mem_toList.mpr hzS)
      · rw [FreeMonoid.varDegree_eq_zero_iff.mpr fun hm ↦ hzS (hw_supp z hm),
          Finsupp.notMem_support_iff.mp fun hm ↦ hzS (Finset.mem_union_left _ hm)]
    by_cases hwd : w.wordMultidegree = d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hwd) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hwd h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hwd,
        ite_eq_right_iff.mpr fun h ↦ absurd h hwd]

/-- **Rowen's central ideal intersection theorem**: in any prime `PI`-ring `A`
(`[IsPrimeRing A] [Algebra.IsPI ℤ A]`), every nonzero two-sided ideal `I ≠ ⊥` contains a nonzero
central element `z ∈ Subring.center A`. -/
theorem exists_mem_center_ne_zero_mem_of_isPI {A : Type u} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] {I : TwoSidedIdeal A} (hI : I ≠ ⊥) :
    ∃ z ∈ Subring.center A, z ≠ 0 ∧ z ∈ I := by
  obtain ⟨p, hp_char⟩ := CharP.exists (Subring.center A)
  rcases CharP.char_is_prime_or_zero (Subring.center A) p with hp_prime | rfl
  · have : Fact p.Prime := ⟨hp_prime⟩
    have : CharP A p := ⟨fun n ↦ by
      rw [← CharP.cast_eq_zero_iff (Subring.center A) p n]
      exact ⟨fun h ↦ Subtype.ext (by simpa using h),
        fun h ↦ by simpa using congrArg Subtype.val h⟩⟩
    let φp : ZMod p →+* Subring.center A := ZMod.castHom dvd_rfl (Subring.center A)
    let _ : Algebra (ZMod p) A :=
      ((Subring.center A).subtype.comp φp).toAlgebra' fun c x ↦
        (Subring.mem_center_iff.mp (φp c).property x).symm
    obtain ⟨f, ⟨w, hw⟩, hsat⟩ := (inferInstance : Algebra.IsPI ℤ A).exists_satisfiesPoly
    let fp : FreeAlgebra (ZMod p) ℕ := FreeAlgebra.mapRingHom (Int.castRingHom (ZMod p)) f
    have halg_p : (inferInstance : Algebra ℤ A) = Ring.toIntAlgebra A := Subsingleton.elim _ _
    have : Algebra.IsPI (ZMod p) A := Algebra.IsPI.of_satisfiesPoly (f := fp)
      ⟨w, by dsimp [fp]; rw [FreeAlgebra.wordCoeff_mapRingHom]; exact hw.map _⟩
      fun v ↦ by rw [FreeAlgebra.lift_mapRingHom_intCast]; exact halg_p ▸ hsat v
    exact exists_mem_center_ne_zero_mem_of_isPI_field (ZMod p) hI
  · have : CharZero (Subring.center A) := CharP.charP_to_charZero (Subring.center A)
    have hnat_nzd : ∀ k : ℕ, k ≠ 0 → (k : A) ∈ nonZeroDivisors A := fun k hk ↦
      mem_nonZeroDivisors_of_mem_center_of_ne_zero (k : Subring.center A).property
        fun h0 ↦ hk (Nat.cast_eq_zero.mp (Subtype.ext h0 : (k : Subring.center A) = 0))
    have htf : ∀ (k : ℕ) (z : A), k ≠ 0 → k • z = 0 → z = 0 := fun k z hk hkz ↦ by
      rw [nsmul_eq_mul] at hkz; exact (mem_nonZeroDivisors_iff.mp (hnat_nzd k hk)).1 z hkz
    let S_nat : Submonoid A :=
      { carrier := { x : A | ∃ k : ℕ, k ≠ 0 ∧ x = (k : A) }
        one_mem' := ⟨1, one_ne_zero, by simp⟩
        mul_mem' := fun ⟨k₁, hk₁, hx₁⟩ ⟨k₂, hk₂, hx₂⟩ ↦
          ⟨k₁ * k₂, mul_ne_zero hk₁ hk₂, by rw [hx₁, hx₂, Nat.cast_mul]⟩ }
    have hcent : OreLocalization.IsCentralSubmonoid S_nat :=
      OreLocalization.isCentralSubmonoid_iff.mpr fun x ⟨k, _, hxk⟩ ↦
        Submonoid.mem_center_iff.mpr fun a ↦ by rw [hxk]; exact (Nat.cast_commute k a).symm
    have hreg : OreLocalization.IsRegularSubmonoid S_nat := fun x ⟨k, hk, hxk⟩ ↦
      hxk ▸ hnat_nzd k hk
    let _ : OreLocalization.OreSet S_nat := hcent.oreSet
    set AQ := OreLocalization S_nat A
    have : IsPrimeRing AQ := OreLocalization.isPrimeRing_of_isCentralSubmonoid hcent hreg
    let φZQ : ℚ →+* Subring.center AQ := IsLocalization.lift (M := nonZeroDivisors ℤ)
      (g := Int.castRingHom (Subring.center AQ)) fun ⟨m, hm⟩ ↦ by
        have hkm : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hm)
        let sn : S_nat := ⟨(m.natAbs : A), m.natAbs, hkm, rfl⟩
        let u_pos : (Subring.center AQ)ˣ :=
          { val := ⟨OreLocalization.numeratorRingHom (sn : A),
              OreLocalization.numeratorRingHom_coe_mem_center hcent sn⟩
            inv := ⟨(1 : A) /ₒ sn, OreLocalization.one_oreDiv_mem_center hcent sn⟩
            val_inv := Subtype.ext (OreLocalization.numeratorUnit sn).val_inv
            inv_val := Subtype.ext (OreLocalization.numeratorUnit sn).inv_val }
        have hcast : OreLocalization.numeratorRingHom (m.natAbs : A) =
            ((m.natAbs : Subring.center AQ) : AQ) := by
          change OreLocalization.numeratorRingHom (m.natAbs : A) =
            (Subring.center AQ).subtype (m.natAbs : Subring.center AQ)
          rw [map_natCast, map_natCast]
        rcases Int.natAbs_eq m with hpos | hneg
        · refine ⟨u_pos, Subtype.ext ?_⟩
          change OreLocalization.numeratorRingHom (m.natAbs : A) = ((m : Subring.center AQ) : AQ)
          conv_rhs => rw [hpos, Int.cast_natCast]
          exact hcast
        · refine ⟨-u_pos, Subtype.ext ?_⟩
          change -OreLocalization.numeratorRingHom (m.natAbs : A) = ((m : Subring.center AQ) : AQ)
          conv_rhs => rw [hneg, Int.cast_neg, Int.cast_natCast]
          exact congrArg Neg.neg hcast
    let _ : Algebra ℚ AQ :=
      ((Subring.center AQ).subtype.comp φZQ).toAlgebra' fun q x ↦
        (Subring.mem_center_iff.mp (φZQ q).property x).symm
    have hcl := isClosedUnderPartialLinearizations_tIdeal_of_torsionFree htf
    have hT_id : FreeAlgebra.IsTIdeal (Algebra.tIdeal ℤ ℕ A) := fun φ g hg ↦
      Algebra.mem_tIdeal_iff.mpr ((Algebra.mem_tIdeal_iff.mp hg).comp_algHom φ)
    obtain ⟨f, ⟨w, hw⟩, hsat⟩ := (inferInstance : Algebra.IsPI ℤ A).exists_satisfiesPoly
    have hsat_QA := Algebra.SatisfiesPoly.baseChange_of_isClosedUnderPartialLinearizations ℚ
      hT_id hcl (fun _ hg ↦ Algebra.mem_tIdeal_iff.mp hg) f
      (Algebra.mem_tIdeal_iff.mpr hsat)
    let iQ : ℚ →ₐ[ℤ] AQ :=
      { (Algebra.ofId ℚ AQ).toRingHom with
        commutes' := fun z ↦ by
          change ((Subring.center AQ).subtype.comp φZQ) (z : ℚ) = algebraMap ℤ AQ z
          rw [RingHom.comp_apply, map_intCast, map_intCast]; simp }
    let iA : A →ₐ[ℤ] AQ := { OreLocalization.numeratorRingHom with commutes' := fun _ ↦ rfl }
    let liftQA : ℚ ⊗[ℤ] A →ₐ[ℤ] AQ :=
      Algebra.TensorProduct.lift iQ iA fun q a ↦ Algebra.commutes q (iA a)
    have hsurj_QA : Function.Surjective liftQA := fun w ↦ by
      induction w using OreLocalization.ind with | _ r s =>
      obtain ⟨k, hk, hsk⟩ := s.property
      refine ⟨((k : ℚ)⁻¹) ⊗ₜ[ℤ] r, ?_⟩
      change algebraMap ℚ AQ ((k : ℚ)⁻¹) * OreLocalization.numeratorRingHom r = r /ₒ s
      have hk_inv : algebraMap ℚ AQ ((k : ℚ)⁻¹) = (1 : A) /ₒ s := by
        have hnumk : algebraMap ℚ AQ (k : ℚ) = OreLocalization.numeratorRingHom (s : A) := by
          change ((Subring.center AQ).subtype (φZQ (k : ℚ))) = _
          rw [map_natCast, map_natCast, hsk, map_natCast]
        have hmul1 :
            OreLocalization.numeratorRingHom (s : A) * algebraMap ℚ AQ ((k : ℚ)⁻¹) = 1 := by
          rw [← hnumk, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk), map_one]
        exact (Units.inv_eq_of_mul_eq_one_right (u := OreLocalization.numeratorUnit s)
          hmul1).symm.trans (OreLocalization.coe_inv_numeratorUnit s)
      rw [hk_inv, ← OreLocalization.coe_inv_numeratorUnit,
        ← OreLocalization.oreDiv_eq_inv_mul_numeratorRingHom]
    have hsat_AQ_Z := hsat_QA.of_surjective liftQA hsurj_QA
    let fQ : FreeAlgebra ℚ ℕ := FreeAlgebra.mapRingHom (Int.castRingHom ℚ) f
    have halg_eq : (inferInstance : Algebra ℤ AQ) = Ring.toIntAlgebra AQ := Subsingleton.elim _ _
    have : Algebra.IsPI ℚ AQ := Algebra.IsPI.of_satisfiesPoly (f := fQ)
      ⟨w, by dsimp [fQ]; rw [FreeAlgebra.wordCoeff_mapRingHom]; exact hw.map _⟩
      fun v ↦ by
        rw [FreeAlgebra.lift_mapRingHom_intCast]
        exact halg_eq ▸ hsat_AQ_Z v
    have hS_norm : ∀ s ∈ S_nat, Ring.IsNormalElement s := fun _ hs ↦
      Ring.isNormalElement_iff.mpr
        ⟨fun r ↦ ⟨r, hcent.mul_comm hs r⟩, fun r ↦ ⟨r, (hcent.mul_comm hs r).symm⟩⟩
    let IQ : TwoSidedIdeal AQ := I.localizedTwoSidedIdeal hS_norm
    have hIQ_ne : IQ ≠ ⊥ := by
      obtain ⟨x₀, hx₀I, hx₀_ne⟩ := exists_mem_notMem_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
      rw [TwoSidedIdeal.mem_bot] at hx₀_ne
      intro hbot
      have hx₀IQ : OreLocalization.numeratorRingHom x₀ ∈ IQ :=
        (TwoSidedIdeal.mem_comap _).mp (I.le_comap_localizedTwoSidedIdeal hS_norm hx₀I)
      rw [hbot, TwoSidedIdeal.mem_bot] at hx₀IQ
      exact hx₀_ne (OreLocalization.numeratorHom_inj hreg.le_nonZeroDivisorsLeft
        (hx₀IQ.trans (map_zero OreLocalization.numeratorRingHom).symm))
    obtain ⟨q, hq_cent, hq_ne, hq_IQ⟩ := exists_mem_center_ne_zero_mem_of_isPI_field ℚ hIQ_ne
    obtain ⟨r, s, t, hrtI, rfl⟩ := (I.mem_localizedTwoSidedIdeal_iff hS_norm).mp hq_IQ
    exact ⟨r * (t : A), Subring.mul_mem _
      ((OreLocalization.oreDiv_mem_center_iff hcent hreg r s).mp hq_cent)
      (hcent.mem_subringCenter t.property),
      fun h0 ↦ ((OreLocalization.oreDiv_ne_zero_iff_of_isRegularSubmonoid hreg r s).mp hq_ne)
        ((mem_nonZeroDivisors_iff.mp (hreg t.property)).2 r h0), hrtI⟩

/-- Set-theoretic formulation of **Rowen's theorem**: `(I : Set A) ∩ Z(A) ≠ {0}` for every nonzero
two-sided ideal `I ≠ ⊥` of a prime `PI`-ring `A`. -/
theorem inf_center_ne_bot_of_isPI {A : Type u} [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    {I : TwoSidedIdeal A} (hI : I ≠ ⊥) :
    (I : Set A) ∩ (Subring.center A : Set A) ≠ {0} := by
  obtain ⟨z, hzC, hz_ne, hzI⟩ := exists_mem_center_ne_zero_mem_of_isPI hI
  intro heq
  have hz0 : z ∈ ({0} : Set A) := heq ▸ (⟨hzI, hzC⟩ : z ∈ (I : Set A) ∩ Subring.center A)
  exact hz_ne hz0

/-- Set-theoretic formulation of **Rowen's theorem** for prime `PI` `K`-algebras over a field
`K`. -/
theorem inf_center_ne_bot_of_isPI_field (K : Type*) {A : Type u} [Field K] [Ring A]
    [IsPrimeRing A] [Algebra K A] [Algebra.IsPI K A] {I : TwoSidedIdeal A} (hI : I ≠ ⊥) :
    (I : Set A) ∩ (Subring.center A : Set A) ≠ {0} := by
  obtain ⟨z, hzC, hz_ne, hzI⟩ := exists_mem_center_ne_zero_mem_of_isPI_field K hI
  intro heq
  have hz0 : z ∈ ({0} : Set A) := heq ▸ (⟨hzI, hzC⟩ : z ∈ (I : Set A) ∩ Subring.center A)
  exact hz_ne hz0

end RowenTheorem

end IsPrimeRing
