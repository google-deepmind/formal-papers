module

public import PaperLib.Algebra.Field.Centralizer
public import PaperLib.Algebra.PolynomialIdentity.Multilinearization
public import PaperLib.RingTheory.SimpleRing.Primitive
public import TauCeti.Algebra.CentralSimple.Degree

import PaperLib.Algebra.PolynomialIdentity.Graded
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.CentralSimple.Subfield
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.RingTheory.Semisimple.DoubleCentralizer

/-!
# Kaplansky's Structure Theorem for Primitive and Simple PI-Algebras

This module proves Kaplansky's structure theorems for left primitive and simple polynomial
identity (`PI`) algebras using multilinearization and scalar-extension invariance
(`PaperLib.Algebra.PolynomialIdentity.Multilinearization`), the matrix-unit staircase
obstruction (`PaperLib.Algebra.PolynomialIdentity.StandardIdentity`), Jacobson--Chevalley
density (`TauCeti.RingTheory.Semisimple.DoubleCentralizer`), and maximal-subfield splitting
(`TauCeti.Algebra.CentralSimple.Subfield`, `TauCeti.Algebra.CentralSimple.Degree`):

1. **Left primitive `PI`-algebras**:
   - `Algebra.finrank_end_op_and_algEquiv_matrix_of_multilinear` and
     `Algebra.finrank_end_op_and_algEquiv_matrix_of_satisfiesPoly`: any algebra admitting a
     faithful simple left module `M` and satisfying a nonzero polynomial identity of degree
     `≤ d` (or a multilinear identity of degree `1 ≤ m₀ ≤ d` with a coefficient acting
     non-trivially on `M`) has `Module.Finite E M`, `1 ≤ Module.finrank E M`,
     `2 * Module.finrank E M ≤ d`, `A ≃ₐ Module.End E M`, and
     `A ≃ₐ Matrix (Fin (Module.finrank E M)) (Fin (Module.finrank E M)) Eᵐᵒᵖ` (simple Artinian),
     where `E = Module.End A M`.
   - `IsLeftPrimitiveRing.exists_algEquiv_matrix_divisionRing_of_satisfiesPoly`: every left
     primitive `K`-algebra satisfying a nonzero polynomial of degree `≤ d` is simple Artinian and
     isomorphic over `K` to `Matrix (Fin m) (Fin m) D` for a division `K`-algebra `D` with
     `1 ≤ m` and `2 * m ≤ d`.
2. **Central division and simple `PI`-rings**:
   - `DivisionRing.finiteDimensional_center_of_satisfiesPoly` and
     `IsSimpleRing.finiteDimensional_center_of_satisfiesPoly`: every central division `K`-algebra
     (and more generally every simple unital ring `A` over its center `Z = Subring.center A`)
     satisfying a nonzero polynomial of degree `≤ d` is finite-dimensional of dimension `n ^ 2`
     with `1 ≤ n`, `2 * n ≤ d`, and splits as `Matrix (Fin n) (Fin n) (AlgebraicClosure _)` over
     the algebraic closure.
   - `IsSimpleRing.nonempty_algEquiv_matrix_algebraicClosure_of_algEquiv_matrix`: splitting
     corollary over `AlgebraicClosure K` for `A ≃ₐ[K] Matrix (Fin m) (Fin m) D`.
3. **Concrete `[Nontrivial]` witnesses**:
   - `Matrix.satisfiesPoly_fin_two_rat_kaplansky_witness`: `Matrix (Fin 2) (Fin 2) ℚ` satisfies
     `S_4` and no nonzero polynomial identity of degree `≤ 3`.
   - `Module.End.not_isPI_finsupp_rat`: `Module.End ℚ (ℕ →₀ ℚ)` is nontrivial and left primitive,
     yet is not a `PI`-algebra.

## Main declarations

- `Algebra.finrank_end_op_and_algEquiv_matrix_of_multilinear`,
  `Algebra.finrank_end_op_and_algEquiv_matrix_of_satisfiesPoly`,
  `IsLeftPrimitiveRing.exists_algEquiv_matrix_divisionRing_of_satisfiesPoly`,
  `DivisionRing.finiteDimensional_center_of_satisfiesPoly`,
  `IsSimpleRing.finiteDimensional_center_of_satisfiesPoly`,
  `IsSimpleRing.nonempty_algEquiv_matrix_algebraicClosure_of_algEquiv_matrix`.
- `Matrix.satisfiesPoly_fin_two_rat_kaplansky_witness`,
  `Module.End.not_isPI_finsupp_rat`.

## References

* Cao Minh Nam, *Orthogonality of Defect Ideals for Jordan Homomorphisms*, arXiv:2610.17518
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace Algebra

/-! ### 1. Kaplansky's Theorem for Left Primitive and Simple PI-Algebras -/

section KaplanskyPrimitiveAndSimple

private noncomputable def endDivisionAlgEquivMatrixOp (R E M : Type*) [CommSemiring R]
    [DivisionRing E] [Algebra R E] [AddCommGroup M] [Module R M] [Module E M]
    [IsScalarTower R E M] [Module.Finite E M] {m : ℕ} (hm : Module.finrank E M = m) :
    Module.End E M ≃ₐ[R] Matrix (Fin m) (Fin m) Eᵐᵒᵖ :=
  ((Module.finBasisOfFinrankEq E M hm).equivFun.conjAlgEquiv R).trans
    ((endVecAlgEquivMatrixEnd (Fin m) R E E).trans
      (AlgEquiv.moduleEndSelf R (A := E)).symm.mapMatrix)

private theorem exists_linearIndependent_fin_of_le_rank {E M : Type*} [DivisionRing E]
    [AddCommGroup M] [Module E M] {r : ℕ} (hge : (r : Cardinal) ≤ Module.rank E M) :
    ∃ v : Fin r → M, LinearIndependent E v := by
  obtain ⟨s, hcard, hli⟩ := (le_rank_iff_exists_linearIndependent_finset (K := E) (V := M)).mp hge
  let e : Fin r ≃ ↥(s : Set M) := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  exact ⟨fun i ↦ (e i).val, hli.comp e e.injective⟩

/-- **Kaplansky's Theorem for Faithful Simple Modules (general multilinear form)**: if an
`R`-algebra `A` admits a faithful simple left `A`-module `M` and satisfies
`FreeAlgebra.multilinearPoly R c` of degree `1 ≤ m₀ ≤ d` with `algebraMap R (Module.End A M) (c τ)
≠ 0`, then `M` is finite-dimensional over `E = Module.End A M` with `1 ≤ Module.finrank E M`,
`2 * Module.finrank E M ≤ m₀`, `A ≃ₐ[R] Module.End E M`, and
`A ≃ₐ[R] Matrix (Fin (Module.finrank E M)) (Fin (Module.finrank E M)) Eᵐᵒᵖ` (simple Artinian). -/
theorem finrank_end_op_and_algEquiv_matrix_of_multilinear {R A M : Type*} [CommSemiring R]
    [Ring A] [Algebra R A] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [IsSimpleModule A M] [FaithfulSMul A M] {m₀ d : ℕ} (hm₀ : 1 ≤ m₀) (hmd : m₀ ≤ d)
    {c : Equiv.Perm (Fin m₀) → R}
    (hsat : SatisfiesPoly R A (FreeAlgebra.multilinearPoly R c))
    {τ : Equiv.Perm (Fin m₀)} (hcτ : algebraMap R (Module.End A M) (c τ) ≠ 0) :
    let E := Module.End A M
    let _ : DivisionRing E := by classical exact Module.End.instDivisionRing
    Module.Finite E M ∧
      1 ≤ Module.finrank E M ∧
      2 * Module.finrank E M ≤ m₀ ∧
      m₀ ≤ d ∧
      Nonempty (A ≃ₐ[R] Module.End E M) ∧
      Nonempty (A ≃ₐ[R] Matrix (Fin (Module.finrank E M)) (Fin (Module.finrank E M)) Eᵐᵒᵖ) ∧
      IsSimpleRing A ∧ IsArtinianRing A := by
  classical
  let E := Module.End A M
  let _ : DivisionRing E := Module.End.instDivisionRing
  have hM_nt : Nontrivial M := IsSimpleModule.nontrivial A M
  let F := Subfield.center E
  let φ : R →+* F := (algebraMap R E).codRestrict F fun r ↦
    Subfield.mem_center_iff.mpr fun g ↦ (Algebra.commutes r g).symm
  have hφ_ne : φ (c τ) ≠ 0 := fun h0 ↦ hcτ (congrArg Subtype.val h0)
  have hrank_lt : ¬ ((m₀ / 2 + 1 : ℕ) : Cardinal) ≤ Module.rank E M := by
    intro hge
    let r : ℕ := m₀ / 2 + 1
    have hlt_2r : m₀ < 2 * r := by omega
    obtain ⟨v, hv⟩ := exists_linearIndependent_fin_of_le_rank hge
    let N : Fin m₀ → Matrix (Fin r) (Fin r) F := Matrix.staircaseSeq F hlt_2r ∘ ⇑(τ⁻¹)
    choose a ha using fun s : Fin m₀ ↦
      hv.exists_smul_eq (fun j ↦ ∑ i : Fin r, (F.subtype (N s i j)) • v i)
    have hlist_act : ∀ (l : List (Fin m₀)) (j : Fin r),
        ((l.map a).prod) • v j = ∑ i : Fin r, (F.subtype ((l.map N).prod i j)) • v i := by
      intro l; induction l with
      | nil =>
        intro j; simp only [List.map_nil, List.prod_nil, one_smul, Matrix.one_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      | cons s ls ih =>
        intro j; rw [List.map_cons, List.prod_cons, mul_smul, ih j]
        have hsmul_sum : a s • ∑ k : Fin r, (F.subtype ((ls.map N).prod k j)) • v k =
            ∑ k : Fin r, (F.subtype ((ls.map N).prod k j)) • (a s • v k) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ ↦
            (F.subtype ((ls.map N).prod k j)).map_smul (a s) (v k) |>.symm
        rw [hsmul_sum]; simp_rw [ha s, Finset.smul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [List.map_cons, List.prod_cons, Matrix.mul_apply, map_sum F.subtype, Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcomm : F.subtype (N s i k) * F.subtype ((ls.map N).prod k j) =
            F.subtype ((ls.map N).prod k j) * F.subtype (N s i k) :=
          (Subfield.mem_center_iff.mp (N s i k).property (F.subtype ((ls.map N).prod k j))).symm
        rw [smul_smul, ← hcomm, map_mul]
    let j₀ : Fin r := ⟨m₀ / 2, by omega⟩
    let i₀ : Fin r := ⟨0, by omega⟩
    have heval0 : (FreeAlgebra.lift R a (FreeAlgebra.multilinearPoly R c)) • v j₀ = 0 := by
      rw [hsat a, zero_smul]
    rw [FreeAlgebra.lift_multilinearPoly, Finset.sum_smul] at heval0
    have hterm_act : ∀ σ : Equiv.Perm (Fin m₀),
        (c σ • (List.ofFn fun q : Fin m₀ ↦ a (σ q)).prod) • v j₀ =
          ∑ i : Fin r,
            (F.subtype ((φ (c σ) • (List.ofFn fun q : Fin m₀ ↦ N (σ q)).prod) i j₀)) • v i := by
      intro σ
      have hof_a : (List.ofFn fun q : Fin m₀ ↦ a (σ q)) = (List.ofFn σ).map a := by
        rw [List.map_ofFn]; rfl
      have hof_N : (List.ofFn fun q : Fin m₀ ↦ N (σ q)) = (List.ofFn σ).map N := by
        rw [List.map_ofFn]; rfl
      rw [smul_assoc, hof_a, hlist_act, Finset.smul_sum, hof_N]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change c σ • (F.subtype (((List.ofFn σ).map N).prod i j₀)) (v i) =
        (F.subtype (φ (c σ) * ((List.ofFn σ).map N).prod i j₀)) (v i)
      rw [map_mul, mul_apply_eq_comp]
      change c σ • _ = (algebraMap R E (c σ)) _
      rw [Module.algebraMap_end_apply]
    simp_rw [hterm_act] at heval0; rw [Finset.sum_comm] at heval0
    have hsum_mat : ∑ σ : Equiv.Perm (Fin m₀),
        φ (c σ) • (List.ofFn fun q : Fin m₀ ↦ N (σ q)).prod =
          φ (c τ) • Matrix.single i₀ j₀ (1 : F) := by
      have hst : ∀ σ : Equiv.Perm (Fin m₀),
          φ (c σ) • (List.ofFn fun q : Fin m₀ ↦ N (σ q)).prod =
            if σ = τ then φ (c τ) • Matrix.single i₀ j₀ (1 : F) else 0 := fun σ ↦ by
        change φ (c σ) • (List.ofFn fun q : Fin m₀ ↦
          Matrix.staircaseSeq F hlt_2r ((τ⁻¹ * σ) q)).prod = _
        rw [Matrix.prod_ofFn_staircaseSeq F hm₀ hlt_2r (τ⁻¹ * σ)]
        by_cases hστ : σ = τ
        · subst hστ; simp [i₀, j₀]
        · simp [hστ, show τ⁻¹ * σ ≠ 1 by rw [ne_eq, inv_mul_eq_one]; exact Ne.symm hστ]
      simp_rw [hst]; simp
    have hmat_entry : ∀ i : Fin r,
        (∑ σ : Equiv.Perm (Fin m₀),
          (F.subtype ((φ (c σ) • (List.ofFn fun q : Fin m₀ ↦ N (σ q)).prod) i j₀)) • v i) =
          (F.subtype ((φ (c τ) • Matrix.single i₀ j₀ (1 : F)) i j₀)) • v i := fun i ↦ by
      rw [← Finset.sum_smul, ← map_sum F.subtype, ← Matrix.sum_apply, hsum_mat]
    simp_rw [hmat_entry] at heval0
    have hsingle : ∀ i : Fin r,
        (F.subtype ((φ (c τ) • Matrix.single i₀ j₀ (1 : F)) i j₀)) • v i =
          if i = i₀ then F.subtype (φ (c τ)) • v i₀ else 0 := fun i ↦ by
      by_cases hi0 : i = i₀
      · subst hi0; simp
      · simp [Ne.symm hi0, hi0]
    simp_rw [hsingle] at heval0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval0
    exact (smul_eq_zero.mp heval0).elim (fun h0 ↦ hφ_ne (Subtype.ext h0)) (hv.ne_zero i₀)
  have hrank_lt_nat : Module.rank E M < ((m₀ / 2 + 1 : ℕ) : Cardinal) := not_le.mp hrank_lt
  have hfin : Module.Finite E M :=
    (Module.rank_lt_aleph0_iff (R := E) (M := M)).mp (hrank_lt_nat.trans Cardinal.natCast_lt_aleph0)
  have hfin_pos : 1 ≤ Module.finrank E M := Module.finrank_pos
  have hfin_bound : 2 * Module.finrank E M ≤ m₀ := by
    have hcast : ((Module.finrank E M : ℕ) : Cardinal) < ((m₀ / 2 + 1 : ℕ) : Cardinal) := by
      rwa [Module.finrank_eq_rank E M]
    have hlt_nat : Module.finrank E M < m₀ / 2 + 1 := Nat.cast_lt.mp hcast
    omega
  let eEnd : A ≃ₐ[R] Module.End E M := TauCeti.algEquivEndEnd A M R
  let eAMat : A ≃ₐ[R] Matrix (Fin (Module.finrank E M)) (Fin (Module.finrank E M)) Eᵐᵒᵖ :=
    eEnd.trans (endDivisionAlgEquivMatrixOp R E M rfl)
  have : Nonempty (Fin (Module.finrank E M)) := ⟨⟨0, hfin_pos⟩⟩
  have hSimple : IsSimpleRing A := IsSimpleRing.of_ringEquiv eAMat.symm.toRingEquiv inferInstance
  have hArt : IsArtinianRing A := eAMat.symm.surjective.isArtinianRing
  exact ⟨hfin, hfin_pos, hfin_bound, hmd, ⟨eEnd⟩, ⟨eAMat⟩, hSimple, hArt⟩

/-- **Kaplansky's Theorem for Faithful Simple Modules over a Field**. -/
theorem finrank_end_op_and_algEquiv_matrix_of_satisfiesPoly {K X A M : Type*} [Field K] [Ring A]
    [Algebra K A] [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    [IsSimpleModule A M] [FaithfulSMul A M] {d : ℕ} {f : FreeAlgebra K X} (hf : f ≠ 0)
    (hd : f.totalDegree ≤ d) (hsat : SatisfiesPoly K A f) :
    let E := Module.End A M
    let _ : DivisionRing E := by classical exact Module.End.instDivisionRing
    Module.Finite E M ∧
      1 ≤ Module.finrank E M ∧
      2 * Module.finrank E M ≤ d ∧
      Nonempty (A ≃ₐ[K] Module.End E M) ∧
      Nonempty (A ≃ₐ[K] Matrix (Fin (Module.finrank E M)) (Fin (Module.finrank E M)) Eᵐᵒᵖ) ∧
      IsSimpleRing A ∧ IsArtinianRing A := by
  have : Nontrivial M := IsSimpleModule.nontrivial A M
  have hA_nt : Nontrivial A := ⟨⟨0, 1, fun h01 ↦ by
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    exact hm (by rw [← one_smul A m, ← h01, zero_smul])⟩⟩
  obtain ⟨⟨c, hc1, hsat_c⟩, _, hnt⟩ := exists_multilinear_satisfiesPoly_of_ne_zero hf hd hsat
  have hc1_ne : algebraMap K (Module.End A M) (c 1) ≠ 0 := by rw [hc1, map_one]; exact one_ne_zero
  obtain ⟨hfin, hpos, h2m, _, he1, he2, hS, hArt⟩ :=
    finrank_end_op_and_algEquiv_matrix_of_multilinear (M := M) (hnt hA_nt).1 hd hsat_c hc1_ne
  exact ⟨hfin, hpos, h2m.trans hd, he1, he2, hS, hArt⟩

/-- **Kaplansky's Theorem for Left Primitive PI-Algebras**. -/
theorem _root_.IsLeftPrimitiveRing.exists_algEquiv_matrix_divisionRing_of_satisfiesPoly
    {K X : Type*} {A : Type u} [Field K] [Ring A] [Algebra K A] [IsLeftPrimitiveRing A]
    {d : ℕ} {f : FreeAlgebra K X} (hf : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hsat : SatisfiesPoly K A f) :
    IsSimpleRing A ∧ IsArtinianRing A ∧
      ∃ (m : ℕ) (D : Type u) (_ : DivisionRing D) (_ : Algebra K D),
        1 ≤ m ∧ 2 * m ≤ d ∧ Nonempty (A ≃ₐ[K] Matrix (Fin m) (Fin m) D) := by
  classical
  obtain ⟨M, hM_max, hM_core⟩ :=
    (isLeftPrimitiveRing_iff_exists_isMaximal_forall_mul_mem (R := A)).mp inferInstance
  let N := A ⧸ M
  have : IsSimpleModule A N := isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hM_max)
  have : FaithfulSMul A N := by
    rw [← Module.annihilator_eq_bot, Submodule.eq_bot_iff]
    intro r hr
    refine hM_core r fun x ↦ (Submodule.Quotient.mk_eq_zero M).mp
      (Module.mem_annihilator.mp hr (Submodule.Quotient.mk x))
  obtain ⟨_, hpos, h2m, _, ⟨eMat⟩, hSimple, hArt⟩ :=
    finrank_end_op_and_algEquiv_matrix_of_satisfiesPoly (M := N) hf hd hsat
  exact ⟨hSimple, hArt, Module.finrank (Module.End A N) N, (Module.End A N)ᵐᵒᵖ,
    inferInstance, inferInstance, hpos, h2m, ⟨eMat⟩⟩

private theorem exists_maximal_commutative_subfield (D : Type u) [DivisionRing D] :
    ∃ L : Subfield D, Subfield.center D ≤ L ∧ (∀ a ∈ L, ∀ b ∈ L, a * b = b * a) ∧
      Subfield.centralizer (L : Set D) = L := by
  let S : Set (Subfield D) :=
    {L : Subfield D | Subfield.center D ≤ L ∧ ∀ a ∈ L, ∀ b ∈ L, a * b = b * a}
  have hcenter_mem : Subfield.center D ∈ S :=
    ⟨le_rfl, fun _ ha _ _ ↦ (Subfield.mem_center_iff.mp ha _).symm⟩
  obtain ⟨L, _, hLmax⟩ := zorn_le_nonempty₀ S (fun c hcS hchain y hy ↦ by
    refine ⟨sSup c, ⟨le_trans (hcS hy).1 (le_sSup hy), fun a ha b hb ↦ ?_⟩, fun _ hz ↦ le_sSup hz⟩
    rw [Subfield.mem_sSup_of_directedOn ⟨y, hy⟩ hchain.directedOn] at ha hb
    rcases ha with ⟨La, hLa, haL⟩; rcases hb with ⟨Lb, hLb, hbL⟩
    rcases hchain.total hLa hLb with hab | hba
    · exact (hcS hLb).2 a (hab haL) b hbL
    · exact (hcS hLa).2 a haL b (hba hbL))
    (Subfield.center D) hcenter_mem
  have hL_S : L ∈ S := hLmax.prop
  refine ⟨L, hL_S.1, hL_S.2, le_antisymm ?_
    (fun _ hx ↦ Subfield.mem_centralizer_iff.mpr fun _ hg ↦ hL_S.2 _ hg _ hx)⟩
  intro c hc
  let L' : Subfield D := Subfield.closure (insert c (L : Set D))
  have hsub_cent : insert c (L : Set D) ⊆ (Subfield.centralizer (insert c (L : Set D)) : Set D) :=
    fun a ha ↦ Subfield.mem_centralizer_iff.mpr fun b hb ↦ by
      rcases Set.mem_insert_iff.mp ha with rfl | haL <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbL
      · rfl
      · exact Subfield.mem_centralizer_iff.mp hc b hbL
      · exact (Subfield.mem_centralizer_iff.mp hc a haL).symm
      · exact hL_S.2 b hbL a haL
  have hL'_le_cent : L' ≤ Subfield.centralizer (insert c (L : Set D)) :=
    Subfield.closure_le.mpr hsub_cent
  have hsub_cent2 : insert c (L : Set D) ⊆ (Subfield.centralizer (L' : Set D) : Set D) :=
    fun a ha ↦ Subfield.mem_centralizer_iff.mpr fun b hb ↦
      (Subfield.mem_centralizer_iff.mp (hL'_le_cent hb) a ha).symm
  have hL'_comm : ∀ a ∈ L', ∀ b ∈ L', a * b = b * a := fun a ha b hb ↦
    (Subfield.mem_centralizer_iff.mp (Subfield.closure_le.mpr hsub_cent2 ha) b hb).symm
  have hLL' : L ≤ L' := fun _ hx ↦ Subfield.subset_closure (Set.mem_insert_of_mem c hx)
  have hEq : L' = L := le_antisymm (hLmax.le_of_ge ⟨le_trans hL_S.1 hLL', hL'_comm⟩ hLL') hLL'
  exact hEq ▸ Subfield.subset_closure (Set.mem_insert c _)

/-- **Kaplansky's Theorem for Central Division PI-Algebras**. -/
theorem _root_.DivisionRing.finiteDimensional_center_of_satisfiesPoly
    {K X : Type*} {D : Type u} [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] {d : ℕ} {f : FreeAlgebra K X} (hf : f ≠ 0)
    (hd : f.totalDegree ≤ d) (hsat : SatisfiesPoly K D f) :
    FiniteDimensional K D ∧
      1 ≤ TauCeti.Algebra.deg K D ∧
      Module.finrank K D = TauCeti.Algebra.deg K D ^ 2 ∧
      2 * TauCeti.Algebra.deg K D ≤ d ∧
      Nonempty (AlgebraicClosure K ⊗[K] D ≃ₐ[AlgebraicClosure K]
        Matrix (Fin (TauCeti.Algebra.deg K D)) (Fin (TauCeti.Algebra.deg K D))
          (AlgebraicClosure K)) := by
  obtain ⟨⟨c, hc1, hsat_c⟩, _, hnt⟩ := exists_multilinear_satisfiesPoly_of_ne_zero hf hd hsat
  have hm₀ : 1 ≤ f.totalDegree := (hnt inferInstance).1
  have hm_le_d : f.totalDegree ≤ d := hd
  obtain ⟨L, hZL, hLcomm, hLcent⟩ := exists_maximal_commutative_subfield D
  let _ : Field L :=
    { __ := L.toDivisionRing, mul_comm := fun a b ↦ Subtype.ext (hLcomm a a.property b b.property) }
  let ιK : K →+* L := (algebraMap K D).codRestrict L fun k ↦
    hZL (Subfield.mem_center_iff.mpr fun g ↦ (Algebra.commutes k g).symm)
  let _ : Algebra K L := ιK.toAlgebra
  let embL : L →ₐ[K] D := { toRingHom := L.subtype, commutes' := fun _ ↦ rfl }
  let V := TauCeti.BaseChangeModule embL
  let B := L ⊗[K] D
  have : FaithfulSMul B V := TauCeti.faithfulSMul_of_isSimpleRing
  have hV_simple : IsSimpleModule B V := by
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨inferInstance, fun v hv w ↦ ?_⟩
    let vD : D := (TauCeti.BaseChangeModule.of embL).symm v
    let wD : D := (TauCeti.BaseChangeModule.of embL).symm w
    have hvD : vD ≠ 0 := fun h0 ↦ hv <| by
      rw [← (TauCeti.BaseChangeModule.of embL).apply_symm_apply v]
      change (TauCeti.BaseChangeModule.of embL) vD = 0; rw [h0, map_zero]
    refine ⟨(1 : L) ⊗ₜ[K] (wD * vD⁻¹), ?_⟩
    change ((1 : L) ⊗ₜ[K] (wD * vD⁻¹) : B) • v = w
    rw [← (TauCeti.BaseChangeModule.of embL).apply_symm_apply v,
      ← (TauCeti.BaseChangeModule.of embL).apply_symm_apply w,
      TauCeti.BaseChangeModule.smul_of, map_one, mul_one]
    change TauCeti.BaseChangeModule.of embL (wD * vD⁻¹ * vD) =
      TauCeti.BaseChangeModule.of embL wD
    rw [mul_assoc, inv_mul_cancel₀ hvD, mul_one]
  have hEnd_surj : ∀ ψ : Module.End B V, ∃ l : L, ψ = algebraMap L (Module.End B V) l := fun ψ ↦ by
    let c₀ : D := (TauCeti.BaseChangeModule.of embL).symm (ψ (TauCeti.BaseChangeModule.of embL 1))
    have hc₀_of : TauCeti.BaseChangeModule.of embL c₀ = ψ (TauCeti.BaseChangeModule.of embL 1) :=
      (TauCeti.BaseChangeModule.of embL).apply_symm_apply _
    have hψ_val : ∀ x : D,
        ψ (TauCeti.BaseChangeModule.of embL x) = TauCeti.BaseChangeModule.of embL (x * c₀) := by
      intro x
      have hx1 : TauCeti.BaseChangeModule.of embL x =
          ((1 : L) ⊗ₜ[K] x : B) • TauCeti.BaseChangeModule.of embL 1 := by
        rw [TauCeti.BaseChangeModule.smul_of, mul_one, map_one, mul_one]
      rw [hx1, ψ.map_smul, ← hc₀_of, TauCeti.BaseChangeModule.smul_of, map_one, mul_one]
    have hc₀_cent : c₀ ∈ Subfield.centralizer (L : Set D) := by
      rw [Subfield.mem_centralizer_iff]; intro g hg
      let lg : L := ⟨g, hg⟩
      have h1 := ψ.map_smul ((lg ⊗ₜ[K] (1 : D)) : B) (TauCeti.BaseChangeModule.of embL 1)
      rw [TauCeti.BaseChangeModule.smul_of, one_mul, one_mul, hψ_val, hψ_val,
        TauCeti.BaseChangeModule.smul_of, one_mul] at h1
      have h2 := (TauCeti.BaseChangeModule.of embL).injective h1
      rw [one_mul] at h2; exact h2
    rw [hLcent] at hc₀_cent
    refine ⟨⟨c₀, hc₀_cent⟩, LinearMap.ext fun x ↦ ?_⟩
    rw [← (TauCeti.BaseChangeModule.of embL).apply_symm_apply x, hψ_val,
      Module.algebraMap_end_apply, TauCeti.BaseChangeModule.lsmul_of]; rfl
  have hB_sat : SatisfiesPoly L B (FreeAlgebra.multilinearPoly L (algebraMap K L ∘ c)) :=
    (hsat_c.baseChange_algebra_of_multilinear L).1
  have hc1_B : algebraMap L (Module.End B V) ((algebraMap K L ∘ c) 1) ≠ 0 := by
    rw [Function.comp_apply, hc1, map_one, map_one]; exact one_ne_zero
  obtain ⟨hfin_EV, _, _, _, _, _, _, _⟩ :=
    finrank_end_op_and_algEquiv_matrix_of_multilinear (R := L) (A := B) (M := V)
      hm₀ hm_le_d hB_sat hc1_B
  have hfin_LV : FiniteDimensional L V := by
    obtain ⟨s, hs⟩ := hfin_EV.fg_top
    have hle : (⊤ : Submodule L V) ≤ Submodule.span L (s : Set V) := fun x _ ↦ by
      have hx_mem : x ∈ Submodule.span (Module.End B V) (s : Set V) := hs ▸ Submodule.mem_top
      exact Submodule.span_induction (p := fun z _ ↦ z ∈ Submodule.span L (s : Set V))
        (fun _ hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
        (fun _ _ _ _ ↦ Submodule.add_mem _)
        (fun ψ y _ hy ↦ by
          obtain ⟨l, rfl⟩ := hEnd_surj ψ
          change (algebraMap L (Module.End B V) l) y ∈ Submodule.span L (s : Set V)
          rw [Module.algebraMap_end_apply]; exact Submodule.smul_mem _ l hy)
        hx_mem
    exact ⟨⟨s, top_unique hle⟩⟩
  have hfin_LB : FiniteDimensional L B :=
    Module.Finite.of_injective (TauCeti.BaseChangeModule.toEndL embL).toLinearMap
      (TauCeti.BaseChangeModule.toEndL_injective embL)
  have hfin_KD : FiniteDimensional K D := by
    by_contra hinf
    have h0B : Module.finrank L B = 0 := by
      rw [Module.finrank_baseChange, Module.finrank_of_not_finite hinf]
    exact (Module.finrank_pos (R := L) (M := B)).ne' h0B
  obtain ⟨eSplit⟩ :=
    IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed K (AlgebraicClosure K) D
  have hMat_sat : SatisfiesPoly (AlgebraicClosure K)
      (Matrix (Fin (TauCeti.Algebra.deg K D)) (Fin (TauCeti.Algebra.deg K D)) (AlgebraicClosure K))
      (FreeAlgebra.multilinearPoly (AlgebraicClosure K) (algebraMap K (AlgebraicClosure K) ∘ c)) :=
    eSplit.satisfiesPoly_iff.mp (hsat_c.baseChange_algebra_of_multilinear (AlgebraicClosure K)).1
  have h2n : 2 * TauCeti.Algebra.deg K D ≤ d := by
    by_contra hlt; push Not at hlt
    have hlt_deg : f.totalDegree < 2 * TauCeti.Algebra.deg K D := by omega
    have hzero := Matrix.multilinear_eq_zero_imp_coeff_eq_zero hm₀ hlt_deg
      (c := algebraMap K (AlgebraicClosure K) ∘ c)
      (fun M ↦ by simpa [FreeAlgebra.lift_multilinearPoly] using hMat_sat M) 1
    rw [Function.comp_apply, hc1, map_one] at hzero; exact one_ne_zero hzero
  exact ⟨hfin_KD, TauCeti.Algebra.deg_pos K D, (TauCeti.Algebra.deg_sq K D).symm, h2n, ⟨eSplit⟩⟩

/-- **Kaplansky's Structure Theorem for Simple PI-Rings**. -/
theorem _root_.IsSimpleRing.finiteDimensional_center_of_satisfiesPoly
    {X : Type*} {A : Type u} [Ring A] [IsSimpleRing A] {d : ℕ}
    {f : FreeAlgebra (Subring.center A) X} (hf : f ≠ 0) (hd : f.totalDegree ≤ d)
    (hsat : SatisfiesPoly (Subring.center A) A f) :
    let _ : Field (Subring.center A) := (IsSimpleRing.isField_center A).toField
    have _ : Algebra.IsCentral (Subring.center A) A :=
      ⟨fun x hx ↦ ⟨⟨x, Subring.mem_center_iff.mpr fun g ↦
        Subalgebra.mem_center_iff.mp hx g⟩, rfl⟩⟩
    FiniteDimensional (Subring.center A) A ∧
      1 ≤ TauCeti.Algebra.deg (Subring.center A) A ∧
      Module.finrank (Subring.center A) A = TauCeti.Algebra.deg (Subring.center A) A ^ 2 ∧
      2 * TauCeti.Algebra.deg (Subring.center A) A ≤ d ∧
      Nonempty (AlgebraicClosure (Subring.center A) ⊗[Subring.center A] A ≃ₐ[AlgebraicClosure
        (Subring.center A)]
          Matrix (Fin (TauCeti.Algebra.deg (Subring.center A) A))
            (Fin (TauCeti.Algebra.deg (Subring.center A) A))
            (AlgebraicClosure (Subring.center A))) := by
  let Z := Subring.center A
  let _ : Field Z := (IsSimpleRing.isField_center A).toField
  have hZ_cent : Algebra.IsCentral Z A :=
    ⟨fun x hx ↦ ⟨⟨x, Subring.mem_center_iff.mpr fun g ↦
      Subalgebra.mem_center_iff.mp hx g⟩, rfl⟩⟩
  obtain ⟨_, _, m, D, hD_div, hD_alg, hm_pos, _, ⟨eAD⟩⟩ :=
    IsLeftPrimitiveRing.exists_algEquiv_matrix_divisionRing_of_satisfiesPoly (K := Z) hf hd hsat
  let _ : DivisionRing D := hD_div
  let _ : Algebra Z D := hD_alg
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hMat_cent : Algebra.IsCentral Z (Matrix (Fin m) (Fin m) D) :=
    Algebra.IsCentral.of_algEquiv Z A _ eAD
  have hD_cent : Algebra.IsCentral Z D := Algebra.IsCentral.of_matrix Z D (Fin m)
  have hscal_inj : Function.Injective
      (Matrix.scalarAlgHom (Fin m) Z : D →ₐ[Z] Matrix (Fin m) (Fin m) D) :=
    fun _ _ h ↦ Matrix.scalar_inj.mp (by simpa only [Matrix.scalarAlgHom_apply] using h)
  have hsat_D : SatisfiesPoly Z D f :=
    (eAD.satisfiesPoly_iff.mp hsat).of_injective _ hscal_inj
  obtain ⟨hfin_D, _, _, _, _⟩ :=
    DivisionRing.finiteDimensional_center_of_satisfiesPoly (K := Z) (D := D) hf hd hsat_D
  have hfin_A : FiniteDimensional Z A := Module.Finite.equiv eAD.symm.toLinearEquiv
  obtain ⟨⟨c, hc1, hsat_c⟩, _, hnt⟩ := exists_multilinear_satisfiesPoly_of_ne_zero hf hd hsat
  have hm₀ : 1 ≤ f.totalDegree := (hnt inferInstance).1
  obtain ⟨eSplit⟩ :=
    IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed Z (AlgebraicClosure Z) A
  have hMat_sat : SatisfiesPoly (AlgebraicClosure Z)
      (Matrix (Fin (TauCeti.Algebra.deg Z A)) (Fin (TauCeti.Algebra.deg Z A)) (AlgebraicClosure Z))
      (FreeAlgebra.multilinearPoly (AlgebraicClosure Z) (algebraMap Z (AlgebraicClosure Z) ∘ c)) :=
    eSplit.satisfiesPoly_iff.mp (hsat_c.baseChange_algebra_of_multilinear (AlgebraicClosure Z)).1
  have h2n : 2 * TauCeti.Algebra.deg Z A ≤ d := by
    by_contra hlt; push Not at hlt
    have hlt_deg : f.totalDegree < 2 * TauCeti.Algebra.deg Z A := by omega
    have hzero := Matrix.multilinear_eq_zero_imp_coeff_eq_zero hm₀ hlt_deg
      (c := algebraMap Z (AlgebraicClosure Z) ∘ c)
      (fun M ↦ by simpa [FreeAlgebra.lift_multilinearPoly] using hMat_sat M) 1
    rw [Function.comp_apply, hc1, map_one] at hzero; exact one_ne_zero hzero
  exact ⟨hfin_A, TauCeti.Algebra.deg_pos Z A, (TauCeti.Algebra.deg_sq Z A).symm, h2n, ⟨eSplit⟩⟩

/-- Splitting corollary over `AlgebraicClosure K` for a simple `K`-algebra presented as
`A ≃ₐ[K] Matrix (Fin m) (Fin m) D` over a finite-dimensional central division `K`-algebra `D`. -/
theorem _root_.IsSimpleRing.nonempty_algEquiv_matrix_algebraicClosure_of_algEquiv_matrix
    {K : Type*} {A D : Type u} [Field K] [Ring A] [Algebra K A] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] {m : ℕ} (hm : 1 ≤ m)
    (e : A ≃ₐ[K] Matrix (Fin m) (Fin m) D) :
    Nonempty (AlgebraicClosure K ⊗[K] A ≃ₐ[AlgebraicClosure K]
      Matrix (Fin (m * TauCeti.Algebra.deg K D)) (Fin (m * TauCeti.Algebra.deg K D))
        (AlgebraicClosure K)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : IsSimpleRing (Matrix (Fin m) (Fin m) D) := inferInstance
  have : IsSimpleRing A := IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance
  have : Algebra.IsCentral K (Matrix (Fin m) (Fin m) D) := inferInstance
  have : Algebra.IsCentral K A := Algebra.IsCentral.of_algEquiv K _ A e.symm
  have : FiniteDimensional K A := Module.Finite.equiv e.symm.toLinearEquiv
  have hdeg : TauCeti.Algebra.deg K A = m * TauCeti.Algebra.deg K D :=
    TauCeti.Algebra.deg_eq_mul_deg_of_algEquiv_matrix e
  obtain ⟨eSplit⟩ :=
    IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed K (AlgebraicClosure K) A
  exact ⟨eSplit.trans (Matrix.reindexAlgEquiv _ _ (finCongr hdeg))⟩

end KaplanskyPrimitiveAndSimple

end Algebra

/-! ### 2. Concrete `[Nontrivial]` Witnesses -/

/-- Positive `[Nontrivial]` witness for Kaplansky's theorem: `Matrix (Fin 2) (Fin 2) ℚ` satisfies
`FreeAlgebra.standardPoly ℚ 4` and no nonzero polynomial identity of total degree `≤ 3`. -/
theorem Matrix.satisfiesPoly_fin_two_rat_kaplansky_witness :
    Nontrivial (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsSimpleRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      Module.finrank ℚ (Matrix (Fin 2) (Fin 2) ℚ) = 4 ∧
      Algebra.SatisfiesPoly ℚ (Matrix (Fin 2) (Fin 2) ℚ) (FreeAlgebra.standardPoly ℚ 4) ∧
      ∀ f : FreeAlgebra ℚ ℕ, f ≠ 0 → f.totalDegree ≤ 3 →
        ¬ Algebra.SatisfiesPoly ℚ (Matrix (Fin 2) (Fin 2) ℚ) f := by
  refine ⟨inferInstance, inferInstance, by simp [Module.finrank_matrix],
    PaperLib.Matrix.satisfiesPoly_standardPoly_two_mul ℚ 2, fun f hf hd hsat ↦ ?_⟩
  obtain ⟨⟨c, hc1, hsat_c⟩, _, hnt⟩ :=
    Algebra.exists_multilinear_satisfiesPoly_of_ne_zero hf hd hsat
  have hm1 : 1 ≤ f.totalDegree := (hnt inferInstance).1
  have h0 := Matrix.multilinear_eq_zero_imp_coeff_eq_zero hm1 (by omega : f.totalDegree < 2 * 2)
    (fun M ↦ by simpa [FreeAlgebra.lift_multilinearPoly] using hsat_c M) 1
  exact one_ne_zero (hc1.symm.trans h0)

/-- Negative `[Nontrivial]` witness: `Module.End ℚ (ℕ →₀ ℚ)` is nontrivial and left primitive,
yet is **not** a `PI`-algebra. -/
theorem Module.End.not_isPI_finsupp_rat :
    Nontrivial (Module.End ℚ (ℕ →₀ ℚ)) ∧
      IsLeftPrimitiveRing (Module.End ℚ (ℕ →₀ ℚ)) ∧
      ¬ Algebra.IsPI ℚ (Module.End ℚ (ℕ →₀ ℚ)) := by
  obtain ⟨hnt, hprim, _, _, hnot_simple⟩ :=
    Module.End.isLeftPrimitiveRing_and_not_isSimpleRing_finsupp_rat
  refine ⟨hnt, hprim, fun hPI ↦ ?_⟩
  obtain ⟨f, hf_ne, hsat⟩ := Algebra.isPI_iff_exists_ne_zero.mp hPI
  obtain ⟨hsimple, _, _⟩ :=
    IsLeftPrimitiveRing.exists_algEquiv_matrix_divisionRing_of_satisfiesPoly hf_ne le_rfl hsat
  exact hnot_simple hsimple
