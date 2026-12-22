module

public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import Mathlib.Data.Finset.Pairwise
public import TauCeti.InformationTheory.Coding.Matrix

import TauCeti.InformationTheory.Coding.InformationSet

/-!
# Stabilizer Code Cleaning, CSS Codes, Coset Singleton Bound, and Witnesses

This module proves the Bravyi–Terhal cleaning lemma and generator-separated multi-region
correctability for stabilizer codes, develops Calderbank–Shor–Steane (CSS) quantum codes and their
directional coset distance formula, proves the information-set coset Singleton bound, constructs
block-diagonal replicated CSS codes, and verifies the concrete $[[4, 2, 2]]$ and $[[2, 0, \infty]]$
benchmark witnesses.

## Main declarations

* `InformationTheory.Coding.StabilizerCode.ofIsotropicSubspace`,
  `InformationTheory.Coding.StabilizerCode.ofSymplecticMatrix`,
  `InformationTheory.Coding.StabilizerCode.exists_mul_mem_disjoint_support_of_isCorrectable`,
  `InformationTheory.Coding.StabilizerCode.isCorrectable_biUnion_of_generator_separated`.
* `InformationTheory.Coding.CSSCode`,
  `InformationTheory.Coding.CSSCode.exists_mem_notMem_hammingNorm_le`,
  `InformationTheory.Coding.CSSCode.toStabilizerCode`,
  `InformationTheory.Coding.CSSCode.stabilizer_toStabilizerCode_eq_closure`,
  `InformationTheory.Coding.CSSCode.numLogicalQubits_toStabilizerCode`,
  `InformationTheory.Coding.CSSCode.distX`, `InformationTheory.Coding.CSSCode.distZ`,
  `InformationTheory.Coding.CSSCode.minDist_toStabilizerCode`,
  `InformationTheory.Coding.CSSCode.distX_le_rank_add_one`,
  `InformationTheory.Coding.CSSCode.distZ_le_rank_add_one`,
  `InformationTheory.Coding.CSSCode.minDist_le_min_rank_add_one`,
  `InformationTheory.Coding.CSSCode.replicate`,
  `InformationTheory.Coding.CSSCode.numLogicalQubits_replicate`,
  `InformationTheory.Coding.CSSCode.minDistENat_replicate`,
  `InformationTheory.Coding.CSSCode.minDist_replicate`,
  `InformationTheory.Coding.CSSCode.fourTwoTwo`,
  `InformationTheory.Coding.CSSCode.bellState`.

## References

* François Arnault, Philippe Gaborit, Wouter Rozendaal, Nicolas Saussay, Gilles Zémor, *A
  Variant of the Bravyi–Terhal Bound for Arbitrary Boundary Conditions*, arXiv:2502.04995 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Matrix Submodule
open scoped BigOperators

namespace InformationTheory.Coding

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private lemma zmod_two_add_self (a : ZMod 2) : a + a = 0 := by revert a; decide

private lemma fun_zmod_two_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 :=
  funext fun q ↦ zmod_two_add_self (x q)

private lemma symplectic_add_self {ι : Type*} (v : ι → ZMod 2 × ZMod 2) : v + v = 0 := by
  ext q <;> exact (by decide : ∀ a : ZMod 2, a + a = 0) _

namespace StabilizerCode

section OrthHelper
variable {ι : Type*} [Fintype ι]
private lemma orthogonal_inf_symplecticBilin
    (A B : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2)) :
    PauliOp.symplecticBilin.orthogonal (A ⊓ B) =
      PauliOp.symplecticBilin.orthogonal A ⊔ PauliOp.symplecticBilin.orthogonal B := by
  have hnd := PauliOp.nondegenerate_symplecticBilin (ι := ι)
  have hrefl := PauliOp.isRefl_symplecticBilin (ι := ι)
  have hsup :
      PauliOp.symplecticBilin.orthogonal
          (PauliOp.symplecticBilin.orthogonal A ⊔ PauliOp.symplecticBilin.orthogonal B) =
        A ⊓ B := by
    have h1 :
        PauliOp.symplecticBilin.orthogonal
            (PauliOp.symplecticBilin.orthogonal A ⊔ PauliOp.symplecticBilin.orthogonal B) =
          PauliOp.symplecticBilin.orthogonal (PauliOp.symplecticBilin.orthogonal A) ⊓
            PauliOp.symplecticBilin.orthogonal (PauliOp.symplecticBilin.orthogonal B) := by
      ext x
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
      refine ⟨fun h ↦ ⟨fun u hu ↦ h u (Submodule.mem_sup_left hu),
        fun v hv ↦ h v (Submodule.mem_sup_right hv)⟩, fun ⟨hA, hB⟩ w hw ↦ ?_⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
      simp only [map_add, LinearMap.add_apply, hA u hu, hB v hv, add_zero]
    rw [h1, PauliOp.symplecticBilin.orthogonal_orthogonal hnd hrefl,
      PauliOp.symplecticBilin.orthogonal_orthogonal hnd hrefl]
  rw [← hsup, PauliOp.symplecticBilin.orthogonal_orthogonal hnd hrefl]

private lemma listOfFn_prod_zero :
    ∀ {r : ℕ} (g : Fin r → PauliOp ι),
      (List.ofFn fun i ↦ if (0 : Fin r → ZMod 2) i = 0 then 1 else g i).prod = 1
  | 0, _ => rfl
  | r + 1, g => by
    simp only [List.ofFn_succ, List.prod_cons, Pi.zero_apply, ↓reduceIte, one_mul]
    exact listOfFn_prod_zero (fun i : Fin r ↦ g i.succ)

private lemma commute_listOfFn_prod :
    ∀ {r : ℕ} {g : Fin r → PauliOp ι} {Q : PauliOp ι},
      (∀ i, Commute (g i) Q) → ∀ c : Fin r → ZMod 2,
        Commute (List.ofFn fun i ↦ if c i = 0 then 1 else g i).prod Q
  | 0, _, _, _, _ => Commute.one_left _
  | r + 1, g, Q, hQ, c => by
    rw [List.ofFn_succ, List.prod_cons]
    refine Commute.mul_left ?_
      (commute_listOfFn_prod (fun i : Fin r ↦ hQ i.succ) (fun i : Fin r ↦ c i.succ))
    by_cases hc : c 0 = 0 <;> simp [hc, hQ 0]

private lemma listOfFn_prod_add :
    ∀ {r : ℕ} {g : Fin r → PauliOp ι},
      (∀ i j, Commute (g i) (g j)) → (∀ i, g i * g i = 1) →
      ∀ c d : Fin r → ZMod 2,
        (List.ofFn fun i ↦ if (c + d) i = 0 then 1 else g i).prod =
          (List.ofFn fun i ↦ if c i = 0 then 1 else g i).prod *
            (List.ofFn fun i ↦ if d i = 0 then 1 else g i).prod
  | 0, _, _, _, _, _ => by simp
  | r + 1, g, hcomm, hsq, c, d => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      List.ofFn_succ, List.prod_cons]
    have ih := listOfFn_prod_add (g := fun i : Fin r ↦ g i.succ)
      (fun i j ↦ hcomm i.succ j.succ) (fun i ↦ hsq i.succ)
      (fun i : Fin r ↦ c i.succ) (fun i : Fin r ↦ d i.succ)
    dsimp only [Pi.add_apply] at ih ⊢; rw [ih]
    have hstep : (if c 0 + d 0 = 0 then 1 else g 0) =
        (if c 0 = 0 then 1 else g 0) * (if d 0 = 0 then 1 else g 0) := by
      rcases zmod2_cases (c 0) with hc | hc <;> rcases zmod2_cases (d 0) with hd | hd <;>
        simp [hc, hd, zmod_two_add_self, hsq 0]
    have hcomm_tail :
        Commute (List.ofFn fun i : Fin r ↦ if c i.succ = 0 then 1 else g i.succ).prod
          (if d 0 = 0 then 1 else g 0) := by
      refine commute_listOfFn_prod (g := fun i : Fin r ↦ g i.succ) (fun i ↦ ?_) _
      by_cases hd0 : d 0 = 0 <;> simp [hd0, hcomm i.succ 0]
    rw [hstep, mul_assoc, ← mul_assoc (if d 0 = 0 then 1 else g 0), hcomm_tail.symm.eq]
    simp only [mul_assoc]

private lemma symplecticVec_listOfFn_prod :
    ∀ {r : ℕ} (b : Fin r → (ι → ZMod 2 × ZMod 2)) (c : Fin r → ZMod 2),
      (List.ofFn fun i ↦ if c i = 0 then 1 else PauliOp.ofLocalFactors 0 (b i)).prod.symplecticVec =
        ∑ i : Fin r, c i • b i
  | 0, _, _ => by simp
  | r + 1, b, c => by
    rw [List.ofFn_succ, List.prod_cons, PauliOp.symplecticVec_mul,
      symplecticVec_listOfFn_prod (fun i : Fin r ↦ b i.succ) (fun i : Fin r ↦ c i.succ),
      Fin.sum_univ_succ]
    rcases zmod2_cases (c 0) with hc | hc <;> simp [hc]

private lemma commute_basis_ofLocalFactors (W : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2))
    (hW : ∀ u ∈ W, ∀ v ∈ W, PauliOp.symplecticInner u v = 0)
    (i j : Fin (Module.finrank (ZMod 2) W)) :
    Commute (PauliOp.ofLocalFactors 0 (Module.finBasis (ZMod 2) W i : ι → ZMod 2 × ZMod 2))
      (PauliOp.ofLocalFactors 0 (Module.finBasis (ZMod 2) W j : ι → ZMod 2 × ZMod 2)) := by
  rw [PauliOp.commute_iff_symplecticInner_eq_zero]
  simpa using hW _ (Module.finBasis (ZMod 2) W i).property _ (Module.finBasis (ZMod 2) W j).property

end OrthHelper

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Construct a `StabilizerCode ι` from any isotropic subspace `W ≤ (ι → ZMod 2 × ZMod 2)`. -/
def ofIsotropicSubspace (W : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2))
    (hW : ∀ u ∈ W, ∀ v ∈ W, PauliOp.symplecticInner u v = 0) : StabilizerCode ι where
  stabilizer :=
    { carrier := Set.range fun c : Fin (Module.finrank (ZMod 2) W) → ZMod 2 ↦
        (List.ofFn fun i ↦ if c i = 0 then 1 else
          PauliOp.ofLocalFactors 0 (Module.finBasis (ZMod 2) W i : ι → ZMod 2 × ZMod 2)).prod
      mul_mem' := by
        rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
        exact ⟨c + d, listOfFn_prod_add (commute_basis_ofLocalFactors W hW)
          (fun _ ↦ PauliOp.ofLocalFactors_zero_mul_self _) c d⟩
      one_mem' := by exact ⟨0, listOfFn_prod_zero _⟩
      inv_mem' := by
        rintro _ ⟨c, rfl⟩
        refine ⟨c, (inv_eq_of_mul_eq_one_right ?_).symm⟩
        rw [← listOfFn_prod_add (commute_basis_ofLocalFactors W hW)
          (fun _ ↦ PauliOp.ofLocalFactors_zero_mul_self _) c c,
          fun_zmod_two_add_self, listOfFn_prod_zero] }
  comm_stabilizer := by
    rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
    have hmul := listOfFn_prod_add (commute_basis_ofLocalFactors W hW)
      (fun _ ↦ PauliOp.ofLocalFactors_zero_mul_self _)
    rw [commute_iff_eq, ← hmul, ← hmul, add_comm]
  negOne_notMem := by
    rintro ⟨c, hc⟩; dsimp only at hc
    have h0 : ∑ i, c i • (Module.finBasis (ZMod 2) W i : ι → ZMod 2 × ZMod 2) = 0 := by
      rw [← symplecticVec_listOfFn_prod
        (fun i ↦ (Module.finBasis (ZMod 2) W i : ι → ZMod 2 × ZMod 2)) c, hc,
        PauliOp.symplecticVec_negOne]
    have h0W : ∑ i, c i • Module.finBasis (ZMod 2) W i = 0 := Subtype.ext (by simpa using h0)
    have hc0 : c = 0 := funext fun i ↦
      (Fintype.linearIndependent_iff.mp (Module.finBasis (ZMod 2) W).linearIndependent) c h0W i
    rw [hc0, listOfFn_prod_zero] at hc
    exact PauliOp.negOne_ne_one hc.symm

@[simp] theorem symplecticSubspace_ofIsotropicSubspace
    (W : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2))
    (hW : ∀ u ∈ W, ∀ v ∈ W, PauliOp.symplecticInner u v = 0) :
    (ofIsotropicSubspace W hW).symplecticSubspace = W := by
  ext v; rw [mem_symplecticSubspace_iff]
  refine ⟨?_, fun hv ↦ ⟨_, ⟨(Module.finBasis (ZMod 2) W).repr ⟨v, hv⟩, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    rw [symplecticVec_listOfFn_prod]
    exact sum_mem fun i _ ↦ W.smul_mem (c i) (Module.finBasis (ZMod 2) W i).property
  · rw [symplecticVec_listOfFn_prod]
    simpa only [Submodule.coe_sum, SetLike.val_smul] using
      congrArg Subtype.val ((Module.finBasis (ZMod 2) W).sum_repr ⟨v, hv⟩)

/-- Symplectic parity-check matrix constructor: given `A_X A_Z : Matrix row ι (ZMod 2)` satisfying
`A_X * A_Z.transpose + A_Z * A_X.transpose = 0`, builds a `StabilizerCode ι` whose
`symplecticSubspace` is the `ZMod 2`-row span of `fun r q ↦ (A_X r q, A_Z r q)`. -/
def ofSymplecticMatrix {row : Type*} (A_X A_Z : Matrix row ι (ZMod 2))
    (hOrth : A_X * A_Z.transpose + A_Z * A_X.transpose = 0) : StabilizerCode ι :=
  ofIsotropicSubspace (Submodule.span (ZMod 2) (Set.range fun r q ↦ (A_X r q, A_Z r q))) (by
    have hgen : ∀ r₁ r₂ : row,
        PauliOp.symplecticBilin (fun q ↦ (A_X r₁ q, A_Z r₁ q))
          (fun q ↦ (A_X r₂ q, A_Z r₂ q)) = 0 := fun r₁ r₂ ↦ by
      have hentry := congrFun₂ hOrth r₁ r₂
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply,
        ← Finset.sum_add_distrib] at hentry
      simpa [PauliOp.symplecticInner_def] using hentry
    intro u hu v hv; rw [← PauliOp.symplecticBilin_apply]
    refine Submodule.span_induction (p := fun u _ ↦ PauliOp.symplecticBilin u v = 0)
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨r₁, rfl⟩
      refine Submodule.span_induction
        (p := fun v _ ↦ PauliOp.symplecticBilin (fun q ↦ (A_X r₁ q, A_Z r₁ q)) v = 0)
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨r₂, rfl⟩; exact hgen r₁ r₂
      · exact map_zero _
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro c x _ hx; rw [map_smul, hx, smul_zero]
    · rw [map_zero, LinearMap.zero_apply]
    · intro x y _ _ hx hy; rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
    · intro c x _ hx; rw [map_smul, LinearMap.smul_apply, hx, smul_zero])

@[simp] theorem symplecticSubspace_ofSymplecticMatrix {row : Type*}
    (A_X A_Z : Matrix row ι (ZMod 2))
    (hOrth : A_X * A_Z.transpose + A_Z * A_X.transpose = 0) :
    (ofSymplecticMatrix A_X A_Z hOrth).symplecticSubspace =
      Submodule.span (ZMod 2) (Set.range fun r q ↦ (A_X r q, A_Z r q)) :=
  symplecticSubspace_ofIsotropicSubspace _ _

/-! ### 3. Bravyi–Terhal cleaning lemma and generator-separated correctability -/

/-- When `C.numLogicalQubits = 0`, no nontrivial logical operator exists and `C.minDist = 0`. -/
theorem minDist_eq_zero_of_numLogicalQubits_eq_zero {C : StabilizerCode ι}
    (hk0 : C.numLogicalQubits = 0) : C.minDist = 0 := by
  have hno : ¬ ∃ L, C.IsNontrivialLogical L := by
    rw [C.exists_isNontrivialLogical_iff]; omega
  have hempty : {w : ℕ | ∃ L, C.IsNontrivialLogical L ∧ L.weight = w} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨L, hL, _⟩ ↦ hno ⟨L, hL⟩
  rw [minDist_def, hempty, Nat.sInf_empty]

/-- Multiplying on the right by `S ∈ C.stabilizer` preserves `IsNontrivialLogical`. -/
@[simp] theorem isNontrivialLogical_mul_right {C : StabilizerCode ι} {L S : PauliOp ι}
    (hS : S ∈ C.stabilizer) : C.IsNontrivialLogical (L * S) ↔ C.IsNontrivialLogical L := by
  have hSc : S ∈ C.centralizer := C.stabilizer_le_centralizer hS
  have hSs : S.symplecticVec ∈ C.symplecticSubspace :=
    C.mem_symplecticSubspace_iff.mpr ⟨S, hS, rfl⟩
  simp only [isNontrivialLogical_def, PauliOp.symplecticVec_mul]
  exact and_congr (C.centralizer.mul_mem_cancel_right hSc)
    (not_congr (Submodule.add_mem_iff_left C.symplecticSubspace hSs))

/-- **Bravyi–Terhal Cleaning Lemma**: if `C.IsCorrectable M`, every `L ∈ C.centralizer` can be
cleaned off `M` by right multiplication with some `S ∈ C.stabilizer`. -/
theorem exists_mul_mem_disjoint_support_of_isCorrectable {C : StabilizerCode ι} {M : Finset ι}
    (hM : C.IsCorrectable M) {L : PauliOp ι} (hL : L ∈ C.centralizer) :
    ∃ S ∈ C.stabilizer, Disjoint (L * S).support M := by
  let V_M : Submodule (ZMod 2) (ι → ZMod 2 × ZMod 2) :=
    { carrier := {v | ∀ q ∉ M, v q = 0}
      add_mem' := fun {v w} hv hw q hq ↦ by simp [hv q hq, hw q hq]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c {v} hv q hq ↦ by simp [hv q hq] }
  have horth_VM : ∀ w ∈ PauliOp.symplecticBilin.orthogonal V_M, ∀ q ∈ M, w q = 0 := by
    intro w hw q hq
    have h01 : Pi.single q ((0 : ZMod 2), (1 : ZMod 2)) ∈ V_M := fun i hi ↦
      Pi.single_eq_of_ne (by rintro rfl; exact hi hq) _
    have h10 : Pi.single q ((1 : ZMod 2), (0 : ZMod 2)) ∈ V_M := fun i hi ↦
      Pi.single_eq_of_ne (by rintro rfl; exact hi hq) _
    have e1 := hw _ h01; have e2 := hw _ h10
    rw [PauliOp.symplecticBilin_apply, PauliOp.symplecticInner_def, Finset.sum_eq_single q] at e1 e2
    · exact Prod.ext (by simpa using e1) (by simpa using e2)
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (mem_univ q)).elim
    · intro i _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact (h (mem_univ q)).elim
  have hinf_le :
      PauliOp.symplecticBilin.orthogonal C.symplecticSubspace ⊓ V_M ≤ C.symplecticSubspace := by
    rintro v ⟨hv_orth, hv_M⟩; by_contra hv_not
    let K : PauliOp ι := ⟨0, fun q ↦ (v q).1, fun q ↦ (v q).2⟩
    have hKsymp : K.symplecticVec = v := by ext q <;> simp [K]
    have hKlog : C.IsNontrivialLogical K :=
      (C.isNontrivialLogical_def K).mpr
        ⟨mem_centralizer_iff_mem_orthogonal.mpr (hKsymp ▸ hv_orth), hKsymp ▸ hv_not⟩
    have hKsupp : K.support ⊆ M := fun q hq ↦ by
      rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, hKsymp] at hq
      by_contra hqM; exact hq (hv_M q hqM)
    exact isCorrectable_iff.mp hM K hKlog hKsupp
  have hle_sup :
      PauliOp.symplecticBilin.orthogonal C.symplecticSubspace ≤
        C.symplecticSubspace ⊔ PauliOp.symplecticBilin.orthogonal V_M := by
    have h1 := PauliOp.symplecticBilin.orthogonal_le hinf_le
    rwa [orthogonal_inf_symplecticBilin,
      PauliOp.symplecticBilin.orthogonal_orthogonal PauliOp.nondegenerate_symplecticBilin
        PauliOp.isRefl_symplecticBilin] at h1
  obtain ⟨s, hs, u, hu, hsu⟩ :=
    Submodule.mem_sup.mp (hle_sup (mem_centralizer_iff_mem_orthogonal.mp hL))
  obtain ⟨S, hS, rfl⟩ := C.mem_symplecticSubspace_iff.mp hs
  refine ⟨S, hS, Finset.disjoint_left.mpr fun q hq hqM ↦ ?_⟩
  rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, PauliOp.symplecticVec_mul, ← hsu] at hq
  have hsu_add : S.symplecticVec + u + S.symplecticVec = u := by
    rw [add_right_comm, symplectic_add_self, zero_add]
  rw [hsu_add] at hq
  exact hq (horth_VM u hu q hqM)

/-- **Generator-Separated Multi-Region Correctability**: if `gen` generates `C.stabilizer`, every
region `R a` (`a ∈ s`) is correctable, `{R a | a ∈ s}` is pairwise disjoint, and no generator in
`gen` has support intersecting two distinct regions `R a` and `R b`, then `s.biUnion R` is
correctable. -/
theorem isCorrectable_biUnion_of_generator_separated {α : Type*} {C : StabilizerCode ι}
    {R : α → Finset ι} {s : Finset α} {gen : Set (PauliOp ι)}
    (hcl : Subgroup.closure gen = C.stabilizer)
    (hcorr : ∀ a ∈ s, C.IsCorrectable (R a))
    (hdisj : (s : Set α).PairwiseDisjoint R)
    (hsep : ∀ g ∈ gen, ∀ a ∈ s, ∀ b ∈ s,
      (g.support ∩ R a).Nonempty → (g.support ∩ R b).Nonempty → a = b) :
    C.IsCorrectable (s.biUnion R) := by
  classical
  rw [isCorrectable_iff]; intro L hL hLsupp
  rw [isNontrivialLogical_def] at hL
  let La : α → PauliOp ι := fun a ↦
    ⟨0, fun q ↦ if q ∈ R a then L.xVec q else 0, fun q ↦ if q ∈ R a then L.zVec q else 0⟩
  have hLa_supp : ∀ a, (La a).support ⊆ R a := fun a q hq ↦ by
    rw [PauliOp.mem_support_iff] at hq; by_contra hqa; simp [La, hqa] at hq
  have hLa_cent : ∀ a ∈ s, La a ∈ C.centralizer := by
    intro a ha; rw [centralizer_def, Subgroup.mem_centralizer_iff, ← hcl]
    have hsub : gen ⊆ (Subgroup.centralizer {La a} : Set (PauliOp ι)) := by
      intro g hg
      have hcomm : Commute g (La a) := by
        by_cases hga : (g.support ∩ R a).Nonempty
        · rw [PauliOp.commute_iff_symplecticInner_eq_zero]
          have hLcomm : PauliOp.symplecticInner g.symplecticVec L.symplecticVec = 0 := by
            rw [← PauliOp.commute_iff_symplecticInner_eq_zero, commute_iff_eq]
            have hL1 : L ∈ Subgroup.centralizer (C.stabilizer : Set (PauliOp ι)) :=
              C.centralizer_def ▸ hL.1
            exact Subgroup.mem_centralizer_iff.mp hL1 g (hcl ▸ Subgroup.subset_closure hg)
          rw [← hLcomm, PauliOp.symplecticInner_def, PauliOp.symplecticInner_def]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          by_cases hqg : q ∈ g.support
          · by_cases hqa : q ∈ R a
            · simp [La, hqa]
            · have hqu : q ∉ s.biUnion R := by
                rw [Finset.mem_biUnion]; rintro ⟨b, hb, hqb⟩
                exact hqa (hsep g hg a ha b hb hga ⟨q, mem_inter.mpr ⟨hqg, hqb⟩⟩ ▸ hqb)
              have hqL : q ∉ L.support := fun h ↦ hqu (hLsupp h)
              rw [PauliOp.mem_support_iff] at hqL; push Not at hqL
              simp [La, hqa, hqL.1, hqL.2]
          · rw [PauliOp.mem_support_iff] at hqg; push Not at hqg; simp [hqg.1, hqg.2]
        · rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty] at hga
          exact PauliOp.commute_of_disjoint_support (hga.mono_right (hLa_supp a))
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hcomm.symm.eq
    intro P hP
    exact (Subgroup.mem_centralizer_iff.mp ((Subgroup.closure_le _).mpr hsub hP) (La a) rfl).symm
  have hLa_mem : ∀ a ∈ s, (La a).symplecticVec ∈ C.symplecticSubspace := fun a ha ↦ by
    by_contra hnot
    exact isCorrectable_iff.mp (hcorr a ha) (La a)
      ((C.isNontrivialLogical_def (La a)).mpr ⟨hLa_cent a ha, hnot⟩) (hLa_supp a)
  have hsum_eq : L.symplecticVec = ∑ a ∈ s, (La a).symplecticVec := by
    funext q; rw [Finset.sum_apply]
    by_cases hqu : q ∈ s.biUnion R
    · obtain ⟨a₀, ha₀, hqa₀⟩ := Finset.mem_biUnion.mp hqu
      rw [Finset.sum_eq_single a₀]
      · simp [La, hqa₀]
      · intro a ha hne
        have hqa : q ∉ R a := fun hqa ↦ hne (hdisj.elim_finset ha ha₀ q hqa hqa₀)
        simp [La, hqa]
      · intro h; exact (h ha₀).elim
    · have hqL : q ∉ L.support := fun h ↦ hqu (hLsupp h)
      rw [PauliOp.mem_support_iff_symplecticVec_ne_zero, not_not] at hqL
      rw [hqL, eq_comm]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have hqa : q ∉ R a := fun hqa ↦ hqu (Finset.mem_biUnion.mpr ⟨a, ha, hqa⟩)
      simp [La, hqa]
  exact hL.2 (hsum_eq ▸ C.symplecticSubspace.sum_mem hLa_mem)

end StabilizerCode

/-! ### 4. CSS codes, minimum distance formula, coset Singleton bound, and direct sums -/

/-- A Calderbank–Shor–Steane (CSS) quantum code on `ι` defined by binary parity-check matrices
`hX` and `hZ` satisfying `hX * hZ.transpose = 0`. -/
@[ext]
structure CSSCode (rowX rowZ ι : Type*) [Fintype rowX] [Fintype rowZ] [Fintype ι]
    [DecidableEq ι] where
  /-- $X$-type binary parity-check matrix. -/
  hX : Matrix rowX ι (ZMod 2)
  /-- $Z$-type binary parity-check matrix. -/
  hZ : Matrix rowZ ι (ZMod 2)
  /-- Row-orthogonality relation `hX * hZᵀ = 0`. -/
  orth : hX * hZ.transpose = 0

namespace CSSCode

section CosetBound

/-- **Information-Set Coset Weight Bound**: for any strict subspace inclusion `W < K ≤ (ι → F)` over
a field `F`, there exists `v ∈ K \ W` with `hammingNorm v ≤ Fintype.card ι - finrank F K + 1`. -/
theorem exists_mem_notMem_hammingNorm_le {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    {W K : TauCeti.LinearCode F ι} (hWK : W < K) :
    ∃ v ∈ K, v ∉ W ∧ hammingNorm v ≤ Fintype.card ι - Module.finrank F K + 1 := by
  classical
  obtain ⟨s, _, hs⟩ := TauCeti.exists_isInformationSet K
  let _ : Fintype s := Fintype.ofFinite s
  have hnot_all : ¬ ∀ i : s, (hs.equiv.symm (Pi.single i 1) : ι → F) ∈ W := by
    intro hall; apply hWK.not_ge; intro x hx
    let y : s → F := hs.equiv ⟨x, hx⟩
    have hy : y = ∑ i : s, y i • Pi.single i 1 := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hx_eq : (⟨x, hx⟩ : K) = ∑ i : s, y i • hs.equiv.symm (Pi.single i 1) := by
      apply hs.equiv.injective
      rw [map_sum]
      simpa [y, map_smul] using hy
    have hx_val : x = ∑ i : s, y i • (hs.equiv.symm (Pi.single i 1) : ι → F) := by
      simpa using congrArg Subtype.val hx_eq
    rw [hx_val]; exact W.sum_mem fun i _ ↦ W.smul_mem (y i) (hall i)
  push Not at hnot_all
  obtain ⟨i₀, hi₀⟩ := hnot_all
  refine ⟨(hs.equiv.symm (Pi.single i₀ 1)).val, (hs.equiv.symm (Pi.single i₀ 1)).property, hi₀, ?_⟩
  let sFin : Finset ι := Finset.univ.filter (· ∈ s)
  have hsub : (Finset.univ.filter fun q ↦
      (hs.equiv.symm (Pi.single i₀ 1) : ι → F) q ≠ 0) ⊆ insert i₀.val sFinᶜ := by
    intro q hq
    rw [mem_filter] at hq
    by_cases hqs : q ∈ s
    · let one_i₀ : s → F := Pi.single (M := fun _ : s ↦ F) i₀ 1
      have hval := hs.equiv_symm_apply one_i₀ ⟨q, hqs⟩
      change (hs.equiv.symm (Pi.single i₀ 1) : ι → F) q = one_i₀ ⟨q, hqs⟩ at hval
      rw [hval] at hq
      have hqi : (⟨q, hqs⟩ : s) = i₀ := by
        by_contra hne
        exact hq.2 (Pi.single_eq_of_ne (M := fun _ : s ↦ F) hne 1)
      exact mem_insert.mpr (.inl (congrArg Subtype.val hqi))
    · exact mem_insert_of_mem (by simp [sFin, hqs])
  have hcard_sFin : sFin.card = Module.finrank F K := by
    rw [hs.equiv.finrank_eq, Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_of_subtype sFin (by simp [sFin]) |>.symm
  have hle1 : hammingNorm (hs.equiv.symm (Pi.single i₀ 1) : ι → F) ≤ (insert i₀.val sFinᶜ).card :=
    Finset.card_le_card hsub
  have hle2 : (insert i₀.val sFinᶜ).card ≤ (sFinᶜ).card + 1 := Finset.card_insert_le _ _
  have hcompl : (sFinᶜ).card = Fintype.card ι - sFin.card := Finset.card_compl sFin
  have hsle : sFin.card ≤ Fintype.card ι := sFin.card_le_univ
  rw [hcard_sFin] at hcompl hsle
  omega

end CosetBound

section Main

variable {rowX rowZ ι : Type*} [Fintype rowX] [Fintype rowZ] [Fintype ι] [DecidableEq ι]

private lemma orth_transpose (C : CSSCode rowX rowZ ι) : C.hZ * C.hX.transpose = 0 := by
  rw [← Matrix.transpose_transpose C.hZ, ← Matrix.transpose_mul, C.orth, Matrix.transpose_zero]

private lemma sum_mul_eq_zero_of_mem_generatedBy (C : CSSCode rowX rowZ ι)
    {x z : ι → ZMod 2} (hx : x ∈ C.hX.generatedBy) (hz : z ∈ C.hZ.generatedBy) :
    (∑ q : ι, z q * x q) = 0 := by
  obtain ⟨a, rfl⟩ := Matrix.mem_generatedBy_iff.mp hx
  have hz_chk : C.hX *ᵥ z = 0 :=
    Matrix.mem_checkedBy_iff.mp ((Matrix.generatedBy_le_checkedBy_iff.mpr C.orth) hz)
  have hdot : (a ᵥ* C.hX) ⬝ᵥ z = 0 := by rw [← Matrix.dotProduct_mulVec, hz_chk, dotProduct_zero]
  simpa [dotProduct, mul_comm] using hdot

/-- Associated `StabilizerCode ι` of a CSS code, with stabilizer elements `⟨0, x, z⟩` for
`x ∈ C.hX.generatedBy` and `z ∈ C.hZ.generatedBy`. -/
def toStabilizerCode (C : CSSCode rowX rowZ ι) : StabilizerCode ι where
  stabilizer :=
    { carrier := {P | P.phase = 0 ∧ P.xVec ∈ C.hX.generatedBy ∧ P.zVec ∈ C.hZ.generatedBy}
      mul_mem' := by
        rintro P Q ⟨hp, hxP, hzP⟩ ⟨hq, hxQ, hzQ⟩
        exact ⟨by simp [hp, hq, C.sum_mul_eq_zero_of_mem_generatedBy hxQ hzP],
          C.hX.generatedBy.add_mem hxP hxQ, C.hZ.generatedBy.add_mem hzP hzQ⟩
      one_mem' := by exact ⟨rfl, C.hX.generatedBy.zero_mem, C.hZ.generatedBy.zero_mem⟩
      inv_mem' := by
        rintro P ⟨hp, hxP, hzP⟩
        exact ⟨by simp [hp, C.sum_mul_eq_zero_of_mem_generatedBy hxP hzP], hxP, hzP⟩ }
  comm_stabilizer := by
    rintro P Q ⟨_, hxP, hzP⟩ ⟨_, hxQ, hzQ⟩
    rw [PauliOp.commute_iff_symplecticInner_eq_zero, PauliOp.symplecticInner_def,
      Finset.sum_add_distrib]
    have h1 : (∑ q : ι, P.xVec q * Q.zVec q) = 0 := by
      simpa [mul_comm] using C.sum_mul_eq_zero_of_mem_generatedBy hxP hzQ
    have h2 : (∑ q : ι, P.zVec q * Q.xVec q) = 0 :=
      C.sum_mul_eq_zero_of_mem_generatedBy hxQ hzP
    simp [h1, h2]
  negOne_notMem := by
    rintro ⟨hph, -, -⟩
    rw [PauliOp.phase_negOne] at hph
    exact absurd hph (by decide)

@[simp, grind =] theorem mem_stabilizer_toStabilizerCode_iff {C : CSSCode rowX rowZ ι}
    {P : PauliOp ι} :
    P ∈ C.toStabilizerCode.stabilizer ↔
      P.phase = 0 ∧ P.xVec ∈ C.hX.generatedBy ∧ P.zVec ∈ C.hZ.generatedBy := by exact Iff.rfl

omit [Fintype rowX] [Fintype rowZ] [DecidableEq ι] in
private lemma generatedBy_pauli_mem {ρ : Type*} [Fintype ρ] (M : Matrix ρ ι (ZMod 2))
    (S : Subgroup (PauliOp ι)) (f : (ι → ZMod 2) → PauliOp ι) (hf0 : f 0 = 1)
    (hfmul : ∀ u v, f (u + v) = f u * f v) (hfrow : ∀ r, f (M r) ∈ S)
    {v : ι → ZMod 2} (hv : v ∈ M.generatedBy) : f v ∈ S := by
  rw [Matrix.generatedBy_eq_span_rows] at hv
  refine Submodule.span_induction (fun _ ⟨r, hr⟩ ↦ hr ▸ hfrow r) (hf0 ▸ S.one_mem)
    (fun x y _ _ hxS hyS ↦ by rw [hfmul]; exact S.mul_mem hxS hyS) ?_ hv
  intro c x _ hxS; rcases zmod2_cases c with rfl | rfl
  · rw [zero_smul, hf0]; exact S.one_mem
  · simpa using hxS

/-- The stabilizer subgroup of `C.toStabilizerCode` equals the subgroup generated by the pure $X$
rows of `hX` and pure $Z$ rows of `hZ`. -/
theorem stabilizer_toStabilizerCode_eq_closure (C : CSSCode rowX rowZ ι) :
    C.toStabilizerCode.stabilizer =
      Subgroup.closure ({PauliOp.pauliX (C.hX i) | i} ∪ {PauliOp.pauliZ (C.hZ j) | j}) := by
  let S := Subgroup.closure ({PauliOp.pauliX (C.hX i) | i} ∪ {PauliOp.pauliZ (C.hZ j) | j})
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · intro P ⟨hph, hx, hz⟩
    have hX := generatedBy_pauli_mem C.hX S PauliOp.pauliX PauliOp.pauliX_zero
      (fun u v ↦ (PauliOp.pauliX_mul_pauliX u v).symm)
      (fun i ↦ Subgroup.subset_closure (.inl ⟨i, rfl⟩)) hx
    have hZ := generatedBy_pauli_mem C.hZ S PauliOp.pauliZ PauliOp.pauliZ_zero
      (fun u v ↦ (PauliOp.pauliZ_mul_pauliZ u v).symm)
      (fun j ↦ Subgroup.subset_closure (.inr ⟨j, rfl⟩)) hz
    have hP : P = PauliOp.pauliX P.xVec * PauliOp.pauliZ P.zVec := by ext <;> simp [hph]
    rw [hP]; exact S.mul_mem hX hZ
  · rintro P (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, mem_stabilizer_toStabilizerCode_iff]
      refine ⟨PauliOp.phase_pauliX _, ?_, by simp⟩
      rw [PauliOp.xVec_pauliX]; exact C.hX.row_mem_generatedBy i
    · rw [SetLike.mem_coe, mem_stabilizer_toStabilizerCode_iff]
      refine ⟨PauliOp.phase_pauliZ _, by simp, ?_⟩
      rw [PauliOp.zVec_pauliZ]; exact C.hZ.row_mem_generatedBy j

theorem mem_symplecticSubspace_toStabilizerCode_iff {C : CSSCode rowX rowZ ι}
    {v : ι → ZMod 2 × ZMod 2} :
    v ∈ C.toStabilizerCode.symplecticSubspace ↔
      (fun q ↦ (v q).1) ∈ C.hX.generatedBy ∧ (fun q ↦ (v q).2) ∈ C.hZ.generatedBy := by
  rw [StabilizerCode.mem_symplecticSubspace_iff]
  refine ⟨?_, fun ⟨hx, hz⟩ ↦ ⟨⟨0, fun q ↦ (v q).1, fun q ↦ (v q).2⟩,
    C.mem_stabilizer_toStabilizerCode_iff.mpr ⟨rfl, hx, hz⟩, by ext q <;> simp⟩⟩
  rintro ⟨P, hP, rfl⟩
  rw [C.mem_stabilizer_toStabilizerCode_iff] at hP
  simpa [PauliOp.symplecticVec_apply] using hP.2

@[simp] theorem finrank_symplecticSubspace_toStabilizerCode (C : CSSCode rowX rowZ ι) :
    Module.finrank (ZMod 2) C.toStabilizerCode.symplecticSubspace = C.hX.rank + C.hZ.rank := by
  let e : C.toStabilizerCode.symplecticSubspace ≃ₗ[ZMod 2]
      C.hX.generatedBy × C.hZ.generatedBy :=
    { toFun := fun v ↦
        (⟨fun q ↦ (v.val q).1, (mem_symplecticSubspace_toStabilizerCode_iff.mp v.property).1⟩,
          ⟨fun q ↦ (v.val q).2, (mem_symplecticSubspace_toStabilizerCode_iff.mp v.property).2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ ⟨fun q ↦ (p.1.val q, p.2.val q),
        mem_symplecticSubspace_toStabilizerCode_iff.mpr ⟨p.1.property, p.2.property⟩⟩
      left_inv := fun v ↦ by ext q <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  rw [e.finrank_eq, Module.finrank_prod, Matrix.finrank_generatedBy, Matrix.finrank_generatedBy]

/-- Number of logical qubits of a CSS code: `|ι| - hX.rank - hZ.rank`. -/
theorem numLogicalQubits_toStabilizerCode (C : CSSCode rowX rowZ ι) :
    C.toStabilizerCode.numLogicalQubits = Fintype.card ι - C.hX.rank - C.hZ.rank := by
  rw [StabilizerCode.numLogicalQubits_def, C.finrank_symplecticSubspace_toStabilizerCode,
    Nat.sub_sub]

/-- Directional coset weight `distX`: minimum Hamming weight in `ker hX \ rowSpan hZ`. -/
def distX (C : CSSCode rowX rowZ ι) : ℕ :=
  sInf {w : ℕ | ∃ z : ι → ZMod 2, C.hX *ᵥ z = 0 ∧ z ∉ C.hZ.generatedBy ∧ hammingNorm z = w}

theorem distX_def (C : CSSCode rowX rowZ ι) :
    C.distX = sInf {w : ℕ | ∃ z : ι → ZMod 2,
      C.hX *ᵥ z = 0 ∧ z ∉ C.hZ.generatedBy ∧ hammingNorm z = w} := by rfl

/-- Directional coset weight `distZ`: minimum Hamming weight in `ker hZ \ rowSpan hX`. -/
def distZ (C : CSSCode rowX rowZ ι) : ℕ :=
  sInf {w : ℕ | ∃ x : ι → ZMod 2, C.hZ *ᵥ x = 0 ∧ x ∉ C.hX.generatedBy ∧ hammingNorm x = w}

theorem distZ_def (C : CSSCode rowX rowZ ι) :
    C.distZ = sInf {w : ℕ | ∃ x : ι → ZMod 2,
      C.hZ *ᵥ x = 0 ∧ x ∉ C.hX.generatedBy ∧ hammingNorm x = w} := by rfl

/-- Hadamard $X \leftrightarrow Z$ dual CSS code exchanging `hX` and `hZ`. -/
def swapXZ (C : CSSCode rowX rowZ ι) : CSSCode rowZ rowX ι :=
  ⟨C.hZ, C.hX, by exact C.orth_transpose⟩

@[simp] theorem hX_swapXZ (C : CSSCode rowX rowZ ι) : C.swapXZ.hX = C.hZ := by rfl

@[simp] theorem hZ_swapXZ (C : CSSCode rowX rowZ ι) : C.swapXZ.hZ = C.hX := by rfl

@[simp] theorem numLogicalQubits_swapXZ (C : CSSCode rowX rowZ ι) :
    C.swapXZ.toStabilizerCode.numLogicalQubits = C.toStabilizerCode.numLogicalQubits := by
  simp only [numLogicalQubits_toStabilizerCode, swapXZ]; omega

@[simp] theorem distX_swapXZ (C : CSSCode rowX rowZ ι) : C.swapXZ.distX = C.distZ := by rfl

private lemma generatedBy_lt_checkedBy_X {C : CSSCode rowX rowZ ι}
    (hk : 0 < C.toStabilizerCode.numLogicalQubits) : C.hZ.generatedBy < C.hX.checkedBy := by
  have hle : C.hZ.generatedBy ≤ C.hX.checkedBy := Matrix.generatedBy_le_checkedBy_iff.mpr C.orth
  rw [C.numLogicalQubits_toStabilizerCode] at hk
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hrk := congrArg (fun S : TauCeti.LinearCode (ZMod 2) ι ↦ Module.finrank (ZMod 2) S) heq
  simp only [Matrix.finrank_generatedBy, Matrix.finrank_checkedBy] at hrk; omega

/-- When `0 < C.toStabilizerCode.numLogicalQubits`, `ker hX \ rowSpan hZ` is nonempty. -/
theorem exists_mem_ker_HX_notMem_generatedBy_HZ {C : CSSCode rowX rowZ ι}
    (hk : 0 < C.toStabilizerCode.numLogicalQubits) :
    ∃ z : ι → ZMod 2, C.hX *ᵥ z = 0 ∧ z ∉ C.hZ.generatedBy := by
  obtain ⟨z, hz, hz_not⟩ :=
    not_le_iff_exists_mem_notMem.mp (C.generatedBy_lt_checkedBy_X hk).not_ge
  exact ⟨z, Matrix.mem_checkedBy_iff.mp hz, hz_not⟩

/-- When `0 < C.toStabilizerCode.numLogicalQubits`, `ker hZ \ rowSpan hX` is nonempty. -/
theorem exists_mem_ker_HZ_notMem_generatedBy_HX {C : CSSCode rowX rowZ ι}
    (hk : 0 < C.toStabilizerCode.numLogicalQubits) :
    ∃ x : ι → ZMod 2, C.hZ *ᵥ x = 0 ∧ x ∉ C.hX.generatedBy :=
  C.swapXZ.exists_mem_ker_HX_notMem_generatedBy_HZ (by simpa using hk)

private lemma mem_centralizer_toStabilizerCode_iff {C : CSSCode rowX rowZ ι} {L : PauliOp ι} :
    L ∈ C.toStabilizerCode.centralizer ↔ C.hX *ᵥ L.zVec = 0 ∧ C.hZ *ᵥ L.xVec = 0 := by
  rw [StabilizerCode.mem_centralizer_iff_symplecticInner]
  constructor
  · intro h; constructor
    · ext i
      have hi := h (fun q ↦ (C.hX i q, 0))
        (mem_symplecticSubspace_toStabilizerCode_iff.mpr
          ⟨C.hX.row_mem_generatedBy i, C.hZ.generatedBy.zero_mem⟩)
      simpa [PauliOp.symplecticInner_def, Matrix.mulVec, dotProduct] using hi
    · ext j
      have hj := h (fun q ↦ (0, C.hZ j q))
        (mem_symplecticSubspace_toStabilizerCode_iff.mpr
          ⟨C.hX.generatedBy.zero_mem, C.hZ.row_mem_generatedBy j⟩)
      simpa [PauliOp.symplecticInner_def, Matrix.mulVec, dotProduct] using hj
  · rintro ⟨hz, hx⟩ v hv
    obtain ⟨hvx, hvz⟩ := mem_symplecticSubspace_toStabilizerCode_iff.mp hv
    obtain ⟨a, ha⟩ := Matrix.mem_generatedBy_iff.mp hvx
    obtain ⟨b, hb⟩ := Matrix.mem_generatedBy_iff.mp hvz
    rw [PauliOp.symplecticInner_def, Finset.sum_add_distrib]
    have h1 : (∑ q : ι, (v q).1 * L.zVec q) = 0 := by
      change (fun q ↦ (v q).1) ⬝ᵥ L.zVec = 0
      rw [← ha, ← Matrix.dotProduct_mulVec, hz, dotProduct_zero]
    have h2 : (∑ q : ι, (v q).2 * L.xVec q) = 0 := by
      change (fun q ↦ (v q).2) ⬝ᵥ L.xVec = 0
      rw [← hb, ← Matrix.dotProduct_mulVec, hx, dotProduct_zero]
    simp [h1, h2]

/-- **CSS Minimum Distance Formula**: when `0 < C.toStabilizerCode.numLogicalQubits`,
`C.toStabilizerCode.minDist = min C.distX C.distZ`. -/
theorem minDist_toStabilizerCode {C : CSSCode rowX rowZ ι}
    (hk : 0 < C.toStabilizerCode.numLogicalQubits) :
    C.toStabilizerCode.minDist = min C.distX C.distZ := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · obtain ⟨z₀, hz₀, hz₀_not⟩ := C.exists_mem_ker_HX_notMem_generatedBy_HZ hk
    obtain ⟨z, hz, hz_not, hwt⟩ := Nat.sInf_mem
      (s := {w : ℕ | ∃ z, C.hX *ᵥ z = 0 ∧ z ∉ C.hZ.generatedBy ∧ hammingNorm z = w})
      ⟨hammingNorm z₀, z₀, hz₀, hz₀_not, rfl⟩
    have hL : C.toStabilizerCode.IsNontrivialLogical (PauliOp.pauliZ z) :=
      (C.toStabilizerCode.isNontrivialLogical_def _).mpr
        ⟨mem_centralizer_toStabilizerCode_iff.mpr ⟨by simpa using hz, by simp⟩, fun hmem ↦
          hz_not (by simpa using (mem_symplecticSubspace_toStabilizerCode_iff.mp hmem).2)⟩
    have hw_eq : (PauliOp.pauliZ z).weight = hammingNorm z := by
      simp [PauliOp.weight_def, PauliOp.support_def, hammingNorm]
    rw [distX_def]
    exact (C.toStabilizerCode.minDist_le_weight hL).trans (by rw [hw_eq, hwt])
  · obtain ⟨x₀, hx₀, hx₀_not⟩ := C.exists_mem_ker_HZ_notMem_generatedBy_HX hk
    obtain ⟨x, hx, hx_not, hwt⟩ := Nat.sInf_mem
      (s := {w : ℕ | ∃ x, C.hZ *ᵥ x = 0 ∧ x ∉ C.hX.generatedBy ∧ hammingNorm x = w})
      ⟨hammingNorm x₀, x₀, hx₀, hx₀_not, rfl⟩
    have hL : C.toStabilizerCode.IsNontrivialLogical (PauliOp.pauliX x) :=
      (C.toStabilizerCode.isNontrivialLogical_def _).mpr
        ⟨mem_centralizer_toStabilizerCode_iff.mpr ⟨by simp, by simpa using hx⟩, fun hmem ↦
          hx_not (by simpa using (mem_symplecticSubspace_toStabilizerCode_iff.mp hmem).1)⟩
    have hw_eq : (PauliOp.pauliX x).weight = hammingNorm x := by
      simp [PauliOp.weight_def, PauliOp.support_def, hammingNorm]
    rw [distZ_def]
    exact (C.toStabilizerCode.minDist_le_weight hL).trans (by rw [hw_eq, hwt])
  · obtain ⟨L, hL, hwt⟩ :=
      C.toStabilizerCode.exists_isNontrivialLogical_weight_eq_minDist hk
    rw [StabilizerCode.isNontrivialLogical_def] at hL
    obtain ⟨hz, hx⟩ := mem_centralizer_toStabilizerCode_iff.mp hL.1
    have hLs := hL.2
    simp only [mem_symplecticSubspace_toStabilizerCode_iff, PauliOp.symplecticVec_apply,
      not_and_or] at hLs
    have hx_le : hammingNorm L.xVec ≤ L.weight := by
      rw [PauliOp.weight_def]
      refine Finset.card_le_card fun q hq ↦ ?_
      simp only [mem_filter, mem_univ, true_and, ne_eq, PauliOp.mem_support_iff] at hq ⊢
      exact .inl hq
    have hz_le : hammingNorm L.zVec ≤ L.weight := by
      rw [PauliOp.weight_def]
      refine Finset.card_le_card fun q hq ↦ ?_
      simp only [mem_filter, mem_univ, true_and, ne_eq, PauliOp.mem_support_iff] at hq ⊢
      exact .inr hq
    rcases hLs with hx_not | hz_not
    · have hdZ : C.distZ ≤ hammingNorm L.xVec := by
        rw [distZ_def]; exact Nat.sInf_le ⟨L.xVec, hx, hx_not, rfl⟩
      exact (min_le_right _ _).trans (hdZ.trans (hwt ▸ hx_le))
    · have hdX : C.distX ≤ hammingNorm L.zVec := by
        rw [distX_def]; exact Nat.sInf_le ⟨L.zVec, hz, hz_not, rfl⟩
      exact (min_le_left _ _).trans (hdX.trans (hwt ▸ hz_le))

/-- **CSS Coset Singleton Bound ($X$-direction)**: `C.distX ≤ C.hX.rank + 1` when `k > 0`. -/
theorem distX_le_rank_add_one {C : CSSCode rowX rowZ ι}
    (hk : 0 < C.toStabilizerCode.numLogicalQubits) : C.distX ≤ C.hX.rank + 1 := by
  obtain ⟨z, hz_mem, hz_not, hwt⟩ :=
    exists_mem_notMem_hammingNorm_le (C.generatedBy_lt_checkedBy_X hk)
  have hrk : C.hX.rank ≤ Fintype.card ι := by
    rw [← Matrix.finrank_generatedBy]; exact (Submodule.finrank_le _).trans (by simp)
  rw [Matrix.finrank_checkedBy] at hwt
  have hle : C.distX ≤ hammingNorm z :=
    Nat.sInf_le ⟨z, Matrix.mem_checkedBy_iff.mp hz_mem, hz_not, rfl⟩
  omega

/-- **CSS Coset Singleton Bound ($Z$-direction)**: `C.distZ ≤ C.hZ.rank + 1` when `k > 0`. -/
theorem distZ_le_rank_add_one {C : CSSCode rowX rowZ ι}
    (hk : 0 < C.toStabilizerCode.numLogicalQubits) : C.distZ ≤ C.hZ.rank + 1 :=
  C.swapXZ.distX_le_rank_add_one (by simpa using hk)

/-- **CSS Coset Singleton Bound**: `C.toStabilizerCode.minDist ≤ min C.hX.rank C.hZ.rank + 1`
whenever `0 < C.toStabilizerCode.numLogicalQubits`. -/
theorem minDist_le_min_rank_add_one {C : CSSCode rowX rowZ ι}
    (hk : 0 < C.toStabilizerCode.numLogicalQubits) :
    C.toStabilizerCode.minDist ≤ min C.hX.rank C.hZ.rank + 1 := by
  rw [C.minDist_toStabilizerCode hk]
  have hX := C.distX_le_rank_add_one hk
  have hZ := C.distZ_le_rank_add_one hk
  omega

/-- Block-diagonal replication of `C₀` across a finite index type `α`. -/
def replicate (C₀ : CSSCode rowX rowZ ι) (α : Type*) [Fintype α] [DecidableEq α] :
    CSSCode (α × rowX) (α × rowZ) (α × ι) where
  hX := Matrix.of fun ar bq ↦ if ar.1 = bq.1 then C₀.hX ar.2 bq.2 else 0
  hZ := Matrix.of fun ar bq ↦ if ar.1 = bq.1 then C₀.hZ ar.2 bq.2 else 0
  orth := by
    ext ⟨a₁, r₁⟩ ⟨a₂, r₂⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply,
      Fintype.sum_prod_type]
    by_cases ha : a₁ = a₂
    · subst ha
      rw [Finset.sum_eq_single a₁]
      · simpa [Matrix.mul_apply] using congrFun₂ C₀.orth r₁ r₂
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact (h (mem_univ a₁)).elim
    · refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      by_cases h1 : a₁ = b
      · subst h1; simp [Ne.symm ha]
      · simp [h1]

@[simp] theorem hX_replicate (C₀ : CSSCode rowX rowZ ι) (α : Type*) [Fintype α] [DecidableEq α] :
    (C₀.replicate α).hX =
      Matrix.of fun ar bq ↦ if ar.1 = bq.1 then C₀.hX ar.2 bq.2 else 0 := by rfl

@[simp] theorem hZ_replicate (C₀ : CSSCode rowX rowZ ι) (α : Type*) [Fintype α] [DecidableEq α] :
    (C₀.replicate α).hZ =
      Matrix.of fun ar bq ↦ if ar.1 = bq.1 then C₀.hZ ar.2 bq.2 else 0 := by rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma mem_generatedBy_blockDiag {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ]
    (M : Matrix ρ ι (ZMod 2)) {w : α × ι → ZMod 2} :
    w ∈ (Matrix.of fun (ar : α × ρ) (bq : α × ι) ↦
        if ar.1 = bq.1 then M ar.2 bq.2 else 0).generatedBy ↔
      ∀ a : α, (fun q ↦ w (a, q)) ∈ M.generatedBy := by
  simp only [Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨c, rfl⟩ a
    refine ⟨fun r ↦ c (a, r), funext fun q ↦ ?_⟩
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro h; exact (h (mem_univ a)).elim
  · intro hall
    choose c hc using hall
    refine ⟨fun ar ↦ c ar.1 ar.2, funext fun ⟨b, q⟩ ↦ ?_⟩
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b]
    · simpa [Matrix.vecMul, dotProduct] using congrFun (hc b) q
    · intro a _ hab; simp [hab]
    · intro h; exact (h (mem_univ b)).elim

/-- Logical qubit count of `C₀.replicate α`:
`Fintype.card α * C₀.toStabilizerCode.numLogicalQubits`. -/
theorem numLogicalQubits_replicate (C₀ : CSSCode rowX rowZ ι) (α : Type*) [Fintype α]
    [DecidableEq α] :
    (C₀.replicate α).toStabilizerCode.numLogicalQubits =
      Fintype.card α * C₀.toStabilizerCode.numLogicalQubits := by
  have hmem : ∀ v : α × ι → ZMod 2 × ZMod 2,
      v ∈ (C₀.replicate α).toStabilizerCode.symplecticSubspace ↔
        ∀ a : α, (fun q ↦ v (a, q)) ∈ C₀.toStabilizerCode.symplecticSubspace := by
    intro v
    rw [mem_symplecticSubspace_toStabilizerCode_iff]
    change _ ∈ (Matrix.of _).generatedBy ∧ _ ∈ (Matrix.of _).generatedBy ↔ _
    rw [mem_generatedBy_blockDiag, mem_generatedBy_blockDiag, ← forall_and]
    exact forall_congr' fun a ↦ mem_symplecticSubspace_toStabilizerCode_iff.symm
  let e : (C₀.replicate α).toStabilizerCode.symplecticSubspace ≃ₗ[ZMod 2]
      (α → C₀.toStabilizerCode.symplecticSubspace) :=
    { toFun := fun v a ↦ ⟨fun q ↦ v.val (a, q), (hmem v.val).mp v.property a⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ ⟨fun aq ↦ (f aq.1).val aq.2, (hmem _).mpr fun a ↦ (f a).property⟩
      left_inv := fun v ↦ by ext ⟨a, q⟩ <;> rfl
      right_inv := fun f ↦ by ext a q <;> rfl }
  have hle := C₀.toStabilizerCode.finrank_symplecticSubspace_le_card
  rw [StabilizerCode.numLogicalQubits_def, StabilizerCode.numLogicalQubits_def, e.finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod,
    ← Nat.mul_sub_left_distrib]

omit [Fintype rowX] [Fintype rowZ] [DecidableEq ι] in
private lemma mulVec_blockDiag_eq_zero_iff {α ρ : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix ρ ι (ZMod 2)) (v : α × ι → ZMod 2) :
    (Matrix.of fun (ar : α × ρ) (bq : α × ι) ↦
      if ar.1 = bq.1 then M ar.2 bq.2 else 0) *ᵥ v = 0 ↔
      ∀ a : α, M *ᵥ (fun q ↦ v (a, q)) = 0 := by
  constructor
  · intro hv a; ext r; have hr := congrFun hv (a, r)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply,
      Fintype.sum_prod_type] at hr
    rw [Finset.sum_eq_single a] at hr
    · simpa [Matrix.mulVec, dotProduct] using hr
    · intro b _ hba; simp [Ne.symm hba]
    · intro h; exact (h (mem_univ a)).elim
  · intro hall; ext ⟨a, r⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simpa [Matrix.mulVec, dotProduct] using congrFun (hall a) r
    · intro b _ hba; simp [Ne.symm hba]
    · intro h; exact (h (mem_univ a)).elim

/-- Extended minimum distance of `C₀.replicate α` for nonempty `α`. -/
theorem minDistENat_replicate (C₀ : CSSCode rowX rowZ ι) (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] :
    (C₀.replicate α).toStabilizerCode.minDistENat = C₀.toStabilizerCode.minDistENat := by
  let slice : α → PauliOp (α × ι) → PauliOp ι := fun a L ↦
    ⟨0, fun q ↦ L.xVec (a, q), fun q ↦ L.zVec (a, q)⟩
  have hcent : ∀ L : PauliOp (α × ι),
      L ∈ (C₀.replicate α).toStabilizerCode.centralizer ↔
        ∀ a : α, slice a L ∈ C₀.toStabilizerCode.centralizer := by
    intro L; simp only [mem_centralizer_toStabilizerCode_iff, replicate, slice]
    rw [mulVec_blockDiag_eq_zero_iff C₀.hX, mulVec_blockDiag_eq_zero_iff C₀.hZ, forall_and]
  have hsymp : ∀ L : PauliOp (α × ι),
      L.symplecticVec ∈ (C₀.replicate α).toStabilizerCode.symplecticSubspace ↔
        ∀ a : α, (slice a L).symplecticVec ∈ C₀.toStabilizerCode.symplecticSubspace := by
    intro L
    rw [mem_symplecticSubspace_toStabilizerCode_iff]
    change _ ∈ (Matrix.of _).generatedBy ∧ _ ∈ (Matrix.of _).generatedBy ↔ _
    rw [mem_generatedBy_blockDiag, mem_generatedBy_blockDiag, ← forall_and]
    refine forall_congr' fun a ↦ ?_
    simpa [PauliOp.symplecticVec_apply, slice] using
      (mem_symplecticSubspace_toStabilizerCode_iff (C := C₀) (v := (slice a L).symplecticVec)).symm
  have hwt_sum : ∀ L : PauliOp (α × ι), L.weight = ∑ a : α, (slice a L).weight := by
    intro L
    simp only [PauliOp.weight_eq_hammingNorm, hammingNorm, Finset.card_filter,
      Fintype.sum_prod_type, PauliOp.symplecticVec_apply, slice]
  rw [StabilizerCode.minDistENat_def, StabilizerCode.minDistENat_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨a₀⟩ := ‹Nonempty α›
    refine le_iInf₂ fun L₀ hL₀ ↦ ?_
    rw [StabilizerCode.isNontrivialLogical_def] at hL₀
    rcases hL₀ with ⟨hL₀c, hL₀s⟩
    let L : PauliOp (α × ι) :=
      ⟨0, fun aq ↦ if aq.1 = a₀ then L₀.xVec aq.2 else 0,
        fun aq ↦ if aq.1 = a₀ then L₀.zVec aq.2 else 0⟩
    have hslice_eq : (slice a₀ L).symplecticVec = L₀.symplecticVec := by
      funext q; simp [slice, L, PauliOp.symplecticVec_apply]
    have hLlog : (C₀.replicate α).toStabilizerCode.IsNontrivialLogical L := by
      rw [StabilizerCode.isNontrivialLogical_def]
      refine ⟨(hcent L).mpr fun a ↦ ?_, fun hs ↦ hL₀s (hslice_eq ▸ (hsymp L).mp hs a₀)⟩
      by_cases ha : a = a₀
      · subst ha
        exact StabilizerCode.mem_centralizer_iff_mem_orthogonal.mpr
          (hslice_eq ▸ StabilizerCode.mem_centralizer_iff_mem_orthogonal.mp hL₀c)
      · have heq : slice a L = 1 := by ext <;> simp [slice, L, ha]
        rw [heq]; exact C₀.toStabilizerCode.centralizer.one_mem
    have hLwt : L.weight = L₀.weight := by
      rw [hwt_sum L, Finset.sum_eq_single a₀]
      · rw [PauliOp.weight_eq_hammingNorm, PauliOp.weight_eq_hammingNorm, hslice_eq]
      · intro a _ ha
        rw [PauliOp.weight_eq_zero_iff_symplecticVec_eq_zero]
        funext q; simp [slice, L, ha, PauliOp.symplecticVec_apply]
      · intro h; exact (h (mem_univ a₀)).elim
    exact (iInf₂_le L hLlog).trans (by rw [hLwt])
  · refine le_iInf₂ fun L hL ↦ ?_
    rw [StabilizerCode.isNontrivialLogical_def] at hL
    rcases hL with ⟨hLc, hLs⟩
    rw [hsymp L, not_forall] at hLs
    obtain ⟨a₀, ha₀_not⟩ := hLs
    have ha₀_log : C₀.toStabilizerCode.IsNontrivialLogical (slice a₀ L) :=
      (C₀.toStabilizerCode.isNontrivialLogical_def _).mpr ⟨(hcent L).mp hLc a₀, ha₀_not⟩
    have hle : (slice a₀ L).weight ≤ L.weight := by
      rw [hwt_sum L]
      exact Finset.single_le_sum (f := fun a ↦ (slice a L).weight)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ a₀)
    exact (iInf₂_le (slice a₀ L) ha₀_log).trans (Nat.cast_le.mpr hle)

/-- Natural-valued minimum distance of `C₀.replicate α` for nonempty `α`. -/
theorem minDist_replicate (C₀ : CSSCode rowX rowZ ι) (α : Type*) [Fintype α] [DecidableEq α]
    [Nonempty α] :
    (C₀.replicate α).toStabilizerCode.minDist = C₀.toStabilizerCode.minDist := by
  rcases Nat.eq_zero_or_pos C₀.toStabilizerCode.numLogicalQubits with hk0 | hk
  · have hrep0 : (C₀.replicate α).toStabilizerCode.numLogicalQubits = 0 := by
      rw [C₀.numLogicalQubits_replicate α, hk0, mul_zero]
    rw [StabilizerCode.minDist_eq_zero_of_numLogicalQubits_eq_zero hrep0,
      StabilizerCode.minDist_eq_zero_of_numLogicalQubits_eq_zero hk0]
  · have hrep_pos : 0 < (C₀.replicate α).toStabilizerCode.numLogicalQubits := by
      rw [C₀.numLogicalQubits_replicate α]; exact Nat.mul_pos Fintype.card_pos hk
    have heq := C₀.minDistENat_replicate α
    rw [(C₀.replicate α).toStabilizerCode.minDistENat_eq_coe_minDist hrep_pos,
      C₀.toStabilizerCode.minDistENat_eq_coe_minDist hk] at heq
    exact Nat.cast_injective heq

end Main

/-! ### 5. Concrete benchmark witnesses: $[[4, 2, 2]]$ CSS code and $[[2, 0, \infty]]$ Bell state -/

section Witnesses

private lemma rank_allOnes {n : ℕ} [NeZero n] :
    (Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦ (1 : ZMod 2)).rank = 1 := by
  set M := Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦ (1 : ZMod 2)
  refine le_antisymm ((M.rank_le_card_height).trans (by simp)) (Nat.pos_of_ne_zero fun h0 ↦ ?_)
  rw [← Matrix.finrank_generatedBy, Submodule.finrank_eq_zero] at h0
  have hrow := M.row_mem_generatedBy 0
  rw [h0, Submodule.mem_bot] at hrow
  exact one_ne_zero (congrFun hrow ⟨0, NeZero.pos n⟩)

/-- The $[[4, 2, 2]]$ four-qubit CSS code with `hX = hZ = [1, 1, 1, 1]`, saturating the CSS coset
Singleton bound `minDist ≤ min hX.rank hZ.rank + 1 = 2`. -/
def fourTwoTwo : CSSCode (Fin 1) (Fin 1) (Fin 4) where
  hX := Matrix.of fun _ _ ↦ 1
  hZ := Matrix.of fun _ _ ↦ 1
  orth := by ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    mul_one, Matrix.zero_apply, Fin.sum_univ_four]; rfl

@[simp] theorem numLogicalQubits_fourTwoTwo :
    fourTwoTwo.toStabilizerCode.numLogicalQubits = 2 := by
  rw [fourTwoTwo.numLogicalQubits_toStabilizerCode]; simp [fourTwoTwo, rank_allOnes]

@[simp] theorem finrank_codeSubspace_fourTwoTwo :
    Module.finrank ℂ fourTwoTwo.toStabilizerCode.codeSubspace = 4 := by
  rw [fourTwoTwo.toStabilizerCode.finrank_codeSubspace, numLogicalQubits_fourTwoTwo]; norm_num

@[simp] theorem minDist_fourTwoTwo : fourTwoTwo.toStabilizerCode.minDist = 2 := by
  have hk : 0 < fourTwoTwo.toStabilizerCode.numLogicalQubits := by simp
  have hle : fourTwoTwo.toStabilizerCode.minDist ≤ 2 := by
    simpa [fourTwoTwo, rank_allOnes] using fourTwoTwo.minDist_le_min_rank_add_one hk
  have hge : 2 ≤ fourTwoTwo.toStabilizerCode.minDist := by
    rw [fourTwoTwo.minDist_toStabilizerCode hk, le_min_iff, distX_def, distZ_def]
    have hno1 : ∀ v : Fin 4 → ZMod 2, (∑ q : Fin 4, v q) = 0 → v ≠ 0 → 2 ≤ hammingNorm v := by
      intro v hvsum hv0
      have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv0
      by_contra hlt
      obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp (by omega : hammingNorm v = 1)
      have hmem : q₀ ∈ Finset.univ.filter (fun q ↦ v q ≠ 0) := hq₀ ▸ mem_singleton_self q₀
      have hvq₀ : v q₀ = 1 := (zmod2_cases (v q₀)).resolve_left (mem_filter.mp hmem).2
      have hsum1 : (∑ q : Fin 4, v q) = 1 := Finset.sum_eq_single q₀
        (fun q _ hne ↦ by by_contra hnz; exact hne (mem_singleton.mp (hq₀ ▸ mem_filter.mpr
          ⟨mem_univ q, hnz⟩))) (fun h ↦ (h (mem_univ q₀)).elim) |>.trans hvq₀
      exact one_ne_zero (hsum1.symm.trans hvsum)
    obtain ⟨z₀, hz₀, hz₀_not⟩ := fourTwoTwo.exists_mem_ker_HX_notMem_generatedBy_HZ hk
    obtain ⟨z, hz, hz_not, hwt⟩ := Nat.sInf_mem
      (s := {w | ∃ z, fourTwoTwo.hX *ᵥ z = 0 ∧
        z ∉ fourTwoTwo.hZ.generatedBy ∧ hammingNorm z = w})
      ⟨hammingNorm z₀, z₀, hz₀, hz₀_not, rfl⟩
    have hd : 2 ≤ sInf {w | ∃ z, fourTwoTwo.hX *ᵥ z = 0 ∧
        z ∉ fourTwoTwo.hZ.generatedBy ∧ hammingNorm z = w} := by
      rw [← hwt]
      exact hno1 z (by simpa [fourTwoTwo, Matrix.mulVec, dotProduct] using congrFun hz 0)
        fun h0 ↦ hz_not (h0 ▸ fourTwoTwo.hZ.generatedBy.zero_mem)
    exact ⟨hd, hd⟩
  omega

/-- The $[[2, 0, \infty]]$ two-qubit Bell stabilizer state with `hX = hZ = [1, 1]`, demonstrating
sharpness of `0 < numLogicalQubits`. -/
def bellState : CSSCode (Fin 1) (Fin 1) (Fin 2) where
  hX := Matrix.of fun _ _ ↦ 1
  hZ := Matrix.of fun _ _ ↦ 1
  orth := by ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    mul_one, Matrix.zero_apply, Fin.sum_univ_two]; rfl

@[simp] theorem numLogicalQubits_bellState :
    bellState.toStabilizerCode.numLogicalQubits = 0 := by
  rw [bellState.numLogicalQubits_toStabilizerCode]; simp [bellState, rank_allOnes]

@[simp] theorem finrank_codeSubspace_bellState :
    Module.finrank ℂ bellState.toStabilizerCode.codeSubspace = 1 := by
  rw [bellState.toStabilizerCode.finrank_codeSubspace, numLogicalQubits_bellState, pow_zero]

@[simp] theorem minDistENat_bellState :
    bellState.toStabilizerCode.minDistENat = ⊤ :=
  bellState.toStabilizerCode.minDistENat_eq_top_iff.mpr numLogicalQubits_bellState

@[simp] theorem minDist_bellState : bellState.toStabilizerCode.minDist = 0 :=
  StabilizerCode.minDist_eq_zero_of_numLogicalQubits_eq_zero numLogicalQubits_bellState

end Witnesses

end CSSCode

end InformationTheory.Coding
