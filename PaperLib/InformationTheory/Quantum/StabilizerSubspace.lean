module

public import PaperLib.InformationTheory.Quantum.SymplecticPoset
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quantum Stabilizer Subspaces, Dimension Formula, and Ashikhmin–Knill Theorem

Error-detection predicate `PaperLib.QuantumInformation.Detects`, stabilizer code subspace
`PaperLib.QuantumInformation.stabilizerSubmodule α β S` (the joint `+1`-eigenspace in
`EuclideanSpace ℂ (J → I → ZMod p)` of `S ≤ PaperLib.Matrix.quditErrorGroup α β J`), structural
theorems for nontrivial stabilizer codes (commutativity, trivial center intersection, symplectic
self-orthogonality, and the dimension law `finrank ℂ Q * Nat.card S = |F|^{|J|}`), and the
Ashikhmin–Knill error-detectability characterization
`PaperLib.QuantumInformation.detects_stabilizerSubmodule_iff`.

## Main declarations

- `PaperLib.QuantumInformation.Detects`, `PaperLib.QuantumInformation.detects_def`.
- `PaperLib.QuantumInformation.stabilizerSubmodule`,
  `PaperLib.QuantumInformation.stabilizerSubmodule_def`,
  `PaperLib.QuantumInformation.mem_stabilizerSubmodule_iff`.
- `PaperLib.QuantumInformation.commute_of_mem_stabilizerSubmodule_ne_bot`,
  `PaperLib.QuantumInformation.isAbelian_of_stabilizerSubmodule_ne_bot`,
  `PaperLib.QuantumInformation.disjoint_center_of_stabilizerSubmodule_ne_bot`,
  `PaperLib.QuantumInformation.symplecticCode_le_symplecticDual_of_stabilizerSubmodule_ne_bot`.
- `PaperLib.QuantumInformation.finrank_stabilizerSubmodule_mul_natCard_eq`,
  `PaperLib.QuantumInformation.natCard_symplecticCode_eq`,
  `PaperLib.QuantumInformation.natCard_symplecticDual_eq`.
- `PaperLib.QuantumInformation.detects_stabilizerSubmodule_iff`,
  `PaperLib.QuantumInformation.not_detects_stabilizerSubmodule_iff`,
  `PaperLib.QuantumInformation.detects_of_symplecticPosetWeight_lt`.

## References

* Mahir Bilen Can, *MDS Stabilizer Poset Codes*, arXiv:2410.20993 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace PaperLib.QuantumInformation

section StabilizerSubmodule
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Error-detection condition (Knill–Laflamme): a linear operator `M : Matrix V V ℂ` is detected by
a quantum code `Q ≤ EuclideanSpace ℂ V` if `⟪c₁, M c₂⟫ = λ ⟪c₁, c₂⟫` on `Q × Q` for some `λ : ℂ`.
-/
def Detects (Q : Submodule ℂ (EuclideanSpace ℂ V)) (M : Matrix V V ℂ) : Prop :=
  ∃ lam : ℂ, ∀ c₁ ∈ Q, ∀ c₂ ∈ Q, ⟪c₁, M.toEuclideanLin c₂⟫_ℂ = lam * ⟪c₁, c₂⟫_ℂ

/-- Definitional unfolding of `PaperLib.QuantumInformation.Detects`. -/
theorem detects_def (Q : Submodule ℂ (EuclideanSpace ℂ V)) (M : Matrix V V ℂ) :
    Detects Q M ↔
      ∃ lam : ℂ, ∀ c₁ ∈ Q, ∀ c₂ ∈ Q, ⟪c₁, M.toEuclideanLin c₂⟫_ℂ = lam * ⟪c₁, c₂⟫_ℂ := by
  rfl

private lemma toEuclideanLin_mul_aux (A B : Matrix V V ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul (EuclideanSpace.basisFun V ℂ).toBasis
    (EuclideanSpace.basisFun V ℂ).toBasis (EuclideanSpace.basisFun V ℂ).toBasis A B

private lemma toEuclideanLin_one_aux :
    (1 : Matrix V V ℂ).toEuclideanLin = LinearMap.id := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_one (EuclideanSpace.basisFun V ℂ).toBasis

private lemma trace_toEuclideanLin_aux (A : Matrix V V ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ V) A.toEuclideanLin = A.trace := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.trace_toLin_eq A (EuclideanSpace.basisFun V ℂ).toBasis

private lemma unitary_inner_toEuclideanLin (U : Matrix.unitaryGroup V ℂ)
    (x y : EuclideanSpace ℂ V) :
    ⟪(U : Matrix V V ℂ).toEuclideanLin x, (U : Matrix V V ℂ).toEuclideanLin y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hU : (U : Matrix V V ℂ)ᴴ * (U : Matrix V V ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp U.property
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    ← LinearMap.comp_apply, ← toEuclideanLin_mul_aux, hU, toEuclideanLin_one_aux,
    LinearMap.id_apply]

end StabilizerSubmodule

section StabilizerTheory
variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Quantum stabilizer code `Q(S) ≤ EuclideanSpace ℂ (J → I → ZMod p)` defined as the joint
`+1`-eigenspace of all operators in a subgroup `S ≤ PaperLib.Matrix.quditErrorGroup α β J`. -/
noncomputable def stabilizerSubmodule (α β : Module.Basis I (ZMod p) F)
    (S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)) :
    Submodule ℂ (EuclideanSpace ℂ (J → I → ZMod p)) :=
  ⨅ g ∈ S, LinearMap.ker
    ((g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ).toEuclideanLin - LinearMap.id)

/-- Definitional unfolding of `PaperLib.QuantumInformation.stabilizerSubmodule`. -/
theorem stabilizerSubmodule_def (α β : Module.Basis I (ZMod p) F)
    (S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)) :
    stabilizerSubmodule α β S =
      ⨅ g ∈ S, LinearMap.ker
        ((g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ).toEuclideanLin - LinearMap.id) := by
  rfl

/-- A state `ψ` belongs to `stabilizerSubmodule α β S` if and only if it is fixed by every operator
in `S`. -/
@[grind =]
theorem mem_stabilizerSubmodule_iff (α β : Module.Basis I (ZMod p) F)
    (S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J))
    (ψ : EuclideanSpace ℂ (J → I → ZMod p)) :
    ψ ∈ stabilizerSubmodule α β S ↔
      ∀ g ∈ S, (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ).toEuclideanLin ψ = ψ := by
  simp [stabilizerSubmodule_def, sub_eq_zero]

private lemma conjTranspose_toEuclideanLin_mem_stabilizerSubmodule
    {α β : Module.Basis I (ZMod p) F} {S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)}
    {ψ : EuclideanSpace ℂ (J → I → ZMod p)} (hψ : ψ ∈ stabilizerSubmodule α β S)
    {g : PaperLib.Matrix.quditErrorGroup α β J} (hg : g ∈ S) :
    (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)ᴴ.toEuclideanLin ψ = ψ := by
  have hinv : ((g⁻¹).val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
      (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)ᴴ := by
    change ((g.val⁻¹ : Matrix.unitaryGroup (J → I → ZMod p) ℂ) :
      Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
      (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)ᴴ
    rfl
  rw [← hinv]
  exact (mem_stabilizerSubmodule_iff α β S ψ).mp hψ g⁻¹ (S.inv_mem hg)

/-- Any two elements of a stabilizer subgroup `S` with `stabilizerSubmodule α β S ≠ ⊥` commute. -/
theorem commute_of_mem_stabilizerSubmodule_ne_bot
    {α β : Module.Basis I (ZMod p) F} {S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)}
    (hS : stabilizerSubmodule α β S ≠ ⊥)
    {g h : PaperLib.Matrix.quditErrorGroup α β J} (hg : g ∈ S) (hh : h ∈ S) :
    g * h = h * g := by
  obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨c₁, a₁, b₁, hc₁⟩ := (PaperLib.Matrix.mem_quditErrorGroup_iff_exists α β).mp g.property
  obtain ⟨c₂, a₂, b₂, hc₂⟩ := (PaperLib.Matrix.mem_quditErrorGroup_iff_exists α β).mp h.property
  set ω : ZMod p :=
    (∑ j : J, ∑ i : I, α.repr (a₂ j) i * β.repr (b₁ j) i) -
      ∑ j : J, ∑ i : I, α.repr (a₁ j) i * β.repr (b₂ j) i
  have hmat : ((g * h).val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
      WeylHeisenberg.rootOfUnity ω •
        ((h * g).val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) := by
    change (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
        (h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
      WeylHeisenberg.rootOfUnity ω •
        ((h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
          (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ))
    rw [hc₁, hc₂, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (WeylHeisenberg.rootOfUnity c₂),
      PaperLib.Matrix.quditPauli_mul_comm_coords, smul_smul,
      mul_comm _ (WeylHeisenberg.rootOfUnity ω), ← smul_smul]
  have h1 : ((g * h).val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ).toEuclideanLin ψ = ψ :=
    (mem_stabilizerSubmodule_iff α β S ψ).mp hψ (g * h) (S.mul_mem hg hh)
  have h2 : ((h * g).val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ).toEuclideanLin ψ = ψ :=
    (mem_stabilizerSubmodule_iff α β S ψ).mp hψ (h * g) (S.mul_mem hh hg)
  have hsmul : WeylHeisenberg.rootOfUnity ω • ψ = ψ := by
    calc WeylHeisenberg.rootOfUnity ω • ψ
        = WeylHeisenberg.rootOfUnity ω • ((h * g).val : Matrix _ _ ℂ).toEuclideanLin ψ := by rw [h2]
      _ = (WeylHeisenberg.rootOfUnity ω • ((h * g).val : Matrix _ _ ℂ)).toEuclideanLin ψ := by
          rw [map_smul, LinearMap.smul_apply]
      _ = ((g * h).val : Matrix _ _ ℂ).toEuclideanLin ψ := by rw [← hmat]
      _ = ψ := h1
  have hroot : WeylHeisenberg.rootOfUnity ω = 1 :=
    smul_left_injective ℂ hψ0 (by simpa using hsmul)
  apply Subtype.ext; apply Subtype.ext
  rw [hmat, hroot, one_smul]

/-- Any stabilizer subgroup `S` with a nontrivial joint `+1`-eigenspace
`stabilizerSubmodule α β S ≠ ⊥` is abelian. -/
theorem isAbelian_of_stabilizerSubmodule_ne_bot
    {α β : Module.Basis I (ZMod p) F} {S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)}
    (hS : stabilizerSubmodule α β S ≠ ⊥) :
    IsMulCommutative S :=
  ⟨⟨fun g h ↦ Subtype.ext (commute_of_mem_stabilizerSubmodule_ne_bot hS g.property h.property)⟩⟩

/-- Any stabilizer subgroup `S` with `stabilizerSubmodule α β S ≠ ⊥` meets the center of
`PaperLib.Matrix.quditErrorGroup α β J` trivially. -/
theorem disjoint_center_of_stabilizerSubmodule_ne_bot
    {α β : Module.Basis I (ZMod p) F} {S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)}
    (hS : stabilizerSubmodule α β S ≠ ⊥) :
    Disjoint S (Subgroup.center (PaperLib.Matrix.quditErrorGroup α β J)) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro g ⟨hgS, hgZ⟩
  obtain ⟨c, a, b, hmat⟩ := (PaperLib.Matrix.mem_quditErrorGroup_iff_exists α β).mp g.property
  have hcomm : ∀ a' b' : J → F,
      (∑ j : J, ∑ i : I, α.repr (a' j) i * β.repr (b j) i) =
        ∑ j : J, ∑ i : I, α.repr (a j) i * β.repr (b' j) i := fun a' b' ↦ by
    let V : PaperLib.Matrix.quditErrorGroup α β J :=
      ⟨⟨Matrix.quditPauli α β a' b', Matrix.quditPauli_mem_unitaryGroup α β a' b'⟩,
        PaperLib.Matrix.quditPauli_unitary_mem_quditErrorGroup α β a' b'⟩
    have hVg : (V.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
        (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
        (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
          (V.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) :=
      congrArg (fun x : PaperLib.Matrix.quditErrorGroup α β J ↦
        (x.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ))
        ((Subgroup.mem_center_iff.mp hgZ) V)
    change Matrix.quditPauli α β a' b' * (g.val : Matrix _ _ ℂ) =
      (g.val : Matrix _ _ ℂ) * Matrix.quditPauli α β a' b' at hVg
    rw [hmat, mul_smul_comm, smul_mul_assoc] at hVg
    have hc : WeylHeisenberg.rootOfUnity c ≠ 0 := by
      rw [WeylHeisenberg.rootOfUnity_def]; exact Complex.exp_ne_zero _
    have hp_eq := (smul_right_inj hc).mp hVg.symm
    rw [PaperLib.Matrix.quditPauli_mul_comm_coords] at hp_eq
    have hunit : Matrix.quditPauli α β a' b' * Matrix.quditPauli α β a b ≠ 0 := by
      intro h0
      have h1 : (Matrix.quditPauli α β a' b' * Matrix.quditPauli α β a b) *
          (Matrix.quditPauli α β a b)ᴴ * (Matrix.quditPauli α β a' b')ᴴ = 1 := by
        rw [Matrix.mul_assoc (Matrix.quditPauli α β a' b') (Matrix.quditPauli α β a b),
          Matrix.quditPauli_mul_conjTranspose_self, Matrix.mul_one,
          Matrix.quditPauli_mul_conjTranspose_self]
      rw [h0, Matrix.zero_mul, Matrix.zero_mul] at h1
      exact (one_ne_zero : (1 : ℂ) ≠ 0)
        (by simpa using congr_fun₂ h1.symm (fun _ _ ↦ 0) (fun _ _ ↦ 0))
    have hroot : WeylHeisenberg.rootOfUnity
        ((∑ j : J, ∑ i : I, α.repr (a' j) i * β.repr (b j) i) -
          ∑ j : J, ∑ i : I, α.repr (a j) i * β.repr (b' j) i) = 1 :=
      smul_left_injective ℂ hunit (by simpa using hp_eq)
    exact sub_eq_zero.mp ((WeylHeisenberg.rootOfUnity_eq_one_iff _).mp hroot)
  have hb : b = 0 := by
    ext j
    apply β.repr.injective
    ext i
    have h0 := hcomm (Pi.single j (α i)) 0
    simp only [map_zero, FunLike.coe_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h0
    rw [Finset.sum_eq_single j] at h0
    · rw [Pi.single_eq_same, Finset.sum_eq_single i] at h0
      · simpa using h0
      · intro k _ hki; simp [Module.Basis.repr_self, hki.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have ha : a = 0 := by
    ext j
    apply α.repr.injective
    ext i
    have h0 := (hcomm 0 (Pi.single j (β i))).symm
    simp only [map_zero, FunLike.coe_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h0
    rw [Finset.sum_eq_single j] at h0
    · rw [Pi.single_eq_same, Finset.sum_eq_single i] at h0
      · simpa using h0
      · intro k _ hki; simp [Module.Basis.repr_self, hki.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  subst ha hb
  obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  have hgψ : (g.val : Matrix _ _ ℂ).toEuclideanLin ψ = ψ :=
    (mem_stabilizerSubmodule_iff α β S ψ).mp hψ g hgS
  rw [hmat, Matrix.quditPauli_zero_zero, map_smul, toEuclideanLin_one_aux, LinearMap.smul_apply,
    LinearMap.id_apply] at hgψ
  have hroot : WeylHeisenberg.rootOfUnity c = 1 :=
    smul_left_injective ℂ hψ0 (by simpa using hgψ)
  apply Subtype.ext; apply Subtype.ext
  rw [hmat, Matrix.quditPauli_zero_zero, hroot, one_smul]
  rfl

/-- The symplectic coordinate code `PaperLib.Matrix.symplecticCode hαβ S` of a stabilizer subgroup
with `stabilizerSubmodule α β S ≠ ⊥` is self-orthogonal under the trace-symplectic pairing. -/
theorem symplecticCode_le_symplecticDual_of_stabilizerSubmodule_ne_bot
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)} (hS : stabilizerSubmodule α β S ≠ ⊥) :
    PaperLib.Matrix.symplecticCode hαβ S ≤
      PaperLib.AddSubgroup.symplecticDual p (PaperLib.Matrix.symplecticCode hαβ S) := by
  intro v hv
  rw [PaperLib.AddSubgroup.mem_symplecticDual_iff]
  intro u hu
  rw [PaperLib.Matrix.mem_symplecticCode_iff] at hu hv
  rcases hu with ⟨g, hg, rfl⟩
  rcases hv with ⟨h, hh, rfl⟩
  exact (PaperLib.Matrix.quditErrorGroup.mul_comm_iff hαβ g h).mp
    (commute_of_mem_stabilizerSubmodule_ne_bot hS hg hh)

private noncomputable def stabilizerFinset (α β : Module.Basis I (ZMod p) F)
    (S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)) :
    Finset (PaperLib.Matrix.quditErrorGroup α β J) := by
  classical
  let _ := Fintype.ofFinite (PaperLib.Matrix.quditErrorGroup α β J)
  exact Finset.univ.filter (· ∈ S)

private lemma mem_stabilizerFinset_iff (α β : Module.Basis I (ZMod p) F)
    (S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J))
    (g : PaperLib.Matrix.quditErrorGroup α β J) :
    g ∈ stabilizerFinset α β S ↔ g ∈ S := by
  classical
  simp [stabilizerFinset]

private lemma card_stabilizerFinset_eq (α β : Module.Basis I (ZMod p) F)
    (S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)) :
    (stabilizerFinset α β S).card = Nat.card S := by
  classical
  let _ := Fintype.ofFinite (PaperLib.Matrix.quditErrorGroup α β J)
  let _ := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

private noncomputable def stabilizerProjectorMatrix (α β : Module.Basis I (ZMod p) F)
    (S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)) :
    Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ :=
  ((stabilizerFinset α β S).card : ℂ)⁻¹ •
    ∑ g ∈ stabilizerFinset α β S,
      (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)

private lemma stabilizerProjectorMatrix_mul_left
    (α β : Module.Basis I (ZMod p) F) (S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J))
    {h : PaperLib.Matrix.quditErrorGroup α β J} (hh : h ∈ S) :
    (h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) * stabilizerProjectorMatrix α β S =
      stabilizerProjectorMatrix α β S := by
  rw [stabilizerProjectorMatrix, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun g _ ↦ h * g) (fun g hg ↦ ?_) (fun g₁ _ g₂ _ heq ↦ ?_)
    (fun g' hg' ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_stabilizerFinset_iff] at hg ⊢
    exact S.mul_mem hh hg
  · exact mul_left_cancel heq
  · simp only [mem_stabilizerFinset_iff] at hg' ⊢
    exact ⟨h⁻¹ * g', S.mul_mem (S.inv_mem hh) hg', by group⟩

private lemma stabilizerProjectorMatrix_conjTranspose
    (α β : Module.Basis I (ZMod p) F) (S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)) :
    (stabilizerProjectorMatrix α β S)ᴴ = stabilizerProjectorMatrix α β S := by
  rw [stabilizerProjectorMatrix, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hstar : star (((stabilizerFinset α β S).card : ℂ)⁻¹) =
      ((stabilizerFinset α β S).card : ℂ)⁻¹ := by
    simp
  rw [hstar]
  congr 1
  refine Finset.sum_bij (fun g _ ↦ g⁻¹) (fun g hg ↦ ?_) (fun g₁ _ g₂ _ heq ↦ ?_)
    (fun g' hg' ↦ ?_) (fun g _ ↦ ?_)
  · simp only [mem_stabilizerFinset_iff] at hg ⊢
    exact S.inv_mem hg
  · exact inv_injective heq
  · simp only [mem_stabilizerFinset_iff] at hg' ⊢
    exact ⟨g'⁻¹, S.inv_mem hg', inv_inv g'⟩
  · change (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)ᴴ =
      ((g.val⁻¹ : Matrix.unitaryGroup (J → I → ZMod p) ℂ) :
        Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)
    rfl

private lemma stabilizerProjector_isProj
    (α β : Module.Basis I (ZMod p) F) (S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)) :
    LinearMap.IsProj (stabilizerSubmodule α β S)
      (stabilizerProjectorMatrix α β S).toEuclideanLin := by
  have hpos : 0 < (stabilizerFinset α β S).card :=
    Finset.card_pos.mpr ⟨1, (mem_stabilizerFinset_iff α β S 1).mpr S.one_mem⟩
  have hcard_ne : ((stabilizerFinset α β S).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  refine ⟨fun x ↦ ?_, fun ψ hψ ↦ ?_⟩
  · rw [mem_stabilizerSubmodule_iff]
    intro h hh
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_aux,
      stabilizerProjectorMatrix_mul_left α β S hh]
  · change (stabilizerProjectorMatrix α β S).toEuclideanLin ψ = ψ
    rw [stabilizerProjectorMatrix, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
    have hsum : ∑ g ∈ stabilizerFinset α β S,
        (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ).toEuclideanLin ψ =
        ∑ _g ∈ stabilizerFinset α β S, ψ :=
      Finset.sum_congr rfl fun g hg ↦
        (mem_stabilizerSubmodule_iff α β S ψ).mp hψ g ((mem_stabilizerFinset_iff α β S g).mp hg)
    rw [hsum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hcard_ne, one_smul]

/-- For a stabilizer subgroup `S` with `stabilizerSubmodule α β S ≠ ⊥`, the symplectic coordinate
projection is injective on `S`, so
`Nat.card (PaperLib.Matrix.symplecticCode hαβ S) = Nat.card S`. -/
theorem natCard_symplecticCode_eq
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)} (hS : stabilizerSubmodule α β S ≠ ⊥) :
    Nat.card (PaperLib.Matrix.symplecticCode hαβ S) = Nat.card S := by
  have hinj : Set.InjOn (PaperLib.Matrix.quditErrorGroup.toSymplecticFun hαβ)
      (S : Set (PaperLib.Matrix.quditErrorGroup α β J)) := by
    intro g₁ hg₁ g₂ hg₂ h12
    have hz : g₁ * g₂⁻¹ ∈ Subgroup.center (PaperLib.Matrix.quditErrorGroup α β J) := by
      rw [PaperLib.Matrix.mem_center_quditErrorGroup_iff hαβ,
        PaperLib.Matrix.quditErrorGroup.toSymplecticFun_mul,
        PaperLib.Matrix.quditErrorGroup.toSymplecticFun_inv, h12, add_neg_cancel]
    have hSmem : g₁ * g₂⁻¹ ∈ S := S.mul_mem hg₁ (S.inv_mem hg₂)
    have hinf : S ⊓ Subgroup.center (PaperLib.Matrix.quditErrorGroup α β J) = ⊥ :=
      disjoint_iff.mp (disjoint_center_of_stabilizerSubmodule_ne_bot hS)
    have hmem_bot : g₁ * g₂⁻¹ ∈ (⊥ : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)) :=
      hinf ▸ (⟨hSmem, hz⟩ :
        g₁ * g₂⁻¹ ∈ S ⊓ Subgroup.center (PaperLib.Matrix.quditErrorGroup α β J))
    have hdisj : g₁ * g₂⁻¹ = 1 := Subgroup.mem_bot.mp hmem_bot
    exact mul_inv_eq_one.mp hdisj
  have himg : (PaperLib.Matrix.symplecticCode hαβ S : Set ((J → F) × (J → F))) =
      PaperLib.Matrix.quditErrorGroup.toSymplecticFun hαβ ''
        (S : Set (PaperLib.Matrix.quditErrorGroup α β J)) := by
    ext u
    exact PaperLib.Matrix.mem_symplecticCode_iff hαβ S u
  change Nat.card (PaperLib.Matrix.symplecticCode hαβ S : Set ((J → F) × (J → F))) =
    Nat.card (S : Set (PaperLib.Matrix.quditErrorGroup α β J))
  rw [himg]
  exact Nat.card_image_of_injOn hinj

end StabilizerTheory

section StabilizerFintype
variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Fintype F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Dimension formula for a nontrivial quantum stabilizer code:
`Module.finrank ℂ (stabilizerSubmodule α β S) * Nat.card S = (Fintype.card F) ^ (Fintype.card J)`.
-/
theorem finrank_stabilizerSubmodule_mul_natCard_eq
    {α β : Module.Basis I (ZMod p) F} {S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)}
    (hS : stabilizerSubmodule α β S ≠ ⊥) :
    Module.finrank ℂ (stabilizerSubmodule α β S) * Nat.card S =
      (Fintype.card F) ^ (Fintype.card J) := by
  classical
  have hpos : 0 < (stabilizerFinset α β S).card :=
    Finset.card_pos.mpr ⟨1, (mem_stabilizerFinset_iff α β S 1).mpr S.one_mem⟩
  have hcard_ne : ((stabilizerFinset α β S).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have htr_proj : LinearMap.trace ℂ (EuclideanSpace ℂ (J → I → ZMod p))
      (stabilizerProjectorMatrix α β S).toEuclideanLin =
      (Module.finrank ℂ (stabilizerSubmodule α β S) : ℂ) :=
    (stabilizerProjector_isProj α β S).trace
  have htr_mat : LinearMap.trace ℂ (EuclideanSpace ℂ (J → I → ZMod p))
      (stabilizerProjectorMatrix α β S).toEuclideanLin =
      (stabilizerProjectorMatrix α β S).trace :=
    trace_toEuclideanLin_aux _
  obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  have htr_each : ∀ g ∈ stabilizerFinset α β S,
      (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ).trace =
        if g = 1 then ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) else 0 := fun g hg ↦ by
    rw [mem_stabilizerFinset_iff] at hg
    obtain ⟨c, a, b, hmat⟩ := (PaperLib.Matrix.mem_quditErrorGroup_iff_exists α β).mp g.property
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      have hgψ : (g.val : Matrix _ _ ℂ).toEuclideanLin ψ = ψ :=
        (mem_stabilizerSubmodule_iff α β S ψ).mp hψ g hg
      rw [hmat, Matrix.quditPauli_zero_zero, map_smul, toEuclideanLin_one_aux,
        LinearMap.smul_apply, LinearMap.id_apply] at hgψ
      have hroot : WeylHeisenberg.rootOfUnity c = 1 :=
        smul_left_injective ℂ hψ0 (by simpa using hgψ)
      have hg1 : g = 1 := by
        apply Subtype.ext; apply Subtype.ext
        rw [hmat, Matrix.quditPauli_zero_zero, hroot, one_smul]; rfl
      subst hg1
      simp [Matrix.trace_one, PaperLib.Matrix.card_quditIndex_eq α]
    · have hg1 : g ≠ 1 := by
        rintro rfl
        have h1 : (1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
            WeylHeisenberg.rootOfUnity c • Matrix.quditPauli α β a b := hmat
        have h0 : (1 : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
            WeylHeisenberg.rootOfUnity (0 : ZMod p) • Matrix.quditPauli α β 0 0 := by simp
        obtain ⟨_, ha0, hb0⟩ :=
          PaperLib.Matrix.eq_of_rootOfUnity_smul_quditPauli_eq α β (h0.symm.trans h1)
        exact hab ⟨ha0.symm, hb0.symm⟩
      simp [hg1, hmat, Matrix.trace_smul, Matrix.trace_quditPauli, hab]
  have htr_sum : (stabilizerProjectorMatrix α β S).trace =
      ((stabilizerFinset α β S).card : ℂ)⁻¹ *
        ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) := by
    rw [stabilizerProjectorMatrix, Matrix.trace_smul, Matrix.trace_sum,
      Finset.sum_congr rfl htr_each]
    simp only [Finset.sum_ite_eq', mem_stabilizerFinset_iff, S.one_mem, ↓reduceIte, smul_eq_mul]
  have hC : (Module.finrank ℂ (stabilizerSubmodule α β S) : ℂ) *
        ((stabilizerFinset α β S).card : ℂ) =
      ((Fintype.card F ^ Fintype.card J : ℕ) : ℂ) := by
    rw [← htr_proj, htr_mat, htr_sum, mul_right_comm, inv_mul_cancel₀ hcard_ne, one_mul]
  rw [← card_stabilizerFinset_eq]
  exact_mod_cast hC

/-- Cardinality of the symplectic dual of `PaperLib.Matrix.symplecticCode hαβ S` in terms of the
complex dimension of `stabilizerSubmodule α β S`. -/
theorem natCard_symplecticDual_eq
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)} (hS : stabilizerSubmodule α β S ≠ ⊥) :
    Nat.card (PaperLib.AddSubgroup.symplecticDual p (PaperLib.Matrix.symplecticCode hαβ S)) =
      Module.finrank ℂ (stabilizerSubmodule α β S) * (Fintype.card F) ^ (Fintype.card J) := by
  have hdual := PaperLib.AddSubgroup.natCard_mul_natCard_symplecticDual p
    (PaperLib.Matrix.symplecticCode hαβ S)
  have hcode := natCard_symplecticCode_eq hαβ hS
  have hfin := finrank_stabilizerSubmodule_mul_natCard_eq hS
  have hpos : 0 < Nat.card S := Nat.card_pos
  have hmul : Nat.card S *
        Nat.card (PaperLib.AddSubgroup.symplecticDual p (PaperLib.Matrix.symplecticCode hαβ S)) =
      Nat.card S * (Module.finrank ℂ (stabilizerSubmodule α β S) *
        (Fintype.card F) ^ (Fintype.card J)) := by
    calc Nat.card S *
          Nat.card (PaperLib.AddSubgroup.symplecticDual p (PaperLib.Matrix.symplecticCode hαβ S))
        = Nat.card (PaperLib.Matrix.symplecticCode hαβ S) *
            Nat.card (PaperLib.AddSubgroup.symplecticDual p
              (PaperLib.Matrix.symplecticCode hαβ S)) := by rw [hcode]
      _ = (Nat.card F) ^ (2 * Fintype.card J) := hdual
      _ = (Fintype.card F ^ Fintype.card J) * (Fintype.card F ^ Fintype.card J) := by
          rw [Nat.card_eq_fintype_card, two_mul, pow_add]
      _ = (Module.finrank ℂ (stabilizerSubmodule α β S) * Nat.card S) *
            (Fintype.card F ^ Fintype.card J) := by rw [hfin]
      _ = Nat.card S * (Module.finrank ℂ (stabilizerSubmodule α β S) *
            (Fintype.card F) ^ (Fintype.card J)) := by ring
  exact Nat.mul_left_cancel hpos hmul

end StabilizerFintype

section StabilizerDetection
variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- **Ashikhmin–Knill Error Detectability Theorem**: an error `g` in
`PaperLib.Matrix.quditErrorGroup α β J` is detected by the nontrivial stabilizer code
`stabilizerSubmodule α β S` if and only if either `g` lies in `Subgroup.center _ ⊔ S` (a
trivial/stabilizer-equivalent error) or `g` fails to commute with some element of `S`
(`g ∉ Subgroup.centralizer S`). -/
theorem detects_stabilizerSubmodule_iff
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)} (hS : stabilizerSubmodule α β S ≠ ⊥)
    (g : PaperLib.Matrix.quditErrorGroup α β J) :
    Detects (stabilizerSubmodule α β S)
        (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) ↔
      g ∈ Subgroup.center (PaperLib.Matrix.quditErrorGroup α β J) ⊔ S ∨
        g ∉ Subgroup.centralizer (S : Set (PaperLib.Matrix.quditErrorGroup α β J)) := by
  classical
  let _ := Fintype.ofFinite F
  let Q := stabilizerSubmodule α β S
  let G : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ := g.val
  constructor
  · rintro ⟨lam, hlam⟩
    rw [or_iff_not_imp_right, not_not]
    intro hcent
    obtain ⟨ψ, hψ, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
    have hGψ : G.toEuclideanLin ψ ∈ Q := by
      rw [mem_stabilizerSubmodule_iff]
      intro s hs
      have hcomm : (s.val : Matrix _ _ ℂ) * G = G * (s.val : Matrix _ _ ℂ) :=
        congrArg (fun x : PaperLib.Matrix.quditErrorGroup α β J ↦
          (x.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ))
          ((Subgroup.mem_centralizer_iff.mp hcent) s hs)
      rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_aux, hcomm, toEuclideanLin_mul_aux,
        LinearMap.comp_apply, (mem_stabilizerSubmodule_iff α β S ψ).mp hψ s hs]
    have h1 : ⟪G.toEuclideanLin ψ, G.toEuclideanLin ψ⟫_ℂ = lam * ⟪G.toEuclideanLin ψ, ψ⟫_ℂ :=
      hlam (G.toEuclideanLin ψ) hGψ ψ hψ
    have h2 : ⟪ψ, G.toEuclideanLin ψ⟫_ℂ = lam * ⟪ψ, ψ⟫_ℂ := hlam ψ hψ ψ hψ
    have h2' : ⟪G.toEuclideanLin ψ, ψ⟫_ℂ = star lam * ⟪ψ, ψ⟫_ℂ := by
      have hconj := congrArg star h2
      simpa [inner_conj_symm, mul_comm] using hconj
    have hnorm : ⟪G.toEuclideanLin ψ, G.toEuclideanLin ψ⟫_ℂ = ⟪ψ, ψ⟫_ℂ :=
      unitary_inner_toEuclideanLin g.val ψ ψ
    have hinner_ne : ⟪ψ, ψ⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hψ0
    have hlam_unit : lam * star lam = 1 := by
      apply mul_right_cancel₀ hinner_ne
      calc (lam * star lam) * ⟪ψ, ψ⟫_ℂ
          = lam * (star lam * ⟪ψ, ψ⟫_ℂ) := by ring
        _ = lam * ⟪G.toEuclideanLin ψ, ψ⟫_ℂ := by rw [← h2']
        _ = ⟪G.toEuclideanLin ψ, G.toEuclideanLin ψ⟫_ℂ := h1.symm
        _ = 1 * ⟪ψ, ψ⟫_ℂ := by rw [hnorm, one_mul]
    have hlam_ne : lam ≠ 0 := left_ne_zero_of_mul_eq_one hlam_unit
    let P := stabilizerProjectorMatrix α β S
    let TP := P.toEuclideanLin
    have hproj := stabilizerProjector_isProj α β S
    have hTP_sa : ∀ x y, ⟪TP x, y⟫_ℂ = ⟪x, TP y⟫_ℂ := fun x y ↦ by
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        stabilizerProjectorMatrix_conjTranspose]
    have hTP_idemp : ∀ y, TP (TP y) = TP y := fun y ↦ hproj.map_id _ (hproj.map_mem y)
    have hcomp : TP.comp (G.toEuclideanLin.comp TP) = lam • TP := by
      refine LinearMap.ext fun x ↦ ext_inner_left (𝕜 := ℂ) fun u ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.smul_apply]
      rw [← hTP_sa, hlam (TP u) (hproj.map_mem u) (TP x) (hproj.map_mem x),
        hTP_sa, hTP_idemp x, inner_smul_right]
    have htr1 : LinearMap.trace ℂ (EuclideanSpace ℂ (J → I → ZMod p))
        (TP.comp (G.toEuclideanLin.comp TP)) = lam * (Module.finrank ℂ Q : ℂ) := by
      rw [hcomp, map_smul, hproj.trace, smul_eq_mul]
    have htr2 : LinearMap.trace ℂ (EuclideanSpace ℂ (J → I → ZMod p))
        (TP.comp (G.toEuclideanLin.comp TP)) = (P * G).trace := by
      have hTP2 : TP * TP = TP := LinearMap.ext hTP_idemp
      change LinearMap.trace ℂ (EuclideanSpace ℂ (J → I → ZMod p))
        (TP * (G.toEuclideanLin * TP)) = (P * G).trace
      rw [LinearMap.trace_mul_comm, mul_assoc, hTP2, LinearMap.trace_mul_comm]
      change LinearMap.trace ℂ (EuclideanSpace ℂ (J → I → ZMod p))
        (TP.comp G.toEuclideanLin) = (P * G).trace
      rw [← toEuclideanLin_mul_aux, trace_toEuclideanLin_aux]
    have hfin_pos : 0 < Module.finrank ℂ Q :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hS)
    have hPG_ne : (P * G).trace ≠ 0 := by
      rw [← htr2, htr1]
      exact mul_ne_zero hlam_ne (Nat.cast_ne_zero.mpr hfin_pos.ne')
    have hPG_sum : (P * G).trace = ((stabilizerFinset α β S).card : ℂ)⁻¹ *
        ∑ s ∈ stabilizerFinset α β S,
          ((s * g).val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ).trace := by
      rw [show P = stabilizerProjectorMatrix α β S from rfl, stabilizerProjectorMatrix,
        Matrix.smul_mul, Finset.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
      rfl
    rw [hPG_sum] at hPG_ne
    have hsum_ne : ∑ s ∈ stabilizerFinset α β S,
        ((s * g).val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ).trace ≠ 0 :=
      right_ne_zero_of_mul hPG_ne
    obtain ⟨s, hsFin, hs_tr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
    have hs : s ∈ S := (mem_stabilizerFinset_iff α β S s).mp hsFin
    obtain ⟨c, hc⟩ := PaperLib.Matrix.quditErrorGroup.exists_rootOfUnity_smul hαβ (s * g)
    set w := PaperLib.Matrix.quditErrorGroup.toSymplecticFun hαβ (s * g)
    rw [hc, Matrix.trace_smul, Matrix.trace_quditPauli, smul_eq_mul] at hs_tr
    have hw0 : w.1 = 0 ∧ w.2 = 0 := by
      by_contra hne
      simp [hne] at hs_tr
    have hsgZ : s * g ∈ Subgroup.center (PaperLib.Matrix.quditErrorGroup α β J) :=
      (PaperLib.Matrix.mem_center_quditErrorGroup_iff hαβ).mpr (Prod.ext hw0.1 hw0.2)
    have hg_eq : g = s⁻¹ * (s * g) := by group
    rw [hg_eq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (S.inv_mem hs)) (Subgroup.mem_sup_left hsgZ)
  · rintro (hsup | hncent)
    · rw [PaperLib.Matrix.quditErrorGroup.mem_center_sup_iff hαβ,
        PaperLib.Matrix.mem_symplecticCode_iff] at hsup
      obtain ⟨s, hs, hsg⟩ := hsup
      have hz : g * s⁻¹ ∈ Subgroup.center (PaperLib.Matrix.quditErrorGroup α β J) := by
        rw [PaperLib.Matrix.mem_center_quditErrorGroup_iff hαβ,
          PaperLib.Matrix.quditErrorGroup.toSymplecticFun_mul,
          PaperLib.Matrix.quditErrorGroup.toSymplecticFun_inv, hsg, add_neg_cancel]
      obtain ⟨c, hc⟩ := (PaperLib.Matrix.mem_center_quditErrorGroup_iff_exists hαβ).mp hz
      have hg_eq : g = (g * s⁻¹) * s := by group
      have hmat_eq : G = ((g * s⁻¹).val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
          (s.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) :=
        congrArg (fun x : PaperLib.Matrix.quditErrorGroup α β J ↦
          (x.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)) hg_eq
      have hG : G = WeylHeisenberg.rootOfUnity c •
          (s.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) := by
        rw [hmat_eq, hc, smul_mul_assoc, one_mul]
      refine ⟨WeylHeisenberg.rootOfUnity c, fun c₁ _ c₂ hc₂ ↦ ?_⟩
      change ⟪c₁, G.toEuclideanLin c₂⟫_ℂ = WeylHeisenberg.rootOfUnity c * ⟪c₁, c₂⟫_ℂ
      rw [hG, map_smul, LinearMap.smul_apply,
        (mem_stabilizerSubmodule_iff α β S c₂).mp hc₂ s hs, inner_smul_right]
    · rw [Subgroup.mem_centralizer_iff] at hncent
      push Not at hncent
      obtain ⟨s, hs, hcomm_ne⟩ := hncent
      have hcomm_ne' : g * s ≠ s * g := Ne.symm hcomm_ne
      set ω := PaperLib.Matrix.traceSymplecticForm p
        (PaperLib.Matrix.quditErrorGroup.toSymplecticFun hαβ g)
        (PaperLib.Matrix.quditErrorGroup.toSymplecticFun hαβ s)
      have hω_ne : ω ≠ 0 := mt (PaperLib.Matrix.quditErrorGroup.mul_comm_iff hαβ g s).mpr hcomm_ne'
      have hroot_ne : WeylHeisenberg.rootOfUnity ω ≠ 1 :=
        mt (WeylHeisenberg.rootOfUnity_eq_one_iff ω).mp hω_ne
      obtain ⟨c₁, hc₁⟩ := PaperLib.Matrix.quditErrorGroup.exists_rootOfUnity_smul hαβ g
      obtain ⟨c₂, hc₂⟩ := PaperLib.Matrix.quditErrorGroup.exists_rootOfUnity_smul hαβ s
      have hGs : G * (s.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
          WeylHeisenberg.rootOfUnity ω •
            ((s.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) * G) := by
        change (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
            (s.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
          WeylHeisenberg.rootOfUnity ω •
            ((s.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
              (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ))
        rw [hc₁, hc₂, smul_mul_smul_comm, smul_mul_smul_comm,
          mul_comm (WeylHeisenberg.rootOfUnity c₂), Matrix.quditPauli_mul_comm hαβ, smul_smul,
          mul_comm _ (WeylHeisenberg.rootOfUnity _), ← smul_smul]
        congr 2
        dsimp [ω]
        rw [PaperLib.Matrix.traceSymplecticForm_def,
          Matrix.quditSymplecticTrace_comm p
            (PaperLib.Matrix.quditErrorGroup.toSymplecticFun hαβ g).2
            (PaperLib.Matrix.quditErrorGroup.toSymplecticFun hαβ s).1,
          Matrix.quditSymplecticTrace_comm p
            (PaperLib.Matrix.quditErrorGroup.toSymplecticFun hαβ s).2
            (PaperLib.Matrix.quditErrorGroup.toSymplecticFun hαβ g).1]
      refine ⟨0, fun c₁ hc₁ c₂ hc₂ ↦ ?_⟩
      change ⟪c₁, G.toEuclideanLin c₂⟫_ℂ = 0 * ⟪c₁, c₂⟫_ℂ
      rw [zero_mul]
      have hinner : ⟪c₁, G.toEuclideanLin c₂⟫_ℂ =
          WeylHeisenberg.rootOfUnity ω * ⟪c₁, G.toEuclideanLin c₂⟫_ℂ := by
        calc ⟪c₁, G.toEuclideanLin c₂⟫_ℂ
            = ⟪c₁, G.toEuclideanLin
                ((s.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ).toEuclideanLin c₂)⟫_ℂ := by
                rw [(mem_stabilizerSubmodule_iff α β S c₂).mp hc₂ s hs]
          _ = ⟪c₁, (G * (s.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)).toEuclideanLin
                c₂⟫_ℂ := by
                rw [toEuclideanLin_mul_aux, LinearMap.comp_apply]
          _ = ⟪c₁, (WeylHeisenberg.rootOfUnity ω •
                ((s.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) * G)).toEuclideanLin
                c₂⟫_ℂ := by rw [hGs]
          _ = WeylHeisenberg.rootOfUnity ω *
                ⟪c₁, (s.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ).toEuclideanLin
                  (G.toEuclideanLin c₂)⟫_ℂ := by
                rw [map_smul, LinearMap.smul_apply, inner_smul_right, toEuclideanLin_mul_aux,
                  LinearMap.comp_apply]
          _ = WeylHeisenberg.rootOfUnity ω *
                ⟪(s.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)ᴴ.toEuclideanLin c₁,
                  G.toEuclideanLin c₂⟫_ℂ := by
                rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
          _ = WeylHeisenberg.rootOfUnity ω * ⟪c₁, G.toEuclideanLin c₂⟫_ℂ := by
                rw [conjTranspose_toEuclideanLin_mem_stabilizerSubmodule hc₁ hs]
      have hsub : (WeylHeisenberg.rootOfUnity ω - 1) * ⟪c₁, G.toEuclideanLin c₂⟫_ℂ = 0 := by
        linear_combination -hinner
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hroot_ne)

/-- Negated Ashikhmin–Knill criterion: an error `g` is undetected by a nontrivial stabilizer code
`stabilizerSubmodule α β S` if and only if `g` centralizes `S` without lying in `Z(G) ⊔ S`. -/
theorem not_detects_stabilizerSubmodule_iff
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)} (hS : stabilizerSubmodule α β S ≠ ⊥)
    (g : PaperLib.Matrix.quditErrorGroup α β J) :
    ¬ Detects (stabilizerSubmodule α β S)
        (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) ↔
      g ∈ Subgroup.centralizer (S : Set (PaperLib.Matrix.quditErrorGroup α β J)) ∧
        g ∉ Subgroup.center (PaperLib.Matrix.quditErrorGroup α β J) ⊔ S := by
  rw [detects_stabilizerSubmodule_iff hαβ hS g, not_or, not_not, and_comm]

/-- If every vector in
`symplecticDual p (symplecticCode hαβ S) \ symplecticCode hαβ S` has symplectic `P`-weight at
least `d`, then `stabilizerSubmodule α β S` detects every error whose operator `P`-weight is
strictly less than `d`. -/
theorem detects_of_symplecticPosetWeight_lt
    {α β : Module.Basis I (ZMod p) F} (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (PaperLib.Matrix.quditErrorGroup α β J)} (hS : stabilizerSubmodule α β S ≠ ⊥)
    (P : PartialOrder J) {d : ℕ}
    (hd : ∀ u ∈ PaperLib.AddSubgroup.symplecticDual p (PaperLib.Matrix.symplecticCode hαβ S),
      u ∉ PaperLib.Matrix.symplecticCode hαβ S → d ≤ symplecticPosetWeight P u)
    (g : PaperLib.Matrix.quditErrorGroup α β J)
    (hwt : Nat.card (@_root_.lowerClosure J P.toPreorder
      (PaperLib.Matrix.quditErrorOpSupport hαβ g)) < d) :
    Detects (stabilizerSubmodule α β S)
      (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) := by
  by_contra hndet
  obtain ⟨hcent, hnsup⟩ := (not_detects_stabilizerSubmodule_iff hαβ hS g).mp hndet
  rw [PaperLib.Matrix.quditErrorGroup.mem_centralizer_iff hαβ] at hcent
  rw [PaperLib.Matrix.quditErrorGroup.mem_center_sup_iff hαβ] at hnsup
  have hle := hd _ hcent hnsup
  rw [← symplecticPosetWeight_eq_opPosetWeight hαβ P g] at hle
  omega

end StabilizerDetection

end PaperLib.QuantumInformation
