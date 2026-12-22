module

public import PaperLib.InformationTheory.Coding.PosetCode
public import PaperLib.InformationTheory.Quantum.QuditErrorGroup

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Trace-Symplectic Form, Commutators, Operator Support, and Symplectic Poset Weight

Alternating nondegenerate trace-symplectic form `PaperLib.Matrix.traceSymplecticForm` on
`(J → F) × (J → F)`, orthogonal dual `PaperLib.AddSubgroup.symplecticDual` with its cardinality
product law and double-duality involution, commutator/centralizer/coset bridges for
`PaperLib.Matrix.quditErrorGroup α β J`, operator support `PaperLib.Matrix.quditErrorOpSupport`,
and symplectic poset-metric weight, distance, and minimum-distance APIs
(`PaperLib.QuantumInformation.symplecticPosetWeight`,
`PaperLib.QuantumInformation.symplecticPosetDist`,
`PaperLib.QuantumInformation.symplecticPosetMinDist`).

## Main declarations

- `PaperLib.Matrix.traceSymplecticForm`, `PaperLib.Matrix.traceSymplecticForm_def`,
  `PaperLib.Matrix.traceSymplecticForm_zero_left`, `PaperLib.Matrix.traceSymplecticForm_zero_right`,
  `PaperLib.Matrix.traceSymplecticForm_add_left`, `PaperLib.Matrix.traceSymplecticForm_add_right`,
  `PaperLib.Matrix.traceSymplecticForm_neg_left`, `PaperLib.Matrix.traceSymplecticForm_neg_right`,
  `PaperLib.Matrix.traceSymplecticForm_sub_left`, `PaperLib.Matrix.traceSymplecticForm_sub_right`,
  `PaperLib.Matrix.traceSymplecticForm_smul_left`, `PaperLib.Matrix.traceSymplecticForm_smul_right`,
  `PaperLib.Matrix.traceSymplecticForm_self`, `PaperLib.Matrix.traceSymplecticForm_skew`,
  `PaperLib.Matrix.eq_zero_of_forall_traceSymplecticForm_eq_zero_right`,
  `PaperLib.Matrix.eq_zero_of_forall_traceSymplecticForm_eq_zero_left`.
- `PaperLib.AddSubgroup.symplecticDual`, `PaperLib.AddSubgroup.mem_symplecticDual_iff`,
  `PaperLib.AddSubgroup.symplecticDual_antitone`,
  `PaperLib.AddSubgroup.le_symplecticDual_symplecticDual`,
  `PaperLib.AddSubgroup.natCard_mul_natCard_symplecticDual`,
  `PaperLib.AddSubgroup.symplecticDual_symplecticDual`.
- `PaperLib.Matrix.quditErrorGroup.mul_comm_iff`,
  `PaperLib.Matrix.mem_center_quditErrorGroup_iff`,
  `PaperLib.Matrix.mem_center_quditErrorGroup_iff_exists`,
  `PaperLib.Matrix.quditErrorGroup.mem_centralizer_iff`,
  `PaperLib.Matrix.quditErrorGroup.mem_center_sup_iff`.
- `PaperLib.Matrix.singleQuditPauli_eq_one_iff`, `PaperLib.Matrix.quditErrorOpSupport`,
  `PaperLib.Matrix.quditErrorOpSupport_def`, `PaperLib.Matrix.mem_quditErrorOpSupport_iff`,
  `PaperLib.Matrix.quditErrorOpSupport_eq_union_support`.
- `PaperLib.QuantumInformation.symplecticPosetWeight`,
  `PaperLib.QuantumInformation.symplecticPosetWeight_def`,
  `PaperLib.QuantumInformation.symplecticPosetWeight_zero`,
  `PaperLib.QuantumInformation.symplecticPosetWeight_neg`,
  `PaperLib.QuantumInformation.symplecticPosetWeight_add_le`,
  `PaperLib.QuantumInformation.symplecticPosetWeight_eq_zero_iff`,
  `PaperLib.QuantumInformation.symplecticPosetWeight_pos_iff`,
  `PaperLib.QuantumInformation.symplecticPosetWeight_le_card`,
  `PaperLib.QuantumInformation.symplecticPosetWeight_eq_opPosetWeight`,
  `PaperLib.QuantumInformation.symplecticPosetDist`,
  `PaperLib.QuantumInformation.symplecticPosetDist_def`,
  `PaperLib.QuantumInformation.symplecticPosetDist_self`,
  `PaperLib.QuantumInformation.symplecticPosetDist_comm`,
  `PaperLib.QuantumInformation.symplecticPosetDist_zero_left`,
  `PaperLib.QuantumInformation.symplecticPosetDist_zero_right`,
  `PaperLib.QuantumInformation.symplecticPosetDist_eq_zero_iff`,
  `PaperLib.QuantumInformation.symplecticPosetDist_triangle`,
  `PaperLib.QuantumInformation.symplecticPosetDist_le_card`,
  `PaperLib.QuantumInformation.symplecticPosetMinDist`,
  `PaperLib.QuantumInformation.symplecticPosetMinDist_def`,
  `PaperLib.QuantumInformation.symplecticPosetMinDist_eq_sInf_of_nontrivial`,
  `PaperLib.QuantumInformation.symplecticPosetMinDist_empty`,
  `PaperLib.QuantumInformation.symplecticPosetMinDist_singleton`,
  `PaperLib.QuantumInformation.symplecticPosetMinDist_le`,
  `PaperLib.QuantumInformation.exists_symplecticPosetDist_eq`,
  `PaperLib.QuantumInformation.le_symplecticPosetMinDist_iff`,
  `PaperLib.QuantumInformation.symplecticPosetMinDist_pos_of_nonempty`,
  `PaperLib.QuantumInformation.symplecticPosetMinDist_le_card_add_one`,
  `PaperLib.QuantumInformation.symplecticPosetMinDist_le_card_of_nontrivial`,
  `PaperLib.QuantumInformation.symplecticPosetMinDist_le_of_subset`,
  `PaperLib.QuantumInformation.symplecticPosetMinDist_addSubgroup_eq_sInf`,
  `PaperLib.QuantumInformation.exists_symplecticPosetWeight_eq_of_ne_bot`,
  `PaperLib.QuantumInformation.le_symplecticPosetMinDist_addSubgroup_iff`,
  `PaperLib.QuantumInformation.symplecticPosetMinDist_sdiff_eq_of_two_lt_natCard_quotient`.

## References

* Mahir Bilen Can, *MDS Stabilizer Poset Codes*, arXiv:2410.20993 (2024) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

section TraceSymplecticForm
variable (p : ℕ) [Fact p.Prime] {F J : Type*} [Field F] [Algebra (ZMod p) F] [Fintype J]

/-- Alternating trace-symplectic form on `(J → F) × (J → F)` valued in `ZMod p`:
`ω((a, b), (a', b')) = ⟨b, a'⟩ - ⟨b', a⟩`. -/
noncomputable def traceSymplecticForm (u v : (J → F) × (J → F)) : ZMod p :=
  quditSymplecticTrace p u.2 v.1 - quditSymplecticTrace p v.2 u.1

/-- Definitional equation for `Matrix.traceSymplecticForm`. -/
theorem traceSymplecticForm_def (u v : (J → F) × (J → F)) :
    traceSymplecticForm p u v =
      quditSymplecticTrace p u.2 v.1 - quditSymplecticTrace p v.2 u.1 := by
  rfl

/-- `Matrix.traceSymplecticForm` vanishes when its first argument is zero. -/
@[simp, grind =]
theorem traceSymplecticForm_zero_left (v : (J → F) × (J → F)) :
    traceSymplecticForm p 0 v = 0 := by
  simp [traceSymplecticForm_def]

/-- `Matrix.traceSymplecticForm` vanishes when its second argument is zero. -/
@[simp, grind =]
theorem traceSymplecticForm_zero_right (u : (J → F) × (J → F)) :
    traceSymplecticForm p u 0 = 0 := by
  simp [traceSymplecticForm_def]

/-- Left additivity of `Matrix.traceSymplecticForm`. -/
theorem traceSymplecticForm_add_left (u₁ u₂ v : (J → F) × (J → F)) :
    traceSymplecticForm p (u₁ + u₂) v =
      traceSymplecticForm p u₁ v + traceSymplecticForm p u₂ v := by
  simp only [traceSymplecticForm_def, Prod.snd_add, Prod.fst_add,
    quditSymplecticTrace_add_left, quditSymplecticTrace_add_right]
  ring

/-- Right additivity of `Matrix.traceSymplecticForm`. -/
theorem traceSymplecticForm_add_right (u v₁ v₂ : (J → F) × (J → F)) :
    traceSymplecticForm p u (v₁ + v₂) =
      traceSymplecticForm p u v₁ + traceSymplecticForm p u v₂ := by
  simp only [traceSymplecticForm_def, Prod.snd_add, Prod.fst_add,
    quditSymplecticTrace_add_left, quditSymplecticTrace_add_right]
  ring

/-- Left negation invariance of `Matrix.traceSymplecticForm`. -/
theorem traceSymplecticForm_neg_left (u v : (J → F) × (J → F)) :
    traceSymplecticForm p (-u) v = -traceSymplecticForm p u v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← traceSymplecticForm_add_left, neg_add_cancel, traceSymplecticForm_zero_left]

/-- Right negation invariance of `Matrix.traceSymplecticForm`. -/
theorem traceSymplecticForm_neg_right (u v : (J → F) × (J → F)) :
    traceSymplecticForm p u (-v) = -traceSymplecticForm p u v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← traceSymplecticForm_add_right, neg_add_cancel, traceSymplecticForm_zero_right]

/-- Left subtraction linearity of `Matrix.traceSymplecticForm`. -/
theorem traceSymplecticForm_sub_left (u₁ u₂ v : (J → F) × (J → F)) :
    traceSymplecticForm p (u₁ - u₂) v =
      traceSymplecticForm p u₁ v - traceSymplecticForm p u₂ v := by
  rw [sub_eq_add_neg, traceSymplecticForm_add_left, traceSymplecticForm_neg_left, sub_eq_add_neg]

/-- Right subtraction linearity of `Matrix.traceSymplecticForm`. -/
theorem traceSymplecticForm_sub_right (u v₁ v₂ : (J → F) × (J → F)) :
    traceSymplecticForm p u (v₁ - v₂) =
      traceSymplecticForm p u v₁ - traceSymplecticForm p u v₂ := by
  rw [sub_eq_add_neg, traceSymplecticForm_add_right, traceSymplecticForm_neg_right, sub_eq_add_neg]

/-- Left `ZMod p`-linearity of `Matrix.traceSymplecticForm`. -/
theorem traceSymplecticForm_smul_left (c : ZMod p) (u v : (J → F) × (J → F)) :
    traceSymplecticForm p (c • u) v = c * traceSymplecticForm p u v := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod p) = c := ⟨c.val, ZMod.natCast_zmod_val c⟩
  induction k with
  | zero => simp
  | succ n ih => simp [add_smul, traceSymplecticForm_add_left, ih, add_mul]

/-- Right `ZMod p`-linearity of `Matrix.traceSymplecticForm`. -/
theorem traceSymplecticForm_smul_right (c : ZMod p) (u v : (J → F) × (J → F)) :
    traceSymplecticForm p u (c • v) = c * traceSymplecticForm p u v := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod p) = c := ⟨c.val, ZMod.natCast_zmod_val c⟩
  induction k with
  | zero => simp
  | succ n ih => simp [add_smul, traceSymplecticForm_add_right, ih, add_mul]

/-- `Matrix.traceSymplecticForm` is alternating (`ω(u, u) = 0`). -/
@[simp]
theorem traceSymplecticForm_self (u : (J → F) × (J → F)) :
    traceSymplecticForm p u u = 0 := by
  simp [traceSymplecticForm_def]

/-- Skew-symmetry of `Matrix.traceSymplecticForm`. -/
theorem traceSymplecticForm_skew (u v : (J → F) × (J → F)) :
    traceSymplecticForm p u v = -traceSymplecticForm p v u := by
  simp [traceSymplecticForm_def]

/-- Right nondegeneracy of `Matrix.traceSymplecticForm` over a finite field `F`. -/
theorem eq_zero_of_forall_traceSymplecticForm_eq_zero_right [Finite F]
    {u : (J → F) × (J → F)} (hu : ∀ v : (J → F) × (J → F), traceSymplecticForm p u v = 0) :
    u = 0 := by
  classical
  rcases u with ⟨a, b⟩
  have hb : b = 0 := by
    ext j
    refine (traceForm_nondegenerate (ZMod p) F).1 (b j) fun x ↦ ?_
    have h0 := hu (Pi.single j x, 0)
    rw [traceSymplecticForm_def, quditSymplecticTrace_zero_left, sub_zero,
      quditSymplecticTrace_def, Finset.sum_eq_single j] at h0
    · simpa [Algebra.traceForm_apply] using h0
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have ha : a = 0 := by
    ext j
    refine (traceForm_nondegenerate (ZMod p) F).2 (a j) fun x ↦ ?_
    have h0 := hu (0, Pi.single j x)
    rw [traceSymplecticForm_def, quditSymplecticTrace_zero_right, zero_sub, neg_eq_zero,
      quditSymplecticTrace_def, Finset.sum_eq_single j] at h0
    · simpa [Algebra.traceForm_apply] using h0
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  subst ha hb; rfl

/-- Left nondegeneracy of `Matrix.traceSymplecticForm` over a finite field `F`. -/
theorem eq_zero_of_forall_traceSymplecticForm_eq_zero_left [Finite F]
    {v : (J → F) × (J → F)} (hv : ∀ u : (J → F) × (J → F), traceSymplecticForm p u v = 0) :
    v = 0 :=
  eq_zero_of_forall_traceSymplecticForm_eq_zero_right p fun u ↦ by
    rw [traceSymplecticForm_skew, hv u, neg_zero]

end TraceSymplecticForm

end PaperLib.Matrix

namespace PaperLib.AddSubgroup

open PaperLib.Matrix

section SymplecticDual
variable (p : ℕ) [Fact p.Prime] {F J : Type*} [Field F] [Algebra (ZMod p) F] [Fintype J]

/-- Symplectic orthogonal complement `C^{⊥_s}` of an additive subgroup
`C ≤ (J → F) × (J → F)` under `PaperLib.Matrix.traceSymplecticForm p`. -/
noncomputable def symplecticDual (C : AddSubgroup ((J → F) × (J → F))) :
    AddSubgroup ((J → F) × (J → F)) where
  carrier := {v | ∀ u ∈ C, traceSymplecticForm p u v = 0}
  zero_mem' := fun _ _ ↦ traceSymplecticForm_zero_right p _
  add_mem' := by
    intro v₁ v₂ hv₁ hv₂ u hu
    rw [traceSymplecticForm_add_right, hv₁ u hu, hv₂ u hu, add_zero]
  neg_mem' := by
    intro v hv u hu
    rw [traceSymplecticForm_neg_right, hv u hu, neg_zero]

/-- Membership characterization for `PaperLib.AddSubgroup.symplecticDual`. -/
@[grind =]
theorem mem_symplecticDual_iff (C : AddSubgroup ((J → F) × (J → F)))
    (v : (J → F) × (J → F)) :
    v ∈ symplecticDual p C ↔ ∀ u ∈ C, traceSymplecticForm p u v = 0 :=
  Iff.rfl

/-- Antitonicity of `PaperLib.AddSubgroup.symplecticDual` with respect to subgroup inclusion. -/
theorem symplecticDual_antitone :
    Antitone (symplecticDual p (F := F) (J := J)) := by
  intro C D hCD v hv u hu
  exact hv u (hCD hu)

/-- Every additive subgroup is contained in its symplectic double dual. -/
theorem le_symplecticDual_symplecticDual (C : AddSubgroup ((J → F) × (J → F))) :
    C ≤ symplecticDual p (symplecticDual p C) := by
  intro u hu v hv
  rw [traceSymplecticForm_skew, hv u hu, neg_zero]

private noncomputable def toZModSubmoduleAux (C : AddSubgroup ((J → F) × (J → F))) :
    Submodule (ZMod p) ((J → F) × (J → F)) where
  carrier := C
  zero_mem' := C.zero_mem
  add_mem' := C.add_mem
  smul_mem' := fun c x hx ↦ by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod p) = c := ⟨c.val, ZMod.natCast_zmod_val c⟩
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      exact C.add_mem ih hx

private noncomputable def traceSymplecticBilin :
    LinearMap.BilinForm (ZMod p) ((J → F) × (J → F)) :=
  LinearMap.mk₂ (ZMod p) (traceSymplecticForm p)
    (traceSymplecticForm_add_left p)
    (traceSymplecticForm_smul_left p)
    (traceSymplecticForm_add_right p)
    (traceSymplecticForm_smul_right p)

/-- Cardinality product identity `|C| * |C^{⊥_s}| = |F|^{2 |J|}` for additive symplectic codes. -/
theorem natCard_mul_natCard_symplecticDual [Finite F]
    (C : AddSubgroup ((J → F) × (J → F))) :
    Nat.card C * Nat.card (symplecticDual p C) = (Nat.card F) ^ (2 * Fintype.card J) := by
  classical
  let V := (J → F) × (J → F)
  let B := traceSymplecticBilin p (F := F) (J := J)
  let Cmod := toZModSubmoduleAux p C
  let Dmod := toZModSubmoduleAux p (symplecticDual p C)
  have hBnd : B.Nondegenerate :=
    ⟨fun u hu ↦ eq_zero_of_forall_traceSymplecticForm_eq_zero_right p hu,
     fun v hv ↦ eq_zero_of_forall_traceSymplecticForm_eq_zero_left p hv⟩
  have _ : Finite V := inferInstance
  have _ : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have hdual : Dmod = B.orthogonal Cmod := by
    ext v
    simp only [Dmod, Cmod, toZModSubmoduleAux, B, traceSymplecticBilin,
      LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, SetLike.mem_coe, mem_symplecticDual_iff, LinearMap.mk₂_apply]
  have hfin_sum : Module.finrank (ZMod p) Cmod + Module.finrank (ZMod p) Dmod =
      Module.finrank (ZMod p) V := by
    rw [hdual]
    have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) Cmod
    rwa [hBnd.ker_eq_bot, inf_bot_eq, finrank_bot, add_zero] at h
  have hcardC : Nat.card C = p ^ Module.finrank (ZMod p) Cmod := by
    simpa [Cmod, toZModSubmoduleAux, Nat.card_zmod] using
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := Cmod)
  have hcardD : Nat.card (symplecticDual p C) = p ^ Module.finrank (ZMod p) Dmod := by
    simpa [Dmod, toZModSubmoduleAux, Nat.card_zmod] using
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := Dmod)
  have hcardV : Nat.card V = p ^ Module.finrank (ZMod p) V := by
    simpa [Nat.card_zmod] using Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
  have hcardV' : Nat.card V = (Nat.card F) ^ (2 * Fintype.card J) := by
    simp [V, Nat.card_prod, Nat.card_fun, ← pow_add, ← two_mul]
  rw [hcardC, hcardD, ← pow_add, hfin_sum, ← hcardV, hcardV']

/-- Symplectic biduality `(C^{⊥_s})^{⊥_s} = C` over a finite field `F`. -/
@[simp]
theorem symplecticDual_symplecticDual [Finite F]
    (C : AddSubgroup ((J → F) × (J → F))) :
    symplecticDual p (symplecticDual p C) = C := by
  have hle : C ≤ symplecticDual p (symplecticDual p C) :=
    le_symplecticDual_symplecticDual p C
  have h1 := natCard_mul_natCard_symplecticDual p C
  have h2 := natCard_mul_natCard_symplecticDual p (symplecticDual p C)
  have hpos : 0 < Nat.card (symplecticDual p C) := Nat.card_pos
  have hcard_eq : Nat.card (symplecticDual p (symplecticDual p C)) = Nat.card C := by
    have hmul : Nat.card (symplecticDual p C) *
        Nat.card (symplecticDual p (symplecticDual p C)) =
        Nat.card (symplecticDual p C) * Nat.card C := by
      rw [h2, ← h1, mul_comm (Nat.card C)]
    exact Nat.mul_left_cancel hpos hmul
  have _ : Finite (symplecticDual p (symplecticDual p C)) := inferInstance
  have hncard : ((symplecticDual p (symplecticDual p C) : AddSubgroup _) :
        Set ((J → F) × (J → F))).ncard ≤
      ((C : AddSubgroup _) : Set ((J → F) × (J → F))).ncard := by
    rw [← Nat.card_coe_set_eq ((C : AddSubgroup _) : Set ((J → F) × (J → F))),
      ← Nat.card_coe_set_eq ((symplecticDual p (symplecticDual p C) : AddSubgroup _) :
        Set ((J → F) × (J → F)))]
    exact hcard_eq.le
  exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle hncard).symm

end SymplecticDual

end PaperLib.AddSubgroup

namespace PaperLib.Matrix

open _root_.Matrix PaperLib.AddSubgroup

section CommutatorCenterBridges
variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {α β : Module.Basis I (ZMod p) F}

/-- Two elements of `quditErrorGroup α β J` commute iff their symplectic coordinate projections
are orthogonal under `Matrix.traceSymplecticForm`. -/
theorem quditErrorGroup.mul_comm_iff
    (hαβ : FiniteField.IsTraceDualBasis p α β) (g h : quditErrorGroup α β J) :
    g * h = h * g ↔
      traceSymplecticForm p
        (quditErrorGroup.toSymplecticFun hαβ g)
        (quditErrorGroup.toSymplecticFun hαβ h) = 0 := by
  obtain ⟨c₁, hc₁⟩ := quditErrorGroup.exists_rootOfUnity_smul hαβ g
  obtain ⟨c₂, hc₂⟩ := quditErrorGroup.exists_rootOfUnity_smul hαβ h
  set u := quditErrorGroup.toSymplecticFun hαβ g
  set v := quditErrorGroup.toSymplecticFun hαβ h
  have hmul : (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
      (h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
      WeylHeisenberg.rootOfUnity (traceSymplecticForm p u v) •
        ((h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
          (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)) := by
    rw [hc₁, hc₂, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (WeylHeisenberg.rootOfUnity c₂),
      quditPauli_mul_comm hαβ, smul_smul, mul_comm _ (WeylHeisenberg.rootOfUnity _), ← smul_smul]
    congr 2
    rw [traceSymplecticForm_def, quditSymplecticTrace_comm p u.2 v.1,
      quditSymplecticTrace_comm p v.2 u.1]
  have hunit : (h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
      (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) ≠ 0 := by
    intro h0
    have hgU : (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
        (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp g.val.property
    have hhU : (h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
        (h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp h.val.property
    have h1 : ((h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
        (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)) *
        (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)ᴴ *
        (h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)ᴴ = 1 := by
      rw [Matrix.mul_assoc (h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)
        (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)
        (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)ᴴ, hgU, Matrix.mul_one, hhU]
    rw [h0, Matrix.zero_mul, Matrix.zero_mul] at h1
    exact (one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa using congr_fun₂ h1.symm (fun _ _ ↦ 0) (fun _ _ ↦ 0))
  constructor
  · intro hcomm
    have hmat : (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
        (h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
        (h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
          (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) :=
      congrArg (fun x : quditErrorGroup α β J ↦
        (x.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)) hcomm
    rw [hmul] at hmat
    have hroot : WeylHeisenberg.rootOfUnity (traceSymplecticForm p u v) = 1 :=
      smul_left_injective ℂ hunit (by simpa using hmat)
    exact (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp hroot
  · intro h0
    apply Subtype.ext; apply Subtype.ext
    change (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
      (h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
      (h.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) *
        (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ)
    rw [hmul, h0, WeylHeisenberg.rootOfUnity_zero, one_smul]

/-- An element of `quditErrorGroup α β J` lies in the center iff its symplectic projection is
zero. -/
theorem mem_center_quditErrorGroup_iff
    (hαβ : FiniteField.IsTraceDualBasis p α β) {g : quditErrorGroup α β J} :
    g ∈ Subgroup.center (quditErrorGroup α β J) ↔
      quditErrorGroup.toSymplecticFun hαβ g = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hcent
    refine eq_zero_of_forall_traceSymplecticForm_eq_zero_right p fun v ↦ ?_
    obtain ⟨h, rfl⟩ := quditErrorGroup.toSymplecticFun_surjective (J := J) hαβ v
    exact (quditErrorGroup.mul_comm_iff hαβ g h).mp (hcent h).symm
  · intro hg h
    rw [eq_comm, quditErrorGroup.mul_comm_iff hαβ g h, hg, traceSymplecticForm_zero_left]

/-- An element of `quditErrorGroup α β J` lies in the center iff it is a `p`-th root of unity
scalar multiple of the identity matrix. -/
theorem mem_center_quditErrorGroup_iff_exists
    (hαβ : FiniteField.IsTraceDualBasis p α β) {g : quditErrorGroup α β J} :
    g ∈ Subgroup.center (quditErrorGroup α β J) ↔
      ∃ c : ZMod p, (g.val : Matrix (J → I → ZMod p) (J → I → ZMod p) ℂ) =
        WeylHeisenberg.rootOfUnity c • 1 := by
  rw [mem_center_quditErrorGroup_iff hαβ]
  constructor
  · intro hg
    obtain ⟨c, hc⟩ := quditErrorGroup.exists_rootOfUnity_smul hαβ g
    rw [hg, Prod.fst_zero, Prod.snd_zero, quditPauli_zero_zero] at hc
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact (quditErrorGroup.toSymplecticFun_eq_iff hαβ g 0 0).mpr ⟨c, by simpa using hc⟩

/-- Centralizer membership in `quditErrorGroup α β J` corresponds to membership in the symplectic
dual `symplecticDual p (symplecticCode hαβ S)`. -/
theorem quditErrorGroup.mem_centralizer_iff
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (quditErrorGroup α β J)} {g : quditErrorGroup α β J} :
    g ∈ Subgroup.centralizer (S : Set (quditErrorGroup α β J)) ↔
      quditErrorGroup.toSymplecticFun hαβ g ∈ symplecticDual p (symplecticCode hαβ S) := by
  rw [Subgroup.mem_centralizer_iff, mem_symplecticDual_iff]
  simp_rw [mem_symplecticCode_iff]
  constructor
  · rintro hcent _ ⟨s, hs, rfl⟩
    rw [traceSymplecticForm_skew, neg_eq_zero]
    exact (quditErrorGroup.mul_comm_iff hαβ g s).mp (hcent s hs).symm
  · intro hdual s hs
    rw [eq_comm, quditErrorGroup.mul_comm_iff hαβ g s, traceSymplecticForm_skew, neg_eq_zero]
    exact hdual _ ⟨s, hs, rfl⟩

/-- Membership in `Subgroup.center (quditErrorGroup α β J) ⊔ S` corresponds to membership in
`symplecticCode hαβ S`. -/
theorem quditErrorGroup.mem_center_sup_iff
    (hαβ : FiniteField.IsTraceDualBasis p α β)
    {S : Subgroup (quditErrorGroup α β J)} {g : quditErrorGroup α β J} :
    g ∈ Subgroup.center (quditErrorGroup α β J) ⊔ S ↔
      quditErrorGroup.toSymplecticFun hαβ g ∈ symplecticCode hαβ S := by
  constructor
  · intro hg
    let K : Subgroup (quditErrorGroup α β J) :=
      { carrier := {x | quditErrorGroup.toSymplecticFun hαβ x ∈ symplecticCode hαβ S}
        one_mem' := by
          rw [Set.mem_ofPred_eq, quditErrorGroup.toSymplecticFun_one]
          exact (symplecticCode hαβ S).zero_mem
        mul_mem' := fun hx hy ↦ by
          rw [Set.mem_ofPred_eq, quditErrorGroup.toSymplecticFun_mul]
          exact (symplecticCode hαβ S).add_mem hx hy
        inv_mem' := fun hx ↦ by
          rw [Set.mem_ofPred_eq, quditErrorGroup.toSymplecticFun_inv]
          exact (symplecticCode hαβ S).neg_mem hx }
    have hle : Subgroup.center (quditErrorGroup α β J) ⊔ S ≤ K := by
      refine sup_le ?_ ?_
      · intro z hz
        change quditErrorGroup.toSymplecticFun hαβ z ∈ symplecticCode hαβ S
        rw [(mem_center_quditErrorGroup_iff hαβ).mp hz]
        exact (symplecticCode hαβ S).zero_mem
      · intro s hs
        exact (mem_symplecticCode_iff hαβ S _).mpr ⟨s, hs, rfl⟩
    exact hle hg
  · rw [mem_symplecticCode_iff]
    rintro ⟨s, hs, hsg⟩
    have hz : g * s⁻¹ ∈ Subgroup.center (quditErrorGroup α β J) := by
      rw [mem_center_quditErrorGroup_iff hαβ, quditErrorGroup.toSymplecticFun_mul,
        quditErrorGroup.toSymplecticFun_inv, hsg, add_neg_cancel]
    have heq : g = (g * s⁻¹) * s := by group
    rw [heq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hz) (Subgroup.mem_sup_right hs)

end CommutatorCenterBridges

section QuditErrorOpSupport
variable {p : ℕ} [Fact p.Prime] {F I J : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  [Fintype I] [DecidableEq I] {α β : Module.Basis I (ZMod p) F}

/-- A single-qudit Pauli matrix equals the identity iff both coordinates vanish. -/
@[simp]
theorem singleQuditPauli_eq_one_iff (hαβ : FiniteField.IsTraceDualBasis p α β) (a b : F) :
    singleQuditPauli α β a b = 1 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by subst ha hb; exact singleQuditPauli_zero_zero α β⟩
  have hunit : quditPauli α β (fun _ : Unit ↦ a) (fun _ : Unit ↦ b) = 1 := by
    ext y x
    rw [quditPauli_apply, Fintype.prod_unique, h, Matrix.one_apply, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 (funext fun u ↦ by cases u; exact h1)).elim
    · exact (h1 (congrFun h2 ())).elim
    · rfl
  have hab := (quditPauli_eq_one_iff (J := Unit) hαβ (fun _ ↦ a) (fun _ ↦ b)).mp hunit
  exact ⟨congrFun hab.1 (), congrFun hab.2 ()⟩

/-- Qudit support `supp(g) ⊆ J` of an error operator `g : quditErrorGroup α β J`, consisting of
those qudit sites `j : J` on which the tensor factor of `g` is non-scalar. -/
noncomputable def quditErrorOpSupport [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (g : quditErrorGroup α β J) : Set J :=
  {j : J | singleQuditPauli α β
    ((quditErrorGroup.toSymplecticFun hαβ g).1 j)
    ((quditErrorGroup.toSymplecticFun hαβ g).2 j) ≠ 1}

/-- Definitional equation for `PaperLib.Matrix.quditErrorOpSupport`. -/
theorem quditErrorOpSupport_def [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (g : quditErrorGroup α β J) :
    quditErrorOpSupport hαβ g =
      {j : J | singleQuditPauli α β
        ((quditErrorGroup.toSymplecticFun hαβ g).1 j)
        ((quditErrorGroup.toSymplecticFun hαβ g).2 j) ≠ 1} := by
  rfl

/-- Coordinate characterization of membership in `PaperLib.Matrix.quditErrorOpSupport`. -/
@[simp]
theorem mem_quditErrorOpSupport_iff [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (g : quditErrorGroup α β J) (j : J) :
    j ∈ quditErrorOpSupport hαβ g ↔
      (quditErrorGroup.toSymplecticFun hαβ g).1 j ≠ 0 ∨
        (quditErrorGroup.toSymplecticFun hαβ g).2 j ≠ 0 := by
  rw [quditErrorOpSupport_def, Set.mem_ofPred_eq, ne_eq, singleQuditPauli_eq_one_iff hαβ,
    not_and_or]

/-- The operator support of `g` equals the union of the coordinate supports of its `X` and `Z`
symplectic components. -/
theorem quditErrorOpSupport_eq_union_support [Fintype J] [DecidableEq J]
    (hαβ : FiniteField.IsTraceDualBasis p α β) (g : quditErrorGroup α β J) :
    quditErrorOpSupport hαβ g =
      Function.support (quditErrorGroup.toSymplecticFun hαβ g).1 ∪
        Function.support (quditErrorGroup.toSymplecticFun hαβ g).2 := by
  ext j
  simp

end QuditErrorOpSupport

end PaperLib.Matrix

namespace PaperLib.QuantumInformation

open PaperLib.Matrix PaperLib.AddSubgroup _root_.Matrix

section PosetWeightAPI

private lemma card_lowerClosure_union_le {ι : Type*} (P : PartialOrder ι) [Finite ι]
    {s s₁ s₂ : Set ι} (hs : s ⊆ s₁ ∪ s₂) :
    Nat.card (@_root_.lowerClosure ι P.toPreorder s) ≤
      Nat.card (@_root_.lowerClosure ι P.toPreorder s₁) +
        Nat.card (@_root_.lowerClosure ι P.toPreorder s₂) := by
  let _ : Preorder ι := P.toPreorder
  have hsub : (_root_.lowerClosure s : Set ι) ⊆
      (_root_.lowerClosure s₁ : Set ι) ∪ (_root_.lowerClosure s₂ : Set ι) := by
    rw [← LowerSet.coe_sup, ← lowerClosure_union]
    exact lowerClosure_mono hs
  have h1 : (_root_.lowerClosure s : Set ι).ncard ≤
      ((_root_.lowerClosure s₁ : Set ι) ∪ (_root_.lowerClosure s₂ : Set ι)).ncard :=
    Set.ncard_le_ncard hsub
  exact h1.trans (Set.ncard_union_le _ _)

/-- Symplectic poset weight of a symplectic pair `w : (ι → A) × (ι → A)` with respect to a
partial order `P` on `ι`, defined as `Nat.card (lowerClosure (support w.1 ∪ support w.2))`. -/
noncomputable def symplecticPosetWeight {ι A : Type*} (P : PartialOrder ι) [Zero A]
    (w : (ι → A) × (ι → A)) : ℕ :=
  Nat.card (@_root_.lowerClosure ι P.toPreorder (Function.support w.1 ∪ Function.support w.2))

/-- Definitional equation for `QuantumInformation.symplecticPosetWeight`. -/
theorem symplecticPosetWeight_def {ι A : Type*} (P : PartialOrder ι) [Zero A]
    (w : (ι → A) × (ι → A)) :
    symplecticPosetWeight P w =
      Nat.card
        (@_root_.lowerClosure ι P.toPreorder (Function.support w.1 ∪ Function.support w.2)) := by
  rfl

/-- The zero symplectic pair has symplectic poset weight `0`. -/
@[simp]
theorem symplecticPosetWeight_zero {ι A : Type*} (P : PartialOrder ι) [Zero A] :
    symplecticPosetWeight P (0 : (ι → A) × (ι → A)) = 0 := by
  let _ : Preorder ι := P.toPreorder
  simp [symplecticPosetWeight_def]

/-- Negation preserves `QuantumInformation.symplecticPosetWeight`. -/
@[simp]
theorem symplecticPosetWeight_neg {ι A : Type*} (P : PartialOrder ι) [SubtractionMonoid A]
    (w : (ι → A) × (ι → A)) :
    symplecticPosetWeight P (-w) = symplecticPosetWeight P w := by
  simp [symplecticPosetWeight_def]

/-- Subadditivity of `QuantumInformation.symplecticPosetWeight`. -/
theorem symplecticPosetWeight_add_le {ι A : Type*} (P : PartialOrder ι) [Finite ι] [AddZeroClass A]
    (u v : (ι → A) × (ι → A)) :
    symplecticPosetWeight P (u + v) ≤ symplecticPosetWeight P u + symplecticPosetWeight P v := by
  refine card_lowerClosure_union_le P fun i hi ↦ ?_
  rcases hi with hi | hi
  · rcases Function.support_add u.1 v.1 hi with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
  · rcases Function.support_add u.2 v.2 hi with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

/-- Over a finite index set, `symplecticPosetWeight P w = 0` iff `w = 0`. -/
theorem symplecticPosetWeight_eq_zero_iff {ι A : Type*} (P : PartialOrder ι) [Finite ι] [Zero A]
    (w : (ι → A) × (ι → A)) :
    symplecticPosetWeight P w = 0 ↔ w = 0 := by
  let _ : Preorder ι := P.toPreorder
  rw [symplecticPosetWeight_def]
  change Nat.card (_root_.lowerClosure (Function.support w.1 ∪ Function.support w.2) : Set ι) =
    0 ↔ w = 0
  rw [Nat.card_coe_set_eq, Set.ncard_eq_zero]
  simp [Function.support_eq_empty_iff, Prod.ext_iff]

/-- Over a finite index set, `0 < symplecticPosetWeight P w` iff `w ≠ 0`. -/
theorem symplecticPosetWeight_pos_iff {ι A : Type*} (P : PartialOrder ι) [Finite ι] [Zero A]
    (w : (ι → A) × (ι → A)) :
    0 < symplecticPosetWeight P w ↔ w ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, symplecticPosetWeight_eq_zero_iff]

/-- `QuantumInformation.symplecticPosetWeight` is at most `Fintype.card ι`. -/
theorem symplecticPosetWeight_le_card {ι A : Type*} (P : PartialOrder ι) [Fintype ι] [Zero A]
    (w : (ι → A) × (ι → A)) :
    symplecticPosetWeight P w ≤ Fintype.card ι := by
  let _ : Preorder ι := P.toPreorder
  classical
  rw [symplecticPosetWeight_def, ← Fintype.card_eq_nat_card]
  exact Fintype.card_subtype_le _

/-- The cardinality of the lower closure of `Matrix.quditErrorOpSupport hαβ g` equals the
symplectic poset weight of `toSymplecticFun hαβ g`. -/
theorem symplecticPosetWeight_eq_opPosetWeight {p : ℕ} [Fact p.Prime] {F I J : Type*}
    [Field F] [Finite F] [Algebra (ZMod p) F] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {α β : Module.Basis I (ZMod p) F}
    (hαβ : FiniteField.IsTraceDualBasis p α β) (P : PartialOrder J)
    (g : Matrix.quditErrorGroup α β J) :
    Nat.card (@_root_.lowerClosure J P.toPreorder (Matrix.quditErrorOpSupport hαβ g)) =
      symplecticPosetWeight P (Matrix.quditErrorGroup.toSymplecticFun hαβ g) := by
  rw [Matrix.quditErrorOpSupport_eq_union_support hαβ g, symplecticPosetWeight_def]

/-- Symplectic poset distance between two symplectic pairs `u, v : (ι → A) × (ι → A)`. -/
noncomputable def symplecticPosetDist {ι A : Type*} (P : PartialOrder ι) [Zero A] [Sub A]
    (u v : (ι → A) × (ι → A)) : ℕ :=
  symplecticPosetWeight P (u - v)

/-- Definitional equation for `QuantumInformation.symplecticPosetDist`. -/
theorem symplecticPosetDist_def {ι A : Type*} (P : PartialOrder ι) [Zero A] [Sub A]
    (u v : (ι → A) × (ι → A)) :
    symplecticPosetDist P u v = symplecticPosetWeight P (u - v) := by
  rfl

/-- `QuantumInformation.symplecticPosetDist` vanishes on identical pairs. -/
@[simp]
theorem symplecticPosetDist_self {ι A : Type*} (P : PartialOrder ι) [AddGroup A]
    (u : (ι → A) × (ι → A)) :
    symplecticPosetDist P u u = 0 := by
  simp [symplecticPosetDist_def]

/-- Symmetry of `QuantumInformation.symplecticPosetDist`. -/
theorem symplecticPosetDist_comm {ι A : Type*} (P : PartialOrder ι) [AddCommGroup A]
    (u v : (ι → A) × (ι → A)) :
    symplecticPosetDist P u v = symplecticPosetDist P v u := by
  rw [symplecticPosetDist_def, symplecticPosetDist_def, ← neg_sub v u, symplecticPosetWeight_neg]

/-- Distance from `0` on the left equals `symplecticPosetWeight`. -/
@[simp]
theorem symplecticPosetDist_zero_left {ι A : Type*} (P : PartialOrder ι) [AddGroup A]
    (v : (ι → A) × (ι → A)) :
    symplecticPosetDist P 0 v = symplecticPosetWeight P v := by
  rw [symplecticPosetDist_def, zero_sub, symplecticPosetWeight_neg]

/-- Distance to `0` on the right equals `symplecticPosetWeight`. -/
@[simp]
theorem symplecticPosetDist_zero_right {ι A : Type*} (P : PartialOrder ι) [AddGroup A]
    (u : (ι → A) × (ι → A)) :
    symplecticPosetDist P u 0 = symplecticPosetWeight P u := by
  rw [symplecticPosetDist_def, sub_zero]

/-- Over a finite index set, `symplecticPosetDist P u v = 0` iff `u = v`. -/
theorem symplecticPosetDist_eq_zero_iff {ι A : Type*} (P : PartialOrder ι) [Finite ι] [AddGroup A]
    (u v : (ι → A) × (ι → A)) :
    symplecticPosetDist P u v = 0 ↔ u = v := by
  rw [symplecticPosetDist_def, symplecticPosetWeight_eq_zero_iff, sub_eq_zero]

/-- Triangle inequality for `QuantumInformation.symplecticPosetDist`. -/
theorem symplecticPosetDist_triangle {ι A : Type*} (P : PartialOrder ι) [Finite ι]
    [AddCommGroup A] (u v w : (ι → A) × (ι → A)) :
    symplecticPosetDist P u w ≤ symplecticPosetDist P u v + symplecticPosetDist P v w := by
  rw [symplecticPosetDist_def, symplecticPosetDist_def, symplecticPosetDist_def,
    show u - w = (u - v) + (v - w) by abel]
  exact symplecticPosetWeight_add_le P (u - v) (v - w)

/-- `QuantumInformation.symplecticPosetDist` is bounded by `Fintype.card ι`. -/
theorem symplecticPosetDist_le_card {ι A : Type*} (P : PartialOrder ι) [Fintype ι] [Zero A] [Sub A]
    (u v : (ι → A) × (ι → A)) :
    symplecticPosetDist P u v ≤ Fintype.card ι :=
  symplecticPosetWeight_le_card P (u - v)

/-- Minimum symplectic poset distance of a code `C : Set ((ι → A) × (ι → A))`. For nontrivial
codes it is the infimum of `symplecticPosetDist P u v` over distinct `u, v ∈ C`; for singletons
it is `Fintype.card ι + 1`; for the empty code it is `0`. -/
noncomputable def symplecticPosetMinDist {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] (C : Set ((ι → A) × (ι → A))) : ℕ := by
  classical
  exact if C.Nontrivial then
    sInf {d | ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ symplecticPosetDist P u v = d}
  else if C.Nonempty then Fintype.card ι + 1 else 0

/-- Definitional unfolding of `QuantumInformation.symplecticPosetMinDist`. -/
theorem symplecticPosetMinDist_def {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] (C : Set ((ι → A) × (ι → A))) :
    symplecticPosetMinDist P C = by
      classical
      exact if C.Nontrivial then
        sInf {d | ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ symplecticPosetDist P u v = d}
      else if C.Nonempty then Fintype.card ι + 1 else 0 := by
  classical
  rfl

/-- For a nontrivial code `C`, `symplecticPosetMinDist P C` equals the infimum of pairwise
distances between distinct codewords. -/
theorem symplecticPosetMinDist_eq_sInf_of_nontrivial {ι A : Type*} (P : PartialOrder ι)
    [Fintype ι] [Zero A] [Sub A] {C : Set ((ι → A) × (ι → A))} (hC : C.Nontrivial) :
    symplecticPosetMinDist P C =
      sInf {d | ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ symplecticPosetDist P u v = d} := by
  classical
  rw [symplecticPosetMinDist_def]; split_ifs; rfl

/-- The empty code has symplectic poset minimum distance `0`. -/
@[simp]
theorem symplecticPosetMinDist_empty {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] :
    symplecticPosetMinDist P (∅ : Set ((ι → A) × (ι → A))) = 0 := by
  classical
  rw [symplecticPosetMinDist_def]; split_ifs with h1 h2
  · exact absurd h1 Set.not_nontrivial_empty
  · exact absurd h2 Set.not_nonempty_empty
  · rfl

/-- Any singleton code `{u}` has symplectic poset minimum distance `Fintype.card ι + 1`. -/
@[simp]
theorem symplecticPosetMinDist_singleton {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] (u : (ι → A) × (ι → A)) :
    symplecticPosetMinDist P ({u} : Set ((ι → A) × (ι → A))) = Fintype.card ι + 1 := by
  classical
  rw [symplecticPosetMinDist_def]; split_ifs with h1 h2
  · exact absurd h1 Set.not_nontrivial_singleton
  · rfl
  · exact absurd (Set.singleton_nonempty u) h2

/-- Any distinct pair of codewords bounds `symplecticPosetMinDist` from above. -/
theorem symplecticPosetMinDist_le {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] {C : Set ((ι → A) × (ι → A))} {u v : (ι → A) × (ι → A)}
    (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v) :
    symplecticPosetMinDist P C ≤ symplecticPosetDist P u v := by
  rw [symplecticPosetMinDist_eq_sInf_of_nontrivial P ⟨u, hu, v, hv, huv⟩]
  exact Nat.sInf_le ⟨u, hu, v, hv, huv, rfl⟩

/-- Every nontrivial code contains distinct codewords attaining `symplecticPosetMinDist P C`. -/
theorem exists_symplecticPosetDist_eq {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] {C : Set ((ι → A) × (ι → A))} (hC : C.Nontrivial) :
    ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ symplecticPosetDist P u v = symplecticPosetMinDist P C := by
  rw [symplecticPosetMinDist_eq_sInf_of_nontrivial P hC]
  obtain ⟨u, hu, v, hv, huv⟩ := hC
  exact Nat.sInf_mem (s := {d | ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ symplecticPosetDist P u v = d})
    ⟨_, u, hu, v, hv, huv, rfl⟩

/-- Lower-bound characterization of `symplecticPosetMinDist` on nontrivial codes. -/
theorem le_symplecticPosetMinDist_iff {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] {C : Set ((ι → A) × (ι → A))} (hC : C.Nontrivial) {d : ℕ} :
    d ≤ symplecticPosetMinDist P C ↔
      ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ symplecticPosetDist P u v := by
  refine ⟨fun hd u hu v hv huv ↦ hd.trans (symplecticPosetMinDist_le P hu hv huv), fun hd ↦ ?_⟩
  obtain ⟨u, hu, v, hv, huv, hdist⟩ := exists_symplecticPosetDist_eq P hC
  exact hdist ▸ hd u hu v hv huv

/-- Every nonempty code has strictly positive `symplecticPosetMinDist`. -/
theorem symplecticPosetMinDist_pos_of_nonempty {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [AddGroup A] {C : Set ((ι → A) × (ι → A))} (hC : C.Nonempty) :
    0 < symplecticPosetMinDist P C := by
  classical
  by_cases hnt : C.Nontrivial
  · exact (le_symplecticPosetMinDist_iff P hnt).2 fun u _ v _ huv ↦
      (symplecticPosetDist_def P u v) ▸ (symplecticPosetWeight_pos_iff P (u - v)).2
        (sub_ne_zero.2 huv)
  · rw [symplecticPosetMinDist_def]; split_ifs; exact Nat.succ_pos _

/-- `symplecticPosetMinDist P C` is bounded by `Fintype.card ι + 1`. -/
theorem symplecticPosetMinDist_le_card_add_one {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] (C : Set ((ι → A) × (ι → A))) :
    symplecticPosetMinDist P C ≤ Fintype.card ι + 1 := by
  classical
  rw [symplecticPosetMinDist_def]; split_ifs with hnt hne
  · obtain ⟨u, hu, v, hv, huv⟩ := hnt
    rw [← symplecticPosetMinDist_eq_sInf_of_nontrivial P ⟨u, hu, v, hv, huv⟩]
    exact (symplecticPosetMinDist_le P hu hv huv).trans
      ((symplecticPosetDist_le_card P u v).trans (Nat.le_succ _))
  · exact le_rfl
  · exact Nat.zero_le _

/-- For any nontrivial code `C`, `symplecticPosetMinDist P C ≤ Fintype.card ι`. -/
theorem symplecticPosetMinDist_le_card_of_nontrivial {ι A : Type*} (P : PartialOrder ι)
    [Fintype ι] [Zero A] [Sub A] {C : Set ((ι → A) × (ι → A))} (hC : C.Nontrivial) :
    symplecticPosetMinDist P C ≤ Fintype.card ι := by
  obtain ⟨u, hu, v, hv, huv⟩ := hC
  exact (symplecticPosetMinDist_le P hu hv huv).trans (symplecticPosetDist_le_card P u v)

/-- Antitonicity of `symplecticPosetMinDist` on nontrivial subcodes. -/
theorem symplecticPosetMinDist_le_of_subset {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [Zero A] [Sub A] {C D : Set ((ι → A) × (ι → A))} (hC : C.Nontrivial) (hCD : C ⊆ D) :
    symplecticPosetMinDist P D ≤ symplecticPosetMinDist P C := by
  obtain ⟨u, hu, v, hv, huv, hdist⟩ := exists_symplecticPosetDist_eq P hC
  exact hdist ▸ symplecticPosetMinDist_le P (hCD hu) (hCD hv) huv

/-- For a nonzero additive subgroup `C`, `symplecticPosetMinDist P C` equals the infimum of
`symplecticPosetWeight P w` over nonzero `w ∈ C`. -/
theorem symplecticPosetMinDist_addSubgroup_eq_sInf {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [AddGroup A] (C : AddSubgroup ((ι → A) × (ι → A))) (hC : C ≠ ⊥) :
    symplecticPosetMinDist P (C : Set ((ι → A) × (ι → A))) =
      sInf {d | ∃ w ∈ C, w ≠ 0 ∧ symplecticPosetWeight P w = d} := by
  obtain ⟨w₀, hw₀, hw₀0⟩ := C.bot_or_exists_ne_zero.resolve_left hC
  rw [symplecticPosetMinDist_eq_sInf_of_nontrivial P ⟨w₀, hw₀, 0, C.zero_mem, hw₀0⟩]
  congr 1; ext d
  constructor
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    exact ⟨u - v, C.sub_mem hu hv, sub_ne_zero.mpr huv, (symplecticPosetDist_def P u v).symm⟩
  · rintro ⟨w, hw, hw0, rfl⟩
    exact ⟨w, hw, 0, C.zero_mem, hw0, symplecticPosetDist_zero_right P w⟩

/-- Every nonzero additive subgroup `C` contains a nonzero element attaining
`symplecticPosetMinDist P C`. -/
theorem exists_symplecticPosetWeight_eq_of_ne_bot {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [AddGroup A] {C : AddSubgroup ((ι → A) × (ι → A))} (hC : C ≠ ⊥) :
    ∃ w ∈ C, w ≠ 0 ∧
      symplecticPosetWeight P w = symplecticPosetMinDist P (C : Set ((ι → A) × (ι → A))) := by
  rw [symplecticPosetMinDist_addSubgroup_eq_sInf P C hC]
  obtain ⟨w, hw, hw0⟩ := C.bot_or_exists_ne_zero.resolve_left hC
  exact Nat.sInf_mem (s := {d | ∃ w ∈ C, w ≠ 0 ∧ symplecticPosetWeight P w = d})
    ⟨_, w, hw, hw0, rfl⟩

/-- Lower-bound characterization of `symplecticPosetMinDist` on nonzero additive subgroups. -/
theorem le_symplecticPosetMinDist_addSubgroup_iff {ι A : Type*} (P : PartialOrder ι) [Fintype ι]
    [AddGroup A] {C : AddSubgroup ((ι → A) × (ι → A))} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ symplecticPosetMinDist P (C : Set ((ι → A) × (ι → A))) ↔
      ∀ w ∈ C, w ≠ 0 → d ≤ symplecticPosetWeight P w := by
  refine ⟨fun hd w hw hw0 ↦ ?_, fun hd ↦ ?_⟩
  · exact hd.trans ((symplecticPosetDist_zero_right P w) ▸
      symplecticPosetMinDist_le P hw C.zero_mem hw0)
  · obtain ⟨w, hw, hw0, hdist⟩ := exists_symplecticPosetWeight_eq_of_ne_bot P hC
    exact hdist ▸ hd w hw hw0

/-- When `C ≤ D` are additive subgroups of `(ι → A) × (ι → A)` with quotient cardinality
`2 < Nat.card (D ⧸ C.addSubgroupOf D)`, removing `C` from `D` preserves
`symplecticPosetMinDist`. -/
theorem symplecticPosetMinDist_sdiff_eq_of_two_lt_natCard_quotient {ι : Type*}
    (P : PartialOrder ι) [Fintype ι] {A : Type*} [AddCommGroup A]
    {C D : AddSubgroup ((ι → A) × (ι → A))}
    (hCD : C ≤ D) (hquot : 2 < Nat.card (D ⧸ C.addSubgroupOf D)) :
    symplecticPosetMinDist P ((D : Set ((ι → A) × (ι → A))) \ C) =
      symplecticPosetMinDist P (D : Set ((ι → A) × (ι → A))) := by
  classical
  let Q := D ⧸ C.addSubgroupOf D
  have hquot' : 2 < Nat.card Q := hquot
  have hQ_fin : Finite Q := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite Q
  have hQ_card : 2 < Fintype.card Q := by simpa [@Nat.card_eq_fintype_card Q] using hquot'
  have hD_ne : D ≠ ⊥ := fun hbot ↦ by
    subst hbot
    have hsub : Subsingleton
        (↥(⊥ : AddSubgroup ((ι → A) × (ι → A))) ⧸ C.addSubgroupOf ⊥) :=
      ⟨fun a b ↦ by
        induction a using QuotientAddGroup.induction_on with
        | H x => induction b using QuotientAddGroup.induction_on with
          | H y => exact congrArg QuotientAddGroup.mk (Subsingleton.elim x y)⟩
    have heq1 := Nat.card_of_subsingleton
      (0 : ↥(⊥ : AddSubgroup ((ι → A) × (ι → A))) ⧸ C.addSubgroupOf ⊥)
    omega
  have exists_coset_avoid : ∀ q₀ : Q, ∃ x : D, (QuotientAddGroup.mk x : Q) ≠ 0 ∧
      (QuotientAddGroup.mk x : Q) ≠ q₀ := fun q₀ ↦ by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt Finset.card_le_two hQ_card : ({0, q₀} : Finset Q).card < Fintype.card Q)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q; exact ⟨x, hq.1, hq.2⟩
  obtain ⟨w, hwD, hw0, hw_min⟩ := exists_symplecticPosetWeight_eq_of_ne_bot P hD_ne
  obtain ⟨⟨x, hxD⟩, hx_ne0, hx_ne⟩ := exists_coset_avoid (-(QuotientAddGroup.mk ⟨w, hwD⟩ : Q))
  have hxC : x ∉ C := fun h ↦ hx_ne0 ((QuotientAddGroup.eq_zero_iff (⟨x, hCD h⟩ : D)).mpr h)
  have hxwD : x + w ∈ D := D.add_mem hxD hwD
  have hxwC : x + w ∉ C := fun h ↦ by
    have h0 : (QuotientAddGroup.mk ⟨x + w, hxwD⟩ : Q) = 0 :=
      (QuotientAddGroup.eq_zero_iff (⟨x + w, hxwD⟩ : D)).mpr
        (show (⟨x + w, hxwD⟩ : D) ∈ C.addSubgroupOf D from h)
    have heq : (QuotientAddGroup.mk ⟨x, hxD⟩ : Q) + QuotientAddGroup.mk ⟨w, hwD⟩ = 0 := by
      rw [← QuotientAddGroup.mk_add]; exact h0
    exact hx_ne (eq_neg_of_add_eq_zero_left heq)
  have hne : x + w ≠ x := fun h ↦ hw0 (add_left_cancel (h.trans (add_zero x).symm))
  have hxw_mem : x + w ∈ (D : Set ((ι → A) × (ι → A))) \ C := ⟨hxwD, hxwC⟩
  have hx_mem : x ∈ (D : Set ((ι → A) × (ι → A))) \ C := ⟨hxD, hxC⟩
  have hsdiff_nt : ((D : Set ((ι → A) × (ι → A))) \ C).Nontrivial :=
    ⟨x + w, hxw_mem, x, hx_mem, hne⟩
  refine le_antisymm ?_ (symplecticPosetMinDist_le_of_subset P hsdiff_nt Set.sdiff_subset)
  have hle1 := symplecticPosetMinDist_le P hxw_mem hx_mem hne
  have hdist : symplecticPosetDist P (x + w) x = symplecticPosetWeight P w := by
    rw [symplecticPosetDist_def, add_sub_cancel_left]
  exact hle1.trans (hdist ▸ hw_min.le)

end PosetWeightAPI

end PaperLib.QuantumInformation
