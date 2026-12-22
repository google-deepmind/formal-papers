/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Quantum Witness Purification, Acceptance Operators, and Bell-Pair Preparation

Formalizes positive acceptance operators `acceptOpOfCodes` for quantum verification circuits on `m`
witness and `k` ancilla qubits, reversible ancilla-zero testing (`ancillaZeroCheckCodes`), 2D Jordan
invariant subspace identities (`jordan_round_identities`), and Bell-pair preparation of the
maximally mixed witness state (`eprMixCodes`) under standard Lean axioms.

References: C. Marriott & J. Watrous, *Quantum Arthur–Merlin games*, Comput. Complexity 14(2)
(2005), 122–152, doi:10.1007/s00037-005-0194-x; C. Jordan (1875), Bull. SMF 3; J. Watrous (2018).
-/
public section
namespace PaperLib.Computability.Quantum
open Finset Module PaperLib.Computability
open _root_.Computability
open scoped InnerProductSpace
/-! ### 0. Self-contained quantum circuit and polynomial-time foundations -/
namespace WitnessPurification
/-- State space `ℂ^{2^m}` of an `m`-qubit quantum register. -/
abbrev Qubits (m : ℕ) : Type := EuclideanSpace ℂ (Fin m → Bool)
/-- Computational basis state `|x⟩` in `Qubits m`. -/
@[expose]
noncomputable def ket {m : ℕ} (x : Fin m → Bool) : Qubits m := EuclideanSpace.single x (1 : ℂ)
private theorem ket_apply {m : ℕ} (x y : Fin m → Bool) :
    (ket x).ofLp y = if y = x then 1 else 0 := by simp [ket]
/-- Born-rule measurement probability on a subset of basis outcomes `S`. -/
@[expose] noncomputable def measureProb {ι : Type*} (ψ : EuclideanSpace ℂ ι) (S : Finset ι) : ℝ :=
  ∑ a ∈ S, ‖ψ.ofLp a‖ ^ 2
theorem measureProb_nonneg {ι : Type*} (ψ : EuclideanSpace ℂ ι) (S : Finset ι) :
    0 ≤ measureProb ψ S := sum_nonneg fun _ _ ↦ sq_nonneg _
theorem measureProb_univ {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    measureProb ψ univ = ‖ψ‖ ^ 2 := by rw [measureProb, EuclideanSpace.norm_sq_eq]
theorem measureProb_le_measureProb_univ {ι : Type*} [Fintype ι]
    (ψ : EuclideanSpace ℂ ι) (S : Finset ι) : measureProb ψ S ≤ measureProb ψ univ :=
  sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
/-- Orthogonal projection onto basis outcomes satisfying predicate `p`. -/
@[expose]
noncomputable def projOutcomes {ι : Type*} (p : ι → Prop) [DecidablePred p] :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 fun y ↦ if p y then ψ.ofLp y else 0
  map_add' _ _ := by ext y; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext y; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
theorem projOutcomes_apply {ι : Type*} (p : ι → Prop) [DecidablePred p]
    (ψ : EuclideanSpace ℂ ι) (y : ι) :
    (projOutcomes p ψ).ofLp y = if p y then ψ.ofLp y else 0 := rfl
theorem norm_projOutcomes_sq {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (ψ : EuclideanSpace ℂ ι) : ‖projOutcomes p ψ‖ ^ 2 = measureProb ψ (univ.filter p) := by
  rw [EuclideanSpace.norm_sq_eq, measureProb, sum_filter]
  exact sum_congr rfl fun _ _ ↦ by rw [projOutcomes_apply]; split_ifs <;> simp
private theorem projOutcomes_projOutcomes {ι : Type*} (p q : ι → Prop)
    [DecidablePred p] [DecidablePred q] (ψ : EuclideanSpace ℂ ι) :
    projOutcomes p (projOutcomes q ψ) = projOutcomes (fun y ↦ p y ∧ q y) ψ := by
  ext y; simp only [projOutcomes_apply]; split_ifs <;> tauto
theorem projOutcomes_add_projOutcomes_not {ι : Type*} (p : ι → Prop)
    [DecidablePred p] (ψ : EuclideanSpace ℂ ι) :
    projOutcomes p ψ + projOutcomes (fun y ↦ ¬ p y) ψ = ψ := by
  ext y; simp only [WithLp.ofLp_add, Pi.add_apply, projOutcomes_apply]; split_ifs <;> simp
/-- Linear restriction of amplitudes to a subset `S` of basis outcomes. -/
noncomputable def restrictOutcomes {ι : Type*} (S : Finset ι) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ S where
  toFun ψ := WithLp.toLp 2 fun x ↦ ψ.ofLp x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private theorem norm_restrictOutcomes_sq {ι : Type*} (S : Finset ι)
    (ψ : EuclideanSpace ℂ ι) : ‖restrictOutcomes S ψ‖ ^ 2 = measureProb ψ S := by
  rw [EuclideanSpace.norm_sq_eq, measureProb]; exact sum_coe_sort S fun a ↦ ‖ψ.ofLp a‖ ^ 2
private theorem re_inner_adjoint_comp_self_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (L : E →ₗ[ℂ] F) (ψ : E) : RCLike.re ⟪ψ, (L.adjoint ∘ₗ L) ψ⟫_ℂ = ‖L ψ‖ ^ 2 := by
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]
/-- Read bit `w` of a computational basis string `x`, defaulting to `false` for `w ≥ m`. -/
@[expose] def readBit {m : ℕ} (x : Fin m → Bool) (w : ℕ) : Bool :=
  if h : w < m then x ⟨w, h⟩ else false
theorem readBit_of_lt {m : ℕ} (x : Fin m → Bool) {w : ℕ} (hw : w < m) :
    readBit x w = x ⟨w, hw⟩ := by simp [readBit, hw]
theorem readBit_of_le {m : ℕ} (x : Fin m → Bool) {w : ℕ} (hw : m ≤ w) :
    readBit x w = false := by simp [readBit, Nat.not_lt.mpr hw]
theorem readBit_fin {m : ℕ} (x : Fin m → Bool) (i : Fin m) : readBit x i = x i := by
  simp [readBit, i.isLt]
theorem funext_readBit {m : ℕ} {x y : Fin m → Bool}
    (h : ∀ c : ℕ, readBit x c = readBit y c) : x = y :=
  funext fun i ↦ by simpa [readBit_fin] using h i.val
/-- Classical input basis state placing bitstring `x` on the first wires and `false` elsewhere. -/
@[expose] def inputState (m : ℕ) (x : List Bool) : Fin m → Bool := fun i ↦ x.getD i.val false
theorem readBit_inputState_of_le {m : ℕ} {x : List Bool} {c : ℕ} (hc : x.length ≤ c) :
    readBit (inputState m x) c = false := by
  by_cases hcm : c < m
  · rw [readBit_of_lt _ hcm, inputState, List.getD_eq_getElem?_getD, List.getElem?_eq_none hc]; rfl
  · exact readBit_of_le _ (not_lt.mp hcm)
/-- Contiguous wire-block embedding `i ↦ o + i` of `Fin m` into `Fin W`. -/
@[expose] def blockEmb {W : ℕ} (o : ℕ) {m : ℕ} (ho : o + m ≤ W) : Fin m ↪ Fin W where
  toFun i := ⟨o + i.val, by omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
@[simp] theorem blockEmb_apply_val {W o m : ℕ} (ho : o + m ≤ W) (i : Fin m) :
    (blockEmb o ho i : ℕ) = o + i := rfl
/-- Agreement of two bitstrings outside the image of a wire embedding `emb`. -/
@[expose] def AgreeOff {k m : ℕ} (emb : Fin k ↪ Fin m) (y bg : Fin m → Bool) : Prop :=
  ∀ j : Fin m, (∀ i : Fin k, emb i ≠ j) → y j = bg j
instance instDecidableAgreeOff {k m : ℕ} (emb : Fin k ↪ Fin m) (y bg : Fin m → Bool) :
    Decidable (AgreeOff emb y bg) := Fintype.decidableForallFintype
/-- Glue a sub-register bitstring `x` along `emb` onto background bits `bg`. -/
noncomputable def glue {k m : ℕ} (emb : Fin k ↪ Fin m) (x : Fin k → Bool)
    (bg : Fin m → Bool) : Fin m → Bool :=
  fun j ↦ by classical exact if h : ∃ i : Fin k, emb i = j then x h.choose else bg j
theorem glue_apply_emb {k m : ℕ} (emb : Fin k ↪ Fin m) (x : Fin k → Bool)
    (bg : Fin m → Bool) (i : Fin k) : glue emb x bg (emb i) = x i := by
  classical have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
  simp only [glue, hex, ↓reduceDIte]; exact congrArg x (emb.injective hex.choose_spec)
theorem glue_of_not {k m : ℕ} (emb : Fin k ↪ Fin m) (x : Fin k → Bool)
    (bg : Fin m → Bool) {j : Fin m} (hj : ∀ i : Fin k, emb i ≠ j) : glue emb x bg j = bg j := by
  classical simp [glue, show ¬ ∃ i : Fin k, emb i = j from fun ⟨i, hi⟩ ↦ hj i hi]
theorem glue_comp {k m : ℕ} (emb : Fin k ↪ Fin m) (x : Fin k → Bool)
    (bg : Fin m → Bool) : glue emb x bg ∘ emb = x := funext fun i ↦ glue_apply_emb emb x bg i
private theorem agreeOff_glue {k m : ℕ} (emb : Fin k ↪ Fin m) (x : Fin k → Bool)
    (bg : Fin m → Bool) : AgreeOff emb (glue emb x bg) bg := fun _ hj ↦ glue_of_not emb x bg hj
private theorem glue_comp_of_agreeOff {k m : ℕ} {emb : Fin k ↪ Fin m} {y bg : Fin m → Bool}
    (ha : AgreeOff emb y bg) : glue emb (y ∘ emb) bg = y := funext fun j ↦ by
  by_cases h : ∃ i : Fin k, emb i = j
  · rcases h with ⟨i, rfl⟩; exact glue_apply_emb emb (y ∘ emb) bg i
  · push Not at h; rw [glue_of_not emb _ bg h, ha j h]
theorem readBit_glue_of_forall_ne {k m : ℕ} (emb : Fin k ↪ Fin m) (x : Fin k → Bool)
    (bg : Fin m → Bool) {c : ℕ} (hc : ∀ i : Fin k, (emb i : ℕ) ≠ c) :
    readBit (glue emb x bg) c = readBit bg c := by
  by_cases hcm : c < m
  · rw [readBit_of_lt _ hcm, readBit_of_lt _ hcm]
    exact glue_of_not emb x bg fun i hi ↦ hc i (congrArg Fin.val hi)
  · rw [readBit_of_le _ (not_lt.mp hcm), readBit_of_le _ (not_lt.mp hcm)]
theorem sum_agreeOff {k m : ℕ} {M : Type*} [AddCommMonoid M] (emb : Fin k ↪ Fin m)
    (bg : Fin m → Bool) (f : (Fin m → Bool) → M) [DecidablePred (fun y ↦ AgreeOff emb y bg)] :
    (∑ y : Fin m → Bool, if AgreeOff emb y bg then f y else 0) =
      ∑ x : Fin k → Bool, f (glue emb x bg) := by
  classical rw [← sum_filter]
  exact (sum_bij (fun (x : Fin k → Bool) _ ↦ glue emb x bg)
    (fun x _ ↦ mem_filter.mpr ⟨mem_univ _, agreeOff_glue emb x bg⟩)
    (fun _ _ _ _ h ↦ by simpa [glue_comp] using congrArg (· ∘ emb) h)
    (fun y hy ↦ ⟨y ∘ emb, mem_univ _, glue_comp_of_agreeOff (mem_filter.mp hy).2⟩)
    (fun _ _ ↦ rfl)).symm
/-- Isometric embedding of `Qubits k` into `Qubits m` along `emb` with classical background `bg`. -/
@[expose] noncomputable def embedState {k m : ℕ} (emb : Fin k ↪ Fin m) (bg : Fin m → Bool) :
    Qubits k →ₗᵢ[ℂ] Qubits m where
  toFun ψ := WithLp.toLp 2 fun y ↦ if AgreeOff emb y bg then ψ.ofLp (y ∘ emb) else 0
  map_add' _ _ := by ext y; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext y; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hterm (y : Fin m → Bool) : ‖(if AgreeOff emb y bg then ψ.ofLp (y ∘ emb) else 0)‖ ^ 2 =
        if AgreeOff emb y bg then ‖ψ.ofLp (y ∘ emb)‖ ^ 2 else 0 := by split_ifs <;> simp
    change (∑ y : Fin m → Bool, ‖(if AgreeOff emb y bg then ψ.ofLp (y ∘ emb) else 0)‖ ^ 2) = _
    simp_rw [hterm]; rw [sum_agreeOff emb bg (fun y ↦ ‖ψ.ofLp (y ∘ emb)‖ ^ 2)]
    exact sum_congr rfl fun _ _ ↦ by rw [glue_comp]
theorem embedState_apply {k m : ℕ} (emb : Fin k ↪ Fin m) (bg : Fin m → Bool)
    (ψ : Qubits k) (y : Fin m → Bool) :
    (embedState emb bg ψ).ofLp y = if AgreeOff emb y bg then ψ.ofLp (y ∘ emb) else 0 := rfl
theorem embedState_ket {k m : ℕ} (emb : Fin k ↪ Fin m) (bg : Fin m → Bool)
    (x : Fin k → Bool) : embedState emb bg (ket x) = ket (glue emb x bg) := by
  ext y; rw [embedState_apply, ket_apply, ket_apply]
  by_cases ha : AgreeOff emb y bg
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ha).elim]
    by_cases hxy : y ∘ emb = x
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hxy).elim,
        ite_eq_left_iff.mpr fun h ↦ (h (by rw [← hxy, glue_comp_of_agreeOff ha])).elim]
    · simp [hxy, show y ≠ glue emb x bg from fun h ↦ hxy (by rw [h, glue_comp])]
  · simp [ha, show y ≠ glue emb x bg from fun h ↦ ha (h ▸ agreeOff_glue emb x bg)]
theorem embedState_eq_sum {k m : ℕ} (emb : Fin k ↪ Fin m) (bg : Fin m → Bool)
    (ψ : Qubits k) :
    embedState emb bg ψ = ∑ z : Fin k → Bool, ψ.ofLp z • ket (glue emb z bg) := by
  conv_lhs => rw [show ψ = ∑ z : Fin k → Bool, ψ.ofLp z • ket z by ext w; simp [ket_apply]]
  rw [map_sum]; exact sum_congr rfl fun _ _ ↦ by rw [map_smul, embedState_ket]
/-- Elementary gate code over `{H, NOT, CNOT, Toffoli}`: `(true, t, [])` is Hadamard on `t`,
and `(false, t, cs)` with `cs.length ≤ 2` is a controlled-NOT targeting `t`. -/
abbrev GateCode : Type := Bool × ℕ × List ℕ
/-- Target wire index of a `GateCode`. -/
@[expose] def GateCode.target (g : GateCode) : ℕ := g.2.1
/-- Control wire list of a `GateCode`. -/
@[expose] def GateCode.controls (g : GateCode) : List ℕ := g.2.2
@[simp] theorem target_mk (b : Bool) (t : ℕ) (cs : List ℕ) :
    GateCode.target (b, t, cs) = t := rfl
@[simp] theorem controls_mk (b : Bool) (t : ℕ) (cs : List ℕ) :
    GateCode.controls (b, t, cs) = cs := rfl
/-- Shift all wire indices of a `GateCode` upward by `o`. -/
@[expose] def GateCode.shift (o : ℕ) (g : GateCode) : GateCode :=
  (g.1, g.2.1 + o, g.2.2.map (· + o))
/-- Well-formedness of an elementary `GateCode` on an `m`-qubit register. -/
@[expose] def WellFormed (m : ℕ) : GateCode → Prop
  | (true, t, cs) => cs = [] ∧ (t :: cs).Nodup ∧ ∀ w ∈ t :: cs, w < m
  | (false, t, cs) => cs.length ≤ 2 ∧ (t :: cs).Nodup ∧ ∀ w ∈ t :: cs, w < m
instance instDecidablePredWellFormed (m : ℕ) : DecidablePred (WellFormed m)
  | (true, _, _) => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | (false, _, _) => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
/-- Predicate asserting that every gate in `gs` is a well-formed classical gate on `W` qubits. -/
@[expose] def IsClassical (W : ℕ) (gs : List GateCode) : Prop :=
  ∀ g ∈ gs, g.1 = false ∧ WellFormed W g
theorem IsClassical.append {W : ℕ} {gs₁ gs₂ : List GateCode} :
    IsClassical W (gs₁ ++ gs₂) ↔ IsClassical W gs₁ ∧ IsClassical W gs₂ :=
  ⟨fun h ↦ ⟨fun g hg ↦ h g (List.mem_append_left _ hg),
    fun g hg ↦ h g (List.mem_append_right _ hg)⟩,
   fun ⟨h₁, h₂⟩ g hg ↦ (List.mem_append.mp hg).elim (h₁ g) (h₂ g)⟩
theorem IsClassical.cons {W : ℕ} {g : GateCode} {gs : List GateCode} :
    IsClassical W (g :: gs) ↔ (g.1 = false ∧ WellFormed W g) ∧ IsClassical W gs :=
  ⟨fun h ↦ ⟨h g List.mem_cons_self, fun g' hg' ↦ h g' (List.mem_cons_of_mem _ hg')⟩,
   fun ⟨hg, hgs⟩ g' hg' ↦ (List.mem_cons.mp hg').elim (· ▸ hg) (hgs g')⟩
theorem IsClassical.reverse {W : ℕ} {gs : List GateCode} (h : IsClassical W gs) :
    IsClassical W gs.reverse := fun g hg ↦ h g (List.mem_reverse.mp hg)
/-- Number of Hadamard gates in a `GateCode` list. -/
@[expose] def hadamardCount (gs : List GateCode) : ℕ := gs.countP fun g ↦ g.1
theorem hadamardCount_eq_countP (gs : List GateCode) :
    hadamardCount gs = gs.countP fun g ↦ g.1 := rfl
/-- Layer of `m` Hadamard gates on contiguous wires `o, …, o + m - 1`. -/
@[expose] def hadamardCodes (o m : ℕ) : List GateCode :=
  (List.range m).map fun i ↦ (true, o + i, [])
private theorem wellFormed_hadamardCodes {W o m : ℕ} (ho : o + m ≤ W) :
    ∀ g ∈ hadamardCodes o m, WellFormed W g := fun _ hg ↦ by
  obtain ⟨_, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
  exact ⟨rfl, by simp, by simp; omega⟩
/-- Single classical controlled-NOT basis transition induced by `g` on `m` qubits. -/
@[expose] def classicalStep {m : ℕ} (g : GateCode) (x : Fin m → Bool) : Fin m → Bool :=
  if ht : g.2.1 < m then
    Function.update x ⟨g.2.1, ht⟩ (x ⟨g.2.1, ht⟩ ^^ g.2.2.all (readBit x)) else x
theorem readBit_classicalStep {m : ℕ} (g : GateCode) (x : Fin m → Bool) (c : ℕ) :
    readBit (classicalStep g x) c = (readBit x c ^^
      (decide (c = GateCode.target g ∧ c < m) && (GateCode.controls g).all (readBit x))) := by
  rcases g with ⟨b, t, cs⟩; by_cases ht : t < m
  · simp only [classicalStep, ht, ↓reduceDIte, target_mk, controls_mk]
    by_cases hc : c = t
    · subst hc; rw [readBit_of_lt _ ht, readBit_of_lt _ ht, Function.update_self]; simp [ht]
    · by_cases hcm : c < m
      · rw [readBit_of_lt _ hcm, readBit_of_lt _ hcm,
          Function.update_of_ne (by simp [Fin.ext_iff, hc])]; simp [hc]
      · rw [readBit_of_le _ (not_lt.mp hcm), readBit_of_le _ (not_lt.mp hcm)]; simp [hc]
  · simp only [classicalStep, ht, ↓reduceDIte, target_mk, controls_mk]
    simp [show ¬ (c = t ∧ c < m) from fun ⟨h1, h2⟩ ↦ ht (h1 ▸ h2)]
private theorem classicalStep_involutive {m : ℕ} {g : GateCode}
    (hnot : g.2.1 ∉ g.2.2) (x : Fin m → Bool) : classicalStep g (classicalStep g x) = x := by
  refine funext_readBit fun c ↦ ?_
  have hall : g.2.2.all (readBit (classicalStep g x)) = g.2.2.all (readBit x) := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    have hmem (w) (hw : w ∈ g.2.2) : readBit (classicalStep g x) w = readBit x w := by
      rw [readBit_classicalStep]; simp [show w ≠ GateCode.target g from
        fun h ↦ by rw [GateCode.target] at h; exact hnot (h ▸ hw)]
    exact ⟨fun h w hw ↦ hmem w hw ▸ h w hw, fun h w hw ↦ (hmem w hw).symm ▸ h w hw⟩
  rw [readBit_classicalStep, readBit_classicalStep, GateCode.controls, hall, Bool.xor_assoc,
    Bool.xor_self, Bool.xor_false]
/-- Sequential classical basis evaluation of a list of gate codes on `m` qubits. -/
@[expose] def classicalRun {m : ℕ} : List GateCode → (Fin m → Bool) → (Fin m → Bool)
  | [], x => x
  | g :: gs, x => classicalRun gs (classicalStep g x)
theorem classicalRun_nil {m : ℕ} (x : Fin m → Bool) : classicalRun [] x = x := rfl
theorem classicalRun_cons {m : ℕ} (g : GateCode) (gs : List GateCode) (x : Fin m → Bool) :
    classicalRun (g :: gs) x = classicalRun gs (classicalStep g x) := rfl
theorem classicalRun_append {m : ℕ} (gs₁ gs₂ : List GateCode) (x : Fin m → Bool) :
    classicalRun (gs₁ ++ gs₂) x = classicalRun gs₂ (classicalRun gs₁ x) := by
  induction gs₁ generalizing x with
  | nil => rfl | cons g gs ih => exact ih (classicalStep g x)
private theorem classicalRun_reverse_classicalRun {W : ℕ} {gs : List GateCode}
    (hcl : IsClassical W gs) (x : Fin W → Bool) :
    classicalRun gs.reverse (classicalRun gs x) = x := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rcases IsClassical.cons.mp hcl with ⟨⟨hb, hwf⟩, hgs⟩
    rcases g with ⟨_ | _, t, cs⟩
    · rw [List.reverse_cons, classicalRun_append, classicalRun_cons (false, t, cs) gs, ih hgs,
        classicalRun_cons, classicalRun_nil]
      exact classicalStep_involutive (List.nodup_cons.mp hwf.2.1).1 x
    · cases hb
theorem readBit_classicalRun_of_forall_ne {W : ℕ} {gs : List GateCode} {c : ℕ}
    (hne : ∀ g ∈ gs, GateCode.target g ≠ c) (x : Fin W → Bool) :
    readBit (classicalRun gs x) c = readBit x c := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [classicalRun_cons, ih fun g' hg' ↦ hne g' (List.mem_cons_of_mem _ hg'),
      readBit_classicalStep]
    simp [Ne.symm (hne g List.mem_cons_self)]
private theorem readBit_classicalRun_of_mem {W : ℕ} {gs : List GateCode}
    (hlt : ∀ g ∈ gs, GateCode.target g < W)
    (hnd : (gs.map GateCode.target).Nodup)
    (hread : ∀ g ∈ gs, ∀ g' ∈ gs, GateCode.target g ∉ GateCode.controls g')
    (X : Fin W → Bool) {g : GateCode} (hg : g ∈ gs) :
    readBit (classicalRun gs X) (GateCode.target g) =
      (readBit X (GateCode.target g) ^^ (GateCode.controls g).all (readBit X)) := by
  induction gs generalizing X with
  | nil => cases hg
  | cons g₀ gs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    have hctrl (g' : GateCode) (hg' : g' ∈ g₀ :: gs) :
        (GateCode.controls g').all (readBit (classicalStep g₀ X)) =
          (GateCode.controls g').all (readBit X) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      have hbit : ∀ w ∈ GateCode.controls g', readBit (classicalStep g₀ X) w = readBit X w :=
        fun w hw ↦ by
          rw [readBit_classicalStep]; simp [show w ≠ GateCode.target g₀ from fun h ↦
            hread g₀ List.mem_cons_self g' hg' (h ▸ hw)]
      exact ⟨fun h w hw ↦ hbit w hw ▸ h w hw, fun h w hw ↦ (hbit w hw).symm ▸ h w hw⟩
    rw [classicalRun_cons]
    rcases List.mem_cons.mp hg with rfl | hg'
    · rw [readBit_classicalRun_of_forall_ne (fun g' hg' h ↦
          hnd.1 (List.mem_map.mpr ⟨g', hg', h⟩)), readBit_classicalStep]
      simp [hlt g List.mem_cons_self]
    · rw [ih (fun g' h ↦ hlt g' (List.mem_cons_of_mem _ h)) hnd.2
          (fun a ha b hb ↦ hread a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
          _ hg', hctrl g (List.mem_cons_of_mem _ hg'), readBit_classicalStep]
      simp [show GateCode.target g ≠ GateCode.target g₀ from
        fun h ↦ hnd.1 (List.mem_map.mpr ⟨g, hg', h⟩)]
theorem classicalRun_glue {k W : ℕ} (emb : Fin k ↪ Fin W) {gs : List GateCode}
    (ht : ∀ g ∈ gs, ∀ i : Fin k, (emb i : ℕ) ≠ GateCode.target g)
    (hc : ∀ g ∈ gs, ∀ i : Fin k, (emb i : ℕ) ∉ GateCode.controls g)
    (x : Fin k → Bool) (bg : Fin W → Bool) :
    classicalRun gs (glue emb x bg) = glue emb x (classicalRun gs bg) := by
  induction gs generalizing bg with
  | nil => rfl
  | cons g gs ih =>
    rw [classicalRun_cons, classicalRun_cons, ← ih
      (fun g' hg' ↦ ht g' (List.mem_cons_of_mem _ hg'))
      (fun g' hg' ↦ hc g' (List.mem_cons_of_mem _ hg'))]
    congr 1
    have hall : (GateCode.controls g).all (readBit (glue emb x bg)) =
        (GateCode.controls g).all (readBit bg) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      have hbit : ∀ w ∈ GateCode.controls g, readBit (glue emb x bg) w = readBit bg w :=
        fun w hw ↦ readBit_glue_of_forall_ne emb x bg fun i hi ↦
          hc g List.mem_cons_self i (hi.symm ▸ hw)
      exact ⟨fun h w hw ↦ hbit w hw ▸ h w hw, fun h w hw ↦ (hbit w hw).symm ▸ h w hw⟩
    funext q; by_cases hq : ∃ i : Fin k, emb i = q
    · rcases hq with ⟨i, rfl⟩
      rw [glue_apply_emb, ← readBit_fin (classicalStep g _), readBit_classicalStep, readBit_fin,
        glue_apply_emb]
      simp [ht g List.mem_cons_self i]
    · push Not at hq
      rw [glue_of_not emb _ _ hq, ← readBit_fin (classicalStep g _),
        ← readBit_fin (classicalStep g _), readBit_classicalStep, readBit_classicalStep,
        hall, readBit_fin, readBit_fin, glue_of_not emb _ _ hq]
/-- A unitary gate placed on an `m`-qubit register. -/
structure PlacedGate (m : ℕ) where
  /-- Unitary action of the placed gate on `Qubits m`. -/
  eval : Qubits m →ₗᵢ[ℂ] Qubits m
private noncomputable def PlacedGate.involutivePerm {m : ℕ}
    (f : (Fin m → Bool) → (Fin m → Bool)) (hf : ∀ x, f (f x) = x) : PlacedGate m where
  eval :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun x ↦ ψ.ofLp (f x), map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun ψ ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv (Function.Involutive.toPerm f hf) _ _ fun _ ↦ rfl }
private theorem PlacedGate.involutivePerm_eval_apply {m : ℕ}
    (f : (Fin m → Bool) → (Fin m → Bool)) (hf : ∀ x, f (f x) = x) (ψ : Qubits m)
    (y : Fin m → Bool) : ((PlacedGate.involutivePerm f hf).eval ψ).ofLp y = ψ.ofLp (f y) := rfl
private theorem PlacedGate.involutivePerm_eval_ket {m : ℕ}
    (f : (Fin m → Bool) → (Fin m → Bool)) (hf : ∀ x, f (f x) = x) (x : Fin m → Bool) :
    (PlacedGate.involutivePerm f hf).eval (ket x) = ket (f x) := by
  ext y; change (ket x).ofLp (f y) = (ket (f x)).ofLp y; rw [ket_apply, ket_apply]
  by_cases h : y = f x
  · subst h; simp [hf]
  · simp [h, show f y ≠ x from fun hfx ↦ h (by rw [← hfx, hf])]
private theorem PlacedGate.involutivePerm_eval_twice {m : ℕ}
    (f : (Fin m → Bool) → (Fin m → Bool)) (hf : ∀ x, f (f x) = x) (ψ : Qubits m) :
    (PlacedGate.involutivePerm f hf).eval ((PlacedGate.involutivePerm f hf).eval ψ) = ψ := by
  ext x; exact congrArg ψ.ofLp (hf x)
private lemma sum_split_qubit {m : ℕ} (t : Fin m) (g : (Fin m → Bool) → ℝ) :
    ∑ x : Fin m → Bool, g x = ∑ x ∈ univ.filter (fun x : Fin m → Bool ↦ x t = false),
        (g x + g (Function.update x t true)) := by
  rw [← sum_filter_add_sum_filter_not univ (fun x : Fin m → Bool ↦ x t = false), sum_add_distrib]
  congr 1
  refine sum_bij (fun x _ ↦ Function.update x t false) (fun _ _ ↦ by simp)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ funext fun i ↦ by
      simp only [mem_filter, mem_univ, true_and] at hx₁ hx₂
      by_cases hi : i = t
      · subst hi; cases h1 : x₁ i <;> cases h2 : x₂ i <;> simp_all
      · simpa [hi] using congrFun heq i)
    (fun y hy ↦ ⟨Function.update y t true, by simp, funext fun i ↦ by
      simp only [mem_filter, mem_univ, true_and] at hy; by_cases hi : i = t <;> simp [hi, hy]⟩)
    (fun x hx ↦ congrArg g <| funext fun i ↦ by
      simp only [mem_filter, mem_univ, true_and] at hx
      by_cases hi : i = t
      · subst hi; cases hx' : x i <;> simp_all
      · simp [hi])
private lemma hadamard_norm_pair (a b : ℂ) : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a + b)‖ ^ 2 +
      ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (a - b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hc : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [norm_mul, mul_pow, norm_mul, mul_pow, hc, ← mul_add]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]; ring
private noncomputable def PlacedGate.hadamard {m : ℕ} (t : Fin m) : PlacedGate m where
  eval :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun x ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update x t false) +
          (if x t then (-1 : ℂ) else 1) * ψ.ofLp (Function.update x t true))
      map_add' := fun _ _ ↦ by ext x; simp only [PiLp.add_apply]; ring
      map_smul' := fun _ _ ↦ by
        ext x; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      norm_map' := fun ψ ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_split_qubit t,
          sum_split_qubit t]
        refine sum_congr rfl fun x hx ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hx
        have hupd0 : Function.update x t false = x :=
          funext fun i ↦ by by_cases hi : i = t <;> simp [hi, hx]
        have hupd10 : Function.update (Function.update x t true) t false = x := by
          rw [Function.update_idem, hupd0]
        change ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * _‖ ^ 2 + ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * _‖ ^ 2 = _
        rw [hupd0, hupd10, Function.update_idem, Function.update_self, hx]
        simpa [sub_eq_add_neg] using
          hadamard_norm_pair (ψ.ofLp x) (ψ.ofLp (Function.update x t true)) }
private theorem PlacedGate.hadamard_eval_apply {m : ℕ} (t : Fin m) (ψ : Qubits m)
    (x : Fin m → Bool) :
    ((PlacedGate.hadamard t).eval ψ).ofLp x = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (ψ.ofLp (Function.update x t false) +
        (if x t then (-1 : ℂ) else 1) * ψ.ofLp (Function.update x t true)) := rfl
private theorem PlacedGate.hadamard_eval_twice {m : ℕ} (t : Fin m) (ψ : Qubits m) :
    (PlacedGate.hadamard t).eval ((PlacedGate.hadamard t).eval ψ) = ψ := by
  have hc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  ext x; simp only [PlacedGate.hadamard_eval_apply, Function.update_idem, Function.update_self,
    Bool.false_eq_true, ↓reduceIte, one_mul]
  cases hxt : x t
  · rw [show Function.update x t false = x from
      funext fun i ↦ by by_cases hi : i = t <;> simp [hi, hxt]]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; linear_combination (2 * ψ.ofLp x) * hc
  · rw [show Function.update x t true = x from
      funext fun i ↦ by by_cases hi : i = t <;> simp [hi, hxt]]
    simp only [↓reduceIte]; linear_combination (2 * ψ.ofLp x) * hc
private theorem PlacedGate.hadamard_eval_ket_false {m : ℕ} (t : Fin m)
    {x : Fin m → Bool} (hx : x t = false) : (PlacedGate.hadamard t).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket x + ket (Function.update x t true)) := by
  ext y; rw [PlacedGate.hadamard_eval_apply]
  change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * _ =
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ((ket x).ofLp y + (ket (Function.update x t true)).ofLp y)
  congr 1
  have hne : Function.update y t true ≠ x := fun h ↦ by have := congrFun h t; simp [hx] at this
  rw [ket_apply, ket_apply, ket_apply, ket_apply,
    ite_eq_right_iff.mpr fun h ↦ (hne h).elim, mul_zero, add_zero]
  by_cases hy : y = x
  · subst hy; simp [show Function.update y t false = y from
      funext fun i ↦ by by_cases hi : i = t <;> simp [hi, hx],
      show y ≠ Function.update y t true from fun h ↦ by have := congrFun h t; simp [hx] at this]
  · by_cases hy1 : y = Function.update x t true
    · subst hy1; simp [show Function.update (Function.update x t true) t false = x from by
        rw [Function.update_idem]; exact funext fun i ↦ by by_cases hi : i = t <;> simp [hi, hx],
        hy]
    · have hne0 : Function.update y t false ≠ x := fun h ↦ by
        cases hyt : y t
        · exact hy (by rw [← h]; funext i; by_cases hi : i = t <;> simp [hi, hyt])
        · exact hy1 (by rw [← h]; funext i; by_cases hi : i = t <;> simp [hi, hyt])
      simp [hne0, hy, hy1]
/-- Compile a single `GateCode` into a `PlacedGate m`, or `none` if ill formed. -/
noncomputable def toPlacedGate? (m : ℕ) : GateCode → Option (PlacedGate m)
  | (true, t, []) => if ht : t < m then some (PlacedGate.hadamard ⟨t, ht⟩) else none
  | (true, _, _ :: _) => none
  | (false, t, cs) =>
    if h : WellFormed m (false, t, cs) then
      some (PlacedGate.involutivePerm (classicalStep (false, t, cs))
        (classicalStep_involutive (List.nodup_cons.mp h.2.1).1))
    else none
private theorem toPlacedGate?_isSome_of_wellFormed {m : ℕ} {g : GateCode} (hg : WellFormed m g) :
    ∃ p, toPlacedGate? m g = some p ∧ ∀ ψ, p.eval (p.eval ψ) = ψ := by
  rcases g with ⟨_ | _, t, cs⟩
  · exact ⟨PlacedGate.involutivePerm (classicalStep (false, t, cs))
      (classicalStep_involutive (List.nodup_cons.mp hg.2.1).1),
      by simp [toPlacedGate?, hg], PlacedGate.involutivePerm_eval_twice _ _⟩
  · rcases hg with ⟨rfl, _, hlt⟩
    exact ⟨PlacedGate.hadamard ⟨t, hlt t List.mem_cons_self⟩,
      by simp [toPlacedGate?, hlt t List.mem_cons_self], PlacedGate.hadamard_eval_twice _⟩
/-- Quantum circuit on `m` qubits: an ordered list of placed gates applied head-to-tail. -/
abbrev Circuit (m : ℕ) : Type := List (PlacedGate m)
/-- Compile a list of gate codes into a `Circuit m`. -/
@[expose] noncomputable def Circuit.ofCodes (m : ℕ) (gs : List GateCode) : Circuit m :=
  gs.filterMap (toPlacedGate? m)
theorem Circuit.ofCodes_nil (m : ℕ) : Circuit.ofCodes m [] = [] := rfl
theorem Circuit.ofCodes_append (m : ℕ) (gs₁ gs₂ : List GateCode) :
    Circuit.ofCodes m (gs₁ ++ gs₂) = Circuit.ofCodes m gs₁ ++ Circuit.ofCodes m gs₂ :=
  List.filterMap_append
/-- Evaluate a quantum circuit as a linear isometry on `Qubits m`. -/
@[expose] noncomputable def Circuit.eval {m : ℕ} : Circuit m → (Qubits m →ₗᵢ[ℂ] Qubits m)
  | [] => LinearIsometry.id
  | g :: gs => (Circuit.eval gs).comp g.eval
theorem Circuit.eval_append {m : ℕ} (C₁ C₂ : Circuit m) (ψ : Qubits m) :
    Circuit.eval (C₁ ++ C₂) ψ = Circuit.eval C₂ (Circuit.eval C₁ ψ) := by
  induction C₁ generalizing ψ with
  | nil => rfl | cons g gs ih => exact ih (g.eval ψ)
/-- Run a quantum circuit starting from computational basis state `|x⟩`. -/
noncomputable def Circuit.run {m : ℕ} (C : Circuit m) (x : Fin m → Bool) : Qubits m :=
  Circuit.eval C (ket x)
private theorem Circuit.eval_ofCodes_reverse {W : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) (ψ : Qubits W) :
    Circuit.eval (Circuit.ofCodes W gs.reverse) (Circuit.eval (Circuit.ofCodes W gs) ψ) = ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨p, hp, hinv⟩ := toPlacedGate?_isSome_of_wellFormed (hgs g List.mem_cons_self)
    have hcons : Circuit.ofCodes W (g :: gs) = p :: Circuit.ofCodes W gs := by
      simp [Circuit.ofCodes, hp]
    have hrev : Circuit.ofCodes W (g :: gs).reverse = Circuit.ofCodes W gs.reverse ++ [p] := by
      rw [List.reverse_cons, Circuit.ofCodes_append]; simp [Circuit.ofCodes, hp]
    rw [hcons, hrev, Circuit.eval_append]
    change p.eval (Circuit.eval (Circuit.ofCodes W gs.reverse)
      (Circuit.eval (Circuit.ofCodes W gs) (p.eval ψ))) = ψ
    rw [ih (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')), hinv]
private theorem Circuit.eval_ofCodes_of_reverse {W : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) (ψ : Qubits W) :
    Circuit.eval (Circuit.ofCodes W gs) (Circuit.eval (Circuit.ofCodes W gs.reverse) ψ) = ψ := by
  simpa using Circuit.eval_ofCodes_reverse (gs := gs.reverse)
    (fun g hg ↦ hgs g (List.mem_reverse.mp hg)) ψ
theorem Circuit.eval_ofCodes_ket {W : ℕ} {gs : List GateCode}
    (hcl : IsClassical W gs) (x : Fin W → Bool) :
    Circuit.eval (Circuit.ofCodes W gs) (ket x) = ket (classicalRun gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rcases IsClassical.cons.mp hcl with ⟨⟨hb, hwf⟩, hgs⟩
    rcases g with ⟨_ | _, t, cs⟩
    · have hcons : Circuit.ofCodes W ((false, t, cs) :: gs) =
          PlacedGate.involutivePerm (classicalStep (false, t, cs))
            (classicalStep_involutive (List.nodup_cons.mp hwf.2.1).1) ::
          Circuit.ofCodes W gs := by simp [Circuit.ofCodes, toPlacedGate?, hwf]
      rw [hcons, classicalRun_cons]
      change Circuit.eval (Circuit.ofCodes W gs) ((PlacedGate.involutivePerm _ _).eval (ket x)) = _
      rw [PlacedGate.involutivePerm_eval_ket, ih hgs]
    · cases hb
private theorem eval_hadamardCodes_ket {W o m : ℕ} (ho : o + m ≤ W)
    (x : Fin W → Bool) (hx : ∀ i : Fin m, x (blockEmb o ho i) = false) :
    Circuit.eval (Circuit.ofCodes W (hadamardCodes o m)) (ket x) = ∑ z : Fin m → Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m • ket (glue (blockEmb o ho) z x) := by
  induction m with
  | zero =>
    have hglue : ∀ z : Fin 0 → Bool, glue (blockEmb o ho) z x = x :=
      fun z ↦ funext fun j ↦ glue_of_not _ _ _ fun i ↦ i.elim0
    simp only [hadamardCodes, List.range_zero, List.map_nil, Circuit.ofCodes_nil, Circuit.eval,
      LinearIsometry.coe_id, id_eq, pow_zero, one_smul, Fintype.sum_unique, hglue]
  | succ m ih =>
    have ho' : o + m ≤ W := by omega
    have hsplit : hadamardCodes o (m + 1) = hadamardCodes o m ++ [(true, o + m, [])] := by
      simp [hadamardCodes, List.range_succ]
    have hlast : Circuit.ofCodes W [(true, o + m, [])] =
        [PlacedGate.hadamard ⟨o + m, by omega⟩] := by
      simp [Circuit.ofCodes, toPlacedGate?, show o + m < W by omega]
    rw [hsplit, Circuit.ofCodes_append, Circuit.eval_append,
      ih ho' (fun i ↦ hx i.castSucc), hlast, map_sum]
    have hstep (z : Fin m → Bool) : Circuit.eval [PlacedGate.hadamard ⟨o + m, by omega⟩]
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m • ket (glue (blockEmb o ho') z x)) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + 1) • ket (glue (blockEmb o ho) (Fin.snoc z false) x) +
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + 1) •
              ket (glue (blockEmb o ho) (Fin.snoc z true) x) := by
      rw [map_smul]
      have h0 : glue (blockEmb o ho') z x ⟨o + m, by omega⟩ = false := by
        rw [glue_of_not _ _ _ fun i hi ↦ by have := congrArg Fin.val hi; simp at this; omega]
        exact hx (Fin.last m)
      change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m •
        (PlacedGate.hadamard ⟨o + m, by omega⟩).eval (ket (glue (blockEmb o ho') z x)) = _
      rw [PlacedGate.hadamard_eval_ket_false _ h0, smul_smul, ← pow_succ, smul_add]
      have hnot_all (q : Fin W) (hqm : q ≠ ⟨o + m, by omega⟩)
          (hq : ∀ i : Fin m, blockEmb o ho' i ≠ q) : ∀ i : Fin (m + 1), blockEmb o ho i ≠ q :=
        fun i ↦ Fin.lastCases (fun h ↦ hqm (by rw [← h]; exact Fin.ext (by simp)))
          (fun j h ↦ hq j (by rw [← h]; exact Fin.ext (by simp))) i
      have hgf : glue (blockEmb o ho) (Fin.snoc z false) x = glue (blockEmb o ho') z x := by
        funext q; by_cases hq : ∃ i : Fin m, blockEmb o ho' i = q
        · rcases hq with ⟨i, rfl⟩
          rw [glue_apply_emb, show blockEmb o ho' i = blockEmb o ho i.castSucc from
            Fin.ext (by simp), glue_apply_emb, Fin.snoc_castSucc]
        · push Not at hq; rw [glue_of_not _ _ _ hq]
          by_cases hqm : q = ⟨o + m, by omega⟩
          · subst hqm
            rw [show (⟨o + m, by omega⟩ : Fin W) = blockEmb o ho (Fin.last m) from
              Fin.ext (by simp), glue_apply_emb, Fin.snoc_last]; exact (hx (Fin.last m)).symm
          · exact glue_of_not _ _ _ (hnot_all q hqm hq)
      have hgt : glue (blockEmb o ho) (Fin.snoc z true) x =
          Function.update (glue (blockEmb o ho') z x) ⟨o + m, by omega⟩ true := by
        funext q; by_cases hqm : q = ⟨o + m, by omega⟩
        · subst hqm; rw [Function.update_self]
          exact (congrArg _ (Fin.ext (by simp) : _ = blockEmb o ho (Fin.last m))).trans
            (by rw [glue_apply_emb, Fin.snoc_last])
        · rw [Function.update_of_ne hqm, ← hgf]; by_cases hq : ∃ i : Fin m, blockEmb o ho' i = q
          · rcases hq with ⟨i, rfl⟩
            rw [show blockEmb o ho' i = blockEmb o ho i.castSucc from Fin.ext (by simp),
              glue_apply_emb, glue_apply_emb, Fin.snoc_castSucc, Fin.snoc_castSucc]
          · push Not at hq; rw [glue_of_not _ _ _ (hnot_all q hqm hq),
              glue_of_not _ _ _ (hnot_all q hqm hq)]
      rw [hgf, hgt]
    simp_rw [hstep]
    let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
      { toFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last m)), invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp) }
    rw [Fintype.sum_equiv e _ (fun p ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + 1) •
        ket (glue (blockEmb o ho) (Fin.snoc p.1 p.2) x))
      (fun z' ↦ by congr 3; exact (e.left_inv z').symm), Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ ↦ by simp [add_comm]
/-- Prefix-free binary encoding of a `GateCode`. -/
def encGateCode : GateCode ↪ List Bool := encPair encBool (encPair encUnary (encList encUnary))
theorem encList_append {α : Type} (enc : α ↪ List Bool) (xs ys : List α) :
    encList enc (xs ++ ys) = encList enc xs ++ encList enc ys := by
  induction xs with
  | nil => simp | cons x xs ih => simp [ih, List.append_assoc]
theorem encList_eq_flatMap {α : Type} (enc : α ↪ List Bool) (xs : List α) :
    encList enc xs = xs.flatMap fun x ↦ frameBits (enc x) := by
  induction xs with
  | nil => simp | cons x xs ih => simp [ih]
private theorem range_map_reverse {α : Type*} (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).reverse = (List.range n).map fun i ↦ f (n - 1 - i) := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.length_reverse, List.length_map, List.length_range] at hi₁
  simp [List.getElem_reverse]
theorem poly_frameBits :
    _root_.Computability.ComputableInPolyTime (id : List Bool → List Bool) id frameBits := by
  let hf := polyTime_list_cons (computableInPolyTime_const _ encodeBool true) (polyTime_list_cons
      (polyTime_list_getD (computableInPolyTime_fst _ _) (computableInPolyTime_snd _ _))
      (computableInPolyTime_const _ id []))
  have hbody := (computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool hf
  exact (polyTime_list_append hbody (computableInPolyTime_const _ id [false])).of_eq fun w ↦ by
    have hflat : ∀ u : List Bool, (List.range u.length).flatMap (fun i ↦ [true, u.getD i false]) =
          u.flatMap (fun b ↦ [true, b]) := fun u ↦ by
      induction u with
      | nil => rfl
      | cons a as ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.flatMap_cons]; simpa using congrArg ([true, a] ++ ·) ih
    exact congrArg (· ++ [false]) (hflat w)
theorem poly_frameUnary {α αΓ : Type} {ea : α → List αΓ} [Finite αΓ] {f : α → ℕ}
    (hf : _root_.Computability.ComputableInPolyTime ea unaryUnit f) :
    _root_.Computability.ComputableInPolyTime ea id (fun x ↦ frameBits (encUnary (f x))) :=
  (polyTime_list_replicate hf (computableInPolyTime_const _ encodeBool true)).comp poly_frameBits
theorem poly_frameGate0 {α αΓ : Type} {ea : α → List αΓ} [Finite αΓ] (b : Bool)
    {t : α → ℕ} (ht : _root_.Computability.ComputableInPolyTime ea unaryUnit t) :
    _root_.Computability.ComputableInPolyTime ea id
      (fun x ↦ frameBits (encGateCode (b, t x, []))) :=
  ((polyTime_list_append (computableInPolyTime_const _ id (frameBits (encBool b)))
    (poly_frameUnary ht)).comp poly_frameBits).of_eq fun _ ↦ by
    simp only [Function.comp_apply, encGateCode, encPair_apply, encList_nil, List.append_nil]
theorem poly_frameGate1 {α αΓ : Type} {ea : α → List αΓ} [Finite αΓ] (b : Bool)
    {t c : α → ℕ} (ht : _root_.Computability.ComputableInPolyTime ea unaryUnit t)
    (hc : _root_.Computability.ComputableInPolyTime ea unaryUnit c) :
    _root_.Computability.ComputableInPolyTime ea id
      (fun x ↦ frameBits (encGateCode (b, t x, [c x]))) :=
  ((polyTime_list_append (computableInPolyTime_const _ id (frameBits (encBool b)))
    (polyTime_list_append (poly_frameUnary ht) (poly_frameUnary hc))).comp poly_frameBits).of_eq
    fun _ ↦ by simp only [Function.comp_apply, encGateCode, encPair_apply, encList_cons,
      encList_nil, List.append_nil]
theorem poly_frameGate2 {α αΓ : Type} {ea : α → List αΓ} [Finite αΓ] (b : Bool)
    {t c₁ c₂ : α → ℕ} (ht : _root_.Computability.ComputableInPolyTime ea unaryUnit t)
    (hc₁ : _root_.Computability.ComputableInPolyTime ea unaryUnit c₁)
    (hc₂ : _root_.Computability.ComputableInPolyTime ea unaryUnit c₂) :
    _root_.Computability.ComputableInPolyTime ea id
      (fun x ↦ frameBits (encGateCode (b, t x, [c₁ x, c₂ x]))) :=
  ((polyTime_list_append (computableInPolyTime_const _ id (frameBits (encBool b)))
    (polyTime_list_append (poly_frameUnary ht)
      (poly_frameUnary hc₁ |> fun h1 ↦ polyTime_list_append h1 (poly_frameUnary hc₂)))).comp
    poly_frameBits).of_eq fun _ ↦ by simp only [Function.comp_apply, encGateCode, encPair_apply,
      encList_cons, encList_nil, List.append_nil]
theorem poly_range_map_gates {α αΓ : Type} {ea : α → List αΓ}
    {n : α → ℕ} {g : α → ℕ → GateCode}
    (hn : _root_.Computability.ComputableInPolyTime ea unaryUnit n)
    (hg : _root_.Computability.ComputableInPolyTime (encodeProdList ea unaryUnit) id
      (fun p ↦ frameBits (encGateCode (g p.1 p.2)))) :
    _root_.Computability.ComputableInPolyTime ea id
      (fun x ↦ encList encGateCode ((List.range (n x)).map (g x))) :=
  (hn.build_flatMap_bool hg).of_eq fun x ↦ by rw [encList_eq_flatMap, List.flatMap_map]
end WitnessPurification
open WitnessPurification
/-! ### 1. Initial witness embedding and positive acceptance operator -/
/-- Embedding of the `m` witness qubits `0, …, m - 1` into an `(m + k)`-qubit workspace. -/
def witEmb (m k : ℕ) : Fin m ↪ Fin (m + k) := blockEmb 0 (by omega)
@[simp] theorem witEmb_apply_val (m k : ℕ) (i : Fin m) : (witEmb m k i : ℕ) = i := by simp [witEmb]
/-- All-false basis string on `N` qubits. -/
@[expose] def zeroBasis (N : ℕ) : Fin N → Bool := fun _ ↦ false
@[simp] theorem zeroBasis_apply (N : ℕ) (i : Fin N) : zeroBasis N i = false := rfl
/-- Isometric embedding `|ψ⟩ ↦ |ψ⟩ ⊗ |0^k⟩` of `Qubits m` into `Qubits (m + k)`. -/
noncomputable def initEmb (m k : ℕ) : Qubits m →ₗᵢ[ℂ] Qubits (m + k) :=
  embedState (witEmb m k) (zeroBasis (m + k))
@[simp] theorem initEmb_ket (m k : ℕ) (z : Fin m → Bool) :
    initEmb m k (ket z) = ket (glue (witEmb m k) z (zeroBasis (m + k))) := by
  rw [initEmb, embedState_ket]
/-- Left-inverse projection extracting the `|ψ⟩ ⊗ |0^k⟩` component on `Qubits m`. -/
noncomputable def unembedInit (m k : ℕ) : Qubits (m + k) →ₗ[ℂ] Qubits m where
  toFun φ := WithLp.toLp 2 fun z ↦ φ.ofLp (glue (witEmb m k) z (zeroBasis (m + k)))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
private theorem unembedInit_apply (m k : ℕ) (φ : Qubits (m + k)) (z : Fin m → Bool) :
    (unembedInit m k φ).ofLp z = φ.ofLp (glue (witEmb m k) z (zeroBasis (m + k))) := rfl
@[simp] theorem unembedInit_initEmb (m k : ℕ) (ψ : Qubits m) :
    unembedInit m k (initEmb m k ψ) = ψ := by
  ext z; simp [unembedInit_apply, initEmb, embedState_apply, agreeOff_glue, glue_comp]
theorem initEmb_unembedInit (m k : ℕ) (φ : Qubits (m + k)) : initEmb m k (unembedInit m k φ) =
      projOutcomes (fun y ↦ AgreeOff (witEmb m k) y (zeroBasis (m + k))) φ := by
  ext y; simp only [initEmb, embedState_apply, projOutcomes_apply, unembedInit_apply]
  split_ifs with h <;> [rw [glue_comp_of_agreeOff h]; rfl]
theorem agreeOff_witEmb_iff (m k : ℕ) (y : Fin (m + k) → Bool) :
    AgreeOff (witEmb m k) y (zeroBasis (m + k)) ↔ ∀ i < k, readBit y (m + i) = false := by
  refine ⟨fun h i hi ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [readBit_of_lt y (by omega)]
    exact h ⟨m + i, by omega⟩ fun j hj ↦ by have := congrArg Fin.val hj; simp at this; omega
  · have hge : m ≤ (j : ℕ) := by
      by_contra hlt; exact hj ⟨j, Nat.lt_of_not_ge hlt⟩ (Fin.ext (by simp))
    have := h (j - m) (by omega); rwa [show m + (j - m) = j by omega, readBit_fin] at this
private lemma inner_initEmb_eq (m k : ℕ) (ψ : Qubits m) (φ : Qubits (m + k)) :
    ⟪initEmb m k ψ, φ⟫_ℂ = ⟪ψ, unembedInit m k φ⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]; simp only [initEmb, embedState_apply, unembedInit_apply]
  have hterm (y : Fin (m + k) → Bool) : inner ℂ (if AgreeOff (witEmb m k) y (zeroBasis (m + k))
      then ψ.ofLp (y ∘ witEmb m k) else 0) (φ.ofLp y) =
      if AgreeOff (witEmb m k) y (zeroBasis (m + k))
      then inner ℂ (ψ.ofLp (y ∘ witEmb m k)) (φ.ofLp y) else 0 := by split_ifs <;> simp
  simp_rw [hterm]; rw [sum_agreeOff (witEmb m k) (zeroBasis (m + k))
    (fun y ↦ inner ℂ (ψ.ofLp (y ∘ witEmb m k)) (φ.ofLp y))]; simp only [glue_comp]
private lemma adjoint_initEmb_eq (m k : ℕ) :
    (initEmb m k).toLinearMap.adjoint = unembedInit m k :=
  LinearMap.ext fun φ ↦ ext_inner_left ℂ fun ψ ↦ by
    rw [LinearMap.adjoint_inner_right, LinearIsometry.coe_toLinearMap, inner_initEmb_eq]
private lemma adjoint_projOutcomes_eq {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (projOutcomes (ι := ι) p).adjoint = projOutcomes p :=
  LinearMap.ext fun φ ↦ ext_inner_left ℂ fun ψ ↦ by
    rw [LinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
    exact sum_congr rfl fun y _ ↦ by by_cases hp : p y <;> simp [projOutcomes_apply, hp]
private lemma adjoint_eval_ofCodes_eq {W : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) : (Circuit.eval (Circuit.ofCodes W gs)).toLinearMap.adjoint =
      (Circuit.eval (Circuit.ofCodes W gs.reverse)).toLinearMap :=
  LinearMap.ext fun φ ↦ ext_inner_left ℂ fun ψ ↦ by
    rw [LinearMap.adjoint_inner_right]
    change ⟪(Circuit.eval (Circuit.ofCodes W gs)) ψ, φ⟫_ℂ =
      ⟪ψ, (Circuit.eval (Circuit.ofCodes W gs.reverse)) φ⟫_ℂ
    conv_lhs => rw [← Circuit.eval_ofCodes_of_reverse hgs φ]
    exact (Circuit.eval (Circuit.ofCodes W gs)).inner_map_map ψ _
/-- The **acceptance linear map** `Π_{adv=1} ∘ U_A ∘ ι_0` of `gsA` on `m` witness + `k` ancillas. -/
noncomputable def acceptMapOfCodes (m k : ℕ) (adv : Fin (m + k)) (gsA : List GateCode) :
    Qubits m →ₗ[ℂ] Qubits (m + k) :=
  projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true) ∘ₗ
    (Circuit.eval (Circuit.ofCodes (m + k) gsA)).toLinearMap ∘ₗ (initEmb m k).toLinearMap
/-- The **positive acceptance operator** `Q = B† ∘ B` on `Qubits m`. -/
noncomputable def acceptOpOfCodes (m k : ℕ) (adv : Fin (m + k)) (gsA : List GateCode) :
    Qubits m →ₗ[ℂ] Qubits m :=
  (acceptMapOfCodes m k adv gsA).adjoint ∘ₗ acceptMapOfCodes m k adv gsA
/-- `acceptOpOfCodes` is a positive operator on `Qubits m`. -/
theorem isPositive_acceptOpOfCodes (m k : ℕ) (adv : Fin (m + k)) (gsA : List GateCode) :
    (acceptOpOfCodes m k adv gsA).IsPositive := LinearMap.isPositive_adjoint_comp_self _
/-- Quadratic form `re ⟪ψ, acceptOpOfCodes ψ⟫` equals the probability wire `adv` outputs `true`. -/
theorem re_inner_acceptOpOfCodes (m k : ℕ) (adv : Fin (m + k)) (gsA : List GateCode)
    (ψ : Qubits m) : RCLike.re ⟪ψ, acceptOpOfCodes m k adv gsA ψ⟫_ℂ =
      measureProb (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ))
        (univ.filter fun y ↦ y adv = true) := by
  rw [acceptOpOfCodes, re_inner_adjoint_comp_self_apply]
  change ‖projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
    (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ))‖ ^ 2 = _
  rw [norm_projOutcomes_sq]
private theorem initEmb_acceptOpOfCodes_eq {m k : ℕ} (adv : Fin (m + k)) {gsA : List GateCode}
    (hgs : ∀ g ∈ gsA, WellFormed (m + k) g) (ψ : Qubits m) :
    initEmb m k (acceptOpOfCodes m k adv gsA ψ) =
      projOutcomes (fun y ↦ AgreeOff (witEmb m k) y (zeroBasis (m + k)))
        (Circuit.eval (Circuit.ofCodes (m + k) gsA.reverse) (projOutcomes (fun y ↦ y adv = true)
            (Circuit.eval (Circuit.ofCodes (m + k) gsA) (initEmb m k ψ)))) := by
  have hadj : (acceptMapOfCodes m k adv gsA).adjoint = unembedInit m k ∘ₗ
        (Circuit.eval (Circuit.ofCodes (m + k) gsA.reverse)).toLinearMap ∘ₗ
        projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true) := by
    rw [acceptMapOfCodes, LinearMap.adjoint_comp, LinearMap.adjoint_comp, adjoint_projOutcomes_eq,
      adjoint_eval_ofCodes_eq hgs, adjoint_initEmb_eq, LinearMap.comp_assoc]
  rw [acceptOpOfCodes, LinearMap.comp_apply, hadj, acceptMapOfCodes]
  change initEmb m k (unembedInit m k (Circuit.eval (Circuit.ofCodes (m + k) gsA.reverse)
    (projOutcomes _ (projOutcomes _ _)))) = _
  rw [projOutcomes_projOutcomes]; simp only [and_self, initEmb_unembedInit]; rfl
/-! ### 2. Reversible ancilla-all-zero check -/
/-- Classical gates flipping `m .. m + k - 1` and computing prefix AND into `scratch ..`. -/
def prepAncillaZeroCodes (m k scratch : ℕ) : List GateCode :=
  ((List.range k).map fun i ↦ (false, m + i, [])) ++ ((false, scratch, [m]) ::
      (List.range (k - 1)).map fun i ↦ (false, scratch + i + 1, [scratch + i, m + i + 1]))
/-- Reversible classical circuit XORing `decide (∀ i < k, y (m + i) = false)` into `target`. -/
def ancillaZeroCheckCodes (m k scratch target : ℕ) : List GateCode :=
  prepAncillaZeroCodes m k scratch ++ [(false, target, [scratch + (k - 1)])] ++
    (prepAncillaZeroCodes m k scratch).reverse
private theorem isClassical_prepAncillaZeroCodes {W m k scratch : ℕ} (hk : 0 < k)
    (hm : m + k ≤ scratch) (hscr : scratch + k ≤ W) :
    IsClassical W (prepAncillaZeroCodes m k scratch) := by
  rw [prepAncillaZeroCodes, IsClassical.append]
  refine ⟨fun _ hg ↦ ?_, IsClassical.cons.mpr ⟨⟨rfl, by simp, by simp; omega, by simp; omega⟩,
    fun _ hg ↦ ?_⟩⟩
  · obtain ⟨_, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
    exact ⟨rfl, by simp, by simp, by simp; omega⟩
  · obtain ⟨_, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
    exact ⟨rfl, by simp, by simp [List.nodup_cons]; omega, by simp; omega⟩
/-- `ancillaZeroCheckCodes` consists of well-formed classical gates. -/
theorem isClassical_ancillaZeroCheckCodes {W m k scratch target : ℕ} (hk : 0 < k)
    (hm : m + k ≤ scratch) (hscr : scratch + k ≤ target) (ht : target < W) :
    IsClassical W (ancillaZeroCheckCodes m k scratch target) := by
  have hprep := isClassical_prepAncillaZeroCodes (W := W) hk hm (by omega)
  rw [ancillaZeroCheckCodes, IsClassical.append, IsClassical.append]
  refine ⟨⟨hprep, fun _ hg ↦ ?_⟩, hprep.reverse⟩
  rw [List.mem_singleton] at hg; subst hg; exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
/-- `ancillaZeroCheckCodes` contains zero Hadamard gates. -/
@[simp] theorem hadamardCount_ancillaZeroCheckCodes (m k scratch target : ℕ) :
    hadamardCount (ancillaZeroCheckCodes m k scratch target) = 0 := by
  rw [hadamardCount_eq_countP, List.countP_eq_zero]; intro _ hg
  simp only [ancillaZeroCheckCodes, prepAncillaZeroCodes, List.mem_append, List.mem_reverse,
    List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ((⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩) | rfl) | (⟨_, _, rfl⟩ | rfl | ⟨_, _, rfl⟩) <;>
    simp
/-- `ancillaZeroCheckCodes` is computable in polynomial time from unary wire indices. -/
theorem computableInPolyTime_ancillaZeroCheckCodes {γ : Type} {enc : γ ↪ List Bool}
    {m k scratch target : γ → ℕ}
    (hm : MultiTapePolyTime m enc encUnary) (hk : MultiTapePolyTime k enc encUnary)
    (hscr : MultiTapePolyTime scratch enc encUnary) (ht : MultiTapePolyTime target enc encUnary) :
    MultiTapePolyTime (fun c ↦ ancillaZeroCheckCodes (m c) (k c) (scratch c) (target c))
      enc (encList encGateCode) := by
  have hm' := hm.comp (HasCslibEncoding.of_cslib (ea := unaryUnit))
  have hk' := hk.comp (HasCslibEncoding.of_cslib (ea := unaryUnit))
  have hscr' := hscr.comp (HasCslibEncoding.of_cslib (ea := unaryUnit))
  have ht' := ht.comp (HasCslibEncoding.of_cslib (ea := unaryUnit))
  have hk1 := polyTime_sub hk' (computableInPolyTime_const _ unaryUnit 1)
  have hf := computableInPolyTime_fst enc unaryUnit
  have hs := computableInPolyTime_snd enc unaryUnit
  have h1 := poly_range_map_gates (g := fun c i ↦ (false, m c + i, [])) hk'
    (poly_frameGate0 false (polyTime_add (hf.comp hm') hs))
  have h2 := poly_frameGate1 false hscr' hm'
  have h3 := poly_range_map_gates
    (g := fun c i ↦ (false, scratch c + i + 1, [scratch c + i, m c + i + 1])) hk1
    (poly_frameGate2 false
      (polyTime_add (polyTime_add (hf.comp hscr') hs) (computableInPolyTime_const _ unaryUnit 1))
      (polyTime_add (hf.comp hscr') hs)
      (polyTime_add (polyTime_add (hf.comp hm') hs) (computableInPolyTime_const _ unaryUnit 1)))
  have hmid := poly_frameGate1 false ht' (polyTime_add hscr' hk1)
  have hridx := polyTime_sub (polyTime_sub (hf.comp hk1)
    (computableInPolyTime_const _ unaryUnit 1)) hs
  have h3rev := poly_range_map_gates (g := fun c i ↦
      let j := k c - 1 - 1 - i; (false, scratch c + j + 1, [scratch c + j, m c + j + 1])) hk1
    (poly_frameGate2 false
      (polyTime_add (polyTime_add (hf.comp hscr') hridx) (computableInPolyTime_const _ unaryUnit 1))
      (polyTime_add (hf.comp hscr') hridx)
      (polyTime_add (polyTime_add (hf.comp hm') hridx) (computableInPolyTime_const _ unaryUnit 1)))
  have h1rev := poly_range_map_gates (g := fun c i ↦ (false, m c + (k c - 1 - i), [])) hk'
    (poly_frameGate0 false (polyTime_add (hf.comp hm')
      (polyTime_sub (polyTime_sub (hf.comp hk') (computableInPolyTime_const _ unaryUnit 1)) hs)))
  refine computableInPolyTime_of_encode_eq (polyTime_list_append
    (polyTime_list_append (polyTime_list_append h1 (polyTime_list_append h2 h3)) hmid)
    (polyTime_list_append h3rev (polyTime_list_append h2 h1rev))) fun _ ↦ ?_
  simp only [id_eq, Function.comp_apply, ancillaZeroCheckCodes, prepAncillaZeroCodes,
    List.reverse_append, List.reverse_cons, range_map_reverse, encList_append, encList_cons,
    encList_nil, List.append_nil, List.append_assoc]
private lemma readBit_prepAncillaZeroCodes_last {W m k scratch : ℕ} (hk : 0 < k)
    (hm : m + k ≤ scratch) (hscr : scratch + k ≤ W) (X : Fin W → Bool)
    (hX_scr : ∀ i < k, readBit X (scratch + i) = false) :
    readBit (classicalRun (prepAncillaZeroCodes m k scratch) X) (scratch + (k - 1)) =
      decide (∀ i < k, readBit X (m + i) = false) := by
  let flips : List GateCode := (List.range k).map fun i ↦ (false, m + i, [])
  let Y₀ := classicalRun flips X
  have hY₀_anc (i : ℕ) (hi : i < k) : readBit Y₀ (m + i) = !readBit X (m + i) := by
    have hlt : ∀ g ∈ flips, GateCode.target g < W := fun _ hg ↦ by
      obtain ⟨_, hj, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hj; simp; omega
    have hnd : (flips.map GateCode.target).Nodup := by
      rw [List.map_map]; exact List.nodup_range.map fun _ _ h ↦ by simp at h; omega
    have hread : ∀ g ∈ flips, ∀ g' ∈ flips, GateCode.target g ∉ GateCode.controls g' :=
      fun _ _ _ hg' ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg'; simp
    simpa using readBit_classicalRun_of_mem hlt hnd hread X
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have hY₀_scr (i : ℕ) (hi : i < k) : readBit Y₀ (scratch + i) = false := by
    rw [readBit_classicalRun_of_forall_ne (fun _ hg ↦ by
      obtain ⟨_, hj, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hj; simp; omega),
      hX_scr i hi]
  let Y₁ := classicalStep (false, scratch, [m]) Y₀
  have hY₁_zero : readBit Y₁ scratch = decide (∀ i < (1 : ℕ), readBit X (m + i) = false) := by
    rw [readBit_classicalStep]
    simp only [target_mk, show scratch < W by omega, and_self, decide_true, controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, Bool.true_and,
      show readBit Y₀ scratch = false by simpa using hY₀_scr 0 hk, Bool.false_xor,
      show readBit Y₀ m = !readBit X m by simpa using hY₀_anc 0 hk]
    cases h0 : readBit X m <;> simp [h0]
  have hY₁_anc (i : ℕ) (hi : i < k) : readBit Y₁ (m + i) = !readBit X (m + i) := by
    rw [readBit_classicalStep]; simp [show m + i ≠ scratch by omega, hY₀_anc i hi]
  have hY₁_scr (i : ℕ) (hi0 : 0 < i) (hi : i < k) : readBit Y₁ (scratch + i) = false := by
    rw [readBit_classicalStep]; simp [show i ≠ 0 by omega, hY₀_scr i hi]
  suffices hchain : ∀ s ≤ k - 1,
      let Z := classicalRun ((List.range s).map fun i ↦
        ((false, scratch + i + 1, [scratch + i, m + i + 1]) : GateCode)) Y₁
      readBit Z (scratch + s) = decide (∀ i < s + 1, readBit X (m + i) = false) ∧
      (∀ i < k, readBit Z (m + i) = !readBit X (m + i)) ∧
      (∀ i, s < i → i < k → readBit Z (scratch + i) = false) by
    obtain ⟨hlast, -, -⟩ := hchain (k - 1) le_rfl
    rw [prepAncillaZeroCodes, classicalRun_append, classicalRun_cons]
    simpa [show k - 1 + 1 = k by omega, flips, Y₀, Y₁] using hlast
  intro s hs
  induction s with
  | zero =>
    exact ⟨by simpa [classicalRun_nil] using hY₁_zero, hY₁_anc, fun i hi0 hi ↦ hY₁_scr i hi0 hi⟩
  | succ s ih =>
    obtain ⟨ih_val, ih_anc, ih_scr⟩ := ih (by omega)
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, classicalRun_append,
      classicalRun_cons, classicalRun_nil]
    set Z := classicalRun ((List.range s).map fun i ↦
      ((false, scratch + i + 1, [scratch + i, m + i + 1]) : GateCode)) Y₁
    refine ⟨?_, fun i hi ↦ ?_, fun i his hi ↦ ?_⟩
    · rw [readBit_classicalStep]
      have hsame : scratch + (s + 1) = scratch + s + 1 := by omega
      simp only [target_mk, show scratch + s + 1 < W by omega, and_true, hsame, decide_true,
        controls_mk, List.all_cons, List.all_nil, Bool.and_true]
      rw [show readBit Z (scratch + s + 1) = false from by
          rw [← hsame]; exact ih_scr (s + 1) (by omega) (by omega),
        Bool.false_xor, ih_val,
        show m + s + 1 = m + (s + 1) by omega, ih_anc (s + 1) (by omega)]
      by_cases hall : ∀ i < s + 1, readBit X (m + i) = false
      · rw [decide_eq_true hall, Bool.true_and]
        cases hnext : readBit X (m + (s + 1))
        · exact (decide_eq_true fun i hi ↦ (eq_or_lt_of_le (Nat.lt_succ_iff.mp hi)).elim
            (fun h ↦ h ▸ hnext) (hall i)).symm
        · exact (decide_eq_false fun h ↦ by have := h (s + 1) (by omega); simp [hnext] at this).symm
      · rw [decide_eq_false hall, Bool.false_and]
        exact (decide_eq_false fun h ↦ hall fun i hi ↦ h i (by omega)).symm
    · rw [readBit_classicalStep]; simp [show m + i ≠ scratch + s + 1 by omega, ih_anc i hi]
    · rw [readBit_classicalStep]
      simp [show scratch + i ≠ scratch + s + 1 by omega, ih_scr i (by omega) hi]
/-- **Exact reversible semantics of `ancillaZeroCheckCodes`**: when the `k` scratch wires and
`target` start at `false`, `ancillaZeroCheckCodes` sets `target` to
`decide (∀ i < k, readBit X (m + i) = false)` and restores every other wire to `X`. -/
theorem classicalRun_ancillaZeroCheckCodes {W m k scratch target : ℕ} (hk : 0 < k)
    (hm : m + k ≤ scratch) (hscr : scratch + k ≤ target) (ht : target < W)
    (X : Fin W → Bool) (hX_scr : ∀ i < k, readBit X (scratch + i) = false)
    (hX_t : readBit X target = false) :
    classicalRun (ancillaZeroCheckCodes m k scratch target) X =
      Function.update X ⟨target, ht⟩ (decide (∀ i < k, readBit X (m + i) = false)) := by
  let prep := prepAncillaZeroCodes m k scratch
  have hprep_cl := isClassical_prepAncillaZeroCodes (W := W) hk hm (by omega)
  have hprep_not_t : ∀ g ∈ prep, target ∉ g.2.1 :: g.2.2 := fun g hg ↦ by
    simp only [prep, prepAncillaZeroCodes, List.mem_append, List.mem_map, List.mem_range,
      List.mem_cons] at hg
    rcases hg with ⟨i, hi, rfl⟩ | rfl | ⟨i, hi, rfl⟩ <;> simp <;> omega
  let Y := classicalRun prep X
  have hY_last : readBit Y (scratch + (k - 1)) = decide (∀ i < k, readBit X (m + i) = false) :=
    readBit_prepAncillaZeroCodes_last hk hm (by omega) X hX_scr
  have hY_t : readBit Y target = false := by
    rw [readBit_classicalRun_of_forall_ne (fun g hg h ↦
        hprep_not_t g hg (by rw [← h]; exact List.mem_cons_self)), hX_t]
  let singleT : Fin 1 ↪ Fin W := ⟨![⟨target, ht⟩], fun i j _ ↦ Subsingleton.elim i j⟩
  let b := decide (∀ i < k, readBit X (m + i) = false)
  have hmid : classicalStep (false, target, [scratch + (k - 1)]) Y =
      glue singleT (fun _ ↦ b) Y := by
    funext q; by_cases hq : q = ⟨target, ht⟩
    · subst hq
      have h1 := readBit_classicalStep (m := W) (false, target, [scratch + (k - 1)]) Y target
      rw [readBit_of_lt _ ht] at h1
      simp only [target_mk, ht, and_self, decide_true, controls_mk, List.all_cons, List.all_nil,
        Bool.and_true, hY_t, hY_last, Bool.false_xor] at h1
      exact h1.trans (glue_apply_emb singleT (fun _ ↦ b) Y 0).symm
    · exact (by simp [classicalStep, ht, Function.update_of_ne hq] :
          classicalStep (false, target, [scratch + (k - 1)]) Y q = Y q).trans
        (glue_of_not singleT (fun _ ↦ b) Y fun i hi ↦
          hq (by rw [Subsingleton.elim i 0] at hi; exact hi.symm)).symm
  rw [ancillaZeroCheckCodes, classicalRun_append, classicalRun_append, classicalRun_cons,
    classicalRun_nil]
  change classicalRun prep.reverse (classicalStep (false, target, [scratch + (k - 1)]) Y) = _
  rw [hmid, classicalRun_glue singleT
      (fun g hg i h ↦ hprep_not_t g (List.mem_reverse.mp hg) (by
        rw [Subsingleton.elim i 0] at h; dsimp [singleT, GateCode.target] at h
        rw [← h]; exact List.mem_cons_self))
      (fun g hg i hmem ↦ hprep_not_t g (List.mem_reverse.mp hg)
        (by rw [Subsingleton.elim i 0] at hmem; exact List.mem_cons_of_mem _ hmem)),
    classicalRun_reverse_classicalRun hprep_cl X]
  funext q; by_cases hq : q = ⟨target, ht⟩
  · subst hq; rw [Function.update_self]; exact glue_apply_emb singleT (fun _ ↦ b) X 0
  · exact (glue_of_not singleT (fun _ ↦ b) X fun i hi ↦
      hq (by rw [Subsingleton.elim i 0] at hi; exact hi.symm)).trans
      (Function.update_of_ne hq ..).symm
/-! ### 3. Coherent workspace steps and Jordan 2D subspace identities -/
/-- Coherent workspace helper `eval_cnot_from_workspace` for in-place round evolution. -/
theorem eval_cnot_from_workspace {W wA : ℕ} (hwA : wA ≤ W) (adv : Fin wA)
    {r : ℕ} (hr_ge : wA ≤ r) (hr_lt : r < W)
    (aux : Fin W → Bool) (haux_r : aux ⟨r, hr_lt⟩ = false) (φ : Qubits wA) :
    Circuit.eval (Circuit.ofCodes W [(false, r, [adv.val])])
        (embedState (blockEmb 0 (by omega)) aux φ) =
      embedState (blockEmb 0 (by omega)) (Function.update aux ⟨r, hr_lt⟩ true)
          (projOutcomes (fun y : Fin wA → Bool ↦ y adv = true) φ) +
        embedState (blockEmb 0 (by omega)) aux
          (projOutcomes (fun y : Fin wA → Bool ↦ ¬ (y adv = true)) φ) := by
  have hwA0 : 0 + wA ≤ W := by omega
  have hcl : IsClassical W [(false, r, [adv.val])] := by
    simp only [IsClassical, List.mem_singleton, forall_eq, true_and]
    exact ⟨by simp, by simp; omega, by simp; omega⟩
  have hadv (z : Fin wA → Bool) : readBit (glue (blockEmb 0 hwA0) z aux) adv.val = z adv := by
    rw [readBit_of_lt _ (adv.isLt.trans_le hwA),
      show (⟨adv.val, adv.isLt.trans_le hwA⟩ : Fin W) = blockEmb 0 hwA0 adv from Fin.ext (by simp),
      glue_apply_emb]
  conv_lhs => rw [← projOutcomes_add_projOutcomes_not (fun y : Fin wA → Bool ↦ y adv = true) φ]
  rw [map_add, map_add]; congr 1
  · rw [embedState_eq_sum, embedState_eq_sum, map_sum]; refine sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, Circuit.eval_ofCodes_ket hcl]
    by_cases hz : z adv = true
    · congr 2; refine funext_readBit fun c ↦ ?_
      rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
      simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, hadv z, hz]
      by_cases hcr : c = r
      · subst hcr; rw [readBit_glue_of_forall_ne _ _ _ (fun _ hi ↦ by simp at hi; omega),
          readBit_glue_of_forall_ne _ _ _ (fun _ hi ↦ by simp at hi; omega),
          readBit_of_lt _ hr_lt, readBit_of_lt _ hr_lt, haux_r, Function.update_self]; simp [hr_lt]
      · simp only [hcr, false_and, decide_false, Bool.xor_false]
        by_cases hcw : c < wA
        · rw [readBit_of_lt _ (hcw.trans_le hwA), readBit_of_lt _ (hcw.trans_le hwA),
            show (⟨c, hcw.trans_le hwA⟩ : Fin W) = blockEmb 0 hwA0 ⟨c, hcw⟩ from Fin.ext (by simp),
            glue_apply_emb, glue_apply_emb]
        · rw [readBit_glue_of_forall_ne _ _ _ (fun _ hi ↦ by simp at hi; omega),
            readBit_glue_of_forall_ne _ _ _ (fun _ hi ↦ by simp at hi; omega)]
          by_cases hcW : c < W
          · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW,
              Function.update_of_ne (fun h ↦ hcr (congrArg Fin.val h))]
          · rw [readBit_of_le _ (not_lt.mp hcW), readBit_of_le _ (not_lt.mp hcW)]
    · simp [projOutcomes_apply, hz]
  · rw [embedState_eq_sum, map_sum]; refine sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, Circuit.eval_ofCodes_ket hcl]; by_cases hz : z adv = true
    · simp [projOutcomes_apply, hz]
    · congr 2; refine funext_readBit fun c ↦ ?_
      rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
      simp [hadv z, Bool.eq_false_iff.mpr hz]
/-- Coherent workspace helper `eval_ancillaZeroCheck_embedState` for in-place round evolution. -/
theorem eval_ancillaZeroCheck_embedState {W m k scratch r : ℕ} (hk : 0 < k)
    (hm : m + k ≤ scratch) (hscr : scratch + k ≤ r) (hr : r < W)
    (aux : Fin W → Bool) (haux_scr : ∀ i (hi : i < k), aux ⟨scratch + i, by omega⟩ = false)
    (haux_r : aux ⟨r, hr⟩ = false) (φ : Qubits (m + k)) :
    Circuit.eval (Circuit.ofCodes W (ancillaZeroCheckCodes m k scratch r))
        (embedState (blockEmb 0 (by omega)) aux φ) =
      embedState (blockEmb 0 (by omega)) (Function.update aux ⟨r, hr⟩ true)
          (projOutcomes (fun y ↦ AgreeOff (witEmb m k) y (zeroBasis (m + k))) φ) +
        embedState (blockEmb 0 (by omega)) aux
          (projOutcomes (fun y ↦ ¬ AgreeOff (witEmb m k) y (zeroBasis (m + k))) φ) := by
  have hwA : 0 + (m + k) ≤ W := by omega
  have hcl := isClassical_ancillaZeroCheckCodes hk hm hscr hr
  conv_lhs =>
    rw [← projOutcomes_add_projOutcomes_not
      (fun y : Fin (m + k) → Bool ↦ AgreeOff (witEmb m k) y (zeroBasis (m + k))) φ]
  rw [map_add, map_add]
  have hstep_ket (z : Fin (m + k) → Bool) :
      classicalRun (ancillaZeroCheckCodes m k scratch r) (glue (blockEmb 0 hwA) z aux) =
        Function.update (glue (blockEmb 0 hwA) z aux) ⟨r, hr⟩
          (decide (AgreeOff (witEmb m k) z (zeroBasis (m + k)))) := by
    rw [classicalRun_ancillaZeroCheckCodes hk hm hscr hr _
      (fun i hi ↦ by rw [readBit_glue_of_forall_ne _ _ _ (fun _ hj ↦ by simp at hj; omega),
        readBit_of_lt _ (by omega), haux_scr i hi])
      (by rw [readBit_glue_of_forall_ne _ _ _ (fun _ hj ↦ by simp at hj; omega),
        readBit_of_lt _ hr, haux_r])]
    congr 1; refine decide_eq_decide.mpr ?_; rw [agreeOff_witEmb_iff]
    exact forall₂_congr fun i hi ↦ by
      rw [readBit_of_lt _ (by omega), readBit_of_lt _ (by omega),
        show (⟨m + i, by omega⟩ : Fin W) = blockEmb 0 hwA ⟨m + i, by omega⟩ from Fin.ext (by simp),
        glue_apply_emb]
  have hupd_glue (z : Fin (m + k) → Bool) (b : Bool) :
      Function.update (glue (blockEmb 0 hwA) z aux) ⟨r, hr⟩ b =
        glue (blockEmb 0 hwA) z (Function.update aux ⟨r, hr⟩ b) := by
    funext q; by_cases hq : q = ⟨r, hr⟩
    · subst hq; rw [Function.update_self, glue_of_not _ _ _
        (fun _ hj ↦ by have := congrArg Fin.val hj; simp at this; omega), Function.update_self]
    · rw [Function.update_of_ne hq]
      by_cases hqw : q.val < m + k
      · rw [show q = blockEmb 0 hwA ⟨q.val, hqw⟩ from Fin.ext (by simp),
          glue_apply_emb, glue_apply_emb]
      · rw [glue_of_not _ _ _ (fun _ hj ↦ by have := congrArg Fin.val hj; simp at this; omega),
          glue_of_not _ _ _ (fun _ hj ↦ by have := congrArg Fin.val hj; simp at this; omega),
          Function.update_of_ne hq]
  congr 1
  · rw [embedState_eq_sum, embedState_eq_sum, map_sum]; refine sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, Circuit.eval_ofCodes_ket hcl, hstep_ket]
    by_cases hz : AgreeOff (witEmb m k) z (zeroBasis (m + k)) <;>
      simp [projOutcomes_apply, hz, hupd_glue]
  · rw [embedState_eq_sum, map_sum]; refine sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, Circuit.eval_ofCodes_ket hcl, hstep_ket]
    by_cases hz : AgreeOff (witEmb m k) z (zeroBasis (m + k))
    · simp [projOutcomes_apply, hz]
    · simp only [projOutcomes_apply, hz, not_false_eq_true, ↓reduceIte, decide_false, hupd_glue,
        show Function.update aux ⟨r, hr⟩ false = aux from
          funext fun q ↦ by by_cases hq : q = ⟨r, hr⟩ <;> simp [hq, haux_r]]
/-- Coherent workspace helper `eval_workspace_ofCodes_shift` for shifted sub-register circuits. -/
theorem eval_workspace_ofCodes_shift {W o wA : ℕ} (ho : o + wA ≤ W) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed wA g) (aux : Fin W → Bool) (φ : Qubits wA) :
    Circuit.eval (Circuit.ofCodes W (gs.map (GateCode.shift o)))
        (embedState (blockEmb o ho) aux φ) =
      embedState (blockEmb o ho) aux (Circuit.eval (Circuit.ofCodes wA gs) φ) := by
  induction gs generalizing φ with
  | nil => rfl
  | cons g gs ih =>
    have hwfA := hgs g List.mem_cons_self; rcases g with ⟨_ | _, t, cs⟩
    · have hwfW : WellFormed W (false, t + o, cs.map (· + o)) :=
        ⟨by simpa using hwfA.1,
         by simpa [List.map_cons] using hwfA.2.1.map (f := (· + o)) fun _ _ ↦ Nat.add_right_cancel,
         fun w hw ↦ by
           rcases List.mem_cons.mp hw with rfl | hw
           · have := hwfA.2.2 t List.mem_cons_self; omega
           · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
             have := hwfA.2.2 c (List.mem_cons_of_mem _ hc); omega⟩
      have hcW : Circuit.ofCodes W (((false, t, cs) :: gs).map (GateCode.shift o)) =
          PlacedGate.involutivePerm (classicalStep (false, t + o, cs.map (· + o)))
            (classicalStep_involutive (List.nodup_cons.mp hwfW.2.1).1) ::
          Circuit.ofCodes W (gs.map (GateCode.shift o)) := by
        simp [Circuit.ofCodes, GateCode.shift, toPlacedGate?, hwfW]
      have hcA : Circuit.ofCodes wA ((false, t, cs) :: gs) =
          PlacedGate.involutivePerm (classicalStep (false, t, cs))
            (classicalStep_involutive (List.nodup_cons.mp hwfA.2.1).1) ::
          Circuit.ofCodes wA gs := by simp [Circuit.ofCodes, toPlacedGate?, hwfA]
      rw [hcW, hcA]
      change Circuit.eval (Circuit.ofCodes W (gs.map (GateCode.shift o)))
          ((PlacedGate.involutivePerm _ _).eval _) =
        embedState (blockEmb o ho) aux (Circuit.eval (Circuit.ofCodes wA gs)
          ((PlacedGate.involutivePerm _ _).eval φ))
      rw [← ih fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')]; congr 1; ext y
      change (embedState (blockEmb o ho) aux φ).ofLp
          (classicalStep (false, t + o, cs.map (· + o)) y) = _
      rw [embedState_apply, embedState_apply]; have htA : t < wA := hwfA.2.2 t List.mem_cons_self
      have hag : AgreeOff (blockEmb o ho) (classicalStep (false, t + o, cs.map (· + o)) y) aux ↔
          AgreeOff (blockEmb o ho) y aux := by
        constructor <;> intro ha j hj <;>
        · have hjne : j.val ≠ t + o := fun h ↦ hj ⟨t, htA⟩ (Fin.ext (by simp; omega))
          have hstep : classicalStep (false, t + o, cs.map (· + o)) y j = y j := by
            rw [← readBit_fin (classicalStep _ y) j, readBit_classicalStep, readBit_fin]
            simp [hjne]
          simpa [hstep] using ha j hj
      by_cases ha : AgreeOff (blockEmb o ho) y aux
      · simp only [hag.mpr ha, ha, ↓reduceIte, PlacedGate.involutivePerm_eval_apply]
        refine congrArg φ.ofLp (funext_readBit fun c ↦ ?_); by_cases hcw : c < wA
        · rw [readBit_of_lt _ hcw, Function.comp_apply,
            ← readBit_fin (classicalStep _ y) (blockEmb o ho ⟨c, hcw⟩),
            readBit_classicalStep, readBit_classicalStep, blockEmb_apply_val]
          have hall : (cs.map (· + o)).all (readBit y) = cs.all (readBit (y ∘ blockEmb o ho)) := by
            rw [List.all_map, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
            exact forall₂_congr fun w hw ↦ by
              have hww := hwfA.2.2 w (List.mem_cons_of_mem _ hw)
              simp only [Function.comp_apply, readBit_of_lt _ (by omega : w + o < W),
                readBit_of_lt _ hww]
              rw [show (⟨w + o, by omega⟩ : Fin W) = blockEmb o ho ⟨w, hww⟩ from
                Fin.ext (by simp only [blockEmb_apply_val]; omega)]
          rw [readBit_of_lt _ (by omega : o + c < W), readBit_of_lt _ hcw]
          simp only [target_mk, controls_mk, hall, hcw, show o + c < W by omega, and_true,
            Function.comp_apply, show (o + c = t + o) ↔ (c = t) by omega]
          rw [show blockEmb o ho ⟨c, hcw⟩ = ⟨o + c, by omega⟩ from Fin.ext (by simp)]
        · rw [readBit_of_le _ (not_lt.mp hcw), readBit_of_le _ (not_lt.mp hcw)]
      · simp [mt hag.mp ha, ha]
    · rcases hwfA with ⟨rfl, _, hlt⟩
      have htA : t < wA := hlt t List.mem_cons_self; have htW : t + o < W := by omega
      have hcW : Circuit.ofCodes W (((true, t, []) :: gs).map (GateCode.shift o)) =
          PlacedGate.hadamard ⟨t + o, htW⟩ :: Circuit.ofCodes W (gs.map (GateCode.shift o)) := by
        simp [Circuit.ofCodes, GateCode.shift, toPlacedGate?, htW]
      have hcA : Circuit.ofCodes wA ((true, t, []) :: gs) =
          PlacedGate.hadamard ⟨t, htA⟩ :: Circuit.ofCodes wA gs := by
        simp [Circuit.ofCodes, toPlacedGate?, htA]
      rw [hcW, hcA]
      change Circuit.eval (Circuit.ofCodes W (gs.map (GateCode.shift o)))
          ((PlacedGate.hadamard _).eval _) =
        embedState (blockEmb o ho) aux (Circuit.eval (Circuit.ofCodes wA gs)
          ((PlacedGate.hadamard _).eval φ))
      rw [← ih fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')]; congr 1; ext y
      rw [PlacedGate.hadamard_eval_apply, embedState_apply, embedState_apply, embedState_apply]
      have hag (b : Bool) : AgreeOff (blockEmb o ho) (Function.update y ⟨t + o, htW⟩ b) aux ↔
          AgreeOff (blockEmb o ho) y aux := by
        constructor <;> intro ha j hj <;>
        · have hjne : j ≠ ⟨t + o, htW⟩ := fun h ↦ hj ⟨t, htA⟩ (Fin.ext (by simp [h]; omega))
          simpa [Function.update_of_ne hjne] using ha j hj
      by_cases ha : AgreeOff (blockEmb o ho) y aux
      · simp only [(hag false).mpr ha, (hag true).mpr ha, ha, ↓reduceIte,
          PlacedGate.hadamard_eval_apply]
        have hcomp (b : Bool) : Function.update y ⟨t + o, htW⟩ b ∘ blockEmb o ho =
            Function.update (y ∘ blockEmb o ho) ⟨t, htA⟩ b := by
          funext i; by_cases hi : i = ⟨t, htA⟩
          · subst hi
            simp [show blockEmb o ho ⟨t, htA⟩ = ⟨t + o, htW⟩ from Fin.ext (by simp; omega)]
          · have hne : blockEmb o ho i ≠ ⟨t + o, htW⟩ := fun h ↦ hi (Fin.ext (by
              have := congrArg Fin.val h; simp only [blockEmb_apply_val] at this
              dsimp at this ⊢; omega))
            simp [Function.update_of_ne hi, Function.update_of_ne hne]
        have hyt : (y ∘ blockEmb o ho) ⟨t, htA⟩ = y ⟨t + o, htW⟩ :=
          congrArg y (Fin.ext (by simp only [blockEmb_apply_val]; omega))
        rw [hcomp false, hcomp true, hyt]
      · simp [mt (hag false).mp ha, mt (hag true).mp ha, ha]
/-- Coherent workspace helper `eval_workspace_ofCodes` for in-place round evolution. -/
theorem eval_workspace_ofCodes {W wA : ℕ} (hwA : wA ≤ W) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed wA g) (aux : Fin W → Bool) (φ : Qubits wA) :
    Circuit.eval (Circuit.ofCodes W gs) (embedState (blockEmb 0 (by omega)) aux φ) =
      embedState (blockEmb 0 (by omega)) aux (Circuit.eval (Circuit.ofCodes wA gs) φ) := by
  have h0 : gs.map (GateCode.shift 0) = gs := List.map_id'' (fun g ↦ by simp [GateCode.shift]) gs
  simpa [h0] using eval_workspace_ofCodes_shift (o := 0) (by omega) hgs aux φ
/-- Coherent workspace helper `jordan_round_identities` for in-place round evolution. -/
theorem jordan_round_identities {m k : ℕ} (adv : Fin (m + k)) {gsA : List GateCode}
    (hgsA : ∀ g ∈ gsA, WellFormed (m + k) g)
    {ψ : Qubits m} (hψ : ‖ψ‖ = 1) {p : ℝ}
    (heig : acceptOpOfCodes m k adv gsA ψ = (p : ℂ) • ψ) :
    let U := Circuit.eval (Circuit.ofCodes (m + k) gsA)
    let Urev := Circuit.eval (Circuit.ofCodes (m + k) gsA.reverse)
    let P₁ := projOutcomes (fun y : Fin (m + k) → Bool ↦ y adv = true)
    let P₀ := projOutcomes (fun y : Fin (m + k) → Bool ↦ ¬ (y adv = true))
    let Pinit := projOutcomes (fun y ↦ AgreeOff (witEmb m k) y (zeroBasis (m + k)))
    let Pnon := projOutcomes (fun y ↦ ¬ AgreeOff (witEmb m k) y (zeroBasis (m + k)))
    let v₁ := initEmb m k ψ
    let w₀ := Pnon (Urev (P₁ (U v₁)))
    0 ≤ p ∧ p ≤ 1 ∧ ‖v₁‖ ^ 2 = 1 ∧ ‖P₁ (U v₁)‖ ^ 2 = p ∧ ‖w₀‖ ^ 2 = p * (1 - p) ∧
    Pinit (Urev (P₁ (U v₁))) = (p : ℂ) • v₁ ∧
    Pnon (Urev (P₁ (U v₁))) = w₀ ∧
    Pinit (Urev (P₀ (U v₁))) = ((1 - p : ℝ) : ℂ) • v₁ ∧
    Pnon (Urev (P₀ (U v₁))) = (-1 : ℂ) • w₀ ∧
    Pinit (Urev (P₁ (U w₀))) = ((p * (1 - p) : ℝ) : ℂ) • v₁ ∧
    Pnon (Urev (P₁ (U w₀))) = ((1 - p : ℝ) : ℂ) • w₀ ∧
    Pinit (Urev (P₀ (U w₀))) = (-(p * (1 - p) : ℝ) : ℂ) • v₁ ∧
    Pnon (Urev (P₀ (U w₀))) = (p : ℂ) • w₀ := by
  intro U Urev P₁ P₀ Pinit Pnon v₁ w₀
  have hv₁_norm : ‖v₁‖ = 1 := by rw [(initEmb m k).norm_map, hψ]
  have hp_eq : p = measureProb (U v₁) (univ.filter fun y ↦ y adv = true) := by
    have hre := re_inner_acceptOpOfCodes m k adv gsA ψ
    rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ] at hre; simpa [U, v₁] using hre
  have hp0 : 0 ≤ p := hp_eq ▸ measureProb_nonneg _ _
  have hp1 : p ≤ 1 := hp_eq ▸ (measureProb_le_measureProb_univ _ _).trans_eq
    (by rw [measureProb_univ, U.norm_map, hv₁_norm, one_pow])
  have hnorm_P₁ : ‖P₁ (U v₁)‖ ^ 2 = p := by rw [norm_projOutcomes_sq, hp_eq]
  have h1 : Pinit (Urev (P₁ (U v₁))) = (p : ℂ) • v₁ := by
    have h := initEmb_acceptOpOfCodes_eq adv hgsA ψ; rw [heig, map_smul] at h; exact h.symm
  have hsplit_init (φ : Qubits (m + k)) : Pinit φ + Pnon φ = φ :=
    projOutcomes_add_projOutcomes_not _ φ
  have hsum_v₁ : Urev (P₁ (U v₁)) = (p : ℂ) • v₁ + w₀ := by rw [← h1]; exact (hsplit_init _).symm
  have hnorm_w₀ : ‖w₀‖ ^ 2 = p * (1 - p) := by
    have hnorm_tot : ‖Urev (P₁ (U v₁))‖ ^ 2 = p := by rw [Urev.norm_map, hnorm_P₁]
    have horth : ⟪(p : ℂ) • v₁, w₀⟫_ℂ = 0 := by
      rw [← h1, PiLp.inner_apply]; exact sum_eq_zero fun y _ ↦ by
        by_cases hy : AgreeOff (witEmb m k) y (zeroBasis (m + k)) <;>
          simp [w₀, Pinit, Pnon, projOutcomes_apply, hy]
    rw [hsum_v₁, norm_add_sq (𝕜 := ℂ), horth] at hnorm_tot
    simp only [RCLike.zero_re, mul_zero, add_zero, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hp0, hv₁_norm, mul_one] at hnorm_tot; linarith
  have hv₁_init : Pinit v₁ = v₁ := by
    ext y; simp only [Pinit, projOutcomes_apply, v₁, initEmb, embedState_apply]; split_ifs <;> rfl
  have hv₁_non : Pnon v₁ = 0 :=
    add_left_cancel ((hv₁_init ▸ hsplit_init v₁).trans (add_zero v₁).symm)
  have hUrev_sum : Urev (P₁ (U v₁)) + Urev (P₀ (U v₁)) = v₁ := by
    rw [← map_add, projOutcomes_add_projOutcomes_not]; exact Circuit.eval_ofCodes_reverse hgsA v₁
  have hsum_P₀ : Urev (P₀ (U v₁)) = ((1 - p : ℝ) : ℂ) • v₁ + (-1 : ℂ) • w₀ := by
    rw [show Urev (P₀ (U v₁)) = v₁ - ((p : ℂ) • v₁ + w₀) from
      eq_sub_of_add_eq' (hsum_v₁ ▸ hUrev_sum)]
    ext y; simp only [WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  have h3 : Pinit (Urev (P₀ (U v₁))) = ((1 - p : ℝ) : ℂ) • v₁ := by
    rw [hsum_P₀, map_add, map_smul, map_smul, hv₁_init, show Pinit w₀ = 0 from by
      ext y; simp [w₀, Pinit, Pnon, projOutcomes_apply]; tauto]; simp
  have h4 : Pnon (Urev (P₀ (U v₁))) = (-1 : ℂ) • w₀ := by
    rw [hsum_P₀, map_add, map_smul, map_smul, hv₁_non,
      show Pnon w₀ = w₀ from by dsimp [w₀, Pnon]; rw [projOutcomes_projOutcomes]; simp]; simp
  have hUw₀ : U w₀ = ((1 - p : ℝ) : ℂ) • P₁ (U v₁) - (p : ℂ) • P₀ (U v₁) := by
    have happl : U (Urev (P₁ (U v₁))) = P₁ (U v₁) := Circuit.eval_ofCodes_of_reverse hgsA _
    rw [hsum_v₁, map_add, map_smul] at happl
    rw [show U w₀ = P₁ (U v₁) - (p : ℂ) • U v₁ from eq_sub_of_add_eq' happl]
    ext y; by_cases hy : y adv = true
    · simp [P₁, P₀, projOutcomes_apply, hy]; ring
    · simp [P₁, P₀, projOutcomes_apply, hy]
  have hP₁_Uw₀ : P₁ (U w₀) = ((1 - p : ℝ) : ℂ) • P₁ (U v₁) := by
    rw [hUw₀, map_sub, map_smul, map_smul,
      show P₁ (P₁ (U v₁)) = P₁ (U v₁) from by dsimp [P₁]; rw [projOutcomes_projOutcomes]; simp,
      show P₁ (P₀ (U v₁)) = 0 from by
        ext y; by_cases h : y adv = true <;> simp [P₁, P₀, projOutcomes_apply, h], smul_zero,
      sub_zero]
  have hP₀_Uw₀ : P₀ (U w₀) = (-(p : ℂ)) • P₀ (U v₁) := by
    rw [hUw₀, map_sub, map_smul, map_smul, show P₀ (P₁ (U v₁)) = 0 from by
        ext y; by_cases h : y adv = true <;> simp [P₁, P₀, projOutcomes_apply, h],
      show P₀ (P₀ (U v₁)) = P₀ (U v₁) from by dsimp [P₀]; rw [projOutcomes_projOutcomes]; simp,
      smul_zero, zero_sub, neg_smul]
  have h5 : Pinit (Urev (P₁ (U w₀))) = ((p * (1 - p) : ℝ) : ℂ) • v₁ := by
    rw [hP₁_Uw₀, map_smul, map_smul, h1, smul_smul]; congr 1; push_cast; ring
  have h6 : Pnon (Urev (P₁ (U w₀))) = ((1 - p : ℝ) : ℂ) • w₀ := by rw [hP₁_Uw₀, map_smul, map_smul]
  have h7 : Pinit (Urev (P₀ (U w₀))) = (-(p * (1 - p) : ℝ) : ℂ) • v₁ := by
    rw [hP₀_Uw₀, map_smul, map_smul, h3, smul_smul]; congr 1; push_cast; ring
  have h8 : Pnon (Urev (P₀ (U w₀))) = (p : ℂ) • w₀ := by
    rw [hP₀_Uw₀, map_smul, map_smul, h4, smul_smul]; congr 1; ring
  exact ⟨hp0, hp1, by rw [hv₁_norm, one_pow], hnorm_P₁, hnorm_w₀, h1, rfl, h3, h4, h5, h6, h7, h8⟩
/-! ### 4. EPR preparation of the maximally mixed witness state -/
/-- Hadamard + CNOT gate codes preparing `m` Bell pairs between witness wires `o .. o + m - 1`
and fresh purification wires `W .. W + m - 1` on a `(W + m)`-qubit register. -/
def eprMixCodes (o W m : ℕ) : List GateCode :=
  hadamardCodes W m ++ (List.range m).map fun i ↦ (false, o + i, [W + i])
/-- `eprMixCodes` consists of well-formed gates on `W + m` qubits when `o + m ≤ W`. -/
theorem wellFormed_eprMixCodes {o W m : ℕ} (ho : o + m ≤ W) :
    ∀ g ∈ eprMixCodes o W m, WellFormed (W + m) g := by
  intro g hg; rw [eprMixCodes, List.mem_append] at hg
  rcases hg with hg | hg
  · exact wellFormed_hadamardCodes (Nat.le_refl (W + m)) g hg
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
    exact ⟨by simp, by simp; omega, by simp; omega⟩
/-- `eprMixCodes` has exactly `m` Hadamard gates. -/
theorem hadamardCount_eprMixCodes (o W m : ℕ) : hadamardCount (eprMixCodes o W m) = m := by
  rw [eprMixCodes, hadamardCount_eq_countP, List.countP_append, hadamardCodes,
    List.countP_eq_length.mpr (by intro g hg; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg; rfl),
    List.length_map, List.length_range,
    List.countP_eq_zero.mpr (by intro g hg; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; simp),
    add_zero]
/-- `eprMixCodes` is computable in polynomial time from unary `o, W, m`. -/
theorem computableInPolyTime_eprMixCodes {γ : Type} {enc : γ ↪ List Bool} {o W m : γ → ℕ}
    (ho : MultiTapePolyTime o enc encUnary) (hW : MultiTapePolyTime W enc encUnary)
    (hm : MultiTapePolyTime m enc encUnary) :
    MultiTapePolyTime (fun c ↦ eprMixCodes (o c) (W c) (m c)) enc (encList encGateCode) := by
  have ho' := ho.comp (HasCslibEncoding.of_cslib (ea := unaryUnit))
  have hW' := hW.comp (HasCslibEncoding.of_cslib (ea := unaryUnit))
  have hm' := hm.comp (HasCslibEncoding.of_cslib (ea := unaryUnit))
  have hf := computableInPolyTime_fst enc unaryUnit
  have hs := computableInPolyTime_snd enc unaryUnit
  have hh := poly_range_map_gates (g := fun c i ↦ (true, W c + i, [])) hm'
    (poly_frameGate0 true (polyTime_add (hf.comp hW') hs))
  have hc := poly_range_map_gates (g := fun c i ↦ (false, o c + i, [W c + i])) hm'
    (poly_frameGate1 false (polyTime_add (hf.comp ho') hs) (polyTime_add (hf.comp hW') hs))
  refine computableInPolyTime_of_encode_eq (polyTime_list_append hh hc) fun c ↦ ?_
  simp only [id_eq, Function.comp_apply, eprMixCodes, hadamardCodes, encList_append]
/-- Running a `W`-qubit circuit after `eprMixCodes` averages the outcome probability uniformly
(`1 / 2^m`) over any orthonormal basis `b` of `Qubits m`. -/
theorem measureProb_eprMixCodes_eq_avg_orthonormal {o W m : ℕ} (ho : o + m ≤ W)
    {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed W g) (x : List Bool) (hx : x.length ≤ o)
    (S : Finset (Fin W → Bool)) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ (Qubits m)) :
    measureProb (Circuit.run (Circuit.ofCodes (W + m) (eprMixCodes o W m ++ gs))
          (inputState (W + m) x))
        (univ.filter fun Y : Fin (W + m) → Bool ↦ (Y ∘ blockEmb 0 (by omega)) ∈ S) =
      (∑ i : ι, measureProb (Circuit.eval (Circuit.ofCodes W gs)
        (embedState (blockEmb o ho) (inputState W x) (b i))) S) / (2 : ℝ) ^ m := by
  have hW_le : 0 + W ≤ W + m := by omega
  have hpure_zero : ∀ i : Fin m,
      inputState (W + m) x (blockEmb W (Nat.le_refl (W + m)) i) = false := fun i ↦ by
    rw [← readBit_fin (inputState (W + m) x) (blockEmb W (Nat.le_refl (W + m)) i),
      blockEmb_apply_val]; exact readBit_inputState_of_le (by omega)
  let cnotPart : List GateCode := (List.range m).map fun i ↦ (false, o + i, [W + i])
  have hcnot_cl : IsClassical (W + m) cnotPart := fun g hg ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
    exact ⟨rfl, by simp, by simp; omega, by simp; omega⟩
  have hcnot_ket (z : Fin m → Bool) :
      classicalRun cnotPart (glue (blockEmb W (Nat.le_refl (W + m))) z (inputState (W + m) x)) =
        glue (blockEmb 0 hW_le) (glue (blockEmb o ho) z (inputState W x))
          (glue (blockEmb W (Nat.le_refl (W + m))) z (zeroBasis (W + m))) := by
    have hlt : ∀ g ∈ cnotPart, GateCode.target g < W + m := fun _ hg ↦ by
      obtain ⟨_, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi; simp; omega
    have hnd : (cnotPart.map GateCode.target).Nodup := by
      rw [List.map_map]; exact List.nodup_range.map fun _ _ h ↦ by simp at h; omega
    have hread : ∀ g ∈ cnotPart, ∀ g' ∈ cnotPart, GateCode.target g ∉ GateCode.controls g' :=
      fun _ hg _ hg' ↦ by
        obtain ⟨_, hi, rfl⟩ := List.mem_map.mp hg; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg'
        have := List.mem_range.mp hi; simp; omega
    refine funext_readBit fun c ↦ ?_
    by_cases hco : o ≤ c ∧ c < o + m
    · have hval := readBit_classicalRun_of_mem hlt hnd hread
        (glue (blockEmb W (Nat.le_refl (W + m))) z (inputState (W + m) x))
        (List.mem_map.mpr ⟨c - o, List.mem_range.mpr (by omega), rfl⟩)
      simp only [target_mk, show o + (c - o) = c by omega, controls_mk, List.all_cons,
        List.all_nil, Bool.and_true] at hval
      rw [hval, show readBit (glue (blockEmb W (Nat.le_refl (W + m))) z (inputState (W + m) x)) c =
          false from by rw [readBit_glue_of_forall_ne _ _ _ (fun _ hj ↦ by simp at hj; omega),
            readBit_inputState_of_le (by omega)],
        show readBit (glue (blockEmb W (Nat.le_refl (W + m))) z (inputState (W + m) x))
          (W + (c - o)) = z ⟨c - o, by omega⟩ from by
          rw [readBit_of_lt _ (by omega), show (⟨W + (c - o), by omega⟩ : Fin (W + m)) =
            blockEmb W (Nat.le_refl (W + m)) ⟨c - o, by omega⟩ from Fin.ext (by simp),
            glue_apply_emb],
        Bool.false_xor, readBit_of_lt _ (by omega),
        show (⟨c, by omega⟩ : Fin (W + m)) = blockEmb 0 hW_le ⟨c, by omega⟩ from Fin.ext (by simp),
        glue_apply_emb, show (⟨c, by omega⟩ : Fin W) =
          blockEmb o ho ⟨c - o, by omega⟩ from Fin.ext (by simp; omega), glue_apply_emb]
    · rw [readBit_classicalRun_of_forall_ne (fun _ hg h ↦ by
        obtain ⟨_, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi; simp at h; omega)]
      by_cases hcW : c < W
      · rw [readBit_glue_of_forall_ne _ _ _ (fun _ hj ↦ by simp at hj; omega),
          readBit_of_lt _ (by omega), readBit_of_lt _ (by omega),
          show (⟨c, by omega⟩ : Fin (W + m)) = blockEmb 0 hW_le ⟨c, hcW⟩ from Fin.ext (by simp),
          glue_apply_emb, glue_of_not _ _ _ (fun _ hj ↦ by
            have := congrArg Fin.val hj; simp at this; omega)]
        simp [inputState, blockEmb]
      · by_cases hctot : c < W + m
        · rw [readBit_of_lt _ hctot, readBit_of_lt _ hctot,
            glue_of_not (blockEmb 0 hW_le) _ _ (fun _ hj ↦ by
              have := congrArg Fin.val hj; simp at this; omega),
            show (⟨c, hctot⟩ : Fin (W + m)) =
              blockEmb W (Nat.le_refl (W + m)) ⟨c - W, by omega⟩ from Fin.ext (by simp; omega),
            glue_apply_emb, glue_apply_emb]
        · rw [readBit_of_le _ (not_lt.mp hctot), readBit_of_le _ (not_lt.mp hctot)]
  have hrun_eq :
      Circuit.run (Circuit.ofCodes (W + m) (eprMixCodes o W m ++ gs)) (inputState (W + m) x) =
        ∑ z : Fin m → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m • embedState (blockEmb 0 hW_le)
            (glue (blockEmb W (Nat.le_refl (W + m))) z (zeroBasis (W + m)))
            (Circuit.eval (Circuit.ofCodes W gs)
              (embedState (blockEmb o ho) (inputState W x) (ket z))) := by
    rw [Circuit.run, eprMixCodes, List.append_assoc, Circuit.ofCodes_append, Circuit.eval_append,
      eval_hadamardCodes_ket (Nat.le_refl (W + m)) _ hpure_zero,
      Circuit.ofCodes_append, Circuit.eval_append, map_sum, map_sum]
    exact sum_congr rfl fun z _ ↦ by
      rw [map_smul, map_smul, Circuit.eval_ofCodes_ket hcnot_cl, hcnot_ket z,
        embedState_ket, ← embedState_ket (blockEmb 0 hW_le),
        eval_workspace_ofCodes (Nat.le_add_right W m) hgs]
  rw [hrun_eq, measureProb]
  have hpoint (Y : Fin (W + m) → Bool) : ‖(∑ z : Fin m → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m •
          embedState (blockEmb 0 hW_le)
            (glue (blockEmb W (Nat.le_refl (W + m))) z (zeroBasis (W + m)))
            (Circuit.eval (Circuit.ofCodes W gs)
              (embedState (blockEmb o ho) (inputState W x) (ket z)))).ofLp Y‖ ^ 2 =
        ((2 : ℝ) ^ m)⁻¹ * ‖(Circuit.eval (Circuit.ofCodes W gs) (embedState (blockEmb o ho)
            (inputState W x) (ket (fun i : Fin m ↦ Y ⟨W + i.val, by omega⟩)))).ofLp
            (Y ∘ blockEmb 0 hW_le)‖ ^ 2 := by
    let zY : Fin m → Bool := fun i ↦ Y ⟨W + i.val, by omega⟩
    have ha_iff (z : Fin m → Bool) : AgreeOff (blockEmb 0 hW_le) Y
          (glue (blockEmb W (Nat.le_refl (W + m))) z (zeroBasis (W + m))) ↔ z = zY := by
      refine ⟨fun ha ↦ funext fun i ↦ ?_, ?_⟩
      · have h1 := ha ⟨W + i.val, by omega⟩ (fun j hj ↦ by
          have := congrArg Fin.val hj; simp at this; have := j.isLt; omega)
        have h2 : (⟨W + i.val, by omega⟩ : Fin (W + m)) =
            blockEmb W (Nat.le_refl (W + m)) i := Fin.ext (by simp)
        exact ((congrArg (glue (blockEmb W (Nat.le_refl (W + m))) z (zeroBasis (W + m)))
          h2.symm).trans h1.symm).symm.trans (glue_apply_emb _ _ _ i) |> Eq.symm
      · rintro rfl q hq
        have hge : W ≤ q.val := by
          by_contra hlt; exact hq ⟨q.val, Nat.lt_of_not_ge hlt⟩ (Fin.ext (by simp))
        conv_rhs => rw [show q = blockEmb W (Nat.le_refl (W + m)) ⟨q.val - W, by omega⟩ from
          Fin.ext (by simp; omega), glue_apply_emb]
        simp [zY, show W + (q.val - W) = q.val by omega]
    rw [WithLp.ofLp_sum, Finset.sum_apply, sum_eq_single zY (fun z _ hz ↦ by
        rw [WithLp.ofLp_smul, Pi.smul_apply, embedState_apply]
        simp only [mt (ha_iff z).mp hz, ↓reduceIte, smul_zero]) (by simp),
      WithLp.ofLp_smul, Pi.smul_apply, embedState_apply]
    simp only [(ha_iff zY).mpr rfl, ↓reduceIte, smul_eq_mul]
    rw [norm_mul, mul_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (Real.sqrt_nonneg 2), ← pow_mul, mul_comm m 2, pow_mul, inv_pow,
      Real.sq_sqrt (by norm_num), inv_pow]
  simp_rw [hpoint]; rw [← mul_sum]
  let L : Qubits m →ₗ[ℂ] EuclideanSpace ℂ S := restrictOutcomes S ∘ₗ
    (Circuit.eval (Circuit.ofCodes W gs)).toLinearMap ∘ₗ
    (embedState (blockEmb o ho) (inputState W x)).toLinearMap
  have hnorm_L (φ : Qubits m) : measureProb (Circuit.eval (Circuit.ofCodes W gs)
        (embedState (blockEmb o ho) (inputState W x) φ)) S =
      RCLike.re ⟪φ, (L.adjoint ∘ₗ L) φ⟫_ℂ := by
    rw [re_inner_adjoint_comp_self_apply]; dsimp [L]; rw [norm_restrictOutcomes_sq]
  let splitW : (Fin (W + m) → Bool) ≃ (Fin W → Bool) × (Fin m → Bool) :=
    { toFun := fun Y ↦ (Y ∘ blockEmb 0 hW_le, fun i ↦ Y ⟨W + i.val, by omega⟩)
      invFun := fun p q ↦ if h : q.val < W then p.1 ⟨q.val, h⟩ else p.2 ⟨q.val - W, by omega⟩
      left_inv := fun Y ↦ funext fun q ↦ by
        by_cases h : q.val < W
        · simp only [h, ↓reduceDIte]; exact congrArg Y (Fin.ext (by simp [blockEmb]))
        · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp; omega
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (funext fun i ↦ by simp [i.isLt])
        (funext fun i ↦ by simp [show ¬ (W + i.val < W) by omega]) }
  have hsum_ket : (∑ Y ∈ univ.filter (fun Y : Fin (W + m) → Bool ↦ (Y ∘ blockEmb 0 hW_le) ∈ S),
        ‖(Circuit.eval (Circuit.ofCodes W gs) (embedState (blockEmb o ho) (inputState W x)
            (ket (fun i : Fin m ↦ Y ⟨W + i.val, by omega⟩)))).ofLp (Y ∘ blockEmb 0 hW_le)‖ ^ 2) =
      ∑ z : Fin m → Bool, measureProb (Circuit.eval (Circuit.ofCodes W gs)
        (embedState (blockEmb o ho) (inputState W x) (ket z))) S := by
    rw [sum_filter]
    refine (Fintype.sum_equiv splitW _ (fun p : (Fin W → Bool) × (Fin m → Bool) ↦ if p.1 ∈ S then
        ‖(Circuit.eval (Circuit.ofCodes W gs)
          (embedState (blockEmb o ho) (inputState W x) (ket p.2))).ofLp p.1‖ ^ 2 else 0)
      (fun _ ↦ by simp [splitW])).trans ?_
    rw [Fintype.sum_prod_type_right]; exact sum_congr rfl fun _ _ ↦ by simp [measureProb]
  have hket_eq_basis (z : Fin m → Bool) : ket z = EuclideanSpace.basisFun (Fin m → Bool) ℂ z := by
    ext w; simp [EuclideanSpace.basisFun_apply, ket_apply, eq_comm]
  have htrace_eq : ∑ z : Fin m → Bool, RCLike.re ⟪ket z, (L.adjoint ∘ₗ L) (ket z)⟫_ℂ =
      ∑ i : ι, RCLike.re ⟪b i, (L.adjoint ∘ₗ L) (b i)⟫_ℂ := by
    simp_rw [hket_eq_basis, ← map_sum,
      ← LinearMap.trace_eq_sum_inner (L.adjoint ∘ₗ L) (EuclideanSpace.basisFun (Fin m → Bool) ℂ),
      ← LinearMap.trace_eq_sum_inner (L.adjoint ∘ₗ L) b]
  rw [hsum_ket]; simp_rw [hnorm_L]; rw [htrace_eq, div_eq_inv_mul]
-- Non-vacuity check: `acceptOpOfCodes` has eigenvalues `1` on `|true⟩` and `0` on `|false⟩`.
example : let adv : Fin (1 + 1) := ⟨0, by omega⟩
    acceptOpOfCodes 1 1 adv [] (ket fun _ ↦ true) = (1 : ℂ) • ket (fun _ ↦ true) ∧
    acceptOpOfCodes 1 1 adv [] (ket fun _ ↦ false) = (0 : ℂ) • ket (fun _ ↦ false) := by
  intro adv
  have hact (ψ : Qubits 1) : acceptOpOfCodes 1 1 adv [] ψ =
      unembedInit 1 1 (projOutcomes (fun y : Fin 2 → Bool ↦ y adv = true) (initEmb 1 1 ψ)) := by
    have h := congrArg (unembedInit 1 1) (initEmb_acceptOpOfCodes_eq adv (gsA := []) (by simp) ψ)
    rw [unembedInit_initEmb] at h; refine h.trans ?_; ext z
    simp only [unembedInit_apply, projOutcomes_apply, Circuit.ofCodes_nil, Circuit.eval,
      List.reverse_nil, LinearIsometry.coe_id, id_eq]
    rw [ite_eq_left_iff.mpr fun h ↦ (h (agreeOff_glue (witEmb 1 1) z (zeroBasis (1 + 1)))).elim]
  have h0 (z) : glue (witEmb 1 1) z (zeroBasis 2) adv = z 0 := glue_apply_emb (witEmb 1 1) z _ 0
  refine ⟨?_, ?_⟩
  · rw [hact, one_smul]; ext z
    simp only [unembedInit_apply, projOutcomes_apply, initEmb, embedState_apply, agreeOff_glue,
      ↓reduceIte, glue_comp, h0, ket_apply]
    split_ifs with h1 h2 h2 <;> [rfl; exact (h2 (funext fun i ↦ by fin_cases i; exact h1)).elim;
      exact (h1 (congrFun h2 0)).elim; rfl]
  · rw [hact, zero_smul]; ext z
    simp only [unembedInit_apply, projOutcomes_apply, initEmb, embedState_apply, agreeOff_glue,
      ↓reduceIte, glue_comp, h0, ket_apply, WithLp.ofLp_zero, Pi.zero_apply]
    split_ifs with h1 h2 <;> [exact Bool.noConfusion ((congrFun h2 0).symm.trans h1); rfl; rfl]
end PaperLib.Computability.Quantum
