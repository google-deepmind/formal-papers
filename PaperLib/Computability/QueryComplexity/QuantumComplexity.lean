module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.BooleanFunction.NisanSzegedy
import PaperLib.Computability.QueryComplexity.QuantumPolynomialMethod

/-!
# Bounded-Error Quantum Query Complexity and Projection Reductions
Defines $Q_\varepsilon(f)$ and $Q_2(f) = Q_{1/3}(f)$ in the controlled phase-oracle model
(`PaperLib.QuantumQuery.State`, `PaperLib.QuantumQuery.run`), proving attainment, $Q_\varepsilon(f)
\le N$, literal projection reductions $Q_\varepsilon(h \circ \pi) \le Q_\varepsilon(h)$, the
Høyer–Lee–Špalek negative-weight adversary bound $(1 - 2\sqrt{\varepsilon(1 - \varepsilon)})
\mathrm{ADV}^{\pm}(f) \le 2 Q_\varepsilon(f)$ ($\mathrm{ADV}^{\pm}(f) \le 36 Q_2(f)$), and the
Beals et al. disjunction bound $N \le 16 Q_2(\mathrm{OR}_N)^2$, under standard Lean axioms.
## References
* H. Buhrman and R. de Wolf, *Theoretical Computer Science* **288** (2002), 21–43.
* R. Beals et al., *Journal of the ACM* **48** (2001), no. 4, 778–797.
* P. Høyer, T. Lee, and R. Špalek, *STOC 2007*, 526–535.
-/
public section
namespace PaperLib.QuantumQuery
open Finset
open scoped InnerProductSpace Matrix
/-! ### Controlled Phase-Oracle Quantum Query Primitives -/
section CoreModel
/-- An `N`-bit Boolean string. -/
abbrev BitString (N : ℕ) : Type := Fin N → Bool
/-- A total Boolean function on `N` bits. -/
abbrev BooleanFunction (N : ℕ) : Type := BitString N → Bool
/-- Cast a Boolean value to `0` or `1` in a semiring `R`. -/
@[expose] def bitVal (R : Type*) [Semiring R] (b : Bool) : R := if b then 1 else 0
@[simp] theorem bitVal_true {R : Type*} [Semiring R] : bitVal R true = 1 := rfl
@[simp] theorem bitVal_false {R : Type*} [Semiring R] : bitVal R false = 0 := rfl
/-- Ambient Hilbert space for controlled phase-oracle queries over `N` bits with workspace `W`. -/
abbrev State (N : ℕ) (W : Type*) : Type _ := EuclideanSpace ℂ (Fin N × Bool × W)
/-- Computational basis vector `|a⟩` in `EuclideanSpace ℂ α`. -/
@[expose] noncomputable def ket {α : Type*} [DecidableEq α] (a : α) : EuclideanSpace ℂ α :=
  EuclideanSpace.single a (1 : ℂ)
private lemma ket_ofLp {α : Type*} [DecidableEq α] (a b : α) :
    (ket a).ofLp b = if b = a then 1 else 0 := by
  by_cases h : b = a; · subst h; simp [ket, EuclideanSpace.single]
  · simp [ket, EuclideanSpace.single, h]
@[simp] theorem norm_ket {α : Type*} [Fintype α] [DecidableEq α] (a : α) : ‖ket a‖ = 1 := by
  simp [ket, EuclideanSpace.single, PiLp.norm_single]
/-- Born-rule measurement probability of a state `ψ` on a basis subset `S`. -/
@[expose] noncomputable def measureProb {α : Type*} (ψ : EuclideanSpace ℂ α) (S : Finset α) : ℝ :=
  ∑ a ∈ S, ‖ψ.ofLp a‖ ^ 2
@[simp] theorem measureProb_ket {α : Type*} [DecidableEq α] (a : α) (S : Finset α) :
    measureProb (ket a) S = if a ∈ S then 1 else 0 := by
  classical simp only [measureProb, ket_ofLp]
  by_cases ha : a ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ha).elim, Finset.sum_eq_single a]
    exacts [by simp, fun b _ hba ↦ by simp [hba], fun h ↦ (h ha).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (ha h).elim]
    exact Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ a from fun h ↦ ha (h ▸ hb)]
theorem measureProb_compl {α : Type*} [Fintype α] [DecidableEq α] (ψ : EuclideanSpace ℂ α)
    (S : Finset α) : measureProb ψ Sᶜ = ‖ψ‖ ^ 2 - measureProb ψ S := by
  have h := Finset.sum_add_sum_compl S (fun a ↦ ‖ψ.ofLp a‖ ^ 2)
  rw [← EuclideanSpace.norm_sq_eq] at h; simp only [measureProb] at *; linarith
/-- Controlled phase oracle `O_x |i, b, w⟩ = (-1)^{b ∧ x i} |i, b, w⟩`. -/
noncomputable def phaseOracle {N : ℕ} {W : Type*} [Fintype W] (x : BitString N) :
    State N W →ₗᵢ[ℂ] State N W where
  toFun ψ := WithLp.toLp 2 fun p ↦ (if p.2.1 && x p.1 then (-1 : ℂ) else 1) * ψ.ofLp p
  map_add' ψ φ := by ext p; simp [mul_add]
  map_smul' c ψ := by ext p; simp [mul_left_comm]
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change ‖(if p.2.1 && x p.1 then (-1 : ℂ) else 1) * ψ.ofLp p‖ ^ 2 = ‖ψ.ofLp p‖ ^ 2
    cases p.2.1 && x p.1 <;> simp
@[simp] theorem phaseOracle_apply {N : ℕ} {W : Type*} [Fintype W] (x : BitString N)
    (ψ : State N W) (p : Fin N × Bool × W) :
    (phaseOracle x ψ).ofLp p = (if p.2.1 && x p.1 then (-1 : ℂ) else 1) * ψ.ofLp p := by rfl
theorem phaseOracle_eq_self {N : ℕ} {W : Type*} [Fintype W] {x : BitString N} {ψ : State N W}
    (h : ∀ i w, ψ.ofLp (i, true, w) = 0) : phaseOracle x ψ = ψ := by
  ext ⟨i, b, w⟩; cases b <;> simp [phaseOracle_apply, h]
/-- Run unitaries `U` interleaved with `T` calls to `phaseOracle x` starting from `ψ₀`. -/
@[expose] noncomputable def run {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (x : BitString N) : ℕ → State N W
  | 0 => U 0 ψ₀
  | t + 1 => U (t + 1) (phaseOracle x (run U ψ₀ x t))
@[simp] theorem norm_run {N : ℕ} {W : Type*} [Fintype W] (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
    (ψ₀ : State N W) (x : BitString N) (t : ℕ) : ‖run U ψ₀ x t‖ = ‖ψ₀‖ := by
  induction t with | zero => simp [run] | succ t ih => simp [run, ih]
end CoreModel
/-! ### Isometric subspace embeddings and unitary extensions -/
section SubspaceTransport
variable {α β : Type*} [Fintype α] [Fintype β]
/-- Promote a linear isometry on a finite-dimensional complex Euclidean space to a unitary. -/
noncomputable def linearIsometryToEquiv (L : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  LinearIsometryEquiv.ofSurjective L (LinearMap.injective_iff_surjective.1 L.injective)
@[simp] theorem linearIsometryToEquiv_apply (L : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (ψ : EuclideanSpace ℂ α) : linearIsometryToEquiv L ψ = L ψ := by rfl
/-- Isometric embedding along an injective basis map `e : α ↪ β`, extending by zero. -/
noncomputable def embedState (e : α ↪ β) : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toFun ψ := by
    classical exact WithLp.toLp 2 fun b ↦ if h : ∃ a, e a = b then ψ.ofLp h.choose else 0
  map_add' ψ φ := by classical ext b; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c ψ := by
    classical ext b; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
  norm_map' ψ := by
    classical
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change ∑ b : β, ‖(if h : ∃ a, e a = b then ψ.ofLp h.choose else 0 : ℂ)‖ ^ 2 =
      ∑ a : α, ‖ψ.ofLp a‖ ^ 2
    have hsub : ∑ b : β, ‖(if h : ∃ a, e a = b then ψ.ofLp h.choose else 0 : ℂ)‖ ^ 2 =
        ∑ b ∈ univ.map e, ‖(if h : ∃ a, e a = b then ψ.ofLp h.choose else 0 : ℂ)‖ ^ 2 :=
      (sum_subset (subset_univ _) fun b _ hb ↦ by
        simp [show ¬∃ a, e a = b by simpa [mem_map] using hb]).symm
    rw [hsub, sum_map]; refine sum_congr rfl fun a _ ↦ ?_
    split_ifs with hex; exacts [by rw [e.injective hex.choose_spec], (hex ⟨a, rfl⟩).elim]
@[simp] theorem embedState_apply_image (e : α ↪ β) (ψ : EuclideanSpace ℂ α) (a : α) :
    (embedState e ψ).ofLp (e a) = ψ.ofLp a := by
  classical change (if h : ∃ a', e a' = e a then ψ.ofLp h.choose else 0) = ψ.ofLp a
  split_ifs with hex; exacts [by rw [e.injective hex.choose_spec], (hex ⟨a, rfl⟩).elim]
theorem embedState_apply_of_not_mem (e : α ↪ β) (ψ : EuclideanSpace ℂ α) {b : β}
    (hb : ∀ a, e a ≠ b) : (embedState e ψ).ofLp b = 0 := by
  classical
  change (if h : ∃ a, e a = b then ψ.ofLp h.choose else 0) = 0
  split_ifs with hex; exacts [(hb hex.choose hex.choose_spec).elim, rfl]
@[simp] theorem measureProb_embedState_map (e : α ↪ β) (ψ : EuclideanSpace ℂ α) (S : Finset α) :
    measureProb (embedState e ψ) (S.map e) = measureProb ψ S := by
  simp only [measureProb, sum_map, embedState_apply_image]
theorem measureProb_embedState [DecidableEq β] (e : α ↪ β) (ψ : EuclideanSpace ℂ α)
    (T : Finset β) :
    measureProb (embedState e ψ) T = measureProb ψ (univ.filter fun a ↦ e a ∈ T) := by
  classical
  have hsplit : measureProb (embedState e ψ) T =
      ∑ b ∈ T.filter (fun b ↦ ∃ a, e a = b), ‖(embedState e ψ).ofLp b‖ ^ 2 := by
    rw [measureProb]; refine (sum_subset (filter_subset _ _) fun b hb hnot ↦ ?_).symm
    simp [embedState_apply_of_not_mem e ψ (not_exists.1 (by simpa [hb] using hnot))]
  have heq : T.filter (fun b ↦ ∃ a, e a = b) = (univ.filter fun a ↦ e a ∈ T).map e := by
    ext b; simp only [mem_filter, mem_map, mem_univ, true_and]
    exact ⟨fun ⟨hb, a, ha⟩ ↦ ⟨a, ha ▸ hb, ha⟩, fun ⟨a, ha, hab⟩ ↦ ⟨hab ▸ ha, a, hab⟩⟩
  rw [hsplit, heq, ← measureProb, measureProb_embedState_map]
private noncomputable def complEquiv (e₁ e₂ : α ↪ β) :
    {b : β // ¬∃ a, e₁ a = b} ≃ {b : β // ¬∃ a, e₂ a = b} := by
  classical
  refine Fintype.equivOfCardEq ?_
  have hc (e : α ↪ β) : Fintype.card {b : β // ¬∃ a, e a = b} =
      Fintype.card β - Fintype.card α := by
    rw [Fintype.card_subtype_compl, show Fintype.card {b : β // ∃ a, e a = b} = #(univ.map e) by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun b ↦ by simp [mem_map]),
      card_map, card_univ]
  rw [hc e₁, hc e₂]
/-- Unitary extension transporting `embedState e₁ ψ` to `embedState e₂ (L ψ)`. -/
noncomputable def transportState (e₁ e₂ : α ↪ β)
    (L : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    EuclideanSpace ℂ β →ₗᵢ[ℂ] EuclideanSpace ℂ β where
  toFun ψ := by
    classical exact WithLp.toLp 2 fun b ↦
      if h : ∃ a, e₂ a = b then (L (WithLp.toLp 2 fun a' ↦ ψ.ofLp (e₁ a'))).ofLp h.choose
      else ψ.ofLp ((complEquiv e₁ e₂).symm ⟨b, h⟩).val
  map_add' ψ φ := by
    classical ext b; simp only [PiLp.add_apply]; split_ifs with h
    · have hadd : (WithLp.toLp 2 fun a' ↦ ψ.ofLp (e₁ a') + φ.ofLp (e₁ a') : EuclideanSpace ℂ α) =
          (WithLp.toLp 2 fun a' ↦ ψ.ofLp (e₁ a')) + (WithLp.toLp 2 fun a' ↦ φ.ofLp (e₁ a')) := rfl
      rw [hadd, map_add, PiLp.add_apply]
    · rfl
  map_smul' c ψ := by
    classical ext b; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs with h
    · have hsm : (WithLp.toLp 2 fun a' ↦ c * ψ.ofLp (e₁ a') : EuclideanSpace ℂ α) =
          c • (WithLp.toLp 2 fun a' ↦ ψ.ofLp (e₁ a')) := rfl
      rw [hsm, map_smul, PiLp.smul_apply, smul_eq_mul]
    · rfl
  norm_map' ψ := by
    classical
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    set φ : EuclideanSpace ℂ α := WithLp.toLp 2 fun a' ↦ ψ.ofLp (e₁ a')
    let f : β → ℝ := fun b ↦ ‖(if h : ∃ a, e₂ a = b then (L φ).ofLp h.choose
        else ψ.ofLp ((complEquiv e₁ e₂).symm ⟨b, h⟩).val : ℂ)‖ ^ 2
    change ∑ b : β, f b = ∑ b : β, ‖ψ.ofLp b‖ ^ 2
    rw [← sum_filter_add_sum_filter_not univ (fun b ↦ ∃ a, e₂ a = b) f]
    have hpos : ∑ b with ∃ a, e₂ a = b, f b = ∑ a : α, ‖ψ.ofLp (e₁ a)‖ ^ 2 := by
      rw [show univ.filter (fun b : β ↦ ∃ a, e₂ a = b) = univ.map e₂ by ext b; simp [mem_map],
        sum_map, show ∑ a : α, f (e₂ a) = ‖L φ‖ ^ 2 by
          rw [EuclideanSpace.norm_sq_eq]; refine sum_congr rfl fun a _ ↦ ?_
          dsimp only [f]; split_ifs with hex
          exacts [by rw [e₂.injective hex.choose_spec], (hex ⟨a, rfl⟩).elim],
        L.norm_map, EuclideanSpace.norm_sq_eq]
    have hneg : ∑ b with ¬∃ a, e₂ a = b, f b = ∑ b with ¬∃ a, e₁ a = b, ‖ψ.ofLp b‖ ^ 2 := by
      rw [← sum_attach (univ.filter fun b : β ↦ ¬∃ a, e₂ a = b),
        ← sum_attach (univ.filter fun b : β ↦ ¬∃ a, e₁ a = b)]
      refine Fintype.sum_equiv ((Equiv.subtypeEquivRight (fun b ↦ by simp)).trans
        ((complEquiv e₁ e₂).symm.trans (Equiv.subtypeEquivRight (fun b ↦ by simp)))) _ _ fun x ↦ ?_
      have hx : ¬∃ a, e₂ a = x.val := (mem_filter.1 x.property).2
      simp only [f, hx, ↓reduceDIte, Equiv.trans_apply, Equiv.subtypeEquivRight_apply_coe]; rfl
    have hrhs : ∑ a : α, ‖ψ.ofLp (e₁ a)‖ ^ 2 = ∑ b with ∃ a, e₁ a = b, ‖ψ.ofLp b‖ ^ 2 := by
      rw [show univ.filter (fun b : β ↦ ∃ a, e₁ a = b) = univ.map e₁ by ext b; simp [mem_map],
        sum_map]
    rw [hpos, hrhs, hneg, sum_filter_add_sum_filter_not]
@[simp] theorem transportState_embedState (e₁ e₂ : α ↪ β)
    (L : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (ψ : EuclideanSpace ℂ α) :
    transportState e₁ e₂ L (embedState e₁ ψ) = embedState e₂ (L ψ) := by
  classical
  ext b
  have hres : (WithLp.toLp 2 fun a' ↦ (embedState e₁ ψ).ofLp (e₁ a')) = ψ := by ext a'; simp
  change (if h' : ∃ a', e₂ a' = b then
      (L (WithLp.toLp 2 fun a' ↦ (embedState e₁ ψ).ofLp (e₁ a'))).ofLp h'.choose
    else (embedState e₁ ψ).ofLp ((complEquiv e₁ e₂).symm ⟨b, h'⟩).val) =
      (embedState e₂ (L ψ)).ofLp b
  split_ifs with h
  · obtain ⟨a, rfl⟩ := h; have hex : ∃ a', e₂ a' = e₂ a := ⟨a, rfl⟩
    rw [e₂.injective hex.choose_spec, hres, embedState_apply_image]
  · rw [embedState_apply_of_not_mem e₁ ψ (not_exists.1 ((complEquiv e₁ e₂).symm ⟨b, h⟩).property),
      embedState_apply_of_not_mem e₂ (L ψ) (not_exists.1 h)]
end SubspaceTransport
/-! ### Quantum query algorithms and worst-case query complexity -/
section Complexity
/-- A `T`-query quantum algorithm computing `f` on promise `P` within additive error `ε`. -/
@[expose] def ComputesWithinOn {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (T : ℕ)
    (S : Finset (Fin N × Bool × W)) (ε : ℝ) (P : BitString N → Prop)
    (f : BooleanFunction N) : Prop :=
  ‖ψ₀‖ = 1 ∧ ∀ x : BitString N, P x → |measureProb (run U ψ₀ x T) S - bitVal ℝ (f x)| ≤ ε
/-- A `T`-query quantum algorithm computing total `f` within additive error `ε`. -/
@[expose] def ComputesWithin {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) (ψ₀ : State N W) (T : ℕ)
    (S : Finset (Fin N × Bool × W)) (ε : ℝ) (f : BooleanFunction N) : Prop :=
  ‖ψ₀‖ = 1 ∧ ∀ x : BitString N, |measureProb (run U ψ₀ x T) S - bitVal ℝ (f x)| ≤ ε
theorem computesWithin_iff_on_true {N : ℕ} {W : Type*} [Fintype W]
    {U : ℕ → State N W →ₗᵢ[ℂ] State N W} {ψ₀ : State N W} {T : ℕ}
    {S : Finset (Fin N × Bool × W)} {ε : ℝ} {f : BooleanFunction N} :
    ComputesWithin U ψ₀ T S ε f ↔ ComputesWithinOn U ψ₀ T S ε (fun _ ↦ True) f := by
  simp [ComputesWithin, ComputesWithinOn]
theorem ComputesWithinOn.equiv {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {U : ℕ → State N W₁ →ₗᵢ[ℂ] State N W₁} {ψ₀ : State N W₁} {T : ℕ}
    {S : Finset (Fin N × Bool × W₁)} {ε : ℝ} {P : BitString N → Prop} {f : BooleanFunction N}
    (h : ComputesWithinOn U ψ₀ T S ε P f) (e : W₁ ≃ W₂) :
    ∃ (U' : ℕ → State N W₂ →ₗᵢ[ℂ] State N W₂) (ψ₀' : State N W₂)
      (S' : Finset (Fin N × Bool × W₂)), ComputesWithinOn U' ψ₀' T S' ε P f := by
  let be : Fin N × Bool × W₁ ≃ Fin N × Bool × W₂ :=
    Equiv.prodCongr (Equiv.refl (Fin N)) (Equiv.prodCongr (Equiv.refl Bool) e)
  let se : State N W₁ ≃ₗᵢ[ℂ] State N W₂ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ be
  have horacle (x : BitString N) (ψ : State N W₁) :
      phaseOracle x (se ψ) = se (phaseOracle x ψ) := by ext ⟨i, b, w₂⟩; rfl
  let U' : ℕ → State N W₂ →ₗᵢ[ℂ] State N W₂ := fun t ↦
    se.toLinearIsometry.comp ((U t).comp se.symm.toLinearIsometry)
  have hrun (x : BitString N) (t : ℕ) : run U' (se ψ₀) x t = se (run U ψ₀ x t) := by
    induction t with | zero => simp [run, U'] | succ t ih => simp [run, ih, horacle, U']
  have hprob (ψ : State N W₁) : measureProb (se ψ) (S.map be.toEmbedding) = measureProb ψ S := by
    simp only [measureProb, sum_map, Equiv.coe_toEmbedding]
    refine sum_congr rfl fun ⟨i, b, w₁⟩ _ ↦ ?_
    change ‖ψ.ofLp (be.symm (be (i, b, w₁)))‖ ^ 2 = ‖ψ.ofLp (i, b, w₁)‖ ^ 2
    rw [be.symm_apply_apply]
  refine ⟨U', se ψ₀, S.map be.toEmbedding, by rw [se.norm_map, h.1], fun x hx ↦ ?_⟩
  rw [hrun, hprob]; exact h.2 x hx
theorem ComputesWithin.equiv {N : ℕ} {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {U : ℕ → State N W₁ →ₗᵢ[ℂ] State N W₁} {ψ₀ : State N W₁} {T : ℕ}
    {S : Finset (Fin N × Bool × W₁)} {ε : ℝ} {f : BooleanFunction N}
    (h : ComputesWithin U ψ₀ T S ε f) (e : W₁ ≃ W₂) :
    ∃ (U' : ℕ → State N W₂ →ₗᵢ[ℂ] State N W₂) (ψ₀' : State N W₂)
      (S' : Finset (Fin N × Bool × W₂)), ComputesWithin U' ψ₀' T S' ε f := by
  obtain ⟨U', ψ₀', S', h'⟩ := (computesWithin_iff_on_true.1 h).equiv e
  exact ⟨U', ψ₀', S', computesWithin_iff_on_true.2 h'⟩
theorem ComputesWithin.err_nonneg {N : ℕ} {W : Type*} [Fintype W]
    {U : ℕ → State N W →ₗᵢ[ℂ] State N W} {ψ₀ : State N W} {T : ℕ}
    {S : Finset (Fin N × Bool × W)} {ε : ℝ} {f : BooleanFunction N}
    (h : ComputesWithin U ψ₀ T S ε f) : 0 ≤ ε :=
  (abs_nonneg _).trans (h.2 fun _ ↦ false)
/-- Existence of a `T`-query quantum algorithm computing `f` within additive error `ε`. -/
def IsQuantumComputable {N : ℕ} (ε : ℝ) (f : BooleanFunction N) (T : ℕ) : Prop := (N = 0 ∧ 0 ≤ ε) ∨
    ∃ (k : ℕ) (U : ℕ → State N (Fin k) →ₗᵢ[ℂ] State N (Fin k))
      (ψ₀ : State N (Fin k)) (S : Finset (Fin N × Bool × Fin k)), ComputesWithin U ψ₀ T S ε f
theorem ComputesWithin.isQuantumComputable {N : ℕ} {W : Type*} [Fintype W]
    {U : ℕ → State N W →ₗᵢ[ℂ] State N W} {ψ₀ : State N W} {T : ℕ}
    {S : Finset (Fin N × Bool × W)} {ε : ℝ} {f : BooleanFunction N}
    (h : ComputesWithin U ψ₀ T S ε f) : IsQuantumComputable ε f T := by
  obtain ⟨U', ψ₀', S', h'⟩ := h.equiv (Fintype.equivFin W)
  exact Or.inr ⟨Fintype.card W, U', ψ₀', S', h'⟩
theorem isQuantumComputable_pos_iff.{u} {N : ℕ} (hN : 0 < N) (ε : ℝ) (f : BooleanFunction N)
    (T : ℕ) :
    IsQuantumComputable ε f T ↔ ∃ (W : Type u) (_ : Fintype W) (U : ℕ → State N W →ₗᵢ[ℂ] State N W)
        (ψ₀ : State N W) (S : Finset (Fin N × Bool × W)), ComputesWithin U ψ₀ T S ε f := by
  refine ⟨?_, fun ⟨_, _, _, _, _, h⟩ ↦ h.isQuantumComputable⟩
  rintro (⟨rfl, -⟩ | ⟨k, U, ψ₀, S, h⟩)
  · exact (lt_irrefl 0 hN).elim
  · obtain ⟨U', ψ₀', S', h'⟩ := h.equiv (Equiv.ulift.{u, 0}.symm : Fin k ≃ ULift.{u} (Fin k))
    exact ⟨ULift.{u} (Fin k), inferInstance, U', ψ₀', S', h'⟩
theorem IsQuantumComputable.err_nonneg {N : ℕ} {ε : ℝ} {f : BooleanFunction N} {T : ℕ}
    (h : IsQuantumComputable ε f T) : 0 ≤ ε := by
  rcases h with ⟨-, hε⟩ | ⟨_, _, _, _, hc⟩; exacts [hε, hc.err_nonneg]
theorem IsQuantumComputable.mono_err {N : ℕ} {ε ε' : ℝ} {f : BooleanFunction N} {T : ℕ}
    (h : IsQuantumComputable ε f T) (hε : ε ≤ ε') : IsQuantumComputable ε' f T := by
  rcases h with ⟨hN, h0⟩ | ⟨k, U, ψ₀, S, hψ, hx⟩
  · exact Or.inl ⟨hN, h0.trans hε⟩
  · exact Or.inr ⟨k, U, ψ₀, S, hψ, fun x ↦ (hx x).trans hε⟩
theorem isQuantumComputable_const {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (b : Bool) (T : ℕ) :
    IsQuantumComputable ε (fun _ : BitString N ↦ b) T := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Or.inl ⟨rfl, hε⟩
  · let p₀ : Fin N × Bool × Fin 1 := (⟨0, hN⟩, false, 0)
    let U : ℕ → State N (Fin 1) →ₗᵢ[ℂ] State N (Fin 1) := fun _ ↦ LinearIsometry.id
    have hrun (x : BitString N) (t : ℕ) : run U (ket p₀) x t = ket p₀ := by
      induction t with
      | zero => rfl
      | succ t ih =>
        simp only [run, ih, U, LinearIsometry.id_apply]
        exact phaseOracle_eq_self fun i w ↦ by simp [p₀, ket_ofLp]
    refine ComputesWithin.isQuantumComputable
      (U := U) (ψ₀ := ket p₀) (S := if b then univ else ∅) ⟨norm_ket p₀, fun x ↦ ?_⟩
    rw [hrun, measureProb_ket]; cases b <;> simpa [bitVal] using hε
theorem isQuantumComputable_of_forall_eq {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {f : BooleanFunction N}
    (b : Bool) (hf : ∀ x, f x = b) (T : ℕ) : IsQuantumComputable ε f T :=
  (funext hf : f = fun _ ↦ b) ▸ isQuantumComputable_const hε b T
private noncomputable def ctrlHadamard {N : ℕ} {W : Type*} [Fintype W] :
    State N W →ₗᵢ[ℂ] State N W where
  toFun ψ := WithLp.toLp 2 fun ⟨i, b, w⟩ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
      (ψ.ofLp (i, false, w) + (if b then (-1 : ℂ) else 1) * ψ.ofLp (i, true, w))
  map_add' ψ φ := by ext ⟨i, b, w⟩; simp only [PiLp.add_apply]; ring
  map_smul' c ψ := by
    ext ⟨i, b, w⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun w _ ↦ ?_
    set a := ψ.ofLp (i, false, w); set b := ψ.ofLp (i, true, w)
    have hinv : ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (by norm_num)]
    have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]; ring
    change ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (a + (-1) * b)‖ ^ 2 +
      ‖((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (a + 1 * b)‖ ^ 2 = ‖b‖ ^ 2 + ‖a‖ ^ 2
    rw [norm_mul, norm_mul, mul_pow, mul_pow, hinv, one_mul, neg_one_mul, ← sub_eq_add_neg]
    linarith
private theorem ctrlHadamard_phaseOracle_ctrlHadamard {N : ℕ} {W : Type*} [Fintype W]
    [DecidableEq W] (x : BitString N) (i : Fin N) (b : Bool) (w : W) :
    ctrlHadamard (phaseOracle x (ctrlHadamard (ket (i, b, w)))) = ket (i, xor b (x i), w) := by
  ext ⟨j, c, w'⟩
  have h2 : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
    have h2r : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simpa [Complex.ofReal_mul, Complex.ofReal_inv] using congrArg (fun r : ℝ ↦ (r : ℂ)) h2r
  simp only [ctrlHadamard, phaseOracle_apply, LinearIsometry.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, ket_ofLp, Bool.false_and, Bool.true_and, ↓reduceIte]
  by_cases hjw : j = i ∧ w' = w
  · obtain ⟨rfl, rfl⟩ := hjw
    cases b <;> cases c <;> cases hxi : x j <;>
      simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Bool.xor_false,
        Bool.xor_true, Bool.not_false, Bool.not_true, Prod.mk.injEq, true_and, and_true,
        mul_zero, add_zero, zero_add, mul_one, mul_neg, one_mul] <;>
      (first | linear_combination (2 : ℂ) * h2 | ring)
  · have hne1 : ¬((j, false, w') = (i, b, w)) :=
      fun h ↦ hjw ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
    have hne2 : ¬((j, true, w') = (i, b, w)) :=
      fun h ↦ hjw ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
    have hne3 : ¬((j, c, w') = (i, xor b (x i), w)) :=
      fun h ↦ hjw ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩
    simp [hne1, hne2, hne3]
private noncomputable def permIso {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ).toLinearIsometry
private theorem permIso_ket {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (a : α) :
    permIso σ (ket a) = ket (σ a) := by
  ext b
  change (ket a).ofLp (σ.symm b) = (ket (σ a)).ofLp b; simp [ket_ofLp, σ.symm_apply_eq]
private def storeCtrlPerm {N : ℕ} (j : Fin N) : Equiv.Perm (Fin N × Bool × BitString N) where
  toFun p := (p.1, p.2.2 j, Function.update p.2.2 j p.2.1)
  invFun p := (p.1, p.2.2 j, Function.update p.2.2 j p.2.1)
  left_inv := fun ⟨i, b, w⟩ ↦ by
    simp only [Function.update_self, Prod.mk.injEq, true_and]
    ext k; by_cases hk : k = j <;> simp [hk]
  right_inv := fun ⟨i, b, w⟩ ↦ by
    simp only [Function.update_self, Prod.mk.injEq, true_and]
    ext k; by_cases hk : k = j <;> simp [hk]
private def swapIdxPerm {N : ℕ} (j₁ j₂ : Fin N) : Equiv.Perm (Fin N × Bool × BitString N) :=
  Equiv.prodCongr (Equiv.swap j₁ j₂) (Equiv.refl (Bool × BitString N))
/-- Every total Boolean function `f : BooleanFunction N` is quantum-computable in `N` queries. -/
theorem isQuantumComputable_length {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction N) :
    IsQuantumComputable ε f N := by
  cases N with
  | zero => exact Or.inl ⟨rfl, hε⟩
  | succ m => classical
    have hN : 0 < m + 1 := Nat.succ_pos m
    let π : ℕ → Equiv.Perm (Fin (m + 1) × Bool × BitString (m + 1)) := fun t ↦
      if h0 : t = 0 then Equiv.refl _
      else if ht : t < m + 1 then
        swapIdxPerm ⟨t - 1, by omega⟩ ⟨t, ht⟩ * storeCtrlPerm ⟨t - 1, by omega⟩
      else if t = m + 1 then storeCtrlPerm ⟨m, by omega⟩
      else Equiv.refl _
    let U : ℕ → State (m + 1) (BitString (m + 1)) →ₗᵢ[ℂ]
        State (m + 1) (BitString (m + 1)) := fun t ↦
      if t = 0 then ctrlHadamard
      else if t < m + 1 then ctrlHadamard.comp ((permIso (π t)).comp ctrlHadamard)
      else (permIso (π t)).comp ctrlHadamard
    let wPrefix (x : BitString (m + 1)) (s : ℕ) : BitString (m + 1) :=
      fun j ↦ if j.val < s then x j else false
    let p₀ : Fin (m + 1) × Bool × BitString (m + 1) := (⟨0, hN⟩, false, fun _ ↦ false)
    have hupd (x : BitString (m + 1)) (s : ℕ) (hs : s < m + 1) :
        Function.update (wPrefix x s) ⟨s, hs⟩ (x ⟨s, hs⟩) = wPrefix x (s + 1) := by
      ext j
      by_cases hj : j = ⟨s, hs⟩
      · subst hj; simp [wPrefix]
      · have hne : j.val ≠ s := fun h ↦ hj (Fin.ext h)
        simp only [Function.update_of_ne hj, wPrefix]
        by_cases hlt : j.val < s
        · simp [hlt, show j.val < s + 1 by omega]
        · simp [hlt, show ¬j.val < s + 1 by omega]
    have hstep (x : BitString (m + 1)) : ∀ t (ht : t < m + 1),
        run U (ket p₀) x t = ctrlHadamard (ket (⟨t, ht⟩, false, wPrefix x t)) := by
      intro t ht
      induction t with
      | zero => simp only [run, U, ↓reduceIte, p₀, wPrefix, Nat.not_lt_zero]
      | succ t ih =>
        rw [run, ih (by omega)]
        have hU : U (t + 1) = ctrlHadamard.comp ((permIso (π (t + 1))).comp ctrlHadamard) := by
          simp only [U, Nat.succ_ne_zero, ↓reduceIte, ht]
        rw [hU]
        change ctrlHadamard (permIso (π (t + 1)) (ctrlHadamard (phaseOracle x
          (ctrlHadamard (ket (⟨t, _⟩, false, wPrefix x t)))))) = _
        rw [ctrlHadamard_phaseOracle_ctrlHadamard, Bool.false_xor, permIso_ket]
        simp only [π, Nat.succ_ne_zero, ↓reduceDIte, ht, Nat.add_sub_cancel, Equiv.Perm.mul_apply,
          storeCtrlPerm, Equiv.coe_fn_mk, swapIdxPerm, Equiv.prodCongr_apply, Equiv.coe_refl,
          Prod.map_apply, Equiv.swap_apply_left, id_eq]
        rw [show wPrefix x t ⟨t, by omega⟩ = false by simp [wPrefix], hupd x t (by omega)]
    have hfinal (x : BitString (m + 1)) :
        run U (ket p₀) x (m + 1) = ket (⟨m, by omega⟩, false, x) := by
      rw [run, hstep x m (by omega)]
      have hU : U (m + 1) = (permIso (π (m + 1))).comp ctrlHadamard := by simp [U]
      rw [hU]
      change permIso (π (m + 1)) (ctrlHadamard (phaseOracle x
        (ctrlHadamard (ket (⟨m, _⟩, false, wPrefix x m))))) = _
      rw [ctrlHadamard_phaseOracle_ctrlHadamard, Bool.false_xor, permIso_ket]
      simp only [π, Nat.succ_ne_zero, ↓reduceDIte, lt_irrefl, ↓reduceIte, storeCtrlPerm,
        Equiv.coe_fn_mk]
      rw [show wPrefix x m ⟨m, by omega⟩ = false by simp [wPrefix], hupd x m (by omega),
        show wPrefix x (m + 1) = x by ext j; simp [wPrefix, j.isLt]]
    let S : Finset (Fin (m + 1) × Bool × BitString (m + 1)) := univ.filter fun p ↦ f p.2.2 = true
    refine ComputesWithin.isQuantumComputable (U := U) (ψ₀ := ket p₀) (S := S)
      ⟨norm_ket p₀, fun x ↦ ?_⟩
    rw [hfinal x, measureProb_ket]
    cases hfx : f x <;> simpa [S, bitVal, hfx] using hε
/-- Worst-case quantum query complexity `Q_ε(f)`. -/
noncomputable def queryComplexity {N : ℕ} (ε : ℝ) (f : BooleanFunction N) : ℕ :=
  sInf {T : ℕ | IsQuantumComputable ε f T}
/-- Bounded-error two-sided quantum query complexity `Q_2(f) = Q_{1/3}(f)`. -/
@[expose] noncomputable def boundedQueryComplexity {N : ℕ} (f : BooleanFunction N) : ℕ :=
  queryComplexity (1 / 3) f
theorem exists_isQuantumComputable_queryComplexity {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (f : BooleanFunction N) : IsQuantumComputable ε f (queryComplexity ε f) :=
  Nat.sInf_mem (s := {T : ℕ | IsQuantumComputable ε f T}) ⟨N, isQuantumComputable_length hε f⟩
theorem isQuantumComputable_boundedQueryComplexity {N : ℕ} (f : BooleanFunction N) :
    IsQuantumComputable (1 / 3) f (boundedQueryComplexity f) :=
  exists_isQuantumComputable_queryComplexity (by norm_num) f
theorem IsQuantumComputable.queryComplexity_le {N : ℕ} {ε : ℝ} {f : BooleanFunction N} {T : ℕ}
    (h : IsQuantumComputable ε f T) : queryComplexity ε f ≤ T := Nat.sInf_le h
theorem le_queryComplexity_iff {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {f : BooleanFunction N} {d : ℕ} :
    d ≤ queryComplexity ε f ↔ ∀ T, IsQuantumComputable ε f T → d ≤ T :=
  ⟨fun hd _ hT ↦ hd.trans hT.queryComplexity_le,
    fun h ↦ h _ (exists_isQuantumComputable_queryComplexity hε f)⟩
theorem queryComplexity_le_iff {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {f : BooleanFunction N} {d : ℕ} :
    queryComplexity ε f ≤ d ↔ ∃ T ≤ d, IsQuantumComputable ε f T :=
  ⟨fun hd ↦ ⟨queryComplexity ε f, hd, exists_isQuantumComputable_queryComplexity hε f⟩,
    fun ⟨_, hTd, hT⟩ ↦ hT.queryComplexity_le.trans hTd⟩
theorem queryComplexity_antitone {N : ℕ} {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ ε')
    (f : BooleanFunction N) : queryComplexity ε' f ≤ queryComplexity ε f :=
  ((exists_isQuantumComputable_queryComplexity hε f).mono_err hε').queryComplexity_le
theorem queryComplexity_le_length {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (f : BooleanFunction N) :
    queryComplexity ε f ≤ N := (isQuantumComputable_length hε f).queryComplexity_le
theorem boundedQueryComplexity_le_length {N : ℕ} (f : BooleanFunction N) :
    boundedQueryComplexity f ≤ N := queryComplexity_le_length (by norm_num) f
@[simp] theorem queryComplexity_const {N : ℕ} (ε : ℝ) (b : Bool) :
    queryComplexity ε (fun _ : BitString N ↦ b) = 0 := by
  by_cases hε : 0 ≤ ε
  · exact Nat.eq_zero_of_le_zero (isQuantumComputable_const hε b 0).queryComplexity_le
  · have hempty : {T : ℕ | IsQuantumComputable ε (fun _ : BitString N ↦ b) T} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦ hε h.err_nonneg
    simp [queryComplexity, hempty]
theorem queryComplexity_eq_zero_of_forall_eq {N : ℕ} (ε : ℝ) {f : BooleanFunction N} (b : Bool)
    (hf : ∀ x, f x = b) : queryComplexity ε f = 0 := by
  rw [show f = fun _ ↦ b from funext hf, queryComplexity_const]
@[simp] theorem queryComplexity_zero_vars (ε : ℝ) (f : BooleanFunction 0) :
    queryComplexity ε f = 0 :=
  queryComplexity_eq_zero_of_forall_eq ε (f (fun i ↦ i.elim0)) fun x ↦
    congrArg f (Subsingleton.elim x _)
theorem one_le_queryComplexity_of_ne {N : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    {f : BooleanFunction N} {x y : BitString N} (hxy : f x ≠ f y) :
    1 ≤ queryComplexity ε f := by
  refine (le_queryComplexity_iff hε0).2 fun T hT ↦ ?_
  by_contra hlt
  have hT0 : T = 0 := by omega
  subst hT0
  rcases hT with ⟨rfl, -⟩ | ⟨k, U, ψ₀, S, -, hx⟩
  · exact hxy (congrArg f (Subsingleton.elim x y))
  · have h1 := abs_le.1 (hx x); have h2 := abs_le.1 (hx y)
    simp only [run] at h1 h2
    cases hfx : f x <;> cases hfy : f y <;> simp_all [bitVal] <;> linarith
end Complexity
/-! ### Zero-overhead literal projection reductions -/
section Projection
/-- A literal over `N` Boolean variables: either a constant `Bool` or `x i ^^ neg`. -/
inductive Literal (N : ℕ) : Type
  | const (val : Bool)
  | var (idx : Fin N) (neg : Bool)
  deriving DecidableEq
/-- Evaluate a `Literal N` on `x : BitString N`. -/
def Literal.eval {N : ℕ} : Literal N → BitString N → Bool
  | .const b, _ => b
  | .var i neg, x => xor (x i) neg
@[simp] theorem Literal.eval_const {N : ℕ} (b : Bool) (x : BitString N) :
    (Literal.const b : Literal N).eval x = b := by rfl
@[simp] theorem Literal.eval_var {N : ℕ} (i : Fin N) (neg : Bool) (x : BitString N) :
    (Literal.var i neg).eval x = xor (x i) neg := by rfl
/-- Evaluate a coordinatewise literal projection `σ : Fin M → Literal N` on `x : BitString N`. -/
def evalProjection {M N : ℕ} (σ : Fin M → Literal N) (x : BitString N) : BitString M :=
  fun j ↦ (σ j).eval x
@[simp] theorem evalProjection_apply {M N : ℕ} (σ : Fin M → Literal N) (x : BitString N)
    (j : Fin M) : evalProjection σ x j = (σ j).eval x := by rfl
private def projIdleEmb {M N : ℕ} {W : Type*} (i₀ : Fin N) :
    (Fin M × Bool × W) ↪ Fin N × Bool × (Fin M × Bool × W) where
  toFun q := (i₀, false, q)
  inj' _ _ h := (Prod.mk.inj (Prod.mk.inj h).2).2
private def projQueryFun {M N : ℕ} {W : Type*} (i₀ : Fin N) (σ : Fin M → Literal N)
    (q : Fin M × Bool × W) : Fin N × Bool × (Fin M × Bool × W) :=
  match q.2.1, σ q.1 with
  | true, .var i _ => (i, true, q)
  | _, _ => (i₀, false, q)
private def projQueryEmb {M N : ℕ} {W : Type*} (i₀ : Fin N) (σ : Fin M → Literal N) :
    (Fin M × Bool × W) ↪ Fin N × Bool × (Fin M × Bool × W) where
  toFun := projQueryFun i₀ σ
  inj' q₁ q₂ h := by
    dsimp only [projQueryFun] at h
    cases hc₁ : q₁.2.1 <;> cases hσ₁ : σ q₁.1 <;>
      cases hc₂ : q₂.2.1 <;> cases hσ₂ : σ q₂.1 <;>
      simp only [hc₁, hσ₁, hc₂, hσ₂] at h <;> exact (Prod.mk.inj (Prod.mk.inj h).2).2
private def projPhaseSign {M N : ℕ} (σ : Fin M → Literal N) (j : Fin M) (c : Bool) : ℂ :=
  match c, σ j with
  | true, .const true => -1
  | true, .var _ true => -1
  | _, _ => 1
private theorem projPhaseSign_mul_self {M N : ℕ} (σ : Fin M → Literal N) (j : Fin M) (c : Bool) :
    projPhaseSign σ j c * projPhaseSign σ j c = 1 := by
  dsimp only [projPhaseSign]; cases c; · norm_num
  · cases σ j with | const b => cases b <;> norm_num | var _ neg => cases neg <;> norm_num
private theorem norm_projPhaseSign {M N : ℕ} (σ : Fin M → Literal N) (j : Fin M) (c : Bool) :
    ‖projPhaseSign σ j c‖ = 1 := by
  dsimp only [projPhaseSign]; cases c; · simp
  · cases σ j with | const b => cases b <;> simp | var _ neg => cases neg <;> simp
private noncomputable def projFixPhase {M N : ℕ} {W : Type*} [Fintype W]
    (σ : Fin M → Literal N) : State M W ≃ₗᵢ[ℂ] State M W where
  toFun ψ := WithLp.toLp 2 fun q ↦ projPhaseSign σ q.1 q.2.1 * ψ.ofLp q
  invFun ψ := WithLp.toLp 2 fun q ↦ projPhaseSign σ q.1 q.2.1 * ψ.ofLp q
  map_add' ψ φ := by ext q; simp [mul_add]
  map_smul' c ψ := by ext q; simp [mul_left_comm]
  left_inv ψ := by
    ext ⟨j, c, w⟩
    change projPhaseSign σ j c * (projPhaseSign σ j c * ψ.ofLp (j, c, w)) = ψ.ofLp (j, c, w)
    rw [← mul_assoc, projPhaseSign_mul_self, one_mul]
  right_inv ψ := by
    ext ⟨j, c, w⟩
    change projPhaseSign σ j c * (projPhaseSign σ j c * ψ.ofLp (j, c, w)) = ψ.ofLp (j, c, w)
    rw [← mul_assoc, projPhaseSign_mul_self, one_mul]
  norm_map' ψ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun ⟨j, c, w⟩ _ ↦ ?_
    change ‖projPhaseSign σ j c * ψ.ofLp (j, c, w)‖ ^ 2 = ‖ψ.ofLp (j, c, w)‖ ^ 2
    rw [norm_mul, norm_projPhaseSign, one_mul]
private theorem phaseOracle_projQueryEmb {M N : ℕ} {W : Type*} [Fintype W] (i₀ : Fin N)
    (σ : Fin M → Literal N) (x : BitString N) (ψ : State M W) :
    phaseOracle x (embedState (projQueryEmb i₀ σ) ψ) = embedState (projQueryEmb i₀ σ)
        ((projFixPhase σ).symm (phaseOracle (evalProjection σ x) ψ)) := by
  classical
  ext p
  by_cases hp : ∃ q : Fin M × Bool × W, projQueryEmb i₀ σ q = p
  · obtain ⟨⟨j, c, w⟩, rfl⟩ := hp
    rw [phaseOracle_apply, embedState_apply_image, embedState_apply_image]
    change (if (projQueryFun i₀ σ (j, c, w)).2.1 && x (projQueryFun i₀ σ (j, c, w)).1
        then -1 else 1) * ψ.ofLp (j, c, w) =
      projPhaseSign σ j c * ((if c && (σ j).eval x then -1 else 1) * ψ.ofLp (j, c, w))
    rw [← mul_assoc]; refine congrArg (· * ψ.ofLp (j, c, w)) ?_
    have hmatch (lit : Literal N) (c' : Bool) : (if (match c', lit with
              | true, .var i _ => (i, true, (j, c', w))
              | _, _ => (i₀, false, (j, c', w))).2.1 &&
            x (match c', lit with
              | true, .var i _ => (i, true, (j, c', w))
              | _, _ => (i₀, false, (j, c', w))).1
          then (-1 : ℂ) else 1) =
        (match c', lit with | true, .const true => -1 | true, .var _ true => -1 | _, _ => 1) *
          (if c' && lit.eval x then -1 else 1) := by
      cases c' with
      | false => norm_num
      | true =>
        cases lit with
        | const b => cases b <;> simp
        | var i neg => cases neg <;> cases hx : x i <;> simp [hx]
    exact hmatch (σ j) c
  · rw [phaseOracle_apply, embedState_apply_of_not_mem _ _ (not_exists.1 hp),
      embedState_apply_of_not_mem _ _ (not_exists.1 hp), mul_zero]
theorem ComputesWithinOn.isQuantumComputable_comp_evalProjection {M N : ℕ} {W : Type*} [Fintype W]
    {U : ℕ → State M W →ₗᵢ[ℂ] State M W} {ψ₀ : State M W} {T : ℕ}
    {S : Finset (Fin M × Bool × W)} {ε : ℝ} {P : BitString M → Prop} {h : BooleanFunction M}
    (hc : ComputesWithinOn U ψ₀ T S ε P h) (σ : Fin M → Literal N)
    (hP : ∀ x : BitString N, P (evalProjection σ x)) :
    IsQuantumComputable ε (h ∘ evalProjection σ) T := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hc.2 _ (hP fun _ ↦ false))
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Or.inl ⟨rfl, hε⟩
  · let i₀ : Fin N := ⟨0, hN⟩
    let eIdle := projIdleEmb (M := M) (W := W) i₀; let eQry := projQueryEmb (W := W) i₀ σ
    let targetEmb (t : ℕ) := if t = T then eIdle else eQry
    let U' : ℕ → State N (Fin M × Bool × W) →ₗᵢ[ℂ] State N (Fin M × Bool × W) := fun t ↦
      if t = 0 then transportState eIdle (targetEmb 0) (linearIsometryToEquiv (U 0))
      else transportState eQry (targetEmb t) ((projFixPhase σ).trans (linearIsometryToEquiv (U t)))
    have hrun (x : BitString N) : ∀ t ≤ T, run U' (embedState eIdle ψ₀) x t =
          embedState (targetEmb t) (run U ψ₀ (evalProjection σ x) t) := by
      intro t ht
      induction t with
      | zero => simp [run, U']
      | succ t ih =>
        have htne : t ≠ T := by omega
        simp only [run, ih (by omega), targetEmb, htne, ↓reduceIte, eQry, phaseOracle_projQueryEmb]
        simp only [U', Nat.succ_ne_zero, ↓reduceIte, eQry, transportState_embedState,
          LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
          linearIsometryToEquiv_apply, targetEmb]
    refine ComputesWithin.isQuantumComputable
      (U := U') (ψ₀ := embedState eIdle ψ₀) (S := S.map eIdle)
      ⟨by rw [LinearIsometry.norm_map, hc.1], fun x ↦ ?_⟩
    rw [show run U' (embedState eIdle ψ₀) x T =
        embedState eIdle (run U ψ₀ (evalProjection σ x) T) by
          simpa [targetEmb] using hrun x T le_rfl,
      measureProb_embedState_map]
    exact hc.2 (evalProjection σ x) (hP x)
theorem IsQuantumComputable.comp_evalProjection {M N : ℕ} {ε : ℝ} {h : BooleanFunction M}
    {T : ℕ} (hc : IsQuantumComputable ε h T) (σ : Fin M → Literal N) :
    IsQuantumComputable ε (h ∘ evalProjection σ) T := by
  rcases hc with ⟨rfl, hε⟩ | ⟨k, U, ψ₀, S, hU⟩
  · exact isQuantumComputable_of_forall_eq hε (h fun i ↦ i.elim0)
      (fun x ↦ congrArg h (Subsingleton.elim _ _)) T
  · exact (computesWithin_iff_on_true.1 hU).isQuantumComputable_comp_evalProjection σ
      (fun _ ↦ trivial)
theorem queryComplexity_comp_evalProjection_le {M N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : BooleanFunction M) (σ : Fin M → Literal N) :
    queryComplexity ε (h ∘ evalProjection σ) ≤ queryComplexity ε h :=
  ((exists_isQuantumComputable_queryComplexity hε h).comp_evalProjection σ).queryComplexity_le
theorem boundedQueryComplexity_comp_evalProjection_le {M N : ℕ} (h : BooleanFunction M)
    (σ : Fin M → Literal N) :
    boundedQueryComplexity (h ∘ evalProjection σ) ≤ boundedQueryComplexity h :=
  queryComplexity_comp_evalProjection_le (by norm_num) h σ
end Projection
/-! ### Negative-Weight Spectral Adversary Bound (Høyer–Lee–Špalek) -/

section SpectralAdversary
/-- Spectral norm of a real symmetric matrix (largest absolute eigenvalue). -/
@[expose]
noncomputable def specNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : ℝ :=
  if h : M.IsHermitian then ⨆ i : ι, |h.eigenvalues i| else 0
theorem specNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    0 ≤ specNorm M := by
  unfold specNorm; split_ifs with h
  · rcases isEmpty_or_nonempty ι with hE | hNE
    · simp
    · exact le_ciSup_of_le (f := fun i : ι ↦ |h.eigenvalues i|)
        (Set.finite_range _).bddAbove (Classical.arbitrary ι) (abs_nonneg _)
  · exact le_rfl
@[simp] theorem specNorm_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    specNorm (0 : Matrix ι ι ℝ) = 0 := by
  unfold specNorm
  simp only [Matrix.isHermitian_zero, ↓reduceDIte]
  have hz : ∀ i : ι, |(Matrix.isHermitian_zero (n := ι) (α := ℝ)).eigenvalues i| = 0 := fun i ↦ by
    have h0 : (Matrix.isHermitian_zero (n := ι) (α := ℝ)).eigenvalues i = 0 := by
      have h := (Matrix.isHermitian_zero (n := ι) (α := ℝ)).mulVec_eigenvectorBasis i
      have hne : ((Matrix.isHermitian_zero (n := ι) (α := ℝ)).eigenvectorBasis i :
          EuclideanSpace ℝ ι) ≠ 0 :=
        (Matrix.isHermitian_zero (n := ι) (α := ℝ)).eigenvectorBasis.orthonormal.ne_zero i
      simp only [Matrix.zero_mulVec] at h
      exact (smul_eq_zero.mp h.symm).resolve_right (fun hv ↦ hne (by ext j; exact congrFun hv j))
    simp [h0]
  simp [hz]
private lemma specNorm_le_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i : ι, |hM.eigenvalues i| ≤ c) : specNorm M ≤ c := by
  simp only [specNorm, hM, ↓reduceDIte]
  rcases isEmpty_or_nonempty ι with hE | hNE
  · simpa using hc
  · exact ciSup_le h
private lemma abs_eigenvalue_le_specNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (i : ι) : |hM.eigenvalues i| ≤ specNorm M := by
  simp only [specNorm, hM, ↓reduceDIte]
  exact le_ciSup (f := fun k : ι ↦ |hM.eigenvalues k|) (Set.finite_range _).bddAbove i
private lemma sum_sq_eigenvectorBasis_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x y : ι) :
    ∑ k : ι, (hM.eigenvectorBasis k).ofLp x * (hM.eigenvectorBasis k).ofLp y =
      if x = y then 1 else 0 := by
  have hrep := hM.eigenvectorBasis.sum_repr (EuclideanSpace.single y (1 : ℝ))
  have h1 := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp x) hrep
  have hsingle : (EuclideanSpace.single y (1 : ℝ)).ofLp x = if x = y then 1 else 0 := by
    by_cases h : x = y
    · subst h; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, h]
  rw [hsingle] at h1; simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial] at h1
  simpa [mul_comm] using h1
private lemma isHermitian_entry_eq_sum_eigen {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x y : ι) :
    M x y = ∑ k : ι, hM.eigenvalues k *
      (hM.eigenvectorBasis k).ofLp x * (hM.eigenvectorBasis k).ofLp y := by
  have hrep := hM.eigenvectorBasis.sum_repr (EuclideanSpace.single y (1 : ℝ))
  have hmv := congrArg (fun v : EuclideanSpace ℝ ι ↦ (M *ᵥ v.ofLp) x) hrep
  have hlhs : (M *ᵥ (EuclideanSpace.single y (1 : ℝ)).ofLp) x = M x y := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single y]
    · simp [EuclideanSpace.single]
    · intro z _ hzy; simp [EuclideanSpace.single, hzy]
    · intro h; exact (h (Finset.mem_univ y)).elim
  rw [hlhs] at hmv; rw [← hmv]
  have hvec : (∑ k : ι, (hM.eigenvectorBasis.repr (EuclideanSpace.single y (1 : ℝ))).ofLp k •
      hM.eigenvectorBasis k).ofLp =
      ∑ k : ι, (hM.eigenvectorBasis k).ofLp y • (hM.eigenvectorBasis k).ofLp := by
    ext z
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul,
      OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_single_right, one_mul,
      starRingEnd_apply, star_trivial]
  rw [hvec, Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have heig := congrFun (hM.mulVec_eigenvectorBasis k) x
  simp only [Pi.smul_apply, smul_eq_mul] at heig; rw [heig]; ring
private lemma abs_entry_le_specNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x y : ι) : |M x y| ≤ specNorm M := by
  let e : ι → ι → ℝ := fun k z ↦ (hM.eigenvectorBasis k).ofLp z
  have hrow (z : ι) : ∑ k : ι, e k z ^ 2 = 1 := by
    simpa [e, sq] using sum_sq_eigenvectorBasis_row hM z z
  rw [isHermitian_entry_eq_sum_eigen hM x y]
  calc |∑ k : ι, hM.eigenvalues k * e k x * e k y|
      ≤ ∑ k : ι, |hM.eigenvalues k * e k x * e k y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : ι, specNorm M * ((e k x ^ 2 + e k y ^ 2) / 2) := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul, abs_mul]
        have h1 : |e k x| * |e k y| ≤ (e k x ^ 2 + e k y ^ 2) / 2 := by
          nlinarith [sq_nonneg (|e k x| - |e k y|), sq_abs (e k x), sq_abs (e k y)]
        nlinarith [abs_eigenvalue_le_specNorm hM k, abs_nonneg (hM.eigenvalues k),
          abs_nonneg (e k x), abs_nonneg (e k y)]
    _ = specNorm M * ((∑ k : ι, e k x ^ 2 + ∑ k : ι, e k y ^ 2) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ = specNorm M := by rw [hrow x, hrow y]; ring
private lemma abs_sum_mul_re_inner_le_specNorm {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (v : ι → E) :
    |∑ x : ι, ∑ y : ι, M x y * (⟪v x, v y⟫_ℂ).re| ≤ specNorm M * ∑ x : ι, ‖v x‖ ^ 2 := by
  let e : ι → ι → ℝ := fun k x ↦ (hM.eigenvectorBasis k).ofLp x
  let w : ι → E := fun k ↦ ∑ x : ι, (e k x : ℂ) • v x
  have hwk (k : ι) : ‖w k‖ ^ 2 = ∑ x : ι, ∑ y : ι, e k x * e k y * (⟪v x, v y⟫_ℂ).re := by
    have hc : ⟪w k, w k⟫_ℂ = ((‖w k‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    rw [show ‖w k‖ ^ 2 = (⟪w k, w k⟫_ℂ).re by rw [hc, Complex.ofReal_re]]
    simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hsum_eq : ∑ x : ι, ∑ y : ι, M x y * (⟪v x, v y⟫_ℂ).re =
      ∑ k : ι, hM.eigenvalues k * ‖w k‖ ^ 2 := by
    calc ∑ x : ι, ∑ y : ι, M x y * (⟪v x, v y⟫_ℂ).re
        = ∑ x : ι, ∑ y : ι, ∑ k : ι, hM.eigenvalues k * (e k x * e k y * (⟪v x, v y⟫_ℂ).re) :=
          Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
            rw [isHermitian_entry_eq_sum_eigen hM x y, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ ↦ by dsimp [e]; ring
      _ = ∑ x : ι, ∑ k : ι, ∑ y : ι, hM.eigenvalues k * (e k x * e k y * (⟪v x, v y⟫_ℂ).re) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : ι, ∑ x : ι, ∑ y : ι, hM.eigenvalues k * (e k x * e k y * (⟪v x, v y⟫_ℂ).re) :=
          Finset.sum_comm
      _ = ∑ k : ι, hM.eigenvalues k * ‖w k‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
          rw [hwk k, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
  have hparseval : ∑ k : ι, ‖w k‖ ^ 2 = ∑ x : ι, ‖v x‖ ^ 2 := by
    simp_rw [hwk]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
    have hrow (y : ι) : ∑ k : ι, e k x * e k y * (⟪v x, v y⟫_ℂ).re =
        (if x = y then 1 else 0) * (⟪v x, v y⟫_ℂ).re := by
      rw [← Finset.sum_mul, sum_sq_eigenvectorBasis_row hM x y]
    simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hc : ⟪v x, v x⟫_ℂ = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    rw [hc, Complex.ofReal_re]
  rw [hsum_eq, ← hparseval, Finset.mul_sum]
  calc |∑ k : ι, hM.eigenvalues k * ‖w k‖ ^ 2|
      ≤ ∑ k : ι, |hM.eigenvalues k * ‖w k‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : ι, |hM.eigenvalues k| * ‖w k‖ ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w k‖)]
    _ ≤ ∑ k : ι, specNorm M * ‖w k‖ ^ 2 := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (abs_eigenvalue_le_specNorm hM k) (sq_nonneg _)
private lemma exists_unit_vec_specNorm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    ∃ u : ι → ℝ, ∑ x : ι, u x ^ 2 = 1 ∧ |∑ x : ι, ∑ y : ι, M x y * u x * u y| = specNorm M := by
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k : ι ↦ |hM.eigenvalues k|)
    Finset.univ_nonempty
  refine ⟨fun x ↦ (hM.eigenvectorBasis k₀).ofLp x, ?_, ?_⟩
  · have hsq : ‖hM.eigenvectorBasis k₀‖ ^ 2 = 1 := by
      rw [hM.eigenvectorBasis.orthonormal.1 k₀, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [Real.norm_eq_abs, sq_abs] using hsq
  · have heig : ∀ y : ι, ∑ x : ι, M y x * (hM.eigenvectorBasis k₀).ofLp x =
        hM.eigenvalues k₀ * (hM.eigenvectorBasis k₀).ofLp y := fun y ↦ by
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun (hM.mulVec_eigenvectorBasis k₀) y
    have hquad : ∑ x : ι, ∑ y : ι,
        M x y * (hM.eigenvectorBasis k₀).ofLp x * (hM.eigenvectorBasis k₀).ofLp y =
        hM.eigenvalues k₀ := by
      have h1 : ∀ x : ι, ∑ y : ι,
          M x y * (hM.eigenvectorBasis k₀).ofLp x * (hM.eigenvectorBasis k₀).ofLp y =
          (hM.eigenvectorBasis k₀).ofLp x *
            (∑ y : ι, M x y * (hM.eigenvectorBasis k₀).ofLp y) := fun x ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
      simp_rw [h1, heig, ← mul_assoc, mul_comm ((hM.eigenvectorBasis k₀).ofLp _), mul_assoc,
        ← Finset.mul_sum]
      have hsq : ∑ x : ι,
          (hM.eigenvectorBasis k₀).ofLp x * (hM.eigenvectorBasis k₀).ofLp x = 1 := by
        have h := EuclideanSpace.norm_sq_eq (hM.eigenvectorBasis k₀)
        rw [hM.eigenvectorBasis.orthonormal.1 k₀, one_pow] at h
        simpa [Real.norm_eq_abs, sq_abs, sq] using h.symm
      rw [hsq, mul_one]
    rw [hquad]; exact le_antisymm (abs_eigenvalue_le_specNorm hM k₀)
      (specNorm_le_of_isHermitian hM (abs_nonneg _) fun i ↦ hk₀ i (Finset.mem_univ i))
/-- Coordinate difference mask `Γ ∘ Δ_i` keeping entries `(x, y)` with `x i ≠ y i`. -/
@[expose] def diffMatrix {N : ℕ} (i : Fin N) (Γ : Matrix (BitString N) (BitString N) ℝ) :
    Matrix (BitString N) (BitString N) ℝ :=
  Matrix.of fun x y ↦ if x i ≠ y i then Γ x y else 0
private lemma isHermitian_diffMatrix {N : ℕ} (i : Fin N)
    {Γ : Matrix (BitString N) (BitString N) ℝ} (hΓ : Γ.IsHermitian) :
    (diffMatrix i Γ).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, diffMatrix, Matrix.of_apply, star_trivial]
  by_cases h : x i = y i
  · simp [h]
  · simp only [ne_eq, h, Ne.symm h, not_false_eq_true, ↓reduceIte]
    simpa using congrFun (congrFun hΓ.eq x) y
/-- Admissibility predicate for an adversary matrix `Γ` on `(P, f)`. -/
@[expose] def IsAdversaryMatrix {N : ℕ} {α : Type*} (P : BitString N → Prop)
    (f : BitString N → α) (Γ : Matrix (BitString N) (BitString N) ℝ) : Prop :=
  Γ.IsHermitian ∧ ∀ x y, Γ x y ≠ 0 → P x ∧ P y ∧ f x ≠ f y
/-- Høyer–Lee–Špalek negative-weight adversary bound `ADV±(P, f)`. -/
noncomputable def generalAdversary {N : ℕ} {α : Type*} (P : BitString N → Prop)
    (f : BitString N → α) : ℝ :=
  sSup {r : ℝ | r = 0 ∨ ∃ Γ : Matrix (BitString N) (BitString N) ℝ,
    IsAdversaryMatrix P f Γ ∧ (∀ i : Fin N, specNorm (diffMatrix i Γ) ≤ 1) ∧ r = specNorm Γ}
private lemma bddAbove_generalAdversary_set {N : ℕ} {α : Type*} (P : BitString N → Prop)
    (f : BitString N → α) :
    BddAbove {r : ℝ | r = 0 ∨ ∃ Γ : Matrix (BitString N) (BitString N) ℝ,
      IsAdversaryMatrix P f Γ ∧ (∀ i : Fin N, specNorm (diffMatrix i Γ) ≤ 1) ∧ r = specNorm Γ} := by
  refine ⟨(Fintype.card (BitString N) : ℝ), ?_⟩
  rintro r (rfl | ⟨Γ, ⟨hΓ_herm, hΓ_supp⟩, hΓ_diff, rfl⟩)
  · positivity
  · obtain ⟨u, hu_sq, hu_val⟩ := exists_unit_vec_specNorm hΓ_herm
    rw [← hu_val]
    have hent (x y : BitString N) : |Γ x y| ≤ 1 := by
      by_cases h0 : Γ x y = 0
      · simp [h0]
      · have hne : x ≠ y := fun h ↦ (hΓ_supp x y h0).2.2 (congrArg f h)
        obtain ⟨i, hi⟩ : ∃ i : Fin N, x i ≠ y i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        simpa [diffMatrix, hi] using
          (abs_entry_le_specNorm (isHermitian_diffMatrix i hΓ_herm) x y).trans (hΓ_diff i)
    have h1 : (∑ x : BitString N, |u x|) ^ 2 ≤ (Fintype.card (BitString N) : ℝ) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BitString N))
        (fun x ↦ |u x|) (fun _ ↦ (1 : ℝ))
      simpa [sq_abs, hu_sq] using hcs
    calc
      |∑ x : BitString N, ∑ y : BitString N, Γ x y * u x * u y|
          ≤ ∑ x : BitString N, ∑ y : BitString N, |Γ x y * u x * u y| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ x : BitString N, ∑ y : BitString N, |u x| * |u y| := by
            refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
            rw [abs_mul, abs_mul, mul_assoc]
            exact (mul_le_mul_of_nonneg_right (hent x y) (mul_nonneg (abs_nonneg _)
              (abs_nonneg _))).trans_eq (one_mul _)
      _ = (∑ x : BitString N, |u x|) ^ 2 := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      _ ≤ (Fintype.card (BitString N) : ℝ) := h1
theorem generalAdversary_nonneg {N : ℕ} {α : Type*} (P : BitString N → Prop)
    (f : BitString N → α) : 0 ≤ generalAdversary P f :=
  le_csSup (bddAbove_generalAdversary_set P f) (Or.inl rfl)
theorem generalAdversary_le_iff {N : ℕ} {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} {c : ℝ} (hc : 0 ≤ c) :
    generalAdversary P f ≤ c ↔ ∀ Γ : Matrix (BitString N) (BitString N) ℝ,
        IsAdversaryMatrix P f Γ → (∀ i : Fin N, specNorm (diffMatrix i Γ) ≤ 1) →
          specNorm Γ ≤ c := by
  constructor
  · intro h Γ hΓ hdiff
    exact (le_csSup (bddAbove_generalAdversary_set P f) (Or.inr ⟨Γ, hΓ, hdiff, rfl⟩)).trans h
  · intro h
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro r (rfl | ⟨Γ, hΓ, hdiff, rfl⟩); exacts [hc, h Γ hΓ hdiff]
theorem generalAdversary_eq_zero_of_subsingleton {N : ℕ} {α : Type*} {P : BitString N → Prop}
    {f : BitString N → α} (hf : ∀ x y, P x → P y → f x = f y) :
    generalAdversary P f = 0 := by
  refine le_antisymm ((generalAdversary_le_iff le_rfl).2 fun Γ ⟨_, hΓ⟩ _ ↦ ?_)
    (generalAdversary_nonneg P f)
  have h0 : Γ = 0 := Matrix.ext fun x y ↦ Classical.byContradiction fun hne ↦
    let ⟨hx, hy, hneq⟩ := hΓ x y hne; hneq (hf x y hx hy)
  simp [h0]
@[simp] theorem generalAdversary_zero_vars {α : Type*} (P : BitString 0 → Prop)
    (f : BitString 0 → α) : generalAdversary P f = 0 :=
  generalAdversary_eq_zero_of_subsingleton fun x y _ _ ↦ congrArg f (Subsingleton.elim x y)
private theorem one_sub_mul_specNorm_le_boolean {N : ℕ} {W : Type*} [Fintype W]
    (U : ℕ → State N W →ₗᵢ[ℂ] State N W) {ψ₀ : State N W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S : Finset (Fin N × Bool × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    {P : BitString N → Prop} {f : BooleanFunction N}
    (htrue : ∀ x, P x → f x = true → 1 - ε ≤ measureProb (run U ψ₀ x T) S)
    (hfalse : ∀ x, P x → f x = false → measureProb (run U ψ₀ x T) S ≤ ε)
    {Γ : Matrix (BitString N) (BitString N) ℝ} (hΓ : IsAdversaryMatrix P f Γ)
    (hdiff : ∀ i : Fin N, specNorm (diffMatrix i Γ) ≤ 1) :
    (1 - 2 * √(ε * (1 - ε))) * specNorm Γ ≤ 2 * (T : ℝ) := by
  classical
  obtain ⟨u, hu_sq, hu_val⟩ := exists_unit_vec_specNorm hΓ.1
  let prog (t : ℕ) : ℝ := ∑ x : BitString N, ∑ y : BitString N,
      Γ x y * u x * u y * (⟪run U ψ₀ x t, run U ψ₀ y t⟫_ℂ).re
  have hprog0 : |prog 0| = specNorm Γ := by
    have hinner : ∀ x y : BitString N, (⟪run U ψ₀ x 0, run U ψ₀ y 0⟫_ℂ).re = 1 := fun x y ↦ by
      simp only [run]
      have h : ⟪U 0 ψ₀, U 0 ψ₀⟫_ℂ = (‖U 0 ψ₀‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (U 0 ψ₀)
      rw [(U 0).norm_map, hψ₀] at h; rw [h]; simp
    simpa [prog, hinner] using hu_val
  have hstep (t : ℕ) : |prog (t + 1) - prog t| ≤ 2 := by
    let slice (i : Fin N) (x : BitString N) : EuclideanSpace ℂ W :=
      WithLp.toLp 2 fun w : W ↦ (run U ψ₀ x t).ofLp (i, true, w)
    have hdiff_inner (x y : BitString N) : (⟪run U ψ₀ x (t + 1), run U ψ₀ y (t + 1)⟫_ℂ).re -
          (⟪run U ψ₀ x t, run U ψ₀ y t⟫_ℂ).re =
        -2 * ∑ i : Fin N, if x i ≠ y i then (⟪slice i x, slice i y⟫_ℂ).re else 0 := by
      simp only [run, LinearIsometry.inner_map_map (U (t + 1))]
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, phaseOracle_apply, Complex.re_sum,
        ← Finset.sum_sub_distrib, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_bool]
      have hfz : ∑ w : W,
          ((((if false && y i then (-1 : ℂ) else 1) * (run U ψ₀ y t).ofLp (i, false, w)) *
            star ((if false && x i then (-1 : ℂ) else 1) * (run U ψ₀ x t).ofLp (i, false, w))).re -
           ((run U ψ₀ y t).ofLp (i, false, w) *
            star ((run U ψ₀ x t).ofLp (i, false, w))).re) = 0 := by simp
      rw [hfz, add_zero]
      by_cases hxy : x i ≠ y i
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hxy).elim, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Finset.mul_sum, slice]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        cases hxi : x i <;> cases hyi : y i <;> simp_all <;> ring
      · push Not at hxy
        rw [ite_eq_right_iff.mpr fun h ↦ (h hxy).elim, mul_zero]
        refine Finset.sum_eq_zero fun w _ ↦ by cases hy : y i <;> simp [hxy, hy]
    have hprog_diff : prog (t + 1) - prog t =
        -2 * ∑ i : Fin N, ∑ x : BitString N, ∑ y : BitString N,
          diffMatrix i Γ x y * (⟪(u x : ℂ) • slice i x, (u y : ℂ) • slice i y⟫_ℂ).re := by
      simp only [prog, ← Finset.sum_sub_distrib, ← mul_sub, hdiff_inner]
      trans ∑ i : Fin N, ∑ x : BitString N, ∑ y : BitString N,
          (-2 : ℝ) * (if x i ≠ y i then Γ x y * u x * u y * (⟪slice i x, slice i y⟫_ℂ).re else 0)
      · trans ∑ x : BitString N, ∑ i : Fin N, ∑ y : BitString N,
            (-2 : ℝ) * (if x i ≠ y i then Γ x y * u x * u y * (⟪slice i x, slice i y⟫_ℂ).re else 0)
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        · exact Finset.sum_comm
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [diffMatrix, Matrix.of_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          ← mul_assoc (u x : ℂ), ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        split_ifs <;> ring
    rw [hprog_diff, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum_le : |∑ i : Fin N, ∑ x : BitString N, ∑ y : BitString N,
        diffMatrix i Γ x y * (⟪(u x : ℂ) • slice i x, (u y : ℂ) • slice i y⟫_ℂ).re| ≤ 1 := by
      calc _ ≤ ∑ i : Fin N, specNorm (diffMatrix i Γ) *
              ∑ x : BitString N, ‖(u x : ℂ) • slice i x‖ ^ 2 :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
                abs_sum_mul_re_inner_le_specNorm (isHermitian_diffMatrix i hΓ.1) _)
        _ ≤ ∑ i : Fin N, ∑ x : BitString N, u x ^ 2 * ‖slice i x‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hnorm_eq (x : BitString N) : ‖(u x : ℂ) • slice i x‖ ^ 2 =
                u x ^ 2 * ‖slice i x‖ ^ 2 := by
              rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            simp_rw [hnorm_eq]
            have hnn : 0 ≤ ∑ x : BitString N, u x ^ 2 * ‖slice i x‖ ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
            nlinarith [hdiff i]
        _ = ∑ x : BitString N, u x ^ 2 * ∑ i : Fin N, ‖slice i x‖ ^ 2 := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ x : BitString N, u x ^ 2 * 1 := by
            refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            have htot : ‖run U ψ₀ x t‖ ^ 2 = 1 := by rw [norm_run, hψ₀, one_pow]
            rw [EuclideanSpace.norm_sq_eq] at htot; rw [← htot, Fintype.sum_prod_type]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Fintype.sum_prod_type, Fintype.sum_bool, EuclideanSpace.norm_sq_eq]
            linarith [Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) ↦
              sq_nonneg ‖(run U ψ₀ x t).ofLp (i, false, w)‖]
        _ = 1 := by simp [hu_sq]
    linarith
  have htelesc : ∀ t : ℕ, |prog t - prog 0| ≤ 2 * (t : ℝ) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      have htri : |prog (t + 1) - prog 0| ≤ |prog (t + 1) - prog t| + |prog t - prog 0| := by
        simpa [sub_add_sub_cancel] using abs_add_le (prog (t + 1) - prog t) (prog t - prog 0)
      push_cast; linarith [hstep t]
  have hprogT : |prog T| ≤ 2 * √(ε * (1 - ε)) * specNorm Γ := by
    let pS (x : BitString N) : State N W :=
      WithLp.toLp 2 fun q ↦ if q ∈ S then (run U ψ₀ x T).ofLp q else 0
    let pC (x : BitString N) : State N W :=
      WithLp.toLp 2 fun q ↦ if q ∈ S then 0 else (run U ψ₀ x T).ofLp q
    have hpS_norm (x : BitString N) : ‖pS x‖ ^ 2 = measureProb (run U ψ₀ x T) S := by
      rw [EuclideanSpace.norm_sq_eq, measureProb]
      change ∑ q : Fin N × Bool × W, ‖(if q ∈ S then (run U ψ₀ x T).ofLp q else 0 : ℂ)‖ ^ 2 = _
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q ↦ q ∈ S)]
      have h2 : ∑ q ∈ Finset.univ.filter (fun q ↦ q ∉ S),
          ‖(if q ∈ S then (run U ψ₀ x T).ofLp q else 0 : ℂ)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2]
      rw [h2, add_zero, show Finset.univ.filter (fun q ↦ q ∈ S) = S by ext q; simp]
      exact Finset.sum_congr rfl fun q hq ↦ by simp [hq]
    have hpC_norm (x : BitString N) : ‖pC x‖ ^ 2 = 1 - measureProb (run U ψ₀ x T) S := by
      have hsum : ‖pS x‖ ^ 2 + ‖pC x‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
        have htot : ‖run U ψ₀ x T‖ ^ 2 = 1 := by rw [norm_run, hψ₀, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at htot; rw [← htot]
        exact Finset.sum_congr rfl fun q _ ↦ by by_cases hq : q ∈ S <;> simp [pS, pC, hq]
      linarith [hpS_norm x]
    have hinner_split (x y : BitString N) :
        (⟪run U ψ₀ x T, run U ψ₀ y T⟫_ℂ).re = (⟪pS x, pS y⟫_ℂ).re + (⟪pC x, pC y⟫_ℂ).re := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by by_cases hq : q ∈ S <;> simp [pS, pC, hq]
    rcases eq_or_lt_of_le hε0 with rfl | hε_pos
    · have hprogT0 : prog T = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases h0 : Γ x y = 0
        · simp [h0]
        · obtain ⟨hxP, hyP, hneq⟩ := hΓ.2 x y h0
          rw [hinner_split]
          have hzero : (⟪pS x, pS y⟫_ℂ).re + (⟪pC x, pC y⟫_ℂ).re = 0 := by
            cases hfx : f x <;> cases hfy : f y
            · exact (hneq (hfx.trans hfy.symm)).elim
            · have hx0 : pS x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
                (le_antisymm (by rw [hpS_norm]; exact hfalse x hxP hfx) (sq_nonneg _)))
              have hy0 : pC y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
                (le_antisymm (by rw [hpC_norm]; linarith [htrue y hyP hfy]) (sq_nonneg _)))
              simp [hx0, hy0]
            · have hx0 : pC x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
                (le_antisymm (by rw [hpC_norm]; linarith [htrue x hxP hfx]) (sq_nonneg _)))
              have hy0 : pS y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
                (le_antisymm (by rw [hpS_norm]; exact hfalse y hyP hfy) (sq_nonneg _)))
              simp [hx0, hy0]
            · exact (hneq (hfx.trans hfy.symm)).elim
          rw [hzero, mul_zero]
      simp [hprogT0]
    · have h1ε_pos : 0 < 1 - ε := by linarith
      set r : ℝ := Real.sqrt ((1 - ε) / ε)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos h1ε_pos hε_pos)
      have hr_sq : r ^ 2 = (1 - ε) / ε := Real.sq_sqrt (div_pos h1ε_pos hε_pos).le
      set c : ℝ := Real.sqrt r; have hc_pos : 0 < c := Real.sqrt_pos.mpr hr_pos
      have hc_sq : c ^ 2 = r := Real.sq_sqrt hr_pos.le
      let a (x : BitString N) : ℝ := if P x then (if f x then c⁻¹ * u x else c * u x) else 0
      let b (x : BitString N) : ℝ := if P x then (if f x then c * u x else c⁻¹ * u x) else 0
      have hab_eq (x y : BitString N) (h0 : Γ x y ≠ 0) :
          a x * a y = u x * u y ∧ b x * b y = u x * u y := by
        obtain ⟨hxP, hyP, hneq⟩ := hΓ.2 x y h0
        cases hfx : f x <;> cases hfy : f y
        · exact (hneq (hfx.trans hfy.symm)).elim
        · simp only [a, b, hxP, hyP, hfx, hfy, ↓reduceIte, Bool.false_eq_true]
          exact ⟨by field_simp [hc_pos.ne'], by field_simp [hc_pos.ne']⟩
        · simp only [a, b, hxP, hyP, hfx, hfy, ↓reduceIte, Bool.false_eq_true]
          exact ⟨by field_simp [hc_pos.ne'], by field_simp [hc_pos.ne']⟩
        · exact (hneq (hfx.trans hfy.symm)).elim
      have hprogT_split : prog T = (∑ x : BitString N, ∑ y : BitString N,
            Γ x y * (⟪(a x : ℂ) • pS x, (a y : ℂ) • pS y⟫_ℂ).re) +
          (∑ x : BitString N, ∑ y : BitString N,
            Γ x y * (⟪(b x : ℂ) • pC x, (b y : ℂ) • pC y⟫_ℂ).re) := by
        simp only [prog, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases h0 : Γ x y = 0
        · simp [h0]
        · obtain ⟨ha, hb⟩ := hab_eq x y h0
          simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
            ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero, hinner_split]
          linear_combination -(Γ x y * (⟪pS x, pS y⟫_ℂ).re) * ha -
            (Γ x y * (⟪pC x, pC y⟫_ℂ).re) * hb
      have hS_bd := abs_sum_mul_re_inner_le_specNorm hΓ.1 (fun x ↦ (a x : ℂ) • pS x)
      have hC_bd := abs_sum_mul_re_inner_le_specNorm hΓ.1 (fun x ↦ (b x : ℂ) • pC x)
      have hsum_bd : (∑ x : BitString N, ‖(a x : ℂ) • pS x‖ ^ 2) +
            (∑ x : BitString N, ‖(b x : ℂ) • pC x‖ ^ 2) ≤ 2 * √(ε * (1 - ε)) := by
        rw [← Finset.sum_add_distrib]
        have hpt (x : BitString N) :
            ‖(a x : ℂ) • pS x‖ ^ 2 + ‖(b x : ℂ) • pC x‖ ^ 2 ≤ 2 * √(ε * (1 - ε)) * u x ^ 2 := by
          rw [norm_smul, norm_smul, mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hpS_norm, hpC_norm]
          by_cases hxP : P x
          · have hr1 : 1 ≤ r :=
              (Real.sqrt_one ▸ Real.sqrt_le_sqrt ((one_le_div hε_pos).mpr (by linarith)))
            have hrinv_le : r⁻¹ ≤ r := by rw [inv_le_iff_one_le_mul₀ hr_pos, ← sq]; nlinarith
            have hcomb : r⁻¹ * (1 - ε) + r * ε = 2 * √(ε * (1 - ε)) := by
              have hprod : (r⁻¹ * (1 - ε) + r * ε) ^ 2 = (2 * √(ε * (1 - ε))) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by positivity), add_sq, mul_pow, mul_pow, inv_pow, hr_sq]
                field_simp [hε_pos.ne', h1ε_pos.ne']; ring
              nlinarith [Real.sqrt_nonneg (ε * (1 - ε)),
                show 0 ≤ r⁻¹ * (1 - ε) + r * ε by positivity]
            cases hfx : f x
            · have hp_le := hfalse x hxP hfx
              simp only [a, b, hxP, hfx, ↓reduceIte, Bool.false_eq_true, mul_pow, inv_pow, hc_sq]
              have hle : r * measureProb (run U ψ₀ x T) S +
                  r⁻¹ * (1 - measureProb (run U ψ₀ x T) S) ≤ r * ε + r⁻¹ * (1 - ε) := by nlinarith
              have heq : r * u x ^ 2 * measureProb (run U ψ₀ x T) S +
                  r⁻¹ * u x ^ 2 * (1 - measureProb (run U ψ₀ x T) S) =
                  (r * measureProb (run U ψ₀ x T) S +
                    r⁻¹ * (1 - measureProb (run U ψ₀ x T) S)) * u x ^ 2 := by ring
              rw [heq]; nlinarith [sq_nonneg (u x)]
            · have hp_ge := htrue x hxP hfx
              simp only [a, b, hxP, hfx, ↓reduceIte, mul_pow, inv_pow, hc_sq]
              have hle : r⁻¹ * measureProb (run U ψ₀ x T) S +
                  r * (1 - measureProb (run U ψ₀ x T) S) ≤ r⁻¹ * (1 - ε) + r * ε := by nlinarith
              have heq : r⁻¹ * u x ^ 2 * measureProb (run U ψ₀ x T) S +
                  r * u x ^ 2 * (1 - measureProb (run U ψ₀ x T) S) =
                  (r⁻¹ * measureProb (run U ψ₀ x T) S +
                    r * (1 - measureProb (run U ψ₀ x T) S)) * u x ^ 2 := by ring
              rw [heq]; nlinarith [sq_nonneg (u x)]
          · simp only [a, b, hxP, ↓reduceIte, zero_pow two_ne_zero, zero_mul, add_zero]; positivity
        calc ∑ x : BitString N, (‖(a x : ℂ) • pS x‖ ^ 2 + ‖(b x : ℂ) • pC x‖ ^ 2)
            ≤ ∑ x : BitString N, 2 * √(ε * (1 - ε)) * u x ^ 2 :=
              Finset.sum_le_sum fun x _ ↦ hpt x
          _ = 2 * √(ε * (1 - ε)) := by rw [← Finset.mul_sum, hu_sq, mul_one]
      rw [hprogT_split]
      have htri := abs_add_le
        (∑ x : BitString N, ∑ y : BitString N, Γ x y * (⟪(a x : ℂ) • pS x, (a y : ℂ) • pS y⟫_ℂ).re)
        (∑ x : BitString N, ∑ y : BitString N, Γ x y * (⟪(b x : ℂ) • pC x, (b y : ℂ) • pC y⟫_ℂ).re)
      nlinarith [specNorm_nonneg Γ]
  have hsub : |prog 0| - |prog T| ≤ |prog T - prog 0| := by
    have h := abs_sub_abs_le_abs_sub (prog 0) (prog T); rw [abs_sub_comm] at h; exact h
  linarith [htelesc T]
/-- **Negative-weight adversary lower bound on `Q_ε(f)`** (Høyer–Lee–Špalek 2007, Theorem 2). -/
theorem one_sub_mul_generalAdversary_le_two_mul_queryComplexity {N : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1) (f : BooleanFunction N) :
    (1 - 2 * √(ε * (1 - ε))) * generalAdversary (fun _ ↦ True) f ≤
      2 * (queryComplexity ε f : ℝ) := by
  rcases exists_isQuantumComputable_queryComplexity hε0 f with ⟨rfl, -⟩ | ⟨k, U, ψ₀, S, hψ, hx⟩
  · simp
  · have hcoef_nn : 0 ≤ 1 - 2 * √(ε * (1 - ε)) := by
      have hsr : √(ε * (1 - ε)) ≤ 1 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by nlinarith⟩
      linarith
    rcases eq_or_lt_of_le hcoef_nn with hc0 | hc_pos
    · rw [← hc0, zero_mul]; positivity
    · rw [← le_div_iff₀' hc_pos]
      refine (generalAdversary_le_iff (by positivity)).2 fun Γ hΓ hdiff ↦ ?_
      rw [le_div_iff₀' hc_pos]
      refine one_sub_mul_specNorm_le_boolean U hψ (queryComplexity ε f) S hε0 hε (fun x _ hfx ↦ by
          have h := (abs_le.1 (hx x)).1; simp only [hfx, bitVal_true] at h; linarith)
        (fun x _ hfx ↦ by
          have h := (abs_le.1 (hx x)).2; simp only [hfx, bitVal_false, sub_zero] at h; exact h)
        hΓ hdiff
/-- **Negative-weight adversary lower bound on `Q_2(f)`**: `ADV±(f) ≤ 36 · Q_2(f)`. -/
theorem generalAdversary_le_thirty_six_mul_boundedQueryComplexity {N : ℕ} (f : BooleanFunction N) :
    generalAdversary (fun _ ↦ True) f ≤ 36 * (boundedQueryComplexity f : ℝ) := by
  have hadv := one_sub_mul_generalAdversary_le_two_mul_queryComplexity
    (ε := 1 / 3) (by norm_num) (by norm_num) f
  have hsqrt : √((1 / 3 : ℝ) * (1 - 1 / 3)) ≤ 17 / 36 :=
    (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hnn := generalAdversary_nonneg (fun _ ↦ True) f
  change (1 - 2 * √((1 / 3 : ℝ) * (1 - 1 / 3))) * generalAdversary (fun _ ↦ True) f ≤
    2 * (boundedQueryComplexity f : ℝ) at hadv
  nlinarith
end SpectralAdversary

/-! ### Disjunction Lower Bound via Polynomial Method and Divided Differences -/

section DisjunctionLowerBound
/-- The `N`-variable Boolean disjunction `OR_N(x) = true ↔ ∃ i, x i = true`. -/
def orBool (N : ℕ) : BooleanFunction N := fun x ↦ decide (∃ i : Fin N, x i = true)
theorem orBool_eq_true_iff {N : ℕ} (x : BitString N) :
    orBool N x = true ↔ ∃ i : Fin N, x i = true := by simp [orBool]
theorem orBool_eq_false_iff {N : ℕ} (x : BitString N) :
    orBool N x = false ↔ ∀ i : Fin N, x i = false := by
  rw [Bool.eq_false_iff, ne_eq, orBool_eq_true_iff]; push Not; simp
private def node4 : ℕ → ℕ
  | 0 => 0
  | r + 1 => 1 + 4 * r ^ 2
private lemma strictMono_node4 : StrictMono node4 := by
  intro i j hij
  cases i with
  | zero => cases j with | zero => omega | succ r => simp only [node4]; omega
  | succ r₁ =>
    cases j with
    | zero => omega
    | succ r₂ =>
      simp only [node4]
      have hsq : r₁ ^ 2 < r₂ ^ 2 := Nat.pow_lt_pow_left (Nat.succ_lt_succ_iff.mp hij) (by decide)
      omega
private noncomputable def weight4 (d i : ℕ) : ℝ :=
  (∏ j ∈ (Finset.range (d + 2)).erase i, ((node4 i : ℝ) - (node4 j : ℝ)))⁻¹
private lemma weight4_ne_zero (d : ℕ) {i : ℕ} : weight4 d i ≠ 0 := by
  rw [weight4]
  refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_)
  exact sub_ne_zero.mpr (Nat.cast_injective.ne (strictMono_node4.injective.ne
    (Finset.mem_erase.mp hj).1.symm))
private lemma sum_weight4_mul_eval_eq_zero (d : ℕ) {Q : Polynomial ℝ} (hQ : Q.degree ≤ d) :
    (∑ i ∈ Finset.range (d + 2), weight4 d i * Q.eval (node4 i : ℝ)) = 0 := by
  let s : Finset ℕ := Finset.range (d + 2)
  have hinj : Set.InjOn (fun i : ℕ ↦ (node4 i : ℝ)) s :=
    (Nat.cast_injective.comp strictMono_node4.injective).injOn
  have hdeg_lt_s : Q.degree < s.card := by
    rw [Finset.card_range]
    exact hQ.trans_lt (by exact_mod_cast Nat.lt_add_of_pos_right (by decide : 0 < 2))
  have hcoeff0 : Q.coeff (s.card - 1) = 0 := by
    apply Polynomial.coeff_eq_zero_of_degree_lt
    rw [Finset.card_range]; exact hQ.trans_lt (by exact_mod_cast Nat.lt_succ_self d)
  have hlag := Lagrange.coeff_eq_sum hinj hdeg_lt_s; rw [hcoeff0] at hlag; rw [hlag]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weight4, div_eq_inv_mul]
private lemma inv_abs_weight4_zero (d : ℕ) :
    |weight4 d 0|⁻¹ = ∏ r ∈ Finset.range d, (4 * ((r + 1 : ℕ) : ℝ) ^ 2 + 1) := by
  rw [weight4, abs_inv, inv_inv, Finset.abs_prod]
  have h1 : (Finset.range (d + 2)).erase 0 =
      (Finset.range (d + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k; cases k with | zero => simp | succ m => simp
  rw [h1, Finset.prod_map, Finset.prod_range_succ']
  simp only [Function.Embedding.coeFn_mk, node4, Nat.cast_zero, zero_sub, abs_neg, Nat.cast_add,
    Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zero_pow two_ne_zero, mul_zero,
    add_zero, abs_one, mul_one]
  refine Finset.prod_congr rfl fun r _ ↦ by rw [abs_of_pos (by positivity)]; ring
private lemma inv_abs_weight4_one (d : ℕ) :
    |weight4 d 1|⁻¹ = ∏ r ∈ Finset.range d, (4 * ((r + 1 : ℕ) : ℝ) ^ 2) := by
  rw [weight4, abs_inv, inv_inv, Finset.abs_prod]
  have hmem0 : 0 ∈ (Finset.range (d + 2)).erase 1 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.mul_prod_erase _ _ hmem0, show |(node4 1 : ℝ) - (node4 0 : ℝ)| = 1 by simp [node4],
    one_mul]
  have hrest : ((Finset.range (d + 2)).erase 1).erase 0 =
      (Finset.range d).map ⟨fun r ↦ r + 2, fun _ _ h ↦ Nat.add_right_cancel h⟩ := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨hk0, hk1, hk⟩; refine ⟨k - 2, by omega, ?_⟩; change k - 2 + 2 = k; omega
    · rintro ⟨r, hr, h⟩; change r + 2 = k at h; omega
  rw [hrest, Finset.prod_map]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  change |((1 : ℕ) : ℝ) - ((1 + 4 * (r + 1) ^ 2 : ℕ) : ℝ)| = 4 * ((r + 1 : ℕ) : ℝ) ^ 2
  rw [show ((1 : ℕ) : ℝ) - ((1 + 4 * (r + 1) ^ 2 : ℕ) : ℝ) = -(4 * ((r + 1 : ℕ) : ℝ) ^ 2) by
      push_cast; ring, abs_neg, abs_of_pos (by positivity)]
private lemma inv_abs_weight4_succ {d r : ℕ} :
    |weight4 d (r + 1)|⁻¹ = (4 * (r : ℝ) ^ 2 + 1) *
      ∏ u ∈ (Finset.range (d + 1)).erase r, (4 * ((Nat.dist r u * (r + u) : ℕ) : ℝ)) := by
  rw [weight4, abs_inv, inv_inv, Finset.abs_prod]
  have hmem0 : 0 ∈ (Finset.range (d + 2)).erase (r + 1) :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.mul_prod_erase _ _ hmem0]
  have h0 : |(node4 (r + 1) : ℝ) - (node4 0 : ℝ)| = 4 * (r : ℝ) ^ 2 + 1 := by
    simp only [node4, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [abs_of_pos (by positivity)]; ring
  rw [h0]
  have hrest : ((Finset.range (d + 2)).erase (r + 1)).erase 0 =
      ((Finset.range (d + 1)).erase r).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext k; cases k with | zero => simp | succ m => simp
  rw [hrest, Finset.prod_map]
  refine congr_arg ((4 * (r : ℝ) ^ 2 + 1) * ·) (Finset.prod_congr rfl fun u _ ↦ ?_)
  simp only [Function.Embedding.coeFn_mk, node4, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  have hdist : |(r : ℝ) ^ 2 - (u : ℝ) ^ 2| = ((Nat.dist r u * (r + u) : ℕ) : ℝ) := by
    have hdiff : |(r : ℝ) - (u : ℝ)| = (Nat.dist r u : ℝ) := by
      rcases le_total u r with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)), Nat.dist_eq_sub_of_le_right h,
          Nat.cast_sub h]
      · rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h)), neg_sub, Nat.dist_eq_sub_of_le h,
          Nat.cast_sub h]
    rw [show (r : ℝ) ^ 2 - (u : ℝ) ^ 2 = ((r : ℝ) - (u : ℝ)) * ((r : ℝ) + (u : ℝ)) by ring,
      abs_mul, hdiff, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (r : ℝ) + (u : ℝ)),
      Nat.cast_mul, Nat.cast_add]
  rw [show (1 : ℝ) + 4 * (r : ℝ) ^ 2 - (1 + 4 * (u : ℝ) ^ 2) = 4 * ((r : ℝ) ^ 2 - (u : ℝ) ^ 2)
    by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), hdist]
  push_cast; rfl
private lemma weight4_one_le_three_halves (d : ℕ) :
    |weight4 d 1| ≤ (3 / 2 : ℝ) * |weight4 d 0| := by
  have hstep : ∀ n : ℕ, 3 ≤ n →
      ∏ r ∈ Finset.range n, ((4 * ((r + 1 : ℕ) : ℝ) ^ 2 + 1) / (4 * ((r + 1 : ℕ) : ℝ) ^ 2)) ≤
        3 / 2 - 3 / (8 * (n : ℝ)) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num
    | succ k hk ih =>
      rw [Finset.prod_range_succ]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
      rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; rfl]
      field_simp [hk_pos.ne', (show (k : ℝ) + 1 ≠ 0 by linarith)]; nlinarith
  have hprod_le :
      ∏ r ∈ Finset.range d, ((4 * ((r + 1 : ℕ) : ℝ) ^ 2 + 1) / (4 * ((r + 1 : ℕ) : ℝ) ^ 2)) ≤
        3 / 2 := by
    by_cases hd : 3 ≤ d
    · have hnn : (0 : ℝ) ≤ 3 / (8 * (d : ℝ)) := by positivity
      exact (hstep d hd).trans (by linarith)
    · interval_cases d <;> simp [Finset.prod_range_succ] <;> norm_num
  have hpos1 : 0 < |weight4 d 1| := abs_pos.mpr (weight4_ne_zero d)
  have hpos0 : 0 < |weight4 d 0| := abs_pos.mpr (weight4_ne_zero d)
  rw [← div_le_iff₀ hpos0, show |weight4 d 1| / |weight4 d 0| =
      ∏ r ∈ Finset.range d, ((4 * ((r + 1 : ℕ) : ℝ) ^ 2 + 1) / (4 * ((r + 1 : ℕ) : ℝ) ^ 2)) by
    rw [Finset.prod_div_distrib, ← inv_abs_weight4_zero, ← inv_abs_weight4_one]
    field_simp [hpos1.ne', hpos0.ne']]
  exact hprod_le
private lemma weight4_succ_le_div_two_sq {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d) :
    |weight4 d (r + 1)| ≤ |weight4 d 1| / (2 * (r : ℝ) ^ 2) := by
  have hns := BooleanFunction.eight_mul_sq_mul_inv_abs_nisanWeight_one_le hr1 hr
  rw [BooleanFunction.inv_abs_nisanWeight_one, BooleanFunction.inv_abs_nisanWeight_succ hr] at hns
  have hcard : ((Finset.range (d + 1)).erase r).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)), Finset.card_range]
    rfl
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hcard] at hns
  set P1 : ℝ := ∏ u ∈ Finset.range d, ((u + 1 : ℕ) : ℝ) ^ 2
  set Pr : ℝ := ∏ u ∈ (Finset.range (d + 1)).erase r, ((Nat.dist r u * (r + u) : ℕ) : ℝ)
  have hPr_nn : 0 ≤ Pr := Finset.prod_nonneg fun _ _ ↦ by positivity
  have hcancel : 8 * (r : ℝ) ^ 2 * P1 ≤ (16 * (r : ℝ) ^ 2 + 1) * Pr :=
    le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < (16 : ℝ) ^ d)
  have h4_le : 2 * (r : ℝ) ^ 2 * ((4 : ℝ) ^ d * P1) ≤
      (4 * (r : ℝ) ^ 2 + 1) * ((4 : ℝ) ^ d * Pr) := by
    have := mul_le_mul_of_nonneg_left (by linarith : 2 * (r : ℝ) ^ 2 * P1 ≤
      (4 * (r : ℝ) ^ 2 + 1) * Pr) (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ d); linarith
  rw [show (4 : ℝ) ^ d * P1 = |weight4 d 1|⁻¹ by
        rw [inv_abs_weight4_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range],
      show (4 * (r : ℝ) ^ 2 + 1) * ((4 : ℝ) ^ d * Pr) = |weight4 d (r + 1)|⁻¹ by
        rw [inv_abs_weight4_succ, Finset.prod_mul_distrib, Finset.prod_const, hcard]] at h4_le
  have hw1_pos : 0 < |weight4 d 1| := abs_pos.mpr (weight4_ne_zero d)
  have hwr_pos : 0 < |weight4 d (r + 1)| := abs_pos.mpr (weight4_ne_zero d)
  rw [le_div_iff₀ (show (0 : ℝ) < 2 * (r : ℝ) ^ 2 by
    have : (0 : ℝ) < r := Nat.cast_pos.mpr hr1; positivity)]
  have hmul := mul_le_mul_of_nonneg_right h4_le (mul_nonneg hw1_pos.le hwr_pos.le)
  have hL : 2 * (r : ℝ) ^ 2 * |weight4 d 1|⁻¹ * (|weight4 d 1| * |weight4 d (r + 1)|) =
      |weight4 d (r + 1)| * (2 * (r : ℝ) ^ 2) := by field_simp [hw1_pos.ne']
  have hR : |weight4 d (r + 1)|⁻¹ * (|weight4 d 1| * |weight4 d (r + 1)|) = |weight4 d 1| := by
    field_simp [hwr_pos.ne']
  linarith
private lemma sum_inv_sq_lt_two (d : ℕ) : ∑ r ∈ Finset.range d, (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ < 2 := by
  rcases d with _ | d; · simp
  · have hle : ∀ n : ℕ, ∑ r ∈ Finset.range (n + 1), (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤
        2 - 1 / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
      induction n with
      | zero => simp; norm_num
      | succ k ih =>
        rw [Finset.sum_range_succ]; have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hstep : (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤
            1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
          rw [show ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
          field_simp [hk1.ne', (show ((k + 1 : ℕ) : ℝ) + 1 ≠ 0 by linarith)]; nlinarith
        linarith
    linarith [hle d, show (0 : ℝ) < 1 / ((d + 1 : ℕ) : ℝ) by positivity]
private lemma sum_weight4_pos_lt_three_mul (d : ℕ) :
    ∑ r ∈ Finset.range (d + 1), |weight4 d (r + 1)| < 3 * |weight4 d 0| := by
  rw [Finset.sum_range_succ']
  have htail : ∑ r ∈ Finset.range d, |weight4 d (r + 2)| < |weight4 d 1| := by
    have hw1_pos : 0 < |weight4 d 1| := abs_pos.mpr (weight4_ne_zero d)
    calc ∑ r ∈ Finset.range d, |weight4 d (r + 2)|
        ≤ ∑ r ∈ Finset.range d, |weight4 d 1| / (2 * ((r + 1 : ℕ) : ℝ) ^ 2) :=
          Finset.sum_le_sum fun r hr ↦ weight4_succ_le_div_two_sq (Nat.succ_pos r)
            (Nat.succ_le_of_lt (Finset.mem_range.mp hr))
      _ = (|weight4 d 1| / 2) * ∑ r ∈ Finset.range d, (((r + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ < (|weight4 d 1| / 2) * 2 := mul_lt_mul_of_pos_left (sum_inv_sq_lt_two d) (by positivity)
      _ = |weight4 d 1| := by ring
  have h1 := weight4_one_le_three_halves d
  have hsum_eq : ∑ r ∈ Finset.range d, |weight4 d (r + 1 + 1)| =
      ∑ r ∈ Finset.range d, |weight4 d (r + 2)| := rfl
  linarith
private lemma orBool_poly_degree_bound {N T : ℕ} {P : MvPolynomial (Fin N) ℝ}
    (hdeg : P.totalDegree ≤ 2 * T) (hprob : ∀ x : BitString N, 0 ≤ BooleanFunction.evalBool P x ∧
      BooleanFunction.evalBool P x ≤ 1 ∧
        |BooleanFunction.evalBool P x - bitVal ℝ (orBool N x)| ≤ 1 / 3) :
    N ≤ 16 * T ^ 2 := by
  by_contra hlt; push Not at hlt; set d : ℕ := 2 * T
  have hN_ge : 1 + 4 * d ^ 2 ≤ N := by
    have : 4 * d ^ 2 = 16 * T ^ 2 := by dsimp [d]; ring
    omega
  let Q : Polynomial ℝ := BooleanFunction.symmetrizePoly P
  have hQdeg : Q.degree ≤ d :=
    (BooleanFunction.degree_symmetrizePoly_le P).trans (WithBot.coe_le_coe.mpr hdeg)
  have hQ0 : Q.eval 0 ≤ 1 / 3 := by
    have h := BooleanFunction.abs_eval_symmetrizePoly_sub_le P (Nat.zero_le N) (c := 0) (α := 1 / 3)
      fun x hx ↦ by
        have hfalse : orBool N x = false := by
          rw [orBool_eq_false_iff]; intro i
          have h0 : (Finset.univ.filter fun j : Fin N ↦ x j = true).card = 0 :=
            (Finset.mem_filter.mp hx).2
          have hne : i ∉ Finset.univ.filter fun j : Fin N ↦ x j = true := by
            rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty i
          simpa using hne
        simpa [hfalse, bitVal] using (hprob x).2.2
    simpa [Q] using (abs_le.mp h).2
  have hQpos : ∀ r ∈ Finset.range (d + 1), |Q.eval (node4 (r + 1) : ℝ) - 5 / 6| ≤ 1 / 6 := by
    intro r hr
    have hnode_le : node4 (r + 1) ≤ N := by
      have hsq : r ^ 2 ≤ d ^ 2 :=
        Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) 2
      simp only [node4]; omega
    exact BooleanFunction.abs_eval_symmetrizePoly_sub_le P hnode_le (c := 5 / 6) (α := 1 / 6)
      fun x hx ↦ by
        obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [(Finset.mem_filter.mp hx).2]; simp [node4])
        have htrue : orBool N x = true :=
          (orBool_eq_true_iff x).mpr ⟨i, (Finset.mem_filter.mp hi).2⟩
        have h2 := (abs_le.mp (hprob x).2.2).1; simp only [htrue, bitVal_true] at h2
        exact abs_le.mpr ⟨by linarith [(hprob x).2.1], by linarith [(hprob x).2.1]⟩
  let R : Polynomial ℝ := Q - Polynomial.C (5 / 6)
  have hRdeg : R.degree ≤ d := (Polynomial.degree_sub_le _ _).trans
    (max_le hQdeg (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
  have hsum0 := sum_weight4_mul_eval_eq_zero d hRdeg; rw [Finset.sum_range_succ'] at hsum0
  have h0eq : weight4 d 0 * R.eval (node4 0 : ℝ) =
      -∑ r ∈ Finset.range (d + 1), weight4 d (r + 1) * R.eval (node4 (r + 1) : ℝ) := by linarith
  have hR0 : (1 / 2 : ℝ) ≤ |R.eval (node4 0 : ℝ)| := by
    rw [show R.eval (node4 0 : ℝ) = Q.eval 0 - 5 / 6 by simp [R, node4],
      abs_of_nonpos (by linarith)]; linarith
  have hlower : (1 / 2 : ℝ) * |weight4 d 0| ≤
      (1 / 6 : ℝ) * ∑ r ∈ Finset.range (d + 1), |weight4 d (r + 1)| := by
    calc (1 / 2 : ℝ) * |weight4 d 0|
        ≤ |weight4 d 0| * |R.eval (node4 0 : ℝ)| := by nlinarith [abs_nonneg (weight4 d 0)]
      _ = |∑ r ∈ Finset.range (d + 1), weight4 d (r + 1) * R.eval (node4 (r + 1) : ℝ)| := by
          rw [← abs_mul, h0eq, abs_neg]
      _ ≤ ∑ r ∈ Finset.range (d + 1), |weight4 d (r + 1)| * (1 / 6 : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr ↦ by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (by simpa [R] using hQpos r hr)
              (abs_nonneg _))
      _ = (1 / 6 : ℝ) * ∑ r ∈ Finset.range (d + 1), |weight4 d (r + 1)| := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  linarith [sum_weight4_pos_lt_three_mul d]
private def toPhaseAlgEmb {N : ℕ} {W : Type*} :
    (Fin N × Bool × W) ↪ Option (Fin N) × (Fin N × W) where
  toFun p := (if p.2.1 then some p.1 else none, (p.1, p.2.2))
  inj' p₁ p₂ h := by
    have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
    have hb : p₁.2.1 = p₂.2.1 := by
      cases hb1 : p₁.2.1 <;> cases hb2 : p₂.2.1 <;> simp [hb1, hb2] at h1 ⊢
    exact Prod.ext (Prod.mk.inj h2).1 (Prod.ext hb (Prod.mk.inj h2).2)
theorem le_sixteen_mul_boundedQueryComplexity_orBool_sq (N : ℕ) :
    N ≤ 16 * boundedQueryComplexity (orBool N) ^ 2 := by
  rcases isQuantumComputable_boundedQueryComplexity (orBool N) with
    ⟨rfl, -⟩ | ⟨k, U, ψ₀, S, hψ, hx⟩; · simp
  · set T := boundedQueryComplexity (orBool N); let e := toPhaseAlgEmb (N := N) (W := Fin k)
    let A : _root_.QuantumQuery.PhaseQueryAlgorithm (Fin N) (Fin N × Fin k) :=
      { numQueries := T, initState := embedState e ψ₀
        initState_norm := by rw [LinearIsometry.norm_map, hψ]
        unitaries := fun t ↦ linearIsometryToEquiv
          (transportState e e (linearIsometryToEquiv (U t.val)))
        acceptSet := S.map e }
    have horacle (x : BitString N) (ψ : State N (Fin k)) :
        _root_.QuantumQuery.phaseOracle x (embedState e ψ) = embedState e (phaseOracle x ψ) := by
      classical
      ext b; by_cases hb : ∃ q : Fin N × Bool × Fin k, e q = b
      · obtain ⟨⟨i, c, w⟩, rfl⟩ := hb
        rw [_root_.QuantumQuery.phaseOracle_apply, embedState_apply_image, embedState_apply_image,
          phaseOracle_apply]
        cases c
        · change (1 : ℂ) * ψ.ofLp (i, false, w) = (if false && x i then (-1 : ℂ) else 1) * _; simp
        · change (if x i then (-1 : ℂ) else 1) * ψ.ofLp (i, true, w) =
            (if true && x i then (-1 : ℂ) else 1) * ψ.ofLp (i, true, w); simp
      · rw [_root_.QuantumQuery.phaseOracle_apply,
          embedState_apply_of_not_mem _ _ (not_exists.1 hb),
          embedState_apply_of_not_mem _ _ (not_exists.1 hb), mul_zero]
    have hstate (x : BitString N) : ∀ t : Fin (T + 1),
        A.stateAt x t = embedState e (run U ψ₀ x t.val) := by
      rintro ⟨t, ht⟩; induction t with
      | zero => change A.stateAt x 0 = embedState e (U 0 ψ₀); simp [A]
      | succ t ih =>
        rw [A.stateAt_succ_nat x (Nat.lt_of_succ_lt_succ ht), ih (by omega), horacle]; simp [A, run]
    have hacc (x : BitString N) : A.acceptanceProb x = measureProb (run U ψ₀ x T) S := by
      rw [_root_.QuantumQuery.PhaseQueryAlgorithm.acceptanceProb_def,
        _root_.QuantumQuery.PhaseQueryAlgorithm.finalState_def, hstate x (Fin.last T)]
      simp only [Fin.val_last, A, measureProb, Finset.sum_map, embedState_apply_image]
    obtain ⟨P, hPdeg, -, hPeval⟩ := A.acceptanceProb_polyDegree_le_twoMulQueries
    refine orBool_poly_degree_bound hPdeg fun x ↦ ?_
    have hev : BooleanFunction.evalBool P x = measureProb (run U ψ₀ x T) S := by
      have harg : (fun i : Fin N ↦ (x i).toReal) = _root_.QuantumQuery.boolToRing ℝ x := by
        ext i; cases hxi : x i <;> simp [_root_.QuantumQuery.boolToRing_apply, Bool.toReal, hxi]
      rw [← hacc x, ← hPeval x, BooleanFunction.evalBool_def, harg]
    rw [hev]; refine ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_, hx x⟩
    have htot : ‖run U ψ₀ x T‖ ^ 2 = 1 := by rw [norm_run, hψ, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at htot; rw [← htot]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
theorem sqrt_le_four_mul_boundedQueryComplexity_orBool (N : ℕ) :
    √(N : ℝ) ≤ 4 * (boundedQueryComplexity (orBool N) : ℝ) :=
  Real.sqrt_le_iff.2 ⟨by positivity, by
    have h : (N : ℝ) ≤ 16 * (boundedQueryComplexity (orBool N) : ℝ) ^ 2 := by
      exact_mod_cast le_sixteen_mul_boundedQueryComplexity_orBool_sq N
    linarith⟩
end DisjunctionLowerBound
end PaperLib.QuantumQuery
