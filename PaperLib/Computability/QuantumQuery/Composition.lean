module

public import PaperLib.Computability.QuantumQuery.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Composition, Reduction, and Median Amplification in Heinrich's Quantum Query Model

This module proves the core composition and reduction theorems for Heinrich's quantum query model:
query reduction / embedding (Heinrich 2003, Corollary 1), non-adaptive multi-measurement quantum
algorithms and their factor-2 simulation by single-measurement algorithms, error subadditivity,
median amplification and the sum-of-errors theorem (Heinrich 2003, Corollary 2), and uniform
$m^*$-bit discretization with zero-error $k$-query evaluation of bounded $k$-point functionals.

## Main declarations

- `QuantumQuery.minQueryError_le_of_queryReduction`,
  `QuantumQuery.minQueryErrorStd_le_of_queryReduction`
- `QuantumQuery.MultiQuantumAlgorithm`, `QuantumQuery.MultiQuantumAlgorithm.totalQueries`,
  `QuantumQuery.MultiQuantumAlgorithm.prob`, `QuantumQuery.multiMinQueryError`,
  `QuantumQuery.multiMinQueryErrorStd`
- `QuantumQuery.multiMinQueryError_le_minQueryError`,
  `QuantumQuery.minQueryError_two_mul_le_multiMinQueryError`,
  `QuantumQuery.multiMinQueryError_add_le`, `QuantumQuery.minQueryError_two_mul_add_le`
- `QuantumQuery.realMedian`, `QuantumQuery.abs_sub_realMedian_le_of_card_lt`,
  `QuantumQuery.chernoff_bad_count_le`, `QuantumQuery.multiMinQueryErrorStd_sum_le`,
  `QuantumQuery.minQueryErrorStd_two_mul_sum_le`
- `QuantumQuery.discretizeBeta`, `QuantumQuery.discretizeGamma`,
  `QuantumQuery.abs_sub_discretizeGamma_discretizeBeta_le`,
  `QuantumQuery.minQueryError_zero_of_finite_linear_eval`,
  `QuantumQuery.multiMinQueryError_zero_of_finite_linear_eval`

## References

* Bernd Käßemodel, Tino Ullrich, *Quantum integration in Besov spaces with mixed smoothness*,
  arXiv:2610.17204 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal

namespace QuantumQuery

/-! ### Query Reduction / Embedding Lemma (Heinrich 2003, Corollary 1) -/

section QueryReduction

private lemma piLpCongrLeft_conj_embed {α Anc β : Type*} [Fintype α] [Fintype Anc] [Fintype β]
    (eState : α × Anc ≃ β) (totalPerm : Equiv.Perm β) (pTarget : Equiv.Perm α) (anc₀ : Anc)
    (htotal : ∀ a : α, totalPerm (eState (a, anc₀)) = eState (pTarget a, anc₀))
    (v : EuclideanSpace ℂ α) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ totalPerm
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState (embedAncilla anc₀ v)) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState
        (embedAncilla anc₀ (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ pTarget v)) := by
  let πReg : Equiv.Perm (α × Anc) := (eState.trans totalPerm).trans eState.symm
  have hπ : ∀ a, πReg (a, anc₀) = (pTarget a, anc₀) := fun a ↦ by
    simp only [πReg, Equiv.trans_apply]; rw [htotal a, Equiv.symm_apply_apply]
  have hconj : (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ totalPerm) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ πReg).trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState) := by
    simp only [piLpCongrLeft_trans_eq, πReg]; congr 1; ext p; simp
  rw [← LinearIsometryEquiv.trans_apply, hconj, LinearIsometryEquiv.trans_apply,
    piLpCongrLeft_embedAncilla πReg pTarget anc₀ hπ v]

private lemma simulateAlgWithAncilla {D D' R R' G Anc : Type*} [Fintype Anc]
    {F : Set (D → R)} (Γ : (D → R) → (D' → R'))
    (A' : QuantumAlgorithm D' R' G) (Q : QuantumQuery D R)
    (eState : Fin (2 ^ A'.query.m) × Anc ≃ Fin (2 ^ Q.m)) (anc₀ : Anc)
    (nBlock : ℕ) (B : Fin (nBlock + 1) → (QubitHilbert Q.m ≃ₗᵢ[ℂ] QubitHilbert Q.m))
    (hB : ∀ f ∈ F, ∀ v : QubitHilbert A'.query.m,
      evalOpAux Q f nBlock B
          (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState (embedAncilla anc₀ v)) =
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState
          (embedAncilla anc₀ (A'.query.unitary (Γ f) v))) :
    ∃ A : QuantumAlgorithm D R G,
      A.numQueries = nBlock * A'.numQueries ∧
      ∀ f ∈ F, ∀ C : Set G, A.prob f C = A'.prob (Γ f) C := by
  let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState
  let liftU (U : QubitHilbert A'.query.m ≃ₗᵢ[ℂ] QubitHilbert A'.query.m) :=
    (Φ.symm.trans (tensorRight U)).trans Φ
  let A : QuantumAlgorithm D R G := {
    query := Q, numQueries := nBlock * A'.numQueries
    unitaries := repeatBlockUnitaries A'.numQueries (fun t ↦ liftU (A'.unitaries t)) B
    initState := eState (A'.initState, anc₀), output := fun k ↦ A'.output (eState.symm k).1
  }
  refine ⟨A, rfl, fun f hf C ↦ ?_⟩
  have hlift : ∀ U v, liftU U (Φ (embedAncilla anc₀ v)) = Φ (embedAncilla anc₀ (U v)) :=
    fun U v ↦ by simp [liftU, tensorRight_embedAncilla]
  have heval : ∀ (t : ℕ) (U' : Fin (t + 1) → _) (v : QubitHilbert A'.query.m),
      evalBlockSeq (evalOpAux Q f nBlock B) t (fun j ↦ liftU (U' j)) (Φ (embedAncilla anc₀ v)) =
        Φ (embedAncilla anc₀ (evalOpAux A'.query (Γ f) t U' v)) := by
    intro t; induction t with
    | zero => intro U' v; exact hlift (U' 0) v
    | succ s ih =>
      intro U' v
      change liftU (U' (Fin.last (s + 1))) (evalOpAux Q f nBlock B
        (evalBlockSeq (evalOpAux Q f nBlock B) s (fun j ↦ liftU (U' j.castSucc))
          (Φ (embedAncilla anc₀ v)))) = _
      rw [ih (fun j ↦ U' j.castSucc) v, hB f hf, hlift]; rfl
  have hfinal : A.finalState f = Φ (embedAncilla anc₀ (A'.finalState (Γ f))) := by
    rw [QuantumAlgorithm.finalState_def, QuantumAlgorithm.evalOp_def,
      show EuclideanSpace.single A.initState (1 : ℂ) =
        Φ (embedAncilla anc₀ (EuclideanSpace.single A'.initState 1)) by
          classical
          rw [embedAncilla_single]; simp [Φ, A]]
    change evalOpAux Q f (nBlock * A'.numQueries)
      (repeatBlockUnitaries A'.numQueries (fun t ↦ liftU (A'.unitaries t)) B) _ = _
    rw [evalOpAux_repeatBlockUnitaries]
    exact heval A'.numQueries A'.unitaries (EuclideanSpace.single A'.initState 1)
  classical
  rw [A.prob_def, A'.prob_def, hfinal]
  exact sum_norm_sq_embedAncilla_equiv eState anc₀ (A'.finalState (Γ f)) A'.output C

private lemma exists_sim_alg_of_queryReduction_pos
    {D D' R R' G : Type*} {F : Set (D → R)}
    (Γ : (D → R) → (D' → R')) (κ m_star : ℕ) (hκ : 0 < κ)
    (η : Fin κ → D' → D) (β : R → Fin (2 ^ m_star))
    (ρ : D' → (Fin κ → Fin (2 ^ m_star)) → R')
    (hform : ∀ f ∈ F, ∀ s : D', Γ f s = ρ s (fun j ↦ β (f (η j s))))
    (A' : QuantumAlgorithm D' R' G) :
    ∃ A : QuantumAlgorithm D R G,
      A.numQueries = 2 * κ * A'.numQueries ∧
      ∀ f ∈ F, ∀ C : Set G, A.prob f C = A'.prob (Γ f) C := by
  classical
  let Q' := A'.query; let kBits := Nat.clog 2 κ
  have hκ_le : κ ≤ 2 ^ kBits := Nat.le_pow_clog (by norm_num) κ
  let m' := Q'.m' + kBits; let M := m' + m_star + (Q'.m + κ * m_star)
  have hm : m' + m_star ≤ M := by omega
  have hrest : M - m' - m_star = Q'.m + κ * m_star := by omega
  let eIdx : Fin (2 ^ Q'.m') × Fin (2 ^ kBits) ≃ Fin (2 ^ m') :=
    finProdFinEquiv.trans (finCongr (pow_add 2 Q'.m' kBits).symm)
  let eRest := Fintype.equivFinOfCardEq
    (show Fintype.card (Fin (2 ^ Q'.m) × (Fin κ → Fin (2 ^ m_star))) = 2 ^ (M - m' - m_star) by
      rw [Fintype.card_prod, Fintype.card_pi]
      simp [Finset.prod_const, ← pow_mul, mul_comm m_star κ, ← pow_add, hrest])
  let Q : QuantumQuery D R := {
    m := M, m' := m', m'' := m_star, hm := hm
    Z := {p : Fin (2 ^ m') | (eIdx.symm p).1 ∈ Q'.Z ∧ (eIdx.symm p).2.val < κ}
    hZ := by rcases Q'.hZ with ⟨i₀, hi₀⟩; exact ⟨eIdx (i₀, ⟨0, by positivity⟩), by simp [hi₀, hκ]⟩
    τ := fun ⟨p, hp⟩ ↦ η ⟨(eIdx.symm p).2.val, hp.2⟩ (Q'.τ ⟨(eIdx.symm p).1, hp.1⟩), β := β
  }
  let Anc := Fin (2 ^ m') × Fin (2 ^ m_star) × (Fin κ → Fin (2 ^ m_star))
  let anc₀ : Anc := (⟨0, by positivity⟩, ⟨0, by positivity⟩, fun _ ↦ ⟨0, by positivity⟩)
  let eState : Fin (2 ^ Q'.m) × Anc ≃ Fin (2 ^ M) :=
    { toFun := fun ⟨s', idx, out, a⟩ ↦ (registerEquiv Q.hm).symm (idx, out, eRest (s', a))
      invFun := fun k ↦
        let r := registerEquiv Q.hm k; let sa := eRest.symm r.2.2; (sa.1, (r.1, r.2.1, sa.2))
      left_inv := fun ⟨_, _, _, _⟩ ↦ by simp
      right_inv := fun _ ↦ by simp }
  have heState_eq : ∀ s' idx out a,
      eState (s', (idx, out, a)) = (registerEquiv Q.hm).symm (idx, out, eRest (s', a)) :=
    fun _ _ _ _ ↦ rfl
  let iOf : Fin (2 ^ Q'.m) → Fin (2 ^ Q'.m') := fun s' ↦ (registerEquiv Q'.hm s').1
  let jPad : Fin κ → Fin (2 ^ kBits) := fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hκ_le⟩
  let routeReg (j : Fin κ) : Equiv.Perm (Fin (2 ^ Q'.m) × Anc) :=
    { toFun := fun ⟨s', idx, out, a⟩ ↦
        (s', (addMod idx (eIdx (iOf s', jPad j)), a j, Function.update a j out))
      invFun := fun ⟨s', idx, out, a⟩ ↦
        (s', (subMod idx (eIdx (iOf s', jPad j)), a j, Function.update a j out))
      left_inv := fun ⟨_, _, _, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨_, _, _, _⟩ ↦ by ext <;> simp }
  let routePerm (j : Fin κ) := (eState.symm.trans (routeReg j)).trans eState
  let routeU (j : Fin κ) := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (routePerm j)
  let midReg : Equiv.Perm (Fin (2 ^ Q'.m) × Anc) :=
    { toFun := fun ⟨s', anc⟩ ↦
        let r := registerEquiv Q'.hm s'
        if hi : r.1 ∈ Q'.Z then
          ((registerEquiv Q'.hm).symm
            (r.1, addMod r.2.1 (Q'.β (ρ (Q'.τ ⟨r.1, hi⟩) anc.2.2)), r.2.2), anc)
        else (s', anc)
      invFun := fun ⟨s', anc⟩ ↦
        let r := registerEquiv Q'.hm s'
        if hi : r.1 ∈ Q'.Z then
          ((registerEquiv Q'.hm).symm
            (r.1, subMod r.2.1 (Q'.β (ρ (Q'.τ ⟨r.1, hi⟩) anc.2.2)), r.2.2), anc)
        else (s', anc)
      left_inv := fun ⟨s', _⟩ ↦ by
        dsimp only; by_cases hi : (registerEquiv Q'.hm s').1 ∈ Q'.Z <;> simp [hi]
      right_inv := fun ⟨s', _⟩ ↦ by
        dsimp only; by_cases hi : (registerEquiv Q'.hm s').1 ∈ Q'.Z <;> simp [hi] }
  let midPerm := (eState.symm.trans midReg).trans eState
  let computeSeq := concatUnitariesAux κ (fun _ ↦ 1)
    (fun j ↦ singleQueryUnitaries (routeU j) (routeU j).symm)
  let uncomputeSeq := concatUnitariesAux κ (fun _ ↦ 1)
    (fun j ↦ singleQueryUnitaries ((routeU j).trans (negXRegisterUnitary Q.hm))
      ((negXRegisterUnitary Q.hm).trans (routeU j).symm))
  have hsum1 : ∑ _ : Fin κ, (1 : ℕ) = κ := by simp
  have h2κ : (∑ _ : Fin κ, (1 : ℕ)) + 0 + (∑ _ : Fin κ, (1 : ℕ)) = 2 * κ := by rw [hsum1]; omega
  let simQUnitaries : Fin (2 * κ + 1) → (QubitHilbert M ≃ₗᵢ[ℂ] QubitHilbert M) :=
    fun i ↦ appendUnitaries (n₁ := (∑ _ : Fin κ, 1) + 0) (n₂ := ∑ _ : Fin κ, 1)
      (appendUnitaries (n₁ := ∑ _ : Fin κ, 1) (n₂ := 0) computeSeq
        (fun _ ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ midPerm))
      uncomputeSeq (i.cast (by omega))
  refine simulateAlgWithAncilla Γ A' Q eState anc₀ (2 * κ) simQUnitaries fun f hf v ↦ ?_
  let pC (j : Fin κ) := ((routePerm j).trans (Q.queryPerm f)).trans (routePerm j).symm
  let pU (j : Fin κ) := (pC j).symm
  let totalPerm := ((composePerm κ pC).trans midPerm).trans (composePerm κ pU)
  have hsimQ_eq : evalOpAux Q f (2 * κ) simQUnitaries =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ totalPerm := by
    change evalOpAux Q f (2 * κ) (fun i ↦ appendUnitaries _ uncomputeSeq (i.cast (by omega))) = _
    rw [evalOpAux_cast Q f h2κ.symm, evalOpAux_appendUnitaries, evalOpAux_appendUnitaries,
      evalOpAux_zero, evalOpAux_concatUnitariesAux, evalOpAux_concatUnitariesAux,
      show (fun j : Fin κ ↦ evalOpAux Q f 1 (singleQueryUnitaries (routeU j) (routeU j).symm)) =
        fun j ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (pC j) from funext fun j ↦ by
          rw [evalOpAux_singleQueryUnitaries]
          simp only [routeU, Q.unitary_def, LinearIsometryEquiv.piLpCongrLeft_symm,
            piLpCongrLeft_trans_eq, pC],
      show (fun j : Fin κ ↦ evalOpAux Q f 1
        (singleQueryUnitaries ((routeU j).trans (negXRegisterUnitary Q.hm))
          ((negXRegisterUnitary Q.hm).trans (routeU j).symm))) =
        fun j ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (pU j) from funext fun j ↦ by
          rw [evalOpAux_singleQueryUnitaries, show
            (((routeU j).trans (negXRegisterUnitary Q.hm)).trans (Q.unitary f)).trans
              ((negXRegisterUnitary Q.hm).trans (routeU j).symm) =
              ((routeU j).trans (Q.unitary f).symm).trans (routeU j).symm by
            rw [← negXRegisterUnitary_conj_unitary Q f]; ext w k; rfl]
          simp only [routeU, Q.unitary_def, LinearIsometryEquiv.piLpCongrLeft_symm,
            piLpCongrLeft_trans_eq, pU, pC, Equiv.symm_trans, Equiv.symm_symm, Equiv.trans_assoc],
      composeFin_piLpCongrLeft, composeFin_piLpCongrLeft]
    simp only [piLpCongrLeft_trans_eq, totalPerm]
  let valOf (s' : Fin (2 ^ Q'.m)) (j : Fin κ) : Fin (2 ^ m_star) :=
    if hi : iOf s' ∈ Q'.Z then β (f (η j (Q'.τ ⟨iOf s', hi⟩))) else ⟨0, by positivity⟩
  have hstepC : ∀ (j : Fin κ) (s' : Fin (2 ^ Q'.m)) (a : Fin κ → Fin (2 ^ m_star)),
      a j = ⟨0, by positivity⟩ →
      pC j (eState (s', (⟨0, by positivity⟩, ⟨0, by positivity⟩, a))) =
        eState (s', (⟨0, by positivity⟩, ⟨0, by positivity⟩,
          Function.update a j (valOf s' j))) := by
    intro j s' a haj
    simp only [pC, Equiv.trans_apply, routePerm, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]
    dsimp only [routeReg, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]; rw [addMod_zero_left]
    by_cases hi : iOf s' ∈ Q'.Z
    · have hmem : eIdx (iOf s', jPad j) ∈ Q.Z := by simp [Q, hi, jPad, j.isLt]
      have hτ : Q.τ ⟨eIdx (iOf s', jPad j), hmem⟩ = η j (Q'.τ ⟨iOf s', hi⟩) := by simp [Q, jPad]
      rw [show Q.queryPerm f (eState (s', (eIdx (iOf s', jPad j), a j,
            Function.update a j ⟨0, by positivity⟩))) =
          eState (s', (eIdx (iOf s', jPad j), valOf s' j,
            Function.update a j ⟨0, by positivity⟩)) by
        rw [heState_eq, Q.queryPerm_apply_register_mem f hmem, hτ, haj, addMod_zero_left,
          ← heState_eq]; simp only [valOf, hi, ↓reduceDIte, Q], Equiv.symm_apply_apply]
      simp only [subMod_self, Function.update_self, Function.update_idem]
    · have hnot : eIdx (iOf s', jPad j) ∉ Q.Z := by simp [Q, hi]
      rw [show Q.queryPerm f (eState (s', (eIdx (iOf s', jPad j), a j,
            Function.update a j ⟨0, by positivity⟩))) =
          eState (s', (eIdx (iOf s', jPad j), a j, Function.update a j ⟨0, by positivity⟩)) by
        rw [heState_eq, Q.queryPerm_apply_register_notMem f hnot, ← heState_eq],
        Equiv.symm_apply_apply]
      simp only [subMod_self, Function.update_self, Function.update_idem, haj, valOf, hi,
        ↓reduceDIte]
  have hstepU : ∀ (j : Fin κ) (s' : Fin (2 ^ Q'.m)) (a : Fin κ → Fin (2 ^ m_star)),
      a j = valOf s' j →
      pU j (eState (s', (⟨0, by positivity⟩, ⟨0, by positivity⟩, a))) =
        eState (s', (⟨0, by positivity⟩, ⟨0, by positivity⟩,
          Function.update a j ⟨0, by positivity⟩)) := fun j s' a haj ↦ by
    have hc := hstepC j s' (Function.update a j ⟨0, by positivity⟩) (Function.update_self j _ a)
    rw [show Function.update (Function.update a j ⟨0, by positivity⟩) j (valOf s' j) = a by
      simp only [Function.update_idem, ← haj, Function.update_eq_self]] at hc
    exact (Equiv.symm_apply_eq (pC j)).mpr hc.symm
  have htotal : ∀ s' : Fin (2 ^ Q'.m),
      totalPerm (eState (s', anc₀)) = eState (Q'.queryPerm (Γ f) s', anc₀) := by
    intro s'; simp only [totalPerm, Equiv.trans_apply]
    have h1 : composePerm κ pC (eState (s', anc₀)) =
        eState (s', (⟨0, by positivity⟩, ⟨0, by positivity⟩, valOf s')) := by
      simpa only [Fin.is_lt, ↓reduceIte] using composePerm_update_fin
        (fun a ↦ eState (s', (⟨0, by positivity⟩, ⟨0, by positivity⟩, a)))
        pC (fun _ ↦ ⟨0, by positivity⟩) (valOf s') (fun j a h ↦ hstepC j s' a h) κ le_rfl
    have hmid : midPerm (eState (s', (⟨0, by positivity⟩, ⟨0, by positivity⟩, valOf s'))) =
        eState (Q'.queryPerm (Γ f) s', (⟨0, by positivity⟩, ⟨0, by positivity⟩, valOf s')) := by
      simp only [midPerm, Equiv.trans_apply, Equiv.symm_apply_apply]; congr 1
      obtain ⟨⟨i, x', y'⟩, rfl⟩ := (registerEquiv Q'.hm).symm.surjective s'
      dsimp only [midReg, Equiv.coe_fn_mk]; rw [registerEquiv_symm_apply]
      by_cases hi : i ∈ Q'.Z
      · simp only [hi, ↓reduceDIte]; rw [Q'.queryPerm_apply_register_mem (Γ f) hi x' y',
          show valOf ((registerEquiv Q'.hm).symm (i, x', y')) =
            fun j ↦ β (f (η j (Q'.τ ⟨i, hi⟩))) by funext j; simp [valOf, iOf, hi],
          ← hform f hf (Q'.τ ⟨i, hi⟩)]
      · simp only [hi, ↓reduceDIte]; rw [Q'.queryPerm_apply_register_notMem (Γ f) hi x' y']
    have hiOf_eq : iOf (Q'.queryPerm (Γ f) s') = iOf s' := by
      obtain ⟨⟨i, x', y'⟩, rfl⟩ := (registerEquiv Q'.hm).symm.surjective s'
      by_cases hi : i ∈ Q'.Z
      · rw [Q'.queryPerm_apply_register_mem (Γ f) hi x' y']; simp [iOf]
      · rw [Q'.queryPerm_apply_register_notMem (Γ f) hi x' y']
    rw [h1, hmid, show valOf s' = valOf (Q'.queryPerm (Γ f) s') by funext j; simp [valOf, hiOf_eq]]
    simpa only [Fin.is_lt, ↓reduceIte] using composePerm_update_fin
      (fun a ↦ eState (Q'.queryPerm (Γ f) s', (⟨0, by positivity⟩, ⟨0, by positivity⟩, a)))
      pU (valOf (Q'.queryPerm (Γ f) s')) (fun _ ↦ ⟨0, by positivity⟩)
      (fun j a h ↦ hstepU j (Q'.queryPerm (Γ f) s') a h) κ le_rfl
  rw [hsimQ_eq, piLpCongrLeft_conj_embed eState totalPerm (Q'.queryPerm (Γ f)) anc₀ htotal v,
    Q'.unitary_def]

/-- Query reduction / embedding lemma (Heinrich 2003, Corollary 1): if $\Gamma : F \to \tilde F$
satisfies $S(f) = \tilde S(\Gamma(f))$ and every coordinate $\Gamma(f)(s)$ is determined by
$\kappa$ values of $\beta \circ f$ via
$\Gamma(f)(s) = \rho(s, (\beta(f(\eta_j(s))))_{j=0}^{\kappa-1})$, then for every $n \in \mathbb{N}$
and $\theta \in \mathbb{R}$,
$e_{2\kappa n}^{\mathrm{quant}}(S, F, \theta) \le e_n^{\mathrm{quant}}(\tilde S, \tilde F,
\theta)$. -/
theorem minQueryError_le_of_queryReduction
    {D D' R R' G : Type*} [Nonempty D] [PseudoMetricSpace G]
    {F : Set (D → R)} {F' : Set (D' → R')} {S : (D → R) → G} {S' : (D' → R') → G}
    (Γ : (D → R) → (D' → R')) (hΓ : ∀ f ∈ F, Γ f ∈ F') (hS : ∀ f ∈ F, S f = S' (Γ f))
    (κ m_star : ℕ) (η : Fin κ → D' → D) (β : R → Fin (2 ^ m_star))
    (ρ : D' → (Fin κ → Fin (2 ^ m_star)) → R')
    (hform : ∀ f ∈ F, ∀ s : D', Γ f s = ρ s (fun j ↦ β (f (η j s))))
    (n : ℕ) (θ : ℝ) :
    minQueryError (2 * κ * n) S F θ ≤ minQueryError n S' F' θ := by
  refine le_iInf₂ fun A' hA' ↦ ?_
  have hex : ∃ A : QuantumAlgorithm D R G,
      A.numQueries ≤ 2 * κ * n ∧ ∀ f ∈ F, ∀ C : Set G, A.prob f C = A'.prob (Γ f) C := by
    cases κ with
    | zero =>
      let f₀ : D' → R' := fun s ↦ ρ s Fin.elim0
      let Q₀ : QuantumQuery D R :=
        { m := A'.query.m, m' := 0, m'' := 0, hm := Nat.zero_le _
          Z := Set.univ, hZ := ⟨⟨0, by norm_num⟩, trivial⟩
          τ := fun _ ↦ Classical.arbitrary D, β := fun _ ↦ ⟨0, by norm_num⟩ }
      refine ⟨{ query := Q₀, numQueries := 0, unitaries := fun _ ↦ A'.evalOp f₀
                initState := A'.initState, output := A'.output }, Nat.zero_le _, fun f hf C ↦ ?_⟩
      classical
      have hΓeq : Γ f = f₀ := by
        funext s; rw [hform f hf s]; congr 1; funext j; exact Fin.elim0 j
      rw [QuantumAlgorithm.prob_def, QuantumAlgorithm.prob_def, hΓeq]; rfl
    | succ κ' =>
      obtain ⟨A, hnum, hprob⟩ := exists_sim_alg_of_queryReduction_pos Γ (κ' + 1) m_star
        (Nat.succ_pos κ') η β ρ hform A'
      exact ⟨A, by rw [hnum]; exact Nat.mul_le_mul_left _ hA', hprob⟩
  rcases hex with ⟨A, hle, hprob⟩
  refine (minQueryError_le_of_alg A hle S F θ).trans (iSup₂_le fun f hf ↦ ?_)
  rw [show A.funError S f θ = A'.funError S' (Γ f) θ by
    simp only [QuantumAlgorithm.funError_def, hS f hf]; congr 1; ext ε; congr 1; ext _
    rw [hprob f hf]]
  exact le_iSup₂ (f := fun g (_ : g ∈ F') ↦ A'.funError S' g θ) (Γ f) (hΓ f hf)

/-- Query reduction / embedding lemma at the standard failure probability $\theta = 1 / 4$. -/
theorem minQueryErrorStd_le_of_queryReduction
    {D D' R R' G : Type*} [Nonempty D] [PseudoMetricSpace G]
    {F : Set (D → R)} {F' : Set (D' → R')} {S : (D → R) → G} {S' : (D' → R') → G}
    (Γ : (D → R) → (D' → R')) (hΓ : ∀ f ∈ F, Γ f ∈ F') (hS : ∀ f ∈ F, S f = S' (Γ f))
    (κ m_star : ℕ) (η : Fin κ → D' → D) (β : R → Fin (2 ^ m_star))
    (ρ : D' → (Fin κ → Fin (2 ^ m_star)) → R')
    (hform : ∀ f ∈ F, ∀ s : D', Γ f s = ρ s (fun j ↦ β (f (η j s)))) (n : ℕ) :
    minQueryErrorStd (2 * κ * n) S F ≤ minQueryErrorStd n S' F' :=
  minQueryError_le_of_queryReduction Γ hΓ hS κ m_star η β ρ hform n (1 / 4)

end QueryReduction

/-! ### Multi-measurement quantum algorithms and single-measurement simulation -/

/-- A non-adaptive multi-measurement quantum algorithm consisting of `numStages` independent
single-measurement quantum subroutines whose basis outcomes are combined classically by `post`. -/
structure MultiQuantumAlgorithm (D R G : Type*) where
  /-- Number of independent quantum stages $L$. -/
  numStages : ℕ
  /-- The $j$-th single-measurement quantum subroutine. -/
  stageAlg : Fin numStages → QuantumAlgorithm D R Unit
  /-- Classical postprocessing map combining the basis outcomes of all stages into $G$. -/
  post : (∀ j : Fin numStages, Fin (2 ^ (stageAlg j).query.m)) → G

/-- Total number of quantum queries made across all stages of a `MultiQuantumAlgorithm`. -/
def MultiQuantumAlgorithm.totalQueries {D R G : Type*} (M : MultiQuantumAlgorithm D R G) : ℕ :=
  ∑ j : Fin M.numStages, (M.stageAlg j).numQueries

theorem MultiQuantumAlgorithm.totalQueries_def {D R G : Type*} (M : MultiQuantumAlgorithm D R G) :
    M.totalQueries = ∑ j : Fin M.numStages, (M.stageAlg j).numQueries := rfl

/-- Product probability weight of a joint basis outcome tuple `x` for `M` on input `f`. -/
noncomputable def MultiQuantumAlgorithm.outcomeWeight {D R G : Type*}
    (M : MultiQuantumAlgorithm D R G) (f : D → R)
    (x : ∀ j : Fin M.numStages, Fin (2 ^ (M.stageAlg j).query.m)) : ℝ :=
  ∏ j : Fin M.numStages, ‖((M.stageAlg j).finalState f).ofLp (x j)‖ ^ 2

theorem MultiQuantumAlgorithm.outcomeWeight_nonneg {D R G : Type*}
    (M : MultiQuantumAlgorithm D R G) (f : D → R)
    (x : ∀ j : Fin M.numStages, Fin (2 ^ (M.stageAlg j).query.m)) :
    0 ≤ M.outcomeWeight f x := Finset.prod_nonneg fun _ _ ↦ sq_nonneg _

theorem MultiQuantumAlgorithm.sum_outcomeWeight {D R G : Type*}
    (M : MultiQuantumAlgorithm D R G) (f : D → R) :
    ∑ x : (∀ j : Fin M.numStages, Fin (2 ^ (M.stageAlg j).query.m)), M.outcomeWeight f x = 1 := by
  classical
  change ∑ x : (∀ j : Fin M.numStages, Fin (2 ^ (M.stageAlg j).query.m)),
    ∏ j : Fin M.numStages, ‖((M.stageAlg j).finalState f).ofLp (x j)‖ ^ 2 = 1
  rw [(Fintype.prod_sum (fun (j : Fin M.numStages) (i : Fin (2 ^ (M.stageAlg j).query.m)) ↦
    ‖((M.stageAlg j).finalState f).ofLp i‖ ^ 2)).symm]
  exact Finset.prod_eq_one fun j _ ↦ (M.stageAlg j).sum_norm_sq_finalState f

/-- Probability that the postprocessed outcome of `M` on `f` belongs to `C`. -/
noncomputable def MultiQuantumAlgorithm.prob {D R G : Type*}
    (M : MultiQuantumAlgorithm D R G) (f : D → R) (C : Set G) : ℝ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x ↦ M.post x ∈ C), M.outcomeWeight f x

theorem MultiQuantumAlgorithm.prob_def {D R G : Type*}
    (M : MultiQuantumAlgorithm D R G) (f : D → R) (C : Set G) [DecidablePred (· ∈ C)] :
    M.prob f C = ∑ x ∈ Finset.univ.filter (fun x ↦ M.post x ∈ C), M.outcomeWeight f x := by
  classical
  unfold MultiQuantumAlgorithm.prob; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext x; simp

@[simp]
theorem MultiQuantumAlgorithm.prob_univ {D R G : Type*}
    (M : MultiQuantumAlgorithm D R G) (f : D → R) : M.prob f Set.univ = 1 := by
  classical
  rw [M.prob_def]; simpa using M.sum_outcomeWeight f

@[simp]
theorem MultiQuantumAlgorithm.prob_empty {D R G : Type*}
    (M : MultiQuantumAlgorithm D R G) (f : D → R) : M.prob f ∅ = 0 := by
  classical
  rw [M.prob_def]; simp

theorem MultiQuantumAlgorithm.prob_mono {D R G : Type*}
    (M : MultiQuantumAlgorithm D R G) (f : D → R) {C₁ C₂ : Set G} (h : C₁ ⊆ C₂) :
    M.prob f C₁ ≤ M.prob f C₂ := by
  classical
  rw [M.prob_def, M.prob_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun x hx ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact h hx)
    (fun x _ _ ↦ M.outcomeWeight_nonneg f x)

theorem MultiQuantumAlgorithm.prob_le_one {D R G : Type*}
    (M : MultiQuantumAlgorithm D R G) (f : D → R) (C : Set G) : M.prob f C ≤ 1 := by
  classical
  rw [M.prob_def, ← M.sum_outcomeWeight f]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun x _ _ ↦ M.outcomeWeight_nonneg f x

theorem MultiQuantumAlgorithm.prob_compl {D R G : Type*}
    (M : MultiQuantumAlgorithm D R G) (f : D → R) (C : Set G) :
    M.prob f Cᶜ = 1 - M.prob f C := by
  classical
  have hsum : M.prob f C + M.prob f Cᶜ = 1 := by
    rw [M.prob_def, M.prob_def, ← M.sum_outcomeWeight f]
    simpa [Set.mem_compl_iff] using Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x ↦ M.post x ∈ C) (fun x ↦ M.outcomeWeight f x)
  linarith

/-- Embedding a single-measurement quantum algorithm as a 1-stage `MultiQuantumAlgorithm`. -/
def QuantumAlgorithm.toMulti {D R G : Type*} (A : QuantumAlgorithm D R G) :
    MultiQuantumAlgorithm D R G where
  numStages := 1
  stageAlg := fun _ ↦ A.mapOutput (fun _ ↦ ())
  post := fun x ↦ A.output (x 0)

@[simp]
theorem QuantumAlgorithm.toMulti_totalQueries {D R G : Type*} (A : QuantumAlgorithm D R G) :
    A.toMulti.totalQueries = A.numQueries := by
  change ∑ _ : Fin 1, A.numQueries = A.numQueries; simp

section MultiMinQueryError

variable {D R G : Type*} [PseudoMetricSpace G]

/-- Pointwise error of a multi-measurement quantum algorithm `M` for `S` at input `f`. -/
noncomputable def MultiQuantumAlgorithm.funError (M : MultiQuantumAlgorithm D R G)
    (S : (D → R) → G) (f : D → R) (θ : ℝ) : ℝ≥0∞ :=
  ⨅ (ε : ℝ) (_ : 0 < ε) (_ : 1 - θ ≤ M.prob f (Metric.closedBall (S f) ε)), ENNReal.ofReal ε

/-- Worst-case error of a multi-measurement quantum algorithm `M` for `S` over `F`. -/
noncomputable def MultiQuantumAlgorithm.algError (M : MultiQuantumAlgorithm D R G)
    (S : (D → R) → G) (F : Set (D → R)) (θ : ℝ) : ℝ≥0∞ :=
  ⨆ f ∈ F, M.funError S f θ

/-- Minimal worst-case error over all multi-measurement quantum algorithms making at most `n`
total queries. -/
noncomputable def multiMinQueryError (n : ℕ) (S : (D → R) → G) (F : Set (D → R)) (θ : ℝ) : ℝ≥0∞ :=
  ⨅ (M : MultiQuantumAlgorithm D R G) (_ : M.totalQueries ≤ n), M.algError S F θ

/-- Minimal multi-measurement quantum query error at the standard failure probability
$\theta = 1 / 4$. -/
noncomputable def multiMinQueryErrorStd (n : ℕ) (S : (D → R) → G) (F : Set (D → R)) : ℝ≥0∞ :=
  multiMinQueryError n S F (1 / 4)

theorem MultiQuantumAlgorithm.funError_le_of_prob (M : MultiQuantumAlgorithm D R G)
    (S : (D → R) → G) (f : D → R) (θ : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hprob : 1 - θ ≤ M.prob f (Metric.closedBall (S f) ε)) :
    M.funError S f θ ≤ ENNReal.ofReal ε := iInf₂_le_of_le ε hε (iInf_le _ hprob)

theorem MultiQuantumAlgorithm.prob_closedBall_of_funError_lt (M : MultiQuantumAlgorithm D R G)
    (S : (D → R) → G) (f : D → R) (θ : ℝ) {r : ℝ}
    (hlt : M.funError S f θ < ENNReal.ofReal r) :
    1 - θ ≤ M.prob f (Metric.closedBall (S f) r) := by
  simp only [MultiQuantumAlgorithm.funError, iInf_lt_iff] at hlt
  rcases hlt with ⟨ε, _, hprob, hltε⟩
  have hεr : ε < r := by
    by_contra hge; push Not at hge; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hge) hltε
  exact hprob.trans (M.prob_mono f (Metric.closedBall_subset_closedBall (le_of_lt hεr)))

/-- Every single-measurement quantum algorithm is a 1-stage multi-measurement algorithm with the
same query count and output distribution; hence `multiMinQueryError ≤ minQueryError`. -/
theorem multiMinQueryError_le_minQueryError (n : ℕ) (S : (D → R) → G)
    (F : Set (D → R)) (θ : ℝ) :
    multiMinQueryError n S F θ ≤ minQueryError n S F θ := by
  refine le_iInf₂ fun A hA ↦ (iInf₂_le A.toMulti (by simpa using hA)).trans (iSup₂_le fun f hf ↦ ?_)
  have hprob : ∀ C : Set G, A.toMulti.prob f C = A.prob f C := fun C ↦ by
    classical
    rw [A.toMulti.prob_def, A.prob_def, Finset.sum_filter, Finset.sum_filter]
    let e : Fin (2 ^ A.query.m) ≃ (∀ j : Fin 1, Fin (2 ^ (A.toMulti.stageAlg j).query.m)) :=
      (Equiv.funUnique (Fin 1) (Fin (2 ^ A.query.m))).symm
    refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
    change (if A.output i ∈ C then ‖(A.finalState f).ofLp i‖ ^ 2 else 0) =
      if A.output i ∈ C then ∏ _ : Fin 1, ‖(A.finalState f).ofLp i‖ ^ 2 else 0
    simp
  rw [show A.toMulti.funError S f θ = A.funError S f θ by
    simp only [MultiQuantumAlgorithm.funError, QuantumAlgorithm.funError_def, hprob]]
  exact le_iSup₂ (f := fun g (_ : g ∈ F) ↦ A.funError S g θ) f hf

private lemma evalBlockSeq_stage_prodState {L : ℕ} {D R : Type*}
    (Qj : Fin L → QuantumQuery D R) (f : D → R) {Tot : ℕ} {Anc : Type*} [Fintype Anc]
    (eState : (∀ j : Fin L, Fin (2 ^ (Qj j).m)) × Anc ≃ Fin (2 ^ Tot)) (anc₀ : Anc)
    (j : Fin L) (B : QubitHilbert Tot ≃ₗᵢ[ℂ] QubitHilbert Tot)
    (hB : ∀ v : ∀ r : Fin L, QubitHilbert (Qj r).m,
      B (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState (embedAncilla anc₀ (prodState v))) =
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState
          (embedAncilla anc₀ (prodState (Function.update v j ((Qj j).unitary f (v j)))))) :
    (t : ℕ) → (Uj : Fin (t + 1) → (QubitHilbert (Qj j).m ≃ₗᵢ[ℂ] QubitHilbert (Qj j).m)) →
    (v : ∀ r : Fin L, QubitHilbert (Qj r).m) →
    evalBlockSeq B t
      (fun r ↦ ((LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState).symm.trans
        (tensorRight (tensorCoord j (Uj r)))).trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState))
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState (embedAncilla anc₀ (prodState v))) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState
        (embedAncilla anc₀ (prodState (Function.update v j (evalOpAux (Qj j) f t Uj (v j)))))
  | 0, Uj, v => by
    rw [evalBlockSeq_zero]
    simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
      tensorRight_embedAncilla, tensorCoord_prodState]; rfl
  | s + 1, Uj, v => by
    rw [evalBlockSeq_succ]
    have ih := evalBlockSeq_stage_prodState Qj f eState anc₀ j B hB s (fun r ↦ Uj r.castSucc) v
    simp only [LinearIsometryEquiv.trans_apply]; rw [ih, hB]
    simp only [LinearIsometryEquiv.symm_apply_apply, tensorRight_embedAncilla,
      tensorCoord_prodState, Function.update_self, Function.update_idem]; rfl

private lemma exists_single_alg_of_multi_pos {D R G : Type*}
    (M : MultiQuantumAlgorithm D R G) (hL : 0 < M.numStages) :
    ∃ A : QuantumAlgorithm D R G,
      A.numQueries = 2 * M.totalQueries ∧
      ∀ f : D → R, ∀ C : Set G, A.prob f C = M.prob f C := by
  classical
  let L := M.numStages; let Qj : Fin L → QuantumQuery D R := fun j ↦ (M.stageAlg j).query
  let m'Max := ∑ j : Fin L, (Qj j).m'
  have hm'_le : ∀ j : Fin L, (Qj j).m' ≤ m'Max := fun j ↦
    Finset.single_le_sum (f := fun r ↦ (Qj r).m') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  let lBits := Nat.clog 2 L; have hL_le : L ≤ 2 ^ lBits := Nat.le_pow_clog (by norm_num) L
  let m' := m'Max + lBits; let m'' := ∑ j : Fin L, (Qj j).m''
  let Tot := m' + m'' + ∑ j : Fin L, (Qj j).m
  have hm : m' + m'' ≤ Tot := by omega
  have hrest : Tot - m' - m'' = ∑ j : Fin L, (Qj j).m := by omega
  let eIdx : Fin (2 ^ m'Max) × Fin (2 ^ lBits) ≃ Fin (2 ^ m') :=
    finProdFinEquiv.trans (finCongr (pow_add 2 m'Max lBits).symm)
  let eOut := Fintype.equivFinOfCardEq (show Fintype.card (∀ j : Fin L, Fin (2 ^ (Qj j).m'')) =
    2 ^ m'' by rw [Fintype.card_pi]; simp only [Fintype.card_fin, Finset.prod_pow_eq_pow_sum, m''])
  let StageSpace := ∀ j : Fin L, Fin (2 ^ (Qj j).m)
  let eStage := Fintype.equivFinOfCardEq (show Fintype.card StageSpace = 2 ^ (Tot - m' - m'') by
    rw [Fintype.card_pi]; simp only [Fintype.card_fin, Finset.prod_pow_eq_pow_sum, hrest])
  let padIdx (j : Fin L) (i : Fin (2 ^ (Qj j).m')) : Fin (2 ^ m') :=
    eIdx (⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (hm'_le j))⟩,
      ⟨j.val, lt_of_lt_of_le j.isLt hL_le⟩)
  have hpad_inj : ∀ {j₁ j₂ : Fin L} {i₁ : Fin (2 ^ (Qj j₁).m')} {i₂ : Fin (2 ^ (Qj j₂).m')},
      padIdx j₁ i₁ = padIdx j₂ i₂ → (⟨j₁, i₁⟩ : Σ j, Fin (2 ^ (Qj j).m')) = ⟨j₂, i₂⟩ := by
    intro j₁ j₂ i₁ i₂ heq; have h1 := eIdx.injective heq
    have hj : j₁ = j₂ := Fin.ext (congrArg (fun p ↦ p.2.val) h1)
    subst hj; exact congrArg (Sigma.mk j₁) (Fin.ext (congrArg (fun p ↦ p.1.val) h1))
  let Q : QuantumQuery D R := {
    m := Tot, m' := m', m'' := m'', hm := hm
    Z := Set.range (fun p : Σ j : Fin L, (Qj j).Z ↦ padIdx p.1 p.2.val)
    hZ := by
      rcases (Qj ⟨0, hL⟩).hZ with ⟨i₀, hi₀⟩
      exact ⟨padIdx ⟨0, hL⟩ i₀, ⟨⟨⟨0, hL⟩, ⟨i₀, hi₀⟩⟩, rfl⟩⟩
    τ := fun ⟨_, hp⟩ ↦ (Qj hp.choose.1).τ hp.choose.2, β := fun r ↦ eOut (fun j ↦ (Qj j).β r)
  }
  have hQ_mem : ∀ (j : Fin L) (i : Fin (2 ^ (Qj j).m')),
      padIdx j i ∈ Q.Z ↔ i ∈ (Qj j).Z := fun j i ↦
    ⟨fun ⟨⟨_, ⟨_, hi'⟩⟩, heq⟩ ↦ by cases hpad_inj heq; exact hi', fun hi ↦ ⟨⟨j, ⟨i, hi⟩⟩, rfl⟩⟩
  have hQ_τ : ∀ (j : Fin L) (i : Fin (2 ^ (Qj j).m')) (hi : i ∈ (Qj j).Z)
      (hmem : padIdx j i ∈ Q.Z), Q.τ ⟨padIdx j i, hmem⟩ = (Qj j).τ ⟨i, hi⟩ := by
    intro j i hi hmem; dsimp only [Q]; have h := hpad_inj hmem.choose_spec
    generalize hmem.choose = p at h ⊢; rcases p with ⟨j', ⟨i', hi'⟩⟩; cases h; rfl
  let Anc := Fin (2 ^ m') × Fin (2 ^ m'')
  let anc₀ : Anc := (⟨0, by positivity⟩, ⟨0, by positivity⟩)
  let eState : StageSpace × Anc ≃ Fin (2 ^ Tot) :=
    { toFun := fun ⟨s, idx, out⟩ ↦ (registerEquiv Q.hm).symm (idx, out, eStage s)
      invFun := fun k ↦ let r := registerEquiv Q.hm k; (eStage.symm r.2.2, (r.1, r.2.1))
      left_inv := fun ⟨_, _, _⟩ ↦ by simp
      right_inv := fun _ ↦ by simp }
  have heState_eq : ∀ s idx out,
      eState (s, (idx, out)) = (registerEquiv Q.hm).symm (idx, out, eStage s) := fun _ _ _ ↦ rfl
  let Φ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eState
  let copyIdxReg (j : Fin L) : Equiv.Perm (StageSpace × Anc) :=
    { toFun := fun ⟨s, idx, out⟩ ↦
        (s, (addMod idx (padIdx j (registerEquiv (Qj j).hm (s j)).1), out))
      invFun := fun ⟨s, idx, out⟩ ↦
        (s, (subMod idx (padIdx j (registerEquiv (Qj j).hm (s j)).1), out))
      left_inv := fun ⟨_, _, _⟩ ↦ by ext <;> simp
      right_inv := fun ⟨_, _, _⟩ ↦ by ext <;> simp }
  let copyOutReg (j : Fin L) : Equiv.Perm (StageSpace × Anc) :=
    { toFun := fun ⟨s, idx, out⟩ ↦
        let r := registerEquiv (Qj j).hm (s j)
        if r.1 ∈ (Qj j).Z then
          (Function.update s j ((registerEquiv (Qj j).hm).symm
            (r.1, addMod r.2.1 ((eOut.symm out) j), r.2.2)), (idx, out))
        else (s, (idx, out))
      invFun := fun ⟨s, idx, out⟩ ↦
        let r := registerEquiv (Qj j).hm (s j)
        if r.1 ∈ (Qj j).Z then
          (Function.update s j ((registerEquiv (Qj j).hm).symm
            (r.1, subMod r.2.1 ((eOut.symm out) j), r.2.2)), (idx, out))
        else (s, (idx, out))
      left_inv := fun ⟨s, _, _⟩ ↦ by
        dsimp only; by_cases hi : (registerEquiv (Qj j).hm (s j)).1 ∈ (Qj j).Z <;>
          simp [hi, Function.update_eq_self]
      right_inv := fun ⟨s, _, _⟩ ↦ by
        dsimp only; by_cases hi : (registerEquiv (Qj j).hm (s j)).1 ∈ (Qj j).Z <;>
          simp [hi, Function.update_eq_self] }
  let copyIdxPerm (j : Fin L) := (eState.symm.trans (copyIdxReg j)).trans eState
  let copyOutPerm (j : Fin L) := (eState.symm.trans (copyOutReg j)).trans eState
  let copyIdxU (j : Fin L) := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (copyIdxPerm j)
  let copyOutU (j : Fin L) := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (copyOutPerm j)
  let simStageQBlock (j : Fin L) : Fin (1 + 1 + 1) → (QubitHilbert Tot ≃ₗᵢ[ℂ] QubitHilbert Tot) :=
    appendUnitaries (n₁ := 1) (n₂ := 1)
      (singleQueryUnitaries (copyIdxU j) (copyOutU j))
      (singleQueryUnitaries (negXRegisterUnitary Q.hm)
        ((negXRegisterUnitary Q.hm).trans (copyIdxU j).symm))
  let liftStageU (j : Fin L) (U : QubitHilbert (Qj j).m ≃ₗᵢ[ℂ] QubitHilbert (Qj j).m) :=
    (Φ.symm.trans (tensorRight (tensorCoord j U))).trans Φ
  let stageUnitaries (j : Fin L) :=
    repeatBlockUnitaries (M.stageAlg j).numQueries
      (fun t ↦ liftStageU j ((M.stageAlg j).unitaries t)) (simStageQBlock j)
  have hsum2 : ∑ j : Fin L, 2 * (M.stageAlg j).numQueries = 2 * M.totalQueries := by
    rw [← Finset.mul_sum, MultiQuantumAlgorithm.totalQueries_def]
  let A : QuantumAlgorithm D R G := {
    query := Q, numQueries := 2 * M.totalQueries
    unitaries := fun i ↦ concatUnitariesAux L (fun j ↦ 2 * (M.stageAlg j).numQueries)
      stageUnitaries (i.cast (by rw [hsum2]))
    initState := eState (fun j ↦ (M.stageAlg j).initState, anc₀)
    output := fun k ↦ M.post (eState.symm k).1
  }
  refine ⟨A, rfl, fun f C ↦ ?_⟩
  have hsimBlock_prod : ∀ (j : Fin L) (v : ∀ r : Fin L, QubitHilbert (Qj r).m),
      evalOpAux Q f 2 (simStageQBlock j) (Φ (embedAncilla anc₀ (prodState v))) =
        Φ (embedAncilla anc₀ (prodState (Function.update v j ((Qj j).unitary f (v j))))) := by
    intro j v
    let p : Equiv.Perm (Fin (2 ^ Tot)) :=
      ((((copyIdxPerm j).trans (Q.queryPerm f)).trans (copyOutPerm j)).trans
        (Q.queryPerm f).symm).trans (copyIdxPerm j).symm
    have heval : evalOpAux Q f 2 (simStageQBlock j) =
        LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ p := by
      change evalOpAux Q f (1 + 1) (appendUnitaries _ _) = _
      rw [evalOpAux_appendUnitaries, evalOpAux_singleQueryUnitaries, evalOpAux_singleQueryUnitaries]
      have hconj : (((copyIdxU j).trans (Q.unitary f)).trans (copyOutU j)).trans
          (((negXRegisterUnitary Q.hm).trans (Q.unitary f)).trans
            ((negXRegisterUnitary Q.hm).trans (copyIdxU j).symm)) =
          (((((copyIdxU j).trans (Q.unitary f)).trans (copyOutU j)).trans
            (Q.unitary f).symm).trans (copyIdxU j).symm) := by
        rw [← negXRegisterUnitary_conj_unitary Q f]; ext w k; rfl
      rw [hconj]
      simp only [copyIdxU, copyOutU, Q.unitary_def, LinearIsometryEquiv.piLpCongrLeft_symm,
        piLpCongrLeft_trans_eq, p]
    have hact : ∀ s : StageSpace,
        p (eState (s, anc₀)) = eState (Function.update s j ((Qj j).queryPerm f (s j)), anc₀) := by
      intro s
      simp only [p, Equiv.trans_apply, copyIdxPerm, copyOutPerm, Equiv.symm_trans_apply,
        Equiv.symm_symm, Equiv.symm_apply_apply]
      dsimp only [copyIdxReg, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, anc₀]; rw [addMod_zero_left]
      let r := registerEquiv (Qj j).hm (s j)
      have hsj : s j = (registerEquiv (Qj j).hm).symm r :=
        ((registerEquiv (Qj j).hm).symm_apply_apply _).symm
      by_cases hi : r.1 ∈ (Qj j).Z
      · have hmem : padIdx j r.1 ∈ Q.Z := (hQ_mem j r.1).mpr hi; have hτ := hQ_τ j r.1 hi hmem
        rw [show Q.queryPerm f (eState (s, (padIdx j r.1, ⟨0, by positivity⟩))) =
              eState (s, (padIdx j r.1, Q.β (f ((Qj j).τ ⟨r.1, hi⟩)))) by
            rw [heState_eq, Q.queryPerm_apply_register_mem f hmem, hτ, addMod_zero_left,
              ← heState_eq], Equiv.symm_apply_apply,
          show copyOutReg j (s, (padIdx j r.1, Q.β (f ((Qj j).τ ⟨r.1, hi⟩)))) =
              (Function.update s j ((Qj j).queryPerm f (s j)),
                (padIdx j r.1, Q.β (f ((Qj j).τ ⟨r.1, hi⟩)))) by
            change (if r.1 ∈ (Qj j).Z then _ else _) = _
            simp only [hi, ↓reduceIte, Q, Equiv.symm_apply_apply]; congr 1; congr 1
            rw [hsj, (Qj j).queryPerm_apply_register_mem f hi r.2.1 r.2.2,
              registerEquiv_symm_apply],
          show (Q.queryPerm f).symm (eState (Function.update s j ((Qj j).queryPerm f (s j)),
                (padIdx j r.1, Q.β (f ((Qj j).τ ⟨r.1, hi⟩))))) =
              eState (Function.update s j ((Qj j).queryPerm f (s j)),
                (padIdx j r.1, ⟨0, by positivity⟩)) by
            rw [heState_eq, Q.queryPerm_symm_apply_register_mem f hmem, hτ, subMod_self,
              ← heState_eq], Equiv.symm_apply_apply]; dsimp only
        rw [show (registerEquiv (Qj j).hm ((Function.update s j ((Qj j).queryPerm f (s j))) j)).1 =
            r.1 by rw [Function.update_self, hsj,
              (Qj j).queryPerm_apply_register_mem f hi r.2.1 r.2.2, registerEquiv_symm_apply],
          subMod_self]
      · have hnot : padIdx j r.1 ∉ Q.Z := fun h ↦ hi ((hQ_mem j r.1).mp h)
        rw [show Q.queryPerm f (eState (s, (padIdx j r.1, ⟨0, by positivity⟩))) =
              eState (s, (padIdx j r.1, ⟨0, by positivity⟩)) by
            rw [heState_eq, Q.queryPerm_apply_register_notMem f hnot, ← heState_eq],
          Equiv.symm_apply_apply,
          show copyOutReg j (s, (padIdx j r.1, ⟨0, by positivity⟩)) =
              (s, (padIdx j r.1, ⟨0, by positivity⟩)) by
            change (if r.1 ∈ (Qj j).Z then _ else _) = _; simp [hi],
          show (Q.queryPerm f).symm (eState (s, (padIdx j r.1, ⟨0, by positivity⟩))) =
              eState (s, (padIdx j r.1, ⟨0, by positivity⟩)) by
            rw [heState_eq, Q.queryPerm_symm_apply_register_notMem f hnot, ← heState_eq],
          Equiv.symm_apply_apply]; dsimp only
        rw [subMod_self, show Function.update s j ((Qj j).queryPerm f (s j)) = s by
          rw [hsj, (Qj j).queryPerm_apply_register_notMem f hi r.2.1 r.2.2, ← hsj,
            Function.update_eq_self]]
    let pUpd : Equiv.Perm StageSpace :=
      { toFun := fun s ↦ Function.update s j ((Qj j).queryPerm f (s j))
        invFun := fun s ↦ Function.update s j (((Qj j).queryPerm f).symm (s j))
        left_inv := fun s ↦ by ext r; by_cases h : r = j <;> simp [h]
        right_inv := fun s ↦ by ext r; by_cases h : r = j <;> simp [h] }
    rw [heval, piLpCongrLeft_conj_embed eState p pUpd anc₀ hact (prodState v),
      piLpCongrLeft_updatePerm_prodState j ((Qj j).queryPerm f) v, (Qj j).unitary_def]
  have hcompose_all : ∀ (k : ℕ) (hk : k ≤ L),
      composeFin k (fun j : Fin k ↦
          evalOpAux Q f (2 * (M.stageAlg ⟨j.val, lt_of_lt_of_le j.isLt hk⟩).numQueries)
            (stageUnitaries ⟨j.val, lt_of_lt_of_le j.isLt hk⟩))
        (Φ (embedAncilla anc₀ (prodState
          (fun r ↦ EuclideanSpace.single (M.stageAlg r).initState 1)))) =
        Φ (embedAncilla anc₀ (prodState (fun r : Fin L ↦
          if r.val < k then (M.stageAlg r).finalState f
          else EuclideanSpace.single (M.stageAlg r).initState 1))) := by
    intro k; induction k with
    | zero => intro _; simp [composeFin_zero]
    | succ s ih =>
      intro hs
      change evalOpAux Q f (2 * (M.stageAlg ⟨s, hs⟩).numQueries) (stageUnitaries ⟨s, hs⟩)
        (composeFin s (fun j : Fin s ↦
          evalOpAux Q f (2 * (M.stageAlg ⟨j.val, by omega⟩).numQueries)
            (stageUnitaries ⟨j.val, by omega⟩)) _) = _
      rw [ih (Nat.le_of_succ_le hs)]
      change evalOpAux Q f (2 * (M.stageAlg ⟨s, hs⟩).numQueries)
        (repeatBlockUnitaries (M.stageAlg ⟨s, hs⟩).numQueries
          (fun t ↦ liftStageU ⟨s, hs⟩ ((M.stageAlg ⟨s, hs⟩).unitaries t))
          (simStageQBlock ⟨s, hs⟩)) _ = _
      rw [evalOpAux_repeatBlockUnitaries,
        evalBlockSeq_stage_prodState Qj f eState anc₀ ⟨s, hs⟩
          (evalOpAux Q f 2 (simStageQBlock ⟨s, hs⟩)) (hsimBlock_prod ⟨s, hs⟩)]
      congr 1; congr 1; congr 1; funext r
      by_cases hrs : r = ⟨s, hs⟩
      · subst hrs
        simp [Function.update_self, QuantumAlgorithm.finalState_def, QuantumAlgorithm.evalOp_def,
          Qj]
      · have hne : r.val ≠ s := fun h ↦ hrs (Fin.ext h)
        rw [Function.update_of_ne hrs]; simp [show r.val < s + 1 ↔ r.val < s by omega]
  have hfinal : A.finalState f =
      Φ (embedAncilla anc₀ (prodState (fun r : Fin L ↦ (M.stageAlg r).finalState f))) := by
    rw [QuantumAlgorithm.finalState_def, QuantumAlgorithm.evalOp_def,
      show EuclideanSpace.single A.initState (1 : ℂ) = Φ (embedAncilla anc₀ (prodState
        (fun r ↦ EuclideanSpace.single (M.stageAlg r).initState 1))) by
          rw [prodState_single, embedAncilla_single]; simp [Φ, A]]
    change evalOpAux Q f (2 * M.totalQueries)
      (fun i ↦ concatUnitariesAux L (fun j ↦ 2 * (M.stageAlg j).numQueries) stageUnitaries
        (i.cast (by rw [hsum2]))) _ = _
    rw [evalOpAux_cast Q f hsum2.symm, evalOpAux_concatUnitariesAux]
    simpa only [Fin.is_lt, ↓reduceIte] using hcompose_all L le_rfl
  rw [A.prob_def, M.prob_def, hfinal, sum_norm_sq_embedAncilla_equiv eState anc₀ _ M.post C]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [prodState_ofLp, norm_prod, MultiQuantumAlgorithm.outcomeWeight]
  exact (Finset.prod_pow _ _ _).symm

/-- Single-measurement simulation of multi-measurement quantum algorithms: any multi-measurement
algorithm with total query count at most $n$ can be simulated by a single-measurement quantum
algorithm with at most $2n$ queries. -/
theorem minQueryError_two_mul_le_multiMinQueryError [Nonempty D] (n : ℕ)
    (S : (D → R) → G) (F : Set (D → R)) (θ : ℝ) :
    minQueryError (2 * n) S F θ ≤ multiMinQueryError n S F θ := by
  refine le_iInf₂ fun M hM ↦ ?_
  have hex : ∃ A : QuantumAlgorithm D R G,
      A.numQueries ≤ 2 * n ∧ ∀ f : D → R, ∀ C : Set G, A.prob f C = M.prob f C := by
    rcases Nat.eq_zero_or_pos M.numStages with h0 | hpos
    · let x₀ : ∀ j : Fin M.numStages, Fin (2 ^ (M.stageAlg j).query.m) := fun j ↦ (h0 ▸ j).elim0
      refine ⟨constQuantumAlgorithm (R := R) (Classical.arbitrary D) (M.post x₀), Nat.zero_le _,
        fun f C ↦ ?_⟩
      classical
      have hunique : ∀ x, x = x₀ := fun x ↦ funext fun j ↦ (h0 ▸ j).elim0
      have hw : M.outcomeWeight f x₀ = 1 := by
        rw [← M.sum_outcomeWeight f,
          show (Finset.univ : Finset _) = {x₀} by ext x; simp [hunique x], Finset.sum_singleton]
      by_cases hg : M.post x₀ ∈ C
      · rw [constQuantumAlgorithm_prob_of_mem _ f hg, M.prob_def,
          show Finset.univ.filter (fun x ↦ M.post x ∈ C) = {x₀} by ext x; simp [hunique x, hg],
          Finset.sum_singleton, hw]
      · rw [constQuantumAlgorithm_prob_of_notMem _ f hg, M.prob_def,
          show Finset.univ.filter (fun x ↦ M.post x ∈ C) = ∅ by ext x; simp [hunique x, hg],
          Finset.sum_empty]
    · obtain ⟨A, hnum, hprob⟩ := exists_single_alg_of_multi_pos M hpos
      exact ⟨A, by rw [hnum]; exact Nat.mul_le_mul_left 2 hM, hprob⟩
  rcases hex with ⟨A, hle, hprob⟩
  refine (minQueryError_le_of_alg A hle S F θ).trans (iSup₂_le fun f hf ↦ ?_)
  rw [show A.funError S f θ = M.funError S f θ by
    simp only [QuantumAlgorithm.funError_def, MultiQuantumAlgorithm.funError, hprob]]
  exact le_iSup₂ (f := fun g (_ : g ∈ F) ↦ M.funError S g θ) f hf

end MultiMinQueryError

/-! ### Parallel combination of multi-measurement algorithms and additivity -/

private lemma norm_sq_cast_stage {D R : Type*} {A B : QuantumAlgorithm D R Unit} (h : A = B)
    (f : D → R) (k : Fin (2 ^ A.query.m)) :
    ‖(B.finalState f).ofLp (k.cast (by rw [h]))‖ ^ 2 = ‖(A.finalState f).ofLp k‖ ^ 2 := by
  subst h; rfl

/-- Parallel sum of two multi-measurement quantum algorithms valued in an additive group. -/
def MultiQuantumAlgorithm.add {D R G : Type*} [Add G]
    (M₁ M₂ : MultiQuantumAlgorithm D R G) : MultiQuantumAlgorithm D R G where
  numStages := M₁.numStages + M₂.numStages
  stageAlg j := if h : j.val < M₁.numStages then M₁.stageAlg ⟨j.val, h⟩
    else M₂.stageAlg ⟨j.val - M₁.numStages, by omega⟩
  post x :=
    M₁.post (fun j₁ ↦ Fin.cast (by simp [j₁.isLt]) (x (Fin.castAdd M₂.numStages j₁))) +
      M₂.post (fun j₂ ↦ Fin.cast (by simp [show ¬ (M₁.numStages + j₂.val < M₁.numStages) by omega])
        (x (Fin.natAdd M₁.numStages j₂)))

@[simp] theorem MultiQuantumAlgorithm.numStages_add {D R G : Type*} [Add G]
    (M₁ M₂ : MultiQuantumAlgorithm D R G) :
    (M₁.add M₂).numStages = M₁.numStages + M₂.numStages := rfl

theorem MultiQuantumAlgorithm.stageAlg_add {D R G : Type*} [Add G]
    (M₁ M₂ : MultiQuantumAlgorithm D R G) (j : Fin (M₁.numStages + M₂.numStages)) :
    (M₁.add M₂).stageAlg j =
      if h : j.val < M₁.numStages then M₁.stageAlg ⟨j.val, h⟩
      else M₂.stageAlg ⟨j.val - M₁.numStages, by omega⟩ := rfl

@[simp] theorem MultiQuantumAlgorithm.totalQueries_add {D R G : Type*} [Add G]
    (M₁ M₂ : MultiQuantumAlgorithm D R G) :
    (M₁.add M₂).totalQueries = M₁.totalQueries + M₂.totalQueries := by
  change ∑ j : Fin (M₁.numStages + M₂.numStages), ((M₁.add M₂).stageAlg j).numQueries = _
  rw [Fin.sum_univ_add]; congr 1
  · exact Finset.sum_congr rfl fun j₁ _ ↦ by simp [MultiQuantumAlgorithm.stageAlg_add, j₁.isLt]
  · exact Finset.sum_congr rfl fun j₂ _ ↦ by
      simp [MultiQuantumAlgorithm.stageAlg_add,
        show ¬ (M₁.numStages + j₂.val < M₁.numStages) by omega]

private lemma prob_add_ge_mul {D R G : Type*} [Add G]
    (M₁ M₂ : MultiQuantumAlgorithm D R G) (f : D → R) (C₁ C₂ C : Set G)
    (hsum : ∀ g₁ ∈ C₁, ∀ g₂ ∈ C₂, g₁ + g₂ ∈ C) :
    M₁.prob f C₁ * M₂.prob f C₂ ≤ (M₁.add M₂).prob f C := by
  classical
  let X₁ := ∀ j₁ : Fin M₁.numStages, Fin (2 ^ (M₁.stageAlg j₁).query.m)
  let X₂ := ∀ j₂ : Fin M₂.numStages, Fin (2 ^ (M₂.stageAlg j₂).query.m)
  let X := ∀ j : Fin (M₁.numStages + M₂.numStages), Fin (2 ^ ((M₁.add M₂).stageAlg j).query.m)
  let e : X₁ × X₂ ≃ X :=
    { toFun := fun ⟨x₁, x₂⟩ j ↦
        if h : j.val < M₁.numStages then
          Fin.cast (by simp [MultiQuantumAlgorithm.add, h]) (x₁ ⟨j.val, h⟩)
        else
          Fin.cast (by simp [MultiQuantumAlgorithm.add, h]) (x₂ ⟨j.val - M₁.numStages, by omega⟩)
      invFun := fun x ↦
        (fun j₁ ↦ Fin.cast (by simp [MultiQuantumAlgorithm.add, j₁.isLt])
            (x (Fin.castAdd M₂.numStages j₁)),
         fun j₂ ↦ Fin.cast (by
            simp [MultiQuantumAlgorithm.add, show ¬ (M₁.numStages + j₂.val < M₁.numStages) by
              omega]) (x (Fin.natAdd M₁.numStages j₂)))
      left_inv := fun ⟨x₁, x₂⟩ ↦ Prod.ext (funext fun j₁ ↦ Fin.ext (by simp [j₁.isLt]))
        (funext fun j₂ ↦ Fin.ext (by
          have hnot : ¬ (M₁.numStages + j₂.val < M₁.numStages) := by omega
          simp only [Fin.val_cast, Fin.val_natAdd, hnot, ↓reduceDIte]
          exact congrArg (fun k ↦ (x₂ k).val) (Fin.ext (by simp))))
      right_inv := fun x ↦ funext fun j ↦ Fin.ext (by
        by_cases h : j.val < M₁.numStages <;> simp only [h, ↓reduceDIte, Fin.val_cast]
        · exact congrArg (fun k ↦ (x k).val) (Fin.ext rfl)
        · exact congrArg (fun k ↦ (x k).val) (Fin.ext (by dsimp; omega))) }
  have hw : ∀ p : X₁ × X₂, (M₁.add M₂).outcomeWeight f (e p) =
      M₁.outcomeWeight f p.1 * M₂.outcomeWeight f p.2 := fun ⟨x₁, x₂⟩ ↦ by
    change ∏ j : Fin (M₁.numStages + M₂.numStages), _ = _
    rw [Fin.prod_univ_add]; congr 1
    · refine Finset.prod_congr rfl fun j₁ _ ↦ ?_
      rw [show e (x₁, x₂) (Fin.castAdd M₂.numStages j₁) =
        Fin.cast (by simp [MultiQuantumAlgorithm.add, j₁.isLt]) (x₁ j₁) by simp [e, j₁.isLt]]
      exact norm_sq_cast_stage (by simp [MultiQuantumAlgorithm.add, j₁.isLt]) f (x₁ j₁)
    · refine Finset.prod_congr rfl fun j₂ _ ↦ ?_
      have hnot : ¬ (M₁.numStages + j₂.val < M₁.numStages) := by omega
      rw [show e (x₁, x₂) (Fin.natAdd M₁.numStages j₂) =
        Fin.cast (by simp [MultiQuantumAlgorithm.add, hnot]) (x₂ j₂) from Fin.ext (by
          simp only [e, Equiv.coe_fn_mk, Fin.val_natAdd, hnot, ↓reduceDIte, Fin.val_cast]
          exact congrArg (fun k ↦ (x₂ k).val) (Fin.ext (by simp)))]
      exact norm_sq_cast_stage (by simp [MultiQuantumAlgorithm.add, hnot]) f (x₂ j₂)
  rw [M₁.prob_def, M₂.prob_def, (M₁.add M₂).prob_def, Finset.sum_mul_sum, ← Finset.sum_product',
    show ∑ x ∈ Finset.univ.filter (fun x ↦ (M₁.add M₂).post x ∈ C),
      (M₁.add M₂).outcomeWeight f x =
    ∑ p ∈ Finset.univ.filter (fun p ↦ (M₁.add M₂).post (e p) ∈ C),
      (M₁.add M₂).outcomeWeight f (e p) by
    rw [Finset.sum_filter, Finset.sum_filter]; exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm,
    Finset.sum_congr rfl fun p _ ↦ (hw p).symm]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun ⟨x₁, x₂⟩ hp ↦ ?_)
    (fun p _ _ ↦ (M₁.add M₂).outcomeWeight_nonneg f (e p))
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have hinv := e.left_inv (x₁, x₂)
  rw [show (M₁.add M₂).post (e (x₁, x₂)) = M₁.post x₁ + M₂.post x₂ from
    congrArg₂ (· + ·) (congrArg M₁.post (congrArg Prod.fst hinv))
      (congrArg M₂.post (congrArg Prod.snd hinv))]
  exact hsum _ hp.1 _ hp.2

/-- Subadditivity of `multiMinQueryError` for sums of two solution operators in a normed group. -/
theorem multiMinQueryError_add_le {D R G : Type*} [NormedAddCommGroup G]
    (n₁ n₂ : ℕ) (S₁ S₂ : (D → R) → G) (F : Set (D → R)) (θ₁ θ₂ : ℝ) :
    multiMinQueryError (n₁ + n₂) (fun f ↦ S₁ f + S₂ f) F (θ₁ + θ₂) ≤
      multiMinQueryError n₁ S₁ F θ₁ + multiMinQueryError n₂ S₂ F θ₂ := by
  simp only [multiMinQueryError, ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
  intro M₂ hM₂ M₁ hM₁
  refine (iInf₂_le (M₁.add M₂) (by rw [MultiQuantumAlgorithm.totalQueries_add]; omega)).trans
    (iSup₂_le fun f hf ↦ ?_)
  have hfun : (M₁.add M₂).funError (fun g ↦ S₁ g + S₂ g) f (θ₁ + θ₂) ≤
      M₁.funError S₁ f θ₁ + M₂.funError S₂ f θ₂ := by
    simp only [MultiQuantumAlgorithm.funError, ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
    intro ε₂ hε₂ hp₂ ε₁ hε₁ hp₁
    rw [← ENNReal.ofReal_add (le_of_lt hε₁) (le_of_lt hε₂)]
    apply (M₁.add M₂).funError_le_of_prob (fun g ↦ S₁ g + S₂ g) f (θ₁ + θ₂) (by linarith)
    have hmul := prob_add_ge_mul M₁ M₂ f (Metric.closedBall (S₁ f) ε₁)
      (Metric.closedBall (S₂ f) ε₂) (Metric.closedBall (S₁ f + S₂ f) (ε₁ + ε₂))
      (fun g₁ hg₁ g₂ hg₂ ↦ by
        simp only [Metric.mem_closedBall, dist_eq_norm] at hg₁ hg₂ ⊢
        calc ‖(g₁ + g₂) - (S₁ f + S₂ f)‖ = ‖(g₁ - S₁ f) + (g₂ - S₂ f)‖ := by congr 1; abel
          _ ≤ ‖g₁ - S₁ f‖ + ‖g₂ - S₂ f‖ := norm_add_le _ _
          _ ≤ ε₁ + ε₂ := add_le_add hg₁ hg₂)
    have h1 := M₁.prob_le_one f (Metric.closedBall (S₁ f) ε₁)
    have h2 := M₂.prob_le_one f (Metric.closedBall (S₂ f) ε₂)
    exact (show 1 - (θ₁ + θ₂) ≤ M₁.prob f _ * M₂.prob f _ by nlinarith).trans hmul
  exact hfun.trans (add_le_add
    (le_iSup₂ (f := fun g (_ : g ∈ F) ↦ M₁.funError S₁ g θ₁) f hf)
    (le_iSup₂ (f := fun g (_ : g ∈ F) ↦ M₂.funError S₂ g θ₂) f hf))

/-- Subadditivity of single-measurement `minQueryError` for sums of two solution operators
at factor-2 query cost. -/
theorem minQueryError_two_mul_add_le {D R G : Type*} [Nonempty D] [NormedAddCommGroup G]
    (n₁ n₂ : ℕ) (S₁ S₂ : (D → R) → G) (F : Set (D → R)) (θ₁ θ₂ : ℝ) :
    minQueryError (2 * (n₁ + n₂)) (fun f ↦ S₁ f + S₂ f) F (θ₁ + θ₂) ≤
      minQueryError n₁ S₁ F θ₁ + minQueryError n₂ S₂ F θ₂ :=
  (minQueryError_two_mul_le_multiMinQueryError (n₁ + n₂) _ F (θ₁ + θ₂)).trans
    ((multiMinQueryError_add_le n₁ n₂ S₁ S₂ F θ₁ θ₂).trans
      (add_le_add (multiMinQueryError_le_minQueryError n₁ S₁ F θ₁)
        (multiMinQueryError_le_minQueryError n₂ S₂ F θ₂)))

/-! ### Median amplification, Chernoff bound, and sum-of-errors theorem -/

/-- Sample median of a real-valued tuple `v : Fin ν → ℝ`, defined as the
$\lfloor \nu / 2 \rfloor$-th order statistic when $\nu > 0$ and $0$ when $\nu = 0$. -/
noncomputable def realMedian (ν : ℕ) (v : Fin ν → ℝ) : ℝ :=
  if h : 0 < ν then v (Tuple.sort v ⟨ν / 2, Nat.div_lt_self h (by norm_num)⟩) else 0

theorem realMedian_def (ν : ℕ) (v : Fin ν → ℝ) :
    realMedian ν v =
      if h : 0 < ν then v (Tuple.sort v ⟨ν / 2, Nat.div_lt_self h (by norm_num)⟩) else 0 := rfl

@[simp]
theorem realMedian_zero (v : Fin 0 → ℝ) : realMedian 0 v = 0 := by simp [realMedian]

/-- Deterministic median accuracy: if strictly fewer than $\nu / 2$ coordinates of `v : Fin ν → ℝ`
deviate from `y` by more than `ε`, then `|realMedian ν v - y| ≤ ε`. -/
theorem abs_sub_realMedian_le_of_card_lt {ν : ℕ} (hν : 0 < ν) (v : Fin ν → ℝ) (y ε : ℝ)
    (hcard : 2 * (Finset.univ.filter (fun r : Fin ν ↦ ε < |v r - y|)).card < ν) :
    |realMedian ν v - y| ≤ ε := by
  by_contra hgt; push Not at hgt
  let σ := Tuple.sort v; have hmono : Monotone (v ∘ σ) := Tuple.monotone_sort v
  let mid : Fin ν := ⟨ν / 2, Nat.div_lt_self hν (by norm_num)⟩
  have hcard_ge : ∀ (P : Fin ν → Prop) [DecidablePred P],
      (∀ i, P i → ε < |v (σ i) - y|) →
      (Finset.univ.filter P).card ≤ (Finset.univ.filter (fun r : Fin ν ↦ ε < |v r - y|)).card := by
    intro P _ hP
    have hsub : (Finset.univ.filter P).image σ ⊆
        Finset.univ.filter (fun r : Fin ν ↦ ε < |v r - y|) := fun r hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨i, hi, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hP i hi
    exact (Finset.card_image_of_injective _ σ.injective).symm.trans_le (Finset.card_le_card hsub)
  rw [show realMedian ν v = v (σ mid) by simp [realMedian, hν, σ, mid], lt_abs] at hgt
  rcases hgt with hhi | hlo
  · have hge := hcard_ge (fun i ↦ mid ≤ i) fun i hi ↦
      lt_of_lt_of_le (by linarith [show v (σ mid) ≤ v (σ i) from hmono hi]) (le_abs_self _)
    have hlt_le : (Finset.univ.filter (fun i : Fin ν ↦ ¬ mid ≤ i)).card ≤ ν / 2 := by
      have himg : (Finset.univ.filter (fun i : Fin ν ↦ ¬ mid ≤ i)).image Fin.val ⊆
          Finset.range (ν / 2) := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Fin.lt_def, mid] at hi
        exact Finset.mem_range.mpr hi
      simpa [Finset.card_image_of_injective _ Fin.val_injective] using Finset.card_le_card himg
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i ↦ mid ≤ i)
    rw [Finset.card_univ, Fintype.card_fin] at hpart; omega
  · have hge := hcard_ge (fun i ↦ i ≤ mid) fun i hi ↦
      lt_of_lt_of_le (by linarith [show v (σ i) ≤ v (σ mid) from hmono hi]) (neg_le_abs _)
    have hgt_le : (Finset.univ.filter (fun i : Fin ν ↦ ¬ i ≤ mid)).card ≤ ν - (ν / 2 + 1) := by
      have himg : (Finset.univ.filter (fun i : Fin ν ↦ ¬ i ≤ mid)).image Fin.val ⊆
          Finset.Ico (ν / 2 + 1) ν := fun k hk ↦ by
        rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, Fin.lt_def, mid] at hi
        exact Finset.mem_Ico.mpr ⟨by omega, i.isLt⟩
      simpa [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] using
        Finset.card_le_card himg
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun i ↦ i ≤ mid)
    rw [Finset.card_univ, Fintype.card_fin] at hpart; omega

/-- Chernoff–Markov exponential tail bound for $\nu$ independent trials on a finite probability
space with per-trial failure probability at most $1 / 4$:
$\Pr[2 \cdot \#\{r : \mathrm{bad}(x_r)\} \ge \nu] \le e^{-\nu / 8}$. -/
theorem chernoff_bad_count_le {α : Type*} [Fintype α] (ν : ℕ) (w : α → ℝ)
    (hw_nonneg : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1)
    (bad : α → Prop) [DecidablePred bad]
    (hp : ∑ a ∈ Finset.univ.filter bad, w a ≤ 1 / 4) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin ν → α ↦
        ν ≤ 2 * (Finset.univ.filter (fun r : Fin ν ↦ bad (x r))).card),
      ∏ r : Fin ν, w (x r) ≤ Real.exp (-(ν : ℝ) / 8) := by
  let s3 : ℝ := Real.sqrt 3
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ge1 : 1 ≤ s3 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hmarkov : s3 ^ ν * (∑ x ∈ Finset.univ.filter (fun x : Fin ν → α ↦
      ν ≤ 2 * (Finset.univ.filter (fun r : Fin ν ↦ bad (x r))).card),
      ∏ r : Fin ν, w (x r)) ≤ (3 / 2 : ℝ) ^ ν := by
    rw [Finset.mul_sum]
    have hstep1 : ∑ x ∈ Finset.univ.filter (fun x : Fin ν → α ↦
          ν ≤ 2 * (Finset.univ.filter (fun r : Fin ν ↦ bad (x r))).card),
          s3 ^ ν * ∏ r : Fin ν, w (x r) ≤
        ∑ x : Fin ν → α, ∏ r : Fin ν, (if bad (x r) then (3 : ℝ) else 1) * w (x r) := by
      refine (Finset.sum_le_sum fun x hx ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ ↦
          Finset.prod_nonneg fun r _ ↦ mul_nonneg (by split_ifs <;> norm_num) (hw_nonneg (x r)))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
        mul_one]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun r _ ↦ hw_nonneg (x r))
      calc s3 ^ ν ≤ s3 ^ (2 * (Finset.univ.filter (fun r : Fin ν ↦ bad (x r))).card) :=
            pow_le_pow_right₀ hs3_ge1 hx
        _ = (3 : ℝ) ^ (Finset.univ.filter (fun r : Fin ν ↦ bad (x r))).card := by
            rw [pow_mul, hs3_sq]
    have hmgf : (∑ x : Fin ν → α, ∏ r : Fin ν, (if bad (x r) then (3 : ℝ) else 1) * w (x r)) =
        (∑ a : α, (if bad a then (3 : ℝ) else 1) * w a) ^ ν := by
      rw [(Fintype.prod_sum (fun (_ : Fin ν) (a : α) ↦
        (if bad a then (3 : ℝ) else 1) * w a)).symm, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    have hbase : ∑ a : α, (if bad a then (3 : ℝ) else 1) * w a ≤ 3 / 2 := by
      rw [show ∑ a : α, (if bad a then (3 : ℝ) else 1) * w a =
          (∑ a : α, w a) + 2 * ∑ a ∈ Finset.univ.filter bad, w a by
        rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring, hw_sum]; linarith
    exact (hstep1.trans_eq hmgf).trans (pow_le_pow_left₀
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (by split_ifs <;> norm_num) (hw_nonneg a)) hbase ν)
  have hsqrt3 : ∑ x ∈ Finset.univ.filter (fun x : Fin ν → α ↦
      ν ≤ 2 * (Finset.univ.filter (fun r : Fin ν ↦ bad (x r))).card),
      ∏ r : Fin ν, w (x r) ≤ (s3 / 2) ^ ν := by
    rw [← show (3 / 2 : ℝ) / s3 = s3 / 2 by field_simp; linarith [hs3_sq], div_pow]
    exact (le_div_iff₀ (pow_pos hs3_pos ν)).mpr (by linarith)
  refine hsqrt3.trans (le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (le_of_lt (Real.exp_pos _)) ?_)
  have h8_base : (s3 / 2) ^ 8 ≤ Real.exp (-1) := by
    rw [show (s3 / 2) ^ 8 = (81 : ℝ) / 256 by
      rw [show (s3 / 2) ^ 8 = (s3 ^ 2) ^ 4 / (2 : ℝ) ^ 8 by ring, hs3_sq]; norm_num,
      Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  calc ((s3 / 2) ^ ν) ^ 8 = ((s3 / 2) ^ 8) ^ ν := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ (Real.exp (-1)) ^ ν := pow_le_pow_left₀ (by positivity) h8_base ν
    _ = (Real.exp (-(ν : ℝ) / 8)) ^ 8 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; ring

/-- Independent repetition of a real-valued `MultiQuantumAlgorithm` followed by aggregation. -/
def MultiQuantumAlgorithm.repeat {D R : Type*} (ν : ℕ)
    (M : MultiQuantumAlgorithm D R ℝ) (agg : (Fin ν → ℝ) → ℝ) :
    MultiQuantumAlgorithm D R ℝ where
  numStages := ν * M.numStages
  stageAlg idx := M.stageAlg (finProdFinEquiv.symm idx).2
  post x := agg (fun r : Fin ν ↦
    M.post (fun j : Fin M.numStages ↦ Fin.cast (by simp) (x (finProdFinEquiv (r, j)))))

@[simp]
theorem MultiQuantumAlgorithm.totalQueries_repeat {D R : Type*} (ν : ℕ)
    (M : MultiQuantumAlgorithm D R ℝ) (agg : (Fin ν → ℝ) → ℝ) :
    (M.repeat ν agg).totalQueries = ν * M.totalQueries := by
  change ∑ idx : Fin (ν * M.numStages), (M.stageAlg (finProdFinEquiv.symm idx).2).numQueries = _
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [Finset.sum_const, MultiQuantumAlgorithm.totalQueries]

@[simp] theorem MultiQuantumAlgorithm.numStages_repeat {D R : Type*} (ν : ℕ)
    (M : MultiQuantumAlgorithm D R ℝ) (agg : (Fin ν → ℝ) → ℝ) :
    (M.repeat ν agg).numStages = ν * M.numStages := rfl

@[simp] theorem MultiQuantumAlgorithm.stageAlg_repeat {D R : Type*} (ν : ℕ)
    (M : MultiQuantumAlgorithm D R ℝ) (agg : (Fin ν → ℝ) → ℝ) (idx : Fin (ν * M.numStages)) :
    (M.repeat ν agg).stageAlg idx = M.stageAlg (finProdFinEquiv.symm idx).2 := rfl

private lemma prob_repeat_median_ge {D R : Type*} {ν : ℕ} (hν : 1 ≤ ν)
    (M : MultiQuantumAlgorithm D R ℝ) (f : D → R) (y ε : ℝ)
    (hprob : 1 - 1 / 4 ≤ M.prob f (Metric.closedBall y ε)) :
    1 - Real.exp (-(ν : ℝ) / 8) ≤ (M.repeat ν (realMedian ν)).prob f (Metric.closedBall y ε) := by
  classical
  let X := ∀ j : Fin M.numStages, Fin (2 ^ (M.stageAlg j).query.m)
  let Y :=
    ∀ idx : Fin (ν * M.numStages), Fin (2 ^ (M.stageAlg (finProdFinEquiv.symm idx).2).query.m)
  let e : (Fin ν → X) ≃ Y :=
    { toFun := fun xs idx ↦ xs (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      invFun := fun y r j ↦ Fin.cast (by simp) (y (finProdFinEquiv (r, j)))
      left_inv := fun xs ↦ funext fun r ↦ funext fun j ↦ Fin.ext (by
        simp only [Fin.val_cast]
        exact congrArg (fun p : Fin ν × Fin M.numStages ↦ (xs p.1 p.2).val)
          (finProdFinEquiv.symm_apply_apply (r, j)))
      right_inv := fun y ↦ funext fun idx ↦ Fin.ext (by
        simp only [Fin.val_cast]
        exact congrArg (fun i : Fin (ν * M.numStages) ↦ (y i).val)
          (finProdFinEquiv.apply_symm_apply idx)) }
  have hw : ∀ xs : Fin ν → X, (M.repeat ν (realMedian ν)).outcomeWeight f (e xs) =
      ∏ r : Fin ν, M.outcomeWeight f (xs r) := by
    intro xs
    change ∏ idx : Fin (ν * M.numStages),
      ‖((M.stageAlg (finProdFinEquiv.symm idx).2).finalState f).ofLp (e xs idx)‖ ^ 2 = _
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show e xs (finProdFinEquiv (r, j)) = Fin.cast (by simp) (xs r j) from Fin.ext (by
      simp only [e, Equiv.coe_fn_mk, Fin.val_cast]
      exact congrArg (fun p : Fin ν × Fin M.numStages ↦ (xs p.1 p.2).val)
        (finProdFinEquiv.symm_apply_apply (r, j)))]
    exact norm_sq_cast_stage (by simp) f (xs r j)
  have hpost : ∀ xs : Fin ν → X,
      (M.repeat ν (realMedian ν)).post (e xs) = realMedian ν (fun r ↦ M.post (xs r)) := fun xs ↦ by
    simp only [MultiQuantumAlgorithm.repeat]; congr 1; funext r; congr 1
    exact funext (congrFun (congrFun (e.left_inv xs) r))
  let bad : X → Prop := fun x ↦ ε < |M.post x - y|
  have hp_bad : ∑ x ∈ Finset.univ.filter bad, M.outcomeWeight f x ≤ 1 / 4 := by
    rw [show ∑ x ∈ Finset.univ.filter bad, M.outcomeWeight f x =
        M.prob f (Metric.closedBall y ε)ᶜ by
      rw [M.prob_def]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext x; simp [bad, Metric.mem_closedBall, Real.dist_eq], M.prob_compl]; linarith
  have hfail : (M.repeat ν (realMedian ν)).prob f (Metric.closedBall y ε)ᶜ ≤
      Real.exp (-(ν : ℝ) / 8) := by
    rw [(M.repeat ν (realMedian ν)).prob_def, show
      ∑ a ∈ Finset.univ.filter (fun a ↦ (M.repeat ν (realMedian ν)).post a ∈
        (Metric.closedBall y ε)ᶜ), (M.repeat ν (realMedian ν)).outcomeWeight f a =
      ∑ xs ∈ Finset.univ.filter (fun xs ↦ (M.repeat ν (realMedian ν)).post (e xs) ∈
        (Metric.closedBall y ε)ᶜ), ∏ r : Fin ν, M.outcomeWeight f (xs r) by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine (Fintype.sum_equiv e _ _ fun xs ↦ ?_).symm; split_ifs <;> simp [hw xs]]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun xs hxs ↦ ?_)
      (fun xs _ _ ↦ Finset.prod_nonneg fun r _ ↦ M.outcomeWeight_nonneg f (xs r))).trans
      (chernoff_bad_count_le ν (M.outcomeWeight f) (M.outcomeWeight_nonneg f)
        (M.sum_outcomeWeight f) bad hp_bad)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
      Metric.mem_closedBall, Real.dist_eq, not_le, hpost] at hxs ⊢
    by_contra hlt; push Not at hlt
    linarith [abs_sub_realMedian_le_of_card_lt (by omega) (fun r ↦ M.post (xs r)) y ε hlt]
  rw [(M.repeat ν (realMedian ν)).prob_compl] at hfail; linarith

private noncomputable def multiSum {D R : Type*} :
    (k : ℕ) → (Fin k → MultiQuantumAlgorithm D R ℝ) → MultiQuantumAlgorithm D R ℝ
  | 0, _ => { numStages := 0, stageAlg := Fin.elim0, post := fun _ ↦ 0 }
  | k + 1, M => (multiSum k (fun ℓ ↦ M ℓ.castSucc)).add (M (Fin.last k))

private lemma totalQueries_multiSum {D R : Type*} :
    (k : ℕ) → (M : Fin k → MultiQuantumAlgorithm D R ℝ) →
    (multiSum k M).totalQueries = ∑ ℓ : Fin k, (M ℓ).totalQueries
  | 0, _ => by simp [multiSum, MultiQuantumAlgorithm.totalQueries]
  | k + 1, M => by
    rw [multiSum, MultiQuantumAlgorithm.totalQueries_add,
      totalQueries_multiSum k (fun ℓ ↦ M ℓ.castSucc), Fin.sum_univ_castSucc]

private lemma prob_multiSum_closedBall_ge {D R : Type*} :
    (k : ℕ) → (M : Fin k → MultiQuantumAlgorithm D R ℝ) → (f : D → R) →
    (S : Fin k → ℝ) → (r : Fin k → ℝ) → (θ : Fin k → ℝ) →
    (∀ ℓ, 1 - θ ℓ ≤ (M ℓ).prob f (Metric.closedBall (S ℓ) (r ℓ))) →
    1 - ∑ ℓ : Fin k, θ ℓ ≤
      (multiSum k M).prob f (Metric.closedBall (∑ ℓ : Fin k, S ℓ) (∑ ℓ : Fin k, r ℓ))
  | 0, M, f, _, _, _, _ => by
    classical
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    rw [(multiSum 0 M).prob_def, show Finset.univ.filter
        (fun x ↦ (multiSum 0 M).post x ∈ Metric.closedBall (0 : ℝ) 0) = Finset.univ by
      ext x; simp [multiSum], (multiSum 0 M).sum_outcomeWeight f]
  | k + 1, M, f, S, r, θ, hprob => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    let Mprev := multiSum k (fun ℓ ↦ M ℓ.castSucc)
    let C₁ := Metric.closedBall (∑ ℓ : Fin k, S ℓ.castSucc) (∑ ℓ : Fin k, r ℓ.castSucc)
    let C₂ := Metric.closedBall (S (Fin.last k)) (r (Fin.last k))
    have ih := prob_multiSum_closedBall_ge k (fun ℓ ↦ M ℓ.castSucc) f
      (fun ℓ ↦ S ℓ.castSucc) (fun ℓ ↦ r ℓ.castSucc) (fun ℓ ↦ θ ℓ.castSucc)
      (fun ℓ ↦ hprob ℓ.castSucc)
    have hlast := hprob (Fin.last k)
    have hmul := prob_add_ge_mul Mprev (M (Fin.last k)) f C₁ C₂
      (Metric.closedBall ((∑ ℓ : Fin k, S ℓ.castSucc) + S (Fin.last k))
        ((∑ ℓ : Fin k, r ℓ.castSucc) + r (Fin.last k)))
      (fun g₁ hg₁ g₂ hg₂ ↦ by
        simp only [C₁, C₂, Metric.mem_closedBall, Real.dist_eq] at hg₁ hg₂ ⊢
        calc |(g₁ + g₂) - ((∑ ℓ : Fin k, S ℓ.castSucc) + S (Fin.last k))| =
              |(g₁ - ∑ ℓ : Fin k, S ℓ.castSucc) + (g₂ - S (Fin.last k))| := by ring_nf
          _ ≤ |g₁ - ∑ ℓ : Fin k, S ℓ.castSucc| + |g₂ - S (Fin.last k)| := abs_add_le _ _
          _ ≤ (∑ ℓ : Fin k, r ℓ.castSucc) + r (Fin.last k) := add_le_add hg₁ hg₂)
    have h1 := Mprev.prob_le_one f C₁; have h2 := (M (Fin.last k)).prob_le_one f C₂
    exact (show 1 - ((∑ ℓ : Fin k, θ ℓ.castSucc) + θ (Fin.last k)) ≤
      Mprev.prob f C₁ * (M (Fin.last k)).prob f C₂ by nlinarith).trans hmul

/-- Error-of-sum inequality for multi-measurement quantum algorithms (Heinrich 2003, Corollary 2):
if $\nu_0, \dots, \nu_{k-1} \ge 1$ satisfy $\sum_{\ell=0}^{k-1} e^{-\nu_\ell / 8} \le 1/4$, then
$e_{\sum \nu_\ell n_\ell}^{\mathrm{multi}}(\sum_\ell S_\ell, F, 1/4) \le
\sum_\ell e_{n_\ell}^{\mathrm{multi}}(S_\ell, F, 1/4)$. -/
theorem multiMinQueryErrorStd_sum_le {D R : Type*}
    (k : ℕ) (S : Fin k → (D → R) → ℝ) (F : Set (D → R)) (ν n : Fin k → ℕ)
    (hν : ∀ ℓ, 1 ≤ ν ℓ) (hsum : ∑ ℓ : Fin k, Real.exp (-(ν ℓ : ℝ) / 8) ≤ 1 / 4) :
    multiMinQueryErrorStd (∑ ℓ : Fin k, ν ℓ * n ℓ) (fun f ↦ ∑ ℓ : Fin k, S ℓ f) F ≤
      ∑ ℓ : Fin k, multiMinQueryErrorStd (n ℓ) (S ℓ) F := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    let M₀ : MultiQuantumAlgorithm D R ℝ := multiSum 0 Fin.elim0
    refine (iInf₂_le M₀ (by simp [M₀, totalQueries_multiSum])).trans (iSup₂_le fun f _ ↦ ?_)
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_; rw [zero_add]
    have hδpos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
    have h0 := prob_multiSum_closedBall_ge (D := D) (R := R) 0 Fin.elim0 f Fin.elim0 Fin.elim0
      Fin.elim0 (fun j ↦ Fin.elim0 j)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h0
    have hm := M₀.prob_mono f (Metric.closedBall_subset_closedBall (x := (0 : ℝ)) (le_of_lt hδpos))
    simpa [ENNReal.ofReal_coe_nnreal] using
      M₀.funError_le_of_prob (fun _ ↦ (0 : ℝ)) f (1 / 4) hδpos (by linarith)
  · by_cases htop : ∃ ℓ : Fin k, multiMinQueryErrorStd (n ℓ) (S ℓ) F = ⊤
    · rcases htop with ⟨ℓ₀, hℓ₀⟩
      rw [ENNReal.sum_eq_top.mpr ⟨ℓ₀, Finset.mem_univ ℓ₀, hℓ₀⟩]; exact le_top
    · push Not at htop
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
      have hδpos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      let r : Fin k → ℝ := fun ℓ ↦ (multiMinQueryErrorStd (n ℓ) (S ℓ) F).toReal + (δ : ℝ) / (k : ℝ)
      have hr_pos : ∀ ℓ, 0 < r ℓ := fun ℓ ↦
        add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (div_pos hδpos hkpos)
      have hex : ∀ ℓ : Fin k, ∃ M : MultiQuantumAlgorithm D R ℝ,
          M.totalQueries ≤ n ℓ ∧ M.algError (S ℓ) F (1 / 4) < ENNReal.ofReal (r ℓ) := fun ℓ ↦ by
        have hlt : multiMinQueryErrorStd (n ℓ) (S ℓ) F < ENNReal.ofReal (r ℓ) := by
          rw [← ENNReal.ofReal_toReal (htop ℓ)]
          exact (ENNReal.ofReal_lt_ofReal_iff (hr_pos ℓ)).mpr
            (lt_add_of_pos_right _ (div_pos hδpos hkpos))
        simp only [multiMinQueryErrorStd, multiMinQueryError, iInf_lt_iff] at hlt
        rcases hlt with ⟨M, hq, herr⟩; exact ⟨M, hq, herr⟩
      choose M hM_q hM_err using hex
      let M' := fun ℓ ↦ (M ℓ).repeat (ν ℓ) (realMedian (ν ℓ))
      let Mtot : MultiQuantumAlgorithm D R ℝ := multiSum k M'
      refine (iInf₂_le Mtot (by
        rw [totalQueries_multiSum]
        exact Finset.sum_le_sum fun ℓ _ ↦ by
          rw [MultiQuantumAlgorithm.totalQueries_repeat]
          exact Nat.mul_le_mul_left _ (hM_q ℓ))).trans (iSup₂_le fun f hf ↦ ?_)
      have hprob_each : ∀ ℓ : Fin k,
          1 - Real.exp (-(ν ℓ : ℝ) / 8) ≤ (M' ℓ).prob f (Metric.closedBall (S ℓ f) (r ℓ)) :=
        fun ℓ ↦ prob_repeat_median_ge (hν ℓ) (M ℓ) f (S ℓ f) (r ℓ)
          ((M ℓ).prob_closedBall_of_funError_lt (S ℓ) f (1 / 4)
            (lt_of_le_of_lt
              (le_iSup₂ (f := fun g (_ : g ∈ F) ↦ (M ℓ).funError (S ℓ) g (1 / 4)) f hf)
              (hM_err ℓ)))
      have hprob_tot : 1 - (1 / 4 : ℝ) ≤
          Mtot.prob f (Metric.closedBall (∑ ℓ : Fin k, S ℓ f) (∑ ℓ : Fin k, r ℓ)) := by
        linarith [prob_multiSum_closedBall_ge k M' f (fun ℓ ↦ S ℓ f) r
          (fun ℓ ↦ Real.exp (-(ν ℓ : ℝ) / 8)) hprob_each]
      refine (Mtot.funError_le_of_prob (fun g ↦ ∑ ℓ : Fin k, S ℓ g) f (1 / 4)
        (Finset.sum_pos (fun ℓ _ ↦ hr_pos ℓ) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩))
        hprob_tot).trans (le_of_eq ?_)
      rw [show ∑ ℓ : Fin k, r ℓ =
          (∑ ℓ : Fin k, (multiMinQueryErrorStd (n ℓ) (S ℓ) F).toReal) + (δ : ℝ) by
        simp only [r, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; congr 1; field_simp [ne_of_gt hkpos],
        ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (le_of_lt hδpos),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg), ENNReal.ofReal_coe_nnreal]
      congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ ENNReal.ofReal_toReal (htop ℓ)

/-- Error-of-sum inequality for single-measurement quantum algorithms at factor-2 query cost. -/
theorem minQueryErrorStd_two_mul_sum_le {D R : Type*} [Nonempty D]
    (k : ℕ) (S : Fin k → (D → R) → ℝ) (F : Set (D → R)) (ν n : Fin k → ℕ)
    (hν : ∀ ℓ, 1 ≤ ν ℓ) (hsum : ∑ ℓ : Fin k, Real.exp (-(ν ℓ : ℝ) / 8) ≤ 1 / 4) :
    minQueryErrorStd (2 * ∑ ℓ : Fin k, ν ℓ * n ℓ) (fun f ↦ ∑ ℓ : Fin k, S ℓ f) F ≤
      ∑ ℓ : Fin k, minQueryErrorStd (n ℓ) (S ℓ) F :=
  (minQueryError_two_mul_le_multiMinQueryError _ _ F (1 / 4)).trans
    ((multiMinQueryErrorStd_sum_le k S F ν n hν hsum).trans
      (Finset.sum_le_sum fun ℓ _ ↦ multiMinQueryError_le_minQueryError (n ℓ) (S ℓ) F (1 / 4)))

/-! ### Uniform discretization maps and exact finite-sample evaluation -/

/-- Uniform $m^*$-bit discretization encoder $\beta : \mathbb{R} \to \{0, \dots, 2^{m^*} - 1\}$,
defined by $\beta(z) = \min((\lfloor 2^{m^*/2} z + 2^{m^* - 1} \rfloor)_+, 2^{m^*} - 1)$. -/
noncomputable def discretizeBeta (m_star : ℕ) (z : ℝ) : Fin (2 ^ m_star) :=
  ⟨min (⌊(2 : ℝ) ^ ((m_star : ℝ) / 2) * z + (2 : ℝ) ^ ((m_star : ℝ) - 1)⌋.toNat) (2 ^ m_star - 1),
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by positivity) (by norm_num))⟩

/-- Uniform $m^*$-bit discretization decoder $\gamma : \{0, \dots, 2^{m^*} - 1\} \to \mathbb{R}$,
defined by $\gamma(y) = 2^{-m^*/2} y - 2^{m^*/2 - 1}$. -/
noncomputable def discretizeGamma (m_star : ℕ) (y : Fin (2 ^ m_star)) : ℝ :=
  (2 : ℝ) ^ (-(m_star : ℝ) / 2) * (y.val : ℝ) - (2 : ℝ) ^ ((m_star : ℝ) / 2 - 1)

theorem discretizeBeta_def (m_star : ℕ) (z : ℝ) :
    discretizeBeta m_star z =
      ⟨min (⌊(2 : ℝ) ^ ((m_star : ℝ) / 2) * z + (2 : ℝ) ^ ((m_star : ℝ) - 1)⌋.toNat)
          (2 ^ m_star - 1),
        Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (by positivity) (by norm_num))⟩ := rfl

theorem discretizeGamma_def (m_star : ℕ) (y : Fin (2 ^ m_star)) :
    discretizeGamma m_star y =
      (2 : ℝ) ^ (-(m_star : ℝ) / 2) * (y.val : ℝ) - (2 : ℝ) ^ ((m_star : ℝ) / 2 - 1) := rfl

/-- Discretization error bound: for any $m^* \in \mathbb{N}$ and $|z| \le 2^{m^*/2 - 1}$,
$|z - \gamma(\beta(z))| \le 2^{-m^*/2}$. -/
theorem abs_sub_discretizeGamma_discretizeBeta_le (m_star : ℕ)
    {z : ℝ} (hz : |z| ≤ (2 : ℝ) ^ ((m_star : ℝ) / 2 - 1)) :
    |z - discretizeGamma m_star (discretizeBeta m_star z)| ≤ (2 : ℝ) ^ (-(m_star : ℝ) / 2) := by
  let a : ℝ := (2 : ℝ) ^ ((m_star : ℝ) / 2)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha_inv : (2 : ℝ) ^ (-(m_star : ℝ) / 2) = a⁻¹ := by rw [neg_div, Real.rpow_neg (by norm_num)]
  have hhalf : a * (2 : ℝ) ^ ((m_star : ℝ) / 2 - 1) = (2 : ℝ) ^ ((m_star : ℝ) - 1) := by
    rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have htwo : 2 * (2 : ℝ) ^ ((m_star : ℝ) - 1) = (2 ^ m_star : ℕ) := by
    calc 2 * (2 : ℝ) ^ ((m_star : ℝ) - 1) =
          (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((m_star : ℝ) - 1) := by simp
      _ = (2 : ℝ) ^ (m_star : ℝ) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ = (2 ^ m_star : ℕ) := by rw [Real.rpow_natCast]; norm_cast
  let u : ℝ := a * z + (2 : ℝ) ^ ((m_star : ℝ) - 1); have hz_bounds := abs_le.mp hz
  have hu_nonneg : 0 ≤ u := by
    have := mul_le_mul_of_nonneg_left hz_bounds.1 (le_of_lt ha_pos); dsimp [u]; linarith [hhalf]
  have hu_le : u ≤ (2 ^ m_star : ℕ) := by
    have := mul_le_mul_of_nonneg_left hz_bounds.2 (le_of_lt ha_pos)
    dsimp [u]; linarith [hhalf, htwo]
  rw [show z - discretizeGamma m_star (discretizeBeta m_star z) =
      a⁻¹ * (u - ((discretizeBeta m_star z).val : ℝ)) by
    rw [discretizeGamma_def, ha_inv,
      show (2 : ℝ) ^ ((m_star : ℝ) / 2 - 1) = a⁻¹ * (2 : ℝ) ^ ((m_star : ℝ) - 1) by
        rw [← hhalf, inv_mul_cancel_left₀ (ne_of_gt ha_pos)],
      show z = a⁻¹ * (a * z) by rw [inv_mul_cancel_left₀ (ne_of_gt ha_pos)]]
    dsimp only [u]; ring, ha_inv, abs_mul, abs_of_pos (inv_pos.mpr ha_pos)]
  suffices h : |u - ((discretizeBeta m_star z).val : ℝ)| ≤ 1 by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos.mpr ha_pos))
  have hfl_nonneg : 0 ≤ ⌊u⌋ := Int.floor_nonneg.mpr hu_nonneg
  have h2pow_pos : 1 ≤ 2 ^ m_star := Nat.one_le_pow m_star 2 (by norm_num)
  by_cases hlt : u < (2 ^ m_star : ℕ)
  · have htoNat_le : ⌊u⌋.toNat ≤ 2 ^ m_star - 1 := by
      have := (Int.toNat_lt hfl_nonneg).mpr (Int.floor_lt.mpr (by exact_mod_cast hlt)); omega
    have hval : ((discretizeBeta m_star z).val : ℝ) = (⌊u⌋ : ℝ) := by
      change ((min ⌊u⌋.toNat (2 ^ m_star - 1) : ℕ) : ℝ) = (⌊u⌋ : ℝ)
      rw [min_eq_left htoNat_le]; exact_mod_cast Int.toNat_of_nonneg hfl_nonneg
    rw [hval, abs_le]; exact ⟨by linarith [Int.floor_le u], by linarith [Int.lt_floor_add_one u]⟩
  · have hueq : u = (2 ^ m_star : ℕ) := le_antisymm hu_le (le_of_not_gt hlt)
    have hval : ((discretizeBeta m_star z).val : ℝ) = ((2 ^ m_star - 1 : ℕ) : ℝ) := by
      change ((min ⌊u⌋.toNat (2 ^ m_star - 1) : ℕ) : ℝ) = _
      rw [hueq, Int.floor_natCast, Int.toNat_natCast, min_eq_right (Nat.sub_le _ _)]
    rw [hval, hueq, Nat.cast_sub h2pow_pos, Nat.cast_one]; norm_num

private lemma minQueryError_zero_of_finite_eval {D : Type*} [Nonempty D]
    (k m_star : ℕ) (pts : Fin k → D) (β : ℝ → Fin (2 ^ m_star))
    (φ : (Fin k → Fin (2 ^ m_star)) → ℝ) (F : Set (D → ℝ)) :
    minQueryError k (fun f ↦ φ (fun r ↦ β (f (pts r)))) F 0 = 0 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact minQueryError_eq_zero_of_const 0 _ F 0 le_rfl (φ Fin.elim0)
      (fun _ _ ↦ congrArg φ (funext fun r ↦ r.elim0))
  · let kBits := Nat.clog 2 k; have hk_le : k ≤ 2 ^ kBits := Nat.le_pow_clog (by norm_num) k
    let Tot := kBits + m_star + k * m_star
    have hm_tot : kBits + m_star ≤ Tot := by omega
    have hrest : Tot - kBits - m_star = k * m_star := by omega
    let eA := Fintype.equivFinOfCardEq
      (show Fintype.card (Fin k → Fin (2 ^ m_star)) = 2 ^ (Tot - kBits - m_star) by
        rw [Fintype.card_pi]; simp [Finset.prod_const, ← pow_mul, mul_comm m_star k, hrest])
    let Q : QuantumQuery D ℝ := {
      m := Tot, m' := kBits, m'' := m_star, hm := hm_tot
      Z := {j : Fin (2 ^ kBits) | j.val < k}, hZ := ⟨⟨0, by positivity⟩, hk⟩
      τ := fun ⟨j, hj⟩ ↦ pts ⟨j.val, hj⟩, β := β
    }
    let eState : Fin (2 ^ kBits) × Fin (2 ^ m_star) × (Fin k → Fin (2 ^ m_star)) ≃ Fin (2 ^ Tot) :=
      { toFun := fun ⟨idx, out, a⟩ ↦ (registerEquiv Q.hm).symm (idx, out, eA a)
        invFun := fun i ↦ let r := registerEquiv Q.hm i; (r.1, r.2.1, eA.symm r.2.2)
        left_inv := fun ⟨_, _, _⟩ ↦ by simp
        right_inv := fun _ ↦ by simp }
    have heState_eq : ∀ idx out a,
        eState (idx, out, a) = (registerEquiv Q.hm).symm (idx, out, eA a) := fun _ _ _ ↦ rfl
    let rPad (r : Fin k) : Fin (2 ^ kBits) := ⟨r.val, lt_of_lt_of_le r.isLt hk_le⟩
    let routeReg (r : Fin k) :
        Equiv.Perm (Fin (2 ^ kBits) × Fin (2 ^ m_star) × (Fin k → Fin (2 ^ m_star))) :=
      { toFun := fun ⟨idx, out, a⟩ ↦ (addMod idx (rPad r), a r, Function.update a r out)
        invFun := fun ⟨idx, out, a⟩ ↦ (subMod idx (rPad r), a r, Function.update a r out)
        left_inv := fun ⟨_, _, _⟩ ↦ by ext <;> simp
        right_inv := fun ⟨_, _, _⟩ ↦ by ext <;> simp }
    let routePerm (r : Fin k) := (eState.symm.trans (routeReg r)).trans eState
    let routeU (r : Fin k) := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (routePerm r)
    have hsum1 : ∑ _ : Fin k, (1 : ℕ) = k := by simp
    let A : QuantumAlgorithm D ℝ ℝ := {
      query := Q, numQueries := k
      unitaries := fun i ↦ concatUnitariesAux k (fun _ ↦ 1)
        (fun r ↦ singleQueryUnitaries (routeU r) (routeU r).symm) (i.cast (by rw [hsum1]))
      initState := eState (⟨0, by positivity⟩, ⟨0, by positivity⟩, fun _ ↦ ⟨0, by positivity⟩)
      output := fun idx ↦ φ (eState.symm idx).2.2
    }
    apply le_antisymm _ bot_le
    refine (minQueryError_le_of_alg A le_rfl _ F 0).trans (iSup₂_le fun f _ ↦ ?_)
    let stepPerm (r : Fin k) := ((routePerm r).trans (Q.queryPerm f)).trans (routePerm r).symm
    have hstep : ∀ (r : Fin k) (a : Fin k → Fin (2 ^ m_star)), a r = ⟨0, by positivity⟩ →
        stepPerm r (eState (⟨0, by positivity⟩, ⟨0, by positivity⟩, a)) =
          eState (⟨0, by positivity⟩, ⟨0, by positivity⟩, Function.update a r (β (f (pts r)))) := by
      intro r a har
      simp only [stepPerm, Equiv.trans_apply, routePerm, Equiv.symm_trans_apply, Equiv.symm_symm,
        Equiv.symm_apply_apply]
      dsimp only [routeReg, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]; rw [addMod_zero_left]
      rw [show Q.queryPerm f (eState (rPad r, a r, Function.update a r ⟨0, by positivity⟩)) =
            eState (rPad r, β (f (pts r)), Function.update a r ⟨0, by positivity⟩) by
          rw [heState_eq, Q.queryPerm_apply_register_mem f (show rPad r ∈ Q.Z from r.isLt),
            har, addMod_zero_left, ← heState_eq], Equiv.symm_apply_apply]
      simp only [subMod_self, Function.update_self, Function.update_idem]
    let kFinal := eState (⟨0, by positivity⟩, ⟨0, by positivity⟩, fun r ↦ β (f (pts r)))
    have hfinal : A.finalState f = EuclideanSpace.single kFinal 1 := by
      rw [QuantumAlgorithm.finalState_def, QuantumAlgorithm.evalOp_def]
      change evalOpAux Q f k
        (fun i ↦ concatUnitariesAux k (fun _ ↦ 1) _ (i.cast (by rw [hsum1]))) _ = _
      rw [evalOpAux_cast Q f hsum1.symm, evalOpAux_concatUnitariesAux,
        show (fun r : Fin k ↦ evalOpAux Q f 1 (singleQueryUnitaries (routeU r) (routeU r).symm)) =
          fun r ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (stepPerm r) from funext fun r ↦ by
            rw [evalOpAux_singleQueryUnitaries]
            simp only [routeU, Q.unitary_def, LinearIsometryEquiv.piLpCongrLeft_symm,
              piLpCongrLeft_trans_eq, stepPerm],
        composeFin_piLpCongrLeft, EuclideanSpace.piLpCongrLeft_single]; congr 1
      simpa only [Fin.is_lt, ↓reduceIte] using composePerm_update_fin
        (fun a ↦ eState (⟨0, by positivity⟩, ⟨0, by positivity⟩, a)) stepPerm
        (fun _ ↦ ⟨0, by positivity⟩) (fun r ↦ β (f (pts r))) hstep k le_rfl
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_; simp only [bot_eq_zero, zero_add]
    have hprob : 1 - (0 : ℝ) ≤
        A.prob f (Metric.closedBall (φ (fun r ↦ β (f (pts r)))) (δ : ℝ)) := by
      rw [sub_zero, A.prob_def, hfinal]
      have hmem : kFinal ∈ Finset.univ.filter
          (fun i ↦ A.output i ∈ Metric.closedBall (φ (fun r ↦ β (f (pts r)))) (δ : ℝ)) := by
        simp [A, kFinal, Metric.mem_closedBall]
      have hsingle := Finset.single_le_sum
        (f := fun i ↦ ‖(EuclideanSpace.single kFinal (1 : ℂ)).ofLp i‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hmem
      have h1 : ‖(EuclideanSpace.single kFinal (1 : ℂ)).ofLp kFinal‖ ^ 2 = 1 := by
        simp [EuclideanSpace.single]
      linarith
    have hfe := A.funError_le_of_prob (fun g ↦ φ (fun r ↦ β (g (pts r)))) f 0
      (NNReal.coe_pos.mpr hδ) hprob
    rwa [ENNReal.ofReal_coe_nnreal] at hfe

/-- Exact $k$-query deterministic evaluation: any solution operator that agrees on `F` with a
linear combination of $k$ point evaluations of functions uniformly bounded at those points has
zero $k$-query quantum error even at failure threshold $\theta = 0$. -/
theorem minQueryError_zero_of_finite_linear_eval {D : Type*} [Nonempty D]
    (k : ℕ) (w : Fin k → ℝ) (pts : Fin k → D)
    (S : (D → ℝ) → ℝ) (F : Set (D → ℝ)) (M : ℝ)
    (hS : ∀ f ∈ F, S f = ∑ r : Fin k, w r * f (pts r))
    (hM : ∀ f ∈ F, ∀ r : Fin k, |f (pts r)| ≤ M) :
    minQueryError k S F 0 = 0 := by
  apply le_antisymm _ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_; simp only [bot_eq_zero, zero_add]
  have hε : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  let W : ℝ := ∑ r : Fin k, |w r|
  obtain ⟨s₁, hs₁⟩ := exists_nat_gt (max M 0); obtain ⟨s₂, hs₂⟩ := exists_nat_gt (W / (δ : ℝ))
  let s : ℕ := max 1 (max (s₁ + 1) s₂); have hs_ge1 : 1 ≤ s := le_max_left _ _
  let m_star : ℕ := 2 * s
  have hM_le : M ≤ (2 : ℝ) ^ ((m_star : ℝ) / 2 - 1) := by
    rw [show (m_star : ℝ) / 2 - 1 = ((s - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hs_ge1]; push_cast [m_star]; ring, Real.rpow_natCast]
    have h1 : (s₁ : ℝ) ≤ (s - 1 : ℕ) := by exact_mod_cast (show s₁ ≤ s - 1 by omega)
    have h3 : ((s - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (s - 1) := by exact_mod_cast Nat.lt_two_pow_self
    linarith [le_max_left M 0]
  have hW_le : W * (2 : ℝ) ^ (-(m_star : ℝ) / 2) ≤ (δ : ℝ) := by
    rw [show (2 : ℝ) ^ (-(m_star : ℝ) / 2) = ((2 : ℝ) ^ s)⁻¹ by
      rw [neg_div, Real.rpow_neg (by norm_num),
        show (m_star : ℝ) / 2 = (s : ℝ) by push_cast [m_star]; ring, Real.rpow_natCast],
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have h1 : (s₂ : ℝ) ≤ s := by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : (s : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : W / (δ : ℝ) < (2 : ℝ) ^ s := lt_trans (lt_of_lt_of_le hs₂ h1) h2
    rw [div_lt_iff₀ hε] at h3; linarith
  let S_disc (f : D → ℝ) : ℝ :=
    ∑ r : Fin k, w r * discretizeGamma m_star (discretizeBeta m_star (f (pts r)))
  have hpert := minQueryError_perturbation k S S_disc F 0 (le_of_lt hε) fun f hf ↦ by
    rw [Real.dist_eq, hS f hf, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; simp_rw [← mul_sub, abs_mul]
    refine (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
      (abs_sub_discretizeGamma_discretizeBeta_le m_star ((hM f hf r).trans hM_le))
      (abs_nonneg _)).trans ?_
    rw [← Finset.sum_mul]; exact hW_le
  rw [minQueryError_zero_of_finite_eval k m_star pts (discretizeBeta m_star)
    (fun a ↦ ∑ r : Fin k, w r * discretizeGamma m_star (a r)) F, zero_add,
    ENNReal.ofReal_coe_nnreal] at hpert; exact hpert

/-- Exact $k$-query deterministic evaluation for multi-measurement quantum algorithms. -/
theorem multiMinQueryError_zero_of_finite_linear_eval {D : Type*} [Nonempty D]
    (k : ℕ) (w : Fin k → ℝ) (pts : Fin k → D) (S : (D → ℝ) → ℝ) (F : Set (D → ℝ)) (M : ℝ)
    (hS : ∀ f ∈ F, S f = ∑ r : Fin k, w r * f (pts r))
    (hM : ∀ f ∈ F, ∀ r : Fin k, |f (pts r)| ≤ M) :
    multiMinQueryError k S F 0 = 0 :=
  le_antisymm ((multiMinQueryError_le_minQueryError k S F 0).trans_eq
    (minQueryError_zero_of_finite_linear_eval k w pts S F M hS hM)) bot_le
end QuantumQuery
end
