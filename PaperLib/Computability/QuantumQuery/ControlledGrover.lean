module

public import PaperLib.Computability.QuantumQuery.PhaseEstimation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Controlled-Query Architecture and Work-Space Grover Evolution

This module provides the dyadic $[0, 1]$-discretization, prefix uniform superposition unitaries,
flag-controlled quantum query embedding, and reusable controlled-Grover work-space evolution
underlying Brassard–Høyer–Mosca–Tapp (2000) quantum amplitude estimation and
Boyer–Brassard–Høyer–Tapp (1998) quantum search in Heinrich's quantum query model (`QuantumQuery`).

## Main declarations

- `QuantumQuery.unitIntervalBeta`, `QuantumQuery.unitIntervalGamma`: $m^*$-bit dyadic
  discretization of $[0, 1]$ with pointwise underestimation (`unitIntervalGamma_beta_le`) and
  error at most $2^{-m^*}$ (`abs_sub_unitIntervalGamma_beta_le`).
- `QuantumQuery.prefixUniformVec`, `QuantumQuery.prefixUniformUnitary`: uniform superposition over
  the first $M$ basis states of `Fin (2 ^ k)` and the unitary preparing it from $|0\rangle$.
- `QuantumQuery.bhmtStateEquiv`, `QuantumQuery.bhmtQuery`, `QuantumQuery.bhmtWorkCtrlEquiv`,
  `QuantumQuery.bhmtWorkPerm`, `QuantumQuery.bhmtWorkQuery`, `QuantumQuery.bhmtQuery_unitary_conj`:
  flag-controlled query architecture splitting the register into work space $W$ and control
  register `Fin (2 ^ t)`.
- `QuantumQuery.workToggle`, `QuantumQuery.workNegX`, `QuantumQuery.buildWorkGroverChain`,
  `QuantumQuery.bhmtWorkEvolution`: controlled-Grover work-space circuit evolution shared by
  amplitude estimation and quantum search.
-/

@[expose] public section

namespace QuantumQuery

/-! ### Dyadic `[0, 1]` discretization -/

section Discretization

/-- Discrete `[0, 1]`-encoding `β` mapping `z ∈ ℝ` to
`min (2^{m*} - 1) ⌊2^{m*} * clamp(z, 0, 1)⌋`. -/
noncomputable def unitIntervalBeta (m_star : ℕ) (z : ℝ) : Fin (2 ^ m_star) :=
  ⟨min (2 ^ m_star - 1) (Nat.floor (((2 ^ m_star : ℕ) : ℝ) * max 0 (min 1 z))),
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) Nat.one_pos)⟩

theorem unitIntervalBeta_def (m_star : ℕ) (z : ℝ) :
    (unitIntervalBeta m_star z).val =
      min (2 ^ m_star - 1) (Nat.floor (((2 ^ m_star : ℕ) : ℝ) * max 0 (min 1 z))) :=
  rfl

@[simp]
theorem unitIntervalBeta_zero (m_star : ℕ) : unitIntervalBeta m_star 0 = 0 := by
  ext
  simp [unitIntervalBeta_def]

/-- Decoded dyadic value `y / 2^{m*}` in `[0, 1]`. -/
noncomputable def unitIntervalGamma (m_star : ℕ) (y : Fin (2 ^ m_star)) : ℝ :=
  (y.val : ℝ) / ((2 ^ m_star : ℕ) : ℝ)

theorem unitIntervalGamma_def (m_star : ℕ) (y : Fin (2 ^ m_star)) :
    unitIntervalGamma m_star y = (y.val : ℝ) / ((2 ^ m_star : ℕ) : ℝ) :=
  rfl

@[simp]
theorem unitIntervalGamma_zero (m_star : ℕ) : unitIntervalGamma m_star 0 = 0 := by
  simp [unitIntervalGamma_def]

/-- Every decoded dyadic value `unitIntervalGamma m_star y` lies in `[0, 1]`. -/
theorem unitIntervalGamma_mem {m_star : ℕ} (y : Fin (2 ^ m_star)) :
    0 ≤ unitIntervalGamma m_star y ∧ unitIntervalGamma m_star y ≤ 1 := by
  have hden : (0 : ℝ) < ((2 ^ m_star : ℕ) : ℝ) := by positivity
  refine ⟨by rw [unitIntervalGamma_def]; positivity, ?_⟩
  rw [unitIntervalGamma_def, div_le_one hden]; exact_mod_cast le_of_lt y.isLt

/-- For `z ∈ [0, 1]`, the dyadic round-trip underestimates `z`. -/
theorem unitIntervalGamma_beta_le (m_star : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    unitIntervalGamma m_star (unitIntervalBeta m_star z) ≤ z := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m_star := by positivity
  have hpow : ((2 ^ m_star : ℕ) : ℝ) = (2 : ℝ) ^ m_star := by push_cast; rfl
  have hclamp : max 0 (min 1 z) = z := by rw [min_eq_right hz1, max_eq_right hz0]
  rw [unitIntervalGamma_def, unitIntervalBeta_def, hpow, hclamp, div_le_iff₀ h2pos]
  calc ((min (2 ^ m_star - 1) (Nat.floor ((2 : ℝ) ^ m_star * z)) : ℕ) : ℝ)
      ≤ (Nat.floor ((2 : ℝ) ^ m_star * z) : ℝ) := by exact_mod_cast min_le_right _ _
    _ ≤ (2 : ℝ) ^ m_star * z := Nat.floor_le (by positivity)
    _ = z * (2 : ℝ) ^ m_star := mul_comm _ _

/-- For `z ∈ [0, 1]`, the dyadic discretization error is at most `2^{-m_star}`. -/
theorem abs_sub_unitIntervalGamma_beta_le (m_star : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |z - unitIntervalGamma m_star (unitIntervalBeta m_star z)| ≤ (2 : ℝ) ^ (-(m_star : ℝ)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m_star := by positivity
  have hpow : ((2 ^ m_star : ℕ) : ℝ) = (2 : ℝ) ^ m_star := by push_cast; rfl
  have hclamp : max 0 (min 1 z) = z := by rw [min_eq_right hz1, max_eq_right hz0]
  have hrpow : (2 : ℝ) ^ (-(m_star : ℝ)) = 1 / (2 : ℝ) ^ m_star := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  rw [hrpow, unitIntervalGamma_def, unitIntervalBeta_def, hpow, hclamp]
  by_cases hfl : Nat.floor ((2 : ℝ) ^ m_star * z) ≤ 2 ^ m_star - 1
  · rw [min_eq_right hfl]
    have hlo : (Nat.floor ((2 : ℝ) ^ m_star * z) : ℝ) ≤ (2 : ℝ) ^ m_star * z :=
      Nat.floor_le (by positivity)
    have hhi : (2 : ℝ) ^ m_star * z < (Nat.floor ((2 : ℝ) ^ m_star * z) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ h2pos).mpr (by linarith)))]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2pos]; linarith
  · have hge : 2 ^ m_star ≤ Nat.floor ((2 : ℝ) ^ m_star * z) := by omega
    rw [min_eq_left (by omega : 2 ^ m_star - 1 ≤ Nat.floor ((2 : ℝ) ^ m_star * z))]
    have h2ge1 : 1 ≤ 2 ^ m_star := Nat.one_le_two_pow
    have hsub : ((2 ^ m_star - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m_star - 1 := by
      rw [Nat.cast_sub h2ge1]; push_cast; rfl
    have hz_ge : (2 : ℝ) ^ m_star ≤ (2 : ℝ) ^ m_star * z := by
      calc (2 : ℝ) ^ m_star = ((2 ^ m_star : ℕ) : ℝ) := hpow.symm
        _ ≤ (Nat.floor ((2 : ℝ) ^ m_star * z) : ℝ) := by exact_mod_cast hge
        _ ≤ (2 : ℝ) ^ m_star * z := Nat.floor_le (by positivity)
    have hz_eq : z = 1 := le_antisymm hz1 (by nlinarith)
    rw [hz_eq, hsub, show (1 : ℝ) - ((2 : ℝ) ^ m_star - 1) / (2 : ℝ) ^ m_star =
        1 / (2 : ℝ) ^ m_star by field_simp [ne_of_gt h2pos]; ring, abs_of_pos (by positivity)]

end Discretization

/-! ### Controlled-Query Architecture and Shared Work-Space Grover Circuit -/

section BhmtCircuit

/-- Uniform superposition over `{i : Fin (2 ^ k) | i.val < M}` for `1 ≤ M ≤ 2 ^ k`. -/
noncomputable def prefixUniformVec {M k : ℕ} (hM : 1 ≤ M) (hMk : M ≤ 2 ^ k) :
    EuclideanSpace ℂ (Fin (2 ^ k)) :=
  let hpos : 0 < Real.sqrt M := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hM)
  let invSqrtM : ℝ := ↑(Units.mk0 (Real.sqrt M) (ne_of_gt hpos))⁻¹
  ∑ r : Fin M, (invSqrtM : ℂ) • EuclideanSpace.single ⟨r.val, lt_of_lt_of_le r.isLt hMk⟩ 1

@[simp]
theorem prefixUniformVec_apply {M k : ℕ} (hM : 1 ≤ M) (hMk : M ≤ 2 ^ k) (i : Fin (2 ^ k)) :
    (prefixUniformVec hM hMk).ofLp i =
      if i.val < M then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) else 0 := by
  dsimp only [prefixUniformVec]
  have hsum_ofLp : ∀ (s : Finset (Fin M)) (g : Fin M → EuclideanSpace ℂ (Fin (2 ^ k))),
      (∑ r ∈ s, g r).ofLp i = ∑ r ∈ s, (g r).ofLp i := fun s g ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
  rw [hsum_ofLp]
  by_cases hi : i.val < M
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨i.val, hi⟩ : Fin M)]
    · simp [EuclideanSpace.single]
    · intro r _ hr
      have hne : (⟨r.val, lt_of_lt_of_le r.isLt hMk⟩ : Fin (2 ^ k)) ≠ i := fun heq ↦
        hr (Fin.ext (congrArg (fun x : Fin (2 ^ k) ↦ x.val) heq))
      simp [EuclideanSpace.single, Ne.symm hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : (⟨r.val, lt_of_lt_of_le r.isLt hMk⟩ : Fin (2 ^ k)) ≠ i := fun heq ↦
      hi (heq ▸ r.isLt)
    simp [EuclideanSpace.single, Ne.symm hne]

/-- The uniform prefix superposition `prefixUniformVec hM hMk` has unit norm. -/
theorem norm_prefixUniformVec {M k : ℕ} (hM : 1 ≤ M) (hMk : M ≤ 2 ^ k) :
    ‖prefixUniformVec hM hMk‖ = 1 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsq : ‖prefixUniformVec hM hMk‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    let emb : Fin M → Fin (2 ^ k) := fun r ↦ ⟨r.val, lt_of_lt_of_le r.isLt hMk⟩
    have hinj : Function.Injective emb := fun r₁ r₂ h ↦
      Fin.ext (congrArg (fun x : Fin (2 ^ k) ↦ x.val) h)
    have hcard : (Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.val < M)).card = M := by
      have hbij : Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.val < M) =
          Finset.univ.image emb := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
        exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ ↦ hr ▸ r.isLt⟩
      rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsum : ∑ i : Fin (2 ^ k), ‖(prefixUniformVec hM hMk).ofLp i‖ ^ 2 =
        ∑ _ ∈ Finset.univ.filter (fun i : Fin (2 ^ k) ↦ i.val < M), (M : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prefixUniformVec_apply]
      by_cases hi : i.val < M <;> simp [hi, Real.sq_sqrt (le_of_lt hM_pos)]
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hM_pos)]
  nlinarith [norm_nonneg (prefixUniformVec hM hMk)]

/-- Unitary on `Fin (2 ^ k)` mapping `|0⟩` to `prefixUniformVec hM hMk`. -/
noncomputable def prefixUniformUnitary {M k : ℕ} (hM : 1 ≤ M) (hMk : M ≤ 2 ^ k) :
    EuclideanSpace ℂ (Fin (2 ^ k)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ k)) :=
  unitaryFromZeroReal (Nat.pos_of_ne_zero (by positivity)) (prefixUniformVec hM hMk)
    (norm_prefixUniformVec hM hMk)
    ⟨(Real.sqrt M)⁻¹, by positivity, by
      rw [prefixUniformVec_apply]; simp [show 0 < M by omega]⟩

@[simp]
theorem prefixUniformUnitary_zero {M k : ℕ} (hM : 1 ≤ M) (hMk : M ≤ 2 ^ k) :
    prefixUniformUnitary hM hMk (EuclideanSpace.single 0 1) =
      prefixUniformVec hM hMk :=
  unitaryFromZeroReal_zero _ _ _ _

/-- Controlled-query Hilbert-space register equivalence:
`Fin (2 ^ (k + 1 + m_star + (1 + t)))` splits into
`((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × (Fin 2 × Fin (2 ^ t)))` matching `registerEquiv`
with `m' = k + 1`, `m'' = m_star`, and `aux = 1 + t`. -/
def bhmtStateEquiv (k m_star t : ℕ) :
    ((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × (Fin 2 × Fin (2 ^ t))) ≃
      Fin (2 ^ (k + 1 + m_star + (1 + t))) :=
  let hm : (k + 1) + m_star ≤ k + 1 + m_star + (1 + t) := by omega
  let eIdx : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
    finProdFinEquiv.trans (finCongr (by rw [pow_succ]))
  let eAux : Fin 2 × Fin (2 ^ t) ≃ Fin (2 ^ (k + 1 + m_star + (1 + t) - (k + 1) - m_star)) :=
    finProdFinEquiv.trans (finCongr (by
      have h1 : k + 1 + m_star + (1 + t) - (k + 1) - m_star = 1 + t := by omega
      rw [h1, pow_add, pow_one]))
  (Equiv.prodCongr eIdx (Equiv.prodCongr (Equiv.refl _) eAux)).trans (registerEquiv hm).symm

/-- Controlled-query operator for BHMT amplitude estimation and Grover search on a finite nonempty
index set `ι` with `k = Nat.clog 2 (Fintype.card ι)`, `m_star`-bit value encoding `β`, and `t`
control qubits. The extra index bit `flag : Fin 2` allows disabling the query on any control state
by toggling `flag` (`0` = active `∈ Z`, `1` = dummy `∉ Z`). -/
noncomputable def bhmtQuery {ι R : Type*} [Fintype ι] [Nonempty ι]
    (m_star t : ℕ) (β : R → Fin (2 ^ m_star)) : QuantumQuery ι R :=
  let N := Fintype.card ι
  let k := Nat.clog 2 N
  let eι : Fin N ≃ ι := (Fintype.equivFin ι).symm
  let eIdx : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
    finProdFinEquiv.trans (finCongr (by rw [pow_succ]))
  let Zset : Set (Fin (2 ^ (k + 1))) :=
    {idx | (eIdx.symm idx).2 = 0 ∧ (eIdx.symm idx).1.val < N}
  { m := k + 1 + m_star + (1 + t)
    m' := k + 1
    m'' := m_star
    hm := by omega
    Z := Zset
    hZ := ⟨eIdx (⟨0, Nat.pos_of_ne_zero (by positivity)⟩, 0), by
      change (eIdx.symm (eIdx _)).2 = 0 ∧ (eIdx.symm (eIdx _)).1.val < Fintype.card ι
      rw [Equiv.symm_apply_apply]
      exact ⟨rfl, Fintype.card_pos⟩⟩
    τ := fun ⟨idx, hidx⟩ ↦ eι ⟨(eIdx.symm idx).1.val, hidx.2⟩
    β := β }

@[simp]
theorem bhmtQuery_m {ι R : Type*} [Fintype ι] [Nonempty ι]
    (m_star t : ℕ) (β : R → Fin (2 ^ m_star)) :
    (bhmtQuery (ι := ι) m_star t β).m = Nat.clog 2 (Fintype.card ι) + 1 + m_star + (1 + t) :=
  rfl

@[simp]
theorem bhmtQuery_m' {ι R : Type*} [Fintype ι] [Nonempty ι]
    (m_star t : ℕ) (β : R → Fin (2 ^ m_star)) :
    (bhmtQuery (ι := ι) m_star t β).m' = Nat.clog 2 (Fintype.card ι) + 1 :=
  rfl

@[simp]
theorem bhmtQuery_m'' {ι R : Type*} [Fintype ι] [Nonempty ι]
    (m_star t : ℕ) (β : R → Fin (2 ^ m_star)) :
    (bhmtQuery (ι := ι) m_star t β).m'' = m_star :=
  rfl

@[simp]
theorem bhmtQuery_β {ι R : Type*} [Fintype ι] [Nonempty ι]
    (m_star t : ℕ) (β : R → Fin (2 ^ m_star)) :
    (bhmtQuery (ι := ι) m_star t β).β = β :=
  rfl

/-- Product-register equivalence splitting `bhmtStateEquiv` into work space `W` and
control `Fin (2^t)`. -/
def bhmtWorkCtrlEquiv (k m_star t : ℕ) :
    (((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2) × Fin (2 ^ t)) ≃
      Fin (2 ^ (k + 1 + m_star + (1 + t))) :=
  ({ toFun := fun ⟨⟨⟨i, fl⟩, x, a⟩, j⟩ ↦ ⟨⟨i, fl⟩, x, ⟨a, j⟩⟩
     invFun := fun ⟨⟨i, fl⟩, x, ⟨a, j⟩⟩ ↦ ⟨⟨⟨i, fl⟩, x, a⟩, j⟩
     left_inv := fun ⟨⟨⟨_, _⟩, _, _⟩, _⟩ ↦ rfl
     right_inv := fun ⟨⟨_, _⟩, _, ⟨_, _⟩⟩ ↦ rfl } :
    (((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2) × Fin (2 ^ t)) ≃
      ((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × (Fin 2 × Fin (2 ^ t)))).trans
    (bhmtStateEquiv k m_star t)

/-- Work-space query permutation on `W = (Fin (2^k) × Fin 2) × Fin (2^m_star) × Fin 2`. -/
noncomputable def bhmtWorkPerm {ι R : Type*} [Fintype ι]
    (m_star : ℕ) (β : R → Fin (2 ^ m_star)) (f : ι → R) :
    Equiv.Perm ((Fin (2 ^ Nat.clog 2 (Fintype.card ι)) × Fin 2) × Fin (2 ^ m_star) × Fin 2) where
  toFun := fun ⟨⟨i, fl⟩, x, a⟩ ↦
    if h : fl = 0 ∧ i.val < Fintype.card ι then
      ⟨⟨i, fl⟩, addMod x (β (f ((Fintype.equivFin ι).symm ⟨i.val, h.2⟩))), a⟩
    else ⟨⟨i, fl⟩, x, a⟩
  invFun := fun ⟨⟨i, fl⟩, x, a⟩ ↦
    if h : fl = 0 ∧ i.val < Fintype.card ι then
      ⟨⟨i, fl⟩, subMod x (β (f ((Fintype.equivFin ι).symm ⟨i.val, h.2⟩))), a⟩
    else ⟨⟨i, fl⟩, x, a⟩
  left_inv := fun ⟨⟨i, fl⟩, x, a⟩ ↦ by
    by_cases h : fl = 0 ∧ i.val < Fintype.card ι <;> simp [h]
  right_inv := fun ⟨⟨i, fl⟩, x, a⟩ ↦ by
    by_cases h : fl = 0 ∧ i.val < Fintype.card ι <;> simp [h]

theorem bhmtWorkPerm_apply {ι R : Type*} [Fintype ι]
    (m_star : ℕ) (β : R → Fin (2 ^ m_star)) (f : ι → R)
    (i : Fin (2 ^ Nat.clog 2 (Fintype.card ι))) (fl : Fin 2) (x : Fin (2 ^ m_star)) (a : Fin 2) :
    bhmtWorkPerm m_star β f ((i, fl), x, a) =
      if h : fl = 0 ∧ i.val < Fintype.card ι then
        ((i, fl), addMod x (β (f ((Fintype.equivFin ι).symm ⟨i.val, h.2⟩))), a)
      else ((i, fl), x, a) :=
  rfl

theorem bhmtWorkPerm_symm_apply {ι R : Type*} [Fintype ι]
    (m_star : ℕ) (β : R → Fin (2 ^ m_star)) (f : ι → R)
    (i : Fin (2 ^ Nat.clog 2 (Fintype.card ι))) (fl : Fin 2) (x : Fin (2 ^ m_star)) (a : Fin 2) :
    (bhmtWorkPerm m_star β f).symm ((i, fl), x, a) =
      if h : fl = 0 ∧ i.val < Fintype.card ι then
        ((i, fl), subMod x (β (f ((Fintype.equivFin ι).symm ⟨i.val, h.2⟩))), a)
      else ((i, fl), x, a) :=
  rfl

/-- Work-space query unitary on `W`. -/
noncomputable def bhmtWorkQuery {ι R : Type*} [Fintype ι]
    (m_star : ℕ) (β : R → Fin (2 ^ m_star)) (f : ι → R) :
    EuclideanSpace ℂ ((Fin (2 ^ Nat.clog 2 (Fintype.card ι)) × Fin 2) × Fin (2 ^ m_star) × Fin 2)
      ≃ₗᵢ[ℂ]
    EuclideanSpace ℂ ((Fin (2 ^ Nat.clog 2 (Fintype.card ι)) × Fin 2) × Fin (2 ^ m_star) × Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bhmtWorkPerm m_star β f)

theorem bhmtWorkQuery_def {ι R : Type*} [Fintype ι]
    (m_star : ℕ) (β : R → Fin (2 ^ m_star)) (f : ι → R) :
    bhmtWorkQuery m_star β f =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bhmtWorkPerm m_star β f) :=
  rfl

private lemma tensorRight_apply_ofLp {α β : Type*} [Fintype α] [Fintype β]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α)
    (v : EuclideanSpace ℂ (α × β)) (a : α) (b : β) :
    (tensorRight U v).ofLp (a, b) = (U (WithLp.toLp 2 (fun a' ↦ v.ofLp (a', b)))).ofLp a := by
  have h := congrArg (fun u : EuclideanSpace ℂ α ↦ u.ofLp a) (tensorRight_slice U v b)
  simpa using h

private lemma controlledRight_apply_ofLp {α β : Type*} [Fintype α] [Fintype β]
    (U : β → (EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α))
    (v : EuclideanSpace ℂ (α × β)) (a : α) (b : β) :
    (controlledRight U v).ofLp (a, b) = (U b (WithLp.toLp 2 (fun a' ↦ v.ofLp (a', b)))).ofLp a := by
  have h := congrArg (fun u : EuclideanSpace ℂ α ↦ u.ofLp a) (controlledRight_slice U v b)
  simpa using h

/-- `bhmtQuery.unitary f` conjugated by `bhmtWorkCtrlEquiv` equals
`tensorRight (bhmtWorkQuery f)`. -/
theorem bhmtQuery_unitary_conj {ι R : Type*} [Fintype ι] [Nonempty ι]
    (m_star t : ℕ) (β : R → Fin (2 ^ m_star)) (f : ι → R) :
    let Q := bhmtQuery (ι := ι) m_star t β
    let k := Nat.clog 2 (Fintype.card ι)
    let Ψ : EuclideanSpace ℂ (((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2) × Fin (2 ^ t))
        ≃ₗᵢ[ℂ] QubitHilbert Q.m :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bhmtWorkCtrlEquiv k m_star t)
    (Ψ.trans (Q.unitary f)).trans Ψ.symm = tensorRight (bhmtWorkQuery m_star β f) := by
  intro Q k Ψ
  let N := Fintype.card ι
  let eIdx : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ Q.m') :=
    finProdFinEquiv.trans (finCongr (by change 2 ^ k * 2 = 2 ^ (k + 1); rw [pow_succ]))
  let eAux : Fin 2 × Fin (2 ^ t) ≃ Fin (2 ^ (Q.m - Q.m' - Q.m'')) :=
    finProdFinEquiv.trans (finCongr (by
      change 2 * 2 ^ t = 2 ^ (k + 1 + m_star + (1 + t) - (k + 1) - m_star)
      have h1 : k + 1 + m_star + (1 + t) - (k + 1) - m_star = 1 + t := by omega
      rw [h1, pow_add, pow_one]))
  have hbasis : ∀ p : ((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2) × Fin (2 ^ t),
      ((Ψ.trans (Q.unitary f)).trans Ψ.symm) (EuclideanSpace.single p 1) =
        tensorRight (bhmtWorkQuery m_star β f) (EuclideanSpace.single p 1) := by
    rintro ⟨⟨⟨i, fl⟩, x, a⟩, j⟩
    change Ψ.symm (Q.unitary f (Ψ (EuclideanSpace.single (((i, fl), x, a), j) 1))) = _
    let eFull :
        (((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2) × Fin (2 ^ t)) ≃ Fin (2 ^ Q.m) :=
      bhmtWorkCtrlEquiv k m_star t
    have h1 : Ψ (EuclideanSpace.single (((i, fl), x, a), j) (1 : ℂ)) =
        EuclideanSpace.single (eFull (((i, fl), x, a), j)) 1 :=
      EuclideanSpace.piLpCongrLeft_single eFull _ 1
    rw [h1]
    let eVal : Fin (2 ^ m_star) ≃ Fin (2 ^ Q.m'') := finCongr rfl
    have heq : ∀ (x' : Fin (2 ^ m_star)),
        eFull (((i, fl), x', a), j) =
          (registerEquiv Q.hm).symm (eIdx (i, fl), eVal x', eAux (a, j)) :=
      fun _ ↦ rfl
    have hRHS : tensorRight (bhmtWorkQuery m_star β f)
          (EuclideanSpace.single (((i, fl), x, a), j) (1 : ℂ)) =
        if h : fl = 0 ∧ i.val < N then
          EuclideanSpace.single
            (((i, fl), addMod x (β (f ((Fintype.equivFin ι).symm ⟨i.val, h.2⟩))), a), j) 1
        else EuclideanSpace.single (((i, fl), x, a), j) 1 := by
      ext ⟨w, j'⟩
      rw [tensorRight_apply_ofLp]
      have hslice : WithLp.toLp 2 (fun w' ↦
            (EuclideanSpace.single (((i, fl), x, a), j) (1 : ℂ)).ofLp (w', j')) =
          if j' = j then EuclideanSpace.single ((i, fl), x, a) 1 else 0 := by
        ext w'; by_cases hj : j' = j <;> simp [hj, EuclideanSpace.single, Prod.mk.injEq]
      rw [hslice]
      by_cases hj : j' = j
      · subst hj; simp only [↓reduceIte]
        have hq : bhmtWorkQuery m_star β f (EuclideanSpace.single ((i, fl), x, a) (1 : ℂ)) =
            if h : fl = 0 ∧ i.val < N then
              EuclideanSpace.single
                ((i, fl), addMod x (β (f ((Fintype.equivFin ι).symm ⟨i.val, h.2⟩))), a) 1
            else EuclideanSpace.single ((i, fl), x, a) 1 := by
          rw [bhmtWorkQuery_def, EuclideanSpace.piLpCongrLeft_single, bhmtWorkPerm_apply]
          by_cases h : fl = 0 ∧ i.val < N <;> simp [h, N]
        rw [hq]
        by_cases h : fl = 0 ∧ i.val < N <;>
          simp [h, EuclideanSpace.single, Prod.mk.injEq]
      · simp only [hj, ↓reduceIte, map_zero, PiLp.zero_apply]
        by_cases h : fl = 0 ∧ i.val < N <;>
          simp [h, EuclideanSpace.single, Prod.mk.injEq, Ne.symm hj]
    rw [hRHS, heq x]
    by_cases hmem : fl = 0 ∧ i.val < N
    · rw [dite_eq_left_of_eq_true (eq_true hmem)]
      have hiZ : eIdx (i, fl) ∈ Q.Z := by
        let eIdx0 : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
          finProdFinEquiv.trans (finCongr (by rw [pow_succ]))
        change (eIdx0.symm (eIdx0 (i, fl))).2 = 0 ∧ (eIdx0.symm (eIdx0 (i, fl))).1.val < N
        rw [Equiv.symm_apply_apply]; exact hmem
      rw [Q.unitary_apply_register_mem f hiZ (eVal x) (eAux (a, j))]
      have hτ : Q.τ ⟨eIdx (i, fl), hiZ⟩ = (Fintype.equivFin ι).symm ⟨i.val, hmem.2⟩ := by
        let eIdx0 : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
          finProdFinEquiv.trans (finCongr (by rw [pow_succ]))
        have hsymm : (eIdx0.symm (eIdx0 (i, fl))).1.val = i.val := by
          rw [Equiv.symm_apply_apply]
        dsimp only [Q, bhmtQuery]; congr 1; exact Fin.ext hsymm
      have hβx : (⟨((eVal x).val + (Q.β (f ((Fintype.equivFin ι).symm ⟨i.val, hmem.2⟩))).val) %
            2 ^ Q.m'', Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ Q.m'')) =
          eVal (addMod x (β (f ((Fintype.equivFin ι).symm ⟨i.val, hmem.2⟩)))) := rfl
      rw [hτ, hβx, ← heq, ← EuclideanSpace.piLpCongrLeft_single eFull]
      exact LinearIsometryEquiv.symm_apply_apply Ψ _
    · rw [dite_eq_right_of_eq_false (eq_false hmem)]
      have hiZ : eIdx (i, fl) ∉ Q.Z := by
        let eIdx0 : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ (k + 1)) :=
          finProdFinEquiv.trans (finCongr (by rw [pow_succ]))
        change ¬ ((eIdx0.symm (eIdx0 (i, fl))).2 = 0 ∧ (eIdx0.symm (eIdx0 (i, fl))).1.val < N)
        rw [Equiv.symm_apply_apply]; exact hmem
      rw [Q.unitary_apply_register_notMem f hiZ (eVal x) (eAux (a, j)), ← heq,
        ← EuclideanSpace.piLpCongrLeft_single eFull]
      exact LinearIsometryEquiv.symm_apply_apply Ψ _
  apply LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  refine (EuclideanSpace.basisFun _ ℂ).toBasis.ext fun p ↦ ?_
  simpa [EuclideanSpace.basisFun_apply] using hbasis p

/-- Controlled toggle unitary on work space `W`: flips `flag` when `b = false`, identity when
`b = true`. -/
noncomputable def workToggle (k m_star : ℕ) (b : Bool) :
    EuclideanSpace ℂ ((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2) :=
  let perm : Equiv.Perm ((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2) :=
    { toFun := fun ⟨⟨i, fl⟩, x, a⟩ ↦ ⟨⟨i, if b then fl else ⟨1 - fl.val, by omega⟩⟩, x, a⟩
      invFun := fun ⟨⟨i, fl⟩, x, a⟩ ↦ ⟨⟨i, if b then fl else ⟨1 - fl.val, by omega⟩⟩, x, a⟩
      left_inv := fun ⟨⟨_, fl⟩, _, _⟩ ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and, and_true]
          ext; fin_cases fl <;> rfl
        · simp
      right_inv := fun ⟨⟨_, fl⟩, _, _⟩ ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and, and_true]
          ext; fin_cases fl <;> rfl
        · simp }
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ perm

@[simp]
theorem workToggle_true (k m_star : ℕ) :
    workToggle k m_star true = LinearIsometryEquiv.refl ℂ _ := by
  ext v p; simp [workToggle]

/-- Work-space `negX` unitary negating the `x`-register modulo `2^m_star`. -/
noncomputable def workNegX (k m_star : ℕ) :
    EuclideanSpace ℂ ((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2) :=
  let perm : Equiv.Perm ((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2) :=
    { toFun := fun ⟨idx, x, a⟩ ↦ ⟨idx, negMod x, a⟩
      invFun := fun ⟨idx, x, a⟩ ↦ ⟨idx, negMod x, a⟩
      left_inv := fun ⟨_, x, _⟩ ↦ by simp
      right_inv := fun ⟨_, x, _⟩ ↦ by simp }
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ perm

/-- Conjugating `bhmtWorkQuery` by `workNegX` inverts the query unitary. -/
theorem workNegX_conj_bhmtWorkQuery {ι R : Type*} [Fintype ι]
    (m_star : ℕ) (β : R → Fin (2 ^ m_star)) (f : ι → R) :
    let k := Nat.clog 2 (Fintype.card ι)
    ((workNegX k m_star).trans (bhmtWorkQuery m_star β f)).trans (workNegX k m_star) =
      (bhmtWorkQuery m_star β f).symm := by
  intro k
  apply LinearIsometryEquiv.toLinearEquiv_injective
  apply LinearEquiv.toLinearMap_injective
  refine (EuclideanSpace.basisFun _ ℂ).toBasis.ext ?_
  rintro ⟨⟨i, fl⟩, x, a⟩
  simp only [LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearIsometryEquiv.trans_apply]
  dsimp only [workNegX, bhmtWorkQuery, bhmtWorkPerm]
  rw [LinearIsometryEquiv.piLpCongrLeft_symm, EuclideanSpace.piLpCongrLeft_single,
    EuclideanSpace.piLpCongrLeft_single, EuclideanSpace.piLpCongrLeft_single,
    EuclideanSpace.piLpCongrLeft_single]
  dsimp only [Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  by_cases h : fl = 0 ∧ i.val < Fintype.card ι
  · rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
    dsimp only; congr 3; exact negMod_addMod_negMod _ _
  · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
    simp only [negMod_negMod]

/-- Conjugating `bhmtWorkQuery` by `workToggle _ _ false` acts as the identity on vectors supported
on `flag = 0`. -/
theorem workToggle_false_conj_bhmtWorkQuery {ι R : Type*} [Fintype ι]
    (m_star : ℕ) (β : R → Fin (2 ^ m_star)) (f : ι → R)
    (v : EuclideanSpace ℂ ((Fin (2 ^ Nat.clog 2 (Fintype.card ι)) × Fin 2) ×
      Fin (2 ^ m_star) × Fin 2))
    (hv : ∀ i x a, v.ofLp ((i, 1), x, a) = 0) :
    let k := Nat.clog 2 (Fintype.card ι)
    workToggle k m_star false (bhmtWorkQuery m_star β f (workToggle k m_star false v)) = v := by
  intro k
  ext ⟨⟨i, fl⟩, x, a⟩
  have hT : ∀ w i' fl' x' a',
      (workToggle k m_star false w).ofLp ((i', fl'), x', a') =
        w.ofLp ((i', ⟨1 - fl'.val, by omega⟩), x', a') := fun w i' fl' x' a' ↦ by
    dsimp only [workToggle]
    rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]; rfl
  have hQ : ∀ w i' fl' x' a',
      (bhmtWorkQuery m_star β f w).ofLp ((i', fl'), x', a') =
        if h : fl' = 0 ∧ i'.val < Fintype.card ι then
          w.ofLp ((i', fl'), subMod x' (β (f ((Fintype.equivFin ι).symm ⟨i'.val, h.2⟩))), a')
        else w.ofLp ((i', fl'), x', a') := fun w i' fl' x' a' ↦ by
    rw [bhmtWorkQuery_def, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      bhmtWorkPerm_symm_apply]
    by_cases h : fl' = 0 ∧ i'.val < Fintype.card ι <;> simp [h]
  fin_cases fl
  · change (workToggle k m_star false
        (bhmtWorkQuery m_star β f (workToggle k m_star false v))).ofLp ((i, 0), x, a) =
      v.ofLp ((i, 0), x, a)
    rw [hT, hQ]
    have hnot : ¬ ((⟨1 - (0 : Fin 2).val, by omega⟩ : Fin 2) = 0 ∧ i.val < Fintype.card ι) := by
      rintro ⟨h10, _⟩; exact absurd (congrArg Fin.val h10) (by decide)
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnot, hT]
    have hfl0 : (⟨1 - (⟨1 - (0 : Fin 2).val, by omega⟩ : Fin 2).val, by omega⟩ : Fin 2) = 0 := by
      ext; rfl
    rw [hfl0]
  · change (workToggle k m_star false
        (bhmtWorkQuery m_star β f (workToggle k m_star false v))).ofLp ((i, 1), x, a) =
      v.ofLp ((i, 1), x, a)
    rw [hT]
    have h10 : (⟨1 - (1 : Fin 2).val, by omega⟩ : Fin 2) = 0 := by ext; rfl
    have h01 : (⟨1 - (0 : Fin 2).val, by omega⟩ : Fin 2) = 1 := by ext; rfl
    rw [h10, hQ]
    by_cases hi : i.val < Fintype.card ι
    · simp only [hi, and_self, ↓reduceDIte, hT, h01, hv]
    · simp only [hi, and_false, ↓reduceDIte, hT, h01]

/-- Recursive builder for `r` controlled Grover steps (`4 * r` queries) on an abstract work space
`HW`. -/
noncomputable def buildWorkGroverChain {HW : Type*} [NormedAddCommGroup HW] [InnerProductSpace ℂ HW]
    (stepFn : Bool → Fin 5 → (HW ≃ₗᵢ[ℂ] HW)) (M jval : ℕ) :
    (r : ℕ) → Fin (4 * r + 1) → (HW ≃ₗᵢ[ℂ] HW)
  | 0 => fun _ ↦ LinearIsometryEquiv.refl ℂ HW
  | s + 1 =>
    let prev := buildWorkGroverChain stepFn M jval s
    let step := stepFn (decide (s < jval ∧ jval < M))
    fun idx ↦ appendBlockSeq (n₁ := 4 * s) (n₂ := 4) prev step ⟨idx.val, by omega⟩

@[simp]
theorem buildWorkGroverChain_zero {HW : Type*} [NormedAddCommGroup HW] [InnerProductSpace ℂ HW]
    (stepFn : Bool → Fin 5 → (HW ≃ₗᵢ[ℂ] HW)) (M jval : ℕ) (idx : Fin 1) :
    buildWorkGroverChain stepFn M jval 0 idx = LinearIsometryEquiv.refl ℂ HW :=
  rfl

/-- Reusable controlled-Grover state-preparation and power-chain package on `bhmtWorkQuery`,
parametrized by an arbitrary rotation-angle table `φ : Fin (2 ^ k) → Fin (2 ^ m_star) → ℝ`. -/
theorem bhmtWorkEvolution {ι R : Type*} [Fintype ι] [Nonempty ι]
    (m_star t : ℕ) (β : R → Fin (2 ^ m_star))
    (φ : Fin (2 ^ Nat.clog 2 (Fintype.card ι)) → Fin (2 ^ m_star) → ℝ)
    {M : ℕ} (hM : 1 ≤ M) (hMt : M ≤ 2 ^ t) :
    let N := Fintype.card ι
    let k := Nat.clog 2 N
    let W := (Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) × Fin 2
    let zeroW : W := ((0, 0), 0, 0)
    let SχW : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W := phaseFlip (fun p : W ↦ p.2.2 = 1)
    ∃ (prodSeq : Fin (4 * M - 2 + 1) →
        (EuclideanSpace ℂ (W × Fin (2 ^ t)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (W × Fin (2 ^ t)))),
      ∀ (f : ι → R),
        let Qw := bhmtWorkQuery m_star β f
        ∃ (a0 : EuclideanSpace ℂ W) (ha0 : ‖a0‖ = 1),
          (∀ (i : Fin (2 ^ k)) (fl : Fin 2) (x : Fin (2 ^ m_star)) (a : Fin 2),
            a0.ofLp ((i, fl), x, a) =
              if h : fl = 0 ∧ i.val < N ∧ x = 0 then
                let θi := φ i (β (f ((Fintype.equivFin ι).symm ⟨i.val, h.2.1⟩)))
                (((Real.sqrt N)⁻¹ : ℝ) : ℂ) *
                  if a = 0 then (Real.cos θi : ℂ) else (Real.sin θi : ℂ)
              else 0) ∧
          let Gf : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W :=
            SχW.trans (reflectUnitVec a0 ha0)
          let stateMid := evalBlockSeq (tensorRight Qw) (4 * M - 2) prodSeq
            (EuclideanSpace.single (zeroW, ⟨0, Nat.pos_of_ne_zero (by positivity)⟩) 1)
          ∀ j : Fin (2 ^ t),
            WithLp.toLp 2 (fun w : W ↦ stateMid.ofLp (w, j)) =
              if j.val < M then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) • (Gf ^ j.val) a0 else 0 := by
  classical
  intro N k W zeroW SχW
  have hN1 : 1 ≤ N := Fintype.card_pos
  have hNk : N ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) N
  let Uunif := prefixUniformUnitary hN1 hNk
  let eW1 : (Fin (2 ^ k) × (Fin 2 × Fin (2 ^ m_star) × Fin 2)) ≃ W :=
    { toFun := fun ⟨i, fl, x, a⟩ ↦ ⟨⟨i, fl⟩, x, a⟩
      invFun := fun ⟨⟨i, fl⟩, x, a⟩ ↦ ⟨i, fl, x, a⟩
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl }
  let ΦW1 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eW1
  let UunifW : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W :=
    (ΦW1.symm.trans (tensorRight Uunif)).trans ΦW1
  let eW2 : (Fin 2 × ((Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star))) ≃ W :=
    { toFun := fun ⟨a, ⟨⟨i, fl⟩, x⟩⟩ ↦ ⟨⟨i, fl⟩, x, a⟩
      invFun := fun ⟨⟨i, fl⟩, x, a⟩ ↦ ⟨a, ⟨⟨i, fl⟩, x⟩⟩
      left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl }
  let ΦW2 := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eW2
  let RrotW : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W :=
    (ΦW2.symm.trans (controlledRight (fun p : (Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) ↦
      planeRotation (φ p.1.1 p.2)))).trans ΦW2
  let S₀W : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W :=
    reflectUnitVec (EuclideanSpace.single zeroW (1 : ℂ)) (by simp)
  let negXW : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W := workNegX k m_star
  let UprepCtrl := prefixUniformUnitary hM hMt
  let eSwap : (Fin (2 ^ t) × W) ≃ (W × Fin (2 ^ t)) := Equiv.prodComm _ _
  let ΦSwap := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ eSwap
  let ctrlRegOp (C : EuclideanSpace ℂ (Fin (2 ^ t)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ t))) :
      EuclideanSpace ℂ (W × Fin (2 ^ t)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (W × Fin (2 ^ t)) :=
    (ΦSwap.symm.trans (tensorRight C)).trans ΦSwap
  let wSeqA (b : Bool) : Fin 3 → (EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) := fun r ↦
    let V := if b then UunifW else LinearIsometryEquiv.refl ℂ _
    let R := if b then RrotW else LinearIsometryEquiv.refl ℂ _
    let NX := if b then negXW else LinearIsometryEquiv.refl ℂ _
    let Tb := workToggle k m_star b
    if r.val = 0 then V.trans Tb
    else if r.val = 1 then ((Tb.trans R).trans Tb).trans NX
    else NX.trans Tb
  let wSeqAdag (b : Bool) : Fin 3 → (EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) := fun r ↦
    let Vd := if b then UunifW.symm else LinearIsometryEquiv.refl ℂ _
    let Rd := if b then RrotW.symm else LinearIsometryEquiv.refl ℂ _
    let NX := if b then negXW else LinearIsometryEquiv.refl ℂ _
    let Tb := workToggle k m_star b
    if r.val = 0 then Tb
    else if r.val = 1 then ((Tb.trans Rd).trans Tb).trans NX
    else (NX.trans Tb).trans Vd
  let wSeqG (b : Bool) : Fin 5 → (EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) :=
    let Sχb := if b then SχW else LinearIsometryEquiv.refl ℂ _
    let S₀b := if b then S₀W else LinearIsometryEquiv.refl ℂ _
    appendBlockSeq (n₁ := 2) (n₂ := 2)
      (fun r : Fin 3 ↦ if r.val = 0 then Sχb.trans (wSeqAdag b 0) else wSeqAdag b r)
      (fun r : Fin 3 ↦ if r.val = 0 then S₀b.trans (wSeqA b 0) else wSeqA b r)
  let wFullSeq (j : Fin (2 ^ t)) :
      Fin (4 * M - 2 + 1) → (EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) := fun r ↦
    appendBlockSeq (n₁ := 2) (n₂ := 4 * (M - 1)) (wSeqA true)
      (buildWorkGroverChain wSeqG M j.val (M - 1)) ⟨r.val, by omega⟩
  let prodSeq : Fin (4 * M - 2 + 1) →
      (EuclideanSpace ℂ (W × Fin (2 ^ t)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (W × Fin (2 ^ t))) := fun r ↦
    let mid := controlledRight (fun j ↦ wFullSeq j r)
    if r.val = 0 then (ctrlRegOp UprepCtrl).trans mid else mid
  refine ⟨prodSeq, fun f ↦ ?_⟩
  let Qw := bhmtWorkQuery m_star β f
  let Af : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W :=
    ((UunifW.trans Qw).trans RrotW).trans Qw.symm
  let a0 : EuclideanSpace ℂ W := Af (EuclideanSpace.single zeroW 1)
  have ha0 : ‖a0‖ = 1 := by dsimp only [a0]; rw [LinearIsometryEquiv.norm_map]; simp
  let Gf : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W := SχW.trans (reflectUnitVec a0 ha0)
  have hGf_def : ((SχW.trans Af.symm).trans S₀W).trans Af = Gf := by
    have href : (Af.symm.trans S₀W).trans Af = reflectUnitVec a0 ha0 := by
      dsimp only [S₀W, a0]; exact reflectUnitVec_conj Af (EuclideanSpace.single zeroW 1) (by simp)
    ext v p
    have := congrArg (fun T : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W ↦ (T (SχW v)).ofLp p)
      href
    simpa [Gf, LinearIsometryEquiv.trans_apply] using this
  have hwSeqA_true : evalBlockSeq Qw 2 (wSeqA true) = Af := by
    ext v p
    simp only [evalBlockSeq_succ, evalBlockSeq_zero, LinearIsometryEquiv.trans_apply, wSeqA,
      ↓reduceIte, workToggle_true, LinearIsometryEquiv.refl_trans,
      Fin.val_zero, Fin.val_last, Fin.val_castSucc,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, Af]
    have hnx := congrArg (fun T : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W ↦
      T (RrotW (Qw (UunifW v)))) (workNegX_conj_bhmtWorkQuery m_star β f)
    simp only [LinearIsometryEquiv.trans_apply] at hnx
    exact congrArg (fun u : EuclideanSpace ℂ W ↦ u.ofLp p) hnx
  have hwSeqAdag_true : evalBlockSeq Qw 2 (wSeqAdag true) = Af.symm := by
    ext v p
    simp only [evalBlockSeq_succ, evalBlockSeq_zero, LinearIsometryEquiv.trans_apply, wSeqAdag,
      ↓reduceIte, workToggle_true, LinearIsometryEquiv.refl_trans,
      Fin.val_zero, Fin.val_last, Fin.val_castSucc,
      show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, Af]
    have hnx := congrArg (fun T : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W ↦
      T (RrotW.symm (Qw v))) (workNegX_conj_bhmtWorkQuery m_star β f)
    simp only [LinearIsometryEquiv.trans_apply] at hnx
    exact congrArg (fun u : EuclideanSpace ℂ W ↦ (UunifW.symm u).ofLp p) hnx
  have hwSeqG_true : evalBlockSeq Qw 4 (wSeqG true) = Gf := by
    dsimp only [wSeqG]
    change evalBlockSeq Qw (2 + 2) _ = Gf
    rw [evalBlockSeq_appendBlockSeq]
    have h1 : evalBlockSeq Qw 2 (fun r : Fin 3 ↦
        if r.val = 0 then
          (if true then SχW else LinearIsometryEquiv.refl ℂ _).trans (wSeqAdag true 0)
        else wSeqAdag true r) = SχW.trans Af.symm := by
      simp only [↓reduceIte]; rw [evalBlockSeq_first_trans, hwSeqAdag_true]
    have h2 : evalBlockSeq Qw 2 (fun r : Fin 3 ↦
        if r.val = 0 then
          (if true then S₀W else LinearIsometryEquiv.refl ℂ _).trans (wSeqA true 0)
        else wSeqA true r) = S₀W.trans Af := by
      simp only [↓reduceIte]; rw [evalBlockSeq_first_trans, hwSeqA_true]
    rw [h1, h2, ← hGf_def]; ext v p; rfl
  have hwSeqG_false : ∀ v : EuclideanSpace ℂ W, (∀ i x a, v.ofLp ((i, 1), x, a) = 0) →
      evalBlockSeq Qw 4 (wSeqG false) v = v := by
    intro v hv
    have hA_false : ∀ u : EuclideanSpace ℂ W, (∀ i x a, u.ofLp ((i, 1), x, a) = 0) →
        evalBlockSeq Qw 2 (wSeqA false) u = u := fun u hu ↦ by
      simp only [evalBlockSeq_succ, evalBlockSeq_zero, LinearIsometryEquiv.trans_apply, wSeqA,
        Bool.false_eq_true, ↓reduceIte, LinearIsometryEquiv.refl_trans,
        Fin.val_zero, Fin.val_last, Fin.val_castSucc,
        show (0 : ℕ) + 1 ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
      change workToggle k m_star false
        (Qw (workToggle k m_star false
          (workToggle k m_star false (Qw (workToggle k m_star false u))))) = u
      have htoggle : workToggle k m_star false (Qw (workToggle k m_star false u)) = u :=
        workToggle_false_conj_bhmtWorkQuery m_star β f u hu
      rw [htoggle, htoggle]
    have hAd_false : ∀ u : EuclideanSpace ℂ W, (∀ i x a, u.ofLp ((i, 1), x, a) = 0) →
        evalBlockSeq Qw 2 (wSeqAdag false) u = u := fun u hu ↦ by
      have heq_seq : wSeqAdag false = wSeqA false := by
        funext r
        dsimp only [wSeqAdag, wSeqA]
        simp only [Bool.false_eq_true, ↓reduceIte, LinearIsometryEquiv.refl_trans]
        ext z p; by_cases hr0 : r.val = 0
        · simp [hr0]
        · by_cases hr1 : r.val = 1 <;> simp [hr0, hr1]; rfl
      rw [heq_seq]
      exact hA_false u hu
    dsimp only [wSeqG]
    change evalBlockSeq Qw (2 + 2) _ v = v
    rw [evalBlockSeq_appendBlockSeq, LinearIsometryEquiv.trans_apply]
    have h1 : evalBlockSeq Qw 2 (fun r : Fin 3 ↦
        if r.val = 0 then
          (if false then SχW else LinearIsometryEquiv.refl ℂ _).trans (wSeqAdag false 0)
        else wSeqAdag false r) v = v := by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalBlockSeq_first_trans, LinearIsometryEquiv.refl_trans, hAd_false v hv]
    have h2 : evalBlockSeq Qw 2 (fun r : Fin 3 ↦
        if r.val = 0 then
          (if false then S₀W else LinearIsometryEquiv.refl ℂ _).trans (wSeqA false 0)
        else wSeqA false r) v = v := by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [evalBlockSeq_first_trans, LinearIsometryEquiv.refl_trans, hA_false v hv]
    rw [h1, h2]
  have ha0_coord : ∀ (i : Fin (2 ^ k)) (fl : Fin 2) (x : Fin (2 ^ m_star)) (a : Fin 2),
      a0.ofLp ((i, fl), x, a) =
        if h : fl = 0 ∧ i.val < N ∧ x = 0 then
          let θi := φ i (β (f ((Fintype.equivFin ι).symm ⟨i.val, h.2.1⟩)))
          (((Real.sqrt N)⁻¹ : ℝ) : ℂ) * if a = 0 then (Real.cos θi : ℂ) else (Real.sin θi : ℂ)
        else 0 := by
    intro i fl x a
    have hU : UunifW (EuclideanSpace.single zeroW (1 : ℂ)) =
        WithLp.toLp 2 (fun p : W ↦
          if p.1.2 = 0 ∧ p.1.1.val < N ∧ p.2.1 = 0 ∧ p.2.2 = 0 then
            (((Real.sqrt N)⁻¹ : ℝ) : ℂ) else 0) := by
      ext ⟨⟨i', fl'⟩, x', a'⟩
      dsimp only [UunifW]; rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
      have hΦsymm : ΦW1.symm (EuclideanSpace.single zeroW (1 : ℂ)) =
          EuclideanSpace.single (0, (0, 0, 0)) 1 := by
        dsimp only [ΦW1]; rw [LinearIsometryEquiv.piLpCongrLeft_symm,
          EuclideanSpace.piLpCongrLeft_single]; rfl
      rw [hΦsymm]
      have hΦapply : (ΦW1 (tensorRight Uunif (EuclideanSpace.single (0, (0, 0, 0)) (1 : ℂ)))).ofLp
          ((i', fl'), x', a') =
          (tensorRight Uunif (EuclideanSpace.single (0, (0, 0, 0)) (1 : ℂ))).ofLp
            (i', (fl', x', a')) := by
        dsimp only [ΦW1]
        rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]; rfl
      rw [hΦapply, tensorRight_apply_ofLp]
      have hslice : WithLp.toLp 2 (fun i0 : Fin (2 ^ k) ↦
            (EuclideanSpace.single ((0 : Fin (2 ^ k)),
              ((0 : Fin 2), (0 : Fin (2 ^ m_star)), (0 : Fin 2))) (1 : ℂ)).ofLp
              (i0, (fl', x', a'))) =
          if fl' = 0 ∧ x' = 0 ∧ a' = 0 then EuclideanSpace.single 0 1 else 0 := by
        ext i0; by_cases h : fl' = 0 ∧ x' = 0 ∧ a' = 0
        · rcases h with ⟨rfl, rfl, rfl⟩; simp [EuclideanSpace.single]
        · simp only [h, ↓reduceIte, PiLp.zero_apply, EuclideanSpace.single]
          have hne : ¬ (i0 = 0 ∧ fl' = 0 ∧ x' = 0 ∧ a' = 0) :=
            fun h' ↦ h ⟨h'.2.1, h'.2.2.1, h'.2.2.2⟩
          simp [hne]
      rw [hslice]
      by_cases h : fl' = 0 ∧ x' = 0 ∧ a' = 0
      · rcases h with ⟨rfl, rfl, rfl⟩
        rw [WithLp.ofLp_toLp]
        simp only [and_self, ↓reduceIte, true_and, and_true]
        rw [prefixUniformUnitary_zero hN1 hNk, prefixUniformVec_apply]
      · rw [WithLp.ofLp_toLp]
        simp only [h, ↓reduceIte, map_zero, PiLp.zero_apply]
        have hnot : ¬ (fl' = 0 ∧ i'.val < N ∧ x' = 0 ∧ a' = 0) :=
          fun h' ↦ h ⟨h'.1, h'.2.2.1, h'.2.2.2⟩
        simp [hnot]
    have hQ : Qw (UunifW (EuclideanSpace.single zeroW (1 : ℂ))) =
        WithLp.toLp 2 (fun p : W ↦
          if h1 : p.1.2 = 0 ∧ p.1.1.val < N then
            if p.2.1 = β (f ((Fintype.equivFin ι).symm ⟨p.1.1.val, h1.2⟩)) ∧ p.2.2 = 0 then
              (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
            else 0
          else 0) := by
      rw [hU]; ext ⟨⟨i', fl'⟩, x', a'⟩
      dsimp only [Qw]
      rw [bhmtWorkQuery_def, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        bhmtWorkPerm_symm_apply, WithLp.ofLp_toLp]
      by_cases h1 : fl' = 0 ∧ i'.val < N
      · have h1' : fl' = 0 ∧ i'.val < Fintype.card ι := h1
        rw [dite_eq_left_of_eq_true (eq_true h1'), dite_eq_left_of_eq_true (eq_true h1)]
        dsimp only
        have hsub0 : subMod x' (β (f ((Fintype.equivFin ι).symm ⟨i'.val, h1.2⟩))) = 0 ↔
            x' = β (f ((Fintype.equivFin ι).symm ⟨i'.val, h1.2⟩)) := by
          constructor
          · intro h0
            have hadd := congrArg
              (fun z ↦ addMod z (β (f ((Fintype.equivFin ι).symm ⟨i'.val, h1.2⟩)))) h0
            have hz0 : (0 : Fin (2 ^ m_star)) = ⟨0, by positivity⟩ := rfl
            rw [addMod_subMod, hz0, addMod_zero_left] at hadd; exact hadd
          · rintro rfl; exact subMod_self _
        by_cases hx : x' = β (f ((Fintype.equivFin ι).symm ⟨i'.val, h1.2⟩))
        · rw [hsub0.mpr hx]; simp only [h1.1, h1.2, hx, true_and]
        · have hsub_ne : subMod x' (β (f ((Fintype.equivFin ι).symm ⟨i'.val, h1.2⟩))) ≠ 0 :=
            fun h0 ↦ hx (hsub0.mp h0)
          simp [hx, hsub_ne]
      · have h1' : ¬ (fl' = 0 ∧ i'.val < Fintype.card ι) := h1
        rw [dite_eq_right_of_eq_false (eq_false h1'), dite_eq_right_of_eq_false (eq_false h1)]
        dsimp only
        have hl : ¬ (fl' = 0 ∧ i'.val < N ∧ x' = 0 ∧ a' = 0) := fun h' ↦ h1 ⟨h'.1, h'.2.1⟩
        simp only [hl, ↓reduceIte]
    have hR : RrotW (Qw (UunifW (EuclideanSpace.single zeroW (1 : ℂ)))) =
        WithLp.toLp 2 (fun p : W ↦
          if h1 : p.1.2 = 0 ∧ p.1.1.val < N then
            if p.2.1 = β (f ((Fintype.equivFin ι).symm ⟨p.1.1.val, h1.2⟩)) then
              let θp := φ p.1.1 p.2.1
              (((Real.sqrt N)⁻¹ : ℝ) : ℂ) *
                if p.2.2 = 0 then (Real.cos θp : ℂ) else (Real.sin θp : ℂ)
            else 0
          else 0) := by
      let vQ : EuclideanSpace ℂ W := WithLp.toLp 2 (fun p : W ↦
        if h1 : p.1.2 = 0 ∧ p.1.1.val < N then
          if p.2.1 = β (f ((Fintype.equivFin ι).symm ⟨p.1.1.val, h1.2⟩)) ∧ p.2.2 = 0 then
            (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
          else 0
        else 0)
      rw [show Qw (UunifW (EuclideanSpace.single zeroW (1 : ℂ))) = vQ from hQ]
      ext ⟨⟨i', fl'⟩, x', a'⟩
      dsimp only [RrotW]; rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
      have hΦapply : (ΦW2 (controlledRight (fun p : (Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) ↦
            planeRotation (φ p.1.1 p.2)) (ΦW2.symm vQ))).ofLp ((i', fl'), x', a') =
          (controlledRight (fun p : (Fin (2 ^ k) × Fin 2) × Fin (2 ^ m_star) ↦
            planeRotation (φ p.1.1 p.2)) (ΦW2.symm vQ)).ofLp (a', ((i', fl'), x')) := by
        dsimp only [ΦW2]
        rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]; rfl
      rw [hΦapply, controlledRight_apply_ofLp, WithLp.ofLp_toLp]
      have hslice : WithLp.toLp 2 (fun b : Fin 2 ↦ (ΦW2.symm vQ).ofLp (b, ((i', fl'), x'))) =
          if h1 : fl' = 0 ∧ i'.val < N then
            if x' = β (f ((Fintype.equivFin ι).symm ⟨i'.val, h1.2⟩)) then
              (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • EuclideanSpace.single 0 1
            else 0
          else 0 := by
        ext b
        have hΦs : (ΦW2.symm vQ).ofLp (b, ((i', fl'), x')) =
            if h1 : fl' = 0 ∧ i'.val < N then
              if x' = β (f ((Fintype.equivFin ι).symm ⟨i'.val, h1.2⟩)) ∧ b = 0 then
                (((Real.sqrt N)⁻¹ : ℝ) : ℂ)
              else 0
            else 0 := by
          dsimp only [ΦW2, vQ]; rw [LinearIsometryEquiv.piLpCongrLeft_symm,
            LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]; rfl
        rw [WithLp.ofLp_toLp, hΦs]
        by_cases h1 : fl' = 0 ∧ i'.val < N
        · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1)]
          by_cases hx : x' = β (f ((Fintype.equivFin ι).symm ⟨i'.val, h1.2⟩))
          · simp only [hx, true_and, ↓reduceIte, PiLp.smul_apply, EuclideanSpace.single,
              smul_eq_mul]
            by_cases hb : b = 0 <;> simp [hb]
          · simp [hx]
        · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h1),
            PiLp.zero_apply]
      rw [hslice]
      by_cases h1 : fl' = 0 ∧ i'.val < N
      · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h1)]
        by_cases hx : x' = β (f ((Fintype.equivFin ι).symm ⟨i'.val, h1.2⟩))
        · simp only [hx, ↓reduceIte, map_smul, planeRotation_single_zero, PiLp.smul_apply,
            PiLp.add_apply, EuclideanSpace.single, smul_eq_mul]
          fin_cases a' <;> simp
        · simp [hx]
      · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h1)]; simp
    dsimp only [a0, Af]; simp only [LinearIsometryEquiv.trans_apply]; rw [hR]
    dsimp only [Qw]
    rw [bhmtWorkQuery_def, LinearIsometryEquiv.piLpCongrLeft_symm,
      LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, Equiv.symm_symm,
      bhmtWorkPerm_apply]
    by_cases h1 : fl = 0 ∧ i.val < N
    · have h1' : fl = 0 ∧ i.val < Fintype.card ι := h1
      rw [dite_eq_left_of_eq_true (eq_true h1'), WithLp.ofLp_toLp,
        dite_eq_left_of_eq_true (eq_true h1)]
      dsimp only
      have hadd0 : addMod x (β (f ((Fintype.equivFin ι).symm ⟨i.val, h1.2⟩))) =
          β (f ((Fintype.equivFin ι).symm ⟨i.val, h1.2⟩)) ↔ x = 0 := by
        constructor
        · intro heq
          have := congrArg
            (fun z ↦ subMod z (β (f ((Fintype.equivFin ι).symm ⟨i.val, h1.2⟩)))) heq
          rw [subMod_addMod, subMod_self] at this; exact this
        · rintro rfl
          have hz0 : (0 : Fin (2 ^ m_star)) = ⟨0, by positivity⟩ := rfl
          rw [hz0, addMod_zero_left]
      by_cases hx : x = 0
      · have hr : fl = 0 ∧ i.val < N ∧ x = 0 := ⟨h1.1, h1.2, hx⟩
        rw [dite_eq_left_of_eq_true (eq_true hr)]
        simp only [hadd0.mpr hx, ↓reduceIte]
      · have hl : addMod x (β (f ((Fintype.equivFin ι).symm ⟨i.val, h1.2⟩))) ≠
            β (f ((Fintype.equivFin ι).symm ⟨i.val, h1.2⟩)) := fun h' ↦ hx (hadd0.mp h')
        have hr : ¬ (fl = 0 ∧ i.val < N ∧ x = 0) := fun h' ↦ hx h'.2.2
        rw [dite_eq_right_of_eq_false (eq_false hr)]
        simp only [hl, ↓reduceIte]
    · have h1' : ¬ (fl = 0 ∧ i.val < Fintype.card ι) := h1
      rw [dite_eq_right_of_eq_false (eq_false h1'), WithLp.ofLp_toLp,
        dite_eq_right_of_eq_false (eq_false h1)]
      have hr : ¬ (fl = 0 ∧ i.val < N ∧ x = 0) := fun h' ↦ h1 ⟨h'.1, h'.2.1⟩
      rw [dite_eq_right_of_eq_false (eq_false hr)]
  have ha0_flag : ∀ i x a, a0.ofLp ((i, 1), x, a) = 0 := fun i x a ↦ by rw [ha0_coord]; simp
  have hGf_pow_flag : ∀ r : ℕ, ∀ i x a, ((Gf ^ r) a0).ofLp ((i, 1), x, a) = 0 := by
    intro r; induction r with
    | zero => exact ha0_flag
    | succ s ih =>
      intro i x a
      have hpow : (Gf ^ (s + 1)) a0 = Gf ((Gf ^ s) a0) := by rw [pow_succ']; rfl
      rw [hpow]; dsimp only [Gf]
      rw [LinearIsometryEquiv.trans_apply, reflectUnitVec_apply, PiLp.sub_apply, PiLp.smul_apply,
        ha0_flag, smul_zero, zero_sub]
      have hih : ((SχW.trans (reflectUnitVec a0 ha0) ^ s) a0).ofLp ((i, 1), x, a) = 0 :=
        ih i x a
      dsimp only [SχW]
      rw [phaseFlip_apply]
      by_cases ha : a = 1 <;> simp [ha, SχW, hih]
  have hcast_eq : ∀ {a b : ℕ} (hab : a = b) (U : Fin (b + 1) → _),
      evalBlockSeq Qw a (fun idx ↦ U ⟨idx.val, by omega⟩) = evalBlockSeq Qw b U := by
    intro a b hab U; subst hab; rfl
  have hwChain_eval : ∀ (j : Fin (2 ^ t)) (hj : j.val < M) (r : ℕ),
      evalBlockSeq Qw (4 * r) (buildWorkGroverChain wSeqG M j.val r) a0 =
        (Gf ^ (min r j.val)) a0 := by
    intro j hj r; induction r with
    | zero => rfl
    | succ s ih =>
      dsimp only [buildWorkGroverChain]
      rw [hcast_eq (show 4 * (s + 1) = 4 * s + 4 by omega), evalBlockSeq_appendBlockSeq,
        LinearIsometryEquiv.trans_apply, ih]
      by_cases hs : s < j.val
      · have hdec : decide (s < j.val ∧ j.val < M) = true := by simp [hs, hj]
        rw [hdec, hwSeqG_true, show min s j.val = s by omega,
          show min (s + 1) j.val = s + 1 by omega, pow_succ']; rfl
      · have hdec : decide (s < j.val ∧ j.val < M) = false := by simp [hs]
        rw [hdec, hwSeqG_false _ (hGf_pow_flag _), show min s j.val = j.val by omega,
          show min (s + 1) j.val = j.val by omega]
  have hwFull_eval : ∀ (j : Fin (2 ^ t)), j.val < M →
      evalBlockSeq Qw (4 * M - 2) (wFullSeq j) (EuclideanSpace.single zeroW 1) =
        (Gf ^ j.val) a0 := by
    intro j hj; dsimp only [wFullSeq]
    rw [hcast_eq (show 4 * M - 2 = 2 + 4 * (M - 1) by omega), evalBlockSeq_appendBlockSeq,
      LinearIsometryEquiv.trans_apply, hwSeqA_true, hwChain_eval j hj (M - 1),
      show min (M - 1) j.val = j.val by omega]
  refine ⟨a0, ha0, ha0_coord, fun j ↦ ?_⟩
  have hprodSeq_eq : prodSeq = fun r : Fin (4 * M - 2 + 1) ↦
      if r.val = 0 then (ctrlRegOp UprepCtrl).trans (controlledRight (fun j' ↦ wFullSeq j' 0))
      else controlledRight (fun j' ↦ wFullSeq j' r) := by
    funext r
    dsimp only [prodSeq]
    by_cases hr0 : r.val = 0
    · have hr : r = 0 := Fin.ext hr0
      subst hr; rfl
    · simp [hr0]
  change WithLp.toLp 2 (fun w : W ↦
      (evalBlockSeq (tensorRight Qw) (4 * M - 2) prodSeq
        (EuclideanSpace.single (zeroW, ⟨0, Nat.pos_of_ne_zero (by positivity)⟩) 1)).ofLp (w, j)) = _
  rw [hprodSeq_eq, evalBlockSeq_first_trans (tensorRight Qw) (ctrlRegOp UprepCtrl) (4 * M - 2)
    (fun r ↦ controlledRight (fun j' ↦ wFullSeq j' r)),
    LinearIsometryEquiv.trans_apply,
    evalBlockSeq_controlledRight_slice Qw (4 * M - 2) wFullSeq]
  have hprep_slice : WithLp.toLp 2 (fun w : W ↦
        (ctrlRegOp UprepCtrl (EuclideanSpace.single
          (zeroW, ⟨0, Nat.pos_of_ne_zero (by positivity)⟩) 1)).ofLp (w, j)) =
      if j.val < M then (((Real.sqrt M)⁻¹ : ℝ) : ℂ) • EuclideanSpace.single zeroW 1 else 0 := by
    ext w'; dsimp only [ctrlRegOp]
    rw [WithLp.ofLp_toLp, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
    have hΦ1 : (ΦSwap (tensorRight UprepCtrl (ΦSwap.symm
          (EuclideanSpace.single (zeroW, ⟨0, Nat.pos_of_ne_zero (by positivity)⟩) (1 : ℂ))))).ofLp
          (w', j) =
        (tensorRight UprepCtrl (ΦSwap.symm
          (EuclideanSpace.single (zeroW, ⟨0, Nat.pos_of_ne_zero (by positivity)⟩) (1 : ℂ)))).ofLp
          (j, w') := by
      dsimp only [ΦSwap]
      rw [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]; rfl
    rw [hΦ1, tensorRight_apply_ofLp]
    have hΦs : ΦSwap.symm (EuclideanSpace.single
          (zeroW, ⟨0, Nat.pos_of_ne_zero (by positivity)⟩) (1 : ℂ)) =
        EuclideanSpace.single (⟨0, Nat.pos_of_ne_zero (by positivity)⟩, zeroW) 1 := by
      dsimp only [ΦSwap]; rw [LinearIsometryEquiv.piLpCongrLeft_symm,
        EuclideanSpace.piLpCongrLeft_single]; rfl
    rw [hΦs]
    have hsl : WithLp.toLp 2 (fun j0 : Fin (2 ^ t) ↦
          (EuclideanSpace.single
            (⟨0, Nat.pos_of_ne_zero (by positivity)⟩, zeroW) (1 : ℂ)).ofLp (j0, w')) =
        if w' = zeroW then
          EuclideanSpace.single 0 1 else 0 := by
      ext j0; by_cases hw' : w' = zeroW <;> simp [hw', EuclideanSpace.single]
    rw [hsl]
    by_cases hw' : w' = zeroW
    · subst hw'; simp only [↓reduceIte]
      rw [prefixUniformUnitary_zero hM hMt, prefixUniformVec_apply]
      by_cases hj : j.val < M <;> simp [hj, EuclideanSpace.single]
    · simp only [hw', ↓reduceIte, map_zero, PiLp.zero_apply]
      by_cases hj : j.val < M <;> simp [hj, EuclideanSpace.single, hw']
  rw [hprep_slice]
  by_cases hj : j.val < M
  · simp only [hj, ↓reduceIte, map_smul, hwFull_eval j hj]; rfl
  · simp only [hj, ↓reduceIte, map_zero]

end BhmtCircuit

end QuantumQuery

end
