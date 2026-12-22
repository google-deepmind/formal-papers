module

public import TauCeti.LinearAlgebra.ExteriorPower.Decomposable
public import TauCeti.RingTheory.KoszulComplex.Basic

import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Weitzenböck–Gautheron decomposability and trivector Plücker criteria on exterior powers

Using the dual interior product
`TauCeti.koszulDifferential α r : ⋀[R]^(r + 1) V →ₗ[R] ⋀[R]^r V` (the restriction of
`CliffordAlgebra.contractLeft` for the zero quadratic form on `ExteriorAlgebra R V`), this module
develops the classical quadratic decomposability criteria for multivectors.

Over a finite-dimensional vector space `V` over an arbitrary field `K` (in any characteristic) and
for every degree `r + 1` with `2 ≤ r`, we prove the normalized Weitzenböck reconstruction formula
and the **Weitzenböck–Gautheron decomposability criterion**: a multivector `θ ∈ ⋀[K]^(r + 1) V` is
decomposable (`θ ∈ Set.range (exteriorPower.ιMulti K (r + 1))`) if and only if for every
`α : Module.Dual K V`, `δ : Fin r → Module.Dual K V`, and `i : Fin r`, the quadratic exchange
identity between the vector contraction `exteriorPower.contract` and `TauCeti.koszulDifferential`
vanishes. We also establish sharpness of the hypothesis `2 ≤ r` by showing that at `r = 1` the
quadratic exchange identity holds identically for every bivector.

In degree `3`, we deduce the characteristic-free **trivector Plücker decomposability equivalence**:
`θ ∈ ⋀[K]^3 V` is decomposable if and only if `(i_α θ) ∧ (i_β θ) = 0` in `⋀[K]^4 V` for all
`α, β : Module.Dual K V`. Finally, we establish non-decomposability criteria for bivectors with
nonvanishing self-wedge, three-term bivector sums in characteristic not two, and sums of two pure
`(k + 2)`-vectors sharing a `k`-vector prefix.

## Main declarations

* `exteriorPower.pairingDual_ιMulti_koszulDifferential`, `exteriorPower.koszulDifferential_comm`:
  determinant-pairing adjointness and anticommutativity of `TauCeti.koszulDifferential`.
* `exteriorPower.contract_wedge_koszulDifferential_add_eq_zero_one`: sharpness of `2 ≤ r` showing
  that every bivector satisfies the `r = 1` Weitzenböck quadratic identity.
* `exteriorPower.contract_wedge_koszulDifferential_add_eq_zero_of_mem_range_ιMulti`,
  `exteriorPower.eq_ιMulti_of_contract_wedge_koszulDifferential_add_eq_zero`,
  `exteriorPower.mem_range_ιMulti_of_contract_wedge_koszulDifferential_add_eq_zero`,
  `exteriorPower.mem_range_ιMulti_iff_contract_wedge_koszulDifferential_add_eq_zero`: normalized
  Weitzenböck reconstruction and the Weitzenböck–Gautheron decomposability equivalence.
* `exteriorPower.mem_range_ιMulti_three_iff_forall_wedge_koszulDifferential_eq_zero`: trivector
  Plücker decomposability equivalence on `⋀[K]^3 V`.
* `exteriorPower.not_mem_range_ιMulti_two_of_wedge_self_ne_zero`,
  `exteriorPower.bivector_three_term_not_mem_range_ιMulti`,
  `exteriorPower.common_prefix_two_plane_sum_not_mem_range_ιMulti`: non-decomposability criteria
  for sums of pure wedges.

## References

* C. Sardón, X. Zhao, *(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry*,
  arXiv:2510.08307 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace exteriorPower

open TauCeti (koszulDifferential)

section KoszulDifferential

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {r : ℕ}

/-- Adjointness of `TauCeti.koszulDifferential` with left exterior multiplication by `α` under
`exteriorPower.pairingDual`. -/
@[simp, grind =]
theorem pairingDual_ιMulti_koszulDifferential (α : Module.Dual R V) (β : Fin r → Module.Dual R V)
    (θ : ⋀[R]^(r + 1) V) :
    pairingDual R V r (ιMulti R r β) (koszulDifferential α r θ) =
      pairingDual R V (r + 1) (ιMulti R (r + 1) (Fin.cons α β)) θ := by
  have hlin : pairingDual R V r (ιMulti R r β) ∘ₗ koszulDifferential α r =
      pairingDual R V (r + 1) (ιMulti R (r + 1) (Fin.cons α β)) := by
    refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      TauCeti.koszulDifferential_ιMulti, map_sum, map_smul, smul_eq_mul, pairingDual_ιMulti_ιMulti]
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.submatrix, Fin.removeNth_apply]
  exact LinearMap.congr_fun hlin θ

/-- Dual interior products with two linear functionals anticommute. -/
theorem koszulDifferential_comm (α β : Module.Dual R V) (θ : ⋀[R]^(r + 2) V) :
    koszulDifferential α r (koszulDifferential β (r + 1) θ) =
      -koszulDifferential β r (koszulDifferential α (r + 1) θ) := by
  ext
  simp only [TauCeti.coe_koszulDifferential_apply, Submodule.coe_neg]
  exact CliffordAlgebra.contractLeft_comm α β θ.val

private theorem coe_oneEquiv_symm (v : V) :
    ((oneEquiv R V).symm v : ExteriorAlgebra R V) = ExteriorAlgebra.ι R v := by
  rw [oneEquiv_symm_apply, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]

private theorem apply_oneEquiv (ξ : Module.Dual R V) (x : ⋀[R]^1 V) :
    ξ (oneEquiv R V x) = pairingDual R V 1 (ιMulti R 1 ![ξ]) x := by
  have hlin : ξ ∘ₗ (oneEquiv R V).toLinearMap = pairingDual R V 1 (ιMulti R 1 ![ξ]) := by
    refine linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    simp [pairingDual_ιMulti_ιMulti]
  exact LinearMap.congr_fun hlin x

private theorem pairingDual_ιMulti_ofEq_wedge_one (γ : Fin (r + 1) → Module.Dual R V) (v : V)
    (η : ⋀[R]^r V) :
    pairingDual R V (r + 1) (ιMulti R (r + 1) γ)
        (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· V) (Nat.add_comm 1 r))
          (wedge R V 1 r ((oneEquiv R V).symm v) η)) =
      ∑ p : Fin (r + 1),
        (-1 : R) ^ (p : ℕ) * γ p v * pairingDual R V r (ιMulti R r (p.removeNth γ)) η := by
  have hlin :
      pairingDual R V (r + 1) (ιMulti R (r + 1) γ) ∘ₗ
          (LinearEquiv.ofEq _ _ (congrArg (⋀[R]^· V) (Nat.add_comm 1 r))).toLinearMap ∘ₗ
          wedge R V 1 r ((oneEquiv R V).symm v) =
        ∑ p : Fin (r + 1),
          ((-1 : R) ^ (p : ℕ) * γ p v) • pairingDual R V r (ιMulti R r (p.removeNth γ)) := by
    refine linearMap_ext (AlternatingMap.ext fun w ↦ ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, oneEquiv_symm_apply, wedge_ιMulti,
      ofEq_ιMulti (Nat.add_comm 1 r), LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    have hcons :
        Fin.append (fun _ : Fin 1 ↦ v) w ∘ Fin.cast (Nat.add_comm r 1) = Fin.cons v w := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change Fin.append (fun _ : Fin 1 ↦ v) w (Fin.castAdd r 0) = v
        simp
      · have hc : Fin.cast (Nat.add_comm r 1) j.succ = Fin.natAdd 1 j := by
          ext
          simp [Nat.add_comm]
        simp [hc]
    rw [hcons, pairingDual_ιMulti_ιMulti, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [pairingDual_ιMulti_ιMulti]
    simp [Matrix.submatrix, Fin.removeNth_apply]
  have h := LinearMap.congr_fun hlin η
  simpa [LinearMap.sum_apply, smul_eq_mul, mul_assoc] using h

end KoszulDifferential

section WeitzenbockForward

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module.IsReflexive R V]

private theorem oneEquiv_symm_contract_one (δ : Fin 1 → Module.Dual R V) (θ : ⋀[R]^2 V) :
    (oneEquiv R V).symm (contract R V 1 (ιMulti R 1 δ) θ) = koszulDifferential (δ 0) 1 θ := by
  apply (oneEquiv R V).injective
  apply (Module.evalEquiv R V).injective
  ext ξ
  simp only [LinearEquiv.apply_symm_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
    apply_contract_ιMulti, apply_oneEquiv, pairingDual_ιMulti_koszulDifferential]
  have htuple : Fin.snoc δ ξ = Fin.cons (α := fun _ ↦ Module.Dual R V) (δ 0) ![ξ] := by
    ext j
    fin_cases j <;> rfl
  rw [htuple]

/-- Sharpness of `2 ≤ r` in the Weitzenböck–Gautheron criterion: at `r = 1`, the quadratic
exchange identity holds identically for every bivector `θ : ⋀[R]^2 V` (including non-decomposable
bivectors). -/
theorem contract_wedge_koszulDifferential_add_eq_zero_one (θ : ⋀[R]^2 V) (α : Module.Dual R V)
    (δ : Fin 1 → Module.Dual R V) (i : Fin 1) :
    wedge R V 1 1 ((oneEquiv R V).symm (contract R V 1 (ιMulti R 1 δ) θ))
        (koszulDifferential α 1 θ) +
      wedge R V 1 1
        ((oneEquiv R V).symm (contract R V 1 (ιMulti R 1 (Function.update δ i α)) θ))
        (koszulDifferential (δ i) 1 θ) = 0 := by
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  rw [oneEquiv_symm_contract_one, oneEquiv_symm_contract_one, Function.update_self]
  set x := oneEquiv R V (koszulDifferential (δ 0) 1 θ)
  set y := oneEquiv R V (koszulDifferential α 1 θ)
  have hx : koszulDifferential (δ 0) 1 θ = (oneEquiv R V).symm x := by simp [x]
  have hy : koszulDifferential α 1 θ = (oneEquiv R V).symm y := by simp [y]
  rw [hx, hy]
  ext
  simp only [Submodule.coe_add, ZeroMemClass.coe_zero, coe_wedge, coe_oneEquiv_symm]
  have hsq := ExteriorAlgebra.ι_sq_zero (R := R) (x + y)
  rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
    zero_add, add_zero] at hsq
  exact hsq

/-- Every decomposable `(r + 1)`-vector satisfies the Weitzenböck quadratic exchange identity over
any commutative ring. -/
theorem contract_wedge_koszulDifferential_add_eq_zero_of_mem_range_ιMulti {r : ℕ}
    {θ : ⋀[R]^(r + 1) V} (hθ : θ ∈ Set.range (ιMulti R (r + 1))) (α : Module.Dual R V)
    (δ : Fin r → Module.Dual R V) (i : Fin r) :
    wedge R V 1 r ((oneEquiv R V).symm (contract R V r (ιMulti R r δ) θ))
        (koszulDifferential α r θ) +
      wedge R V 1 r
        ((oneEquiv R V).symm (contract R V r (ιMulti R r (Function.update δ i α)) θ))
        (koszulDifferential (δ i) r θ) = 0 := by
  obtain ⟨v, rfl⟩ := hθ
  set θ₀ := ιMulti R (r + 1) v
  set w₁ := contract R V r (ιMulti R r δ) θ₀
  set w₂ := contract R V r (ιMulti R r (Function.update δ i α)) θ₀
  have hw₁ : ExteriorAlgebra.ι R w₁ * (θ₀ : ExteriorAlgebra R V) = 0 := by
    simpa [θ₀, w₁] using ι_contract_mul_ιMulti_eq_zero (ιMulti R r δ) v
  have hw₂ : ExteriorAlgebra.ι R w₂ * (θ₀ : ExteriorAlgebra R V) = 0 := by
    simpa [θ₀, w₂] using ι_contract_mul_ιMulti_eq_zero (ιMulti R r (Function.update δ i α)) v
  have hc₁ : ExteriorAlgebra.ι R w₁ * (koszulDifferential α r θ₀ : ExteriorAlgebra R V) =
      α w₁ • (θ₀ : ExteriorAlgebra R V) := by
    have h := CliffordAlgebra.contractLeft_ι_mul α w₁ θ₀.val
    rw [← TauCeti.coe_koszulDifferential_apply α r θ₀] at h
    change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R V)) α
        (ExteriorAlgebra.ι R w₁ * (θ₀ : ExteriorAlgebra R V)) =
      α w₁ • (θ₀ : ExteriorAlgebra R V) -
        ExteriorAlgebra.ι R w₁ * (koszulDifferential α r θ₀ : ExteriorAlgebra R V) at h
    rw [hw₁, map_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hc₂ : ExteriorAlgebra.ι R w₂ * (koszulDifferential (δ i) r θ₀ : ExteriorAlgebra R V) =
      δ i w₂ • (θ₀ : ExteriorAlgebra R V) := by
    have h := CliffordAlgebra.contractLeft_ι_mul (δ i) w₂ θ₀.val
    rw [← TauCeti.coe_koszulDifferential_apply (δ i) r θ₀] at h
    change CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R V)) (δ i)
        (ExteriorAlgebra.ι R w₂ * (θ₀ : ExteriorAlgebra R V)) =
      δ i w₂ • (θ₀ : ExteriorAlgebra R V) -
        ExteriorAlgebra.ι R w₂ * (koszulDifferential (δ i) r θ₀ : ExteriorAlgebra R V) at h
    rw [hw₂, map_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hswap : Fin.snoc (Function.update δ i α) (δ i) =
      Fin.snoc δ α ∘ Equiv.swap i.castSucc (Fin.last r) := by
    ext x
    refine Fin.lastCases ?_ (fun j ↦ ?_) x
    · simp [Equiv.swap_apply_right]
    · by_cases hji : j = i
      · subst hji
        simp [Equiv.swap_apply_left]
      · have hjlast : j.castSucc ≠ Fin.last r := (Fin.castSucc_lt_last j).ne
        have hji' : j.castSucc ≠ i.castSucc := Fin.castSucc_inj.not.mpr hji
        simp [Function.update_of_ne hji, Equiv.swap_apply_of_ne_of_ne hji' hjlast]
  have hsum : α w₁ + δ i w₂ = 0 := by
    rw [show α w₁ = pairingDual R V (r + 1) (ιMulti R (r + 1) (Fin.snoc δ α)) θ₀ from
      apply_contract_ιMulti δ θ₀ α,
      show δ i w₂ = pairingDual R V (r + 1)
        (ιMulti R (r + 1) (Fin.snoc (Function.update δ i α) (δ i))) θ₀ from
      apply_contract_ιMulti (Function.update δ i α) θ₀ (δ i),
      hswap, AlternatingMap.map_perm, Equiv.Perm.sign_swap (Fin.castSucc_lt_last i).ne]
    simp
  ext
  rw [Submodule.coe_add, ZeroMemClass.coe_zero, coe_wedge, coe_wedge, coe_oneEquiv_symm,
    coe_oneEquiv_symm, hc₁, hc₂, ← add_smul, hsum, zero_smul]

end WeitzenbockForward

section WeitzenbockConverse

private theorem snoc_removeNth_self {α : Type*} {r : ℕ} (β : Fin (r + 1) → α) (k : Fin (r + 1)) :
    Fin.snoc (k.removeNth β) (β k) = β ∘ Fin.cycleIcc k (Fin.last r) := by
  ext x
  refine Fin.lastCases ?_ (fun p ↦ ?_) x
  · simp [Fin.cycleIcc_of_last (Fin.le_last k)]
  · have h := congr_fun (Fin.cycleIcc_comp_succAbove k (Fin.last r) (Fin.le_last k)) p
    simpa [Fin.removeNth_apply, Fin.succAbove_last] using congrArg β h.symm

private theorem pairingDual_removeNth_koszulDifferential_beta {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] {r : ℕ} {θ : ⋀[R]^(r + 1) V} {β : Fin (r + 1) → Module.Dual R V}
    (hβ : pairingDual R V (r + 1) (ιMulti R (r + 1) β) θ = 1) (p q : Fin (r + 1)) :
    pairingDual R V r (ιMulti R r (p.removeNth β)) (koszulDifferential (β q) r θ) =
      if p = q then (-1 : R) ^ (q : ℕ) else 0 := by
  rw [pairingDual_ιMulti_koszulDifferential]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte]
    rw [Fin.cons_removeNth_eq_comp_cycleRange_symm, AlternatingMap.map_perm,
      Units.smul_def, map_zsmul, LinearMap.smul_apply, hβ]
    change (Equiv.Perm.sign p.cycleRange⁻¹ : ℤ) • (1 : R) = (-1 : R) ^ (p : ℕ)
    rw [Equiv.Perm.sign_inv, Fin.sign_cycleRange, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, zsmul_eq_mul, mul_one]
    push_cast
    rfl
  · simp only [hpq, ↓reduceIte]
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (Ne.symm hpq)
    have hzero : ιMulti R (r + 1) (Fin.cons (β q) (p.removeNth β)) = 0 :=
      (ιMulti R (r + 1)).map_eq_zero_of_eq _ (i := 0) (j := a.succ)
        (by simp [Fin.removeNth_apply, ha]) (Fin.succ_ne_zero a).symm
    simp [hzero]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private noncomputable def weitzenbockVec {r : ℕ} (θ : ⋀[K]^(r + 1) V)
    (β : Fin (r + 1) → Module.Dual K V) (k : Fin (r + 1)) : V :=
  (-1 : K) ^ ((k : ℕ) + r) • contract K V r (ιMulti K r (k.removeNth β)) θ

private theorem apply_weitzenbockVec_beta {r : ℕ} {θ : ⋀[K]^(r + 1) V}
    {β : Fin (r + 1) → Module.Dual K V}
    (hβ : pairingDual K V (r + 1) (ιMulti K (r + 1) β) θ = 1) (j k : Fin (r + 1)) :
    β j (weitzenbockVec θ β k) = if j = k then 1 else 0 := by
  rw [weitzenbockVec, map_smul, smul_eq_mul, apply_contract_ιMulti]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    rw [snoc_removeNth_self, AlternatingMap.map_perm,
      Fin.sign_cycleIcc_of_le (Fin.le_last j), Units.smul_def, map_zsmul, LinearMap.smul_apply, hβ]
    have hle : (j : ℕ) ≤ r := Nat.lt_succ_iff.mp j.isLt
    have hexp : (j : ℕ) + r + (r - (j : ℕ)) = 2 * r := by omega
    rw [Fin.val_last, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, zsmul_eq_mul,
      mul_one]
    push_cast
    rw [← pow_add, hexp, pow_mul]
    norm_num
  · simp only [hjk, ↓reduceIte]
    obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq hjk
    have hzero : ιMulti K (r + 1) (Fin.snoc (k.removeNth β) (β j)) = 0 :=
      (ιMulti K (r + 1)).map_eq_zero_of_eq _ (i := p.castSucc) (j := Fin.last r)
        (by simp [Fin.removeNth_apply, hp]) (Fin.castSucc_lt_last p).ne
    simp [hzero]

private theorem pairingDual_eq_zero_of_all_ker_or_range {r : ℕ} (hr : 2 ≤ r) {θ : ⋀[K]^(r + 1) V}
    {β : Fin (r + 1) → Module.Dual K V}
    (hβ : pairingDual K V (r + 1) (ιMulti K (r + 1) β) θ = 1)
    (hW : ∀ (α : Module.Dual K V) (δ : Fin r → Module.Dual K V) (i : Fin r),
      wedge K V 1 r ((oneEquiv K V).symm (contract K V r (ιMulti K r δ) θ))
          (koszulDifferential α r θ) +
        wedge K V 1 r
          ((oneEquiv K V).symm (contract K V r (ιMulti K r (Function.update δ i α)) θ))
          (koszulDifferential (δ i) r θ) = 0)
    (ξ : Fin (r + 1) → Module.Dual K V) {j₀ : Fin (r + 1)}
    (hj₀ : ∀ k, ξ j₀ (weitzenbockVec θ β k) = 0)
    (hall : ∀ j, (∀ k, ξ j (weitzenbockVec θ β k) = 0) ∨ ξ j ∈ Set.range β) :
    pairingDual K V (r + 1) (ιMulti K (r + 1) ξ) θ = 0 := by
  classical
  let isW : Module.Dual K V → Prop := fun ω ↦ ∀ k, ω (weitzenbockVec θ β k) = 0
  suffices hmain : ∀ (m : ℕ), 1 ≤ m → m ≤ r + 1 →
      ∀ (ξ : Fin (r + 1) → Module.Dual K V),
        (∀ j, isW (ξ j) ∨ ξ j ∈ Set.range β) →
        (Finset.univ.filter fun j ↦ isW (ξ j)).card = m →
        pairingDual K V (r + 1) (ιMulti K (r + 1) ξ) θ = 0 by
    set m := (Finset.univ.filter fun j ↦ isW (ξ j)).card
    have hm1 : 1 ≤ m :=
      Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
    have hmr : m ≤ r + 1 := by
      simpa [m] using Finset.card_le_univ (Finset.univ.filter fun j ↦ isW (ξ j))
    exact hmain m hm1 hmr ξ hall rfl
  have hnotW_beta (k : Fin (r + 1)) : ¬ isW (β k) := by
    intro hk
    have h1 := hk k
    rw [apply_weitzenbockVec_beta hβ k k] at h1
    simp at h1
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1 hmr ξ hξ hcard
    by_cases hm_eq1 : m = 1
    · subst hm_eq1
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard
      have hj₀_mem : isW (ξ j₀) := by
        have : j₀ ∈ Finset.univ.filter (fun j ↦ isW (ξ j)) := by simp [hj₀]
        exact (Finset.mem_filter.mp this).2
      have hother (p : Fin r) : (j₀.removeNth ξ) p ∈ Set.range β := by
        rcases hξ (j₀.succAbove p) with hw | hb
        · exfalso
          have hmem : j₀.succAbove p ∈ Finset.univ.filter (fun j ↦ isW (ξ j)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
          rw [hj₀, Finset.mem_singleton] at hmem
          exact Fin.succAbove_ne j₀ p hmem
        · simpa [Fin.removeNth_apply] using hb
      choose f hf using hother
      have hrem : j₀.removeNth ξ = β ∘ f := funext fun p ↦ (hf p).symm
      have hsnoc_zero :
          pairingDual K V (r + 1) (ιMulti K (r + 1) (Fin.snoc (j₀.removeNth ξ) (ξ j₀))) θ = 0 := by
        rw [hrem, ← apply_contract_ιMulti]
        by_cases hfinj : Function.Injective f
        · have hlt : (Finset.univ.image f).card < (Finset.univ : Finset (Fin (r + 1))).card := by
            rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin, Finset.card_fin]
            omega
          obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          have hne (p : Fin r) : f p ≠ k := fun h ↦
            hk (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ p))
          choose g hg using fun p ↦ Fin.exists_succAbove_eq (hne p)
          have hginj : Function.Injective g := fun a b hab ↦
            hfinj (by rw [← hg a, ← hg b, hab])
          let e : Equiv.Perm (Fin r) :=
            Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
          have hfe : β ∘ f = k.removeNth β ∘ e := by
            ext p
            simp [e, Fin.removeNth_apply, hg]
          rw [hfe, AlternatingMap.map_perm, Units.smul_def, map_zsmul, LinearMap.smul_apply,
            map_zsmul]
          have hk0 : ξ j₀ (contract K V r (ιMulti K r (k.removeNth β)) θ) = 0 := by
            have h0 := hj₀_mem k
            rw [weitzenbockVec, map_smul, smul_eq_mul] at h0
            exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
          simp [hk0]
        · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hfinj
          have hz : ιMulti K r (β ∘ f) = 0 :=
            (ιMulti K r).map_eq_zero_of_eq (β ∘ f) (congrArg β hab) hne
          simp [hz]
      rw [snoc_removeNth_self, AlternatingMap.map_perm, Units.smul_def, map_zsmul,
        LinearMap.smul_apply] at hsnoc_zero
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.cycleIcc j₀ (Fin.last r))) with hs | hs <;>
        simpa [hs] using hsnoc_zero
    · by_cases hmr_lt : m ≤ r
      · have hm2 : 2 ≤ m := by omega
        have hpos : 0 < (Finset.univ.filter fun j ↦ isW (ξ j)).card := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
        have haW : isW (ξ a) := (Finset.mem_filter.mp ha).2
        have hlt_univ :
            (Finset.univ.filter fun j ↦ isW (ξ j)).card <
              (Finset.univ : Finset (Fin (r + 1))).card := by
          rw [hcard, Finset.card_fin]
          omega
        obtain ⟨c, _, hc_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
        have hcW : ¬ isW (ξ c) := fun h ↦ hc_not (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
        have hac : a ≠ c := fun h ↦ hcW (h ▸ haW)
        let σ₁ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 a
        let c' : Fin (r + 1) := σ₁.symm c
        have hc'0 : c' ≠ 0 := by
          intro h
          have : σ₁ c' = a := by simp [h, σ₁]
          have hc_eq : σ₁ c' = c := Equiv.apply_symm_apply σ₁ c
          exact hac (this.symm.trans hc_eq)
        let σ₂ : Equiv.Perm (Fin (r + 1)) := Equiv.swap (Fin.last r) c'
        let σ : Equiv.Perm (Fin (r + 1)) := σ₂.trans σ₁
        have h0_last : (0 : Fin (r + 1)) ≠ Fin.last r := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        have hσ0 : σ 0 = a := by
          simp [σ, σ₂, σ₁, Equiv.swap_apply_of_ne_of_ne h0_last hc'0.symm]
        have hσlast : σ (Fin.last r) = c := by
          simp [σ, σ₂, c']
        set ξ' := ξ ∘ σ
        have hξ'0 : isW (ξ' 0) := by simpa [ξ', hσ0] using haW
        have hξ'last_range : ξ' (Fin.last r) ∈ Set.range β := by
          rcases hξ c with hw | hb
          · exact False.elim (hcW hw)
          · simpa [ξ', hσlast] using hb
        obtain ⟨q, hq⟩ := hξ'last_range
        have hcard' : (Finset.univ.filter fun j ↦ isW (ξ' j)).card = m := by
          rw [← hcard]
          refine Finset.card_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ σ.injective h)
            (fun j hj ↦ ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [ξ'] using (Finset.mem_filter.mp hj).2
        let i₀ : Fin r := ⟨0, by omega⟩
        have hi₀_cast : i₀.castSucc = (0 : Fin (r + 1)) := rfl
        set δ' : Fin r → Module.Dual K V := Fin.init ξ'
        have hδ'0 : δ' i₀ = ξ' 0 := rfl
        have hsnoc_δ' : Fin.snoc δ' (β q) = ξ' := by
          rw [hq, Fin.snoc_init_self]
        set δ : Fin r → Module.Dual K V := Function.update δ' i₀ (β q)
        have hδ0 : δ i₀ = β q := Function.update_self i₀ (β q) δ'
        have hupd_δ : Function.update δ i₀ (ξ' 0) = δ' := by
          rw [Function.update_idem, ← hδ'0, Function.update_eq_self]
        have heq := congrArg
          (pairingDual K V (r + 1) (ιMulti K (r + 1) β) ∘
            LinearEquiv.ofEq _ _ (congrArg (⋀[K]^· V) (Nat.add_comm 1 r)))
          (hW (ξ' 0) δ i₀)
        simp only [Function.comp_apply, map_add, map_zero, hupd_δ, hδ0,
          pairingDual_ιMulti_ofEq_wedge_one] at heq
        have hterm1 :
            (∑ p : Fin (r + 1), (-1 : K) ^ (p : ℕ) *
              β p (contract K V r (ιMulti K r δ) θ) *
              pairingDual K V r (ιMulti K r (p.removeNth β))
                (koszulDifferential (ξ' 0) r θ)) = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hbp : β p (contract K V r (ιMulti K r δ) θ) = 0 := by
            rw [apply_contract_ιMulti]
            let η_sub : Fin (r + 1) → Module.Dual K V := Fin.snoc δ (β p)
            have hη_last : η_sub (Fin.last r) = β p := Fin.snoc_last _ _
            have hη_cast (x : Fin r) : η_sub x.castSucc = δ x := Fin.snoc_castSucc _ _ x
            have hfilt :
                (Finset.univ.filter fun j ↦ isW (η_sub j)) =
                  (Finset.univ.filter fun j ↦ isW (ξ' j)).erase 0 := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
              refine Fin.lastCases ?_ (fun x ↦ ?_) j
              · rw [hη_last]
                exact ⟨fun h ↦ False.elim (hnotW_beta p h),
                  fun ⟨_, h⟩ ↦ False.elim (hnotW_beta q (hq.symm ▸ h))⟩
              · rw [hη_cast]
                by_cases hx0 : x = i₀
                · subst hx0
                  rw [hδ0, hi₀_cast]
                  exact ⟨fun h ↦ False.elim (hnotW_beta q h), fun ⟨h, _⟩ ↦ False.elim (h rfl)⟩
                · have hxcast : x.castSucc ≠ 0 :=
                    fun h ↦ hx0 (Fin.ext (by simpa using congrArg Fin.val h))
                  have hδx : δ x = ξ' x.castSucc := Function.update_of_ne hx0 _ δ'
                  rw [hδx]
                  exact ⟨fun h ↦ ⟨hxcast, h⟩, And.right⟩
            have h0_mem : (0 : Fin (r + 1)) ∈ Finset.univ.filter (fun j ↦ isW (ξ' j)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hξ'0⟩
            have hcard_sub :
                (Finset.univ.filter fun j ↦ isW (η_sub j)).card = m - 1 := by
              rw [hfilt, Finset.card_erase_of_mem h0_mem, hcard']
            have hξ_sub (j : Fin (r + 1)) :
                isW (η_sub j) ∨ η_sub j ∈ Set.range β := by
              refine Fin.lastCases (Or.inr ⟨p, hη_last.symm⟩) (fun x ↦ ?_) j
              rw [hη_cast]
              by_cases hx0 : x = i₀
              · subst hx0
                exact Or.inr ⟨q, hδ0.symm⟩
              · have hδx : δ x = ξ (σ x.castSucc) := Function.update_of_ne hx0 _ δ'
                rw [hδx]
                exact hξ (σ x.castSucc)
            exact ih (m - 1) (by omega) (by omega) (by omega) η_sub hξ_sub hcard_sub
          simp [hbp]
        have hterm2 :
            (∑ p : Fin (r + 1), (-1 : K) ^ (p : ℕ) *
              β p (contract K V r (ιMulti K r δ') θ) *
              pairingDual K V r (ιMulti K r (p.removeNth β)) (koszulDifferential (β q) r θ)) =
              pairingDual K V (r + 1) (ιMulti K (r + 1) ξ') θ := by
          rw [Finset.sum_eq_single q]
          · rw [pairingDual_removeNth_koszulDifferential_beta hβ q q]
            simp only [↓reduceIte]
            rw [mul_right_comm, ← pow_add, ← two_mul, pow_mul]
            norm_num
            rw [hsnoc_δ']
          · intro p _ hpq
            rw [pairingDual_removeNth_koszulDifferential_beta hβ p q]
            simp [hpq]
          · simp
        rw [hterm1, zero_add, hterm2] at heq
        dsimp only [ξ'] at heq
        rw [AlternatingMap.map_perm, Units.smul_def, map_zsmul, LinearMap.smul_apply] at heq
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs] using heq
      · have hm_top : m = r + 1 := by omega
        have hallW (j : Fin (r + 1)) : isW (ξ j) := by
          have hfull : Finset.univ.filter (fun j ↦ isW (ξ j)) = Finset.univ :=
            Finset.eq_univ_of_card _ (by rw [hcard, hm_top, Fintype.card_fin])
          have hj : j ∈ Finset.univ.filter (fun j ↦ isW (ξ j)) := by
            rw [hfull]
            exact Finset.mem_univ j
          exact (Finset.mem_filter.mp hj).2
        have h0_last : (0 : Fin (r + 1)) ≠ Fin.last r := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        let i₀ : Fin r := ⟨0, by omega⟩
        have hi₀_cast : i₀.castSucc = (0 : Fin (r + 1)) := rfl
        set δ' : Fin r → Module.Dual K V := Fin.init ξ
        set δ : Fin r → Module.Dual K V := Function.update δ' i₀ (β 0)
        have hδ0 : δ i₀ = β 0 := Function.update_self i₀ (β 0) δ'
        have hupd_δ : Function.update δ i₀ (ξ 0) = δ' := by
          rw [Function.update_idem]
          exact Function.update_eq_self i₀ δ'
        set γ : Fin (r + 1) → Module.Dual K V := Function.update β 0 (ξ (Fin.last r))
        have heq := congrArg
          (pairingDual K V (r + 1) (ιMulti K (r + 1) γ) ∘
            LinearEquiv.ofEq _ _ (congrArg (⋀[K]^· V) (Nat.add_comm 1 r)))
          (hW (ξ 0) δ i₀)
        simp only [Function.comp_apply, map_add, map_zero, hupd_δ, hδ0,
          pairingDual_ιMulti_ofEq_wedge_one] at heq
        have hterm1 :
            (∑ p : Fin (r + 1), (-1 : K) ^ (p : ℕ) *
              γ p (contract K V r (ιMulti K r δ) θ) *
              pairingDual K V r (ιMulti K r (p.removeNth γ))
                (koszulDifferential (ξ 0) r θ)) = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hγp : γ p (contract K V r (ιMulti K r δ) θ) = 0 := by
            rw [apply_contract_ιMulti]
            by_cases hp0 : p = 0
            · subst hp0
              have hγ0 : γ 0 = ξ (Fin.last r) := Function.update_self 0 _ β
              rw [hγ0]
              let η_sub : Fin (r + 1) → Module.Dual K V := Fin.snoc δ (ξ (Fin.last r))
              have hη_last : η_sub (Fin.last r) = ξ (Fin.last r) := Fin.snoc_last _ _
              have hη_cast (x : Fin r) : η_sub x.castSucc = δ x := Fin.snoc_castSucc _ _ x
              have hfilt :
                  (Finset.univ.filter fun j ↦ isW (η_sub j)) =
                    Finset.univ.erase 0 := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
                refine Fin.lastCases ?_ (fun x ↦ ?_) j
                · rw [hη_last]
                  exact ⟨fun _ ↦ h0_last.symm, fun _ ↦ hallW (Fin.last r)⟩
                · rw [hη_cast]
                  by_cases hx0 : x = i₀
                  · subst hx0
                    rw [hδ0, hi₀_cast]
                    exact ⟨fun h ↦ False.elim (hnotW_beta 0 h), fun h ↦ False.elim (h rfl)⟩
                  · have hxcast : x.castSucc ≠ 0 :=
                      fun h ↦ hx0 (Fin.ext (by simpa using congrArg Fin.val h))
                    have hδx : δ x = ξ x.castSucc := Function.update_of_ne hx0 _ δ'
                    rw [hδx]
                    exact ⟨fun _ ↦ hxcast, fun _ ↦ hallW x.castSucc⟩
              have hsub (j : Fin (r + 1)) :
                  isW (η_sub j) ∨ η_sub j ∈ Set.range β := by
                refine Fin.lastCases (Or.inl (hη_last.symm ▸ hallW (Fin.last r))) (fun x ↦ ?_) j
                rw [hη_cast]
                by_cases hx0 : x = i₀
                · subst hx0
                  exact Or.inr ⟨0, hδ0.symm⟩
                · have hδx : δ x = ξ x.castSucc := Function.update_of_ne hx0 _ δ'
                  exact Or.inl (hδx.symm ▸ hallW x.castSucc)
              exact ih r (by omega) (by omega) (by omega) η_sub hsub
                (by
                  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
                  omega)
            · have hγp_eq : γ p = β p := Function.update_of_ne hp0 _ β
              rw [hγp_eq]
              let η_sub : Fin (r + 1) → Module.Dual K V := Fin.snoc δ (β p)
              have hη_last : η_sub (Fin.last r) = β p := Fin.snoc_last _ _
              have hη_cast (x : Fin r) : η_sub x.castSucc = δ x := Fin.snoc_castSucc _ _ x
              have hfilt :
                  (Finset.univ.filter fun j ↦ isW (η_sub j)) =
                    (Finset.univ.erase 0).erase (Fin.last r) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
                refine Fin.lastCases ?_ (fun x ↦ ?_) j
                · rw [hη_last]
                  exact ⟨fun h ↦ False.elim (hnotW_beta p h), fun ⟨h, _⟩ ↦ False.elim (h rfl)⟩
                · rw [hη_cast]
                  by_cases hx0 : x = i₀
                  · subst hx0
                    rw [hδ0, hi₀_cast]
                    exact ⟨fun h ↦ False.elim (hnotW_beta 0 h), fun ⟨_, h⟩ ↦ False.elim (h rfl)⟩
                  · have hxcast : x.castSucc ≠ 0 :=
                      fun h ↦ hx0 (Fin.ext (by simpa using congrArg Fin.val h))
                    have hδx : δ x = ξ x.castSucc := Function.update_of_ne hx0 _ δ'
                    rw [hδx]
                    exact ⟨fun _ ↦ ⟨(Fin.castSucc_lt_last x).ne, hxcast⟩,
                      fun _ ↦ hallW x.castSucc⟩
              have hsub (j : Fin (r + 1)) :
                  isW (η_sub j) ∨ η_sub j ∈ Set.range β := by
                refine Fin.lastCases (Or.inr ⟨p, hη_last.symm⟩) (fun x ↦ ?_) j
                rw [hη_cast]
                by_cases hx0 : x = i₀
                · subst hx0
                  exact Or.inr ⟨0, hδ0.symm⟩
                · have hδx : δ x = ξ x.castSucc := Function.update_of_ne hx0 _ δ'
                  exact Or.inl (hδx.symm ▸ hallW x.castSucc)
              have hcard_er :
                  ((Finset.univ.erase (0 : Fin (r + 1))).erase (Fin.last r)).card = r - 1 := by
                rw [Finset.card_erase_of_mem
                    (Finset.mem_erase.mpr ⟨h0_last.symm, Finset.mem_univ _⟩),
                  Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
                omega
              exact ih (r - 1) (by omega) (by omega) (by omega) η_sub hsub (hfilt ▸ hcard_er)
          simp [hγp]
        have hterm2 :
            (∑ p : Fin (r + 1), (-1 : K) ^ (p : ℕ) *
              γ p (contract K V r (ιMulti K r δ') θ) *
              pairingDual K V r (ιMulti K r (p.removeNth γ)) (koszulDifferential (β 0) r θ)) =
              pairingDual K V (r + 1) (ιMulti K (r + 1) ξ) θ := by
          rw [Finset.sum_eq_single 0]
          · have hrem0 : (0 : Fin (r + 1)).removeNth γ = (0 : Fin (r + 1)).removeNth β :=
              Fin.removeNth_update 0 (ξ (Fin.last r)) β
            rw [Fin.val_zero, pow_zero, one_mul, hrem0,
              pairingDual_removeNth_koszulDifferential_beta hβ 0 0]
            simp only [↓reduceIte, Fin.val_zero, pow_zero, mul_one]
            have hγ0 : γ 0 = ξ (Fin.last r) := Function.update_self 0 _ β
            rw [hγ0, apply_contract_ιMulti]
            simp [δ', Fin.snoc_init_self]
          · intro p _ hp0
            rw [pairingDual_ιMulti_koszulDifferential]
            have hp_succ : ∃ q : Fin r, p = q.succ := Fin.eq_succ_of_ne_zero hp0
            obtain ⟨q, rfl⟩ := hp_succ
            let j₁ : Fin (r + 1) := i₀.succ
            let η_sub : Fin (r + 1) → Module.Dual K V := Fin.cons (β 0) (q.succ.removeNth γ)
            have hη_zero : η_sub 0 = β 0 := Fin.cons_zero _ _
            have hη_succ (x : Fin r) : η_sub x.succ = q.succ.removeNth γ x := Fin.cons_succ _ _ x
            have hsucc0 : q.succ.succAbove i₀ = 0 :=
              Fin.succAbove_of_castSucc_lt q.succ i₀ (Fin.succ_pos q)
            have hfilt :
                (Finset.univ.filter fun j ↦ isW (η_sub j)) =
                  {j₁} := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              refine Fin.cases ?_ (fun x ↦ ?_) j
              · rw [hη_zero]
                exact ⟨fun h ↦ False.elim (hnotW_beta 0 h),
                  fun h ↦ False.elim ((Fin.succ_ne_zero i₀).symm h)⟩
              · rw [hη_succ, Fin.removeNth_apply]
                by_cases hxq : x = i₀
                · subst hxq
                  rw [hsucc0]
                  have hγ0 : γ 0 = ξ (Fin.last r) := Function.update_self 0 _ β
                  rw [hγ0]
                  exact ⟨fun _ ↦ rfl, fun _ ↦ hallW (Fin.last r)⟩
                · have hxne : x.succ ≠ j₁ := Fin.succ_inj.not.mpr hxq
                  have hne0 : q.succ.succAbove x ≠ 0 := by
                    rw [← hsucc0]
                    exact Fin.succAbove_right_injective.ne hxq
                  have hγx : γ (q.succ.succAbove x) = β (q.succ.succAbove x) :=
                    Function.update_of_ne hne0 _ β
                  rw [hγx]
                  exact ⟨fun h ↦ False.elim (hnotW_beta _ h), fun h ↦ False.elim (hxne h)⟩
            have hsub (j : Fin (r + 1)) :
                isW (η_sub j) ∨ η_sub j ∈ Set.range β := by
              refine Fin.cases (Or.inr ⟨0, hη_zero.symm⟩) (fun x ↦ ?_) j
              rw [hη_succ, Fin.removeNth_apply]
              by_cases hxq : x = i₀
              · subst hxq
                rw [hsucc0]
                have hγ0 : γ 0 = ξ (Fin.last r) := Function.update_self 0 _ β
                exact Or.inl (hγ0.symm ▸ hallW (Fin.last r))
              · have hne0 : q.succ.succAbove x ≠ 0 := by
                  rw [← hsucc0]
                  exact Fin.succAbove_right_injective.ne hxq
                have hγx : γ (q.succ.succAbove x) = β (q.succ.succAbove x) :=
                  Function.update_of_ne hne0 _ β
                exact Or.inr ⟨q.succ.succAbove x, hγx.symm⟩
            have hz := ih 1 (by omega) le_rfl (by omega) η_sub hsub
              (by rw [hfilt, Finset.card_singleton])
            dsimp only [η_sub] at hz
            simp [hz]
          · simp
        rw [hterm1, zero_add, hterm2] at heq
        exact heq

private theorem pairingDual_eq_zero_of_exists_ker {r : ℕ} (hr : 2 ≤ r) {θ : ⋀[K]^(r + 1) V}
    {β : Fin (r + 1) → Module.Dual K V}
    (hβ : pairingDual K V (r + 1) (ιMulti K (r + 1) β) θ = 1)
    (hW : ∀ (α : Module.Dual K V) (δ : Fin r → Module.Dual K V) (i : Fin r),
      wedge K V 1 r ((oneEquiv K V).symm (contract K V r (ιMulti K r δ) θ))
          (koszulDifferential α r θ) +
        wedge K V 1 r
          ((oneEquiv K V).symm (contract K V r (ιMulti K r (Function.update δ i α)) θ))
          (koszulDifferential (δ i) r θ) = 0)
    (ξ : Fin (r + 1) → Module.Dual K V) {j₀ : Fin (r + 1)}
    (hj₀ : ∀ k, ξ j₀ (weitzenbockVec θ β k) = 0) :
    pairingDual K V (r + 1) (ιMulti K (r + 1) ξ) θ = 0 := by
  classical
  let isW : Module.Dual K V → Prop := fun ω ↦ ∀ k, ω (weitzenbockVec θ β k) = 0
  let π : Module.Dual K V → Module.Dual K V :=
    fun η ↦ ∑ k : Fin (r + 1), η (weitzenbockVec θ β k) • β k
  have hsub_isW (η : Module.Dual K V) : isW (η - π η) := by
    intro k₀
    simp [π, apply_weitzenbockVec_beta hβ]
  suffices haux : ∀ (s : ℕ) (S : Finset (Fin (r + 1))), S.card = s →
      ∀ (η : Fin (r + 1) → Module.Dual K V),
        j₀ ∉ S → isW (η j₀) → (∀ j ∉ S, isW (η j) ∨ η j ∈ Set.range β) →
        pairingDual K V (r + 1) (ιMulti K (r + 1) η) θ = 0 by
    refine haux (Finset.univ.erase j₀).card (Finset.univ.erase j₀) rfl ξ
      (Finset.notMem_erase j₀ Finset.univ) hj₀ fun j hj ↦ ?_
    have hjj₀ : j = j₀ := by
      by_contra hne
      exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
    exact Or.inl (hjj₀ ▸ hj₀)
  intro s
  induction s with
  | zero =>
    intro S hScard η _ hηj₀ hηS
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
    subst hSempty
    have hall : ∀ j, isW (η j) ∨ η j ∈ Set.range β := fun j ↦ hηS j (Finset.notMem_empty j)
    exact pairingDual_eq_zero_of_all_ker_or_range hr hβ hW η hηj₀ hall
  | succ s ih =>
    intro S hScard η hj₀S hηj₀ hηS
    obtain ⟨p, hpS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hpj₀ : p ≠ j₀ := fun h ↦ hj₀S (h ▸ hpS)
    have hsplit : η = Function.update η p ((η p - π (η p)) + π (η p)) := by
      rw [sub_add_cancel, Function.update_eq_self]
    rw [hsplit, AlternatingMap.map_update_add, map_add, LinearMap.add_apply]
    have hz1 :
        pairingDual K V (r + 1) (ιMulti K (r + 1) (Function.update η p (η p - π (η p)))) θ = 0 := by
      refine ih (S.erase p) (by rw [Finset.card_erase_of_mem hpS]; omega) _
        (fun h ↦ hj₀S (Finset.mem_of_mem_erase h))
        (by simpa [Function.update_of_ne hpj₀.symm] using hηj₀) fun j hj ↦ ?_
      by_cases hjp : j = p
      · subst hjp
        exact Or.inl (by simpa using hsub_isW (η j))
      · have hjS : j ∉ S := fun hm ↦ hj (Finset.mem_erase.mpr ⟨hjp, hm⟩)
        simpa [Function.update_of_ne hjp] using hηS j hjS
    have hz2 :
        pairingDual K V (r + 1) (ιMulti K (r + 1) (Function.update η p (π (η p)))) θ = 0 := by
      dsimp only [π]
      rw [AlternatingMap.map_update_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [AlternatingMap.map_update_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
      have hzk : pairingDual K V (r + 1) (ιMulti K (r + 1) (Function.update η p (β k))) θ = 0 := by
        refine ih (S.erase p) (by rw [Finset.card_erase_of_mem hpS]; omega) _
          (fun h ↦ hj₀S (Finset.mem_of_mem_erase h))
          (by simpa [Function.update_of_ne hpj₀.symm] using hηj₀) fun j hj ↦ ?_
        by_cases hjp : j = p
        · subst hjp
          exact Or.inr ⟨k, by simp⟩
        · have hjS : j ∉ S := fun hm ↦ hj (Finset.mem_erase.mpr ⟨hjp, hm⟩)
          simpa [Function.update_of_ne hjp] using hηS j hjS
      rw [hzk, mul_zero]
    rw [hz1, hz2, add_zero]

/-- **Normalized Weitzenböck reconstruction formula.** Over a field, if `2 ≤ r` and
`θ ∈ ⋀[K]^(r + 1) V` satisfies `⟨β₀ ∧ ⋯ ∧ βᵣ, θ⟩ = 1` together with the Weitzenböck quadratic
exchange identity, then `θ` equals the pure wedge of the signed `(r)`-contractions
`(-1)^(k + r) • ι_{β₀ ∧ ⋯ ∧ β̂ₖ ∧ ⋯ ∧ βᵣ} θ`. -/
theorem eq_ιMulti_of_contract_wedge_koszulDifferential_add_eq_zero {r : ℕ} (hr : 2 ≤ r)
    {θ : ⋀[K]^(r + 1) V} {β : Fin (r + 1) → Module.Dual K V}
    (hβ : pairingDual K V (r + 1) (ιMulti K (r + 1) β) θ = 1)
    (hW : ∀ (α : Module.Dual K V) (δ : Fin r → Module.Dual K V) (i : Fin r),
      wedge K V 1 r ((oneEquiv K V).symm (contract K V r (ιMulti K r δ) θ))
          (koszulDifferential α r θ) +
        wedge K V 1 r
          ((oneEquiv K V).symm (contract K V r (ιMulti K r (Function.update δ i α)) θ))
          (koszulDifferential (δ i) r θ) = 0) :
    θ = ιMulti K (r + 1)
      (fun k ↦ (-1 : K) ^ ((k : ℕ) + r) • contract K V r (ιMulti K r (k.removeNth β)) θ) := by
  change θ = ιMulti K (r + 1) (weitzenbockVec θ β)
  set u := weitzenbockVec θ β
  let π : Module.Dual K V →ₗ[K] Module.Dual K V :=
    ∑ k : Fin (r + 1), (Module.Dual.eval K V (u k)).smulRight (β k)
  have hπ_apply (η : Module.Dual K V) : π η = ∑ k : Fin (r + 1), η (u k) • β k := by
    simp [π]
  have hπ_u (η : Module.Dual K V) (k : Fin (r + 1)) : (π η) (u k) = η (u k) := by
    simp [hπ_apply, u, apply_weitzenbockVec_beta hβ]
  have hproj (ξ : Fin (r + 1) → Module.Dual K V) :
      pairingDual K V (r + 1) (ιMulti K (r + 1) ξ) θ =
        pairingDual K V (r + 1) (ιMulti K (r + 1) (π ∘ ξ)) θ := by
    suffices hstep : ∀ n : ℕ, n ≤ r + 1 →
        pairingDual K V (r + 1)
            (ιMulti K (r + 1) (fun j : Fin (r + 1) ↦ if (j : ℕ) < n then π (ξ j) else ξ j)) θ =
          pairingDual K V (r + 1) (ιMulti K (r + 1) ξ) θ by
      have htop := hstep (r + 1) le_rfl
      have heq_fn :
          (fun j : Fin (r + 1) ↦ if (j : ℕ) < r + 1 then π (ξ j) else ξ j) = π ∘ ξ := by
        ext j
        simp [j.isLt]
      rw [heq_fn] at htop
      exact htop.symm
    intro n
    induction n with
    | zero =>
      intro _
      simp
    | succ n ih =>
      intro hn
      set g₀ : Fin (r + 1) → Module.Dual K V :=
        fun j ↦ if (j : ℕ) < n then π (ξ j) else ξ j
      set g₁ : Fin (r + 1) → Module.Dual K V :=
        fun j ↦ if (j : ℕ) < n + 1 then π (ξ j) else ξ j
      let jn : Fin (r + 1) := ⟨n, hn⟩
      have hg₁' : g₀ = Function.update g₁ jn (π (ξ jn) + (ξ jn - π (ξ jn))) := by
        ext j x
        by_cases hjn : j = jn
        · subst hjn
          simp [g₀, jn]
        · have hjval : (j : ℕ) ≠ n := fun h ↦ hjn (Fin.ext h)
          dsimp only [g₀, g₁]
          rw [Function.update_of_ne hjn]
          exact congrArg (fun f : Module.Dual K V ↦ f x)
            (if_congr (by omega : ((j : ℕ) < n) ↔ ((j : ℕ) < n + 1)) rfl rfl)
      have hupd_self : Function.update g₁ jn (π (ξ jn)) = g₁ := by
        ext j
        by_cases hjn : j = jn
        · subst hjn
          simp [g₁, jn]
        · simp [Function.update_of_ne hjn]
      have hdiff_zero :
          pairingDual K V (r + 1)
            (ιMulti K (r + 1) (Function.update g₁ jn (ξ jn - π (ξ jn)))) θ = 0 := by
        refine pairingDual_eq_zero_of_exists_ker hr hβ hW _ (j₀ := jn) fun k ↦ ?_
        simpa [u] using sub_eq_zero.mpr (hπ_u (ξ jn) k).symm
      have hstep_eq :
          pairingDual K V (r + 1) (ιMulti K (r + 1) g₀) θ =
            pairingDual K V (r + 1) (ιMulti K (r + 1) g₁) θ := by
        rw [hg₁', AlternatingMap.map_update_add, map_add, LinearMap.add_apply, hupd_self,
          hdiff_zero, add_zero]
      exact hstep_eq.symm.trans (ih (by omega))
  let F : (Module.Dual K V) [⋀^Fin (r + 1)]→ₗ[K] K :=
    ((pairingDual K V (r + 1)).flip θ).compAlternatingMap (ιMulti K (r + 1))
  have hFβ : F β = 1 := hβ
  have hpair_eq (ξ : Fin (r + 1) → Module.Dual K V) :
      pairingDual K V (r + 1) (ιMulti K (r + 1) ξ) θ =
        pairingDual K V (r + 1) (ιMulti K (r + 1) ξ) (ιMulti K (r + 1) u) := by
    classical
    rw [hproj ξ]
    change F (π ∘ ξ) = _
    have hexp : F (π ∘ ξ) =
        ∑ f : Fin (r + 1) → Fin (r + 1), (∏ j, ξ j (u (f j))) * F (β ∘ f) := by
      have hfn : (π ∘ ξ) = fun j ↦ ∑ k : Fin (r + 1), ξ j (u k) • β k := by
        ext j x
        simp [hπ_apply]
      rw [hfn]
      change F.toMultilinearMap (fun j ↦ ∑ k : Fin (r + 1), ξ j (u k) • β k) = _
      rw [MultilinearMap.map_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      simpa [Function.comp_def, smul_eq_mul] using
        F.toMultilinearMap.map_smul_univ (fun j ↦ ξ j (u (f j))) (fun j ↦ β (f j))
    have hsum_perm :
        (∑ e : Equiv.Perm (Fin (r + 1)), (∏ j, ξ j (u (e j))) * F (β ∘ e)) =
          ∑ f : Fin (r + 1) → Fin (r + 1), (∏ j, ξ j (u (f j))) * F (β ∘ f) := by
      let emb : Equiv.Perm (Fin (r + 1)) → Fin (r + 1) → Fin (r + 1) := fun e ↦ ⇑e
      rw [← Finset.sum_image (f := fun f ↦ (∏ j, ξ j (u (f j))) * F (β ∘ f)) (g := emb)
        (fun _ _ _ _ h ↦ DFunLike.coe_injective h)]
      refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf ↦ ?_
      have hnotinj : ¬ Function.Injective f := fun hinj ↦
        hf (Finset.mem_image.mpr
          ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), Finset.mem_univ _, rfl⟩)
      obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hnotinj
      have hz : F (β ∘ f) = 0 := F.map_eq_zero_of_eq (β ∘ f) (congrArg β hab) hne
      simp [hz]
    rw [hexp, ← hsum_perm, pairingDual_ιMulti_ιMulti, Matrix.det_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [F.map_perm β e, hFβ, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, mul_one]
    simp [Matrix.of_apply, mul_comm]
  let b := Module.finBasis K V
  apply (b.exteriorPower (r + 1)).repr.injective
  ext t
  rw [basis_repr_apply, basis_repr_apply, ιMultiDual, ιMulti_family]
  exact hpair_eq _

/-- **Weitzenböck–Gautheron sufficiency.** Over a field, if `2 ≤ r` and `θ ∈ ⋀[K]^(r + 1) V`
satisfies the Weitzenböck quadratic exchange identity, then `θ` is decomposable. -/
theorem mem_range_ιMulti_of_contract_wedge_koszulDifferential_add_eq_zero {r : ℕ} (hr : 2 ≤ r)
    {θ : ⋀[K]^(r + 1) V}
    (hW : ∀ (α : Module.Dual K V) (δ : Fin r → Module.Dual K V) (i : Fin r),
      wedge K V 1 r ((oneEquiv K V).symm (contract K V r (ιMulti K r δ) θ))
          (koszulDifferential α r θ) +
        wedge K V 1 r
          ((oneEquiv K V).symm (contract K V r (ιMulti K r (Function.update δ i α)) θ))
          (koszulDifferential (δ i) r θ) = 0) :
    θ ∈ Set.range (ιMulti K (r + 1)) := by
  classical
  let b := Module.finBasis K V
  by_cases h0 : ∃ t, (b.exteriorPower (r + 1)).repr θ t ≠ 0
  · obtain ⟨t, ht⟩ := h0
    set β₀ : Fin (r + 1) → Module.Dual K V :=
      b.coord ∘ Set.powersetCard.ofFinEmbEquiv.symm t
    set c : K := (b.exteriorPower (r + 1)).repr θ t
    have hc : pairingDual K V (r + 1) (ιMulti K (r + 1) β₀) θ = c := by
      rw [← ιMulti_family, ← ιMultiDual, ← basis_repr_apply]
    set β : Fin (r + 1) → Module.Dual K V := Function.update β₀ 0 (c⁻¹ • β₀ 0)
    have hβ : pairingDual K V (r + 1) (ιMulti K (r + 1) β) θ = 1 := by
      dsimp only [β]
      rw [AlternatingMap.map_update_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
        Function.update_eq_self, hc, inv_mul_cancel₀ ht]
    exact ⟨_, (eq_ιMulti_of_contract_wedge_koszulDifferential_add_eq_zero hr hβ hW).symm⟩
  · push Not at h0
    have hθ : θ = 0 := (b.exteriorPower (r + 1)).ext_elem (by simpa using h0)
    exact ⟨0, by rw [hθ, (ιMulti K (r + 1)).map_coord_zero 0 rfl]⟩

/-- **Weitzenböck–Gautheron decomposability equivalence.** For `2 ≤ r` and a finite-dimensional
vector space `V` over an arbitrary field `K`, an `(r + 1)`-vector `θ ∈ ⋀[K]^(r + 1) V` is
decomposable if and only if it satisfies the Weitzenböck quadratic exchange identity. -/
theorem mem_range_ιMulti_iff_contract_wedge_koszulDifferential_add_eq_zero {r : ℕ} (hr : 2 ≤ r)
    (θ : ⋀[K]^(r + 1) V) :
    θ ∈ Set.range (ιMulti K (r + 1)) ↔
      ∀ (α : Module.Dual K V) (δ : Fin r → Module.Dual K V) (i : Fin r),
        wedge K V 1 r ((oneEquiv K V).symm (contract K V r (ιMulti K r δ) θ))
            (koszulDifferential α r θ) +
          wedge K V 1 r
            ((oneEquiv K V).symm (contract K V r (ιMulti K r (Function.update δ i α)) θ))
            (koszulDifferential (δ i) r θ) = 0 :=
  ⟨contract_wedge_koszulDifferential_add_eq_zero_of_mem_range_ιMulti,
    mem_range_ιMulti_of_contract_wedge_koszulDifferential_add_eq_zero hr⟩

end WeitzenbockConverse

section TrivectorPlucker

private theorem oneEquiv_symm_contract_two {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [Module.IsReflexive R V] (α γ : Module.Dual R V) (θ : ⋀[R]^3 V) :
    (oneEquiv R V).symm (contract R V 2 (ιMulti R 2 ![α, γ]) θ) =
      koszulDifferential γ 1 (koszulDifferential α 2 θ) := by
  apply (oneEquiv R V).injective
  apply (Module.evalEquiv R V).injective
  ext ξ
  simp only [LinearEquiv.apply_symm_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
    apply_contract_ιMulti, apply_oneEquiv, pairingDual_ιMulti_koszulDifferential]
  have htuple :
      Fin.snoc ![α, γ] ξ =
        Fin.cons (α := fun _ ↦ Module.Dual R V) α
          (Fin.cons (α := fun _ ↦ Module.Dual R V) γ ![ξ]) := by
    ext j
    fin_cases j <;> rfl
  rw [htuple]

/-- **Trivector Plücker decomposability equivalence.** Over a finite-dimensional vector space `V`
over an arbitrary field `K`, a trivector `θ ∈ ⋀[K]^3 V` is decomposable if and only if
`(i_α θ) ∧ (i_β θ) = 0` in `⋀[K]^4 V` for all `α, β ∈ V*`. -/
theorem mem_range_ιMulti_three_iff_forall_wedge_koszulDifferential_eq_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (θ : ⋀[K]^3 V) :
    θ ∈ Set.range (ιMulti K 3) ↔
      ∀ α β : Module.Dual K V,
        wedge K V 2 2 (koszulDifferential α 2 θ) (koszulDifferential β 2 θ) = 0 := by
  refine ⟨fun ⟨v, hv⟩ α β ↦ ?_, fun h ↦ ?_⟩
  · subst hv
    rw [TauCeti.koszulDifferential_ιMulti, TauCeti.koszulDifferential_ιMulti, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, map_sum, LinearMap.sum_apply, smul_eq_zero]
    refine Or.inr (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [map_smul, LinearMap.smul_apply, wedge_ιMulti]
    have hnotinj : ¬ Function.Injective (Fin.append i.succAbove j.succAbove) := fun hinj ↦ by
      have hcard := Fintype.card_le_of_injective _ hinj
      simp at hcard
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hnotinj
    have heq_ab :
        Fin.append (i.removeNth v) (j.removeNth v) a =
          Fin.append (i.removeNth v) (j.removeNth v) b := by
      have hcomp :
          Fin.append (i.removeNth v) (j.removeNth v) =
            v ∘ Fin.append i.succAbove j.succAbove := by
        ext x
        fin_cases x <;> rfl
      rw [hcomp, Function.comp_apply, Function.comp_apply, hab]
    rw [(ιMulti K 4).map_eq_zero_of_eq _ heq_ab hne, smul_zero]
  · refine mem_range_ιMulti_of_contract_wedge_koszulDifferential_add_eq_zero (by omega : 2 ≤ 2) ?_
    have hexch (α β γ : Module.Dual K V) :
        wedge K V 1 2 ((oneEquiv K V).symm (contract K V 2 (ιMulti K 2 ![α, γ]) θ))
            (koszulDifferential β 2 θ) +
          wedge K V 1 2 ((oneEquiv K V).symm (contract K V 2 (ιMulti K 2 ![β, γ]) θ))
            (koszulDifferential α 2 θ) = 0 := by
      have hmul :
          (koszulDifferential α 2 θ : ExteriorAlgebra K V) *
            (koszulDifferential β 2 θ : ExteriorAlgebra K V) = 0 := by
        simpa [coe_wedge] using congrArg Subtype.val (h α β)
      have hc := congrArg (CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K V)) γ) hmul
      rw [map_zero, CliffordAlgebra.contractLeft_mul,
        TauCeti.ExteriorAlgebra.involute_of_mem_exteriorPower
          (koszulDifferential α 2 θ).property] at hc
      have hinv : ((-1 : K) ^ 2) = 1 := by norm_num
      rw [hinv, one_smul] at hc
      set w₁ := contract K V 2 (ιMulti K 2 ![α, γ]) θ
      set w₂ := contract K V 2 (ιMulti K 2 ![β, γ]) θ
      have hw₁ :
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K V)) γ
              (koszulDifferential α 2 θ : ExteriorAlgebra K V) =
            ExteriorAlgebra.ι K w₁ := by
        rw [← TauCeti.coe_koszulDifferential_apply, ← oneEquiv_symm_contract_two, coe_oneEquiv_symm]
      have hw₂ :
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm K V)) γ
              (koszulDifferential β 2 θ : ExteriorAlgebra K V) =
            ExteriorAlgebra.ι K w₂ := by
        rw [← TauCeti.coe_koszulDifferential_apply, ← oneEquiv_symm_contract_two, coe_oneEquiv_symm]
      have hcomm :
          (koszulDifferential α 2 θ : ExteriorAlgebra K V) * ExteriorAlgebra.ι K w₂ =
            ExteriorAlgebra.ι K w₂ * (koszulDifferential α 2 θ : ExteriorAlgebra K V) := by
        have hm :=
          ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul (koszulDifferential α 2 θ).property w₂
        rw [hinv, one_smul] at hm
        exact hm.symm
      rw [hw₁, hw₂, hcomm] at hc
      ext
      simpa [coe_wedge, coe_oneEquiv_symm, w₁, w₂] using hc
    intro α δ i
    set w₀ := contract K V 2 (ιMulti K 2 δ) θ
    fin_cases i
    · change wedge K V 1 2 ((oneEquiv K V).symm w₀) (koszulDifferential α 2 θ) +
        wedge K V 1 2 ((oneEquiv K V).symm (contract K V 2 (ιMulti K 2 (Function.update δ 0 α)) θ))
          (koszulDifferential (δ 0) 2 θ) = 0
      have hδ : δ = ![δ 0, δ 1] := by
        ext j
        fin_cases j <;> rfl
      have hupd : Function.update δ 0 α = ![α, δ 1] := by
        ext j
        fin_cases j <;> rfl
      have hw₀ : w₀ = contract K V 2 (ιMulti K 2 ![δ 0, δ 1]) θ := by
        dsimp only [w₀]
        rw [← hδ]
      rw [hw₀, hupd]
      exact hexch (δ 0) α (δ 1)
    · set w₂' := contract K V 2 (ιMulti K 2 (Function.update δ 1 α)) θ
      change wedge K V 1 2 ((oneEquiv K V).symm w₀) (koszulDifferential α 2 θ) +
        wedge K V 1 2 ((oneEquiv K V).symm w₂') (koszulDifferential (δ 1) 2 θ) = 0
      have hswap1 : δ = ![δ 1, δ 0] ∘ Equiv.swap (0 : Fin 2) 1 := by
        ext j
        fin_cases j <;> simp
      have hswap2 : Function.update δ 1 α = ![α, δ 0] ∘ Equiv.swap (0 : Fin 2) 1 := by
        ext j
        fin_cases j <;> simp
      have hs1 : ιMulti K 2 δ = -ιMulti K 2 ![δ 1, δ 0] := by
        conv_lhs => rw [hswap1]
        rw [AlternatingMap.map_perm, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
        simp
      have hs2 : ιMulti K 2 (Function.update δ 1 α) = -ιMulti K 2 ![α, δ 0] := by
        conv_lhs => rw [hswap2]
        rw [AlternatingMap.map_perm, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
        simp
      have hw₀ : w₀ = -contract K V 2 (ιMulti K 2 ![δ 1, δ 0]) θ := by
        dsimp only [w₀]
        rw [hs1, map_neg, LinearMap.neg_apply]
      have hw₂' : w₂' = -contract K V 2 (ιMulti K 2 ![α, δ 0]) θ := by
        dsimp only [w₂']
        rw [hs2, map_neg, LinearMap.neg_apply]
      rw [hw₀, hw₂', map_neg, map_neg, map_neg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
        ← neg_add, neg_eq_zero]
      exact hexch (δ 1) α (δ 0)

end TrivectorPlucker

section Nondecomposability

private theorem injective_append {m n : ℕ} {α : Type*} {f : Fin m → α} {g : Fin n → α}
    (hf : Function.Injective f) (hg : Function.Injective g) (hfg : ∀ i j, f i ≠ g j) :
    Function.Injective (Fin.append f g) := by
  intro x y
  refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) x <;>
    refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) y <;> intro hxy
  · rw [Fin.append_left, Fin.append_left] at hxy
    exact congrArg (Fin.castAdd n) (hf hxy)
  · rw [Fin.append_left, Fin.append_right] at hxy
    exact False.elim (hfg i₁ j₂ hxy)
  · rw [Fin.append_right, Fin.append_left] at hxy
    exact False.elim (hfg i₂ j₁ hxy.symm)
  · rw [Fin.append_right, Fin.append_right] at hxy
    exact congrArg (Fin.natAdd m) (hg hxy)

private theorem injective_cons {n : ℕ} {α : Type*} {a : α} {f : Fin n → α}
    (hf : Function.Injective f) (haf : ∀ i, a ≠ f i) :
    Function.Injective (Fin.cons a f) := by
  intro x y
  refine Fin.cases ?_ (fun i₁ ↦ ?_) x <;> refine Fin.cases ?_ (fun i₂ ↦ ?_) y <;> intro hxy
  · rfl
  · rw [Fin.cons_zero, Fin.cons_succ] at hxy
    exact False.elim (haf i₂ hxy)
  · rw [Fin.cons_succ, Fin.cons_zero] at hxy
    exact False.elim (haf i₁ hxy.symm)
  · rw [Fin.cons_succ, Fin.cons_succ] at hxy
    exact congrArg Fin.succ (hf hxy)

/-- Any bivector `θ ∈ ⋀[R]^2 V` whose exterior square `θ ∧ θ ∈ ⋀[R]^4 V` is nonzero is
non-decomposable. -/
theorem not_mem_range_ιMulti_two_of_wedge_self_ne_zero {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {θ : ⋀[R]^2 V} (h : wedge R V 2 2 θ θ ≠ 0) :
    θ ∉ Set.range (ιMulti R 2) := by
  rintro ⟨v, rfl⟩
  apply h
  rw [wedge_ιMulti]
  exact (ιMulti R 4).map_eq_zero_of_eq (Fin.append v v) (i := 0) (j := 2) rfl (by decide)

/-- Over a field of characteristic not two, for linearly independent `v₀, v₁, v₂, v₃`, the
three-term bivector `v₀ ∧ v₁ + v₀ ∧ v₃ + v₁ ∧ v₂` is non-decomposable. -/
theorem bivector_three_term_not_mem_range_ιMulti {K V : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup V] [Module K V] {v : Fin 4 → V} (hv : LinearIndependent K v) :
    ιMulti K 2 ![v 0, v 1] + ιMulti K 2 ![v 0, v 3] + ιMulti K 2 ![v 1, v 2] ∉
      Set.range (ιMulti K 2) := by
  refine not_mem_range_ιMulti_two_of_wedge_self_ne_zero ?_
  set a := ιMulti K 2 ![v 0, v 1]
  set b := ιMulti K 2 ![v 0, v 3]
  set c := ιMulti K 2 ![v 1, v 2]
  have haa : wedge K V 2 2 a a = 0 := by
    rw [wedge_ιMulti]
    exact (ιMulti K 4).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  have hab : wedge K V 2 2 a b = 0 := by
    rw [wedge_ιMulti]
    exact (ιMulti K 4).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  have hac : wedge K V 2 2 a c = 0 := by
    rw [wedge_ιMulti]
    exact (ιMulti K 4).map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  have hba : wedge K V 2 2 b a = 0 := by
    rw [wedge_ιMulti]
    exact (ιMulti K 4).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  have hbb : wedge K V 2 2 b b = 0 := by
    rw [wedge_ιMulti]
    exact (ιMulti K 4).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  have hca : wedge K V 2 2 c a = 0 := by
    rw [wedge_ιMulti]
    exact (ιMulti K 4).map_eq_zero_of_eq _ (i := 0) (j := 3) rfl (by decide)
  have hcc : wedge K V 2 2 c c = 0 := by
    rw [wedge_ιMulti]
    exact (ιMulti K 4).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  let σ₁ : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 1 2
  have hσ₁ : (![0, 3, 1, 2] : Fin 4 → Fin 4) = ⇑σ₁ := by decide
  have hbc : wedge K V 2 2 b c = ιMulti K 4 v := by
    rw [wedge_ιMulti]
    have hp : Fin.append ![v 0, v 3] ![v 1, v 2] = v ∘ σ₁ := by
      rw [← hσ₁]
      ext j
      fin_cases j <;> rfl
    have hs : Equiv.Perm.sign σ₁ = 1 := by decide
    rw [hp, AlternatingMap.map_perm, hs, one_smul]
  let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ₂ : (![1, 2, 0, 3] : Fin 4 → Fin 4) = ⇑σ₂ := by decide
  have hcb : wedge K V 2 2 c b = ιMulti K 4 v := by
    rw [wedge_ιMulti]
    have hp : Fin.append ![v 1, v 2] ![v 0, v 3] = v ∘ σ₂ := by
      rw [← hσ₂]
      ext j
      fin_cases j <;> rfl
    have hs : Equiv.Perm.sign σ₂ = 1 := by decide
    rw [hp, AlternatingMap.map_perm, hs, one_smul]
  have hsq : wedge K V 2 2 (a + b + c) (a + b + c) = (2 : K) • ιMulti K 4 v := by
    simp only [map_add, LinearMap.add_apply, haa, hab, hac, hba, hbb, hbc, hca, hcb, hcc,
      add_zero, zero_add]
    rw [← two_smul K (ιMulti K 4 v)]
  rw [hsq]
  exact smul_ne_zero (NeZero.ne (2 : K)) ((ιMulti_ne_zero_iff v).mpr hv)

/-- Over an arbitrary field `K`, for `k + 4` linearly independent vectors `v₀, …, v_{k+3} ∈ V`,
the sum `(v₀ ∧ ⋯ ∧ v_{k-1} ∧ vₖ ∧ v_{k+1}) + (v₀ ∧ ⋯ ∧ v_{k-1} ∧ v_{k+2} ∧ v_{k+3})` of two pure
`(k + 2)`-vectors sharing a common `k`-vector prefix is non-decomposable. -/
theorem common_prefix_two_plane_sum_not_mem_range_ιMulti {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {k : ℕ} {v : Fin (k + 4) → V} (hv : LinearIndependent K v) :
    ιMulti K (k + 2)
        (Fin.append (fun i : Fin k ↦ v (Fin.castAdd 4 i))
          ![v (Fin.natAdd k 0), v (Fin.natAdd k 1)]) +
      ιMulti K (k + 2)
        (Fin.append (fun i : Fin k ↦ v (Fin.castAdd 4 i))
          ![v (Fin.natAdd k 2), v (Fin.natAdd k 3)]) ∉
      Set.range (ιMulti K (k + 2)) := by
  classical
  rintro ⟨w, hw⟩
  choose g hg using fun i ↦ LinearMap.exists_extend ((Module.Basis.span hv).coord i)
  have hgv (i j : Fin (k + 4)) : g i (v j) = if i = j then 1 else 0 := by
    have hvj : v j = (Submodule.span K (Set.range v)).subtype (Module.Basis.span hv j) := by
      simp [Module.Basis.span_apply]
    rw [hvj, ← LinearMap.comp_apply, hg, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  let F : V →ₗ[K] Fin (k + 4) → K := LinearMap.pi g
  let b := Pi.basisFun K (Fin (k + 4))
  have hFv (j : Fin (k + 4)) : F (v j) = b j := by
    ext i
    simp [F, b, Pi.basisFun_apply, Pi.single_apply, hgv, eq_comm]
  let idx₁ : Fin (k + 2) → Fin (k + 4) :=
    Fin.append (Fin.castAdd 4) ![Fin.natAdd k 0, Fin.natAdd k 1]
  let idx₂₀ : Fin (k + 2) → Fin (k + 4) :=
    Fin.append (Fin.castAdd 4) ![Fin.natAdd k 2, Fin.natAdd k 3]
  set u₁ : Fin (k + 2) → Fin (k + 4) → K := b ∘ idx₁
  set u₂ : Fin (k + 2) → Fin (k + 4) → K := b ∘ idx₂₀
  have hθ' : ιMulti K (k + 2) u₁ + ιMulti K (k + 2) u₂ = ιMulti K (k + 2) (F ∘ w) := by
    have hmap := congrArg (exteriorPower.map (k + 2) F) hw.symm
    rw [map_add, map_apply_ιMulti, map_apply_ιMulti, map_apply_ιMulti] at hmap
    have h₁ :
        F ∘ Fin.append (fun i : Fin k ↦ v (Fin.castAdd 4 i))
            ![v (Fin.natAdd k 0), v (Fin.natAdd k 1)] = u₁ := by
      ext x y
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
      · simp [u₁, idx₁, hFv]
      · fin_cases j <;> simp [u₁, idx₁, hFv]
    have h₂ :
        F ∘ Fin.append (fun i : Fin k ↦ v (Fin.castAdd 4 i))
            ![v (Fin.natAdd k 2), v (Fin.natAdd k 3)] = u₂ := by
      ext x y
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x
      · simp [u₂, idx₂₀, hFv]
      · fin_cases j <;> simp [u₂, idx₂₀, hFv]
    rwa [h₁, h₂] at hmap
  have hpair01 : Function.Injective (![Fin.natAdd k 0, Fin.natAdd k 1] : Fin 2 → Fin (k + 4)) := by
    intro a c hac
    by_cases h : a = c
    · exact h
    · exfalso
      fin_cases a <;> fin_cases c
      · exact h rfl
      · have := congrArg Fin.val hac; simp at this
      · have := congrArg Fin.val hac; simp at this
      · exact h rfl
  have hidx₁_inj : Function.Injective idx₁ := by
    refine injective_append (Fin.castAdd_injective k 4) hpair01 fun i j hij ↦ ?_
    have := congrArg Fin.val hij
    fin_cases j <;> (simp at this; omega)
  let η : ⋀[K]^(k + 1) (Module.Dual K (Fin (k + 4) → K)) :=
    ιMulti K (k + 1) ((b.coord ∘ idx₁) ∘ (Fin.last (k + 1)).succAbove)
  have hduality (i j : Fin (k + 2)) :
      (b.coord ∘ idx₁) i (u₁ j) = if i = j then 1 else 0 := by
    dsimp only [u₁, Function.comp_apply]
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [hidx₁_inj.eq_iff]
  have hlast : Fin.last (k + 1) = Fin.natAdd k (1 : Fin 2) := by
    ext
    simp
  have hc₁ :
      contract K (Fin (k + 4) → K) (k + 1) η (ιMulti K (k + 2) u₁) = b (Fin.natAdd k 1) := by
    have hc := contract_ιMulti_comp_succAbove_ιMulti hduality (Fin.last (k + 1))
    have hpow : (-1 : K) ^ ((Fin.last (k + 1) : ℕ) + (k + 1)) = 1 := by
      rw [Fin.val_last, ← two_mul, pow_mul]
      norm_num
    have hu₁_last : u₁ (Fin.last (k + 1)) = b (Fin.natAdd k 1) := by
      rw [hlast]
      simp [u₁, idx₁]
    simpa [η, hpow, hu₁_last] using hc
  have hc₂ : contract K (Fin (k + 4) → K) (k + 1) η (ιMulti K (k + 2) u₂) = 0 := by
    have hcoord_zero (j : Fin (k + 2)) : b.coord (Fin.natAdd k 0) (u₂ j) = 0 := by
      dsimp only [u₂, Function.comp_apply]
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      have hne : idx₂₀ j ≠ Fin.natAdd k 0 := by
        refine Fin.addCases (fun i h ↦ ?_) (fun p h ↦ ?_) j
        · have := congrArg Fin.val h
          simp [idx₂₀] at this
          omega
        · fin_cases p <;>
            (have := congrArg Fin.val h
             simp [idx₂₀] at this)
      simp [hne.symm]
    rw [contract_ιMulti]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hpz : pairingDual K _ (k + 1) η (ιMulti K (k + 1) (u₂ ∘ j.succAbove)) = 0 := by
      dsimp only [η]
      rw [pairingDual_ιMulti_ιMulti]
      let col₀ : Fin (k + 1) := ⟨k, by omega⟩
      have hidx_col : idx₁ ((Fin.last (k + 1)).succAbove col₀) = Fin.natAdd k 0 := by
        have hc : (Fin.last (k + 1)).succAbove col₀ = Fin.natAdd k (0 : Fin 2) := by
          ext
          simp [col₀]
        rw [hc]
        simp [idx₁]
      refine Matrix.det_eq_zero_of_column_eq_zero col₀ fun i ↦ ?_
      dsimp only [Matrix.of_apply, Function.comp_apply]
      rw [hidx_col]
      exact hcoord_zero (j.succAbove i)
    simp [hpz]
  have hcw :
      contract K (Fin (k + 4) → K) (k + 1) η (ιMulti K (k + 2) (F ∘ w)) = b (Fin.natAdd k 1) := by
    rw [← hθ', map_add, hc₁, hc₂, add_zero]
  have hzero := ι_contract_mul_ιMulti_eq_zero η (F ∘ w)
  rw [hcw, ← ιMulti_apply_coe, ← hθ', Submodule.coe_add, mul_add] at hzero
  have hmul₁ :
      ExteriorAlgebra.ι K (b (Fin.natAdd k 1)) * (ιMulti K (k + 2) u₁ : ExteriorAlgebra K _) =
        0 := by
    have hu₁_last : u₁ (Fin.last (k + 1)) = b (Fin.natAdd k 1) := by
      rw [hlast]
      simp [u₁, idx₁]
    have hz := (ExteriorAlgebra.ιMulti K (k + 3)).map_eq_zero_of_eq
      (Fin.cons (b (Fin.natAdd k 1)) u₁) (i := 0) (j := (Fin.last (k + 1)).succ)
      (by simp [hu₁_last]) (Fin.succ_ne_zero _).symm
    rw [ExteriorAlgebra.ιMulti_succ_apply] at hz
    simpa [Matrix.vecTail, Fin.cons_zero] using hz
  rw [hmul₁, zero_add] at hzero
  have hmul₂ :
      ExteriorAlgebra.ι K (b (Fin.natAdd k 1)) * (ιMulti K (k + 2) u₂ : ExteriorAlgebra K _) =
        (ιMulti K (k + 3) (Fin.cons (b (Fin.natAdd k 1)) u₂) : ExteriorAlgebra K _) := by
    rw [ιMulti_apply_coe (R := K) (n := k + 2), ιMulti_apply_coe (R := K) (n := k + 3),
      ExteriorAlgebra.ιMulti_succ_apply]
    simp [Matrix.vecTail]
  rw [hmul₂, ZeroMemClass.coe_eq_zero] at hzero
  have hpair23 : Function.Injective (![Fin.natAdd k 2, Fin.natAdd k 3] : Fin 2 → Fin (k + 4)) := by
    intro a c hac
    by_cases h : a = c
    · exact h
    · exfalso
      fin_cases a <;> fin_cases c
      · exact h rfl
      · have := congrArg Fin.val hac; simp at this
      · have := congrArg Fin.val hac; simp at this
      · exact h rfl
  have hidx₂₀_inj : Function.Injective idx₂₀ := by
    refine injective_append (Fin.castAdd_injective k 4) hpair23 fun i j hij ↦ ?_
    have := congrArg Fin.val hij
    fin_cases j <;> (simp at this; omega)
  have hidx₂_inj : Function.Injective (Fin.cons (Fin.natAdd k 1) idx₂₀) := by
    refine injective_cons hidx₂₀_inj fun j ↦ ?_
    refine Fin.addCases (fun i hj ↦ ?_) (fun p hj ↦ ?_) j
    · have := congrArg Fin.val hj
      simp [idx₂₀] at this
      omega
    · fin_cases p <;>
        (have := congrArg Fin.val hj
         simp [idx₂₀] at this)
  have hcomp : Fin.cons (b (Fin.natAdd k 1)) u₂ = b ∘ Fin.cons (Fin.natAdd k 1) idx₂₀ := by
    ext x y
    refine Fin.cases ?_ (fun j ↦ ?_) x <;> simp [u₂]
  have hli : LinearIndependent K (Fin.cons (b (Fin.natAdd k 1)) u₂) := by
    rw [hcomp]
    exact b.linearIndependent.comp _ hidx₂_inj
  exact (ιMulti_ne_zero_iff _).mpr hli hzero

end Nondecomposability

end exteriorPower
