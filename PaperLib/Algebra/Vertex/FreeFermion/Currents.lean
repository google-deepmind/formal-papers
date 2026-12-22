module

public import PaperLib.Algebra.Vertex.FreeFermion.Fock
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Bosonic Current Operators, Heisenberg Relations, and Weight Homogeneity

Constructs the bosonic current operators $a_m = \sum_{k \in \mathbb{Z}} :\!\psi_k \psi^*_{k+m}\!:$
(`FreeFermion.currentOp`) on the fermionic Fock space `FreeFermion.FockSpace R` over any
commutative ring `R`, together with their dual counterparts `FreeFermion.dualCurrentOp` on
`FreeFermion.DualFockSpace R`, adjointness under the vacuum expectation value pairing, conformal
weight homogeneity, local nilpotency of positive modes, shifted-vacuum eigenvalue and annihilation
laws, and the bosonic Heisenberg and boson-fermion commutation relations. All declarations are
proved under standard Lean axioms.

## Main declarations

- `FreeFermion.fockEnd_ext`, `FreeFermion.fockCharge`,
  `FreeFermion.normalMode_zero_smul_fockBasis`, `FreeFermion.currentSupport`,
  `FreeFermion.normalMode_smul_fockBasis_eq_zero_of_notMem`,
  `FreeFermion.finite_support_normalMode_smul`: fermionic charge, normal-mode Fock action, and
  local finiteness of `(normalMode k m) • v` in `k : ℤ`.
- `FreeFermion.currentOp`, `FreeFermion.currentOp_fockBasis`,
  `FreeFermion.currentOp_fockBasis_eq_sum`, `FreeFermion.currentOp_apply_eq_sum`,
  `FreeFermion.currentOp_apply_eq_finsum`: bosonic current operators and their finite-superset sum
  and `finsum` characterizations.
- `FreeFermion.dualCurrentOp`, `FreeFermion.dualCurrentOp_omega`,
  `FreeFermion.vev_omega_currentOp`, `FreeFermion.vev_dualCurrentOp`: dual current operators and
  adjointness under `omega` and `vev`.
- `FreeFermion.fockWeight_mem_support_psiEnd`, `FreeFermion.fockWeight_mem_support_psiStarEnd`,
  `FreeFermion.fockWeight_mem_support_currentOp`, `FreeFermion.fockCharge_mem_support_currentOp`,
  `FreeFermion.currentOp_list_prod_eq_zero_of_forall_weight_lt`,
  `FreeFermion.currentOp_list_prod_eq_zero_of_weight_lt`,
  `FreeFermion.currentOp_pow_eq_zero_of_weight_lt`, `FreeFermion.exists_pow_currentOp_eq_zero`:
  conformal weight shift `-2m`, charge preservation, and pointwise nilpotency of positive modes.
- `FreeFermion.currentOp_zero_fockBasis`, `FreeFermion.currentOp_shiftedVacuum_of_pos`,
  `FreeFermion.currentOp_zero_shiftedVacuum`,
  `FreeFermion.dualCurrentOp_shiftedDualVacuum_of_neg`,
  `FreeFermion.dualCurrentOp_zero_shiftedDualVacuum`,
  `FreeFermion.vev_shiftedDualVacuum_currentOp_of_neg`: shifted-vacuum annihilation and charge
  eigenvalue laws.
- `FreeFermion.normalMode_mul_psi_sub`, `FreeFermion.normalMode_mul_psiStar_sub`,
  `FreeFermion.currentOp_comm_psiEnd`, `FreeFermion.currentOp_comm_psiStarEnd`,
  `FreeFermion.currentOp_comm_currentOp`, `FreeFermion.currentOp_comm_of_add_ne_zero`,
  `FreeFermion.dualCurrentOp_comm_dualCurrentOp`,
  `FreeFermion.dualCurrentOp_comm_of_add_ne_zero`: boson-fermion and Heisenberg commutation
  relations.

## References

* Shinsuke Iwao, *On flagged $K$-theoretic symmetric polynomials*, arXiv:2306.00304 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace FreeFermion

section LocalFinitenessAndCurrentOp

/-- Two `R`-linear endomorphisms of `FockSpace R` are equal if they agree on every basis vector
`fockBasis S`. -/
theorem fockEnd_ext {R : Type*} [Semiring R] {f g : Module.End R (FockSpace R)}
    (h : ∀ S : Finset ℤ, f (fockBasis S) = g (fockBasis S)) : f = g := by
  apply Finsupp.lhom_ext'
  intro S
  apply LinearMap.ext_ring
  simpa [fockBasis_def] using h S

/-- Every vector `v : FockSpace R` expands over `v.support` in the Fock basis. -/
private theorem sum_support_smul_fockBasis {R : Type*} [Semiring R] (v : FockSpace R) :
    ∑ S ∈ v.support, v S • fockBasis S = v := by
  have h : (v.sum fun S c ↦ c • fockBasis S) = v := by
    simp only [fockBasis_def, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finsupp.sum_single v
  exact h

/-- Fermionic charge of an excitation finset `S : Finset ℤ`, counting nonnegative excited modes
with charge `+1` and negative excited modes with charge `-1`. -/
def fockCharge (S : Finset ℤ) : ℤ :=
  (({k ∈ S | 0 ≤ k}).card : ℤ) - (({k ∈ S | k < 0}).card : ℤ)

/-- Definitional equality for `FreeFermion.fockCharge`. -/
theorem fockCharge_def (S : Finset ℤ) :
    fockCharge S = (({k ∈ S | 0 ≤ k}).card : ℤ) - (({k ∈ S | k < 0}).card : ℤ) := by
  rfl

/-- The empty excitation set has fermionic charge `0`. -/
@[simp]
theorem fockCharge_empty : fockCharge ∅ = 0 := by
  simp [fockCharge]

/-- Inserting a mode `k ∉ S` changes `fockCharge` by `+1` if `0 ≤ k` and `-1` if `k < 0`. -/
theorem fockCharge_insert_of_notMem {S : Finset ℤ} {k : ℤ} (hk : k ∉ S) :
    fockCharge (insert k S) = fockCharge S + if 0 ≤ k then 1 else -1 := by
  rw [fockCharge_def, fockCharge_def, Finset.filter_insert, Finset.filter_insert]
  by_cases hk0 : 0 ≤ k
  · have hlt : ¬(k < 0) := not_lt.mpr hk0
    have hnot : k ∉ {x ∈ S | 0 ≤ x} := fun h ↦ hk (Finset.mem_filter.mp h).1
    simp only [hk0, ↓reduceIte, hlt, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
    ring
  · have hlt : k < 0 := lt_of_not_ge hk0
    have hnot : k ∉ {x ∈ S | x < 0} := fun h ↦ hk (Finset.mem_filter.mp h).1
    simp only [hk0, ↓reduceIte, hlt, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
    ring

/-- Erasing a mode `k ∈ S` changes `fockCharge` by `-1` if `0 ≤ k` and `+1` if `k < 0`. -/
theorem fockCharge_erase_of_mem {S : Finset ℤ} {k : ℤ} (hk : k ∈ S) :
    fockCharge (S.erase k) = fockCharge S - if 0 ≤ k then 1 else -1 := by
  have hins := fockCharge_insert_of_notMem (S := S.erase k) (k := k) (Finset.notMem_erase k S)
  rw [Finset.insert_erase hk] at hins
  linarith

variable {R : Type*} [CommRing R]

private theorem createOp_annihilOp_fockBasis (k : ℤ) (S : Finset ℤ) :
    createOp (R := R) k (annihilOp k (fockBasis S)) =
      if k ∈ S then fockBasis S else 0 := by
  rw [annihilOp_fockBasis]
  split_ifs with hk
  · rw [map_smul, createOp_fockBasis]
    have hnot : k ∉ S.erase k := Finset.notMem_erase k S
    simp only [hnot, ↓reduceIte, Finset.insert_erase hk, smul_smul, Finset.koszulSign_erase_self,
      Finset.koszulSign_mul_self, one_smul]
  · simp

/-- Action of `normalMode k 0` on `fockBasis S` for `0 ≤ k`: projects onto subsets containing `k`.
-/
theorem normalMode_zero_smul_fockBasis_of_nonneg {k : ℤ} (hk : 0 ≤ k) (S : Finset ℤ) :
    normalMode (R := R) k 0 • fockBasis (R := R) S =
      if k ∈ S then fockBasis S else 0 := by
  have hk_not_lt : ¬(k < 0) := not_lt.mpr hk
  rw [normalMode_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hk_not_lt), add_zero, mul_smul,
    psiStar_smul_eq, psi_smul_eq, psiStarEnd_of_nonneg hk, psiEnd_of_nonneg hk,
    createOp_annihilOp_fockBasis]

/-- Action of `normalMode k 0` on `fockBasis S` for `k < 0`: negates subsets containing `k` and
annihilates subsets avoiding `k`. -/
theorem normalMode_zero_smul_fockBasis_of_neg {k : ℤ} (hk : k < 0) (S : Finset ℤ) :
    normalMode (R := R) k 0 • fockBasis (R := R) S =
      if k ∈ S then -fockBasis S else 0 := by
  rw [normalMode_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hk h), add_zero, neg_smul, mul_smul,
    psi_smul_eq, psiStar_smul_eq, psiEnd_of_neg hk, psiStarEnd_of_neg hk,
    createOp_annihilOp_fockBasis]
  split_ifs <;> simp

/-- Unified formula for the action of `normalMode k 0` on `fockBasis S`. -/
theorem normalMode_zero_smul_fockBasis (k : ℤ) (S : Finset ℤ) :
    normalMode (R := R) k 0 • fockBasis (R := R) S =
      if k ∈ S then (if 0 ≤ k then fockBasis S else -fockBasis S) else 0 := by
  by_cases hk : 0 ≤ k
  · simp [normalMode_zero_smul_fockBasis_of_nonneg hk, hk]
  · simp [normalMode_zero_smul_fockBasis_of_neg (lt_of_not_ge hk), hk]

/-- Canonical finite mode-index superset `S ∪ (S - m) ∪ [0, -m)` outside which
`normalMode k m • fockBasis S` vanishes. -/
def currentSupport (m : ℤ) (S : Finset ℤ) : Finset ℤ :=
  S ∪ S.image (· - m) ∪ Finset.Ico 0 (-m)

/-- Definitional equality for `FreeFermion.currentSupport`. -/
theorem currentSupport_def (m : ℤ) (S : Finset ℤ) :
    currentSupport m S = S ∪ S.image (· - m) ∪ Finset.Ico 0 (-m) := by
  rfl

/-- Membership characterization for `currentSupport m S`. -/
@[simp]
theorem mem_currentSupport_iff {m k : ℤ} {S : Finset ℤ} :
    k ∈ currentSupport m S ↔ k ∈ S ∨ k + m ∈ S ∨ (0 ≤ k ∧ k < -m) := by
  rw [currentSupport_def, Finset.mem_union, Finset.mem_union, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ((hk | ⟨x, hx, rfl⟩) | hk)
    · exact Or.inl hk
    · exact Or.inr (Or.inl (by simpa using hx))
    · exact Or.inr (Or.inr hk)
  · rintro (hk | hkm | hk)
    · exact Or.inl (Or.inl hk)
    · exact Or.inl (Or.inr ⟨k + m, hkm, by ring⟩)
    · exact Or.inr hk

/-- At `m = 0`, `currentSupport 0 S` reduces to `S`. -/
@[simp]
theorem currentSupport_zero (S : Finset ℤ) : currentSupport 0 S = S := by
  ext k
  simp

/-- For `0 ≤ m`, `currentSupport m ∅` is empty. -/
@[simp]
theorem currentSupport_empty_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    currentSupport m ∅ = ∅ := by
  ext k
  simp only [mem_currentSupport_iff, Finset.notMem_empty, false_or, iff_false, not_and]
  omega

/-- Local finiteness on basis vectors: `normalMode k m • fockBasis S = 0` whenever
`k ∉ currentSupport m S`. -/
theorem normalMode_smul_fockBasis_eq_zero_of_notMem {m k : ℤ} {S : Finset ℤ}
    (hk : k ∉ currentSupport m S) :
    normalMode (R := R) k m • fockBasis (R := R) S = 0 := by
  rw [mem_currentSupport_iff] at hk
  push Not at hk
  rcases hk with ⟨hkS, hkmS, hIco⟩
  by_cases hm : m = 0
  · subst hm
    simp [normalMode_zero_smul_fockBasis, hkS]
  · by_cases hk0 : k < 0
    · rw [normalMode_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h), neg_smul, mul_smul,
        psi_smul_eq, psiEnd_of_neg hk0, annihilOp_fockBasis,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkS), smul_zero, neg_zero]
    · have hk_nonneg : 0 ≤ k := le_of_not_gt hk0
      have hkm_nonneg : 0 ≤ k + m := by
        have hle := hIco hk_nonneg
        omega
      rw [normalMode_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), mul_smul, psiStar_smul_eq,
        psiStarEnd_of_nonneg hkm_nonneg, annihilOp_fockBasis,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkmS), smul_zero]

private theorem normalMode_smul_eq_zero_of_forall_support {m k : ℤ} {v : FockSpace R}
    (hv : ∀ S ∈ v.support, normalMode (R := R) k m • fockBasis (R := R) S = 0) :
    normalMode (R := R) k m • v = 0 := by
  rw [← sum_support_smul_fockBasis v, smul_fock_def, map_sum]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [LinearMap.map_smul, ← smul_fock_def, hv S hS, smul_zero]

/-- For every `m : ℤ` and `v : FockSpace R`, only finitely many `k : ℤ` satisfy
`normalMode k m • v ≠ 0`. -/
theorem finite_support_normalMode_smul (m : ℤ) (v : FockSpace R) :
    (Function.support fun k : ℤ ↦ normalMode (R := R) k m • v).Finite := by
  refine (v.support.biUnion (currentSupport m)).finite_toSet.subset fun k hk ↦ ?_
  rw [Function.mem_support] at hk
  rw [Finset.mem_coe, Finset.mem_biUnion]
  by_contra hnot
  push Not at hnot
  exact hk (normalMode_smul_eq_zero_of_forall_support fun S hS ↦
    normalMode_smul_fockBasis_eq_zero_of_notMem (hnot S hS))

/-- On each Fock basis state `fockBasis S`, `(normalMode k m) • fockBasis S` is nonzero for only
finitely many `k : ℤ`. -/
theorem finite_support_normalMode_smul_fockBasis (m : ℤ) (S : Finset ℤ) :
    (Function.support fun k : ℤ ↦ normalMode (R := R) k m • fockBasis (R := R) S).Finite :=
  finite_support_normalMode_smul m (fockBasis S)

/-- The bosonic current operator `a_m = ∑_{k ∈ ℤ} :ψ_k ψ*_{k + m}:` as an `R`-linear endomorphism
of `FockSpace R`. -/
def currentOp (m : ℤ) : Module.End R (FockSpace R) :=
  Finsupp.linearCombination R fun S : Finset ℤ ↦
    ∑ k ∈ currentSupport m S, normalMode (R := R) k m • fockBasis S

/-- Definitional equality for `FreeFermion.currentOp`. -/
theorem currentOp_def (m : ℤ) :
    currentOp (R := R) m =
      Finsupp.linearCombination R fun S : Finset ℤ ↦
        ∑ k ∈ currentSupport m S, normalMode (R := R) k m • fockBasis S := by
  rfl

/-- Evaluation of `currentOp m` on a Fock basis vector `fockBasis S`. -/
theorem currentOp_fockBasis (m : ℤ) (S : Finset ℤ) :
    currentOp (R := R) m (fockBasis S) =
      ∑ k ∈ currentSupport m S, normalMode (R := R) k m • fockBasis S := by
  simp [currentOp, fockBasis_def]

private theorem currentOp_fockBasis_eq_sum_of_vanish (m : ℤ) (S : Finset ℤ) (K : Finset ℤ)
    (hK : ∀ k ∉ K, normalMode (R := R) k m • fockBasis (R := R) S = 0) :
    currentOp (R := R) m (fockBasis S) =
      ∑ k ∈ K, normalMode (R := R) k m • fockBasis S := by
  rw [currentOp_fockBasis]
  have h1 : ∑ k ∈ currentSupport m S, normalMode (R := R) k m • fockBasis S =
      ∑ k ∈ currentSupport m S ∪ K, normalMode (R := R) k m • fockBasis S :=
    Finset.sum_subset Finset.subset_union_left fun k _ hk ↦
      normalMode_smul_fockBasis_eq_zero_of_notMem hk
  have h2 : ∑ k ∈ K, normalMode (R := R) k m • fockBasis S =
      ∑ k ∈ currentSupport m S ∪ K, normalMode (R := R) k m • fockBasis S :=
    Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ hK k hk
  exact h1.trans h2.symm

/-- On `fockBasis S`, `currentOp m` equals the finite sum over any superset `K` of
`currentSupport m S`. -/
theorem currentOp_fockBasis_eq_sum (m : ℤ) (S : Finset ℤ) {K : Finset ℤ}
    (hK : currentSupport m S ⊆ K) :
    currentOp (R := R) m (fockBasis S) =
      ∑ k ∈ K, normalMode (R := R) k m • fockBasis S :=
  currentOp_fockBasis_eq_sum_of_vanish m S K fun _ hk ↦
    normalMode_smul_fockBasis_eq_zero_of_notMem fun hmem ↦ hk (hK hmem)

/-- Finite-superset sum characterization of `currentOp m v`: for any finite set `K : Finset ℤ`
outside which `normalMode k m` annihilates every basis state in `v.support`, `currentOp m v` is the
sum over `k ∈ K` of `(normalMode k m) • v`. -/
theorem currentOp_apply_eq_sum (m : ℤ) (v : FockSpace R) (K : Finset ℤ)
    (hK : ∀ S ∈ v.support, ∀ k ∉ K, (normalMode (R := R) k m) • fockBasis (R := R) S = 0) :
    currentOp m v = ∑ k ∈ K, (normalMode (R := R) k m) • v := by
  conv_lhs => rw [← sum_support_smul_fockBasis v]
  rw [map_sum]
  have hterm : ∀ S ∈ v.support,
      currentOp (R := R) m (v S • fockBasis (R := R) S) =
        ∑ k ∈ K, normalMode (R := R) k m • (v S • fockBasis (R := R) S) := by
    intro S hS
    rw [map_smul, currentOp_fockBasis_eq_sum_of_vanish m S K (hK S hS), Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact smul_comm (v S) (normalMode (R := R) k m) (fockBasis S)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlin : ∑ x ∈ v.support, normalMode (R := R) k m • (v x • fockBasis x) =
      fockRep R (normalMode k m) (∑ x ∈ v.support, v x • fockBasis x) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← smul_fock_def]
  rw [hlin, sum_support_smul_fockBasis, ← smul_fock_def]

/-- Infinite-sum (`finsum`) characterization of `currentOp m`: for every `v : FockSpace R`,
`currentOp m v = ∑ᶠ k : ℤ, (normalMode k m) • v`. -/
theorem currentOp_apply_eq_finsum (m : ℤ) (v : FockSpace R) :
    currentOp m v = ∑ᶠ k : ℤ, (normalMode (R := R) k m) • v := by
  let K : Finset ℤ := v.support.biUnion (currentSupport m)
  have hK : ∀ S ∈ v.support, ∀ k ∉ K, normalMode (R := R) k m • fockBasis (R := R) S = 0 := by
    intro S hS k hk
    refine normalMode_smul_fockBasis_eq_zero_of_notMem fun hmem ↦ hk ?_
    exact Finset.mem_biUnion.mpr ⟨S, hS, hmem⟩
  rw [currentOp_apply_eq_sum m v K hK]
  symm
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  rw [Function.mem_support] at hk
  rw [Finset.mem_coe]
  by_contra hnot
  exact hk (normalMode_smul_eq_zero_of_forall_support fun S hS ↦ hK S hS k hnot)

end LocalFinitenessAndCurrentOp

section DualCurrentAndAdjointness

variable {R : Type*} [CommRing R]

private theorem omega_smul_eq_dualAct_dagger (A : FreeFermionAlgebra R) (u : FockSpace R) :
    omega R (A • u) = dualAct (omega R u) (dagger A) := by
  rw [dualAct_def, LinearEquiv.symm_apply_apply, dagger_dagger]

/-- Adjointness of `currentOp` with respect to `omega` and `vev`:
`⟨ω(a_m u), v⟩ = ⟨ω(u), a_{-m} v⟩`. -/
theorem vev_omega_currentOp (m : ℤ) (u v : FockSpace R) :
    vev (omega R (currentOp m u)) v = vev (omega R u) (currentOp (-m) v) := by
  let K₁ : Finset ℤ :=
    u.support.biUnion (currentSupport m) ∪
      (v.support.biUnion (currentSupport (-m))).image (· - m)
  let shiftEmb : ℤ ↪ ℤ := ⟨(· + m), add_left_injective m⟩
  let K₂ : Finset ℤ := K₁.map shiftEmb
  have hK₁ : ∀ S ∈ u.support, ∀ k ∉ K₁,
      normalMode (R := R) k m • fockBasis (R := R) S = 0 := by
    intro S hS k hk
    refine normalMode_smul_fockBasis_eq_zero_of_notMem fun hmem ↦ hk ?_
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨S, hS, hmem⟩)
  have hK₂ : ∀ T ∈ v.support, ∀ j ∉ K₂,
      normalMode (R := R) j (-m) • fockBasis (R := R) T = 0 := by
    intro T hT j hj
    refine normalMode_smul_fockBasis_eq_zero_of_notMem fun hmem ↦ hj ?_
    rw [Finset.mem_map]
    refine ⟨j - m, Finset.mem_union_right _ ?_, by simp [shiftEmb]⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_biUnion.mpr ⟨T, hT, hmem⟩, rfl⟩
  rw [currentOp_apply_eq_sum m u K₁ hK₁, currentOp_apply_eq_sum (-m) v K₂ hK₂,
    Finset.sum_map, map_sum, map_sum, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [omega_smul_eq_dualAct_dagger, vev_dualAct, dagger_normalMode]
  rfl

/-- The dual bosonic current operator on `DualFockSpace R`, defined via conjugation by `omega` so
that `dualCurrentOp m (omega R v) = omega R (currentOp (-m) v)`. -/
def dualCurrentOp (m : ℤ) : Module.End R (DualFockSpace R) :=
  (omega R).conj (currentOp (-m))

/-- Definitional equality for `FreeFermion.dualCurrentOp`. -/
theorem dualCurrentOp_def (m : ℤ) :
    dualCurrentOp (R := R) m = (omega R).conj (currentOp (-m)) := by
  rfl

/-- Pointwise formula for `dualCurrentOp m`. -/
theorem dualCurrentOp_apply (m : ℤ) (w : DualFockSpace R) :
    dualCurrentOp m w = omega R (currentOp (-m) ((omega R).symm w)) := by
  rfl

/-- Intertwining of `dualCurrentOp m` and `currentOp (-m)` under `omega`. -/
@[simp]
theorem dualCurrentOp_omega (m : ℤ) (v : FockSpace R) :
    dualCurrentOp m (omega R v) = omega R (currentOp (-m) v) := by
  simp [dualCurrentOp_def]

/-- Intertwining of `omega` and `currentOp m` in terms of `dualCurrentOp (-m)`. -/
theorem omega_currentOp (m : ℤ) (v : FockSpace R) :
    omega R (currentOp m v) = dualCurrentOp (-m) (omega R v) := by
  simp

/-- Underlying `toFock` vector of `dualCurrentOp m w`. -/
@[simp]
theorem toFock_dualCurrentOp (m : ℤ) (w : DualFockSpace R) :
    (dualCurrentOp m w).toFock = currentOp (-m) w.toFock := by
  rw [dualCurrentOp_apply, omega_apply, omega_symm_apply]

/-- Adjointness of `dualCurrentOp m` and `currentOp m` under the VEV pairing:
`⟨dualCurrentOp m w, v⟩ = ⟨w, currentOp m v⟩`. -/
@[simp]
theorem vev_dualCurrentOp (m : ℤ) (w : DualFockSpace R) (v : FockSpace R) :
    vev (dualCurrentOp m w) v = vev w (currentOp m v) := by
  obtain ⟨u, rfl⟩ := (omega R).surjective w
  rw [dualCurrentOp_omega, vev_omega_currentOp, neg_neg]

end DualCurrentAndAdjointness

section WeightHomogeneityAndVacua

variable {R : Type*} [CommRing R]

private theorem modeWeight_coe_nonneg {j : ℤ} (hj : 0 ≤ j) :
    (modeWeight j : ℤ) = 2 * j + 1 := by
  rw [modeWeight_nonneg_eq hj]; omega

private theorem modeWeight_coe_neg {j : ℤ} (hj : j < 0) :
    (modeWeight j : ℤ) = -2 * j - 1 := by
  rw [modeWeight_neg_eq hj]; omega

private theorem fockWeight_erase_coe_of_mem {S : Finset ℤ} {j : ℤ} (hj : j ∈ S) :
    (fockWeight (S.erase j) : ℤ) = (fockWeight S : ℤ) - (modeWeight j : ℤ) := by
  have hsum := Finset.add_sum_erase S modeWeight hj
  rw [← fockWeight_def, ← fockWeight_def] at hsum; omega

private theorem eq_of_mem_support_smul_fockBasis {c : R} {U T : Finset ℤ}
    (hT : T ∈ (c • fockBasis (R := R) U).support) : T = U := by
  by_contra hne
  refine (Finsupp.mem_support_iff.mp hT) ?_
  simp [fockBasis_apply, Ne.symm hne]

private theorem mem_support_createOp_fockBasis {j : ℤ} {S T : Finset ℤ}
    (hT : T ∈ (createOp (R := R) j (fockBasis S)).support) : j ∉ S ∧ T = insert j S := by
  rw [createOp_fockBasis] at hT
  by_cases hjS : j ∈ S
  · simp [hjS] at hT
  · simp only [hjS, ↓reduceIte] at hT
    exact ⟨hjS, eq_of_mem_support_smul_fockBasis hT⟩

private theorem mem_support_annihilOp_fockBasis {j : ℤ} {S T : Finset ℤ}
    (hT : T ∈ (annihilOp (R := R) j (fockBasis S)).support) : j ∈ S ∧ T = S.erase j := by
  rw [annihilOp_fockBasis] at hT
  by_cases hjS : j ∈ S
  · simp only [hjS, ↓reduceIte] at hT
    exact ⟨hjS, eq_of_mem_support_smul_fockBasis hT⟩
  · simp [hjS] at hT

private theorem mem_support_map_exists {f : Module.End R (FockSpace R)} {v : FockSpace R}
    {T : Finset ℤ} (hT : T ∈ (f v).support) :
    ∃ S ∈ v.support, T ∈ (f (fockBasis S)).support := by
  by_contra hnot
  push Not at hnot
  refine (Finsupp.mem_support_iff.mp hT) ?_
  rw [← sum_support_smul_fockBasis v, map_sum]
  have hval : (∑ S ∈ v.support, f (v S • fockBasis S)) T =
      ∑ S ∈ v.support, (f (v S • fockBasis S)) T := by simp
  rw [hval]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [LinearMap.map_smul, smul_apply,
    Finsupp.notMem_support_iff.mp (hnot S hS), smul_zero]

private theorem mem_support_sum_exists {K : Finset ℤ} {g : ℤ → FockSpace R} {T : Finset ℤ}
    (hT : T ∈ (∑ k ∈ K, g k).support) :
    ∃ k ∈ K, T ∈ (g k).support := by
  by_contra hnot
  push Not at hnot
  refine (Finsupp.mem_support_iff.mp hT) ?_
  have hval : (∑ k ∈ K, g k) T = ∑ k ∈ K, g k T := by simp
  rw [hval]
  exact Finset.sum_eq_zero fun k hk ↦ Finsupp.notMem_support_iff.mp (hnot k hk)

/-- Every basis state in the support of `psiEnd j (fockBasis S)` has conformal weight shifted by
`+(2 * j + 1)`. -/
theorem fockWeight_mem_support_psiEnd {j : ℤ} {S T : Finset ℤ}
    (hT : T ∈ (psiEnd (R := R) j (fockBasis S)).support) :
    (fockWeight T : ℤ) = (fockWeight S : ℤ) + (2 * j + 1) := by
  by_cases hj0 : 0 ≤ j
  · rw [psiEnd_of_nonneg hj0] at hT
    rcases mem_support_createOp_fockBasis hT with ⟨hjS, rfl⟩
    rw [fockWeight_insert_of_notMem hjS, Nat.cast_add, modeWeight_coe_nonneg hj0]
  · have hj_neg : j < 0 := lt_of_not_ge hj0
    rw [psiEnd_of_neg hj_neg] at hT
    rcases mem_support_annihilOp_fockBasis hT with ⟨hjS, rfl⟩
    rw [fockWeight_erase_coe_of_mem hjS, modeWeight_coe_neg hj_neg]; ring

/-- Every basis state in the support of `psiStarEnd j (fockBasis S)` has conformal weight shifted
by `-(2 * j + 1)`. -/
theorem fockWeight_mem_support_psiStarEnd {j : ℤ} {S T : Finset ℤ}
    (hT : T ∈ (psiStarEnd (R := R) j (fockBasis S)).support) :
    (fockWeight T : ℤ) = (fockWeight S : ℤ) - (2 * j + 1) := by
  by_cases hj0 : 0 ≤ j
  · rw [psiStarEnd_of_nonneg hj0] at hT
    rcases mem_support_annihilOp_fockBasis hT with ⟨hjS, rfl⟩
    rw [fockWeight_erase_coe_of_mem hjS, modeWeight_coe_nonneg hj0]
  · have hj_neg : j < 0 := lt_of_not_ge hj0
    rw [psiStarEnd_of_neg hj_neg] at hT
    rcases mem_support_createOp_fockBasis hT with ⟨hjS, rfl⟩
    rw [fockWeight_insert_of_notMem hjS, Nat.cast_add, modeWeight_coe_neg hj_neg]; ring

private theorem fockCharge_mem_support_psiEnd {j : ℤ} {S T : Finset ℤ}
    (hT : T ∈ (psiEnd (R := R) j (fockBasis S)).support) :
    fockCharge T = fockCharge S + 1 := by
  by_cases hj0 : 0 ≤ j
  · rw [psiEnd_of_nonneg hj0] at hT
    rcases mem_support_createOp_fockBasis hT with ⟨hjS, rfl⟩
    simp [fockCharge_insert_of_notMem hjS, hj0]
  · rw [psiEnd_of_neg (lt_of_not_ge hj0)] at hT
    rcases mem_support_annihilOp_fockBasis hT with ⟨hjS, rfl⟩
    simp [fockCharge_erase_of_mem hjS, hj0]

private theorem fockCharge_mem_support_psiStarEnd {j : ℤ} {S T : Finset ℤ}
    (hT : T ∈ (psiStarEnd (R := R) j (fockBasis S)).support) :
    fockCharge T = fockCharge S - 1 := by
  by_cases hj0 : 0 ≤ j
  · rw [psiStarEnd_of_nonneg hj0] at hT
    rcases mem_support_annihilOp_fockBasis hT with ⟨hjS, rfl⟩
    simp [fockCharge_erase_of_mem hjS, hj0]
  · rw [psiStarEnd_of_neg (lt_of_not_ge hj0)] at hT
    rcases mem_support_createOp_fockBasis hT with ⟨hjS, rfl⟩
    rw [fockCharge_insert_of_notMem hjS, ite_eq_right_iff.mpr (fun h ↦ absurd h hj0)]; ring

private theorem eq_of_mem_support_normalMode_zero_fockBasis {k : ℤ} {S T : Finset ℤ}
    (hkT : T ∈ (normalMode (R := R) k 0 • fockBasis (R := R) S).support) : T = S := by
  rw [normalMode_zero_smul_fockBasis] at hkT
  by_cases hkS : k ∈ S
  · by_cases hk0 : 0 ≤ k
    · simp only [hkS, hk0, ↓reduceIte] at hkT
      rw [← one_smul R (fockBasis S)] at hkT
      exact eq_of_mem_support_smul_fockBasis hkT
    · simp only [hkS, hk0, ↓reduceIte] at hkT
      rw [← neg_one_smul R (fockBasis S)] at hkT
      exact eq_of_mem_support_smul_fockBasis hkT
  · simp [hkS] at hkT

/-- Weight homogeneity of `currentOp m`: every basis state `T` in the support of
`currentOp m (fockBasis S)` satisfies `(fockWeight T : ℤ) = (fockWeight S : ℤ) - 2 * m`. -/
theorem fockWeight_mem_support_currentOp {m : ℤ} {S T : Finset ℤ}
    (hT : T ∈ (currentOp (R := R) m (fockBasis S)).support) :
    (fockWeight T : ℤ) = (fockWeight S : ℤ) - 2 * m := by
  rw [currentOp_fockBasis] at hT
  obtain ⟨k, _, hkT⟩ := mem_support_sum_exists hT
  by_cases hm : m = 0
  · subst hm
    rcases eq_of_mem_support_normalMode_zero_fockBasis hkT with rfl
    ring
  · rw [normalMode_eq_sub_delta, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hm), sub_zero,
      mul_smul, psiStar_smul_eq, psi_smul_eq] at hkT
    obtain ⟨U, hU, hTU⟩ := mem_support_map_exists hkT
    have h1 := fockWeight_mem_support_psiStarEnd hU
    have h2 := fockWeight_mem_support_psiEnd hTU
    linarith

/-- Charge preservation of `currentOp m`: every basis state `T` in the support of
`currentOp m (fockBasis S)` has the same fermionic charge as `S`. -/
theorem fockCharge_mem_support_currentOp {m : ℤ} {S T : Finset ℤ}
    (hT : T ∈ (currentOp (R := R) m (fockBasis S)).support) :
    fockCharge T = fockCharge S := by
  rw [currentOp_fockBasis] at hT
  obtain ⟨k, _, hkT⟩ := mem_support_sum_exists hT
  by_cases hm : m = 0
  · subst hm
    exact congrArg fockCharge (eq_of_mem_support_normalMode_zero_fockBasis hkT)
  · rw [normalMode_eq_sub_delta, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hm), sub_zero,
      mul_smul, psiStar_smul_eq, psi_smul_eq] at hkT
    obtain ⟨U, hU, hTU⟩ := mem_support_map_exists hkT
    have h1 := fockCharge_mem_support_psiStarEnd hU
    have h2 := fockCharge_mem_support_psiEnd hTU
    linarith

/-- Every basis state in the support of `currentOp m v` arises from some `S ∈ v.support` by
shifting conformal weight by `-2 * m`. -/
theorem fockWeight_mem_support_currentOp_apply {m : ℤ} {v : FockSpace R} {T : Finset ℤ}
    (hT : T ∈ (currentOp (R := R) m v).support) :
    ∃ S ∈ v.support, (fockWeight T : ℤ) = (fockWeight S : ℤ) - 2 * m := by
  obtain ⟨S, hS, hTS⟩ := mem_support_map_exists hT
  exact ⟨S, hS, fockWeight_mem_support_currentOp hTS⟩

/-- Every basis state in the support of `(l.map currentOp).prod v` arises from some `S ∈ v.support`
by subtracting `(l.map (2 * ·)).sum` from `fockWeight S`. -/
theorem fockWeight_mem_support_currentOp_list_prod :
    ∀ {l : List ℤ} {v : FockSpace R} {T : Finset ℤ},
      T ∈ ((l.map (currentOp (R := R))).prod v).support →
      ∃ S ∈ v.support, (fockWeight T : ℤ) = (fockWeight S : ℤ) - (l.map (2 * ·)).sum
  | [], v, T, hT => by
    simp only [List.map_nil, List.prod_nil, one_apply_eq_self, List.sum_nil, sub_zero] at hT ⊢
    exact ⟨T, hT, rfl⟩
  | m :: ms, v, T, hT => by
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.sum_cons] at hT ⊢
    obtain ⟨U, hU, hTU⟩ := fockWeight_mem_support_currentOp_apply hT
    obtain ⟨S, hS, hUS⟩ := fockWeight_mem_support_currentOp_list_prod hU
    exact ⟨S, hS, by linarith⟩

/-- Any list product of current operators whose total weight drop `(l.map (2 * ·)).sum` strictly
exceeds the weight of every basis state in `v.support` annihilates `v`. -/
theorem currentOp_list_prod_eq_zero_of_forall_weight_lt {l : List ℤ} {v : FockSpace R}
    (hv : ∀ S ∈ v.support, (fockWeight S : ℤ) < (l.map (2 * ·)).sum) :
    (l.map (currentOp (R := R))).prod v = 0 := by
  by_contra hne
  obtain ⟨T, hT⟩ := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨S, hS, hwt⟩ := fockWeight_mem_support_currentOp_list_prod hT
  have hlt := hv S hS
  have hnonneg : (0 : ℤ) ≤ (fockWeight T : ℤ) := Int.natCast_nonneg _
  linarith

/-- Any list product of current operators whose total weight drop `(l.map (2 * ·)).sum` strictly
exceeds `v.support.sup fockWeight` annihilates `v`. -/
theorem currentOp_list_prod_eq_zero_of_weight_lt {l : List ℤ} {v : FockSpace R}
    (hv : ((v.support.sup fockWeight : ℕ) : ℤ) < (l.map (2 * ·)).sum) :
    (l.map (currentOp (R := R))).prod v = 0 := by
  refine currentOp_list_prod_eq_zero_of_forall_weight_lt fun S hS ↦ ?_
  have hle : (fockWeight S : ℤ) ≤ ((v.support.sup fockWeight : ℕ) : ℤ) :=
    Int.ofNat_le.mpr (Finset.le_sup hS)
  exact lt_of_le_of_lt hle hv

/-- Pointwise local nilpotency bound for positive current modes: for `0 < m`, `(currentOp m ^ k) v`
vanishes whenever `v.support.sup fockWeight < 2 * m.toNat * k`. -/
theorem currentOp_pow_eq_zero_of_weight_lt {m : ℤ} (hm : 0 < m) {k : ℕ} {v : FockSpace R}
    (hv : v.support.sup fockWeight < 2 * m.toNat * k) :
    (currentOp (R := R) m ^ k) v = 0 := by
  have hprod : ((List.replicate k m).map (currentOp (R := R))).prod = currentOp (R := R) m ^ k := by
    rw [List.map_replicate, List.prod_replicate]
  rw [← hprod]
  apply currentOp_list_prod_eq_zero_of_weight_lt
  rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
  have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (le_of_lt hm)
  have hv_int : ((v.support.sup fockWeight : ℕ) : ℤ) < ((2 * m.toNat * k : ℕ) : ℤ) :=
    Int.ofNat_lt.mpr hv
  push_cast at hv_int
  rw [hm_nat] at hv_int
  linarith

/-- Every positive current mode `currentOp m` (`0 < m`) is pointwise nilpotent on `FockSpace R`. -/
theorem exists_pow_currentOp_eq_zero {m : ℤ} (hm : 0 < m) (v : FockSpace R) :
    ∃ k : ℕ, (currentOp (R := R) m ^ k) v = 0 := by
  refine ⟨v.support.sup fockWeight + 1, currentOp_pow_eq_zero_of_weight_lt hm ?_⟩
  have hm1 : 1 ≤ m.toNat := by omega
  nlinarith

/-- Powers of `dualCurrentOp m` intertwine with powers of `currentOp (-m)` under `omega`. -/
@[simp]
theorem dualCurrentOp_pow_omega (m : ℤ) (k : ℕ) (v : FockSpace R) :
    (dualCurrentOp m ^ k) (omega R v) = omega R ((currentOp (-m) ^ k) v) := by
  induction k with
  | zero => simp [one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, dualCurrentOp_omega, ← mul_apply_eq_comp, ← pow_succ']

/-- Pointwise local nilpotency bound for negative dual current modes: for `m < 0`,
`(dualCurrentOp m ^ k) w = 0` whenever `w.toFock.support.sup fockWeight < 2 * (-m).toNat * k`. -/
theorem dualCurrentOp_pow_eq_zero_of_weight_lt {m : ℤ} (hm : m < 0) {k : ℕ}
    {w : DualFockSpace R} (hw : w.toFock.support.sup fockWeight < 2 * (-m).toNat * k) :
    (dualCurrentOp (R := R) m ^ k) w = 0 := by
  obtain ⟨u, rfl⟩ := (omega R).surjective w
  rw [omega_apply] at hw
  rw [dualCurrentOp_pow_omega, currentOp_pow_eq_zero_of_weight_lt (neg_pos.mpr hm) hw, map_zero]

/-- Every negative dual current mode `dualCurrentOp m` (`m < 0`) is pointwise nilpotent on
`DualFockSpace R`. -/
theorem exists_pow_dualCurrentOp_eq_zero {m : ℤ} (hm : m < 0) (w : DualFockSpace R) :
    ∃ k : ℕ, (dualCurrentOp (R := R) m ^ k) w = 0 := by
  refine ⟨w.toFock.support.sup fockWeight + 1, dualCurrentOp_pow_eq_zero_of_weight_lt hm ?_⟩
  have hm1 : 1 ≤ (-m).toNat := by omega
  nlinarith

/-- The zero-mode current `currentOp 0` acts diagonally on `fockBasis S` with eigenvalue
`fockCharge S`. -/
@[simp]
theorem currentOp_zero_fockBasis (S : Finset ℤ) :
    currentOp (R := R) 0 (fockBasis S) = (fockCharge S : R) • fockBasis S := by
  rw [currentOp_fockBasis, currentSupport_zero]
  have hcongr : ∀ k ∈ S,
      normalMode (R := R) k 0 • fockBasis (R := R) S =
        (if 0 ≤ k then (1 : R) else -1) • fockBasis S := by
    intro k hk
    rw [normalMode_zero_smul_fockBasis, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_smul]
  congr 1
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun k : ℤ ↦ 0 ≤ k)
    (fun k : ℤ ↦ if 0 ≤ k then (1 : R) else -1)).symm
  rw [hsplit]
  have hpos :
      (∑ k ∈ S with 0 ≤ k, if 0 ≤ k then (1 : R) else -1) = (({k ∈ S | 0 ≤ k}).card : R) := by
    have h1 : ∀ k ∈ ({k ∈ S | 0 ≤ k} : Finset ℤ), (if 0 ≤ k then (1 : R) else -1) = 1 :=
      fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hk).2 h
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one]
  have hneg :
      (∑ k ∈ S with ¬0 ≤ k, if 0 ≤ k then (1 : R) else -1) = -(({k ∈ S | k < 0}).card : R) := by
    have hfilt : ({k ∈ S | ¬0 ≤ k} : Finset ℤ) = {k ∈ S | k < 0} := by
      ext k; simp
    rw [hfilt]
    have h1 : ∀ k ∈ ({k ∈ S | k < 0} : Finset ℤ), (if 0 ≤ k then (1 : R) else -1) = -1 := by
      intro k hk
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Finset.mem_filter.mp hk).2)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [hpos, hneg, fockCharge_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_add_neg]

private theorem fockCharge_Ico_zero_nonneg {r : ℤ} (hr : 0 ≤ r) :
    fockCharge (Finset.Ico 0 r) = r := by
  rw [fockCharge_def]
  have h1 : {k ∈ Finset.Ico 0 r | 0 ≤ k} = Finset.Ico 0 r :=
    Finset.filter_true_of_mem fun k hk ↦ (Finset.mem_Ico.mp hk).1
  have h2 : {k ∈ Finset.Ico 0 r | k < 0} = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k hk; exact not_lt.mpr (Finset.mem_Ico.mp hk).1
  rw [h1, h2, Int.card_Ico, Finset.card_empty]
  omega

private theorem fockCharge_Ico_neg_zero {r : ℤ} (hr : r < 0) :
    fockCharge (Finset.Ico r 0) = r := by
  rw [fockCharge_def]
  have h1 : {k ∈ Finset.Ico r 0 | 0 ≤ k} = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k hk; exact not_le.mpr (Finset.mem_Ico.mp hk).2
  have h2 : {k ∈ Finset.Ico r 0 | k < 0} = Finset.Ico r 0 :=
    Finset.filter_true_of_mem fun k hk ↦ (Finset.mem_Ico.mp hk).2
  rw [h1, h2, Finset.card_empty, Int.card_Ico]
  omega

/-- Every positive normal-ordered mode `normalMode k m` (`0 < m`) annihilates every shifted vacuum
`shiftedVacuum r`. -/
theorem normalMode_smul_shiftedVacuum_of_pos {m : ℤ} (hm : 0 < m) (k r : ℤ) :
    normalMode (R := R) k m • shiftedVacuum (R := R) r = 0 := by
  have hm0 : m ≠ 0 := ne_of_gt hm
  rw [normalMode_eq_sub_delta, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hm0), sub_zero]
  by_cases hkr : r ≤ k + m
  · rw [mul_smul, psiStar_smul_shiftedVacuum_of_ge hkr, smul_zero]
  · have hlt : k < r := by omega
    have hne : k ≠ k + m := by omega
    rw [psi_mul_psiStar_of_ne hne, neg_smul, mul_smul, psi_smul_shiftedVacuum_of_lt hlt,
      smul_zero, neg_zero]

/-- Positive current modes `currentOp m` (`0 < m`) annihilate all shifted vacua `shiftedVacuum r`.
-/
theorem currentOp_shiftedVacuum_of_pos {m : ℤ} (hm : 0 < m) (r : ℤ) :
    currentOp (R := R) m (shiftedVacuum r) = 0 := by
  rw [currentOp_apply_eq_finsum]
  simp [normalMode_smul_shiftedVacuum_of_pos hm]

/-- The zero-mode current `currentOp 0` acts on `shiftedVacuum r` with eigenvalue `(r : R)`. -/
@[simp]
theorem currentOp_zero_shiftedVacuum (r : ℤ) :
    currentOp (R := R) 0 (shiftedVacuum r) = (r : R) • shiftedVacuum r := by
  by_cases hr : 0 ≤ r
  · rw [shiftedVacuum_eq_fockBasis_nonneg hr, LinearMap.map_smul, currentOp_zero_fockBasis,
      fockCharge_Ico_zero_nonneg hr, smul_comm]
  · have hr' : r < 0 := lt_of_not_ge hr
    rw [shiftedVacuum_eq_fockBasis_neg hr', currentOp_zero_fockBasis, fockCharge_Ico_neg_zero hr']

/-- Positive current modes `currentOp m` (`0 < m`) annihilate the unshifted vacuum `vacuum R`. -/
theorem currentOp_vacuum_of_pos {m : ℤ} (hm : 0 < m) :
    currentOp (R := R) m (vacuum R) = 0 := by
  simpa using currentOp_shiftedVacuum_of_pos (R := R) hm 0

/-- The zero-mode current `currentOp 0` annihilates the unshifted vacuum `vacuum R`. -/
@[simp]
theorem currentOp_zero_vacuum :
    currentOp (R := R) 0 (vacuum R) = 0 := by
  simpa using currentOp_zero_shiftedVacuum (R := R) 0

/-- All nonnegative current modes `currentOp m` (`0 ≤ m`) annihilate the unshifted vacuum
`vacuum R`. -/
theorem currentOp_vacuum_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    currentOp (R := R) m (vacuum R) = 0 := by
  rcases eq_or_lt_of_le hm with rfl | hpos
  · exact currentOp_zero_vacuum
  · exact currentOp_vacuum_of_pos hpos

/-- Negative dual current modes `dualCurrentOp m` (`m < 0`) annihilate all shifted dual vacua
`shiftedDualVacuum R r`. -/
theorem dualCurrentOp_shiftedDualVacuum_of_neg {m : ℤ} (hm : m < 0) (r : ℤ) :
    dualCurrentOp (R := R) m (shiftedDualVacuum R r) = 0 := by
  rw [shiftedDualVacuum_def, dualCurrentOp_omega,
    currentOp_shiftedVacuum_of_pos (neg_pos.mpr hm), map_zero]

/-- The zero-mode dual current `dualCurrentOp 0` acts on `shiftedDualVacuum R r` with eigenvalue
`(r : R)`. -/
@[simp]
theorem dualCurrentOp_zero_shiftedDualVacuum (r : ℤ) :
    dualCurrentOp (R := R) 0 (shiftedDualVacuum R r) = (r : R) • shiftedDualVacuum R r := by
  rw [shiftedDualVacuum_def, dualCurrentOp_omega, neg_zero, currentOp_zero_shiftedVacuum,
    LinearEquiv.map_smul]

/-- Negative dual current modes annihilate the unshifted dual vacuum `dualVacuum R`. -/
theorem dualCurrentOp_dualVacuum_of_neg {m : ℤ} (hm : m < 0) :
    dualCurrentOp (R := R) m (dualVacuum R) = 0 := by
  simpa using dualCurrentOp_shiftedDualVacuum_of_neg (R := R) hm 0

/-- The zero-mode dual current annihilates the unshifted dual vacuum `dualVacuum R`. -/
@[simp]
theorem dualCurrentOp_zero_dualVacuum :
    dualCurrentOp (R := R) 0 (dualVacuum R) = 0 := by
  simpa using dualCurrentOp_zero_shiftedDualVacuum (R := R) 0

/-- Expectation value against `shiftedDualVacuum R r` vanishes on the image of `currentOp m`
whenever `m < 0`. -/
theorem vev_shiftedDualVacuum_currentOp_of_neg {m : ℤ} (hm : m < 0) (r : ℤ) (v : FockSpace R) :
    vev (shiftedDualVacuum R r) (currentOp m v) = 0 := by
  rw [← vev_dualCurrentOp, dualCurrentOp_shiftedDualVacuum_of_neg hm, map_zero,
    LinearMap.zero_apply]

end WeightHomogeneityAndVacua

section CommutationRelations

variable {R : Type*} [CommRing R]

/-- Exact algebraic commutator `[normalMode k m, ψ_n] = δ_{k, n - m} ψ_{n - m}` in
`FreeFermionAlgebra R`. -/
theorem normalMode_mul_psi_sub (k m n : ℤ) :
    normalMode (R := R) k m * psi n - psi n * normalMode k m =
      if k = n - m then psi (n - m) else 0 := by
  rw [normalMode_eq_sub_delta]
  have hscalar :
      (psi (R := R) k * psiStar (k + m) - if k < 0 ∧ m = 0 then 1 else 0) * psi n -
          psi n * (psi k * psiStar (k + m) - if k < 0 ∧ m = 0 then 1 else 0) =
        psi k * (psiStar (k + m) * psi n) - (psi n * psi k) * psiStar (k + m) := by
    by_cases h : k < 0 ∧ m = 0
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
      simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
      abel
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
      simp only [sub_zero, mul_assoc]
  rw [hscalar]
  have hcar : psiStar (R := R) (k + m) * psi n =
      (if k + m = n then 1 else 0) - psi n * psiStar (k + m) :=
    eq_sub_of_add_eq (psiStar_mul_psi_add (k + m) n)
  rw [hcar, mul_sub, psi_mul_psi_eq_neg n k, neg_mul, sub_neg_eq_add, mul_assoc]
  have hcancel :
      psi (R := R) k * (if k + m = n then 1 else 0) - psi k * (psi n * psiStar (k + m)) +
          psi k * (psi n * psiStar (k + m)) =
        psi k * (if k + m = n then 1 else 0) := by
    abel
  rw [hcancel]
  by_cases hkm : k + m = n
  · have hk : k = n - m := by omega
    simp [hk]
  · have hk : k ≠ n - m := by omega
    simp [hkm, hk]

/-- Exact algebraic commutator `[normalMode k m, ψ*_n] = -δ_{k, n} ψ*_{n + m}` in
`FreeFermionAlgebra R`. -/
theorem normalMode_mul_psiStar_sub (k m n : ℤ) :
    normalMode (R := R) k m * psiStar n - psiStar n * normalMode k m =
      if k = n then -psiStar (n + m) else 0 := by
  rw [normalMode_eq_sub_delta]
  have hscalar :
      (psi (R := R) k * psiStar (k + m) - if k < 0 ∧ m = 0 then 1 else 0) * psiStar n -
          psiStar n * (psi k * psiStar (k + m) - if k < 0 ∧ m = 0 then 1 else 0) =
        psi k * (psiStar (k + m) * psiStar n) - (psiStar n * psi k) * psiStar (k + m) := by
    by_cases h : k < 0 ∧ m = 0
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
      simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]
      abel
    · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
      simp only [sub_zero, mul_assoc]
  rw [hscalar]
  have hcar : psiStar (R := R) n * psi k =
      (if n = k then 1 else 0) - psi k * psiStar n :=
    eq_sub_of_add_eq (psiStar_mul_psi_add n k)
  rw [psiStar_mul_psiStar_eq_neg (k + m) n, mul_neg, hcar, sub_mul, mul_assoc]
  have hcancel :
      -(psi (R := R) k * (psiStar n * psiStar (k + m))) -
          ((if n = k then 1 else 0) * psiStar (k + m) -
            psi k * (psiStar n * psiStar (k + m))) =
        -((if n = k then 1 else 0) * psiStar (k + m)) := by
    abel
  rw [hcancel]
  by_cases hkn : k = n
  · subst hkn; simp
  · simp [hkn, Ne.symm hkn]

/-- Boson-fermion commutation relation `[a_m, ψ_n] = ψ_{n - m}` on `FockSpace R`. -/
theorem currentOp_comm_psiEnd (m n : ℤ) :
    currentOp (R := R) m * psiEnd n - psiEnd n * currentOp m = psiEnd (n - m) := by
  apply fockEnd_ext
  intro S
  let K : Finset ℤ :=
    currentSupport m S ∪ (psiEnd (R := R) n (fockBasis S)).support.biUnion (currentSupport m) ∪
      {n - m}
  have hKS : currentSupport m S ⊆ K :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hKpsi : ∀ T ∈ (psiEnd (R := R) n (fockBasis (R := R) S)).support, ∀ k ∉ K,
      normalMode (R := R) k m • fockBasis (R := R) T = 0 := by
    intro T hT k hk
    refine normalMode_smul_fockBasis_eq_zero_of_notMem fun hmem ↦ hk ?_
    exact Finset.subset_union_left (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨T, hT, hmem⟩))
  have hmem : n - m ∈ K := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  simp only [LinearMap.sub_apply, mul_apply_eq_comp]
  rw [currentOp_apply_eq_sum m _ K hKpsi, currentOp_fockBasis_eq_sum m S hKS, map_sum,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ K,
      normalMode (R := R) k m • psiEnd (R := R) n (fockBasis S) -
          psiEnd (R := R) n (normalMode (R := R) k m • fockBasis S) =
        if k = n - m then psiEnd (R := R) (n - m) (fockBasis S) else 0 := by
    intro k _
    have hsub :
        normalMode (R := R) k m • psiEnd (R := R) n (fockBasis S) -
            psiEnd (R := R) n (normalMode (R := R) k m • fockBasis S) =
          (normalMode (R := R) k m * psi n - psi n * normalMode k m) • fockBasis (R := R) S := by
      rw [sub_smul, mul_smul, mul_smul, psi_smul_eq, psi_smul_eq]
    rw [hsub, normalMode_mul_psi_sub]
    split_ifs with hk
    · rw [psi_smul_eq]
    · simp
  rw [Finset.sum_congr rfl hterm]
  simp [hmem]

/-- Boson-fermion commutation relation `[a_m, ψ*_n] = -ψ*_{n + m}` on `FockSpace R`. -/
theorem currentOp_comm_psiStarEnd (m n : ℤ) :
    currentOp (R := R) m * psiStarEnd n - psiStarEnd n * currentOp m =
      -psiStarEnd (R := R) (n + m) := by
  apply fockEnd_ext
  intro S
  let K : Finset ℤ :=
    currentSupport m S ∪
      (psiStarEnd (R := R) n (fockBasis S)).support.biUnion (currentSupport m) ∪ {n}
  have hKS : currentSupport m S ⊆ K :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hKpsi : ∀ T ∈ (psiStarEnd (R := R) n (fockBasis (R := R) S)).support, ∀ k ∉ K,
      normalMode (R := R) k m • fockBasis (R := R) T = 0 := by
    intro T hT k hk
    refine normalMode_smul_fockBasis_eq_zero_of_notMem fun hmem ↦ hk ?_
    exact Finset.subset_union_left (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨T, hT, hmem⟩))
  have hmem : n ∈ K := Finset.mem_union_right _ (Finset.mem_singleton_self _)
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp]
  rw [currentOp_apply_eq_sum m _ K hKpsi, currentOp_fockBasis_eq_sum m S hKS, map_sum,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ K,
      normalMode (R := R) k m • psiStarEnd (R := R) n (fockBasis S) -
          psiStarEnd (R := R) n (normalMode (R := R) k m • fockBasis S) =
        if k = n then -psiStarEnd (R := R) (n + m) (fockBasis S) else 0 := by
    intro k _
    have hsub :
        normalMode (R := R) k m • psiStarEnd (R := R) n (fockBasis S) -
            psiStarEnd (R := R) n (normalMode (R := R) k m • fockBasis S) =
          (normalMode (R := R) k m * psiStar n - psiStar n * normalMode k m) •
            fockBasis (R := R) S := by
      rw [sub_smul, mul_smul, mul_smul, psiStar_smul_eq, psiStar_smul_eq]
    rw [hsub, normalMode_mul_psiStar_sub]
    split_ifs with hk
    · rw [neg_smul, psiStar_smul_eq]
    · simp
  rw [Finset.sum_congr rfl hterm]
  simp [hmem]

private theorem jacobi_comm {E : Type*} [Ring E] (A B X : E) :
    (A * B - B * A) * X - X * (A * B - B * A) =
      (A * (B * X - X * B) - (B * X - X * B) * A) -
        (B * (A * X - X * A) - (A * X - X * A) * B) := by
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

private theorem comm_neg_right (A X : Module.End R (FockSpace R)) :
    A * (-X) - (-X) * A = -(A * X - X * A) := by
  apply LinearMap.ext
  intro v
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp, map_neg]
  abel

private theorem comm_currentOp_comm_fockRep (m n : ℤ) (A : FreeFermionAlgebra R) :
    (currentOp (R := R) m * currentOp n - currentOp n * currentOp m) * fockRep R A =
      fockRep R A * (currentOp m * currentOp n - currentOp n * currentOp m) := by
  induction A using induction_CAR with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul]
  | psi k =>
    rw [fockRep_psi]
    apply sub_eq_zero.mp
    rw [jacobi_comm (currentOp (R := R) m) (currentOp n) (psiEnd k),
      currentOp_comm_psiEnd n k, currentOp_comm_psiEnd m k,
      currentOp_comm_psiEnd m (k - n), currentOp_comm_psiEnd n (k - m)]
    have hidx : k - n - m = k - m - n := by ring
    rw [hidx, sub_self]
  | psiStar k =>
    rw [fockRep_psiStar]
    apply sub_eq_zero.mp
    rw [jacobi_comm (currentOp (R := R) m) (currentOp n) (psiStarEnd k),
      currentOp_comm_psiStarEnd n k, currentOp_comm_psiStarEnd m k,
      comm_neg_right, comm_neg_right,
      currentOp_comm_psiStarEnd m (k + n), currentOp_comm_psiStarEnd n (k + m)]
    have hidx : k + n + m = k + m + n := by ring
    rw [hidx]
    abel
  | mul a b iha ihb =>
    rw [map_mul, ← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]
  | add a b iha ihb =>
    rw [map_add, mul_add, add_mul, iha, ihb]

private theorem eq_smul_vacuum_of_annihilOp_eq_zero {w : FockSpace R}
    (hann : ∀ k : ℤ, annihilOp k w = 0) :
    w = (w ∅) • vacuum R := by
  have hvanish : ∀ S : Finset ℤ, S ≠ ∅ → w S = 0 := by
    intro S hS
    by_cases hmem : S ∈ w.support
    · obtain ⟨k, hk⟩ := Finset.ne_empty_iff_nonempty.mp hS
      have hzero : annihilOp k w (S.erase k) = 0 := by
        rw [hann k]; rfl
      rw [← sum_support_smul_fockBasis w, map_sum] at hzero
      have hsum_apply :
          (∑ T ∈ w.support, annihilOp (R := R) k (w T • fockBasis (R := R) T)) (S.erase k) =
            ∑ T ∈ w.support, (annihilOp (R := R) k (w T • fockBasis (R := R) T)) (S.erase k) := by
        simp
      rw [hsum_apply] at hzero
      have hterm : ∀ T ∈ w.support,
          (annihilOp (R := R) k (w T • fockBasis (R := R) T)) (S.erase k) =
            if T = S then w S * (S.koszulSign k : R) else 0 := by
        intro T _
        rw [(annihilOp k).map_smul, annihilOp_fockBasis, smul_apply, smul_eq_mul]
        by_cases hkT : k ∈ T
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkT h), smul_apply, fockBasis_apply,
            smul_eq_mul]
          by_cases hTS : T = S
          · subst hTS; simp
          · have hne : T.erase k ≠ S.erase k := by
              intro heq
              apply hTS
              rw [← Finset.insert_erase hkT, heq, Finset.insert_erase hk]
            simp [hTS, hne]
        · simp [hkT, show T ≠ S from fun h ↦ hkT (h ▸ hk)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' w.support S,
        ite_eq_left_iff.mpr (fun h ↦ absurd hmem h)] at hzero
      calc
        w S = w S * 1 := (mul_one _).symm
        _ = w S * ((S.koszulSign k : R) * (S.koszulSign k : R)) := by
              rw [Finset.koszulSign_mul_self]
        _ = (w S * (S.koszulSign k : R)) * (S.koszulSign k : R) := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hzero, zero_mul]
    · exact Finsupp.notMem_support_iff.mp hmem
  ext S
  by_cases hS : S = ∅
  · subst hS
    simp [vacuum_def]
  · rw [hvanish S hS, smul_apply, vacuum_eq_fockBasis, fockBasis_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hS), smul_zero]

private theorem end_eq_smul_one_of_comm_fockRep (C : Module.End R (FockSpace R))
    (hcomm : ∀ A : FreeFermionAlgebra R, C * fockRep R A = fockRep R A * C) :
    C = ((C (vacuum R)) ∅) • 1 := by
  let c : R := (C (vacuum R)) ∅
  change C = c • 1
  have hann : ∀ k : ℤ, annihilOp k (C (vacuum R)) = 0 := by
    intro k
    by_cases hk : 0 ≤ k
    · have h1 := LinearMap.congr_fun (hcomm (psiStar k)) (vacuum R)
      simp only [mul_apply_eq_comp, fockRep_psiStar] at h1
      rw [← psiStarEnd_of_nonneg hk, ← h1, ← psiStar_smul_eq, psiStar_smul_vacuum_of_nonneg hk,
        map_zero]
    · have hk' : k < 0 := lt_of_not_ge hk
      have h1 := LinearMap.congr_fun (hcomm (psi k)) (vacuum R)
      simp only [mul_apply_eq_comp, fockRep_psi] at h1
      rw [← psiEnd_of_neg hk', ← h1, ← psi_smul_eq, psi_smul_vacuum_of_neg hk', map_zero]
  have hvac : C (vacuum R) = c • vacuum R :=
    eq_smul_vacuum_of_annihilOp_eq_zero hann
  apply LinearMap.ext
  intro v
  obtain ⟨A, rfl⟩ := exists_smul_vacuum_eq v
  have hCA := LinearMap.congr_fun (hcomm A) (vacuum R)
  simp only [mul_apply_eq_comp, ← smul_fock_def] at hCA
  rw [hCA, hvac, smul_comm A c (vacuum R), LinearMap.smul_apply, one_apply_eq_self]

private theorem currentOp_mul_currentOp_neg_vacuum_of_pos {m : ℤ} (hm : 0 < m) :
    currentOp (R := R) m (currentOp (-m) (vacuum R)) = (m : R) • vacuum R := by
  have hsupp : currentSupport (-m) ∅ = Finset.Ico 0 m := by
    ext k
    simp
  rw [vacuum_eq_fockBasis, currentOp_fockBasis (-m) ∅, ← vacuum_eq_fockBasis, hsupp, map_sum]
  have hterm : ∀ k ∈ Finset.Ico 0 m,
      currentOp (R := R) m (normalMode (R := R) k (-m) • vacuum R) = vacuum R := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk0, hkm⟩
    have hkm_neg : k - m < 0 := by omega
    have hsub : k + -m = k - m := by ring
    have hk_not_lt : ¬(k < 0) := not_lt.mpr hk0
    rw [normalMode_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hk_not_lt), hsub, mul_smul,
      psi_smul_eq, psiStar_smul_eq]
    have hcomm1 := LinearMap.congr_fun (currentOp_comm_psiEnd (R := R) m k)
      (psiStarEnd (k - m) (vacuum R))
    simp only [LinearMap.sub_apply, mul_apply_eq_comp] at hcomm1
    have heq1 : currentOp (R := R) m (psiEnd k (psiStarEnd (k - m) (vacuum R))) =
        psiEnd (k - m) (psiStarEnd (k - m) (vacuum R)) +
          psiEnd k (currentOp m (psiStarEnd (k - m) (vacuum R))) :=
      eq_add_of_sub_eq hcomm1
    have hcomm2 := LinearMap.congr_fun (currentOp_comm_psiStarEnd (R := R) m (k - m)) (vacuum R)
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, mul_apply_eq_comp] at hcomm2
    have heq2 : currentOp (R := R) m (psiStarEnd (k - m) (vacuum R)) =
        -psiStarEnd (k - m + m) (vacuum R) + psiStarEnd (k - m) (currentOp m (vacuum R)) :=
      eq_add_of_sub_eq hcomm2
    have hk_add : k - m + m = k := by ring
    rw [hk_add, currentOp_vacuum_of_pos hm, map_zero, add_zero, ← psiStar_smul_eq k,
      psiStar_smul_vacuum_of_nonneg hk0, neg_zero] at heq2
    rw [heq1, heq2, map_zero, add_zero, ← psiStar_smul_eq, ← psi_smul_eq, ← mul_smul]
    have hcar : psi (R := R) (k - m) * psiStar (k - m) = 1 - psiStar (k - m) * psi (k - m) := by
      have h := psi_mul_psiStar_add (R := R) (k - m) (k - m)
      simp only [↓reduceIte] at h
      exact eq_sub_of_add_eq h
    rw [hcar, sub_smul, one_smul, mul_smul, psi_smul_vacuum_of_neg hkm_neg, smul_zero, sub_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Int.card_Ico, sub_zero,
    ← Nat.cast_smul_eq_nsmul R, ← Int.cast_natCast, Int.toNat_of_nonneg (le_of_lt hm)]

/-- Bosonic Heisenberg commutation relation on `FockSpace R`:
`[a_m, a_n] = m δ_{m + n, 0} · 1`. -/
theorem currentOp_comm_currentOp (m n : ℤ) :
    currentOp (R := R) m * currentOp n - currentOp n * currentOp m =
      (if m + n = 0 then (m : R) else 0) • 1 := by
  let C : Module.End R (FockSpace R) :=
    currentOp (R := R) m * currentOp n - currentOp n * currentOp m
  have hC : C = ((C (vacuum R)) ∅) • 1 :=
    end_eq_smul_one_of_comm_fockRep C (comm_currentOp_comm_fockRep m n)
  change C = _
  by_cases hmn : m + n = 0
  · have hn : n = -m := by omega
    subst hn
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmn h)]
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · rw [hC]
      congr 1
      have hpos : 0 < -m := neg_pos.mpr hm_neg
      have hval : C (vacuum R) = (m : R) • vacuum R := by
        simp only [C, LinearMap.sub_apply, mul_apply_eq_comp,
          currentOp_vacuum_of_pos hpos, map_zero, zero_sub]
        have hmul := currentOp_mul_currentOp_neg_vacuum_of_pos (R := R) hpos
        rw [neg_neg] at hmul
        rw [hmul, Int.cast_neg, neg_smul, neg_neg]
      rw [hval, smul_apply, vacuum_def, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · dsimp only [C]
      rw [neg_zero, Int.cast_zero, zero_smul]
      abel
    · rw [hC]
      congr 1
      have hval : C (vacuum R) = (m : R) • vacuum R := by
        simp only [C, LinearMap.sub_apply, mul_apply_eq_comp,
          currentOp_vacuum_of_pos hm_pos, map_zero, sub_zero]
        exact currentOp_mul_currentOp_neg_vacuum_of_pos hm_pos
      rw [hval, smul_apply, vacuum_def, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmn), hC]
    congr 1
    by_contra hne
    have hmem : (∅ : Finset ℤ) ∈ (C (vacuum R)).support := Finsupp.mem_support_iff.mpr hne
    have hsub := Finsupp.support_sub hmem
    rw [Finset.mem_union] at hsub
    rcases hsub with h1 | h2
    · simp only [mul_apply_eq_comp, vacuum_eq_fockBasis] at h1
      obtain ⟨U, hU, h0U⟩ := fockWeight_mem_support_currentOp_apply h1
      have hU0 := fockWeight_mem_support_currentOp hU
      rw [fockWeight_empty] at h0U hU0
      omega
    · simp only [mul_apply_eq_comp, vacuum_eq_fockBasis] at h2
      obtain ⟨U, hU, h0U⟩ := fockWeight_mem_support_currentOp_apply h2
      have hU0 := fockWeight_mem_support_currentOp hU
      rw [fockWeight_empty] at h0U hU0
      omega

/-- Current operators `currentOp m` and `currentOp n` commute whenever `m + n ≠ 0` (in particular
whenever `m, n > 0` or `m, n < 0`). -/
theorem currentOp_comm_of_add_ne_zero {m n : ℤ} (h : m + n ≠ 0) :
    currentOp (R := R) m * currentOp n = currentOp n * currentOp m := by
  apply sub_eq_zero.mp
  rw [currentOp_comm_currentOp, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), zero_smul]

/-- Positive-mode current operators pairwise commute. -/
theorem currentOp_comm_of_pos {m n : ℤ} (hm : 0 < m) (hn : 0 < n) :
    currentOp (R := R) m * currentOp n = currentOp n * currentOp m :=
  currentOp_comm_of_add_ne_zero (by omega)

/-- Negative-mode current operators pairwise commute. -/
theorem currentOp_comm_of_neg {m n : ℤ} (hm : m < 0) (hn : n < 0) :
    currentOp (R := R) m * currentOp n = currentOp n * currentOp m :=
  currentOp_comm_of_add_ne_zero (by omega)

/-- Bosonic Heisenberg commutation relation for dual current operators on `DualFockSpace R`:
`[dualCurrentOp m, dualCurrentOp n] = -m δ_{m + n, 0} · 1`. -/
theorem dualCurrentOp_comm_dualCurrentOp (m n : ℤ) :
    dualCurrentOp (R := R) m * dualCurrentOp n - dualCurrentOp n * dualCurrentOp m =
      (if m + n = 0 then (-m : R) else 0) • 1 := by
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := (omega R).surjective w
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    one_apply_eq_self, dualCurrentOp_omega, ← map_sub]
  have hcomm := LinearMap.congr_fun (currentOp_comm_currentOp (R := R) (-m) (-n)) v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    one_apply_eq_self] at hcomm
  rw [hcomm, LinearEquiv.map_smul]
  congr 1
  by_cases h : m + n = 0
  · have hneg : -m + -n = 0 := by omega
    simp [h, hneg]
  · have hneg : -m + -n ≠ 0 := by omega
    simp [h, hneg]

/-- Dual current operators `dualCurrentOp m` and `dualCurrentOp n` commute whenever `m + n ≠ 0`. -/
theorem dualCurrentOp_comm_of_add_ne_zero {m n : ℤ} (h : m + n ≠ 0) :
    dualCurrentOp (R := R) m * dualCurrentOp n = dualCurrentOp n * dualCurrentOp m := by
  apply sub_eq_zero.mp
  rw [dualCurrentOp_comm_dualCurrentOp, ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), zero_smul]

end CommutationRelations

end FreeFermion
