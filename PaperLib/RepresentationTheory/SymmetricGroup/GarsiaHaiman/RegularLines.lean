/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

/- Source paper attribution (adapted work):
Stephen Griffeth, The n! theorem via quaternionic rotation of Cherednik algebras,
https://arxiv.org/abs/2611.27113v2 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted to the real regular representation and the bigraded character calculation.
-/

public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.MomentMap
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Dual
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.SwapCut
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.RepresentationTheory.Symmetric.SignCharacter

/-!
# The cyclic vector and the alternating functional

The common kernel of the transposed operators is nonzero by nilpotence. On it
every sum of transpositions across a cut is positive semidefinite. If a vector
is fixed under permutations of a set of indices, one of the corresponding
coset sums is therefore nonzero and extends the symmetry to one more index.
This finds a fixed vector in every nonzero stable subspace. Transposition and
a sign twist give the dual assertion.

The coset calculation replaces the appeal to the Pieri rule in Griffeth's proof.

## References

* S. Griffeth, *The $n!$ theorem via quaternionic rotation of Cherednik algebras*,
  arXiv:2611.27113v2, Lemma 3.2.
-/

public section

namespace PaperLib.GarsiaHaiman

open Matrix Equiv

noncomputable section

variable {ι d : Type*} [DecidableEq ι] [Fintype d] [DecidableEq d]

/-- Symmetrization over the cosets obtained by adding one index. -/
theorem cosetSum_swap_fixed (ρ : Perm ι →* Matrix d d ℝ) (B : Finset ι) {j : ι}
    (hj : j ∉ B) {v : d → ℝ}
    (hv : ∀ a ∈ B, ∀ b ∈ B, ρ (swap a b) *ᵥ v = v) (a : ι) (ha : a ∈ insert j B)
    (b : ι) (hb : b ∈ insert j B) :
    ρ (swap a b) *ᵥ (v + ∑ i ∈ B, ρ (swap i j) *ᵥ v) =
      v + ∑ i ∈ B, ρ (swap i j) *ᵥ v := by
  let w := v + ∑ i ∈ B, ρ (swap i j) *ᵥ v
  have hm (k : ι) (hk : k ∈ B) : ρ (swap j k) *ᵥ w = w := by
    unfold w
    rw [← Finset.add_sum_erase _ _ hk, swap_comm j k, mulVec_add, mulVec_add,
      mulVec_mulVec, ← map_mul, swap_mul_self, map_one, one_mulVec, add_left_comm]
    congr 2
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hik, hib⟩ := Finset.mem_erase.mp hi
    have e : swap k j * swap i j = swap i j * swap k i := by
      rw [mul_swap_eq_swap_mul (swap i j), swap_apply_of_ne_of_ne hik.symm
        (ne_of_mem_of_not_mem hk hj), swap_apply_left]
    rw [mulVec_mulVec, ← map_mul, e, map_mul, ← mulVec_mulVec, hv k hk i hib]
  rcases Finset.mem_insert.mp ha with rfl | hA
  · rcases Finset.mem_insert.mp hb with rfl | hB
    · rw [swap_eq_one_iff.mpr rfl, map_one, one_mulVec]
    · exact hm b hB
  rcases Finset.mem_insert.mp hb with rfl | hB
  · rw [swap_comm]
    exact hm a hA
  by_cases hab : a = b
  · rw [swap_eq_one_iff.mpr hab, map_one, one_mulVec]
  change ρ (swap a b) *ᵥ w = w
  rw [← swap_mul_swap_mul_swap (ne_of_mem_of_not_mem hB hj) (Ne.symm hab),
    map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, hm a hA, swap_comm b j,
    hm b hB, hm a hA]

private lemma common_kernel {κ : Type*} [Finite κ] (Z : κ → Matrix d d ℝ)
    (hcomm : ∀ i j, Commute (Z i) (Z j)) (hnil : ∀ i, IsNilpotent (Z i))
    (W : Submodule ℝ (d → ℝ)) (hW : ∀ i, ∀ v ∈ W, Z i *ᵥ v ∈ W) (hne : ∃ v ∈ W, v ≠ 0) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ i, Z i *ᵥ v = 0 := by
  classical
  let := Fintype.ofFinite κ
  suffices ∀ s : Finset κ, ∃ v ∈ W, v ≠ 0 ∧ ∀ i ∈ s, Z i *ᵥ v = 0 by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s _ ih =>
    obtain ⟨v, hv, hnv, hk⟩ := ih
    obtain ⟨n, hn⟩ := hnil i
    have hex : ∃ n : ℕ, (Z i ^ n) *ᵥ v = 0 := ⟨n, by rw [hn, zero_mulVec]⟩
    have hmin := Nat.find_spec hex
    cases he : Nat.find hex with
    | zero => simp [he, hnv] at hmin
    | succ k =>
      refine ⟨(Z i ^ k) *ᵥ v, ?_, Nat.find_min hex (he ▸ Nat.lt_succ_self k), ?_⟩
      · clear he
        induction k with
        | zero => simpa
        | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hW _ _ ih
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [mulVec_mulVec, ← pow_succ', ← he]
        exact hmin
      · rw [mulVec_mulVec, ((hcomm j i).pow_right k).eq, ← mulVec_mulVec, hk j hj, mulVec_zero]

variable [Fintype ι]

/-- Every cut is nonnegative on the subspace, so some coset sum adds an index. -/
private lemma fixed_of_cut (ρ : Perm ι →* Matrix d d ℝ) (W : Submodule ℝ (d → ℝ))
    (hstable : ∀ σ, ∀ v ∈ W, ρ σ *ᵥ v ∈ W) (hne : ∃ v ∈ W, v ≠ 0)
    (hcut : ∀ B : Finset ι, ∀ v ∈ W,
      0 ≤ v ⬝ᵥ (∑ j ∈ Bᶜ, ∑ i ∈ B, ρ (swap i j)) *ᵥ v) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ σ, ρ σ *ᵥ v = v := by
  classical
  let S := Finset.univ.filter fun B : Finset ι ↦
    ∃ v ∈ W, v ≠ 0 ∧ ∀ a ∈ B, ∀ b ∈ B, ρ (swap a b) *ᵥ v = v
  obtain ⟨B, hB, hmax⟩ := S.exists_max_image Finset.card ⟨∅, by simpa [S]⟩
  obtain ⟨v, hv, hnv, hfix⟩ := (Finset.mem_filter.mp hB).2
  have hall : B = Finset.univ := by
    by_contra hb
    have hz (j : ι) (hj : j ∈ Bᶜ) : ∑ i ∈ B, ρ (swap i j) *ᵥ v = -v := by
      have hout := Finset.mem_compl.mp hj
      by_contra hsum
      apply (Finset.card_lt_card (Finset.ssubset_insert hout)).not_ge
      apply hmax
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, W.add_mem hv
        (W.sum_mem fun i _ ↦ hstable (swap i j) v hv), ?_, cosetSum_swap_fixed ρ B hout hfix⟩
      exact fun h ↦ hsum (eq_neg_of_add_eq_zero_right h)
    have hc := hcut B v hv
    simp only [sum_mulVec] at hc
    rw [Finset.sum_congr rfl hz, dotProduct_sum] at hc
    have hp : 0 < v ⬝ᵥ v := by simpa using dotProduct_self_star_pos_iff.mpr hnv
    have ht : Bᶜ.Nonempty := Finset.ne_empty_iff_nonempty.mp (by simpa)
    exact (Finset.sum_neg (fun j _ ↦ show v ⬝ᵥ -v < 0 by
      rw [dotProduct_neg]; exact neg_neg_of_pos hp) ht).not_ge hc
  subst B
  refine ⟨v, hv, hnv, fun σ ↦ ?_⟩
  induction σ using Perm.swap_induction_on with
  | one => rw [map_one, one_mulVec]
  | swap_mul σ i j _ ih =>
    rw [map_mul, ← mulVec_mulVec, ih, hfix i (Finset.mem_univ _) j (Finset.mem_univ _)]

/-- Twist a matrix representation by a linear character. -/
def twist {G R : Type*} [Monoid G] [CommSemiring R] (ρ : G →* Matrix d d R) (χ : G →* Rˣ) :
    G →* Matrix d d R where
  toFun σ := (χ σ : R) • ρ σ
  map_one' := by simp
  map_mul' σ τ := by
    rw [map_mul, map_mul, Units.val_mul, smul_mul_assoc, mul_smul_comm, mul_smul]

theorem twist_apply {G R : Type*} [Monoid G] [CommSemiring R] (ρ : G →* Matrix d d R)
    (χ : G →* Rˣ) (σ : G) : twist ρ χ σ = (χ σ : R) • ρ σ := (rfl)

omit [DecidableEq d] in
private lemma commutator_dot_nonneg (A : Matrix d d ℝ) {v : d → ℝ} (h : A *ᵥ v = 0) :
    0 ≤ v ⬝ᵥ ⁅A, Aᵀ⁆ *ᵥ v := by
  rw [Ring.lie_def, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_zero,
    sub_zero, dotProduct_mulVec, mulVec_transpose]
  simpa using dotProduct_self_star_nonneg (v ᵥ* A)

private lemma cut_nonneg (ρ : Perm ι →* Matrix d d ℝ) (Z : ι ⊕ ι → Matrix d d ℝ)
    (hcut : ∀ B : Finset ι, ⁅∑ i ∈ B, Z (.inl i), (∑ i ∈ B, Z (.inl i))ᵀ⁆ +
        ⁅∑ i ∈ B, Z (.inr i), (∑ i ∈ B, Z (.inr i))ᵀ⁆ = ∑ j ∈ Bᶜ, ∑ i ∈ B, ρ (swap i j))
    (B : Finset ι) {v : d → ℝ} (hv : ∀ i, Z i *ᵥ v = 0) :
    0 ≤ v ⬝ᵥ (∑ j ∈ Bᶜ, ∑ i ∈ B, ρ (swap i j)) *ᵥ v := by
  rw [← hcut B, add_mulVec, dotProduct_add]
  exact add_nonneg (commutator_dot_nonneg _ (by simp [sum_mulVec, hv]))
    (commutator_dot_nonneg _ (by simp [sum_mulVec, hv]))

private lemma common_fixed (ρ : Perm ι →* Matrix d d ℝ) (Z : ι ⊕ ι → Matrix d d ℝ)
    (hcomm : ∀ i j, Commute (Z i) (Z j)) (hnil : ∀ i, IsNilpotent (Z i))
    (heqv : ∀ σ i, ρ σ * Z i = Z (sumCongr σ σ i) * ρ σ)
    (hcut : ∀ B : Finset ι, ⁅∑ i ∈ B, Z (.inl i), (∑ i ∈ B, Z (.inl i))ᵀ⁆ +
        ⁅∑ i ∈ B, Z (.inr i), (∑ i ∈ B, Z (.inr i))ᵀ⁆ = ∑ j ∈ Bᶜ, ∑ i ∈ B, ρ (swap i j))
    (W : Submodule ℝ (d → ℝ)) (hW : ∀ i, ∀ v ∈ W, Z i *ᵥ v ∈ W)
    (hstable : ∀ σ, ∀ v ∈ W, ρ σ *ᵥ v ∈ W) (hne : ∃ v ∈ W, v ≠ 0) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ σ, ρ σ *ᵥ v = v := by
  let U := W ⊓ ⨅ i, LinearMap.ker (Z i).mulVecLin
  have memU {v} : v ∈ U ↔ v ∈ W ∧ ∀ i, Z i *ᵥ v = 0 := by
    simp only [U, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  have hu : ∃ v ∈ U, v ≠ 0 := by
    obtain ⟨v, hv, hnv, hk⟩ := common_kernel Z hcomm hnil W hW hne
    exact ⟨v, memU.mpr ⟨hv, hk⟩, hnv⟩
  have hs : ∀ σ, ∀ v ∈ U, ρ σ *ᵥ v ∈ U := by
    intro σ v hv
    obtain ⟨hw, hk⟩ := memU.mp hv
    refine memU.mpr ⟨hstable σ v hw, fun i ↦ ?_⟩
    obtain ⟨j, rfl⟩ := (sumCongr σ σ).surjective i
    rw [mulVec_mulVec, ← heqv, ← mulVec_mulVec, hk, mulVec_zero]
  obtain ⟨v, hv, hnv, hfix⟩ := fixed_of_cut ρ U hs hu
    (fun B _ hx ↦ cut_nonneg ρ Z hcut B (memU.mp hx).2)
  exact ⟨v, (memU.mp hv).1, hnv, hfix⟩

private abbrev Reg (ι : Type*) := Matrix (Perm ι) (Perm ι) ℝ

private lemma separates {A : Type*} [Monoid A] (π : A →* Reg ι) (χ : Perm ι →* ℝˣ)
    (Z : ι ⊕ ι → Reg ι) (hcomm : ∀ i j, Commute (Z i) (Z j)) (hnil : ∀ i, IsNilpotent (Z i))
    (heqv : ∀ (σ : Perm ι) i, regularMatrix σ * Z i = Z (sumCongr σ σ i) * regularMatrix σ)
    (hcut : ∀ B : Finset ι, ⁅∑ i ∈ B, Z (.inl i), (∑ i ∈ B, Z (.inl i))ᵀ⁆ +
        ⁅∑ i ∈ B, Z (.inr i), (∑ i ∈ B, Z (.inr i))ᵀ⁆ =
          ∑ j ∈ Bᶜ, ∑ i ∈ B, twist regularMatrix χ (swap i j))
    (hZ : ∀ i, ∃ f, π f = Z i)
    (hπ : ∀ (σ : Perm ι) f, ∃ g, π f * regularMatrix σ = regularMatrix σ * π g)
    (x : Perm ι → ℝ) (hx : ∀ f, (fun σ ↦ (χ σ : ℝ)) ⬝ᵥ π f *ᵥ x = 0) : x = 0 := by
  by_contra hnx
  let W := ⨅ f, LinearMap.ker ((dotProductBilin ℝ ℝ (fun σ ↦ (χ σ : ℝ))).comp (π f).mulVecLin)
  have memW {v} : v ∈ W ↔ ∀ f, (fun σ ↦ (χ σ : ℝ)) ⬝ᵥ π f *ᵥ v = 0 :=
    Submodule.mem_iInf _
  have hw (i) (v) (hv : v ∈ W) : Z i *ᵥ v ∈ W := by
    obtain ⟨f, hf⟩ := hZ i
    refine memW.mpr fun g ↦ ?_
    rw [mulVec_mulVec, ← hf, ← map_mul]
    exact memW.mp hv _
  have hs (σ : Perm ι) (v) (hv : v ∈ W) : twist regularMatrix χ σ *ᵥ v ∈ W := by
    refine memW.mpr fun f ↦ ?_
    obtain ⟨g, hg⟩ := hπ σ f
    have hc : (fun τ ↦ (χ τ : ℝ)) ᵥ* regularMatrix σ = (χ σ : ℝ) • (fun τ ↦ (χ τ : ℝ)) := by
      rw [← mulVec_transpose, regularMatrix_transpose, regularMatrix_mulVec, inv_inv]
      exact funext fun τ ↦ by simp
    rw [twist_apply, smul_mulVec, mulVec_smul, dotProduct_smul, mulVec_mulVec, hg,
      ← mulVec_mulVec, dotProduct_mulVec, hc, smul_dotProduct, memW.mp hv g, smul_zero, smul_zero]
  have ht (σ : Perm ι) (i) :
      twist regularMatrix χ σ * Z i = Z (sumCongr σ σ i) * twist regularMatrix χ σ := by
    rw [twist_apply, smul_mul_assoc, heqv, mul_smul_comm]
  obtain ⟨v, hv, hnv, hfix⟩ :=
    common_fixed _ Z hcomm hnil ht hcut W hw hs ⟨x, memW.mpr hx, hnx⟩
  have he : v 1 • (fun σ ↦ (χ σ : ℝ)) = v := by
    funext σ
    simpa only [twist_apply, smul_mulVec, regularMatrix_mulVec, Pi.smul_apply, smul_eq_mul,
      inv_mul_cancel, mul_comm] using congrFun (hfix σ) σ
  have hz : (fun σ ↦ (χ σ : ℝ)) ⬝ᵥ v = 0 := by
    simpa only [map_one, one_mulVec] using memW.mp hv 1
  apply hnv
  rw [← dotProduct_self_eq_zero]
  conv_lhs => lhs; rw [← he]
  rw [smul_dotProduct, hz, smul_zero]

omit [DecidableEq d] in
private lemma span_eq_top_of_dot {A : Type*} (f : A → d → ℝ)
    (h : ∀ v, (∀ a, f a ⬝ᵥ v = 0) → v = 0) : Submodule.span ℝ (Set.range f) = ⊤ := by
  classical
  rw [← Submodule.dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff]
  intro φ hφ
  obtain ⟨v, rfl⟩ := (dotProductEquiv ℝ d).surjective φ
  rw [LinearEquiv.map_eq_zero_iff]
  refine h v fun a ↦ ?_
  rw [dotProduct_comm]
  exact (Submodule.mem_dualAnnihilator _).mp hφ _ (Submodule.subset_span (Set.mem_range_self a))

open MvPolynomial

/-- The constant vector generates the regular module over the commuting
operators. The alternating functional detects every nonzero submodule. -/
theorem regular_lines {Z : (ι ⊕ ι) → Matrix (Perm ι) (Perm ι) ℝ}
    (hcomm : ∀ i j, Commute (Z i) (Z j))
    (heqv : ∀ (σ : Perm ι) i, regularMatrix σ * Z i = Z (sumCongr σ σ i) * regularMatrix σ)
    (hnil : ∀ i, IsNilpotent (Z i)) (hbal : moment Z = -swapSum ι)
    (π : MvPolynomial (ι ⊕ ι) ℚ →ₐ[ℚ] Matrix (Perm ι) (Perm ι) ℝ)
    (hX : ∀ i, π (X i) = Z i)
    (hπ : ∀ (σ : Perm ι) f, ∃ g, regularMatrix σ * π f = π g * regularMatrix σ) :
    Submodule.span ℝ (Set.range fun f ↦ π f *ᵥ (1 : Perm ι → ℝ)) = ⊤ ∧
      ∀ x : Perm ι → ℝ, (∀ f, (fun σ ↦ ((Perm.sign σ : ℤ) : ℝ)) ⬝ᵥ (π f *ᵥ x) = 0) →
        x = 0 := by
  constructor
  · let τ : MvPolynomial (ι ⊕ ι) ℚ →* Reg ι :=
      { toFun := fun f ↦ (π f)ᵀ
        map_one' := by rw [map_one, transpose_one]
        map_mul' := fun f g ↦ by rw [mul_comm, map_mul, transpose_mul] }
    refine span_eq_top_of_dot _ fun x hx ↦
      separates τ 1 (fun i ↦ (Z i)ᵀ)
        (fun i j ↦ commute_transpose_iff.mpr (hcomm i j))
        (fun i ↦ ((hnil i).map (transposeRingEquiv _ _)).unop)
        (fun σ i ↦ regularMatrix_mul_transpose (heqv σ i)) ?_ ?_ ?_ x ?_
    · intro B
      simp only [← transpose_sum, transpose_transpose, twist_apply, MonoidHom.one_apply,
        Units.val_one, one_smul]
      have h := congrArg Neg.neg (swap_cut hcomm heqv hbal B)
      simpa only [Ring.lie_def, neg_add, neg_sub, neg_neg] using h
    · exact fun i ↦ ⟨X i, congrArg Matrix.transpose (hX i)⟩
    · intro σ f
      obtain ⟨g, hg⟩ := hπ σ⁻¹ f
      refine ⟨g, ?_⟩
      simpa only [τ, MonoidHom.coe_mk, OneHom.coe_mk, transpose_mul,
        regularMatrix_transpose, inv_inv] using
        congrArg Matrix.transpose hg
    · intro f
      simpa only [τ, MonoidHom.coe_mk, OneHom.coe_mk, dotProduct_mulVec,
        vecMul_transpose, MonoidHom.one_apply, Units.val_one, Pi.one_def] using hx f
  · simp_rw [← TauCeti.coe_signLinearCharacter_apply]
    refine separates π.toMonoidHom (TauCeti.signLinearCharacter ℝ ι) Z hcomm hnil heqv ?_
      (fun i ↦ ⟨X i, hX i⟩) ?_
    · intro B
      rw [swap_cut hcomm heqv hbal B, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij := ne_of_mem_of_not_mem hi (Finset.mem_compl.mp hj)
      simp [twist_apply, hij]
    · intro σ f
      obtain ⟨g, hg⟩ := hπ σ⁻¹ f
      exact ⟨g, ((SemiconjBy.units_inv_symm_left_iff
        (a := (regularMatrix (G := Perm ι)).toHomUnits σ)).mp hg).eq.symm⟩

end

end PaperLib.GarsiaHaiman
