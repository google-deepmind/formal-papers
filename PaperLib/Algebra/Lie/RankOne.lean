module

public import Mathlib.Algebra.Lie.Rank
public import Mathlib.Algebra.Lie.Weights.IsSimple
public import TauCeti.Algebra.Lie.Sl2.Basic

import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
import TauCeti.Algebra.Lie.Sl2.Embedding
import TauCeti.Algebra.Lie.Weights.Basic
import TauCeti.Algebra.Lie.Weights.IsSimple
import TauCeti.Algebra.Lie.Weights.Rank
import TauCeti.Algebra.Lie.Weights.Root.String

/-!
# Rank-One vs. Higher-Rank Dichotomy for Simple Lie Algebras

Let `K` be a field of characteristic zero, let `L` be a finite-dimensional simple Lie algebra over
`K`, and let `H : LieSubalgebra K L` be a splitting Cartan subalgebra of `L`. Because `L` is
simple, its Killing form is nondegenerate (`LieAlgebra.IsKilling K L`) and its root system
`LieAlgebra.IsKilling.rootSystem H` is irreducible, reduced, and crystallographic.

This module develops the dichotomy between rank one (`Module.finrank K H = 1`) and higher rank
(`2 ≤ Module.finrank K H`):

1. **Rank-one classification**: `Module.finrank K H` is strictly positive for every
   finite-dimensional simple Lie algebra with a splitting Cartan subalgebra, and
   `Module.finrank K H = 1` (equivalently `LieAlgebra.rank K L = 1`) if and only if `L` is
   isomorphic to `LieAlgebra.SpecialLinear.sl (Fin 2) K`. In rank one, every root is `±α` for a
   single root `α`, and the `𝔰𝔩₂`-triple `(α^∨, e_α, e_{-α})` generates `L`.
2. **Higher-rank root-system geometry (`2 ≤ Module.finrank K H`)**:
   - Any two roots `α, β : H.root` with `α ≠ β` and `α ≠ -β` are linearly independent in
     `Module.Dual K H`, and hence admit a separating Cartan element `h : H` with `α h ≠ 0` and
     `β h = 0`.
   - When `2 ≤ Module.finrank K H`, every root `α : H.root` admits a root `β : H.root` with
     `β ≠ α` and `β ≠ -α` (and a separating Cartan element `h : H` with `α h ≠ 0` and `β h = 0`).
   - Every root `β : H.root` in rank at least `2` decomposes as a sum `α + α'` of two roots
     `α, α' : H.root` distinct from `β` (coming from irreducibility of the root system and the
     root-string subtraction lemma), and every pair of nonzero root vectors in `rootSpace H α` and
     `rootSpace H α'` brackets to a nonzero element of `rootSpace H β`.

## Main declarations

* `LieAlgebra.rank_congr`: a Lie algebra equivalence over an infinite field preserves
  `LieAlgebra.rank`.
* `LieAlgebra.rank_sl_fin_two`: `LieAlgebra.rank K (SpecialLinear.sl (Fin 2) K) = 1`.
* `LieAlgebra.IsKilling.finrank_cartan_pos_of_isSimple`: `0 < Module.finrank K H` for a simple Lie
  algebra with a splitting Cartan subalgebra `H`.
* `LieAlgebra.IsKilling.eq_or_eq_neg_of_finrank_cartan_eq_one`: in rank one, every root is `±α`
  for a given root `α`.
* `LieAlgebra.IsKilling.toLieSubalgebra_eq_top_of_finrank_cartan_eq_one`: in rank one, the
  `𝔰𝔩₂`-triple attached to any root spans `L`.
* `LieAlgebra.IsKilling.nonempty_slFinTwo_lieEquiv_of_finrank_cartan_eq_one`,
  `LieAlgebra.IsKilling.nonempty_lieEquiv_slFinTwo_of_finrank_cartan_eq_one`,
  `LieAlgebra.IsKilling.finrank_cartan_eq_one_of_nonempty_lieEquiv_slFinTwo`,
  `LieAlgebra.IsKilling.nonempty_lieEquiv_slFinTwo_iff_finrank_cartan_eq_one`,
  `LieAlgebra.IsKilling.nonempty_lieEquiv_slFinTwo_iff_rank_eq_one`,
  `LieAlgebra.IsKilling.two_le_finrank_cartan_of_isEmpty_lieEquiv_slFinTwo`:
  the complete rank-one characterization in terms of `SpecialLinear.sl (Fin 2) K`.
* `LieAlgebra.IsKilling.linearIndependent_of_ne_of_ne_neg`,
  `LieAlgebra.IsKilling.exists_apply_ne_zero_and_apply_eq_zero`: linear independence and Cartan
  separation for non-proportional roots.
* `LieAlgebra.IsKilling.exists_root_ne_and_ne_neg_of_two_le_finrank_cartan`,
  `LieAlgebra.IsKilling.exists_root_and_cartan_sep_of_two_le_finrank_cartan`: existence of a
  non-proportional root and separating Cartan element in rank at least `2`.
* `LieAlgebra.IsKilling.exists_root_add_eq_of_two_le_finrank_cartan`,
  `LieAlgebra.IsKilling.exists_rootSpace_lie_ne_zero_of_two_le_finrank_cartan`: root-sum
  decomposition and nonvanishing root-space brackets in rank at least `2`.

## References

* Arezoo Zohrabi, Pasha Zusmanovich, *A $\delta$-first Whitehead Lemma*, arXiv:2211.06645 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open LieAlgebra LieModule Module

/-! ### 1. Rank invariance and `sl (Fin 2) K` -/

namespace LieAlgebra

section RankInvariance

variable {K L L' : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieRing L'] [LieAlgebra K L'] [FiniteDimensional K L']

private lemma rank_le_of_lieEquiv [Infinite K] (e : L ≃ₗ⁅K⁆ L') :
    LieAlgebra.rank K L' ≤ LieAlgebra.rank K L := by
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular K L
  have hreg : finrank K (LieSubalgebra.engel K x) = LieAlgebra.rank K L :=
    (LieAlgebra.isRegular_iff_finrank_engel_eq_rank K x).mp hx
  have heq : finrank K (LieSubalgebra.engel K (e x)) = finrank K (LieSubalgebra.engel K x) := by
    rw [← e.map_engel x]
    exact (LieSubalgebra.equivMapOfInjective (f := e.toLieHom) (LieSubalgebra.engel K x)
      e.injective).toLinearEquiv.finrank_eq.symm
  exact (LieAlgebra.rank_le_finrank_engel K (e x)).trans_eq (heq.trans hreg)

/-- A Lie algebra isomorphism over an infinite field preserves `LieAlgebra.rank`. -/
theorem rank_congr [Infinite K] (e : L ≃ₗ⁅K⁆ L') :
    LieAlgebra.rank K L = LieAlgebra.rank K L' :=
  le_antisymm (rank_le_of_lieEquiv e.symm) (rank_le_of_lieEquiv e)

end RankInvariance

section SlFinTwoRank

variable (K : Type*) [Field K] [CharZero K]

private lemma finrank_slTwoDiagonalCartan :
    finrank K (TauCeti.slTwoDiagonalCartan K) = 1 := by
  rw [finrank_eq_one_iff']
  refine ⟨TauCeti.slTwoCartanGenerator K, ?_, fun x ↦
    ⟨x.val.val 0 0, (TauCeti.eq_smul_slTwoCartanGenerator x).symm⟩⟩
  intro h0
  have hval : (SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : K)) = 0 := by
    simpa [TauCeti.coe_slTwoCartanGenerator] using congrArg Subtype.val h0
  exact TauCeti.singleSubSingle_ne_zero (zero_ne_one' (Fin 2)) (one_ne_zero (α := K)) hval

/-- The special linear Lie algebra `sl (Fin 2) K` has rank one over any field of characteristic
zero. -/
theorem rank_sl_fin_two :
    LieAlgebra.rank K (SpecialLinear.sl (Fin 2) K) = 1 := by
  rw [(TauCeti.slTwoDiagonalCartan K).rank_eq_finrank_cartan, finrank_slTwoDiagonalCartan K]

end SlFinTwoRank

end LieAlgebra

/-! ### 2. Rank-one simple Lie algebras are isomorphic to `sl (Fin 2) K` -/

namespace LieAlgebra.IsKilling

section RankOne

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- Every finite-dimensional simple Lie algebra over a field of characteristic zero with a
splitting Cartan subalgebra `H` has strictly positive Cartan dimension `0 < finrank K H`. -/
theorem finrank_cartan_pos_of_isSimple [IsSimple K L] :
    0 < finrank K H := by
  have : Nonempty H.root := TauCeti.LieAlgebra.IsKilling.nonempty_root_of_isSimple
  obtain ⟨α⟩ := ‹Nonempty H.root›
  have hne : (coroot (α : Weight K H L) : H) ≠ 0 := by
    simp [coroot_eq_zero_iff]
  exact Module.finrank_pos_iff.mpr ⟨⟨coroot (α : Weight K H L), 0, hne⟩⟩

/-- In a finite-dimensional Killing Lie algebra over a field of characteristic zero whose splitting
Cartan subalgebra `H` has dimension one, every root is either `α` or `-α` for any fixed root
`α : H.root`. -/
theorem eq_or_eq_neg_of_finrank_cartan_eq_one [IsKilling K L]
    (hH : finrank K H = 1) (α β : H.root) :
    β = α ∨ β = -α := by
  have hdual : finrank K (Dual K H) = 1 := by
    rw [Subspace.dual_finrank_eq, hH]
  have hα_ne : ((α : Weight K H L) : Dual K H) ≠ 0 :=
    Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root α)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ((α : Weight K H L) : Dual K H)
    hα_ne).mp hdual ((β : Weight K H L) : Dual K H)
  have hfun : ((β : Weight K H L) : H → K) = c • ((α : Weight K H L) : H → K) := by
    ext x
    exact (LinearMap.congr_fun hc x).symm
  rcases eq_neg_or_eq_of_eq_smul α.val β.val (H.isNonZero_coe_root β) c hfun with hneg | heq
  · exact Or.inr (Subtype.ext hneg)
  · exact Or.inl (Subtype.ext heq)

/-- In a finite-dimensional Killing Lie algebra over a field of characteristic zero whose splitting
Cartan subalgebra `H` has dimension one, the `𝔰𝔩₂`-triple attached to any root `α` generates the
entire Lie algebra `L`. -/
theorem toLieSubalgebra_eq_top_of_finrank_cartan_eq_one [IsKilling K L]
    (hH : finrank K H = 1) (α : H.root) {h e f : L}
    (t : IsSl2Triple h e f) (he : e ∈ rootSpace H α.val) (hf : f ∈ rootSpace H (-α.val)) :
    t.toLieSubalgebra K = ⊤ := by
  obtain rfl := t.h_eq_coroot (H.isNonZero_coe_root α) he hf
  have hspan_e : (rootSpace H α.val).toSubmodule = K ∙ e :=
    toSubmodule_rootSpace_eq_span α.val (H.isNonZero_coe_root α) e t.e_ne_zero he
  have hspan_f : (rootSpace H (-α.val)).toSubmodule = K ∙ f :=
    toSubmodule_rootSpace_eq_span (-α.val) (H.isNonZero_coe_root α).neg f t.f_ne_zero hf
  have hcoroot_ne : (coroot (α : Weight K H L) : H) ≠ 0 := by
    simp [coroot_eq_zero_iff]
  have hH_le : H.toSubmodule ≤ (t.toLieSubalgebra K).toSubmodule := by
    intro x hxH
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero'
      (coroot (α : Weight K H L) : H) hcoroot_ne).mp hH ⟨x, hxH⟩
    have hx : x = c • (coroot (α : Weight K H L) : L) := by
      simpa using (congrArg Subtype.val hc).symm
    rw [LieSubalgebra.mem_toSubmodule, IsSl2Triple.mem_toLieSubalgebra_iff, t.lie_e_f]
    exact ⟨0, 0, c, by simp [hx]⟩
  have he_mem : e ∈ t.toLieSubalgebra K := by
    rw [IsSl2Triple.mem_toLieSubalgebra_iff, t.lie_e_f]
    exact ⟨1, 0, 0, by simp⟩
  have hf_mem : f ∈ t.toLieSubalgebra K := by
    rw [IsSl2Triple.mem_toLieSubalgebra_iff, t.lie_e_f]
    exact ⟨0, 1, 0, by simp⟩
  have htop : (⨆ χ : Weight K H L, (rootSpace H χ).toSubmodule) = ⊤ :=
    LieSubmodule.iSup_toSubmodule_eq_top.mpr (iSup_genWeightSpace_eq_top' K H L)
  rw [← LieSubalgebra.toSubmodule_inj, LieSubalgebra.top_toSubmodule, ← top_le_iff, ← htop]
  refine iSup_le fun χ ↦ ?_
  by_cases hχ : χ.IsNonZero
  · let β : H.root := ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
    rcases eq_or_eq_neg_of_finrank_cartan_eq_one hH α β with hβα | hβneg
    · have hχeq : χ = α.val := congrArg Subtype.val hβα
      rw [hχeq, hspan_e, Submodule.span_singleton_le_iff_mem]
      exact he_mem
    · have hχeq : χ = -α.val := congrArg Subtype.val hβneg
      rw [hχeq, Weight.coe_neg, hspan_f, Submodule.span_singleton_le_iff_mem]
      exact hf_mem
  · have hχ0 : χ.IsZero := not_not.mp hχ
    rw [TauCeti.toSubmodule_rootSpace_eq_of_isZero hχ0]
    exact hH_le

/-- A finite-dimensional simple Lie algebra over a field of characteristic zero with a
one-dimensional splitting Cartan subalgebra receives a Lie algebra isomorphism from
`SpecialLinear.sl (Fin 2) K`. -/
theorem nonempty_slFinTwo_lieEquiv_of_finrank_cartan_eq_one [IsSimple K L]
    (hH : finrank K H = 1) :
    Nonempty (SpecialLinear.sl (Fin 2) K ≃ₗ⁅K⁆ L) := by
  have : Nonempty H.root := TauCeti.LieAlgebra.IsKilling.nonempty_root_of_isSimple
  obtain ⟨α⟩ := ‹Nonempty H.root›
  obtain ⟨h, e, f, t, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root α)
  have htop : t.toLieSubalgebra K = ⊤ :=
    toLieSubalgebra_eq_top_of_finrank_cartan_eq_one hH α t he hf
  have hsurj : Function.Surjective (t.isSl2TripleOrZero.toLieHom K) := by
    rw [← LieHom.range_eq_top, t.range_toLieHom K, htop]
  exact ⟨LieEquiv.ofBijective (t.isSl2TripleOrZero.toLieHom K) ⟨t.toLieHom_injective K, hsurj⟩⟩

/-- A finite-dimensional simple Lie algebra over a field of characteristic zero with a
one-dimensional splitting Cartan subalgebra is isomorphic to `SpecialLinear.sl (Fin 2) K`. -/
theorem nonempty_lieEquiv_slFinTwo_of_finrank_cartan_eq_one [IsSimple K L]
    (hH : finrank K H = 1) :
    Nonempty (L ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) :=
  (nonempty_slFinTwo_lieEquiv_of_finrank_cartan_eq_one hH).map LieEquiv.symm

/-- Conversely, if `L` is isomorphic to `SpecialLinear.sl (Fin 2) K`, then every splitting Cartan
subalgebra of `L` has dimension one. -/
theorem finrank_cartan_eq_one_of_nonempty_lieEquiv_slFinTwo [IsKilling K L]
    (heq : Nonempty (L ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K)) :
    finrank K H = 1 := by
  obtain ⟨e⟩ := heq
  rw [← H.rank_eq_finrank_cartan, LieAlgebra.rank_congr e, LieAlgebra.rank_sl_fin_two K]

/-- A finite-dimensional simple Lie algebra over a field of characteristic zero with a splitting
Cartan subalgebra `H` is isomorphic to `SpecialLinear.sl (Fin 2) K` if and only if
`finrank K H = 1`. -/
theorem nonempty_lieEquiv_slFinTwo_iff_finrank_cartan_eq_one [IsSimple K L] :
    Nonempty (L ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) ↔ finrank K H = 1 :=
  ⟨finrank_cartan_eq_one_of_nonempty_lieEquiv_slFinTwo,
    nonempty_lieEquiv_slFinTwo_of_finrank_cartan_eq_one⟩

/-- A finite-dimensional simple Lie algebra over a field of characteristic zero with a splitting
Cartan subalgebra `H` that is not isomorphic to `SpecialLinear.sl (Fin 2) K` has Cartan dimension
at least `2`. -/
theorem two_le_finrank_cartan_of_isEmpty_lieEquiv_slFinTwo [IsSimple K L]
    (hnot : IsEmpty (L ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K)) :
    2 ≤ finrank K H := by
  have hpos : 0 < finrank K H := finrank_cartan_pos_of_isSimple
  have hne1 : finrank K H ≠ 1 := fun h1 ↦
    hnot.false (nonempty_lieEquiv_slFinTwo_of_finrank_cartan_eq_one h1).some
  omega

end RankOne

section RankOneIntrinsic

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- A finite-dimensional simple Lie algebra over a field of characteristic zero with a splitting
Cartan subalgebra `H` is isomorphic to `SpecialLinear.sl (Fin 2) K` if and only if
`LieAlgebra.rank K L = 1`. -/
theorem nonempty_lieEquiv_slFinTwo_iff_rank_eq_one (H : LieSubalgebra K L)
    [H.IsCartanSubalgebra] [IsTriangularizable K H L] [IsSimple K L] :
    Nonempty (L ≃ₗ⁅K⁆ SpecialLinear.sl (Fin 2) K) ↔ LieAlgebra.rank K L = 1 := by
  rw [H.rank_eq_finrank_cartan]
  exact nonempty_lieEquiv_slFinTwo_iff_finrank_cartan_eq_one (H := H)

end RankOneIntrinsic

/-! ### 3. Higher-rank root separation and root-sum decompositions -/

section HigherRank

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- Two roots `α, β : H.root` with `α ≠ β` and `α ≠ -β` are linearly independent in `Dual K H`. -/
theorem linearIndependent_of_ne_of_ne_neg [IsKilling K L]
    {α β : H.root} (hne : α ≠ β) (hneg : α ≠ -β) :
    LinearIndependent K ![(α.val : Dual K H), (β.val : Dual K H)] := by
  have hneg' : (rootSystem H).root α ≠ -(rootSystem H).root β := by
    intro h
    apply hneg
    apply Subtype.ext
    apply Weight.ext
    intro x
    have hx := LinearMap.congr_fun h x
    simpa [rootSystem_root_apply] using hx
  simpa only [rootSystem_root_apply] using
    RootPairing.IsReduced.linearIndependent (rootSystem H) hne hneg'

/-- Two non-proportional roots `α, β : H.root` (`α ≠ β` and `α ≠ -β`) can be separated by a Cartan
element `h : H` with `α h ≠ 0` and `β h = 0`. -/
theorem exists_apply_ne_zero_and_apply_eq_zero [IsKilling K L]
    {α β : H.root} (hne : α ≠ β) (hneg : α ≠ -β) :
    ∃ h : H, (α : Weight K H L) h ≠ 0 ∧ (β : Weight K H L) h = 0 := by
  have hlin := linearIndependent_of_ne_of_ne_neg hne hneg
  by_contra h
  push Not at h
  have hker : LinearMap.ker ((β : Weight K H L) : Dual K H) ≤
      LinearMap.ker ((α : Weight K H L) : Dual K H) := fun x hx ↦ by
    rw [LinearMap.mem_ker]
    by_contra hαx
    exact h x hαx (LinearMap.mem_ker.mp hx)
  have hβ_ne : ((β : Weight K H L) : Dual K H) ≠ 0 :=
    Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root β)
  obtain ⟨y, hy⟩ : ∃ y : H, (β : Weight K H L) y ≠ 0 := by
    by_contra hy0
    push Not at hy0
    exact hβ_ne (LinearMap.ext hy0)
  let c : K := (α : Weight K H L) y / (β : Weight K H L) y
  have hdep : ((α : Weight K H L) : Dual K H) = c • ((β : Weight K H L) : Dual K H) := by
    ext x
    have hdiff : x - ((β : Weight K H L) x / (β : Weight K H L) y) • y ∈
        LinearMap.ker ((β : Weight K H L) : Dual K H) := by
      rw [LinearMap.mem_ker, map_sub, map_smul, Weight.toLinear_apply, Weight.toLinear_apply,
        smul_eq_mul, div_mul_cancel₀ _ hy, sub_self]
    have hαdiff := LinearMap.mem_ker.mp (hker hdiff)
    rw [map_sub, map_smul, Weight.toLinear_apply, Weight.toLinear_apply, smul_eq_mul,
      sub_eq_zero] at hαdiff
    rw [LinearMap.smul_apply, Weight.toLinear_apply, Weight.toLinear_apply, smul_eq_mul, hαdiff]
    dsimp only [c]
    ring
  have hpair := LinearIndependent.pair_iff.mp hlin 1 (-c)
    (by rw [one_smul, neg_smul, hdep, add_neg_cancel])
  exact one_ne_zero hpair.1

/-- When `2 ≤ finrank K H`, for any root `α : H.root` there exists a root `β : H.root` with
`β ≠ α` and `β ≠ -α`. -/
theorem exists_root_ne_and_ne_neg_of_two_le_finrank_cartan [IsKilling K L]
    (hH : 2 ≤ finrank K H) (α : H.root) :
    ∃ β : H.root, β ≠ α ∧ β ≠ -α := by
  by_contra hall
  push Not at hall
  have hspan :
      Submodule.span K (Set.range (rootSystem H).root) ≤ K ∙ ((α : Weight K H L) : Dual K H) := by
    rw [Submodule.span_le]
    rintro _ ⟨β, rfl⟩
    rw [SetLike.mem_coe, rootSystem_root_apply]
    by_cases hβα : β = α
    · subst hβα
      exact Submodule.mem_span_singleton_self _
    · have hβneg : β = -α := hall β hβα
      rw [hβneg, val_neg_root, Weight.toLinear_neg]
      exact Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)
  rw [RootPairing.IsRootSystem.span_root_eq_top (P := rootSystem H)] at hspan
  have hα_ne : ((α : Weight K H L) : Dual K H) ≠ 0 :=
    Weight.coe_toLinear_ne_zero_iff.mpr (H.isNonZero_coe_root α)
  have hfin : finrank K (Dual K H) ≤ 1 := by
    have h1 := Submodule.finrank_mono hspan
    rw [finrank_top, finrank_span_singleton hα_ne] at h1
    exact h1
  rw [Subspace.dual_finrank_eq] at hfin
  omega

/-- When `2 ≤ finrank K H`, for any root `α : H.root` there exist a root `β : H.root` with
`β ≠ α`, `β ≠ -α`, and a Cartan element `h : H` with `α h ≠ 0` and `β h = 0`. -/
theorem exists_root_and_cartan_sep_of_two_le_finrank_cartan [IsKilling K L]
    (hH : 2 ≤ finrank K H) (α : H.root) :
    ∃ β : H.root, β ≠ α ∧ β ≠ -α ∧
      ∃ h : H, (α : Weight K H L) h ≠ 0 ∧ (β : Weight K H L) h = 0 := by
  obtain ⟨β, hβα, hβneg⟩ := exists_root_ne_and_ne_neg_of_two_le_finrank_cartan hH α
  have hαβ : α ≠ β := hβα.symm
  have hαneg : α ≠ -β := fun h ↦ hβneg (by rw [h, neg_neg])
  exact ⟨β, hβα, hβneg, exists_apply_ne_zero_and_apply_eq_zero hαβ hαneg⟩

/-- In a finite-dimensional simple Lie algebra over a field of characteristic zero with a splitting
Cartan subalgebra `H` of dimension at least `2`, every root `β : H.root` is the sum of two roots
`α, α' : H.root` distinct from `β` (and neither equal to `-β`). -/
theorem exists_root_add_eq_of_two_le_finrank_cartan [IsSimple K L]
    (hH : 2 ≤ finrank K H) (β : H.root) :
    ∃ α α' : H.root, α ≠ β ∧ α' ≠ β ∧
      ((α : Weight K H L) : H → K) + ((α' : Weight K H L) : H → K) =
        ((β : Weight K H L) : H → K) := by
  let P := rootSystem H
  -- Step 1: By irreducibility of `P`, `β` cannot be orthogonal to every root not in `K ∙ β`.
  have hex : ∃ γ : H.root, γ ≠ β ∧ γ ≠ -β ∧ P.pairingIn ℤ β γ ≠ 0 := by
    by_contra hall
    push Not at hall
    have htop := P.span_root_image_eq_top_of_forall_orthogonal {β} (Set.singleton_nonempty β) <| by
      intro γ hγ i hi
      simp only [Set.mem_singleton_iff] at hi
      subst i
      have hγβ : γ ≠ β := fun h ↦ by
        subst h
        exact hγ (Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_singleton γ)))
      have hγneg : γ ≠ -β := by
        rintro rfl
        have hmem : P.root β ∈ Submodule.span K (P.root '' {β}) :=
          Submodule.subset_span (Set.mem_image_of_mem _ (Set.mem_singleton β))
        have hnegmem : P.root (-β) ∈ Submodule.span K (P.root '' {β}) := by
          have heq : P.root (-β) = -P.root β := by
            simp [P, rootSystem_root_apply, Weight.toLinear_neg]
          rw [heq]
          exact Submodule.neg_mem _ hmem
        exact hγ hnegmem
      have hp0 : P.pairingIn ℤ β γ = 0 := hall γ hγβ hγneg
      have hpK : P.pairing β γ = 0 := by
        rw [← P.algebraMap_pairingIn ℤ, hp0, map_zero]
      exact ⟨(P.pairing_eq_zero_iff (i := β) (j := γ)).mp hpK, hpK⟩
    have hfin : finrank K (Dual K H) = 1 := by
      have h1 : finrank K (Submodule.span K (P.root '' {β})) = finrank K (Dual K H) := by
        rw [htop, finrank_top]
      rw [← h1, Set.image_singleton, finrank_span_singleton (P.ne_zero β)]
    rw [Subspace.dual_finrank_eq] at hfin
    omega
  obtain ⟨γ, hγβ, hγneg, hpair⟩ := hex
  -- Step 2: Replace `γ` by `-γ` if needed to obtain a root `α` with `0 < P.pairingIn ℤ β α`.
  have hexpos : ∃ α : H.root, α ≠ β ∧ α ≠ -β ∧ 0 < P.pairingIn ℤ β α := by
    rcases lt_or_gt_of_ne hpair with hlt | hgt
    · refine ⟨-γ, fun h ↦ hγneg (by rw [← h, neg_neg]), fun h ↦ hγβ (by simpa using h), ?_⟩
      have hneg_pair : P.pairingIn ℤ β (-γ) = -P.pairingIn ℤ β γ := by
        apply FaithfulSMul.algebraMap_injective ℤ K
        rw [P.algebraMap_pairingIn ℤ, map_neg, P.algebraMap_pairingIn ℤ]
        simp [P, rootSystem_pairing_apply, coroot_neg]
      omega
    · exact ⟨γ, hγβ, hγneg, hgt⟩
  obtain ⟨α, hαβ, hαneg, hpos⟩ := hexpos
  -- Step 3: Since `0 < P.pairingIn ℤ β α` and `β ≠ α`, `β - α` is a root `α'`.
  obtain ⟨α', hα'⟩ := P.root_sub_root_mem_of_pairingIn_pos hpos hαβ.symm
  have hsum_lin : P.root α + P.root α' = P.root β := by
    rw [hα', add_sub_cancel]
  have hsum_fun : ((α : Weight K H L) : H → K) + ((α' : Weight K H L) : H → K) =
      ((β : Weight K H L) : H → K) := by
    ext x
    simpa [P, rootSystem_root_apply] using LinearMap.congr_fun hsum_lin x
  have hα'β : α' ≠ β := fun h ↦ by
    rw [h] at hsum_lin
    have h0 : P.root α = 0 :=
      add_right_cancel (by simpa using hsum_lin : P.root α + P.root β = 0 + P.root β)
    exact P.ne_zero α h0
  exact ⟨α, α', hαβ, hα'β, hsum_fun⟩

/-- In a finite-dimensional simple Lie algebra over a field of characteristic zero with a splitting
Cartan subalgebra `H` of dimension at least `2`, for every root `β : H.root` there exist roots
`α, α' : H.root` distinct from `β` with `α + α' = β` such that any nonzero root vectors
`e_α ∈ rootSpace H α` and `e_{α'} ∈ rootSpace H α'` bracket to a nonzero element of
`rootSpace H β`. -/
theorem exists_rootSpace_lie_ne_zero_of_two_le_finrank_cartan [IsSimple K L]
    (hH : 2 ≤ finrank K H) (β : H.root) :
    ∃ α α' : H.root, α ≠ β ∧ α' ≠ β ∧
      ((α : Weight K H L) : H → K) + ((α' : Weight K H L) : H → K) =
        ((β : Weight K H L) : H → K) ∧
      ∀ {e₁ e₂ : L}, e₁ ∈ rootSpace H α.val → e₁ ≠ 0 → e₂ ∈ rootSpace H α'.val → e₂ ≠ 0 →
        ⁅e₁, e₂⁆ ∈ rootSpace H β.val ∧ ⁅e₁, e₂⁆ ≠ 0 := by
  obtain ⟨α, α', hαβ, hα'β, hsum⟩ := exists_root_add_eq_of_two_le_finrank_cartan hH β
  refine ⟨α, α', hαβ, hα'β, hsum, fun {e₁ e₂} he₁ he₁0 he₂ he₂0 ↦ ?_⟩
  have hne_bot : rootSpace H ((α : Weight K H L) + (α' : Weight K H L)) ≠ ⊥ := by
    rw [hsum]
    exact β.val.genWeightSpace_ne_bot L
  refine ⟨?_, TauCeti.lie_ne_zero_of_mem_rootSpace (H.isNonZero_coe_root α)
    (H.isNonZero_coe_root α') hne_bot he₁ he₁0 he₂ he₂0⟩
  rw [← hsum]
  exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace K L H L α.val α'.val he₁ he₂

end HigherRank

end LieAlgebra.IsKilling
