module

public import PaperLib.RingTheory.StanleyDepth.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Prime Quotients, Cardinality Upper Bounds, and Freeness at Maximum Stanley Depth

Zero-module Stanley depth evaluation, the cardinality upper bound $\mathrm{sdepth}(M) \le |\sigma|$
for nontrivial $\mathbb{Z}^\sigma$-graded modules, the freeness criterion when
$\mathrm{sdepth}(M) = |\sigma|$, homogeneous support of Stanley spaces, and exact Stanley depth
evaluations on monomial prime quotients $S / P_A$, $S$, and $K$.

## Main declarations

- `MvPolynomial.stanleyDepth_of_subsingleton`, `MvPolynomial.stanleyDepth_le_card`,
  `MvPolynomial.module_free_of_card_le_stanleyDepth`,
  `MvPolynomial.module_free_of_stanleyDepth_eq_card`: zero-module evaluation, upper bound
  $\mathrm{sdepth}(M) \le |\sigma|$, and freeness when $\mathrm{sdepth}(M) = |\sigma|$.
- `MvPolynomial.exists_monomial_of_decompose_stanleyEval_ne_zero`: homogeneous support of a Stanley
  space `m · K[Z]`.
- `MvPolynomial.isStanleyDecomposition_coordVarIdeal_quotient`,
  `MvPolynomial.stanleyDepth_coordVarIdeal_quotient`, `MvPolynomial.stanleyDepth_self`,
  `MvPolynomial.stanleyDepth_quotient_coordVarIdeal_univ`: canonical 1-piece Stanley decomposition
  and exact evaluations $\mathrm{sdepth}(S / P_A) = |\sigma \setminus A|$,
  $\mathrm{sdepth}(S) = |\sigma|$, and $\mathrm{sdepth}(K) = 0$.
-/

@[expose] public section

open DirectSum
open scoped Pointwise

namespace MvPolynomial

/-! ### 1. Cardinality upper bound and freeness at maximum Stanley depth -/

/-- On a zero module `[Subsingleton N]`, the empty Stanley decomposition has Stanley depth `⊤`. -/
@[simp, grind =]
theorem stanleyDepth_of_subsingleton {R σ N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] [Module (MvPolynomial σ R) N]
    [IsScalarTower R (MvPolynomial σ R) N] [Subsingleton N]
    (ℳ : (σ →₀ ℤ) → Submodule R N) :
    stanleyDepth ℳ = ⊤ := by
  rw [eq_top_iff, ← decompStanleyDepth_zero (Fin.elim0 : Fin 0 → Finset σ)]
  refine decompStanleyDepth_le_stanleyDepth (m := Fin.elim0) ⟨fun i ↦ i.elim0, ?_⟩
  exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (by simp) (Subsingleton.elim _ _)

section Freeness

variable {K σ M : Type*} [Field K]
  [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
  [IsScalarTower K (MvPolynomial σ K) M]

/-- On a nontrivial module, every Stanley decomposition has `decompStanleyDepth Z ≤ |σ|`. -/
theorem decompStanleyDepth_le_card [Nontrivial M] [Fintype σ]
    {ℳ : (σ →₀ ℤ) → Submodule K M} {r : ℕ} {m : Fin r → M} {Z : Fin r → Finset σ}
    (hD : IsStanleyDecomposition ℳ m Z) :
    decompStanleyDepth Z ≤ (Fintype.card σ : ℕ∞) := by
  cases r with
  | zero =>
    exfalso
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    have htop := hD.2.submodule_iSup_eq_top
    have hx_mem : x ∈ (⨆ i : Fin 0, stanleySubspace K (m i) (Z i)) := by
      rw [htop]; trivial
    rw [iSup_of_empty, Submodule.mem_bot] at hx_mem
    exact hx hx_mem
  | succ r' =>
    exact (iInf_le _ (0 : Fin (r' + 1))).trans (Nat.cast_le.mpr (Finset.card_le_univ (Z 0)))

/-- On a nontrivial module, `stanleyDepth ℳ ≤ |σ|`. -/
theorem stanleyDepth_le_card [Nontrivial M] [Fintype σ]
    (ℳ : (σ →₀ ℤ) → Submodule K M) :
    stanleyDepth ℳ ≤ (Fintype.card σ : ℕ∞) := by
  refine sSup_le ?_
  rintro _ ⟨r, m, Z, hD, rfl⟩
  exact decompStanleyDepth_le_card hD

private lemma smul_eq_zero_of_isStanleyGenerator_univ [Fintype σ]
    {ℳ : (σ →₀ ℤ) → Submodule K M} {m : M} {Z : Finset σ}
    (hm : IsStanleyGenerator ℳ m Z) (hZ : Z = Finset.univ)
    {f : MvPolynomial σ K} (hf : f • m = 0) : f = 0 := by
  subst hZ
  let U : Finset σ := Finset.univ
  let e : ↥U ≃ σ :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp : (Subtype.val : ↥U → σ) ∘ e.symm = id := rfl
  have hev : stanleyEval K m U (rename e.symm f) = stanleyEval K m U 0 := by
    rw [stanleyEval_apply, rename_rename, hcomp, rename_id, AlgHom.id_apply, hf, map_zero]
  have hren0 := hm.2 hev
  have hcomp' : e ∘ e.symm = id := by ext x; rfl
  have := congrArg (rename e) hren0
  rwa [rename_rename, hcomp', rename_id, map_zero] at this

private lemma module_free_of_isEmpty [IsEmpty σ] :
    Module.Free (MvPolynomial σ K) M := by
  let bK : Module.Basis (Module.Basis.ofVectorSpaceIndex K M) K M :=
    Module.Basis.ofVectorSpace K M
  have heqC : ∀ p : MvPolynomial σ K, p = C (p.coeff 0) := fun p ↦ eq_C_of_isEmpty p
  let reprS : M →ₗ[MvPolynomial σ K]
      (Module.Basis.ofVectorSpaceIndex K M →₀ MvPolynomial σ K) :=
    { toFun := fun x ↦ (bK.repr x).mapRange C (map_zero C)
      map_add' := fun x y ↦ Finsupp.ext fun i ↦ by simp [Finsupp.mapRange_apply]
      map_smul' := fun p x ↦ Finsupp.ext fun i ↦ by
        rw [heqC p, ← algebraMap_eq, algebraMap_smul, map_smul, RingHom.id_apply,
          _root_.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
          _root_.smul_apply, smul_eq_mul, ← map_mul, algebraMap_eq] }
  have hbij : Function.Bijective reprS := by
    refine ⟨fun x y hxy ↦ bK.repr.injective ?_, fun c ↦ ?_⟩
    · ext i
      have hi := congrArg (fun f ↦ (f i).coeff 0) hxy
      simpa [reprS, Finsupp.mapRange_apply] using hi
    · refine ⟨bK.repr.symm (c.mapRange (fun p ↦ p.coeff 0) (by simp)), Finsupp.ext fun i ↦ ?_⟩
      simp only [reprS, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.apply_symm_apply,
        Finsupp.mapRange_apply]
      exact (heqC (c i)).symm
  exact Module.Free.of_basis (Module.Basis.ofRepr (LinearEquiv.ofBijective reprS hbij))

/-- If a $\mathbb{Z}^\sigma$-graded module `(M, ℳ)` over $S = K[x_i : i \in \sigma]$ satisfies
$|\sigma| \le \mathrm{sdepth}(M)$, then `M` is a free `S`-module. -/
theorem module_free_of_card_le_stanleyDepth [Fintype σ]
    {ℳ : (σ →₀ ℤ) → Submodule K M} (h : (Fintype.card σ : ℕ∞) ≤ stanleyDepth ℳ) :
    Module.Free (MvPolynomial σ K) M := by
  by_cases hsub : Subsingleton M
  · exact Module.Free.of_subsingleton (MvPolynomial σ K) M
  · rw [not_subsingleton_iff_nontrivial] at hsub
    by_cases hemp : IsEmpty σ
    · exact module_free_of_isEmpty
    · rw [not_isEmpty_iff] at hemp
      have hpos : 0 < Fintype.card σ := Fintype.card_pos
      have heq : stanleyDepth ℳ = (Fintype.card σ : ℕ∞) :=
        le_antisymm (stanleyDepth_le_card ℳ) h
      have hex : ∃ (r : ℕ) (m : Fin r → M) (Z : Fin r → Finset σ),
          IsStanleyDecomposition ℳ m Z ∧ decompStanleyDepth Z = (Fintype.card σ : ℕ∞) := by
        by_contra! hno
        have hle : stanleyDepth ℳ ≤ ((Fintype.card σ - 1 : ℕ) : ℕ∞) := by
          refine sSup_le ?_
          rintro _ ⟨r, m, Z, hD, rfl⟩
          have hlt_card : decompStanleyDepth Z < (Fintype.card σ : ℕ∞) :=
            lt_of_le_of_ne (decompStanleyDepth_le_card hD) (hno r m Z hD)
          cases hZ : decompStanleyDepth Z with
          | top => rw [hZ] at hlt_card; exact absurd hlt_card not_top_lt
          | coe k =>
            rw [hZ, Nat.cast_lt] at hlt_card
            exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt hlt_card)
        rw [heq, Nat.cast_le] at hle
        omega
      obtain ⟨r, m, Z, hD, hZeq⟩ := hex
      have hZuniv : ∀ i : Fin r, Z i = Finset.univ := fun i ↦ by
        apply Finset.eq_univ_of_card
        refine le_antisymm (Finset.card_le_univ (Z i)) ((Nat.cast_le (α := ℕ∞)).mp ?_)
        rw [← hZeq]
        exact iInf_le (fun j : Fin r ↦ ((Z j).card : ℕ∞)) i
      let bMap : (Fin r →₀ MvPolynomial σ K) →ₗ[MvPolynomial σ K] M :=
        Finsupp.linearCombination (MvPolynomial σ K) m
      have hb_bij : Function.Bijective bMap := by
        refine ⟨?_, fun x ↦ ?_⟩
        · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
          intro c hc
          rw [LinearMap.mem_ker] at hc
          have hsum0 : ∑ i : Fin r, c i • m i = 0 := by
            simpa [bMap, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hc
          have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero
            (fun i : Fin r ↦ stanleySubspace K (m i) (Z i))).mp
            hD.2.submodule_iSupIndep Finset.univ (fun i ↦ c i • m i)
            (fun i _ ↦ by
              rw [hZuniv i, stanleySubspace_univ, Submodule.restrictScalars_mem]
              exact Submodule.smul_mem _ (c i) (Submodule.subset_span (Set.mem_singleton _)))
            hsum0
          exact Finsupp.ext fun i ↦ smul_eq_zero_of_isStanleyGenerator_univ (hD.1 i) (hZuniv i)
            (hind i (Finset.mem_univ i))
        · have hx : x ∈ ⨆ i : Fin r, stanleySubspace K (m i) (Z i) := by
            rw [hD.2.submodule_iSup_eq_top]; trivial
          obtain ⟨v, hv, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ x).mp hx
          have hspan : ∀ i : Fin r, ∃ p : MvPolynomial σ K, p • m i = v i := by
            intro i
            have hvi := hv i
            rw [hZuniv i, stanleySubspace_univ, Submodule.restrictScalars_mem,
              Submodule.mem_span_singleton] at hvi
            exact hvi
          choose p hp using hspan
          refine ⟨Finsupp.equivFunOnFinite.symm p, ?_⟩
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          simpa [bMap, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using
            Finset.sum_congr rfl fun i _ ↦ hp i
      exact Module.Free.of_basis (Module.Basis.ofRepr (LinearEquiv.ofBijective bMap hb_bij).symm)

/-- If `stanleyDepth ℳ = Fintype.card σ`, then `M` is free over `MvPolynomial σ K`. -/
theorem module_free_of_stanleyDepth_eq_card [Fintype σ]
    {ℳ : (σ →₀ ℤ) → Submodule K M} (h : stanleyDepth ℳ = (Fintype.card σ : ℕ∞)) :
    Module.Free (MvPolynomial σ K) M :=
  module_free_of_card_le_stanleyDepth h.ge

end Freeness

/-! ### 2. Homogeneous support of Stanley spaces and Stanley depth of $S / P_A$ -/

section MonomialPrimeQuotient

variable {K σ : Type*} [Field K]

/-- If `m ∈ ℳ a` and `(DirectSum.decompose ℳ (stanleyEval K m Z f) b : M) ≠ 0`, then `a j ≤ b j`
for every coordinate `j : σ` and `(b - a)` lies in the `Z`-supported nonnegative cone. -/
theorem exists_monomial_of_decompose_stanleyEval_ne_zero [DecidableEq (σ →₀ ℤ)] {M : Type*}
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M]
    {ℳ : (σ →₀ ℤ) → Submodule K M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (multigradedPiece K σ) ℳ] {a b : σ →₀ ℤ} {m : M} (hm : m ∈ ℳ a)
    {Z : Finset σ} {f : MvPolynomial ↥Z K}
    (hne : (DirectSum.decompose ℳ (stanleyEval K m Z f) b : M) ≠ 0) :
    ∃ β : ↥Z →₀ ℕ, f.coeff β ≠ 0 ∧
      natToIntMultigrade (β.mapDomain (Subtype.val : ↥Z → σ)) + a = b ∧
      (DirectSum.decompose ℳ (stanleyEval K m Z f) b : M) =
        f.coeff β • (monomial (β.mapDomain Subtype.val) (1 : K) • m) := by
  have hfeq : f = ∑ γ ∈ f.support, monomial γ (f.coeff γ) :=
    (support_sum_monomial_coeff f).symm
  have hval : (DirectSum.decompose ℳ (stanleyEval K m Z f) b : M) =
      ∑ γ ∈ f.support,
        multigradeProj ℳ b (f.coeff γ • (monomial (γ.mapDomain Subtype.val) (1 : K) • m)) := by
    rw [← multigradeProj_def ℳ b]
    conv_lhs => rw [hfeq]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [stanleyEval_monomial]
  rw [hval] at hne ⊢
  obtain ⟨β, hβ_supp, hβ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hmem : ∀ γ : ↥Z →₀ ℕ,
      f.coeff γ • (monomial (γ.mapDomain Subtype.val) (1 : K) • m) ∈
        ℳ (natToIntMultigrade (γ.mapDomain Subtype.val) + a) := by
    intro γ
    refine Submodule.smul_mem _ _ ?_
    change _ ∈ ℳ (natToIntMultigrade (γ.mapDomain Subtype.val) +ᵥ a)
    exact SetLike.GradedSMul.smul_mem (monomial_mem_multigradedPiece _ _) hm
  have hβ_deg : natToIntMultigrade (β.mapDomain (Subtype.val : ↥Z → σ)) + a = b := by
    by_contra hne_deg
    exact hβ_ne (multigradeProj_of_mem_ne ℳ (hmem β) hne_deg)
  refine ⟨β, mem_support_iff.mp hβ_supp, hβ_deg, ?_⟩
  rw [Finset.sum_eq_single β]
  · exact multigradeProj_of_mem_same ℳ (hβ_deg ▸ hmem β)
  · intro γ _ hγβ
    have hne_γ : natToIntMultigrade (γ.mapDomain (Subtype.val : ↥Z → σ)) + a ≠ b := by
      intro heq
      apply hγβ
      exact Finsupp.mapDomain_injective Subtype.val_injective
        (natToIntMultigrade_injective (add_right_cancel (heq.trans hβ_deg.symm)))
    exact multigradeProj_of_mem_ne ℳ (hmem γ) hne_γ
  · intro hnot
    exact absurd hβ_supp hnot

/-- Canonical 1-piece Stanley decomposition `1 · K[σ \ A]` of
`MvPolynomial σ K ⧸ coordVarIdeal K A`. -/
theorem isStanleyDecomposition_coordVarIdeal_quotient [Fintype σ] (A : Set σ)
    [DecidablePred (· ∈ A)] :
    IsStanleyDecomposition
      (quotientMultigradedPiece (multigradedPiece K σ)
        (coordVarIdeal K A : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
      (fun _ : Fin 1 ↦
        (Submodule.Quotient.mk (1 : MvPolynomial σ K) :
          MvPolynomial σ K ⧸
            (coordVarIdeal K A : Submodule (MvPolynomial σ K) (MvPolynomial σ K))))
      (fun _ : Fin 1 ↦ Finset.univ.filter fun i ↦ i ∉ A) := by
  classical
  let P : Ideal (MvPolynomial σ K) := coordVarIdeal K A
  let PSub : Submodule (MvPolynomial σ K) (MvPolynomial σ K) := P
  let 𝒬 := quotientMultigradedPiece (multigradedPiece K σ) PSub
  let Z₀ : Finset σ := Finset.univ.filter fun i ↦ i ∉ A
  let ρ : MvPolynomial σ K →ₐ[K] MvPolynomial ↥Z₀ K :=
    aeval fun i : σ ↦ if hi : i ∈ Z₀ then X ⟨i, hi⟩ else 0
  have hρ_comp : ρ.comp (rename (Subtype.val : ↥Z₀ → σ)) = AlgHom.id K _ :=
    algHom_ext fun ⟨i, hi⟩ ↦ by simp [ρ, hi]
  have hP_le_ker : P ≤ RingHom.ker ρ.toRingHom := by
    change coordVarIdeal K A ≤ RingHom.ker ρ.toRingHom
    rw [coordVarIdeal_def K A, Ideal.span_le]
    rintro _ ⟨i, hiA, rfl⟩
    have hiZ : i ∉ Z₀ := by simp [Z₀, hiA]
    change ρ (X i) = 0; simp [ρ, hiZ]
  have hsub_mem : ∀ f : MvPolynomial σ K,
      f - rename (Subtype.val : ↥Z₀ → σ) (ρ f) ∈ P := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => simp [ρ]
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]; exact P.add_mem hp hq
    | mul_X p i ih =>
      by_cases hiZ : i ∈ Z₀
      · have hX : rename (Subtype.val : ↥Z₀ → σ) (ρ (X i)) = X i := by simp [ρ, hiZ]
        rw [map_mul, map_mul, hX, ← sub_mul]; exact P.mul_mem_right (X i) ih
      · have hiA : i ∈ A := by simpa [Z₀] using hiZ
        have hX0 : ρ (X i) = 0 := by simp [ρ, hiZ]
        rw [map_mul, hX0, mul_zero, map_zero, sub_zero]
        have hXiP : (X i : MvPolynomial σ K) ∈ P := by
          change (X i : MvPolynomial σ K) ∈ coordVarIdeal K A
          rw [coordVarIdeal_def K A]
          exact Ideal.subset_span ⟨i, hiA, rfl⟩
        exact P.mul_mem_left p hXiP
  have h1_mem0 : (Submodule.Quotient.mk (1 : MvPolynomial σ K) : MvPolynomial σ K ⧸ PSub) ∈ 𝒬 0 :=
    mk_mem_quotientMultigradedPiece _
      (by simpa using monomial_mem_multigradedPiece (0 : σ →₀ ℕ) (1 : K))
  have hgen : IsStanleyGenerator 𝒬
      (Submodule.Quotient.mk (1 : MvPolynomial σ K) : MvPolynomial σ K ⧸ PSub) Z₀ := by
    refine ⟨⟨0, h1_mem0⟩, ?_⟩
    intro f g hfg
    simp only [stanleyEval_apply] at hfg
    change Submodule.Quotient.mk (rename Subtype.val f * 1) =
      Submodule.Quotient.mk (rename Subtype.val g * 1) at hfg
    rw [mul_one, mul_one] at hfg
    have hsub : rename Subtype.val f - rename Subtype.val g ∈ PSub :=
      (Submodule.Quotient.eq PSub).mp hfg
    have hker := hP_le_ker hsub
    change ρ (rename Subtype.val f - rename Subtype.val g) = 0 at hker
    have hf : ρ (rename Subtype.val f) = f := AlgHom.congr_fun hρ_comp f
    have hg : ρ (rename Subtype.val g) = g := AlgHom.congr_fun hρ_comp g
    rwa [map_sub, hf, hg, sub_eq_zero] at hker
  refine ⟨fun _ ↦ hgen, DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v _ hv0 i hi
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hs : s = {0} := by ext j; rw [Subsingleton.elim j 0]; simp [hi]
    subst hs
    simpa using hv0
  · rw [eq_top_iff]
    intro q _
    induction q using Submodule.Quotient.induction_on with | H f => ?_
    refine Submodule.mem_iSup_of_mem (0 : Fin 1) ⟨ρ f, ?_⟩
    change Submodule.Quotient.mk (rename Subtype.val (ρ f) * 1) = Submodule.Quotient.mk f
    rw [mul_one, Submodule.Quotient.eq PSub]
    simpa [PSub] using P.neg_mem (hsub_mem f)

/-- For every subset `A : Set σ`, the monomial prime quotient `MvPolynomial σ K ⧸ coordVarIdeal K A`
has Stanley depth equal to `Set.ncard Aᶜ`. -/
theorem stanleyDepth_coordVarIdeal_quotient [Finite σ] (A : Set σ) :
    stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ)
      (coordVarIdeal K A : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) =
    (Set.ncard Aᶜ : ℕ∞) := by
  cases nonempty_fintype σ
  classical
  let P : Ideal (MvPolynomial σ K) := coordVarIdeal K A
  let PSub : Submodule (MvPolynomial σ K) (MvPolynomial σ K) := P
  let 𝒬 := quotientMultigradedPiece (multigradedPiece K σ) PSub
  let Z₀ : Finset σ := Finset.univ.filter fun i ↦ i ∉ A
  have hncard : Set.ncard Aᶜ = Z₀.card := by
    rw [← Set.ncard_coe_finset Z₀]
    congr 1; ext i; simp [Z₀]
  rw [hncard]
  have hP_hom : PSub.IsHomogeneous (multigradedPiece K σ) :=
    (isMonomialIdeal_coordVarIdeal K A).isHomogeneous_multigradedPiece
  let _ : DirectSum.Decomposition 𝒬 := quotientDecomposition hP_hom
  have hD₀ := isStanleyDecomposition_coordVarIdeal_quotient (K := K) A
  have h1_ne : (Submodule.Quotient.mk (1 : MvPolynomial σ K) : MvPolynomial σ K ⧸ PSub) ≠ 0 :=
    (hD₀.1 0).ne_zero
  have h1_mem0 :
      (Submodule.Quotient.mk (1 : MvPolynomial σ K) : MvPolynomial σ K ⧸ PSub) ∈ 𝒬 0 :=
    mk_mem_quotientMultigradedPiece _
      (by simpa using monomial_mem_multigradedPiece (0 : σ →₀ ℕ) (1 : K))
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨r, m, Z, hD, rfl⟩
    have hmem_top : (Submodule.Quotient.mk (1 : MvPolynomial σ K) : MvPolynomial σ K ⧸ PSub) ∈
        ⨆ i : Fin r, stanleySubspace K (m i) (Z i) := by
      rw [hD.2.submodule_iSup_eq_top]; trivial
    obtain ⟨v, hv, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hmem_top
    have hproj0 : ∑ i ∈ v.support, (DirectSum.decompose 𝒬 (v i) 0 : MvPolynomial σ K ⧸ PSub) =
        Submodule.Quotient.mk 1 := by
      have := congrArg (multigradeProj 𝒬 0) hsum
      rw [multigradeProj_of_mem_same 𝒬 h1_mem0, Finsupp.sum, map_sum] at this
      exact this
    obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hproj0.symm ▸ h1_ne)
    obtain ⟨a, ha_m⟩ := (hD.1 i).1
    obtain ⟨f, hfv⟩ := hv i
    have hstan_ne :
        (DirectSum.decompose 𝒬 (stanleyEval K (m i) (Z i) f) 0 : MvPolynomial σ K ⧸ PSub) ≠ 0 := by
      rwa [hfv]
    obtain ⟨β, _, hβ_deg, _⟩ :=
      exists_monomial_of_decompose_stanleyEval_ne_zero (ℳ := 𝒬) ha_m hstan_ne
    have ha_nonpos : ∀ j : σ, a j ≤ 0 := fun j ↦ by
      have hj := congrArg (fun g : σ →₀ ℤ ↦ g j) hβ_deg
      simp only [_root_.add_apply, natToIntMultigrade_apply] at hj
      have h0 : (0 : σ →₀ ℤ) j = 0 := rfl
      omega
    have ha_nonneg : ∀ j : σ, 0 ≤ a j := fun j ↦ by
      by_contra! hneg
      obtain ⟨p, hp, hp_mk⟩ := (mem_quotientMultigradedPiece_iff).mp ha_m
      rw [eq_zero_of_mem_multigradedPiece_of_neg hp hneg] at hp_mk
      exact (hD.1 i).ne_zero (by simpa using hp_mk.symm)
    have ha0 : a = 0 := by ext j; exact le_antisymm (ha_nonpos j) (ha_nonneg j)
    subst ha0
    obtain ⟨p, hp0, hp_mk⟩ := (mem_quotientMultigradedPiece_iff).mp ha_m
    let c₀ : K := p.coeff 0
    have hp_eq : p = C c₀ := by
      have hmon : p = monomial 0 c₀ :=
        eq_monomial_of_mem_multigradedPiece (by simpa using hp0)
      rw [hmon, monomial_zero']
    have hm_eq : m i = c₀ •
        (Submodule.Quotient.mk (1 : MvPolynomial σ K) : MvPolynomial σ K ⧸ PSub) := by
      rw [← hp_mk, hp_eq, ← mul_one (C c₀), ← algebraMap_eq, ← smul_eq_mul,
        Submodule.Quotient.mk_smul, algebraMap_smul]
    have hZ_sub : Z i ⊆ Z₀ := by
      intro k hkZ
      simp only [Z₀, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hkA
      have hkP : (X k : MvPolynomial σ K) ∈ PSub := by
        change (X k : MvPolynomial σ K) ∈ coordVarIdeal K A
        rw [coordVarIdeal_def K A]
        exact Ideal.subset_span ⟨k, hkA, rfl⟩
      have hk0 : (X k : MvPolynomial σ K) • m i = 0 := by
        rw [hm_eq, smul_comm, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
          (Submodule.Quotient.mk_eq_zero PSub).mpr hkP, smul_zero]
      exact (hD.1 i).notMem_of_smul_eq_zero hk0 hkZ
    exact (iInf_le _ i).trans (Nat.cast_le.mpr (Finset.card_le_card hZ_sub))
  · simpa [decompStanleyDepth_singleton] using decompStanleyDepth_le_stanleyDepth hD₀

/-- The polynomial ring `MvPolynomial σ K` itself has Stanley depth `Fintype.card σ`. -/
@[simp, grind =]
theorem stanleyDepth_self [Fintype σ] :
    stanleyDepth (multigradedPiece K σ) = (Fintype.card σ : ℕ∞) := by
  let P : Ideal (MvPolynomial σ K) := coordVarIdeal K (∅ : Set σ)
  let PSub : Submodule (MvPolynomial σ K) (MvPolynomial σ K) := P
  have hP0 : PSub = ⊥ := by simp [PSub, P]
  let e : MvPolynomial σ K ≃ₗ[MvPolynomial σ K] MvPolynomial σ K ⧸ PSub :=
    (Submodule.quotEquivOfEqBot PSub hP0).symm
  have he : ∀ a (f : MvPolynomial σ K),
      f ∈ multigradedPiece K σ a ↔
        e f ∈ quotientMultigradedPiece (multigradedPiece K σ) PSub a := by
    intro a f
    refine ⟨fun hf ↦ ⟨f, hf, rfl⟩, ?_⟩
    rintro ⟨g, hg, hgf⟩
    have hsub : g - f ∈ PSub := (Submodule.Quotient.eq PSub).mp hgf
    rw [hP0, Submodule.mem_bot, sub_eq_zero] at hsub
    rwa [← hsub]
  rw [stanleyDepth_congr e he, stanleyDepth_coordVarIdeal_quotient (∅ : Set σ)]
  simp [Set.ncard_univ, Nat.card_eq_fintype_card]

/-- The residue field `MvPolynomial σ K ⧸ coordVarIdeal K Set.univ` has Stanley depth `0`. -/
@[simp, grind =]
theorem stanleyDepth_quotient_coordVarIdeal_univ [Finite σ] :
    stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ)
      (coordVarIdeal K (Set.univ : Set σ) :
        Submodule (MvPolynomial σ K) (MvPolynomial σ K))) = 0 := by
  rw [stanleyDepth_coordVarIdeal_quotient (Set.univ : Set σ)]
  simp

end MonomialPrimeQuotient

end MvPolynomial
