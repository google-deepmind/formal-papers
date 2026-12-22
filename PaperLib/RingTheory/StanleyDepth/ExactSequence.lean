module

public import PaperLib.RingTheory.StanleyDepth.Freeness

/-!
# Short Exact Sequences, Filtrations, and Noetherian Existence of Stanley Decompositions

Behavior of Stanley depth along short exact sequences and ascending homogeneous filtrations of
$\mathbb{Z}^\sigma$-graded $S$-modules, together with Noetherian existence of Stanley
decompositions and attainment of optimal Stanley depth on finitely generated modules.

## Main declarations

- `MvPolynomial.exists_homogeneous_lift_of_surjective`: homogeneous lifting along degree-preserving
  surjective linear maps.
- `MvPolynomial.IsStanleyDecomposition.of_exact`, `MvPolynomial.min_stanleyDepth_le_of_exact`,
  `MvPolynomial.stanleyDepth_sub_le_of_lt_right`: Stanley decompositions and Stanley depth bounds
  along short exact sequences `0 → U → M → N → 0`.
- `MvPolynomial.inf_quotient_stanleyDepth_le_of_filtration`: Stanley depth bound along ascending
  chains of homogeneous submodules.
- `MvPolynomial.exists_isStanleyDecomposition`,
  `MvPolynomial.exists_isStanleyDecomposition_eq_stanleyDepth`: Noetherian existence and attainment
  of `stanleyDepth` on finitely generated $\mathbb{Z}^\sigma$-graded modules.
-/

@[expose] public section

open DirectSum

namespace MvPolynomial

/-! ### 1. Lifting Stanley decompositions across short exact sequences -/

section ShortExact

variable {K σ M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
  [IsScalarTower K (MvPolynomial σ K) M]
  [AddCommGroup N] [Module K N] [Module (MvPolynomial σ K) N]
  [IsScalarTower K (MvPolynomial σ K) N]

omit [IsScalarTower K (MvPolynomial σ K) M] [IsScalarTower K (MvPolynomial σ K) N] in
/-- Surjective degree-preserving linear maps lift homogeneous elements to homogeneous elements of
the same multidegree. -/
theorem exists_homogeneous_lift_of_surjective [DecidableEq (σ →₀ ℤ)]
    {ℳ : (σ →₀ ℤ) → Submodule K M} [DirectSum.Decomposition ℳ]
    {𝒩 : (σ →₀ ℤ) → Submodule K N} [DirectSum.Decomposition 𝒩]
    {g : M →ₗ[MvPolynomial σ K] N} (hg_surj : Function.Surjective g)
    (hg_hom : ∀ a x, x ∈ ℳ a → g x ∈ 𝒩 a) {a : σ →₀ ℤ} {y : N} (hy : y ∈ 𝒩 a) :
    ∃ x ∈ ℳ a, g x = y := by
  obtain ⟨z, rfl⟩ := hg_surj y
  refine ⟨(DirectSum.decompose ℳ z a : M), (DirectSum.decompose ℳ z a).property, ?_⟩
  have hshift := DirectSum.map_decompose_shift ℳ 𝒩 g.toAddMonoidHom id Function.injective_id
    hg_hom a z
  simpa [DirectSum.decompose_of_mem_same 𝒩 hy] using hshift

private lemma iSupIndep_of_exact {U : Type*}
    [AddCommGroup U] [Module K U] [Module (MvPolynomial σ K) U]
    [IsScalarTower K (MvPolynomial σ K) U]
    {𝒰 : (σ →₀ ℤ) → Submodule K U} {𝒩 : (σ →₀ ℤ) → Submodule K N}
    {f : U →ₗ[MvPolynomial σ K] M} {g : M →ₗ[MvPolynomial σ K] N}
    (hf_inj : Function.Injective f) (hexact : Function.Exact f g)
    {r₁ r₂ : ℕ} {mU : Fin r₁ → U} {ZU : Fin r₁ → Finset σ}
    {mN : Fin r₂ → N} {mN' : Fin r₂ → M} {ZN : Fin r₂ → Finset σ}
    (hDU : IsStanleyDecomposition 𝒰 mU ZU) (hDN : IsStanleyDecomposition 𝒩 mN ZN)
    (hmN'_lift : ∀ j : Fin r₂, g (mN' j) = mN j) :
    iSupIndep fun idx : Fin (r₁ + r₂) ↦
      stanleySubspace K
        (Fin.addCases (motive := fun _ ↦ M) (fun i ↦ f (mU i)) mN' idx)
        (Fin.addCases (motive := fun _ ↦ Finset σ) ZU ZN idx) := by
  let mComb : Fin (r₁ + r₂) → M :=
    Fin.addCases (motive := fun _ ↦ M) (fun i ↦ f (mU i)) mN'
  let ZComb : Fin (r₁ + r₂) → Finset σ :=
    Fin.addCases (motive := fun _ ↦ Finset σ) ZU ZN
  have hf_eval : ∀ (i : Fin r₁) (p : MvPolynomial ↥(ZU i) K),
      stanleyEval K (f (mU i)) (ZU i) p = f (stanleyEval K (mU i) (ZU i) p) := fun i p ↦ by
    simp [stanleyEval_apply]
  have hg_eval : ∀ (j : Fin r₂) (q : MvPolynomial ↥(ZN j) K),
      g (stanleyEval K (mN' j) (ZN j) q) = stanleyEval K (mN j) (ZN j) q := fun j q ↦ by
    simp [stanleyEval_apply, hmN'_lift j]
  change iSupIndep fun idx : Fin (r₁ + r₂) ↦ stanleySubspace K (mComb idx) (ZComb idx)
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero
    (fun idx : Fin (r₁ + r₂) ↦ stanleySubspace K (mComb idx) (ZComb idx))]
  intro s v hv hv0 idx hidx
  let vN : Fin r₂ → M := fun j ↦ if Fin.natAdd r₁ j ∈ s then v (Fin.natAdd r₁ j) else 0
  let vU : Fin r₁ → M := fun i ↦ if Fin.castAdd r₂ i ∈ s then v (Fin.castAdd r₂ i) else 0
  have hsplit : ∑ i : Fin r₁, vU i + ∑ j : Fin r₂, vN j = 0 := by
    have huniv : ∑ k : Fin (r₁ + r₂), (if k ∈ s then v k else 0) = ∑ k ∈ s, v k := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [← hv0, ← huniv, Fin.sum_univ_add]
  have hvU_ker : ∀ i : Fin r₁, g (vU i) = 0 := by
    intro i
    dsimp only [vU]
    split_ifs with his
    · have hmem := hv (Fin.castAdd r₂ i) his
      simp only [mComb, ZComb, Fin.addCases_left, mem_stanleySubspace_iff] at hmem
      rcases hmem with ⟨p, hp⟩
      rw [← hp, ← map_smul, hexact.apply_apply_eq_zero]
    · simp
  have hg_sumN : ∑ j : Fin r₂, g (vN j) = 0 := by
    have := congrArg g hsplit
    rw [map_add, map_sum, map_sum, Finset.sum_eq_zero fun i _ ↦ hvU_ker i, zero_add,
      map_zero] at this
    exact this
  have hvN_zero : ∀ j : Fin r₂, vN j = 0 := by
    intro j
    dsimp only [vN]
    split_ifs with hjs
    · have hmem := hv (Fin.natAdd r₁ j) hjs
      simp only [mComb, ZComb, Fin.addCases_right] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hg_mem : ∀ k : Fin r₂, g (vN k) ∈ stanleySubspace K (mN k) (ZN k) := by
        intro k
        dsimp only [vN]
        split_ifs with hks
        · have hk := hv (Fin.natAdd r₁ k) hks
          simp only [mComb, ZComb, Fin.addCases_right] at hk
          rcases hk with ⟨qk, hqk⟩
          exact ⟨qk, by rw [← hg_eval, hqk]⟩
        · simp
      have hgj0 : g (v (Fin.natAdd r₁ j)) = 0 := by
        have := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero
          (fun k : Fin r₂ ↦ stanleySubspace K (mN k) (ZN k))).mp
          hDN.2.submodule_iSupIndep Finset.univ (fun k ↦ g (vN k))
          (fun k _ ↦ hg_mem k) hg_sumN j (Finset.mem_univ j)
        simpa [vN, hjs] using this
      have hev0 : stanleyEval K (mN j) (ZN j) q = stanleyEval K (mN j) (ZN j) 0 := by
        rw [← hg_eval, hq, hgj0, map_zero]
      have hq0 := (hDN.1 j).2 hev0
      rw [← hq, hq0, map_zero]
    · rfl
  have hsumU0 : ∑ i : Fin r₁, vU i = 0 := by
    rw [Finset.sum_eq_zero fun j _ ↦ hvN_zero j, add_zero] at hsplit
    exact hsplit
  have hvU_zero : ∀ i : Fin r₁, vU i = 0 := by
    have hw : ∀ i : Fin r₁,
        ∃ u_i ∈ stanleySubspace K (mU i) (ZU i), f u_i = vU i := by
      intro i
      dsimp only [vU]
      split_ifs with his
      · have hi := hv (Fin.castAdd r₂ i) his
        simp only [mComb, ZComb, Fin.addCases_left] at hi
        rcases hi with ⟨p, hp⟩
        exact ⟨stanleyEval K (mU i) (ZU i) p, ⟨p, rfl⟩, by rw [← hf_eval, hp]⟩
      · exact ⟨0, Submodule.zero_mem _, map_zero f⟩
    choose u hu_mem hu_eq using hw
    have hsum_u : ∑ i : Fin r₁, u i = 0 := hf_inj <| by
      rw [map_sum, map_zero]
      simpa [hu_eq] using hsumU0
    intro i
    have hui0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero
      (fun k : Fin r₁ ↦ stanleySubspace K (mU k) (ZU k))).mp
      hDU.2.submodule_iSupIndep Finset.univ u (fun k _ ↦ hu_mem k) hsum_u i (Finset.mem_univ i)
    rw [← hu_eq i, hui0, map_zero]
  refine Fin.addCases (motive := fun k ↦ k ∈ s → v k = 0) (fun i hi ↦ ?_) (fun j hj ↦ ?_) idx hidx
  · have := hvU_zero i; simpa [vU, hi] using this
  · have := hvN_zero j; simpa [vN, hj] using this

/-- Explicit construction lifting Stanley decompositions `(mU, ZU)` of `U` and `(mN, ZN)` of `N`
across a short exact sequence `0 → U →[f] M →[g] N → 0`. -/
theorem IsStanleyDecomposition.of_exact {U : Type*}
    [AddCommGroup U] [Module K U] [Module (MvPolynomial σ K) U]
    [IsScalarTower K (MvPolynomial σ K) U]
    {𝒰 : (σ →₀ ℤ) → Submodule K U} {ℳ : (σ →₀ ℤ) → Submodule K M}
    {𝒩 : (σ →₀ ℤ) → Submodule K N}
    {f : U →ₗ[MvPolynomial σ K] M} {g : M →ₗ[MvPolynomial σ K] N}
    (hf_inj : Function.Injective f) (hexact : Function.Exact f g)
    (hf_hom : ∀ a u, u ∈ 𝒰 a → f u ∈ ℳ a)
    {r₁ r₂ : ℕ} {mU : Fin r₁ → U} {ZU : Fin r₁ → Finset σ}
    {mN : Fin r₂ → N} {mN' : Fin r₂ → M} {ZN : Fin r₂ → Finset σ}
    (hDU : IsStanleyDecomposition 𝒰 mU ZU) (hDN : IsStanleyDecomposition 𝒩 mN ZN)
    (hmN'_hom : ∀ j : Fin r₂, ∃ a : σ →₀ ℤ, mN' j ∈ ℳ a)
    (hmN'_lift : ∀ j : Fin r₂, g (mN' j) = mN j) :
    IsStanleyDecomposition ℳ
      (Fin.addCases (motive := fun _ ↦ M) (fun i ↦ f (mU i)) mN')
      (Fin.addCases (motive := fun _ ↦ Finset σ) ZU ZN) ∧
      decompStanleyDepth (Fin.addCases (motive := fun _ ↦ Finset σ) ZU ZN) =
        min (decompStanleyDepth ZU) (decompStanleyDepth ZN) := by
  let mComb : Fin (r₁ + r₂) → M :=
    Fin.addCases (motive := fun _ ↦ M) (fun i ↦ f (mU i)) mN'
  let ZComb : Fin (r₁ + r₂) → Finset σ :=
    Fin.addCases (motive := fun _ ↦ Finset σ) ZU ZN
  have hf_eval : ∀ (i : Fin r₁) (p : MvPolynomial ↥(ZU i) K),
      stanleyEval K (f (mU i)) (ZU i) p = f (stanleyEval K (mU i) (ZU i) p) := fun i p ↦ by
    simp [stanleyEval_apply]
  have hg_eval : ∀ (j : Fin r₂) (q : MvPolynomial ↥(ZN j) K),
      g (stanleyEval K (mN' j) (ZN j) q) = stanleyEval K (mN j) (ZN j) q := fun j q ↦ by
    simp [stanleyEval_apply, hmN'_lift j]
  refine ⟨⟨?_, DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_of_exact hf_inj hexact hDU hDN hmN'_lift) ?_⟩, ?_⟩
  · intro idx
    refine Fin.addCases
      (motive := fun k ↦ IsStanleyGenerator ℳ (mComb k) (ZComb k))
      (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [mComb, ZComb, Fin.addCases_left]
      obtain ⟨a, ha⟩ := (hDU.1 i).1
      refine ⟨⟨a, hf_hom a (mU i) ha⟩, fun p q hpq ↦ (hDU.1 i).2 (hf_inj ?_)⟩
      rwa [← hf_eval, ← hf_eval]
    · simp only [mComb, ZComb, Fin.addCases_right]
      refine ⟨hmN'_hom j, fun p q hpq ↦ (hDN.1 j).2 ?_⟩
      rw [← hg_eval, ← hg_eval, hpq]
  · rw [eq_top_iff]
    intro x _
    have hgx : g x ∈ ⨆ j : Fin r₂, stanleySubspace K (mN j) (ZN j) := by
      rw [hDN.2.submodule_iSup_eq_top]; trivial
    obtain ⟨wN, hwN, hgx_eq⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ (g x)).mp hgx
    have hqN : ∀ j : Fin r₂, ∃ q : MvPolynomial ↥(ZN j) K,
        stanleyEval K (mN j) (ZN j) q = wN j := fun j ↦ hwN j
    choose qN hqN_eq using hqN
    let xN : M := ∑ j ∈ wN.support, stanleyEval K (mN' j) (ZN j) (qN j)
    have hxN_mem : xN ∈ ⨆ idx : Fin (r₁ + r₂), stanleySubspace K (mComb idx) (ZComb idx) := by
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      refine Submodule.mem_iSup_of_mem (Fin.natAdd r₁ j) ?_
      simp only [mComb, ZComb, Fin.addCases_right]
      exact ⟨qN j, rfl⟩
    have hker : g (x - xN) = 0 := by
      rw [map_sub, sub_eq_zero]
      symm
      calc
        g xN = ∑ j ∈ wN.support, g (stanleyEval K (mN' j) (ZN j) (qN j)) := map_sum g _ _
        _ = ∑ j ∈ wN.support, wN j := Finset.sum_congr rfl fun j _ ↦ by
              rw [hg_eval, hqN_eq]
        _ = g x := hgx_eq
    obtain ⟨u₀, hu₀⟩ := (hexact (x - xN)).mp hker
    have hu₀_mem : u₀ ∈ ⨆ i : Fin r₁, stanleySubspace K (mU i) (ZU i) := by
      rw [hDU.2.submodule_iSup_eq_top]; trivial
    obtain ⟨wU, hwU, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ u₀).mp hu₀_mem
    have hxU_mem : f (wU.sum fun _ y ↦ y) ∈
        ⨆ idx : Fin (r₁ + r₂), stanleySubspace K (mComb idx) (ZComb idx) := by
      rw [Finsupp.sum, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      refine Submodule.mem_iSup_of_mem (Fin.castAdd r₂ i) ?_
      simp only [mComb, ZComb, Fin.addCases_left]
      obtain ⟨p, hp⟩ := hwU i
      exact ⟨p, by simp [← hp, stanleyEval_apply]⟩
    have hsum_x : x = f (wU.sum fun _ y ↦ y) + xN := by
      rw [hu₀, sub_add_cancel]
    rw [hsum_x]
    exact Submodule.add_mem _ hxU_mem hxN_mem
  · apply le_antisymm
    · refine le_inf (le_iInf fun i ↦ ?_) (le_iInf fun j ↦ ?_)
      · simpa [ZComb, decompStanleyDepth_def] using
          iInf_le (fun idx : Fin (r₁ + r₂) ↦ ((ZComb idx).card : ℕ∞)) (Fin.castAdd r₂ i)
      · simpa [ZComb, decompStanleyDepth_def] using
          iInf_le (fun idx : Fin (r₁ + r₂) ↦ ((ZComb idx).card : ℕ∞)) (Fin.natAdd r₁ j)
    · refine le_iInf fun idx ↦
        Fin.addCases
          (motive := fun k ↦
            min (decompStanleyDepth ZU) (decompStanleyDepth ZN) ≤ ((ZComb k).card : ℕ∞))
          (fun i ↦ ?_) (fun j ↦ ?_) idx
      · simp only [ZComb, Fin.addCases_left]
        exact inf_le_left.trans (iInf_le _ i)
      · simp only [ZComb, Fin.addCases_right]
        exact inf_le_right.trans (iInf_le _ j)

/-- Short exact sequence inequality for Stanley depth: if
`0 → U →[f] M →[g] N → 0` is a short exact sequence of $\mathbb{Z}^\sigma$-graded `S`-modules,
then `min (stanleyDepth 𝒰) (stanleyDepth 𝒩) ≤ stanleyDepth ℳ`. -/
theorem min_stanleyDepth_le_of_exact [DecidableEq (σ →₀ ℤ)] {U : Type*}
    [AddCommGroup U] [Module K U] [Module (MvPolynomial σ K) U]
    [IsScalarTower K (MvPolynomial σ K) U]
    {𝒰 : (σ →₀ ℤ) → Submodule K U}
    {ℳ : (σ →₀ ℤ) → Submodule K M} [DirectSum.Decomposition ℳ]
    {𝒩 : (σ →₀ ℤ) → Submodule K N} [DirectSum.Decomposition 𝒩]
    {f : U →ₗ[MvPolynomial σ K] M} {g : M →ₗ[MvPolynomial σ K] N}
    (hf_inj : Function.Injective f) (hexact : Function.Exact f g) (hg_surj : Function.Surjective g)
    (hf_hom : ∀ a u, u ∈ 𝒰 a → f u ∈ ℳ a) (hg_hom : ∀ a x, x ∈ ℳ a → g x ∈ 𝒩 a) :
    min (stanleyDepth 𝒰) (stanleyDepth 𝒩) ≤ stanleyDepth ℳ := by
  by_contra! hlt
  rcases lt_min_iff.mp hlt with ⟨hltU, hltN⟩
  rw [stanleyDepth_def 𝒰, lt_sSup_iff] at hltU
  rw [stanleyDepth_def 𝒩, lt_sSup_iff] at hltN
  rcases hltU with ⟨_, ⟨r₁, mU, ZU, hDU, rfl⟩, hltU⟩
  rcases hltN with ⟨_, ⟨r₂, mN, ZN, hDN, rfl⟩, hltN⟩
  have hlift : ∀ j : Fin r₂, ∃ x : M, (∃ a : σ →₀ ℤ, x ∈ ℳ a) ∧ g x = mN j := by
    intro j
    obtain ⟨a, ha⟩ := (hDN.1 j).1
    obtain ⟨x, hx, hgx⟩ := exists_homogeneous_lift_of_surjective hg_surj hg_hom ha
    exact ⟨x, ⟨a, hx⟩, hgx⟩
  choose mN' hmN'_hom hmN'_lift using hlift
  obtain ⟨hDM, hdepth⟩ := hDU.of_exact hf_inj hexact hf_hom hDN hmN'_hom hmN'_lift
  have hle := decompStanleyDepth_le_stanleyDepth hDM
  rw [hdepth] at hle
  exact not_lt_of_ge hle (lt_min hltU hltN)

/-- In a short exact sequence `0 → U →[f] M →[g] N → 0` of $\mathbb{Z}^\sigma$-graded
`S`-modules, if `stanleyDepth ℳ < stanleyDepth 𝒩`, then `stanleyDepth 𝒰 ≤ stanleyDepth ℳ`. -/
theorem stanleyDepth_sub_le_of_lt_right [DecidableEq (σ →₀ ℤ)] {U : Type*}
    [AddCommGroup U] [Module K U] [Module (MvPolynomial σ K) U]
    [IsScalarTower K (MvPolynomial σ K) U]
    {𝒰 : (σ →₀ ℤ) → Submodule K U}
    {ℳ : (σ →₀ ℤ) → Submodule K M} [DirectSum.Decomposition ℳ]
    {𝒩 : (σ →₀ ℤ) → Submodule K N} [DirectSum.Decomposition 𝒩]
    {f : U →ₗ[MvPolynomial σ K] M} {g : M →ₗ[MvPolynomial σ K] N}
    (hf_inj : Function.Injective f) (hexact : Function.Exact f g) (hg_surj : Function.Surjective g)
    (hf_hom : ∀ a u, u ∈ 𝒰 a → f u ∈ ℳ a) (hg_hom : ∀ a x, x ∈ ℳ a → g x ∈ 𝒩 a)
    (hlt : stanleyDepth ℳ < stanleyDepth 𝒩) :
    stanleyDepth 𝒰 ≤ stanleyDepth ℳ := by
  by_contra! hltU
  exact not_lt_of_ge (min_stanleyDepth_le_of_exact hf_inj hexact hg_surj hf_hom hg_hom)
    (lt_min hltU hlt)

end ShortExact

/-! ### 2. Ascending homogeneous filtrations and Noetherian existence of Stanley decompositions -/

section Filtration

variable {K σ M : Type*} [Field K] [DecidableEq (σ →₀ ℤ)]
  [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]

/-- Ascending filtration bound: for any chain `⊥ = F 0 ≤ F 1 ≤ ⋯ ≤ F t = ⊤` of homogeneous
submodules of `(M, ℳ)`, `stanleyDepth ℳ` is bounded below by the minimum Stanley depth of the
successive quotients `F (j + 1) / F j`. -/
theorem inf_quotient_stanleyDepth_le_of_filtration [IsScalarTower K (MvPolynomial σ K) M]
    {ℳ : (σ →₀ ℤ) → Submodule K M} [DirectSum.Decomposition ℳ]
    {t : ℕ} (F : Fin (t + 1) → Submodule (MvPolynomial σ K) M)
    (hF0 : F 0 = ⊥) (hFtop : F (Fin.last t) = ⊤)
    (hmono : ∀ j : Fin t, F j.castSucc ≤ F j.succ)
    (hhom : ∀ k : Fin (t + 1), (F k).IsHomogeneous ℳ) :
    (⨅ j : Fin t, stanleyDepth
      (quotientMultigradedPiece (submoduleMultigradedPiece ℳ (F j.succ))
        ((F j.castSucc).comap (F j.succ).subtype))) ≤ stanleyDepth ℳ := by
  let S := MvPolynomial σ K
  have hstep : ∀ (k : ℕ) (hk : k ≤ t),
      (⨅ (j : Fin t) (_ : j.val < k), stanleyDepth
        (quotientMultigradedPiece (submoduleMultigradedPiece ℳ (F j.succ))
          ((F j.castSucc).comap (F j.succ).subtype))) ≤
        stanleyDepth (submoduleMultigradedPiece ℳ (F ⟨k, Nat.lt_succ_of_le hk⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hsub : Subsingleton ↥(F ⟨0, Nat.zero_lt_succ t⟩) := by
        change Subsingleton ↥(F 0)
        rw [hF0]
        infer_instance
      rw [stanleyDepth_of_subsingleton]
      exact le_top
    | succ k ih =>
      intro hk
      let j₀ : Fin t := ⟨k, hk⟩
      have hk' : k ≤ t := Nat.le_of_succ_le hk
      let 𝒰 := submoduleMultigradedPiece ℳ (F j₀.castSucc)
      let ℳ' := submoduleMultigradedPiece ℳ (F j₀.succ)
      let _ : DirectSum.Decomposition ℳ' := submoduleDecomposition (hhom j₀.succ)
      have hcomap_hom : ((F j₀.castSucc).comap (F j₀.succ).subtype).IsHomogeneous ℳ' := by
        intro a y hy
        rw [Submodule.mem_comap] at hy ⊢
        have hcoe : ((DirectSum.decompose ℳ' y a : ↥(F j₀.succ)) : M) =
            (DirectSum.decompose ℳ (y : M) a : M) :=
          DirectSum.map_decompose_shift ℳ' ℳ (F j₀.succ).subtype.toAddMonoidHom
            id Function.injective_id (fun _ _ hu ↦ hu) a y
        change ((DirectSum.decompose ℳ' y a : ↥(F j₀.succ)) : M) ∈ F j₀.castSucc
        rw [hcoe]
        exact hhom j₀.castSucc a hy
      let 𝒩 := quotientMultigradedPiece ℳ' ((F j₀.castSucc).comap (F j₀.succ).subtype)
      let _ : DirectSum.Decomposition 𝒩 := quotientDecomposition hcomap_hom
      let inc : ↥(F j₀.castSucc) →ₗ[S] ↥(F j₀.succ) := Submodule.inclusion (hmono j₀)
      let proj : ↥(F j₀.succ) →ₗ[S]
          ↥(F j₀.succ) ⧸ (F j₀.castSucc).comap (F j₀.succ).subtype :=
        ((F j₀.castSucc).comap (F j₀.succ).subtype).mkQ
      have hexact : Function.Exact inc proj := by
        intro y
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
          Set.mem_range]
        exact ⟨fun hy ↦ ⟨⟨y.val, hy⟩, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.property⟩
      have hmin := min_stanleyDepth_le_of_exact (𝒰 := 𝒰) (ℳ := ℳ') (𝒩 := 𝒩)
        (Submodule.inclusion_injective (hmono j₀)) hexact (Submodule.mkQ_surjective _)
        (fun _ _ hu ↦ hu) (fun _ x hx ↦ ⟨x, hx, rfl⟩)
      refine le_trans ?_ hmin
      refine le_inf ((le_iInf₂ fun j hj ↦ ?_).trans (ih hk')) ?_
      · exact iInf₂_le j (Nat.lt_succ_of_lt hj)
      · exact iInf₂_le j₀ (Nat.lt_succ_self k)
  have ht := hstep t le_rfl
  have htop_eq :
      stanleyDepth (submoduleMultigradedPiece ℳ (F (Fin.last t))) = stanleyDepth ℳ := by
    let e : ↥(F (Fin.last t)) ≃ₗ[S] M :=
      (LinearEquiv.ofEq _ _ hFtop).trans Submodule.topEquiv
    exact stanleyDepth_congr e fun _ _ ↦ Iff.rfl
  exact (le_iInf₂ fun j _ ↦ iInf_le _ j).trans (ht.trans_eq htop_eq)

/-- Cyclic span of a homogeneous element `x₀ ∈ ℳ a₀` is homogeneous in `ℳ`. -/
theorem isHomogeneous_span_singleton_of_mem
    {ℳ : (σ →₀ ℤ) → Submodule K M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (multigradedPiece K σ) ℳ]
    {a₀ : σ →₀ ℤ} {x₀ : M} (hx₀ : x₀ ∈ ℳ a₀) :
    (Submodule.span (MvPolynomial σ K) {x₀}).IsHomogeneous ℳ := by
  intro b y hy
  rw [Submodule.mem_span_singleton] at hy
  rcases hy with ⟨f, rfl⟩
  have hfeq : f = ∑ α ∈ f.support, monomial α (f.coeff α) :=
    (support_sum_monomial_coeff f).symm
  change multigradeProj ℳ b (f • x₀) ∈ Submodule.span (MvPolynomial σ K) {x₀}
  rw [hfeq, Finset.sum_smul, map_sum]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  have hmem : monomial α (f.coeff α) • x₀ ∈ ℳ (natToIntMultigrade α + a₀) := by
    change _ ∈ ℳ (natToIntMultigrade α +ᵥ a₀)
    exact SetLike.GradedSMul.smul_mem (monomial_mem_multigradedPiece α (f.coeff α)) hx₀
  by_cases hdeg : natToIntMultigrade α + a₀ = b
  · rw [multigradeProj_of_mem_same ℳ (hdeg ▸ hmem)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton x₀))
  · rw [multigradeProj_of_mem_ne ℳ hmem hdeg]
    exact Submodule.zero_mem _

/-- Binary join of homogeneous submodules is homogeneous. -/
theorem isHomogeneous_sup
    {ℳ : (σ →₀ ℤ) → Submodule K M} [DirectSum.Decomposition ℳ]
    {W₁ W₂ : Submodule (MvPolynomial σ K) M}
    (h₁ : W₁.IsHomogeneous ℳ) (h₂ : W₂.IsHomogeneous ℳ) :
    (W₁ ⊔ W₂).IsHomogeneous ℳ := by
  intro b z hz
  rw [Submodule.mem_sup] at hz ⊢
  rcases hz with ⟨x, hx, y, hy, rfl⟩
  exact ⟨(DirectSum.decompose ℳ x b : M), h₁ b hx, (DirectSum.decompose ℳ y b : M), h₂ b hy,
    by simp⟩

end Filtration

section Existence

variable {K σ : Type*} [Field K]

private lemma maximal_homogeneous_annihilator_eq_coordVarIdeal [DecidableEq (σ →₀ ℤ)]
    {N : Type*}
    [AddCommGroup N] [Module K N] [Module (MvPolynomial σ K) N]
    [IsScalarTower K (MvPolynomial σ K) N]
    {𝒬 : (σ →₀ ℤ) → Submodule K N} [DirectSum.Decomposition 𝒬]
    [SetLike.GradedSMul (multigradedPiece K σ) 𝒬]
    {a₀ : σ →₀ ℤ} {y₀ : N} (hy₀_mem : y₀ ∈ 𝒬 a₀) (hy₀_ne : y₀ ≠ 0)
    (hmax : ∀ ⦃a : σ →₀ ℤ⦄ ⦃y : N⦄, y ∈ 𝒬 a → y ≠ 0 →
      LinearMap.ker (LinearMap.toSpanSingleton (MvPolynomial σ K) N y₀) ≤
        LinearMap.ker (LinearMap.toSpanSingleton (MvPolynomial σ K) N y) →
      LinearMap.ker (LinearMap.toSpanSingleton (MvPolynomial σ K) N y) ≤
        LinearMap.ker (LinearMap.toSpanSingleton (MvPolynomial σ K) N y₀)) :
    let P := LinearMap.ker (LinearMap.toSpanSingleton (MvPolynomial σ K) N y₀)
    P = coordVarIdeal K {i : σ | (X i : MvPolynomial σ K) ∈ P} := by
  intro P
  have hP_mon : IsMonomialIdeal P := by
    rw [isMonomialIdeal_iff]
    intro f hf α hα
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hf ⊢
    have hc : f.coeff α ≠ 0 := mem_support_iff.mp hα
    have hfeq : f = ∑ β ∈ f.support, monomial β (f.coeff β) :=
      (support_sum_monomial_coeff f).symm
    have hproj0 : multigradeProj 𝒬 (natToIntMultigrade α + a₀) (f • y₀) = 0 := by
      rw [hf, map_zero]
    rw [hfeq, Finset.sum_smul, map_sum] at hproj0
    rw [Finset.sum_eq_single α] at hproj0
    · have hmon : monomial α (f.coeff α) = C (f.coeff α) * monomial α 1 := by
        rw [C_mul_monomial, mul_one]
      have hmemα : monomial α (f.coeff α) • y₀ ∈ 𝒬 (natToIntMultigrade α + a₀) := by
        change _ ∈ 𝒬 (natToIntMultigrade α +ᵥ a₀)
        exact SetLike.GradedSMul.smul_mem (monomial_mem_multigradedPiece α (f.coeff α)) hy₀_mem
      rw [multigradeProj_of_mem_same 𝒬 hmemα, hmon, ← algebraMap_eq, mul_smul,
        algebraMap_smul] at hproj0
      exact (smul_eq_zero.mp hproj0).resolve_left hc
    · intro β _ hβα
      have hmemβ : monomial β (f.coeff β) • y₀ ∈ 𝒬 (natToIntMultigrade β + a₀) := by
        change _ ∈ 𝒬 (natToIntMultigrade β +ᵥ a₀)
        exact SetLike.GradedSMul.smul_mem (monomial_mem_multigradedPiece β (f.coeff β)) hy₀_mem
      exact multigradeProj_of_mem_ne 𝒬 hmemβ
        (fun heq ↦ hβα (natToIntMultigrade_injective (add_right_cancel heq)))
    · intro hnot; exact absurd hα hnot
  have hvar : ∀ (n : ℕ) (α : σ →₀ ℕ), (α.sum fun _ m ↦ m) = n →
      monomial α (1 : K) ∈ P → ∃ j ∈ α.support, (X j : MvPolynomial σ K) ∈ P := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro α hdeg hαP
      by_cases hα0 : α = 0
      · subst hα0
        exfalso
        have h1 : (1 : MvPolynomial σ K) • y₀ = 0 := by simpa [P] using hαP
        exact hy₀_ne (by simpa using h1)
      · obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hα0
        have hj_pos : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
        obtain ⟨γ, hγ⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hj_pos)
        by_cases hγP : monomial γ (1 : K) ∈ P
        · have hγ_deg : (γ.sum fun _ m ↦ m) < n := by
            rw [← hdeg, hγ, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
              Finsupp.sum_single_index rfl]
            omega
          obtain ⟨k, hk_supp, hkP⟩ := ih _ hγ_deg γ rfl hγP
          refine ⟨k, ?_, hkP⟩
          rw [Finsupp.mem_support_iff] at hk_supp ⊢
          have hk_eq : α k = Finsupp.single j 1 k + γ k := by rw [hγ]; rfl
          omega
        · refine ⟨j, hj, ?_⟩
          let y₁ : N := monomial γ (1 : K) • y₀
          have hy₁_ne : y₁ ≠ 0 := hγP
          have hy₁_mem : y₁ ∈ 𝒬 (natToIntMultigrade γ + a₀) := by
            change _ ∈ 𝒬 (natToIntMultigrade γ +ᵥ a₀)
            exact SetLike.GradedSMul.smul_mem (monomial_mem_multigradedPiece γ 1) hy₀_mem
          have hle : P ≤ LinearMap.ker (LinearMap.toSpanSingleton (MvPolynomial σ K) N y₁) := by
            intro p hp
            rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply] at hp ⊢
            change p • (monomial γ (1 : K) • y₀) = 0
            rw [smul_comm, hp, smul_zero]
          have hge := hmax hy₁_mem hy₁_ne hle
          apply hge
          rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
          change (X j : MvPolynomial σ K) • (monomial γ (1 : K) • y₀) = 0
          have hmul : (X j : MvPolynomial σ K) * monomial γ (1 : K) = monomial α (1 : K) := by
            rw [X, monomial_mul_monomial, one_mul, ← hγ]
          rw [← mul_smul, hmul]
          exact hαP
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [hP_mon.eq_span_monomial]
    rw [Ideal.span_le]
    rintro _ ⟨α, hαP : monomial α (1 : K) ∈ P, rfl⟩
    dsimp only
    obtain ⟨j, hj_supp, hjP⟩ := hvar _ α rfl hαP
    have hj_pos : 1 ≤ α j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj_supp)
    obtain ⟨c, hc⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr hj_pos)
    have hq : monomial α (1 : K) = (X j : MvPolynomial σ K) * monomial c 1 := by
      rw [X, monomial_mul_monomial, one_mul, ← hc]
    rw [hq, coordVarIdeal_def K]
    exact Ideal.mul_mem_right (monomial c 1) _ (Ideal.subset_span ⟨j, hjP, rfl⟩)
  · rw [coordVarIdeal_def K, Ideal.span_le]
    rintro _ ⟨i, hi : (X i : MvPolynomial σ K) ∈ P, rfl⟩
    exact hi

private lemma isStanleyDecomposition_of_linearEquiv {M N : Type*}
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M]
    [AddCommGroup N] [Module K N] [Module (MvPolynomial σ K) N]
    [IsScalarTower K (MvPolynomial σ K) N]
    {ℳ : (σ →₀ ℤ) → Submodule K M} {𝒩 : (σ →₀ ℤ) → Submodule K N}
    (e : M ≃ₗ[MvPolynomial σ K] N) (he : ∀ a x, x ∈ ℳ a → e x ∈ 𝒩 a)
    {r : ℕ} {m : Fin r → M} {Z : Fin r → Finset σ}
    (hD : IsStanleyDecomposition ℳ m Z) :
    IsStanleyDecomposition 𝒩 (fun i ↦ e (m i)) Z := by
  let eK : M ≃ₗ[K] N :=
    { e.toAddEquiv with
      map_smul' := fun c x ↦ by
        change e (c • x) = c • e x
        rw [← algebraMap_smul (MvPolynomial σ K), e.map_smul, algebraMap_smul] }
  refine ⟨fun i ↦ ?_, ?_⟩
  · refine ⟨let ⟨a, ha⟩ := (hD.1 i).1; ⟨a, he a (m i) ha⟩, fun p q hpq ↦ ?_⟩
    apply (hD.1 i).2
    apply e.injective
    simpa [stanleyEval_apply] using hpq
  · have hmap : (fun i : Fin r ↦ stanleySubspace K (e (m i)) (Z i)) =
        fun i : Fin r ↦ (stanleySubspace K (m i) (Z i)).map eK.toLinearMap := by
      funext i; ext y
      simp only [mem_stanleySubspace_iff, Submodule.mem_map]
      refine ⟨fun ⟨p, hp⟩ ↦
        ⟨rename Subtype.val p • m i, ⟨p, rfl⟩, by simpa [eK] using hp⟩, ?_⟩
      rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨p, by simp [eK]⟩
    rw [hmap]
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · exact iSupIndep.map_of_ker_inf_iSup_le hD.2.submodule_iSupIndep eK.toLinearMap (by simp)
    · change (⨆ i, (stanleySubspace K (m i) (Z i)).map eK.toLinearMap) = ⊤
      rw [← Submodule.map_iSup, hD.2.submodule_iSup_eq_top, Submodule.map_top, LinearEquiv.range]

private lemma isStanleyDecomposition_span_singleton_of_ann_eq_coordVarIdeal [Fintype σ]
    {N' : Type*} [AddCommGroup N'] [Module K N'] [Module (MvPolynomial σ K) N']
    [IsScalarTower K (MvPolynomial σ K) N']
    {𝒬 : (σ →₀ ℤ) → Submodule K N'} {a₀ : σ →₀ ℤ} {y₀ : N'} (hy₀_mem : y₀ ∈ 𝒬 a₀)
    {A₀ : Set σ} [DecidablePred (· ∈ A₀)]
    (hann : LinearMap.ker (LinearMap.toSpanSingleton (MvPolynomial σ K) N' y₀) =
      coordVarIdeal K A₀) :
    IsStanleyDecomposition
      (submoduleMultigradedPiece 𝒬 (Submodule.span (MvPolynomial σ K) {y₀}))
      (fun _ : Fin 1 ↦ ⟨y₀, Submodule.subset_span rfl⟩)
      (fun _ : Fin 1 ↦ Finset.univ.filter fun i ↦ i ∉ A₀) := by
  classical
  let S := MvPolynomial σ K
  let U : Submodule S N' := Submodule.span S {y₀}
  let Z₀ : Finset σ := Finset.univ.filter fun i ↦ i ∉ A₀
  let u₀ : U := ⟨y₀, Submodule.subset_span rfl⟩
  let ρ : MvPolynomial σ K →ₐ[K] MvPolynomial ↥Z₀ K :=
    aeval fun i : σ ↦ if hi : i ∈ Z₀ then X ⟨i, hi⟩ else 0
  have hρ_comp : ρ.comp (rename (Subtype.val : ↥Z₀ → σ)) = AlgHom.id K _ :=
    algHom_ext fun ⟨i, hi⟩ ↦ by simp [ρ, hi]
  have hP_le_ker : coordVarIdeal K A₀ ≤ RingHom.ker ρ.toRingHom := by
    rw [coordVarIdeal_def K A₀, Ideal.span_le]
    rintro _ ⟨i, hiA, rfl⟩
    have hiZ : i ∉ Z₀ := by simp [Z₀, hiA]
    change ρ (X i) = 0; simp [ρ, hiZ]
  have hsub_mem : ∀ s : S, s - rename (Subtype.val : ↥Z₀ → σ) (ρ s) ∈ coordVarIdeal K A₀ := by
    intro s
    induction s using MvPolynomial.induction_on with
    | C c => simp [ρ]
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]; exact Ideal.add_mem _ hp hq
    | mul_X p i ih =>
      by_cases hiZ : i ∈ Z₀
      · have hX : rename (Subtype.val : ↥Z₀ → σ) (ρ (X i)) = X i := by simp [ρ, hiZ]
        rw [map_mul, map_mul, hX, ← sub_mul]; exact Ideal.mul_mem_right _ _ ih
      · have hiA : i ∈ A₀ := by simpa [Z₀] using hiZ
        have hX0 : ρ (X i) = 0 := by simp [ρ, hiZ]
        rw [map_mul, hX0, mul_zero, map_zero, sub_zero]
        refine Ideal.mul_mem_left _ p ?_
        rw [coordVarIdeal_def K A₀]
        exact Ideal.subset_span ⟨i, hiA, rfl⟩
  have hgen : IsStanleyGenerator (submoduleMultigradedPiece 𝒬 U) u₀ Z₀ := by
    refine ⟨⟨a₀, (mem_submoduleMultigradedPiece_iff).mpr hy₀_mem⟩, fun p q hpq ↦ ?_⟩
    have hpq_val : rename Subtype.val p • y₀ = rename Subtype.val q • y₀ :=
      congrArg Subtype.val hpq
    have hmem : rename (Subtype.val : ↥Z₀ → σ) (p - q) ∈ coordVarIdeal K A₀ := by
      rw [← hann, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply,
        map_sub, sub_smul, sub_eq_zero]
      exact hpq_val
    have h0 : ρ (rename Subtype.val (p - q)) = 0 := hP_le_ker hmem
    have hid : ρ (rename Subtype.val (p - q)) = p - q := AlgHom.congr_fun hρ_comp (p - q)
    exact sub_eq_zero.mp (hid.symm.trans h0)
  refine ⟨fun _ ↦ hgen, DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v _ hv0 i hi
    have hi0 : i = 0 := Subsingleton.elim i 0
    subst hi0
    have hs : s = {0} := by ext j; rw [Subsingleton.elim j 0]; simp [hi]
    subst hs
    simpa using hv0
  · rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hy
    refine Submodule.mem_iSup_of_mem (0 : Fin 1) ⟨ρ s, Subtype.ext ?_⟩
    change rename Subtype.val (ρ s) • y₀ = s • y₀
    symm
    rw [← sub_eq_zero, ← sub_smul]
    have hmem : s - rename Subtype.val (ρ s) ∈
        LinearMap.ker (LinearMap.toSpanSingleton S N' y₀) := hann.symm ▸ hsub_mem s
    exact LinearMap.mem_ker.mp hmem

private lemma exists_isStanleyDecomposition_quotient_step [DecidableEq (σ →₀ ℤ)] [Finite σ]
    {M : Type*} [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M]
    {ℳ : (σ →₀ ℤ) → Submodule K M} [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (multigradedPiece K σ) ℳ]
    {W : Submodule (MvPolynomial σ K) M} (hW : W.IsHomogeneous ℳ) (htop : W ≠ ⊤)
    (ih : ∀ W' : Submodule (MvPolynomial σ K) M, W < W' → W'.IsHomogeneous ℳ →
      ∃ (r : ℕ) (m : Fin r → (M ⧸ W')) (Z : Fin r → Finset σ),
        IsStanleyDecomposition (quotientMultigradedPiece ℳ W') m Z) :
    ∃ (r : ℕ) (m : Fin r → (M ⧸ W)) (Z : Fin r → Finset σ),
      IsStanleyDecomposition (quotientMultigradedPiece ℳ W) m Z := by
  cases nonempty_fintype σ
  classical
  let S := MvPolynomial σ K
  let 𝒬 := quotientMultigradedPiece ℳ W
  let _ : DirectSum.Decomposition 𝒬 := quotientDecomposition hW
  have hQ_nontriv : Nontrivial (M ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr htop
  obtain ⟨z, hz_ne⟩ := exists_ne (0 : M ⧸ W)
  have hz_top : z ∈ ⨆ a, 𝒬 a := by
    rw [(DirectSum.Decomposition.isInternal 𝒬).submodule_iSup_eq_top]; trivial
  obtain ⟨cz, hcz, hcz_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp 𝒬 z).mp hz_top
  obtain ⟨a_init, _, ha_init_ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (hcz_sum.symm ▸ hz_ne)
  let annOf : (M ⧸ W) → Ideal S :=
    fun y ↦ LinearMap.ker (LinearMap.toSpanSingleton S (M ⧸ W) y)
  let 𝒮 : Set (Submodule S S) :=
    {I : Submodule S S | ∃ (a : σ →₀ ℤ) (y : M ⧸ W), y ∈ 𝒬 a ∧ y ≠ 0 ∧ I = annOf y}
  have hS_noeth : IsNoetherian S S := inferInstance
  have h𝒮_ne : 𝒮.Nonempty := ⟨annOf (cz a_init), ⟨a_init, cz a_init, hcz a_init, ha_init_ne, rfl⟩⟩
  obtain ⟨P, hP_mem, hP_max⟩ :=
    (set_has_maximal_iff_noetherian (R := S) (M := S)).mpr hS_noeth 𝒮 h𝒮_ne
  rcases hP_mem with ⟨a₀, y₀, hy₀_mem, hy₀_ne, rfl⟩
  let A₀ : Set σ := {i : σ | (X i : S) ∈ annOf y₀}
  have hP_eq : annOf y₀ = coordVarIdeal K A₀ :=
    maximal_homogeneous_annihilator_eq_coordVarIdeal hy₀_mem hy₀_ne
      fun _ y hy_mem hy_ne hle ↦ by
        by_contra hnot
        have hlt : annOf y₀ < annOf y := lt_of_le_of_ne hle fun heq ↦ hnot (le_of_eq heq.symm)
        exact hP_max (annOf y) ⟨_, y, hy_mem, hy_ne, rfl⟩ hlt
  obtain ⟨x₀, hx₀_mem, rfl⟩ := (mem_quotientMultigradedPiece_iff).mp hy₀_mem
  let W' : Submodule S M := W ⊔ Submodule.span S {x₀}
  have hW_lt : W < W' := lt_of_le_of_ne le_sup_left fun heq ↦
    hy₀_ne ((Submodule.Quotient.mk_eq_zero W).mpr
      (heq ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)))
  have hW'_hom : W'.IsHomogeneous ℳ :=
    isHomogeneous_sup hW (isHomogeneous_span_singleton_of_mem hx₀_mem)
  obtain ⟨r₂, mN, ZN, hDN⟩ := ih W' hW_lt hW'_hom
  let 𝒬' := quotientMultigradedPiece ℳ W'
  let _ : DirectSum.Decomposition 𝒬' := quotientDecomposition hW'_hom
  let g : (M ⧸ W) →ₗ[S] (M ⧸ W') := Submodule.factor le_sup_left
  let U : Submodule S (M ⧸ W) := Submodule.span S {(Submodule.Quotient.mk x₀ : M ⧸ W)}
  let f : U →ₗ[S] (M ⧸ W) := U.subtype
  have hf_inj : Function.Injective f := U.injective_subtype
  have hf_hom : ∀ a u, u ∈ submoduleMultigradedPiece 𝒬 U a → f u ∈ 𝒬 a :=
    fun _ _ hu ↦ (mem_submoduleMultigradedPiece_iff).mp hu
  have hexact : Function.Exact f g := by
    intro y
    induction y using Submodule.Quotient.induction_on with | H x => ?_
    rw [Set.mem_range]
    change (Submodule.Quotient.mk x : M ⧸ W') = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero W', Submodule.mem_sup]
    refine ⟨fun ⟨w, hw, _, hz', hwz⟩ ↦ ?_, fun ⟨⟨u, hu⟩, hfu⟩ ↦ ?_⟩
    · obtain ⟨p, rfl⟩ := Submodule.mem_span_singleton.mp hz'
      have hp_eq : p • (Submodule.Quotient.mk x₀ : M ⧸ W) = Submodule.Quotient.mk x := by
        rw [← Submodule.Quotient.mk_smul, ← hwz, Submodule.Quotient.mk_add,
          (Submodule.Quotient.mk_eq_zero W).mpr hw, zero_add]
      exact ⟨⟨Submodule.Quotient.mk x, hp_eq ▸ Submodule.smul_mem U p (Submodule.subset_span rfl)⟩,
        rfl⟩
    · change u = Submodule.Quotient.mk x at hfu
      subst hfu
      obtain ⟨p, hp⟩ := Submodule.mem_span_singleton.mp hu
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq W] at hp
      exact ⟨x - p • x₀, by simpa [sub_eq_add_neg] using W.neg_mem hp,
        p • x₀, Submodule.smul_mem _ p (Submodule.subset_span rfl), sub_add_cancel x _⟩
  have hDU := isStanleyDecomposition_span_singleton_of_ann_eq_coordVarIdeal (K := K) hy₀_mem hP_eq
  have hg_hom : ∀ a w, w ∈ 𝒬 a → g w ∈ 𝒬' a := by
    intro a w hw
    rcases (mem_quotientMultigradedPiece_iff (ℳ := ℳ) (U := W)).mp hw with ⟨u, hu, rfl⟩
    exact (mem_quotientMultigradedPiece_iff (ℳ := ℳ) (U := W')).mpr ⟨u, hu, rfl⟩
  have hlift : ∀ j : Fin r₂,
      ∃ w : M ⧸ W, (∃ a : σ →₀ ℤ, w ∈ 𝒬 a) ∧ g w = mN j := by
    intro j
    obtain ⟨a, ha⟩ := (hDN.1 j).1
    obtain ⟨w, hw, hgw⟩ := exists_homogeneous_lift_of_surjective (ℳ := 𝒬) (𝒩 := 𝒬')
      (Submodule.factor_surjective le_sup_left) hg_hom ha
    exact ⟨w, ⟨a, hw⟩, hgw⟩
  choose mN' hmN'_hom hmN'_lift using hlift
  exact ⟨_, _, _, (hDU.of_exact hf_inj hexact hf_hom hDN hmN'_hom hmN'_lift).1⟩

/-- Every finitely generated $\mathbb{Z}^\sigma$-graded module `(M, ℳ)` over `MvPolynomial σ K`
admits a Stanley decomposition. -/
theorem exists_isStanleyDecomposition [DecidableEq (σ →₀ ℤ)] [Finite σ] {M : Type*}
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M]
    (ℳ : (σ →₀ ℤ) → Submodule K M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (multigradedPiece K σ) ℳ] :
    ∃ (r : ℕ) (m : Fin r → M) (Z : Fin r → Finset σ), IsStanleyDecomposition ℳ m Z := by
  let S := MvPolynomial σ K
  have hnoeth : IsNoetherian S M := isNoetherian_of_isNoetherianRing_of_finite S M
  have hwf : ∀ W : Submodule S M, W.IsHomogeneous ℳ →
      ∃ (r : ℕ) (m : Fin r → (M ⧸ W)) (Z : Fin r → Finset σ),
        IsStanleyDecomposition (quotientMultigradedPiece ℳ W) m Z := by
    intro W
    induction W using (inferInstance : WellFoundedGT (Submodule S M)).induction with
    | ind W ih =>
      intro hW
      by_cases htop : W = ⊤
      · subst htop
        have : Subsingleton (M ⧸ (⊤ : Submodule S M)) :=
          Submodule.Quotient.subsingleton_iff.mpr rfl
        refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, ?_⟩
        exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
          (by simp) (Subsingleton.elim _ _)
      · exact exists_isStanleyDecomposition_quotient_step hW htop ih
  have hbot_hom : (⊥ : Submodule S M).IsHomogeneous ℳ := by
    intro a x hx
    rw [Submodule.mem_bot] at hx
    subst hx
    simp
  obtain ⟨r, mQ, Z, hDQ⟩ := hwf ⊥ hbot_hom
  let e : (M ⧸ (⊥ : Submodule S M)) ≃ₗ[S] M :=
    Submodule.quotEquivOfEqBot (⊥ : Submodule S M) rfl
  refine ⟨r, fun i ↦ e (mQ i), Z, isStanleyDecomposition_of_linearEquiv e ?_ hDQ⟩
  rintro a _ ⟨x, hx, rfl⟩
  simpa [e] using hx

/-- Every finitely generated $\mathbb{Z}^\sigma$-graded module `(M, ℳ)` over `MvPolynomial σ K`
admits a Stanley decomposition attaining `stanleyDepth ℳ`. -/
theorem exists_isStanleyDecomposition_eq_stanleyDepth [DecidableEq (σ →₀ ℤ)] [Finite σ] {M : Type*}
    [AddCommGroup M] [Module K M] [Module (MvPolynomial σ K) M]
    [IsScalarTower K (MvPolynomial σ K) M] [Module.Finite (MvPolynomial σ K) M]
    (ℳ : (σ →₀ ℤ) → Submodule K M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (multigradedPiece K σ) ℳ] :
    ∃ (r : ℕ) (m : Fin r → M) (Z : Fin r → Finset σ),
      IsStanleyDecomposition ℳ m Z ∧ decompStanleyDepth Z = stanleyDepth ℳ := by
  cases nonempty_fintype σ
  by_cases hsub : Subsingleton M
  · refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun i ↦ i.elim0, ?_⟩, ?_⟩
    · exact DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (by simp) (Subsingleton.elim _ _)
    · rw [decompStanleyDepth_zero, stanleyDepth_of_subsingleton]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    classical
    obtain ⟨r₀, m₀, Z₀, hD₀⟩ := exists_isStanleyDecomposition ℳ
    let S_nat : Finset ℕ := (Finset.Iic (Fintype.card σ)).filter fun k ↦
      ∃ (r : ℕ) (m : Fin r → M) (Z : Fin r → Finset σ),
        IsStanleyDecomposition ℳ m Z ∧ decompStanleyDepth Z = (k : ℕ∞)
    have hle₀ : decompStanleyDepth Z₀ ≤ (Fintype.card σ : ℕ∞) := decompStanleyDepth_le_card hD₀
    have hS_ne : S_nat.Nonempty := by
      cases hZ₀ : decompStanleyDepth Z₀ with
      | top => rw [hZ₀] at hle₀; exact absurd hle₀ (by simp)
      | coe k₀ =>
        refine ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.cast_le.mp (hZ₀ ▸ hle₀)),
          r₀, m₀, Z₀, hD₀, hZ₀⟩⟩
    obtain ⟨_, r, m, Z, hD, hZ⟩ := Finset.mem_filter.mp (Finset.max'_mem S_nat hS_ne)
    refine ⟨r, m, Z, hD, le_antisymm (decompStanleyDepth_le_stanleyDepth hD) ?_⟩
    rw [hZ]
    refine sSup_le ?_
    rintro _ ⟨r', m', Z', hD', rfl⟩
    have hle' : decompStanleyDepth Z' ≤ (Fintype.card σ : ℕ∞) := decompStanleyDepth_le_card hD'
    cases hZ' : decompStanleyDepth Z' with
    | top => rw [hZ'] at hle'; exact absurd hle' (by simp)
    | coe k' =>
      have hk'_mem : k' ∈ S_nat := Finset.mem_filter.mpr
        ⟨Finset.mem_Iic.mpr (Nat.cast_le.mp (hZ' ▸ hle')), r', m', Z', hD', hZ'⟩
      exact Nat.cast_le.mpr (Finset.le_max' S_nat k' hk'_mem)

end Existence

end MvPolynomial
