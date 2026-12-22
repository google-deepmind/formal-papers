module

public import PaperLib.RingTheory.StanleyDepth.ExactSequence

/-!
# Exponent Cone Partitions and Combinatorial Stanley Depth of Monomial Subquotients

Combinatorial characterization of Stanley decompositions and Stanley depth for monomial ideals
$J \subseteq S$, monomial quotients $S / I$, and monomial subquotients $J / I$ in terms of
partitions of exponent sets into disjoint affine variable cones $\alpha_i + \mathbb{N}^{Z_i}$.

## Main declarations

- `MvPolynomial.MemExponentCone`, `MvPolynomial.IsExponentConePartition`: membership in an
  exponent cone $\alpha + \mathbb{N}^Z$ and partition of an exponent set $E \subseteq (\sigma \to_0
  \mathbb{N})$ into pairwise disjoint cones.
- `MvPolynomial.stanleyDepth_monomialSubquotient_eq_sSup_conePartition`,
  `MvPolynomial.stanleyDepth_quotient_eq_sSup_conePartition`,
  `MvPolynomial.stanleyDepth_ideal_eq_sSup_conePartition`: exact equality between module-theoretic
  `stanleyDepth` on $J / I$, $S / I$, and $J$ and the supremum of `decompStanleyDepth` over
  combinatorial exponent cone partitions.
- `MvPolynomial.IsExponentConePartition.le_stanleyDepth_quotient`,
  `MvPolynomial.IsExponentConePartition.le_stanleyDepth_ideal`,
  `MvPolynomial.IsExponentConePartition.le_stanleyDepth_monomialSubquotient`,
  `MvPolynomial.stanleyDepth_quotient_le_of_conePartition`,
  `MvPolynomial.stanleyDepth_ideal_le_of_conePartition`,
  `MvPolynomial.stanleyDepth_monomialSubquotient_le_of_conePartition`: lower- and upper-bound
  transfer principles between exponent cone partitions and `stanleyDepth`.
- `MvPolynomial.exists_isExponentConePartition_and_not`: nontrivial positive and negative witness
  for `IsExponentConePartition` on `Fin 2 →₀ ℕ`.
-/

@[expose] public section

open DirectSum

namespace MvPolynomial

/-! ### 1. Affine exponent cones and partitions -/

section ConeDefs

variable {σ : Type*}

/-- `γ : σ →₀ ℕ` lies in the affine exponent cone `α + ℕ^Z` if `α ≤ γ` and every coordinate where
`α k < γ k` belongs to `Z`. -/
def MemExponentCone (α : σ →₀ ℕ) (Z : Finset σ) (γ : σ →₀ ℕ) : Prop :=
  α ≤ γ ∧ ∀ k : σ, α k < γ k → k ∈ Z

/-- Definitional unfolding of `MvPolynomial.MemExponentCone`. -/
lemma memExponentCone_def (α : σ →₀ ℕ) (Z : Finset σ) (γ : σ →₀ ℕ) :
    MemExponentCone α Z γ = (α ≤ γ ∧ ∀ k : σ, α k < γ k → k ∈ Z) := rfl

@[simp, grind =]
theorem memExponentCone_iff {α : σ →₀ ℕ} {Z : Finset σ} {γ : σ →₀ ℕ} :
    MemExponentCone α Z γ ↔ α ≤ γ ∧ ∀ k : σ, α k < γ k → k ∈ Z := Iff.rfl

/-- Every exponent vector `α` belongs to its own monomial cone `MemExponentCone α Z`. -/
@[grind .]
theorem memExponentCone_self (α : σ →₀ ℕ) (Z : Finset σ) :
    MemExponentCone α Z α :=
  ⟨le_rfl, fun _ hlt ↦ absurd hlt (lt_irrefl _)⟩

/-- `MemExponentCone α Z γ` holds iff `γ = α + β.mapDomain Subtype.val` for some `β : ↥Z →₀ ℕ`. -/
theorem memExponentCone_iff_exists_mapDomain {α : σ →₀ ℕ} {Z : Finset σ} {γ : σ →₀ ℕ} :
    MemExponentCone α Z γ ↔
      ∃ β : ↥Z →₀ ℕ, α + β.mapDomain (Subtype.val : ↥Z → σ) = γ := by
  classical
  refine ⟨fun ⟨hle, hsupp⟩ ↦ ?_, ?_⟩
  · refine ⟨∑ j ∈ Z.attach, Finsupp.single j (γ j.val - α j.val), ?_⟩
    have hmap : (∑ j ∈ Z.attach, Finsupp.single j (γ j.val - α j.val)).mapDomain
        (Subtype.val : ↥Z → σ) =
        ∑ j ∈ Z.attach, Finsupp.single j.val (γ j.val - α j.val) := by
      change Finsupp.mapDomain.addMonoidHom (Subtype.val : ↥Z → σ) _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finsupp.mapDomain_single
    rw [hmap]
    ext k
    simp only [_root_.add_apply, _root_.sum_apply]
    by_cases hk : k ∈ Z
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp only [Finsupp.single_eq_same]
        exact Nat.add_sub_of_le (hle k)
      · intro j _ hjk
        have hval : j.val ≠ k := fun heq ↦ hjk (Subtype.ext heq)
        exact Finsupp.single_eq_of_ne hval.symm
      · intro hnot
        exact absurd (Finset.mem_attach Z ⟨k, hk⟩) hnot
    · rw [Finset.sum_eq_zero]
      · have hnotlt : ¬ α k < γ k := fun hlt ↦ hk (hsupp k hlt)
        have hk_le := hle k
        omega
      · intro j _
        have hval : j.val ≠ k := fun heq ↦ hk (heq ▸ j.property)
        exact Finsupp.single_eq_of_ne hval.symm
  · rintro ⟨β, rfl⟩
    refine ⟨fun k ↦ Nat.le_add_right (α k) _, fun k hlt ↦ ?_⟩
    by_contra hk
    have hnot : k ∉ Set.range (Subtype.val : ↥Z → σ) := by simp [hk]
    have h0 : (β.mapDomain (Subtype.val : ↥Z → σ)) k = 0 :=
      Finsupp.mapDomain_of_notMem_range β k hnot
    simp only [_root_.add_apply, h0, add_zero] at hlt
    exact lt_irrefl _ hlt

/-- `(α, Z)` is an exponent cone partition of `E : Set (σ →₀ ℕ)` if every cone `α i + ℕ^(Z i)`
lies inside `E` and every exponent `γ ∈ E` belongs to a unique cone `i : Fin r`. -/
def IsExponentConePartition (E : Set (σ →₀ ℕ)) {r : ℕ} (α : Fin r → (σ →₀ ℕ))
    (Z : Fin r → Finset σ) : Prop :=
  (∀ (i : Fin r) (γ : σ →₀ ℕ), MemExponentCone (α i) (Z i) γ → γ ∈ E) ∧
    (∀ γ ∈ E, ∃! i : Fin r, MemExponentCone (α i) (Z i) γ)

/-- Definitional unfolding of `MvPolynomial.IsExponentConePartition`. -/
lemma isExponentConePartition_def (E : Set (σ →₀ ℕ)) {r : ℕ} (α : Fin r → (σ →₀ ℕ))
    (Z : Fin r → Finset σ) :
    IsExponentConePartition E α Z =
      ((∀ (i : Fin r) (γ : σ →₀ ℕ), MemExponentCone (α i) (Z i) γ → γ ∈ E) ∧
        (∀ γ ∈ E, ∃! i : Fin r, MemExponentCone (α i) (Z i) γ)) := rfl

@[simp, grind =]
theorem isExponentConePartition_iff {E : Set (σ →₀ ℕ)} {r : ℕ} {α : Fin r → (σ →₀ ℕ)}
    {Z : Fin r → Finset σ} :
    IsExponentConePartition E α Z ↔
      (∀ (i : Fin r) (γ : σ →₀ ℕ), MemExponentCone (α i) (Z i) γ → γ ∈ E) ∧
        (∀ γ ∈ E, ∃! i : Fin r, MemExponentCone (α i) (Z i) γ) := Iff.rfl

/-- Every cone apex `α i` of an exponent-cone partition belongs to `E`. -/
theorem IsExponentConePartition.alpha_mem {E : Set (σ →₀ ℕ)} {r : ℕ} {α : Fin r → (σ →₀ ℕ)}
    {Z : Fin r → Finset σ} (hP : IsExponentConePartition E α Z) (i : Fin r) :
    α i ∈ E :=
  hP.1 i (α i) (memExponentCone_self (α i) (Z i))

end ConeDefs

/-! ### 2. Equivalence between Stanley decompositions and exponent cone partitions on $J / I$ -/

section SubquotientBridge

variable {K σ : Type*} [Field K]

private noncomputable def subquotCoset (I J : Ideal (MvPolynomial σ K)) (γ : σ →₀ ℕ)
    (hγJ : monomial γ (1 : K) ∈ J) :
    ↥(J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ⧸
      Submodule.comap (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) :=
  Submodule.Quotient.mk ⟨monomial γ 1, hγJ⟩

private lemma subquotCoset_ne_zero {I J : Ideal (MvPolynomial σ K)} {γ : σ →₀ ℕ}
    (hγJ : monomial γ (1 : K) ∈ J) (hγI : monomial γ (1 : K) ∉ I) :
    subquotCoset I J γ hγJ ≠ 0 := by
  rw [subquotCoset, Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  exact hγI

private lemma subquotCoset_mem_piece (I J : Ideal (MvPolynomial σ K)) (γ : σ →₀ ℕ)
    (hγJ : monomial γ (1 : K) ∈ J) :
    subquotCoset I J γ hγJ ∈
      quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ)
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (natToIntMultigrade γ) :=
  ⟨⟨monomial γ 1, hγJ⟩, monomial_mem_multigradedPiece γ 1, rfl⟩

private lemma smul_subquotCoset (I J : Ideal (MvPolynomial σ K)) (β γ : σ →₀ ℕ)
    (hγJ : monomial γ (1 : K) ∈ J) :
    monomial β (1 : K) • subquotCoset I J γ hγJ =
      subquotCoset I J (γ + β)
        (by
          have hmul : monomial (γ + β) (1 : K) = monomial β 1 * monomial γ 1 := by
            rw [monomial_mul_monomial, one_mul, add_comm]
          exact hmul ▸ J.mul_mem_left _ hγJ) := by
  rw [subquotCoset, subquotCoset, ← Submodule.Quotient.mk_smul]
  congr 1
  apply Subtype.ext
  change monomial β (1 : K) * monomial γ 1 = monomial (γ + β) 1
  rw [monomial_mul_monomial, one_mul, add_comm]

private lemma eq_smul_subquotCoset_of_mem_piece {I J : Ideal (MvPolynomial σ K)}
    (hJ : IsMonomialIdeal J) {a : σ →₀ ℤ}
    {q : ↥(J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ⧸
      Submodule.comap (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))}
    (hq : q ∈ quotientMultigradedPiece
      (submoduleMultigradedPiece (multigradedPiece K σ)
        (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
      (Submodule.comap (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) a)
    (hq_ne : q ≠ 0) :
    ∃ (γ : σ →₀ ℕ) (hγJ : monomial γ (1 : K) ∈ J) (_ : monomial γ (1 : K) ∉ I) (c : K),
      a = natToIntMultigrade γ ∧ c ≠ 0 ∧ q = c • subquotCoset I J γ hγJ := by
  obtain ⟨⟨p, hpJ⟩, hp_deg, rfl⟩ := (mem_quotientMultigradedPiece_iff).mp hq
  have ha_nn : ∀ k : σ, 0 ≤ a k := by
    by_contra! hneg
    obtain ⟨k, hk⟩ := hneg
    have hp0 : p = 0 := eq_zero_of_mem_multigradedPiece_of_neg hp_deg hk
    apply hq_ne
    have hz : (⟨p, hpJ⟩ : ↥(J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) = 0 :=
      Subtype.ext hp0
    rw [hz, Submodule.Quotient.mk_zero]
  obtain ⟨γ, rfl⟩ := mem_range_natToIntMultigrade_iff.mpr ha_nn
  have hp_eq : p = monomial γ (p.coeff γ) := eq_monomial_of_mem_multigradedPiece hp_deg
  have hc_ne : p.coeff γ ≠ 0 := by
    intro hc0
    rw [hc0, monomial_zero] at hp_eq
    apply hq_ne
    have hz : (⟨p, hpJ⟩ : ↥(J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) = 0 :=
      Subtype.ext hp_eq
    rw [hz, Submodule.Quotient.mk_zero]
  have hγ_supp : γ ∈ p.support := mem_support_iff.mpr hc_ne
  have hγJ : monomial γ (1 : K) ∈ J := isMonomialIdeal_iff.mp hJ hpJ γ hγ_supp
  have hq_eq : (Submodule.Quotient.mk ⟨p, hpJ⟩ :
      ↥(J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ⧸
        Submodule.comap (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) =
      p.coeff γ • subquotCoset I J γ hγJ := by
    rw [subquotCoset, ← algebraMap_smul (MvPolynomial σ K), ← Submodule.Quotient.mk_smul]
    congr 1
    apply Subtype.ext
    change p = algebraMap K (MvPolynomial σ K) (p.coeff γ) * monomial γ 1
    rw [algebraMap_eq, C_mul_monomial, mul_one, ← hp_eq]
  have hγI : monomial γ (1 : K) ∉ I := by
    intro hmemI
    apply hq_ne
    have hcos0 : subquotCoset I J γ hγJ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hmemI
    rw [hq_eq, hcos0, smul_zero]
  exact ⟨γ, hγJ, hγI, p.coeff γ, rfl, hc_ne, hq_eq⟩

private lemma isStanleyDecomposition_subquotient_of_conePartition
    {I J : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J)
    {r : ℕ} {α : Fin r → (σ →₀ ℕ)} {Z : Fin r → Finset σ}
    (hP : IsExponentConePartition
      {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ J ∧ monomial γ (1 : K) ∉ I} α Z) :
    IsStanleyDecomposition
      (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ)
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))))
      (fun i ↦ subquotCoset I J (α i) (hP.alpha_mem i).1) Z := by
  classical
  let S := MvPolynomial σ K
  let JSub : Submodule S S := J
  let ICom : Submodule S ↥JSub := Submodule.comap JSub.subtype (I : Submodule S S)
  let 𝒥 := submoduleMultigradedPiece (multigradedPiece K σ) JSub
  let _ : DirectSum.Decomposition 𝒥 :=
    submoduleDecomposition hJ.isHomogeneous_multigradedPiece
  have hICom_hom : ICom.IsHomogeneous 𝒥 := by
    intro a y hy
    change y ∈ Submodule.comap JSub.subtype (I : Submodule S S) at hy
    change _ ∈ Submodule.comap JSub.subtype (I : Submodule S S)
    rw [Submodule.mem_comap] at hy ⊢
    have hcoe : ((DirectSum.decompose 𝒥 y a : ↥JSub) : S) =
        (DirectSum.decompose (multigradedPiece K σ) (y : S) a : S) :=
      DirectSum.map_decompose_shift 𝒥 (multigradedPiece K σ) JSub.subtype.toAddMonoidHom
        id Function.injective_id (fun _ _ hu ↦ hu) a y
    change (((DirectSum.decompose 𝒥 y a : ↥JSub) : S)) ∈ I
    rw [hcoe]
    exact hI.isHomogeneous_multigradedPiece a hy
  let 𝒬 := quotientMultigradedPiece 𝒥 ICom
  let _ : DirectSum.Decomposition 𝒬 := quotientDecomposition hICom_hom
  let m : Fin r → ↥JSub ⧸ ICom := fun i ↦ subquotCoset I J (α i) (hP.alpha_mem i).1
  have hm_deg : ∀ i : Fin r, m i ∈ 𝒬 (natToIntMultigrade (α i)) :=
    fun i ↦ subquotCoset_mem_piece I J (α i) (hP.alpha_mem i).1
  have hproj_zero : ∀ (i : Fin r) (f : MvPolynomial ↥(Z i) K) (β : ↥(Z i) →₀ ℕ),
      (DirectSum.decompose 𝒬 (stanleyEval K (m i) (Z i) f)
          (natToIntMultigrade (α i + β.mapDomain Subtype.val)) : ↥JSub ⧸ ICom) = 0 →
      f.coeff β = 0 := by
    intro i f β h0
    by_contra hne
    have hfeq : f = ∑ δ ∈ f.support, monomial δ (f.coeff δ) :=
      (support_sum_monomial_coeff f).symm
    have hdeg_eq : ∀ δ : ↥(Z i) →₀ ℕ,
        natToIntMultigrade (δ.mapDomain (Subtype.val : ↥(Z i) → σ)) +
          natToIntMultigrade (α i) =
          natToIntMultigrade (α i + δ.mapDomain Subtype.val) := by
      intro δ; rw [← map_add, add_comm]
    change multigradeProj 𝒬 _ (stanleyEval K (m i) (Z i) f) = 0 at h0
    rw [hfeq, map_sum, map_sum] at h0
    rw [Finset.sum_eq_single β] at h0
    · rw [stanleyEval_monomial] at h0
      have hmemβ : f.coeff β • (monomial (β.mapDomain Subtype.val) (1 : K) • m i) ∈
          𝒬 (natToIntMultigrade (α i + β.mapDomain Subtype.val)) := by
        rw [← hdeg_eq β]
        refine Submodule.smul_mem _ _ ?_
        change _ ∈ 𝒬 (natToIntMultigrade (β.mapDomain Subtype.val) +ᵥ natToIntMultigrade (α i))
        exact SetLike.GradedSMul.smul_mem (monomial_mem_multigradedPiece _ _) (hm_deg i)
      rw [multigradeProj_of_mem_same 𝒬 hmemβ, smul_subquotCoset] at h0
      have hcone : MemExponentCone (α i) (Z i) (α i + β.mapDomain Subtype.val) :=
        memExponentCone_iff_exists_mapDomain.mpr ⟨β, rfl⟩
      have hmemE := hP.1 i _ hcone
      exact subquotCoset_ne_zero hmemE.1 hmemE.2 ((smul_eq_zero.mp h0).resolve_left hne)
    · intro δ _ hδβ
      rw [stanleyEval_monomial]
      have hmemδ : f.coeff δ • (monomial (δ.mapDomain Subtype.val) (1 : K) • m i) ∈
          𝒬 (natToIntMultigrade (α i + δ.mapDomain Subtype.val)) := by
        rw [← hdeg_eq δ]
        refine Submodule.smul_mem _ _ ?_
        change _ ∈ 𝒬 (natToIntMultigrade (δ.mapDomain Subtype.val) +ᵥ natToIntMultigrade (α i))
        exact SetLike.GradedSMul.smul_mem (monomial_mem_multigradedPiece _ _) (hm_deg i)
      refine multigradeProj_of_mem_ne 𝒬 hmemδ fun heq ↦ hδβ ?_
      exact Finsupp.mapDomain_injective Subtype.val_injective
        (add_left_cancel (natToIntMultigrade_injective heq))
    · intro hnot
      exact absurd (mem_support_iff.mpr hne) hnot
  refine ⟨fun i ↦ ⟨⟨_, hm_deg i⟩, ?_⟩,
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_⟩
  · intro f g hfg
    rw [← sub_eq_zero] at hfg ⊢
    rw [← map_sub] at hfg
    ext β
    apply hproj_zero i (f - g) β
    change multigradeProj 𝒬 _ _ = 0
    rw [hfg, map_zero]
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero
      (fun idx : Fin r ↦ stanleySubspace K (m idx) (Z idx))]
    intro s v hv hv0 i₀ hi₀
    obtain ⟨f₀, hf₀⟩ := hv i₀ hi₀
    suffices hf₀_zero : f₀ = 0 by rw [← hf₀, hf₀_zero, map_zero]
    ext β₀
    let γ := α i₀ + β₀.mapDomain (Subtype.val : ↥(Z i₀) → σ)
    have hcone₀ : MemExponentCone (α i₀) (Z i₀) γ :=
      memExponentCone_iff_exists_mapDomain.mpr ⟨β₀, rfl⟩
    have hγE : γ ∈ {δ : σ →₀ ℕ | monomial δ (1 : K) ∈ J ∧ monomial δ (1 : K) ∉ I} :=
      hP.1 i₀ γ hcone₀
    obtain ⟨_, _, huniq⟩ := hP.2 γ hγE
    apply hproj_zero i₀ f₀ β₀
    have hsum_proj : ∑ j ∈ s, multigradeProj 𝒬 (natToIntMultigrade γ) (v j) = 0 := by
      rw [← map_sum, hv0, map_zero]
    rw [Finset.sum_eq_single i₀] at hsum_proj
    · change (DirectSum.decompose 𝒬 (v i₀) (natToIntMultigrade γ) : ↥JSub ⧸ ICom) = 0 at hsum_proj
      rw [hf₀]
      exact hsum_proj
    · intro j hjs hji₀
      by_contra hne_j
      obtain ⟨fj, hfj⟩ := hv j hjs
      change (DirectSum.decompose 𝒬 (v j) (natToIntMultigrade γ) : ↥JSub ⧸ ICom) ≠ 0 at hne_j
      have hstan_ne :
          (DirectSum.decompose 𝒬 (stanleyEval K (m j) (Z j) fj) (natToIntMultigrade γ) :
            ↥JSub ⧸ ICom) ≠ 0 := by
        rwa [← hfj] at hne_j
      obtain ⟨βj, _, hdeg_j, _⟩ :=
        exists_monomial_of_decompose_stanleyEval_ne_zero (ℳ := 𝒬) (hm_deg j) hstan_ne
      rw [add_comm, ← map_add] at hdeg_j
      have hconej : MemExponentCone (α j) (Z j) γ :=
        memExponentCone_iff_exists_mapDomain.mpr ⟨βj, natToIntMultigrade_injective hdeg_j⟩
      exact hji₀ ((huniq j hconej).trans (huniq i₀ hcone₀).symm)
    · intro hnot; exact absurd hi₀ hnot
  · rw [eq_top_iff, ← (DirectSum.Decomposition.isInternal 𝒬).submodule_iSup_eq_top, iSup_le_iff]
    intro a q hq
    by_cases hq0 : q = 0
    · rw [hq0]; exact Submodule.zero_mem _
    · obtain ⟨γ, hγJ, hγI, c, _, _, rfl⟩ := eq_smul_subquotCoset_of_mem_piece hJ hq hq0
      obtain ⟨i, hconei, _⟩ := hP.2 γ ⟨hγJ, hγI⟩
      obtain ⟨β, rfl⟩ := memExponentCone_iff_exists_mapDomain.mp hconei
      refine Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem i ⟨monomial β 1, ?_⟩)
      rw [stanleyEval_monomial, one_smul]
      exact smul_subquotCoset I J _ _ _

private lemma exists_conePartition_of_isStanleyDecomposition_subquotient
    {I J : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J)
    {r : ℕ}
    {m : Fin r →
      ↥(J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)) ⧸
        Submodule.comap (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))}
    {Z : Fin r → Finset σ}
    (hD : IsStanleyDecomposition
      (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ)
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))) m Z) :
    ∃ α : Fin r → (σ →₀ ℕ),
      IsExponentConePartition
        {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ J ∧ monomial γ (1 : K) ∉ I} α Z := by
  classical
  let S := MvPolynomial σ K
  let JSub : Submodule S S := J
  let ICom : Submodule S ↥JSub := Submodule.comap JSub.subtype (I : Submodule S S)
  let 𝒥 := submoduleMultigradedPiece (multigradedPiece K σ) JSub
  let _ : DirectSum.Decomposition 𝒥 :=
    submoduleDecomposition hJ.isHomogeneous_multigradedPiece
  have hICom_hom : ICom.IsHomogeneous 𝒥 := by
    intro a y hy
    change y ∈ Submodule.comap JSub.subtype (I : Submodule S S) at hy
    change _ ∈ Submodule.comap JSub.subtype (I : Submodule S S)
    rw [Submodule.mem_comap] at hy ⊢
    have hcoe : ((DirectSum.decompose 𝒥 y a : ↥JSub) : S) =
        (DirectSum.decompose (multigradedPiece K σ) (y : S) a : S) :=
      DirectSum.map_decompose_shift 𝒥 (multigradedPiece K σ) JSub.subtype.toAddMonoidHom
        id Function.injective_id (fun _ _ hu ↦ hu) a y
    change (((DirectSum.decompose 𝒥 y a : ↥JSub) : S)) ∈ I
    rw [hcoe]
    exact hI.isHomogeneous_multigradedPiece a hy
  let 𝒬 := quotientMultigradedPiece 𝒥 ICom
  let _ : DirectSum.Decomposition 𝒬 := quotientDecomposition hICom_hom
  have hgen_data : ∀ i : Fin r, ∃ (α_i : σ →₀ ℕ) (hαJ : monomial α_i (1 : K) ∈ J)
      (_ : monomial α_i (1 : K) ∉ I) (c_i : K),
      m i ∈ 𝒬 (natToIntMultigrade α_i) ∧ c_i ≠ 0 ∧
        m i = c_i • subquotCoset I J α_i hαJ := by
    intro i
    obtain ⟨a, ha⟩ := (hD.1 i).1
    obtain ⟨γ, hγJ, hγI, c, rfl, hc_ne, hmi⟩ :=
      eq_smul_subquotCoset_of_mem_piece hJ ha (hD.1 i).ne_zero
    exact ⟨γ, hγJ, hγI, c, ha, hc_ne, hmi⟩
  choose α hαJ _ c hm_deg hc_ne hm_eq using hgen_data
  have heval_mon : ∀ (i : Fin r) (β : ↥(Z i) →₀ ℕ)
      (hγJ : monomial (α i + β.mapDomain Subtype.val) (1 : K) ∈ J),
      stanleyEval K (m i) (Z i) (monomial β (c i)⁻¹) =
        subquotCoset I J (α i + β.mapDomain Subtype.val) hγJ := by
    intro i β _
    rw [stanleyEval_monomial, hm_eq i, smul_comm (monomial _ _), smul_smul,
      inv_mul_cancel₀ (hc_ne i), one_smul, smul_subquotCoset]
  refine ⟨α, fun i γ hcone ↦ ?_, fun γ ⟨hγJ, hγI⟩ ↦ ?_⟩
  · obtain ⟨β, rfl⟩ := memExponentCone_iff_exists_mapDomain.mp hcone
    have hγJ : monomial (α i + β.mapDomain Subtype.val) (1 : K) ∈ J :=
      monomial_one_mem_of_le (fun k ↦ Nat.le_add_right (α i k) _) (hαJ i)
    refine ⟨hγJ, fun hγI ↦ ?_⟩
    have hcos0 : subquotCoset I J (α i + β.mapDomain Subtype.val) hγJ = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hγI
    have hev0 : stanleyEval K (m i) (Z i) (monomial β (c i)⁻¹) =
        stanleyEval K (m i) (Z i) 0 := by
      rw [heval_mon i β hγJ, hcos0, map_zero]
    have hmon0 := (hD.1 i).2 hev0
    have hcinv0 : (c i)⁻¹ = 0 := by
      have := congrArg (fun p ↦ p.coeff β) hmon0
      simpa using this
    exact inv_ne_zero (hc_ne i) hcinv0
  · have hmem_top : subquotCoset I J γ hγJ ∈ ⨆ i : Fin r, stanleySubspace K (m i) (Z i) := by
      rw [hD.2.submodule_iSup_eq_top]; trivial
    obtain ⟨v, hv, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hmem_top
    have hproj : ∑ i ∈ v.support,
        (DirectSum.decompose 𝒬 (v i) (natToIntMultigrade γ) : ↥JSub ⧸ ICom) =
        subquotCoset I J γ hγJ := by
      have := congrArg (multigradeProj 𝒬 (natToIntMultigrade γ)) hsum
      rw [multigradeProj_of_mem_same 𝒬 (subquotCoset_mem_piece I J γ hγJ), Finsupp.sum,
        map_sum] at this
      exact this
    obtain ⟨i₀, _, hi₀_ne⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (hproj.symm ▸ subquotCoset_ne_zero hγJ hγI)
    obtain ⟨f₀, hfv₀⟩ := hv i₀
    have hstan_ne :
        (DirectSum.decompose 𝒬 (stanleyEval K (m i₀) (Z i₀) f₀) (natToIntMultigrade γ) :
          ↥JSub ⧸ ICom) ≠ 0 := by
      rwa [hfv₀]
    obtain ⟨β₀, _, hdeg₀, _⟩ :=
      exists_monomial_of_decompose_stanleyEval_ne_zero (ℳ := 𝒬) (hm_deg i₀) hstan_ne
    rw [add_comm, ← map_add] at hdeg₀
    have hcone₀ : MemExponentCone (α i₀) (Z i₀) γ :=
      memExponentCone_iff_exists_mapDomain.mpr ⟨β₀, natToIntMultigrade_injective hdeg₀⟩
    refine ⟨i₀, hcone₀, fun j hconej ↦ ?_⟩
    by_contra hji₀
    obtain ⟨βj, hβj⟩ := memExponentCone_iff_exists_mapDomain.mp hconej
    obtain ⟨β₀', hβ₀'⟩ := memExponentCone_iff_exists_mapDomain.mp hcone₀
    let u : ↥JSub ⧸ ICom := subquotCoset I J γ hγJ
    have hu_i₀ : u ∈ stanleySubspace K (m i₀) (Z i₀) := by
      refine ⟨monomial β₀' (c i₀)⁻¹, ?_⟩
      have := heval_mon i₀ β₀' (hβ₀'.symm ▸ hγJ)
      simpa [u, hβ₀'] using this
    have hu_j : -u ∈ stanleySubspace K (m j) (Z j) := by
      refine ⟨-monomial βj (c j)⁻¹, ?_⟩
      have := heval_mon j βj (hβj.symm ▸ hγJ)
      rw [map_neg]
      congr 1
      simpa [u, hβj] using this
    let w : Fin r → ↥JSub ⧸ ICom := fun k ↦ if k = i₀ then u else if k = j then -u else 0
    have hw_mem : ∀ k ∈ ({i₀, j} : Finset (Fin r)), w k ∈ stanleySubspace K (m k) (Z k) := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · simpa [w] using hu_i₀
      · rw [Finset.mem_singleton.mp hk']
        simpa [w, hji₀] using hu_j
    have hw_sum : ∑ k ∈ ({i₀, j} : Finset (Fin r)), w k = 0 := by
      rw [Finset.sum_pair (Ne.symm hji₀)]
      simp [w, hji₀]
    have hu0 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero
      (fun k : Fin r ↦ stanleySubspace K (m k) (Z k))).mp
      hD.2.submodule_iSupIndep {i₀, j} w hw_mem hw_sum i₀ (Finset.mem_insert_self i₀ _)
    exact subquotCoset_ne_zero hγJ hγI (by simpa [w] using hu0)

/-- Combinatorial formula for the Stanley depth of a monomial subquotient `J / I`. -/
theorem stanleyDepth_monomialSubquotient_eq_sSup_conePartition
    {I J : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) :
    stanleyDepth
      (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ)
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))) =
      sSup {d : ℕ∞ | ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
        IsExponentConePartition
          {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ J ∧ monomial γ (1 : K) ∉ I} α Z ∧
        d = decompStanleyDepth Z} := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨r, m, Z, hD, rfl⟩
    obtain ⟨α, hP⟩ := exists_conePartition_of_isStanleyDecomposition_subquotient hI hJ hD
    exact le_sSup ⟨r, α, Z, hP, rfl⟩
  · rintro _ ⟨r, α, Z, hP, rfl⟩
    exact decompStanleyDepth_le_stanleyDepth
      (isStanleyDecomposition_subquotient_of_conePartition hI hJ hP)

/-- Combinatorial formula for the Stanley depth of a monomial quotient `S ⧸ I`. -/
theorem stanleyDepth_quotient_eq_sSup_conePartition
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) :
    stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ)
      (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) =
      sSup {d : ℕ∞ | ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
        IsExponentConePartition {γ : σ →₀ ℕ | monomial γ (1 : K) ∉ I} α Z ∧
        d = decompStanleyDepth Z} := by
  let S := MvPolynomial σ K
  let TSub : Submodule S S := (⊤ : Ideal S)
  let ISub : Submodule S S := I
  let ICom : Submodule S ↥TSub := Submodule.comap TSub.subtype ISub
  let f : (↥TSub ⧸ ICom) →ₗ[S] (S ⧸ ISub) :=
    ICom.liftQ (ISub.mkQ.comp TSub.subtype) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_comap.mp hx)
  let g : (S ⧸ ISub) →ₗ[S] (↥TSub ⧸ ICom) :=
    ISub.liftQ (ICom.mkQ.comp Submodule.topEquiv.symm.toLinearMap) (by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_comap.mpr hx)
  let e : (↥TSub ⧸ ICom) ≃ₗ[S] (S ⧸ ISub) :=
    LinearEquiv.ofLinearMap f g
      (LinearMap.ext fun q ↦ by
        induction q using Submodule.Quotient.induction_on with | H p => rfl)
      (LinearMap.ext fun q ↦ by
        induction q using Submodule.Quotient.induction_on with | H y =>
          rcases y with ⟨p, _⟩; rfl)
  have he : ∀ a q,
      q ∈ quotientMultigradedPiece (submoduleMultigradedPiece (multigradedPiece K σ) TSub) ICom a ↔
        e q ∈ quotientMultigradedPiece (multigradedPiece K σ) ISub a := by
    intro a q
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨p, _⟩, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, hpq⟩
      have hpe : e (Submodule.Quotient.mk ⟨p, trivial⟩) = (ISub.mkQ.restrictScalars K) p := rfl
      refine ⟨⟨p, trivial⟩, hp, e.injective ?_⟩
      exact hpe.trans hpq
  rw [← stanleyDepth_congr e he,
    stanleyDepth_monomialSubquotient_eq_sSup_conePartition hI isMonomialIdeal_top]
  have hset : {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ (⊤ : Ideal S) ∧ monomial γ (1 : K) ∉ I} =
      {γ : σ →₀ ℕ | monomial γ (1 : K) ∉ I} := by
    ext γ; simp
  rw [hset]

/-- Combinatorial formula for the Stanley depth of a monomial ideal `J ⊆ S`. -/
theorem stanleyDepth_ideal_eq_sSup_conePartition
    {J : Ideal (MvPolynomial σ K)} (hJ : IsMonomialIdeal J) :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
      (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) =
      sSup {d : ℕ∞ | ∃ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
        IsExponentConePartition {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ J} α Z ∧
        d = decompStanleyDepth Z} := by
  let S := MvPolynomial σ K
  let JSub : Submodule S S := J
  let BSub : Submodule S S := (⊥ : Ideal S)
  let BCom : Submodule S ↥JSub := Submodule.comap JSub.subtype BSub
  have hbot : BCom = ⊥ := by
    ext ⟨p, _⟩
    change _ ∈ Submodule.comap JSub.subtype BSub ↔ _
    simp [BSub]
  let e : (↥JSub ⧸ BCom) ≃ₗ[S] ↥JSub := Submodule.quotEquivOfEqBot BCom hbot
  have he : ∀ a q,
      q ∈ quotientMultigradedPiece (submoduleMultigradedPiece (multigradedPiece K σ) JSub) BCom a ↔
        e q ∈ submoduleMultigradedPiece (multigradedPiece K σ) JSub a := by
    intro a q
    refine ⟨?_, fun hq ↦ ⟨e q, hq, e.injective (by simp [e])⟩⟩
    rintro ⟨y, hy, rfl⟩
    simpa [e] using hy
  rw [← stanleyDepth_congr e he,
    stanleyDepth_monomialSubquotient_eq_sSup_conePartition isMonomialIdeal_bot hJ]
  have hset : {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ J ∧ monomial γ (1 : K) ∉ (⊥ : Ideal S)} =
      {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ J} := by
    ext γ
    simp
  rw [hset]

/-- Lower bound on `stanleyDepth` of `J / I` from an exponent cone partition. -/
theorem IsExponentConePartition.le_stanleyDepth_monomialSubquotient
    {I J : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J)
    {r : ℕ} {α : Fin r → (σ →₀ ℕ)} {Z : Fin r → Finset σ}
    (hP : IsExponentConePartition
      {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ J ∧ monomial γ (1 : K) ∉ I} α Z) :
    decompStanleyDepth Z ≤
      stanleyDepth (quotientMultigradedPiece
        (submoduleMultigradedPiece (multigradedPiece K σ)
          (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
        (Submodule.comap (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
          (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))) := by
  rw [stanleyDepth_monomialSubquotient_eq_sSup_conePartition hI hJ]
  exact le_sSup ⟨r, α, Z, hP, rfl⟩

/-- Lower bound on `stanleyDepth` of `S ⧸ I` from an exponent cone partition. -/
theorem IsExponentConePartition.le_stanleyDepth_quotient
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I)
    {r : ℕ} {α : Fin r → (σ →₀ ℕ)} {Z : Fin r → Finset σ}
    (hP : IsExponentConePartition {γ : σ →₀ ℕ | monomial γ (1 : K) ∉ I} α Z) :
    decompStanleyDepth Z ≤
      stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ)
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  rw [stanleyDepth_quotient_eq_sSup_conePartition hI]
  exact le_sSup ⟨r, α, Z, hP, rfl⟩

/-- Lower bound on `stanleyDepth` of `J` from an exponent cone partition. -/
theorem IsExponentConePartition.le_stanleyDepth_ideal
    {J : Ideal (MvPolynomial σ K)} (hJ : IsMonomialIdeal J)
    {r : ℕ} {α : Fin r → (σ →₀ ℕ)} {Z : Fin r → Finset σ}
    (hP : IsExponentConePartition {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ J} α Z) :
    decompStanleyDepth Z ≤
      stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
        (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) := by
  rw [stanleyDepth_ideal_eq_sSup_conePartition hJ]
  exact le_sSup ⟨r, α, Z, hP, rfl⟩

/-- Upper bound on `stanleyDepth` of `J / I` by bounding every exponent cone partition. -/
theorem stanleyDepth_monomialSubquotient_le_of_conePartition
    {I J : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) (hJ : IsMonomialIdeal J) {d : ℕ∞}
    (h : ∀ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
      IsExponentConePartition
        {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ J ∧ monomial γ (1 : K) ∉ I} α Z →
      decompStanleyDepth Z ≤ d) :
    stanleyDepth (quotientMultigradedPiece
      (submoduleMultigradedPiece (multigradedPiece K σ)
        (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))
      (Submodule.comap (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K)).subtype
        (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K)))) ≤ d := by
  rw [stanleyDepth_monomialSubquotient_eq_sSup_conePartition hI hJ]
  refine sSup_le ?_
  rintro _ ⟨r, α, Z, hP, rfl⟩
  exact h r α Z hP

/-- Upper bound on `stanleyDepth` of `S ⧸ I` by bounding every exponent cone partition. -/
theorem stanleyDepth_quotient_le_of_conePartition
    {I : Ideal (MvPolynomial σ K)} (hI : IsMonomialIdeal I) {d : ℕ∞}
    (h : ∀ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
      IsExponentConePartition {γ : σ →₀ ℕ | monomial γ (1 : K) ∉ I} α Z →
      decompStanleyDepth Z ≤ d) :
    stanleyDepth (quotientMultigradedPiece (multigradedPiece K σ)
      (I : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) ≤ d := by
  rw [stanleyDepth_quotient_eq_sSup_conePartition hI]
  refine sSup_le ?_
  rintro _ ⟨r, α, Z, hP, rfl⟩
  exact h r α Z hP

/-- Upper bound on `stanleyDepth` of `J` by bounding every exponent cone partition. -/
theorem stanleyDepth_ideal_le_of_conePartition
    {J : Ideal (MvPolynomial σ K)} (hJ : IsMonomialIdeal J) {d : ℕ∞}
    (h : ∀ (r : ℕ) (α : Fin r → (σ →₀ ℕ)) (Z : Fin r → Finset σ),
      IsExponentConePartition {γ : σ →₀ ℕ | monomial γ (1 : K) ∈ J} α Z →
      decompStanleyDepth Z ≤ d) :
    stanleyDepth (submoduleMultigradedPiece (multigradedPiece K σ)
      (J : Submodule (MvPolynomial σ K) (MvPolynomial σ K))) ≤ d := by
  rw [stanleyDepth_ideal_eq_sSup_conePartition hJ]
  refine sSup_le ?_
  rintro _ ⟨r, α, Z, hP, rfl⟩
  exact h r α Z hP

end SubquotientBridge

/-! ### 3. Nontrivial positive and negative exponent cone partition witnesses -/

/-- On `Fin 2 →₀ ℕ`, `0 + ℕ^{0}` and `e₁ + ℕ^{0, 1}` partition `Set.univ`, whereas replacing the
second variable set by `{0}` fails to cover `2 • e₁`. -/
theorem exists_isExponentConePartition_and_not :
    (∃ (α : Fin 2 → (Fin 2 →₀ ℕ)) (Z : Fin 2 → Finset (Fin 2)),
      IsExponentConePartition Set.univ α Z) ∧
    (∃ (α : Fin 2 → (Fin 2 →₀ ℕ)) (Z : Fin 2 → Finset (Fin 2)),
      ¬ IsExponentConePartition Set.univ α Z) := by
  refine ⟨⟨![0, Finsupp.single 1 1], ![{0}, {0, 1}],
    fun _ _ _ ↦ Set.mem_univ _, fun γ _ ↦ ?_⟩,
    ⟨![0, Finsupp.single 1 1], ![{0}, {0}], fun hP ↦ ?_⟩⟩
  · by_cases hγ1 : γ 1 = 0
    · refine ⟨0, ⟨fun _ ↦ Nat.zero_le _, fun k hk ↦ ?_⟩, fun i hi ↦ ?_⟩
      · fin_cases k
        · exact Finset.mem_singleton_self 0
        · simp [hγ1] at hk
      · fin_cases i
        · rfl
        · exfalso
          have hle := hi.1 1
          simp [hγ1] at hle
    · refine ⟨1, ⟨fun k ↦ ?_, fun k _ ↦ ?_⟩, fun i hi ↦ ?_⟩
      · fin_cases k
        · simp
        · change (Finsupp.single (1 : Fin 2) 1) 1 ≤ γ 1
          simp only [Fin.isValue, Finsupp.single_eq_same]
          omega
      · fin_cases k <;> simp
      · fin_cases i
        · exfalso
          have hmem := hi.2 1 (by simp; omega)
          simp at hmem
        · rfl
  · obtain ⟨i, hi, _⟩ := hP.2 (Finsupp.single 1 2) (Set.mem_univ _)
    fin_cases i
    · have hmem := hi.2 1 (by simp)
      simp at hmem
    · have hmem := hi.2 1 (by simp)
      simp at hmem

end MvPolynomial
