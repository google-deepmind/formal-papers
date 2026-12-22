module

public import PaperLib.Algebra.EvolutionAlgebra.Support
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Unique Natural Bases, Property (2LI), and Support-Rank Rigidity

The Boudi--Cabrera Casado--Siles Molina support-rank theorem (`mul_self_eq_zero_of_mem_support`,
`finrank_span_mul_self_support_eq_one`), Property (2LI) (`HasProperty2LI`), natural-basis
uniqueness (`HasUniqueNaturalBasis`, `hasUniqueNaturalBasis_iff_hasProperty2LI`), degenerate
non-uniqueness in dimension `≥ 2`, and the monomial automorphism semidirect-product embedding
(`monomialAutHom`, `injective_monomialAutHom_of_hasProperty2LI`).

## Main declarations

- **Boudi--Cabrera Casado--Siles Molina support-rank theorem** (`EvolutionAlgebra`):
  `mul_self_eq_zero_of_mem_support`, `finrank_span_mul_self_support_eq_one`
- **Monomial basis equivalence and unique natural bases** (`EvolutionAlgebra`):
  `IsMonomialBasisEquiv`, `isMonomialBasisEquiv_def`, `isMonomialBasisEquiv_iff`,
  `HasUniqueNaturalBasis`, `hasUniqueNaturalBasis_def`, `hasUniqueNaturalBasis_iff`,
  `hasUniqueNaturalBasis_iff_of_isNaturalBasis`,
  `IsNaturalBasis.isMonomialBasisEquiv_of_hasUniqueNaturalBasis`
- **Property (2LI) and characterization of unique natural bases** (`EvolutionAlgebra`):
  `HasProperty2LI`, `hasProperty2LI_def`, `hasProperty2LI_iff`,
  `hasProperty2LI_iff_forall_smul_eq_zero`, `hasProperty2LI_of_isMonomialBasisEquiv`,
  `HasUniqueNaturalBasis.of_hasProperty2LI`, `exists_naturalBasis_pair_of_mul_self_eq_smul`,
  `hasUniqueNaturalBasis_iff_hasProperty2LI`,
  `not_hasUniqueNaturalBasis_and_not_hasProperty2LI_of_not_isNonDegenerate`
- **Monomial automorphism embedding** (`EvolutionAlgebra`):
  `monomialSemidirectAction`, `monomialSemidirectAction_apply`, `monomialAutHom`,
  `monomialAutHom_apply_basis`, `injective_monomialAutHom_of_hasProperty2LI`

## References

* Desamparados Fernández-Ternero, Víctor M. Gómez-Sousa, Juan Núñez-Valdés, *Set of evolution
  operators of an evolution algebra*, arXiv:2301.08480 (2023) (source licensed under CC BY 4.0).
-/

open scoped NonUnitalAlgEquiv

namespace EvolutionAlgebra

/-! ### 1. Boudi--Cabrera Casado--Siles Molina support-rank theorem -/

section SupportRankTheorem
variable {ι κ K E : Type*} [Finite ι] [Field K] [NonUnitalNonAssocRing E] [Module K E]
  [IsScalarTower K E E] [SMulCommClass K E E]

private lemma exists_surjective_eval_support_mul (b : Module.Basis ι K E) (hb : IsNaturalBasis b)
    (c : Module.Basis κ K E) (hc : IsNaturalBasis c) (j : κ) :
    let S := support b (c j)
    let T : (S → K) →ₗ[K] E :=
      { toFun := fun f ↦ ∑ i : S, f i • (b i.val * b i.val)
        map_add' := fun f g ↦ by
          simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r f ↦ by
          simp_rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← smul_smul, Finset.smul_sum] }
    LinearMap.range T = Submodule.span K ((fun i ↦ b i * b i) '' (S : Set ι)) ∧
      ∃ (_ : Fintype κ) (Φ : (κ → K) →ₗ[K] (S → K)),
        Function.Surjective Φ ∧ ∀ y : κ → K, T (Φ y) = y j • (c j * c j) := by
  classical
  have := Fintype.ofFinite ι
  have : Module.Finite K E := Module.Finite.of_basis b
  have : Finite κ := Module.Finite.finite_basis c
  have hfinκ : Fintype κ := Fintype.ofFinite κ
  intro S T
  have hrange : LinearMap.range T =
      Submodule.span K ((fun i ↦ b i * b i) '' (S : Set ι)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨f, rfl⟩
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val, i.property, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨Pi.single ⟨i, hi⟩ 1, ?_⟩
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro k _ hki
        simp [Pi.single_eq_of_ne hki]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
  refine ⟨hrange, hfinκ, ?_⟩
  let Φ : (κ → K) →ₗ[K] (S → K) :=
    { toFun := fun y i ↦ b.repr (c j) i.val * b.repr (∑ k : κ, y k • c k) i.val
      map_add' := fun y₁ y₂ ↦ by
        ext i
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, map_add, add_apply,
          mul_add]
      map_smul' := fun r y ↦ by
        ext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum,
          map_smul, smul_apply]
        ring }
  refine ⟨Φ, ?_, ?_⟩
  · intro z
    let w : ι → K := fun i ↦ if hi : i ∈ S then (b.repr (c j) i)⁻¹ * z ⟨i, hi⟩ else 0
    let v : E := ∑ i : ι, w i • b i
    refine ⟨c.repr v, funext fun i ↦ ?_⟩
    have hcv : ∑ k : κ, c.repr v k • c k = v := c.sum_repr v
    have hbv : b.repr v i.val = (b.repr (c j) i.val)⁻¹ * z i := by
      change (b.coord i.val) (∑ k : ι, w k • b k) = _
      rw [map_sum, Finset.sum_eq_single i.val]
      · simp [w, i.property, b.repr_self]
      · intro k _ hki
        simp [b.repr_self, Finsupp.single_eq_of_ne hki.symm]
      · intro hk; exact (hk (Finset.mem_univ _)).elim
    have hnz : b.repr (c j) i.val ≠ 0 := mem_support_iff.mp i.property
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, hcv, hbv, mul_inv_cancel_left₀ hnz]
  · intro y
    let v : E := ∑ k : κ, y k • c k
    have hT : T (Φ y) = ∑ i ∈ S, (b.repr (c j) i * b.repr v i) • (b i * b i) := by
      simp only [T, Φ, LinearMap.coe_mk, AddHom.coe_mk]
      exact Finset.sum_coe_sort S fun i ↦ (b.repr (c j) i * b.repr v i) • (b i * b i)
    rw [hT, ← hb.mul_eq_sum_support (c j) v]
    dsimp only [v]
    rw [Finset.mul_sum, Finset.sum_eq_single j]
    · rw [mul_smul_comm]
    · intro k _ hkj
      rw [mul_smul_comm, (isNaturalBasis_iff c).mp hc j k hkj.symm, smul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- **Boudi--Cabrera Casado--Siles Molina support-zero theorem**: if `b` and `c` are natural bases
of a finite-dimensional evolution algebra over a field `K` and `c j * c j = 0`, then
`b i * b i = 0` for every `i ∈ support b (c j)`. -/
public theorem mul_self_eq_zero_of_mem_support (b : Module.Basis ι K E) (hb : IsNaturalBasis b)
    (c : Module.Basis κ K E) (hc : IsNaturalBasis c) (j : κ) (hcj : c j * c j = 0) :
    ∀ i ∈ support b (c j), b i * b i = 0 := by
  obtain ⟨hrange, _, Φ, hΦ, hval⟩ := exists_surjective_eval_support_mul b hb c hc j
  intro i hi
  have hmem : b i * b i ∈ Submodule.span K ((fun k ↦ b k * b k) '' (support b (c j) : Set ι)) :=
    Submodule.subset_span ⟨i, hi, rfl⟩
  rw [← hrange] at hmem
  obtain ⟨z, hz⟩ := hmem
  obtain ⟨y, rfl⟩ := hΦ z
  rw [← hz, hval y, hcj, smul_zero]

/-- **Boudi--Cabrera Casado--Siles Molina support-rank theorem**: if `b` and `c` are natural bases
of a finite-dimensional evolution algebra over a field `K` and `c j * c j ≠ 0`, then the squares
`{b i * b i | i ∈ support b (c j)}` span a `1`-dimensional subspace. -/
public theorem finrank_span_mul_self_support_eq_one (b : Module.Basis ι K E)
    (hb : IsNaturalBasis b) (c : Module.Basis κ K E) (hc : IsNaturalBasis c) (j : κ)
    (hcj : c j * c j ≠ 0) :
    Module.finrank K
      (Submodule.span K ((fun i ↦ b i * b i) '' (support b (c j) : Set ι))) = 1 := by
  classical
  obtain ⟨hrange, _, Φ, hΦ, hval⟩ := exists_surjective_eval_support_mul b hb c hc j
  have heq : Submodule.span K ((fun i ↦ b i * b i) '' (support b (c j) : Set ι)) =
      Submodule.span K {c j * c j} := by
    rw [← hrange]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨y, rfl⟩ := hΦ z
      rw [hval y]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Φ (fun k ↦ if k = j then 1 else 0), ?_⟩
      rw [hval]
      simp
  rw [heq]
  exact finrank_span_singleton hcj

end SupportRankTheorem

/-! ### 2. Monomial basis equivalence, Property (2LI), and unique natural bases -/

section UniqueBasisAnd2LI
variable {ι κ R K E : Type*}

/-- Two bases `b` and `c` are monomial-equivalent if `c` is obtained from `b` by a permutation of
indices and multiplication by unit scalars. -/
@[expose] public def IsMonomialBasisEquiv [Semiring R] [AddCommMonoid E] [Module R E]
    (b : Module.Basis ι R E) (c : Module.Basis κ R E) : Prop :=
  ∃ (σ : κ ≃ ι) (t : κ → Rˣ), ∀ j : κ, c j = (t j : R) • b (σ j)

/-- Definitional unfolding of `EvolutionAlgebra.IsMonomialBasisEquiv`. -/
public theorem isMonomialBasisEquiv_def [Semiring R] [AddCommMonoid E] [Module R E]
    (b : Module.Basis ι R E) (c : Module.Basis κ R E) :
    IsMonomialBasisEquiv b c =
      ∃ (σ : κ ≃ ι) (t : κ → Rˣ), ∀ j : κ, c j = (t j : R) • b (σ j) := rfl

public theorem isMonomialBasisEquiv_iff [Semiring R] [AddCommMonoid E] [Module R E]
    (b : Module.Basis ι R E) (c : Module.Basis κ R E) :
    IsMonomialBasisEquiv b c ↔
      ∃ (σ : κ ≃ ι) (t : κ → Rˣ), ∀ j : κ, c j = (t j : R) • b (σ j) := Iff.rfl

private lemma isMonomialBasisEquiv_symm [Semiring R] [AddCommMonoid E] [Module R E]
    {b : Module.Basis ι R E} {c : Module.Basis κ R E} (h : IsMonomialBasisEquiv b c) :
    IsMonomialBasisEquiv c b := by
  obtain ⟨σ, t, ht⟩ := h
  refine ⟨σ.symm, fun i ↦ (t (σ.symm i))⁻¹, fun i ↦ ?_⟩
  rw [ht (σ.symm i), σ.apply_symm_apply, smul_smul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_smul]

private lemma isMonomialBasisEquiv_trans {μ : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    {b : Module.Basis ι R E} {c : Module.Basis κ R E} {d : Module.Basis μ R E}
    (hbc : IsMonomialBasisEquiv b c) (hcd : IsMonomialBasisEquiv c d) :
    IsMonomialBasisEquiv b d := by
  obtain ⟨σ, t, ht⟩ := hbc
  obtain ⟨τ, s, hs⟩ := hcd
  refine ⟨τ.trans σ, fun k ↦ s k * t (τ k), fun k ↦ ?_⟩
  rw [hs k, ht (τ k), smul_smul, Units.val_mul]
  rfl

variable (K E) in
/-- A finite-dimensional evolution algebra `E` over a field `K` has a unique natural basis if any
two natural bases are equal up to index permutation and nonzero scalar multiples. -/
@[expose] public def HasUniqueNaturalBasis [Field K] [NonUnitalNonAssocRing E]
    [Module K E] : Prop :=
  ∀ (b c : Module.Basis (Fin (Module.finrank K E)) K E),
    IsNaturalBasis b → IsNaturalBasis c → IsMonomialBasisEquiv b c

/-- Definitional unfolding of `EvolutionAlgebra.HasUniqueNaturalBasis`. -/
public theorem hasUniqueNaturalBasis_def [Field K] [NonUnitalNonAssocRing E] [Module K E] :
    HasUniqueNaturalBasis K E =
      (∀ (b c : Module.Basis (Fin (Module.finrank K E)) K E),
        IsNaturalBasis b → IsNaturalBasis c → IsMonomialBasisEquiv b c) := rfl

public theorem hasUniqueNaturalBasis_iff [Field K] [NonUnitalNonAssocRing E]
    [Module K E] :
    HasUniqueNaturalBasis K E ↔
      ∀ (b c : Module.Basis (Fin (Module.finrank K E)) K E),
        IsNaturalBasis b → IsNaturalBasis c → IsMonomialBasisEquiv b c := Iff.rfl

/-- Characterization of `HasUniqueNaturalBasis K E` with respect to any fixed finite natural basis
`b : Module.Basis ι K E`. -/
public theorem hasUniqueNaturalBasis_iff_of_isNaturalBasis [Finite ι] [Field K]
    [NonUnitalNonAssocRing E] [Module K E] (b : Module.Basis ι K E) (hb : IsNaturalBasis b) :
    HasUniqueNaturalBasis K E ↔
      ∀ (c : Module.Basis ι K E), IsNaturalBasis c →
        ∃ (σ : Equiv.Perm ι) (t : ι → Kˣ), ∀ i : ι, c i = (t i : K) • b (σ i) := by
  classical
  have := Fintype.ofFinite ι
  have hcard : Fintype.card ι = Module.finrank K E := (Module.finrank_eq_card_basis b).symm
  let e : ι ≃ Fin (Module.finrank K E) := Fintype.equivFinOfCardEq hcard
  let b₀ : Module.Basis (Fin (Module.finrank K E)) K E := b.reindex e
  have hb₀ : IsNaturalBasis b₀ := fun i j hij ↦ by
    simp only [b₀, Module.Basis.reindex_apply]
    exact (isNaturalBasis_iff b).mp hb _ _ (e.symm.injective.ne hij)
  have hbb₀ : IsMonomialBasisEquiv b b₀ :=
    ⟨e.symm, fun _ ↦ 1, fun j ↦ by simp [b₀]⟩
  constructor
  · intro huniq c hc
    let c₀ : Module.Basis (Fin (Module.finrank K E)) K E := c.reindex e
    have hc₀ : IsNaturalBasis c₀ := fun i j hij ↦ by
      simp only [c₀, Module.Basis.reindex_apply]
      exact (isNaturalBasis_iff c).mp hc _ _ (e.symm.injective.ne hij)
    have hcc₀ : IsMonomialBasisEquiv c c₀ :=
      ⟨e.symm, fun _ ↦ 1, fun j ↦ by simp [c₀]⟩
    have hbc := isMonomialBasisEquiv_trans hbb₀
      (isMonomialBasisEquiv_trans (huniq b₀ c₀ hb₀ hc₀) (isMonomialBasisEquiv_symm hcc₀))
    obtain ⟨σ, t, ht⟩ := hbc
    exact ⟨σ, t, ht⟩
  · intro hall b₁ c₁ hb₁ hc₁
    let b₁' : Module.Basis ι K E := b₁.reindex e.symm
    let c₁' : Module.Basis ι K E := c₁.reindex e.symm
    have hb₁' : IsNaturalBasis b₁' := fun i j hij ↦ by
      simp only [b₁', Module.Basis.reindex_apply]
      exact (isNaturalBasis_iff b₁).mp hb₁ _ _ (e.injective.ne hij)
    have hc₁' : IsNaturalBasis c₁' := fun i j hij ↦ by
      simp only [c₁', Module.Basis.reindex_apply]
      exact (isNaturalBasis_iff c₁).mp hc₁ _ _ (e.injective.ne hij)
    obtain ⟨σ₁, t₁, ht₁⟩ := hall b₁' hb₁'
    obtain ⟨σ₂, t₂, ht₂⟩ := hall c₁' hc₁'
    have hbb₁' : IsMonomialBasisEquiv b b₁' := ⟨σ₁, t₁, ht₁⟩
    have hbc₁' : IsMonomialBasisEquiv b c₁' := ⟨σ₂, t₂, ht₂⟩
    have hb₁b₁' : IsMonomialBasisEquiv b₁ b₁' :=
      ⟨e, fun _ ↦ 1, fun i ↦ by simp [b₁']⟩
    have hc₁c₁' : IsMonomialBasisEquiv c₁ c₁' :=
      ⟨e, fun _ ↦ 1, fun i ↦ by simp [c₁']⟩
    exact isMonomialBasisEquiv_trans hb₁b₁'
      (isMonomialBasisEquiv_trans (isMonomialBasisEquiv_symm hbb₁')
        (isMonomialBasisEquiv_trans hbc₁' (isMonomialBasisEquiv_symm hc₁c₁')))

/-- Any two finite natural bases `b, c` of an evolution algebra with `HasUniqueNaturalBasis K E`
are monomial-equivalent. -/
public theorem IsNaturalBasis.isMonomialBasisEquiv_of_hasUniqueNaturalBasis [Finite ι] [Finite κ]
    [Field K] [NonUnitalNonAssocRing E] [Module K E] {b : Module.Basis ι K E}
    {c : Module.Basis κ K E} (hb : IsNaturalBasis b) (hc : IsNaturalBasis c)
    (huniq : HasUniqueNaturalBasis K E) :
    IsMonomialBasisEquiv b c := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hcard : Fintype.card ι = Fintype.card κ := by
    rw [← Module.finrank_eq_card_basis b, ← Module.finrank_eq_card_basis c]
  let e : κ ≃ ι := Fintype.equivOfCardEq hcard.symm
  obtain ⟨σ, t, ht⟩ := (hasUniqueNaturalBasis_iff_of_isNaturalBasis b hb).mp huniq
    (c.reindex e) (fun i j hij ↦ by
      simp only [Module.Basis.reindex_apply]
      exact (isNaturalBasis_iff c).mp hc _ _ (e.symm.injective.ne hij))
  refine ⟨e.trans σ, fun k ↦ t (e k), fun k ↦ ?_⟩
  have h := ht (e k)
  simpa using h

/-- A natural basis `b` satisfies Property (2LI) if for any two distinct basis vectors `b i` and
`b j`, their squares `{b i * b i, b j * b j}` are linearly independent over `K`. -/
@[expose] public def HasProperty2LI [Field K] [NonUnitalNonAssocRing E] [Module K E]
    (b : Module.Basis ι K E) : Prop :=
  ∀ i j : ι, i ≠ j → LinearIndependent K (fun p : Bool ↦ if p then b i * b i else b j * b j)

/-- Definitional unfolding of `EvolutionAlgebra.HasProperty2LI`. -/
public theorem hasProperty2LI_def [Field K] [NonUnitalNonAssocRing E] [Module K E]
    (b : Module.Basis ι K E) :
    HasProperty2LI b =
      (∀ i j : ι, i ≠ j →
        LinearIndependent K (fun p : Bool ↦ if p then b i * b i else b j * b j)) := rfl

public theorem hasProperty2LI_iff [Field K] [NonUnitalNonAssocRing E] [Module K E]
    (b : Module.Basis ι K E) :
    HasProperty2LI b ↔
      ∀ i j : ι, i ≠ j →
        LinearIndependent K (fun p : Bool ↦ if p then b i * b i else b j * b j) := Iff.rfl

/-- Scalar-combination characterization of Property (2LI). -/
public theorem hasProperty2LI_iff_forall_smul_eq_zero [Field K] [NonUnitalNonAssocRing E]
    [Module K E] (b : Module.Basis ι K E) :
    HasProperty2LI b ↔
      ∀ i j : ι, i ≠ j → ∀ α β : K, α • (b i * b i) + β • (b j * b j) = 0 → α = 0 ∧ β = 0 := by
  rw [hasProperty2LI_iff]
  refine forall₃_congr fun i j _ ↦ ?_
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h α β hab
    have h0 := h (fun p : Bool ↦ if p then α else β) (by simpa [add_comm] using hab)
    exact ⟨h0 true, h0 false⟩
  · intro h f hf p
    have hab : f true • (b i * b i) + f false • (b j * b j) = 0 := by
      simpa [add_comm] using hf
    cases p
    · exact (h (f true) (f false) hab).2
    · exact (h (f true) (f false) hab).1

/-- Property (2LI) is invariant under monomial equivalence of bases. -/
public theorem hasProperty2LI_of_isMonomialBasisEquiv [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E] {b : Module.Basis ι K E}
    {c : Module.Basis κ K E} (hbc : IsMonomialBasisEquiv b c) (h2li : HasProperty2LI b) :
    HasProperty2LI c := by
  rw [hasProperty2LI_iff_forall_smul_eq_zero] at h2li ⊢
  obtain ⟨σ, t, ht⟩ := hbc
  intro i j hij α β hab
  have hsqi : c i * c i = ((t i : K) ^ 2) • (b (σ i) * b (σ i)) := by
    rw [ht i, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  have hsqj : c j * c j = ((t j : K) ^ 2) • (b (σ j) * b (σ j)) := by
    rw [ht j, smul_mul_assoc, mul_smul_comm, smul_smul, sq]
  rw [hsqi, hsqj, smul_smul, smul_smul] at hab
  obtain ⟨h1, h2⟩ := h2li (σ i) (σ j) (σ.injective.ne hij) _ _ hab
  exact ⟨(mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 (t i).ne_zero),
    (mul_eq_zero.mp h2).resolve_right (pow_ne_zero 2 (t j).ne_zero)⟩

/-- Any evolution algebra over a field with a natural basis satisfying Property (2LI) has a unique
natural basis. -/
public theorem HasUniqueNaturalBasis.of_hasProperty2LI [Finite ι] [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) (h2li : HasProperty2LI b) :
    HasUniqueNaturalBasis K E := by
  classical
  have := Fintype.ofFinite ι
  have : Module.Finite K E := Module.Finite.of_basis b
  rw [hasUniqueNaturalBasis_iff_of_isNaturalBasis b hb]
  intro c hc
  have hcard1 : ∀ j : ι, (support b (c j)).card = 1 := fun j ↦ by
    have hne : (support b (c j)).Nonempty := (support_nonempty_iff).mpr (c.ne_zero j)
    refine Finset.card_eq_one.mpr ?_
    obtain ⟨i₀, hi₀⟩ := hne
    refine ⟨i₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hi₀, fun i₁ hi₁ ↦ ?_⟩⟩
    by_contra hneq
    have hli := (hasProperty2LI_iff b).mp h2li i₁ i₀ hneq
    have hbi₁ : b i₁ * b i₁ ≠ 0 :=
      fun h0 ↦ (hli.ne_zero true) (by simp [h0])
    have hcj0 : c j * c j ≠ 0 := fun h0 ↦
      hbi₁ (mul_self_eq_zero_of_mem_support b hb c hc j h0 i₁ hi₁)
    have hrank := finrank_span_mul_self_support_eq_one b hb c hc j hcj0
    have hsub : Submodule.span K
        (Set.range (fun p : Bool ↦ if p then b i₁ * b i₁ else b i₀ * b i₀)) ≤
        Submodule.span K ((fun i ↦ b i * b i) '' (support b (c j) : Set ι)) := by
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      cases p
      · exact Submodule.subset_span ⟨i₀, hi₀, rfl⟩
      · exact Submodule.subset_span ⟨i₁, hi₁, rfl⟩
    have hle := Submodule.finrank_mono hsub
    rw [hrank, finrank_span_eq_card hli, Fintype.card_bool] at hle
    omega
  choose σ₀ hσ₀ using fun j ↦ Finset.card_eq_one.mp (hcard1 j)
  have hc_eq : ∀ j : ι, c j = b.repr (c j) (σ₀ j) • b (σ₀ j) := fun j ↦ by
    have hsum := sum_support_smul_basis b (c j)
    rw [hσ₀ j, Finset.sum_singleton] at hsum
    exact hsum.symm
  have ht₀ : ∀ j : ι, b.repr (c j) (σ₀ j) ≠ 0 := fun j ↦
    mem_support_iff.mp (hσ₀ j ▸ Finset.mem_singleton_self (σ₀ j))
  have hinj : Function.Injective σ₀ := fun j₁ j₂ hij ↦ by
    by_contra hne
    have hli := c.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    let f : ι → K := fun j ↦
      if j = j₁ then (b.repr (c j₁) (σ₀ j₁))⁻¹
      else if j = j₂ then -(b.repr (c j₂) (σ₀ j₂))⁻¹
      else 0
    have hsum : ∑ j : ι, f j • c j = 0 := by
      rw [Finset.sum_eq_add j₁ j₂ hne
        (fun j _ hne' ↦ by simp [f, hne'.1, hne'.2])
        (fun hj₁ ↦ (hj₁ (Finset.mem_univ j₁)).elim)
        (fun hj₂ ↦ (hj₂ (Finset.mem_univ j₂)).elim)]
      have h1 : f j₁ • c j₁ = b (σ₀ j₁) := by
        rw [hc_eq j₁]
        simp [f, smul_smul, inv_mul_cancel₀ (ht₀ j₁)]
      have h2 : f j₂ • c j₂ = -b (σ₀ j₁) := by
        have h2' : f j₂ • c j₂ = -b (σ₀ j₂) := by
          rw [hc_eq j₂]
          simp [f, Ne.symm hne, smul_smul, inv_mul_cancel₀ (ht₀ j₂)]
        rw [hij]
        exact h2'
      rw [h1, h2, add_neg_cancel]
    have hf1 := hli f hsum j₁
    simp only [f, ↓reduceIte, inv_eq_zero] at hf1
    exact ht₀ j₁ hf1
  exact ⟨Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hinj),
    fun j ↦ Units.mk0 (b.repr (c j) (σ₀ j)) (ht₀ j), fun j ↦ hc_eq j⟩

private lemma exists_unit_sq_ne_one_of_three_lt_card {K : Type*} [Field K]
    (hcard : 3 < ENat.card K) :
    ∃ x : K, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 := by
  classical
  let S : Finset K := insert 0 (insert 1 {-1})
  by_contra h
  push Not at h
  have hsub : (Set.univ : Set K) ⊆ (S : Set K) := fun x _ ↦ by
    by_cases hx0 : x = 0
    · simp [S, hx0]
    · by_cases hx1 : x = 1
      · simp [S, hx1]
      · simp [S, h x hx0 hx1]
  have hle : ENat.card K ≤ ENat.card (S : Set K) := by
    simpa using ENat.card_le_card_of_injective
      (f := Set.inclusion hsub) (Set.inclusion_injective hsub)
  have hS : ENat.card (S : Set K) ≤ 3 := by
    rw [ENat.card_coe_set_eq]
    have hcardS : S.card ≤ 3 := by
      calc S.card ≤ (insert 1 ({-1} : Finset K)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({-1} : Finset K).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 3 := by simp
    exact_mod_cast hcardS
  exact absurd (hle.trans hS) (not_le_of_gt hcard)

/-- If a natural basis `b` of a finite-dimensional evolution algebra over a field `K` with
`3 < ENat.card K` satisfies `b r * b r = α • (b s * b s)` for distinct `r ≠ s`, then there exists
a natural basis `b'` with `(support b (b' r)).card = 2` and `evolutionOp b' (b r) = 0`. -/
public theorem exists_naturalBasis_pair_of_mul_self_eq_smul [Finite ι] [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) {r s : ι} (hrs : r ≠ s) (α : K)
    (heq : b r * b r = α • (b s * b s)) (hcard : 3 < ENat.card K) :
    ∃ b' : Module.Basis ι K E, IsNaturalBasis b' ∧
      (support b (b' r)).card = 2 ∧ evolutionOp b' (b r) = 0 := by
  classical
  have := Fintype.ofFinite ι
  have hrs0 : b r * b r = α • (b s * b s) := heq
  have hrs_mul : b r * b s = 0 := (isNaturalBasis_iff b).mp hb r s hrs
  have hsr_mul : b s * b r = 0 := (isNaturalBasis_iff b).mp hb s r hrs.symm
  by_cases hα1 : α = -1
  · obtain ⟨c, hc0, hc1, hcn1⟩ := exists_unit_sq_ne_one_of_three_lt_card hcard
    have hdiff : c - c⁻¹ ≠ 0 := by
      intro h0
      have hsq : c ^ 2 = 1 := by
        have h1 := congrArg (fun z ↦ z * c) h0
        simp only [sub_mul, inv_mul_cancel₀ hc0, zero_mul] at h1
        linear_combination h1
      rcases sq_eq_one_iff.mp hsq with rfl | rfl
      · exact hc1 rfl
      · exact hcn1 rfl
    let v : ι → E := fun i ↦
      if i = r then b r + c • b s
      else if i = s then (-1 : K) • b r + (-c⁻¹) • b s
      else b i
    let u : ι → E := fun i ↦
      if i = r then (c - c⁻¹)⁻¹ • ((-c⁻¹) • b r + (-c) • b s)
      else if i = s then (c - c⁻¹)⁻¹ • (b r + b s)
      else b i
    let f : E →ₗ[K] E := b.constr K v
    let g : E →ₗ[K] E := b.constr K u
    have hf : ∀ k : ι, f (b k) = v k := fun k ↦ Module.Basis.constr_basis b K v k
    have hg : ∀ k : ι, g (b k) = u k := fun k ↦ Module.Basis.constr_basis b K u k
    have hfg : f.comp g = LinearMap.id := b.ext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      by_cases hir : i = r
      · rw [hir, hg r]
        simp only [u, ↓reduceIte, map_smul, map_add, hf r, hf s, v, hrs.symm]
        have hlin :
            (-c⁻¹) • (b r + c • b s) + (-c) • ((-1 : K) • b r + (-c⁻¹) • b s) =
              (c - c⁻¹) • b r := by
          have hc1' : -c⁻¹ * c = -1 := by field_simp [hc0]
          have hc2' : -c * -c⁻¹ = 1 := by field_simp [hc0]
          simp only [smul_add, smul_smul, hc1', hc2']
          module
        rw [hlin, smul_smul, inv_mul_cancel₀ hdiff, one_smul]
      · by_cases his : i = s
        · rw [his, hg s]
          simp only [u, hrs.symm, ↓reduceIte, map_smul, map_add, hf r, hf s, v]
          have hlin :
              (b r + c • b s) + ((-1 : K) • b r + (-c⁻¹) • b s) = (c - c⁻¹) • b s := by
            module
          rw [hlin, smul_smul, inv_mul_cancel₀ hdiff, one_smul]
        · rw [hg i]
          simp only [u, hir, his, ↓reduceIte]
          rw [hf i]
          simp only [v, hir, his, ↓reduceIte]
    have hgf : g.comp f = LinearMap.id := b.ext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      by_cases hir : i = r
      · rw [hir, hf r]
        simp only [v, ↓reduceIte, map_add, map_smul, hg r, hg s, u, hrs.symm]
        rw [smul_comm c (c - c⁻¹)⁻¹, ← smul_add]
        have hlin :
            ((-c⁻¹) • b r + (-c) • b s) + c • (b r + b s) = (c - c⁻¹) • b r := by
          module
        rw [hlin, smul_smul, inv_mul_cancel₀ hdiff, one_smul]
      · by_cases his : i = s
        · rw [his, hf s]
          simp only [v, hrs.symm, ↓reduceIte, map_add, map_smul, hg r, hg s, u]
          rw [smul_comm (-1 : K) (c - c⁻¹)⁻¹, smul_comm (-c⁻¹) (c - c⁻¹)⁻¹, ← smul_add]
          have hlin :
              (-1 : K) • ((-c⁻¹) • b r + (-c) • b s) + (-c⁻¹) • (b r + b s) =
                (c - c⁻¹) • b s := by
            module
          rw [hlin, smul_smul, inv_mul_cancel₀ hdiff, one_smul]
        · rw [hf i]
          simp only [v, hir, his, ↓reduceIte]
          rw [hg i]
          simp only [u, hir, his, ↓reduceIte]
    let e : E ≃ₗ[K] E := LinearEquiv.ofLinearMap f g hfg hgf
    let b' : Module.Basis ι K E := b.map e
    have hb'_apply : ∀ i : ι, b' i = v i := fun i ↦ by
      simp only [b', Module.Basis.map_apply, e, LinearEquiv.coe_ofLinearMap]
      exact hf i
    have hb'_nat : IsNaturalBasis b' := fun i j hij ↦ by
      rw [hb'_apply i, hb'_apply j]
      by_cases hir : i = r
      · rw [hir]
        by_cases hjs : j = s
        · rw [hjs]
          simp only [v, ↓reduceIte, hrs.symm, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
            hrs_mul, hsr_mul, smul_zero, add_zero, zero_add, hrs0, hα1, smul_smul, ← add_smul]
          suffices hcoeff : (-1 : K) * -1 + -c⁻¹ * c = 0 by rw [hcoeff, zero_smul]
          field_simp [hc0]
          ring
        · have hjr : j ≠ r := hir ▸ hij.symm
          simp only [v, ↓reduceIte, hjr, hjs]
          rw [add_mul, smul_mul_assoc, (isNaturalBasis_iff b).mp hb r j (Ne.symm hjr),
            (isNaturalBasis_iff b).mp hb s j (Ne.symm hjs), smul_zero, add_zero]
      · by_cases his : i = s
        · rw [his]
          by_cases hjr : j = r
          · rw [hjr]
            simp only [v, hrs.symm, ↓reduceIte, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
              hrs_mul, hsr_mul, smul_zero, add_zero, zero_add, hrs0, hα1, smul_smul, ← add_smul]
            suffices hcoeff : (-1 : K) * -1 + c * -c⁻¹ = 0 by rw [hcoeff, zero_smul]
            field_simp [hc0]
            ring
          · have hjs : j ≠ s := his ▸ hij.symm
            simp only [v, hrs.symm, ↓reduceIte, hjr, hjs]
            rw [add_mul, smul_mul_assoc, smul_mul_assoc,
              (isNaturalBasis_iff b).mp hb r j (Ne.symm hjr),
              (isNaturalBasis_iff b).mp hb s j (Ne.symm hjs), smul_zero, smul_zero, add_zero]
        · by_cases hjr : j = r
          · rw [hjr]
            simp only [v, hir, his, ↓reduceIte]
            rw [mul_add, mul_smul_comm, (isNaturalBasis_iff b).mp hb i r hir,
              (isNaturalBasis_iff b).mp hb i s his, smul_zero, add_zero]
          · by_cases hjs : j = s
            · rw [hjs]
              simp only [v, hir, his, hrs.symm, ↓reduceIte]
              rw [mul_add, mul_smul_comm, mul_smul_comm, (isNaturalBasis_iff b).mp hb i r hir,
                (isNaturalBasis_iff b).mp hb i s his, smul_zero, smul_zero, add_zero]
            · simp only [v, hir, his, hjr, hjs, ↓reduceIte]
              exact (isNaturalBasis_iff b).mp hb i j hij
    have hsupp : support b (b' r) = {r, s} := by
      rw [hb'_apply r]
      simp only [v, ↓reduceIte]
      ext k
      simp only [mem_support_iff, map_add, map_smul, b.repr_self, add_apply,
        smul_apply, smul_eq_mul, Finset.mem_insert, Finset.mem_singleton]
      by_cases hkr : k = r
      · subst hkr; simp [hrs]
      · by_cases hks : k = s
        · subst hks; simp [hrs.symm, hc0]
        · simp [hkr, hks]
    have hsupp_card : (support b (b' r)).card = 2 := by
      rw [hsupp, Finset.card_pair hrs]
    have hev : evolutionOp b' (b r) = 0 := by
      have hcomb : (-c⁻¹) • b' r + (-c) • b' s = (c - c⁻¹) • b r := by
        rw [hb'_apply r, hb'_apply s]
        simp only [v, ↓reduceIte, hrs.symm]
        have hc1' : -c⁻¹ * c = -1 := by field_simp [hc0]
        have hc2' : -c * -c⁻¹ = 1 := by field_simp [hc0]
        simp only [smul_add, smul_smul, hc1', hc2']
        module
      have hbr : b r = (c - c⁻¹)⁻¹ • ((-c⁻¹) • b' r + (-c) • b' s) := by
        rw [hcomb, smul_smul, inv_mul_cancel₀ hdiff, one_smul]
      rw [hbr, map_smul, map_add, map_smul, map_smul, evolutionOp_basis, evolutionOp_basis,
        hb'_apply r, hb'_apply s]
      simp only [v, ↓reduceIte, hrs.symm]
      have hsq1 : (b r + c • b s) * (b r + c • b s) = (c ^ 2 - 1) • (b s * b s) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hrs_mul, hsr_mul, smul_zero,
          add_zero, zero_add, hrs0, hα1, smul_smul, ← add_smul]
        congr 1
        ring
      have hsq2 : ((-1 : K) • b r + (-c⁻¹) • b s) * ((-1 : K) • b r + (-c⁻¹) • b s) =
          (c⁻¹ ^ 2 - 1) • (b s * b s) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hrs_mul, hsr_mul, smul_zero,
          add_zero, zero_add, hrs0, hα1, smul_smul, ← add_smul]
        congr 1
        ring
      rw [hsq1, hsq2, smul_smul, smul_smul, ← add_smul]
      have hcoeff : -c⁻¹ * (c ^ 2 - 1) + -c * (c⁻¹ ^ 2 - 1) = 0 := by
        field_simp [hc0]
        ring
      rw [hcoeff, zero_smul, smul_zero]
    exact ⟨b', hb'_nat, hsupp_card, hev⟩
  · have hαp1 : α + 1 ≠ 0 := fun h0 ↦ hα1 (eq_neg_of_add_eq_zero_left h0)
    let v : ι → E := fun i ↦
      if i = r then b r + b s
      else if i = s then (-1 : K) • b r + α • b s
      else b i
    let u : ι → E := fun i ↦
      if i = r then (α + 1)⁻¹ • (α • b r + (-1 : K) • b s)
      else if i = s then (α + 1)⁻¹ • (b r + b s)
      else b i
    let f : E →ₗ[K] E := b.constr K v
    let g : E →ₗ[K] E := b.constr K u
    have hf : ∀ k : ι, f (b k) = v k := fun k ↦ Module.Basis.constr_basis b K v k
    have hg : ∀ k : ι, g (b k) = u k := fun k ↦ Module.Basis.constr_basis b K u k
    have hfg : f.comp g = LinearMap.id := b.ext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      by_cases hir : i = r
      · rw [hir, hg r]
        simp only [u, ↓reduceIte, map_smul, map_add, hf r, hf s, v, hrs.symm]
        have hlin :
            α • (b r + b s) + (-1 : K) • ((-1 : K) • b r + α • b s) = (α + 1) • b r := by
          module
        rw [hlin, smul_smul, inv_mul_cancel₀ hαp1, one_smul]
      · by_cases his : i = s
        · rw [his, hg s]
          simp only [u, hrs.symm, ↓reduceIte, map_smul, map_add, hf r, hf s, v]
          have hlin :
              (b r + b s) + ((-1 : K) • b r + α • b s) = (α + 1) • b s := by
            module
          rw [hlin, smul_smul, inv_mul_cancel₀ hαp1, one_smul]
        · rw [hg i]
          simp only [u, hir, his, ↓reduceIte]
          rw [hf i]
          simp only [v, hir, his, ↓reduceIte]
    have hgf : g.comp f = LinearMap.id := b.ext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      by_cases hir : i = r
      · rw [hir, hf r]
        simp only [v, ↓reduceIte, map_add, hg r, hg s, u, hrs.symm]
        rw [← smul_add]
        have hlin :
            (α • b r + (-1 : K) • b s) + (b r + b s) = (α + 1) • b r := by
          module
        rw [hlin, smul_smul, inv_mul_cancel₀ hαp1, one_smul]
      · by_cases his : i = s
        · rw [his, hf s]
          simp only [v, hrs.symm, ↓reduceIte, map_add, map_smul, hg r, hg s, u]
          rw [smul_comm (-1 : K) (α + 1)⁻¹, smul_comm α (α + 1)⁻¹, ← smul_add]
          have hlin :
              (-1 : K) • (α • b r + (-1 : K) • b s) + α • (b r + b s) = (α + 1) • b s := by
            module
          rw [hlin, smul_smul, inv_mul_cancel₀ hαp1, one_smul]
        · rw [hf i]
          simp only [v, hir, his, ↓reduceIte]
          rw [hg i]
          simp only [u, hir, his, ↓reduceIte]
    let e : E ≃ₗ[K] E := LinearEquiv.ofLinearMap f g hfg hgf
    let b' : Module.Basis ι K E := b.map e
    have hb'_apply : ∀ i : ι, b' i = v i := fun i ↦ by
      simp only [b', Module.Basis.map_apply, e, LinearEquiv.coe_ofLinearMap]
      exact hf i
    have hb'_nat : IsNaturalBasis b' := fun i j hij ↦ by
      rw [hb'_apply i, hb'_apply j]
      by_cases hir : i = r
      · rw [hir]
        by_cases hjs : j = s
        · rw [hjs]
          simp only [v, ↓reduceIte, hrs.symm]
          rw [add_mul, mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm,
            mul_smul_comm, hrs_mul, hsr_mul, smul_zero, smul_zero, add_zero, zero_add, hrs0,
            smul_smul]
          conv_lhs => rhs; rw [← one_smul K (b s * b s), smul_smul]
          rw [← add_smul]
          have hcoeff : (-1 : K) * α + α * 1 = 0 := by ring
          rw [hcoeff, zero_smul]
        · have hjr : j ≠ r := hir ▸ hij.symm
          simp only [v, ↓reduceIte, hjr, hjs]
          rw [add_mul, (isNaturalBasis_iff b).mp hb r j (Ne.symm hjr),
            (isNaturalBasis_iff b).mp hb s j (Ne.symm hjs), add_zero]
      · by_cases his : i = s
        · rw [his]
          by_cases hjr : j = r
          · rw [hjr]
            simp only [v, hrs.symm, ↓reduceIte]
            rw [add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
              smul_mul_assoc, hsr_mul, hrs_mul, smul_zero, smul_zero, add_zero, zero_add, hrs0,
              smul_smul]
            conv_lhs => rhs; rw [← one_smul K (b s * b s), smul_smul]
            rw [← add_smul]
            have hcoeff : (-1 : K) * α + α * 1 = 0 := by ring
            rw [hcoeff, zero_smul]
          · have hjs : j ≠ s := his ▸ hij.symm
            simp only [v, hrs.symm, ↓reduceIte, hjr, hjs]
            rw [add_mul, smul_mul_assoc, smul_mul_assoc,
              (isNaturalBasis_iff b).mp hb r j (Ne.symm hjr),
              (isNaturalBasis_iff b).mp hb s j (Ne.symm hjs), smul_zero, smul_zero, add_zero]
        · by_cases hjr : j = r
          · rw [hjr]
            simp only [v, hir, his, ↓reduceIte]
            rw [mul_add, (isNaturalBasis_iff b).mp hb i r hir,
              (isNaturalBasis_iff b).mp hb i s his, add_zero]
          · by_cases hjs : j = s
            · rw [hjs]
              simp only [v, hir, his, hrs.symm, ↓reduceIte]
              rw [mul_add, mul_smul_comm, mul_smul_comm, (isNaturalBasis_iff b).mp hb i r hir,
                (isNaturalBasis_iff b).mp hb i s his, smul_zero, smul_zero, add_zero]
            · simp only [v, hir, his, hjr, hjs, ↓reduceIte]
              exact (isNaturalBasis_iff b).mp hb i j hij
    have hsupp : support b (b' r) = {r, s} := by
      rw [hb'_apply r]
      simp only [v, ↓reduceIte]
      ext k
      simp only [mem_support_iff, map_add, b.repr_self, add_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hkr : k = r
      · subst hkr; simp [hrs]
      · by_cases hks : k = s
        · subst hks; simp [hrs.symm]
        · simp [hkr, hks]
    have hsupp_card : (support b (b' r)).card = 2 := by
      rw [hsupp, Finset.card_pair hrs]
    have hev : evolutionOp b' (b r) = 0 := by
      have hcomb : α • b' r + (-1 : K) • b' s = (α + 1) • b r := by
        rw [hb'_apply r, hb'_apply s]
        simp only [v, ↓reduceIte, hrs.symm]
        module
      have hbr : b r = (α + 1)⁻¹ • (α • b' r + (-1 : K) • b' s) := by
        rw [hcomb, smul_smul, inv_mul_cancel₀ hαp1, one_smul]
      rw [hbr, map_smul, map_add, map_smul, map_smul, evolutionOp_basis, evolutionOp_basis,
        hb'_apply r, hb'_apply s]
      simp only [v, ↓reduceIte, hrs.symm]
      have hsq1 : (b r + b s) * (b r + b s) = (α + 1) • (b s * b s) := by
        rw [add_mul, mul_add, mul_add, hrs_mul, hsr_mul, add_zero, zero_add, hrs0, add_smul,
          one_smul]
      have hsq2 : ((-1 : K) • b r + α • b s) * ((-1 : K) • b r + α • b s) =
          (α * (α + 1)) • (b s * b s) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hrs_mul, hsr_mul, smul_zero,
          add_zero, zero_add, hrs0, smul_smul, ← add_smul]
        congr 1
        ring
      rw [hsq1, hsq2, smul_smul, smul_smul, ← add_smul]
      have hcoeff : α * (α + 1) + -1 * (α * (α + 1)) = 0 := by ring
      rw [hcoeff, zero_smul, smul_zero]
    exact ⟨b', hb'_nat, hsupp_card, hev⟩

/-- **Boudi--Cabrera Casado--Siles Molina theorem**: for a non-degenerate
finite-dimensional evolution algebra `E` over a field `K` with `3 < ENat.card K` (in particular
any infinite field such as `ℚ`, `ℝ`, `ℂ`, or any finite field `𝔽_q` with `q ≥ 4`), `E` has a
unique natural basis if and only if `b` satisfies Property (2LI). -/
public theorem hasUniqueNaturalBasis_iff_hasProperty2LI [Finite ι] [Field K]
    [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b)
    (hnd : NonAssocAlgebra.IsNonDegenerate K E) (hcard : 3 < ENat.card K) :
    HasUniqueNaturalBasis K E ↔ HasProperty2LI b := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun huniq ↦ ?_, HasUniqueNaturalBasis.of_hasProperty2LI b hb⟩
  rw [hasProperty2LI_iff_forall_smul_eq_zero]
  intro r s hrs α β hab
  have hsq_nz : ∀ i : ι, b i * b i ≠ 0 :=
    (isNonDegenerate_iff_forall_mul_self_ne_zero b hb).mp hnd
  by_cases hα0 : α = 0
  · subst hα0
    rw [zero_smul, zero_add] at hab
    exact ⟨rfl, (smul_eq_zero.mp hab).resolve_right (hsq_nz s)⟩
  · have heq : b r * b r = (-α⁻¹ * β) • (b s * b s) := by
      have h1 := congrArg (fun z ↦ α⁻¹ • z) hab
      rw [smul_add, smul_zero, smul_smul, inv_mul_cancel₀ hα0, one_smul, smul_smul] at h1
      calc b r * b r = (b r * b r + (α⁻¹ * β) • (b s * b s)) - (α⁻¹ * β) • (b s * b s) := by
            rw [add_sub_cancel_right]
        _ = 0 - (α⁻¹ * β) • (b s * b s) := by rw [h1]
        _ = (-α⁻¹ * β) • (b s * b s) := by rw [zero_sub, ← neg_smul, neg_mul]
    obtain ⟨b', hb', hsupp_card, _⟩ :=
      exists_naturalBasis_pair_of_mul_self_eq_smul b hb hrs (-α⁻¹ * β) heq hcard
    obtain ⟨σ, t, ht⟩ :=
      (hasUniqueNaturalBasis_iff_of_isNaturalBasis b hb).mp huniq b' hb'
    have hcard1 : (support b (b' r)).card = 1 := by
      rw [ht r, support_smul b (t r).ne_zero, support_basis, Finset.card_singleton]
    omega

/-- For any degenerate finite-dimensional evolution algebra `E` of dimension at least `2` over a
field `K`, `E` neither has a unique natural basis nor satisfies Property (2LI). -/
public theorem not_hasUniqueNaturalBasis_and_not_hasProperty2LI_of_not_isNonDegenerate [Finite ι]
    [Field K] [NonUnitalNonAssocRing E] [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b)
    (hdeg : ¬ NonAssocAlgebra.IsNonDegenerate K E) (hdim : 2 ≤ Module.finrank K E) :
    ¬ HasUniqueNaturalBasis K E ∧ ¬ HasProperty2LI b := by
  classical
  have := Fintype.ofFinite ι
  have hcard_ge : 2 ≤ Fintype.card ι := by
    rwa [Module.finrank_eq_card_basis b] at hdim
  rw [isNonDegenerate_iff_forall_mul_self_ne_zero b hb] at hdeg
  push Not at hdeg
  obtain ⟨k, hk0⟩ := hdeg
  have hex_ne : ∃ j : ι, j ≠ k := by
    by_contra hall
    push Not at hall
    have : Subsingleton ι := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
    have hle : Fintype.card ι ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    omega
  obtain ⟨j, hjk⟩ := hex_ne
  refine ⟨fun huniq ↦ ?_, fun h2li ↦ ?_⟩
  · let v : ι → E := fun i ↦ if i = j then b j + b k else b i
    let u : ι → E := fun i ↦ if i = j then b j - b k else b i
    let f : E →ₗ[K] E := b.constr K v
    let g : E →ₗ[K] E := b.constr K u
    have hf : ∀ m : ι, f (b m) = v m := fun m ↦ Module.Basis.constr_basis b K v m
    have hg : ∀ m : ι, g (b m) = u m := fun m ↦ Module.Basis.constr_basis b K u m
    have hfg : f.comp g = LinearMap.id := b.ext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      by_cases hij : i = j
      · rw [hij, hg j]
        simp only [u, ↓reduceIte, map_sub, hf j, hf k, v, hjk.symm, add_sub_cancel_right]
      · rw [hg i]
        simp only [u, hij, ↓reduceIte]
        rw [hf i]
        simp only [v, hij, ↓reduceIte]
    have hgf : g.comp f = LinearMap.id := b.ext fun i ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      by_cases hij : i = j
      · rw [hij, hf j]
        simp only [v, ↓reduceIte, map_add, hg j, hg k, u, hjk.symm, sub_add_cancel]
      · rw [hf i]
        simp only [v, hij, ↓reduceIte]
        rw [hg i]
        simp only [u, hij, ↓reduceIte]
    let e : E ≃ₗ[K] E := LinearEquiv.ofLinearMap f g hfg hgf
    let b' : Module.Basis ι K E := b.map e
    have hb'_apply : ∀ i : ι, b' i = v i := fun i ↦ by
      simp only [b', Module.Basis.map_apply, e, LinearEquiv.coe_ofLinearMap]
      exact hf i
    have hb'_nat : IsNaturalBasis b' := fun a c hac ↦ by
      rw [hb'_apply a, hb'_apply c]
      by_cases haj : a = j
      · rw [haj]
        have hcj : c ≠ j := haj ▸ hac.symm
        simp only [v, ↓reduceIte, hcj]
        by_cases hck : c = k
        · rw [hck, add_mul, (isNaturalBasis_iff b).mp hb j k hjk, hk0, add_zero]
        · rw [add_mul, (isNaturalBasis_iff b).mp hb j c (Ne.symm hcj),
            (isNaturalBasis_iff b).mp hb k c (Ne.symm hck), add_zero]
      · by_cases hcj : c = j
        · rw [hcj]
          simp only [v, haj, ↓reduceIte]
          by_cases hak : a = k
          · rw [hak, mul_add, (isNaturalBasis_iff b).mp hb k j hjk.symm, hk0, add_zero]
          · rw [mul_add, (isNaturalBasis_iff b).mp hb a j haj,
              (isNaturalBasis_iff b).mp hb a k hak, add_zero]
        · simp only [v, haj, hcj, ↓reduceIte]
          exact (isNaturalBasis_iff b).mp hb a c hac
    obtain ⟨σ, t, ht⟩ := (hasUniqueNaturalBasis_iff_of_isNaturalBasis b hb).mp huniq b' hb'_nat
    have hcard1 : (support b (b' j)).card = 1 := by
      rw [ht j, support_smul b (t j).ne_zero, support_basis, Finset.card_singleton]
    have hsupp : support b (b' j) = {j, k} := by
      rw [hb'_apply j]
      simp only [v, ↓reduceIte]
      ext m
      simp only [mem_support_iff, map_add, b.repr_self, add_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases hmj : m = j
      · subst hmj; simp [hjk]
      · by_cases hmk : m = k
        · subst hmk; simp [hjk.symm]
        · simp [hmj, hmk]
    rw [hsupp, Finset.card_pair hjk] at hcard1
    omega
  · have hli := (hasProperty2LI_iff b).mp h2li k j hjk.symm
    exact (hli.ne_zero true) (by simp [hk0])

/-! ### 3. Monomial automorphism semidirect-product embedding -/

/-- The permutation action of `Equiv.Perm ι` on `ι → Kˣ` given by `(σ • d) i = d (σ⁻¹ i)`. -/
def monomialSemidirectAction (ι K : Type*) [Monoid K] :
    Equiv.Perm ι →* MulAut (ι → Kˣ) where
  toFun σ :=
    { toFun := fun d i ↦ d (σ⁻¹ i)
      invFun := fun d i ↦ d (σ i)
      left_inv := fun d ↦ funext fun i ↦ by simp
      right_inv := fun d ↦ funext fun i ↦ by simp
      map_mul' := fun d₁ d₂ ↦ rfl }
  map_one' := MulEquiv.ext fun d ↦ rfl
  map_mul' σ₁ σ₂ := MulEquiv.ext fun d ↦ funext fun i ↦ by
    simp [mul_inv_rev]

@[simp, grind =] theorem monomialSemidirectAction_apply {ι K : Type*} [Monoid K]
    (σ : Equiv.Perm ι) (d : ι → Kˣ) (i : ι) :
    monomialSemidirectAction ι K σ d i = d (σ⁻¹ i) := rfl

private lemma exists_monomialAutPair [Finite ι] [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) (h2li : HasProperty2LI b)
    (g : E ≃ₙₐ[K] E) :
    ∃ p : Equiv.Perm ι × (ι → Kˣ), ∀ i : ι, g (b i) = (p.2 i : K) • b (p.1 i) := by
  obtain ⟨σ, t, ht⟩ := (hasUniqueNaturalBasis_iff_of_isNaturalBasis b hb).mp
    (HasUniqueNaturalBasis.of_hasProperty2LI b hb h2li)
    (b.map (NonAssocAlgebra.toLinearEquiv g)) (hb.map g)
  exact ⟨(σ, t), fun i ↦ by simpa using ht i⟩

/-- When `b` is a natural basis satisfying Property (2LI), every automorphism of `E` is monomial
with respect to `b`, yielding a canonical group homomorphism
`Aut(E) →* (ι → Kˣ) ⋊[monomialSemidirectAction ι K] Equiv.Perm ι`. -/
noncomputable def monomialAutHom [Finite ι] [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) (h2li : HasProperty2LI b) :
    (E ≃ₙₐ[K] E) →* (ι → Kˣ) ⋊[monomialSemidirectAction ι K] Equiv.Perm ι := by
  classical
  have hex : ∀ g : E ≃ₙₐ[K] E,
      ∃ p : Equiv.Perm ι × (ι → Kˣ), ∀ i : ι, g (b i) = (p.2 i : K) • b (p.1 i) := fun g ↦ by
    obtain ⟨σ, t, ht⟩ := (hasUniqueNaturalBasis_iff_of_isNaturalBasis b hb).mp
      (HasUniqueNaturalBasis.of_hasProperty2LI b hb h2li)
      (b.map (NonAssocAlgebra.toLinearEquiv g)) (hb.map g)
    exact ⟨(σ, t), fun i ↦ by simpa using ht i⟩
  let p := fun g ↦ Classical.choose (hex g)
  have hp : ∀ g i, g (b i) = ((p g).2 i : K) • b ((p g).1 i) :=
    fun g i ↦ Classical.choose_spec (hex g) i
  have hp_uniq : ∀ (g : E ≃ₙₐ[K] E) (σ : Equiv.Perm ι) (t : ι → Kˣ),
      (∀ i, g (b i) = (t i : K) • b (σ i)) → σ = (p g).1 ∧ t = (p g).2 := by
    intro g σ t hst
    have hσ : σ = (p g).1 := by
      ext i
      by_contra hne
      have hrepr := congrArg (fun z ↦ b.repr z (σ i)) ((hst i).symm.trans (hp g i))
      simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hrepr
      exact (t i).ne_zero hrepr
    rw [← hσ]
    refine ⟨rfl, funext fun i ↦ Units.ext ?_⟩
    have hrepr := congrArg (fun z ↦ b.repr z (σ i)) ((hst i).symm.trans (hp g i))
    rw [← hσ] at hrepr
    simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same] using hrepr
  refine
    { toFun := fun g ↦ ⟨fun j ↦ (p g).2 ((p g).1⁻¹ j), (p g).1⟩
      map_one' := ?_
      map_mul' := fun g₁ g₂ ↦ ?_ }
  · have h1 := hp_uniq 1 1 1 (fun i ↦ by simp)
    refine SemidirectProduct.ext (funext fun j ↦ ?_) h1.1.symm
    simp [← h1.1, ← h1.2]
  · have hmul : ∀ i : ι, (g₁ * g₂) (b i) =
        ((p g₂).2 i * (p g₁).2 ((p g₂).1 i) : K) • b (((p g₁).1 * (p g₂).1) i) := fun i ↦ by
      rw [NonUnitalAlgEquiv.mul_apply, hp g₂ i, map_smul, hp g₁ ((p g₂).1 i), smul_smul,
        Equiv.Perm.mul_apply]
    have hu := hp_uniq (g₁ * g₂) ((p g₁).1 * (p g₂).1)
      (fun i ↦ (p g₂).2 i * (p g₁).2 ((p g₂).1 i)) (fun i ↦ by simpa using hmul i)
    refine SemidirectProduct.ext (funext fun j ↦ ?_) hu.1.symm
    simp only [SemidirectProduct.mul_left, Pi.mul_apply, monomialSemidirectAction_apply,
      ← hu.1, ← hu.2]
    rw [mul_inv_rev, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply, mul_comm]

/-- Action of `monomialAutHom b hb h2li g` on the natural basis `b`. -/
theorem monomialAutHom_apply_basis [Finite ι] [Field K] [NonUnitalNonAssocRing E] [Module K E]
    [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) (h2li : HasProperty2LI b)
    (g : E ≃ₙₐ[K] E) (i : ι) :
    g (b i) = ((monomialAutHom b hb h2li g).left ((monomialAutHom b hb h2li g).right i) : K) •
      b ((monomialAutHom b hb h2li g).right i) := by
  dsimp [monomialAutHom]
  rw [Equiv.symm_apply_apply]
  exact Classical.choose_spec (exists_monomialAutPair b hb h2li g) i

/-- When `b` is a natural basis satisfying Property (2LI), `monomialAutHom b hb h2li` is
injective, realizing `Aut(E)` as a subgroup of `(ι → Kˣ) ⋊ Equiv.Perm ι`. -/
theorem injective_monomialAutHom_of_hasProperty2LI [Finite ι] [Field K] [NonUnitalNonAssocRing E]
    [Module K E] [IsScalarTower K E E] [SMulCommClass K E E]
    (b : Module.Basis ι K E) (hb : IsNaturalBasis b) (h2li : HasProperty2LI b) :
    Function.Injective (monomialAutHom b hb h2li) := by
  intro g₁ g₂ heq
  apply NonUnitalAlgEquiv.ext
  intro x
  have hlin : (NonAssocAlgebra.toLinearEquiv g₁).toLinearMap =
      (NonAssocAlgebra.toLinearEquiv g₂).toLinearMap := b.ext fun i ↦ by
    change g₁ (b i) = g₂ (b i)
    rw [monomialAutHom_apply_basis b hb h2li g₁ i, monomialAutHom_apply_basis b hb h2li g₂ i, heq]
  exact LinearMap.congr_fun hlin x

end UniqueBasisAnd2LI
end EvolutionAlgebra
