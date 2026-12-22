module

public import PaperLib.LinearAlgebra.ExteriorPower.Hyperpfaffian

import PaperLib.LinearAlgebra.ExteriorPower.HyperpfaffianEquivariance

/-!
# Block-Split Complementary Projection and Multinomial Expansion for Hyperpfaffians

Building on `PaperLib.LinearAlgebra.ExteriorPower.Hyperpfaffian`, this module develops two
projection and expansion principles relating top-degree exterior integration
`Module.Basis.topIntegral` to `exteriorPower.hyperpfaffian` over any commutative ring `R`:

1. **Complementary block-split projection:** Partitioning an ordered basis of size
   `L * (m₁ + m₂)` into a prefix block of size `L * m₁` and a suffix block of size `L * m₂`,
   top-degree integration of `(c • b.ExteriorAlgebra (prefixFinset L m₁ m₂)) * γ ^ m₂` evaluates to
   `c * (m₂.factorial : R) * hyperpfaffian L m₂ b₂ (exteriorPower.map L π₂ γ)`, annihilating all
   terms of `γ` involving prefix basis elements and projecting onto the suffix quotient `M₂`. Both
   general-module and standard `Pi.basisFun` multiplicative/additive index specializations are
   provided, together with divided-power forms over characteristic-zero fields and `ℚ`-algebras.
2. **Even-degree permutation invariance and multinomial expansion:** Because even-degree exterior
   elements lie in the center of `ExteriorAlgebra R M`, ordered products of even-degree factors are
   invariant under `Equiv.Perm (Fin m)`, and `m! * hyperpfaffian L m b (∑ i ∈ S, ω i)` expands as
   the sum over all ordered tuples `f : Fin m → S` of `b.topIntegral` on the corresponding exterior
   product.

## Main declarations

* `exteriorPower.topIntegral_prefix_mul_pow`,
  `exteriorPower.hyperpfaffian_map_eq_inv_factorial_mul_topIntegral_prefix`,
  `exteriorPower.hyperpfaffian_map_eq_rat_inv_factorial_mul_topIntegral_prefix`: general
  complementary block-split projection and divided-power specializations.
* `exteriorPower.topIntegral_prefix_mul_pow_pi`,
  `exteriorPower.topIntegral_prefix_mul_pow_pi_add`: standard `Pi.basisFun` specializations on
  `Fin (L * (m₁ + m₂)) → R` and `Fin (L * m₁ + L * m₂) → R`.
* `exteriorPower.list_prod_even_comp_perm`, `exteriorPower.topIntegral_sum_pow`,
  `exteriorPower.factorial_mul_hyperpfaffian_sum`,
  `exteriorPower.hyperpfaffian_sum_eq_inv_factorial_mul_sum`: permutation invariance of even
  products and multinomial hyperpfaffian expansion.
* `exteriorPower.topIntegral_prefix_mul_pow_four_witness`,
  `exteriorPower.factorial_mul_hyperpfaffian_sum_four_two_witness`: concrete non-degenerate
  degree-`4` projection and multinomial witnesses.

## References

* Christopher D. Sinclair, Jonathan M. Wells, *Hyperpfaffian Correlations for Beta-Ensembles:
  Beta an Even Square Integer*, arXiv:2509.05487 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace exteriorPower

/-! ### 1. Block-Split Complementary Projection -/

section BlockSplitProjection

variable {R M M₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup M₂] [Module R M₂]

/-- **Block-split complementary projection theorem.** Let `b` be a basis of `M` indexed by
`Fin (L * (m₁ + m₂))`, `b₂` a basis of `M₂` indexed by `Fin (L * m₂)`, and `π₂ : M →ₗ[R] M₂` a
linear projection annihilating the first `L * m₁` basis vectors and mapping the remaining `L * m₂`
basis vectors onto `b₂`. For even positive `L`, `c : R`, and `γ : ⋀[R]^L M`,
`b.topIntegral ((c • b.ExteriorAlgebra (prefixFinset L m₁ m₂)) * (γ : ExteriorAlgebra R M) ^ m₂) =`
`c * (m₂.factorial : R) * hyperpfaffian L m₂ b₂ (exteriorPower.map L π₂ γ)`. -/
theorem topIntegral_prefix_mul_pow {L m₁ m₂ : ℕ} (hL : Even L) (hL0 : 0 < L)
    (b : Module.Basis (Fin (L * (m₁ + m₂))) R M) (b₂ : Module.Basis (Fin (L * m₂)) R M₂)
    (π₂ : M →ₗ[R] M₂)
    (hπ₁ : ∀ i : Fin (L * (m₁ + m₂)), (i : ℕ) < L * m₁ → π₂ (b i) = 0)
    (hπ₂ : ∀ k : Fin (L * m₂), π₂ (b (suffixOrderEmb L m₁ m₂ k)) = b₂ k)
    (c : R) (γ : ⋀[R]^L M) :
    b.topIntegral ((c • b.ExteriorAlgebra (prefixFinset L m₁ m₂)) *
        (γ : ExteriorAlgebra R M) ^ m₂) =
      c * (m₂.factorial : R) * hyperpfaffian L m₂ b₂ (map L π₂ γ) := by
  rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]; congr 1
  have hP_card : (prefixFinset L m₁ m₂).card = L * m₁ := by
    let p_emb : Fin (L * m₁) ↪ Fin (L * (m₁ + m₂)) :=
      ⟨fun i ↦ ⟨i.val,
          by rw [Nat.mul_add]; exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have heq : prefixFinset L m₁ m₂ = Finset.univ.map p_emb := by
      ext i; simp only [mem_prefixFinset_iff, Finset.mem_map, Finset.mem_univ, true_and, p_emb]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let P : Set.powersetCard (Fin (L * (m₁ + m₂))) (L * m₁) := ⟨prefixFinset L m₁ m₂, hP_card⟩
  change b.topIntegral (b.ExteriorAlgebra P.val * (γ : ExteriorAlgebra R M) ^ m₂) = _
  rw [topIntegral_basis_mul_pow_of_compl (Nat.mul_add L m₁ m₂).symm hL b b₂ P
      (suffixOrderEmb L m₁ m₂)
      (fun i ↦ by
        rw [mem_range_suffixOrderEmb_iff]
        change L * m₁ ≤ i.val ↔ i ∉ prefixFinset L m₁ m₂
        rw [mem_prefixFinset_iff]; omega)
      π₂ (fun i hi ↦ hπ₁ i ((mem_prefixFinset_iff L m₁ m₂ i).mp hi)) hπ₂ γ,
    sign_of_mem_iff_lt (Nat.mul_add L m₁ m₂).symm P (mem_prefixFinset_iff L m₁ m₂),
    Units.val_one, one_zsmul, factorial_mul_hyperpfaffian hL hL0 b₂ (map L π₂ γ)]

/-- Divided-power form of `topIntegral_prefix_mul_pow` over a characteristic-zero field `K`. -/
theorem hyperpfaffian_map_eq_inv_factorial_mul_topIntegral_prefix
    {K V V₂ : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup V₂] [Module K V₂]
    {L m₁ m₂ : ℕ} (hL : Even L) (hL0 : 0 < L)
    (b : Module.Basis (Fin (L * (m₁ + m₂))) K V) (b₂ : Module.Basis (Fin (L * m₂)) K V₂)
    (π₂ : V →ₗ[K] V₂)
    (hπ₁ : ∀ i : Fin (L * (m₁ + m₂)), (i : ℕ) < L * m₁ → π₂ (b i) = 0)
    (hπ₂ : ∀ k : Fin (L * m₂), π₂ (b (suffixOrderEmb L m₁ m₂ k)) = b₂ k)
    (γ : ⋀[K]^L V) :
    hyperpfaffian L m₂ b₂ (map L π₂ γ) =
      (m₂.factorial : K)⁻¹ *
        b.topIntegral (b.ExteriorAlgebra (prefixFinset L m₁ m₂) *
          (γ : ExteriorAlgebra K V) ^ m₂) := by
  have h1 := topIntegral_prefix_mul_pow hL hL0 b b₂ π₂ hπ₁ hπ₂ (1 : K) γ
  rw [one_smul, one_mul] at h1
  rw [h1, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m₂)), one_mul]

/-- Divided-power form of `topIntegral_prefix_mul_pow` over a commutative `ℚ`-algebra `R`. -/
theorem hyperpfaffian_map_eq_rat_inv_factorial_mul_topIntegral_prefix [Algebra ℚ R]
    {L m₁ m₂ : ℕ} (hL : Even L) (hL0 : 0 < L)
    (b : Module.Basis (Fin (L * (m₁ + m₂))) R M) (b₂ : Module.Basis (Fin (L * m₂)) R M₂)
    (π₂ : M →ₗ[R] M₂)
    (hπ₁ : ∀ i : Fin (L * (m₁ + m₂)), (i : ℕ) < L * m₁ → π₂ (b i) = 0)
    (hπ₂ : ∀ k : Fin (L * m₂), π₂ (b (suffixOrderEmb L m₁ m₂ k)) = b₂ k)
    (γ : ⋀[R]^L M) :
    hyperpfaffian L m₂ b₂ (map L π₂ γ) =
      (m₂.factorial : ℚ)⁻¹ •
        b.topIntegral (b.ExteriorAlgebra (prefixFinset L m₁ m₂) *
          (γ : ExteriorAlgebra R M) ^ m₂) := by
  have h1 := topIntegral_prefix_mul_pow hL hL0 b b₂ π₂ hπ₁ hπ₂ (1 : R) γ
  rw [one_smul, one_mul] at h1
  rw [h1, Algebra.smul_def, ← mul_assoc,
    show (m₂.factorial : R) = algebraMap ℚ R (m₂.factorial : ℚ) by simp, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m₂)), map_one, one_mul]

/-- Specialization of `topIntegral_prefix_mul_pow` to standard `Pi.basisFun` bases on
`Fin (L * (m₁ + m₂)) → R` and `Fin (L * m₂) → R`. -/
theorem topIntegral_prefix_mul_pow_pi {L m₁ m₂ : ℕ} (hL : Even L) (hL0 : 0 < L)
    (c : R) (γ : ⋀[R]^L (Fin (L * (m₁ + m₂)) → R)) :
    (Pi.basisFun R (Fin (L * (m₁ + m₂)))).topIntegral
        ((c • (Pi.basisFun R (Fin (L * (m₁ + m₂)))).ExteriorAlgebra (prefixFinset L m₁ m₂)) *
          (γ : ExteriorAlgebra R _) ^ m₂) =
      c * (m₂.factorial : R) *
        hyperpfaffian L m₂ (Pi.basisFun R (Fin (L * m₂)))
          (map L (LinearMap.funLeft R R (suffixOrderEmb L m₁ m₂)) γ) := by
  refine topIntegral_prefix_mul_pow hL hL0 (Pi.basisFun R (Fin (L * (m₁ + m₂))))
    (Pi.basisFun R (Fin (L * m₂))) (LinearMap.funLeft R R (suffixOrderEmb L m₁ m₂)) ?_ ?_ c γ
  · intro i hi; ext k
    simp only [LinearMap.funLeft_apply, Pi.basisFun_apply, Pi.zero_apply]
    exact Pi.single_eq_of_ne (i := i) (i' := suffixOrderEmb L m₁ m₂ k)
      (fun h ↦ by have := congrArg Fin.val h; simp only [val_suffixOrderEmb] at this; omega) 1
  · intro k; ext j
    simp only [LinearMap.funLeft_apply, Pi.basisFun_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [Pi.single_eq_of_ne hjk,
        Pi.single_eq_of_ne (fun h ↦ hjk ((suffixOrderEmb L m₁ m₂).injective h))]

private theorem exteriorAlgebra_reindex_orderIso {κ₁ κ₂ : Type*}
    [LinearOrder κ₁] [LinearOrder κ₂]
    (b : Module.Basis κ₁ R M) (e : κ₁ ≃o κ₂) (S : Finset κ₁) :
    (b.reindex e.toEquiv).ExteriorAlgebra (S.map e.toEmbedding) = b.ExteriorAlgebra S := by
  let s : Set.powersetCard κ₁ S.card := ⟨S, rfl⟩
  let s' : Set.powersetCard κ₂ S.card := mapOrderEmb e.toOrderEmbedding s
  have hs' : S.map e.toEmbedding = s'.val := (coe_mapOrderEmb e.toOrderEmbedding s).symm
  rw [hs', ExteriorAlgebra.basis_eq_coe_basis (b.reindex e.toEquiv) s',
    show b.ExteriorAlgebra S = b.ExteriorAlgebra s.val from rfl,
    ExteriorAlgebra.basis_eq_coe_basis b s]
  congr 1
  rw [basis_apply, basis_apply, ιMulti_family, ιMulti_family, ofFinEmbEquiv_symm_mapOrderEmb]
  congr 1; funext j; simp

/-- Additive-index specialization of `topIntegral_prefix_mul_pow` directly on
`Fin (L * m₁ + L * m₂) → R`, with prefix `{Fin.castAdd (L * m₂) i}` and suffix projection
`LinearMap.funLeft R R (Fin.natAdd (L * m₁))`. -/
theorem topIntegral_prefix_mul_pow_pi_add {L m₁ m₂ : ℕ} (hL : Even L) (hL0 : 0 < L)
    (c : R) (γ : ⋀[R]^L (Fin (L * m₁ + L * m₂) → R)) :
    (Pi.basisFun R (Fin (L * m₁ + L * m₂))).topIntegral
        ((c • (Pi.basisFun R (Fin (L * m₁ + L * m₂))).ExteriorAlgebra
            (Finset.univ.map (Fin.castAddEmb (L * m₂)))) *
          (γ : ExteriorAlgebra R _) ^ m₂) =
      c * (m₂.factorial : R) *
        hyperpfaffian L m₂ (Pi.basisFun R (Fin (L * m₂)))
          (map L (LinearMap.funLeft R R (Fin.natAdd (L * m₁))) γ) := by
  let e : Fin (L * m₁ + L * m₂) ≃o Fin (L * (m₁ + m₂)) :=
    Fin.castOrderIso (Nat.mul_add L m₁ m₂).symm
  let b := (Pi.basisFun R (Fin (L * m₁ + L * m₂))).reindex e.toEquiv
  have hb_top : b.topIntegral = (Pi.basisFun R (Fin (L * m₁ + L * m₂))).topIntegral := by
    refine (Pi.basisFun R (Fin (L * m₁ + L * m₂))).ExteriorAlgebra.ext fun S ↦ ?_
    rw [← exteriorAlgebra_reindex_orderIso (Pi.basisFun R (Fin (L * m₁ + L * m₂))) e S,
      b.topIntegral_basis, exteriorAlgebra_reindex_orderIso,
      (Pi.basisFun R (Fin (L * m₁ + L * m₂))).topIntegral_basis]
    have hiff : S.map e.toEmbedding = Finset.univ ↔ S = Finset.univ := by
      constructor
      · intro h
        ext x
        simp only [Finset.mem_univ, iff_true]
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp (h ▸ Finset.mem_univ (e x))
        exact e.injective hyx ▸ hy
      · intro h
        subst h
        ext i
        simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
        exact ⟨e.symm i, e.apply_symm_apply i⟩
    exact if_congr hiff rfl rfl
  have hpref : b.ExteriorAlgebra (prefixFinset L m₁ m₂) =
      (Pi.basisFun R (Fin (L * m₁ + L * m₂))).ExteriorAlgebra
        (Finset.univ.map (Fin.castAddEmb (L * m₂))) := by
    have hset : prefixFinset L m₁ m₂ =
        (Finset.univ.map (Fin.castAddEmb (L * m₂))).map e.toEmbedding := by
      ext i; simp only [mem_prefixFinset_iff, Finset.mem_map, Finset.mem_univ, true_and,
        Fin.castAddEmb_apply]
      exact ⟨fun hi ↦ ⟨Fin.castAdd (L * m₂) ⟨i.val, hi⟩, ⟨⟨i.val, hi⟩, rfl⟩, Fin.ext rfl⟩,
        fun ⟨_, ⟨j, hj⟩, hji⟩ ↦ by rw [← hji, ← hj]; exact j.isLt⟩
    rw [hset]
    exact exteriorAlgebra_reindex_orderIso (Pi.basisFun R (Fin (L * m₁ + L * m₂))) e _
  rw [← hb_top, ← hpref]
  refine topIntegral_prefix_mul_pow hL hL0 b (Pi.basisFun R (Fin (L * m₂)))
    (LinearMap.funLeft R R (Fin.natAdd (L * m₁))) ?_ ?_ c γ
  · intro i hi; ext k
    simp only [LinearMap.funLeft_apply, b, Module.Basis.reindex_apply, Pi.basisFun_apply,
      Pi.zero_apply]
    exact Pi.single_eq_of_ne (i := e.toEquiv.symm i) (i' := Fin.natAdd (L * m₁) k)
      (fun h ↦ by have hv := congrArg Fin.val h; change L * m₁ + k.val = i.val at hv; omega) 1
  · intro k; ext j
    simp only [LinearMap.funLeft_apply, b, Module.Basis.reindex_apply, Pi.basisFun_apply]
    have hidx : e.toEquiv.symm (suffixOrderEmb L m₁ m₂ k) = Fin.natAdd (L * m₁) k :=
      Fin.ext (by simp [e, val_suffixOrderEmb])
    rw [hidx]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne (fun h ↦ hjk (Fin.natAdd_injective _ _ h))]

end BlockSplitProjection

/-! ### 2. Permutation Invariance and Multinomial Expansion -/

section MultinomialExpansion

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Permuting the factors of an ordered product of even-degree exterior elements leaves the product
unchanged in `ExteriorAlgebra R M`. -/
theorem list_prod_even_comp_perm {L m : ℕ} (hL : Even L)
    (ω : Fin m → ⋀[R]^L M) (σ : Equiv.Perm (Fin m)) :
    (List.ofFn fun r : Fin m ↦ (ω (σ r) : ExteriorAlgebra R M)).prod =
      (List.ofFn fun r : Fin m ↦ (ω r : ExteriorAlgebra R M)).prod := by
  let Z := Subalgebra.center R (ExteriorAlgebra R M)
  let g : Fin m → Z := fun r ↦ ⟨(ω r : ExteriorAlgebra R M), coe_mem_center_of_even hL (ω r)⟩
  have hcoe : ∀ f : Fin m → Z,
      (List.ofFn fun r : Fin m ↦ (f r : ExteriorAlgebra R M)).prod =
        ((∏ r : Fin m, f r : Z) : ExteriorAlgebra R M) := fun f ↦ by
    rw [← Fin.prod_ofFn f]
    have hmap := map_list_prod Z.val (List.ofFn f)
    rw [List.map_ofFn] at hmap; exact hmap.symm
  change (List.ofFn fun r : Fin m ↦ ((fun r ↦ g (σ r)) r : ExteriorAlgebra R M)).prod =
    (List.ofFn fun r : Fin m ↦ (g r : ExteriorAlgebra R M)).prod
  rw [hcoe (fun r ↦ g (σ r)), hcoe g]
  exact congrArg Subtype.val (Equiv.prod_comp σ g)

private theorem sum_pow_eq_sum_list_prod {A ι : Type*} [Semiring A] (S : Finset ι) (f : ι → A) :
    ∀ m : ℕ, (∑ i ∈ S, f i) ^ m =
      ∑ g : Fin m → S, (List.ofFn fun r : Fin m ↦ f (g r).val).prod
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ', sum_pow_eq_sum_list_prod S f m, Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_coe_sort S]
    let e : (S × (Fin m → S)) ≃ (Fin (m + 1) → S) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun g ↦ (g 0, Fin.tail g)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl
        right_inv := fun g ↦ Fin.cons_self_tail g }
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [e, List.ofFn_succ]

/-- **Multinomial power expansion for top-degree integration.** For any finite index set `S`,
indexed family `ω : ι → ⋀[R]^L M`, basis `b : Module.Basis κ R M`, and exponent `m`,
`b.topIntegral ((∑ i ∈ S, (ω i : ExteriorAlgebra R M)) ^ m)` equals the sum over `f : Fin m → S`
of `b.topIntegral` evaluated on the ordered exterior product of `ω (f r)`. -/
theorem topIntegral_sum_pow {ι κ : Type*} [Fintype κ] [LinearOrder κ]
    (b : Module.Basis κ R M) (L m : ℕ) (S : Finset ι) (ω : ι → ⋀[R]^L M) :
    b.topIntegral ((∑ i ∈ S, (ω i : ExteriorAlgebra R M)) ^ m) =
      ∑ f : Fin m → S,
        b.topIntegral (List.ofFn fun r : Fin m ↦ (ω (f r).val : ExteriorAlgebra R M)).prod := by
  rw [sum_pow_eq_sum_list_prod S (fun i ↦ (ω i : ExteriorAlgebra R M)) m, map_sum]

/-- **Multinomial expansion of `m! * hyperpfaffian` on a finite sum.** For even positive `L`,
any basis `b : Module.Basis (Fin (L * m)) R M`, finite index set `S`, and family `ω : ι → ⋀[R]^L M`,
`(m.factorial : R) * hyperpfaffian L m b (∑ i ∈ S, ω i)` equals the sum over `f : Fin m → S`
of `b.topIntegral` evaluated on the ordered exterior product of `ω (f r)`. -/
theorem factorial_mul_hyperpfaffian_sum {ι : Type*} {L m : ℕ} (hL : Even L) (hL0 : 0 < L)
    (b : Module.Basis (Fin (L * m)) R M) (S : Finset ι) (ω : ι → ⋀[R]^L M) :
    (m.factorial : R) * hyperpfaffian L m b (∑ i ∈ S, ω i) =
      ∑ f : Fin m → S,
        b.topIntegral (List.ofFn fun r : Fin m ↦ (ω (f r).val : ExteriorAlgebra R M)).prod := by
  rw [factorial_mul_hyperpfaffian hL hL0 b (∑ i ∈ S, ω i), Submodule.coe_sum,
    topIntegral_sum_pow b L m S ω]

/-- Divided-power form of `factorial_mul_hyperpfaffian_sum` over a characteristic-zero field `K`. -/
theorem hyperpfaffian_sum_eq_inv_factorial_mul_sum
    {K V ι : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {L m : ℕ} (hL : Even L) (hL0 : 0 < L)
    (b : Module.Basis (Fin (L * m)) K V) (S : Finset ι) (ω : ι → ⋀[K]^L V) :
    hyperpfaffian L m b (∑ i ∈ S, ω i) =
      (m.factorial : K)⁻¹ *
        ∑ f : Fin m → S,
          b.topIntegral (List.ofFn fun r : Fin m ↦ (ω (f r).val : ExteriorAlgebra K V)).prod := by
  rw [← factorial_mul_hyperpfaffian_sum hL hL0 b S ω, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]

end MultinomialExpansion

/-! ### 3. Concrete Non-Degenerate Projection and Multinomial Witnesses -/

section Witnesses

/-- **Non-degenerate degree-`4` block-split projection witness (`L = 4, m₁ = 1, m₂ = 2, N = 12`).**
On `Fin 12 → ℤ`, the `4`-vector `γ` combining suffix block blades with a cross-block term
`11 • (b_0 ∧ b_4 ∧ b_5 ∧ b_8)` projects under `suffixOrderEmb 4 1 2` to `2 • B_0 + 5 • B_1` with
top-integral prefix pairing `7 * 2! * (2 * 5) = 140`. -/
theorem topIntegral_prefix_mul_pow_four_witness :
    let b := Pi.basisFun ℤ (Fin (4 * (1 + 2)))
    let γ : ⋀[ℤ]^4 (Fin (4 * (1 + 2)) → ℤ) :=
      2 • blockBasis 4 3 b 1 + 5 • blockBasis 4 3 b 2 +
        11 • ιMulti ℤ 4 ![b 0, b 4, b 5, b 8]
    b.topIntegral ((7 • b.ExteriorAlgebra (prefixFinset 4 1 2)) *
        (γ : ExteriorAlgebra ℤ _) ^ 2) = 140 := by
  intro b γ
  refine (topIntegral_prefix_mul_pow_pi (by decide : Even 4) (by decide : 0 < 4) 7 γ).trans ?_
  let b₂ := Pi.basisFun ℤ (Fin (4 * 2))
  let π₂ := LinearMap.funLeft ℤ ℤ (suffixOrderEmb 4 1 2)
  have hπ_zero : π₂ (b 0) = 0 := by
    ext k
    simp only [π₂, LinearMap.funLeft_apply, b, Pi.basisFun_apply, Pi.zero_apply]
    exact Pi.single_eq_of_ne
      (fun h ↦ by
        have hv : (suffixOrderEmb 4 1 2 k : ℕ) = 0 := congrArg Fin.val h
        rw [val_suffixOrderEmb] at hv; omega) 1
  have hcross : map 4 π₂ (ιMulti ℤ 4 ![b 0, b 4, b 5, b 8]) = 0 := by
    rw [map_apply_ιMulti]
    exact (ιMulti ℤ 4).map_coord_zero (0 : Fin 4) (by simp [hπ_zero])
  have hblk : ∀ r : Fin 2, map 4 π₂ (blockBasis 4 3 b r.succ) = blockBasis 4 2 b₂ r := fun r ↦ by
    rw [blockBasis_def, blockBasis_def, basis_apply, basis_apply, ιMulti_family, ιMulti_family,
      map_apply_ιMulti]
    have hsub : mapOrderEmb (suffixOrderEmb 4 1 2) (blockSubset 4 2 r) =
        blockSubset 4 3 r.succ := Subtype.ext (by
      ext i; rw [coe_mapOrderEmb, Finset.mem_map]
      change (∃ a ∈ blockSubset 4 2 r, suffixOrderEmb 4 1 2 a = i) ↔ i ∈ blockSubset 4 3 r.succ
      rw [mem_blockSubset_iff]
      constructor
      · rintro ⟨a, ha, rfl⟩
        rw [mem_blockSubset_iff] at ha
        simp only [val_suffixOrderEmb, Fin.val_succ] at ha ⊢; omega
      · intro hi
        have hlt : i.val < 12 := i.isLt
        simp only [Fin.val_succ] at hi
        refine ⟨⟨i.val - 4, by omega⟩, ?_,
          Fin.ext (by simp only [val_suffixOrderEmb]; dsimp; omega)⟩
        rw [mem_blockSubset_iff]; dsimp; omega)
    rw [← hsub, ofFinEmbEquiv_symm_mapOrderEmb]
    congr 1; funext j
    ext q
    simp only [Function.comp_apply, RelEmbedding.coe_trans, π₂, LinearMap.funLeft_apply, b, b₂,
      Pi.basisFun_apply]
    by_cases hq : q = Set.powersetCard.ofFinEmbEquiv.symm (blockSubset 4 2 r) j
    · subst hq; simp
    · rw [Pi.single_eq_of_ne hq,
        Pi.single_eq_of_ne (fun h ↦ hq ((suffixOrderEmb 4 1 2).injective h))]
  have hmap : map 4 π₂ γ = ∑ r : Fin 2, (![2, 5] : Fin 2 → ℤ) r • blockBasis 4 2 b₂ r := by
    simp only [γ, map_add, map_nsmul, hcross, smul_zero, add_zero]
    rw [show (1 : Fin 3) = Fin.succ 0 from rfl, show (2 : Fin 3) = Fin.succ 1 from rfl,
      hblk 0, hblk 1, Fin.sum_univ_two]
    dsimp
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul,
      show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, natCast_zsmul]
  change 7 * ((2 : ℕ).factorial : ℤ) * hyperpfaffian 4 2 b₂ (map 4 π₂ γ) = 140
  rw [hmap, hyperpfaffian_diagonal (by decide : 0 < 4) b₂ ![2, 5], Fin.prod_univ_two]
  norm_num [Nat.factorial]

/-- **Non-degenerate degree-`4` multinomial hyperpfaffian witness (`L = 4, m = 2, N = 8`).**
Evaluating the multinomial ordered-product expansion on `![2 • B_0, 3 • B_1]` over `Fin 8 → ℤ`
produces `2! * 6 = 12`. -/
theorem factorial_mul_hyperpfaffian_sum_four_two_witness :
    let b := Pi.basisFun ℤ (Fin (4 * 2))
    let ω : Fin 2 → ⋀[ℤ]^4 (Fin (4 * 2) → ℤ) :=
      ![2 • blockBasis 4 2 b 0, 3 • blockBasis 4 2 b 1]
    ∑ f : Fin 2 → (Finset.univ : Finset (Fin 2)),
      b.topIntegral (List.ofFn fun r : Fin 2 ↦ (ω (f r).val : ExteriorAlgebra ℤ _)).prod = 12 := by
  intro b ω
  rw [← factorial_mul_hyperpfaffian_sum (by decide : Even 4) (by decide : 0 < 4) b Finset.univ ω]
  have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), ω i =
      2 • blockBasis 4 2 b 0 + 3 • blockBasis 4 2 b 1 := by
    rw [Fin.sum_univ_two]; rfl
  rw [hsum, hyperpfaffian_four_two_witness]
  norm_num [Nat.factorial]

end Witnesses

end exteriorPower
