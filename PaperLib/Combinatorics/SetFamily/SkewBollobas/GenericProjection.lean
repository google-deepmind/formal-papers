module

public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

import PaperLib.LinearAlgebra.FiniteDimensional.GeneralPositionMap
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Dual
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-!
# Generic Subspace Projections, Exterior-Power Pairing Criteria, and Triangular Independence

This module collects the linear-algebraic and multilinear primitives underlying generic projection
and exterior-power arguments for skew and weak Bollobás subspace systems under standard Lean
axioms:

1. **Generic linear projections**: over an infinite field `F`, in any finite-dimensional
   `F`-vector space `V`, finitely many subspaces of dimension at most `s` (or equal to `s`) admit a
   single linear projection `π : V →ₗ[F] (Fin s → F)` restricting injectively to each subspace
   (`LinearMap.exists_injOn_subspaces_of_finrank_le`,
   `LinearMap.exists_injOn_subspaces_of_finrank_eq`), derived from
   `LinearMap.exists_inGeneralPosition_of_infinite`.
2. **Basis concatenation and exterior-algebraic nonvanishing**: concatenating `Fin`-indexed bases
   of two submodules `A` and `B` yields a linearly independent family if and only if `Disjoint A B`
   (`Submodule.linearIndependent_fin_append_iff`). Over a field, the corresponding exterior-algebra
   product, `exteriorPower.wedge`, and complementary-degree `exteriorPower.wedgePairing` are nonzero
   if and only if `Disjoint A B` (`exteriorPower.wedge_ιMulti_ne_zero_iff`,
   `exteriorPower.coe_ιMulti_mul_coe_ιMulti_ne_zero_iff`,
   `exteriorPower.wedgePairing_ιMulti_ne_zero_iff`).
3. **Triangular pairing linear independence**: for a bilinear pairing `Φ : E →ₗ[F] H →ₗ[F] G`
   and families `x : ι → E`, `y : ι → H` indexed by a linear order `ι`, nonvanishing diagonal
   pairings together with upper-vanishing (`∀ ⦃i j⦄, i < j → Φ (x i) (y j) = 0`) or
   lower-vanishing (`∀ ⦃i j⦄, j < i → Φ (x i) (y j) = 0`) entail `LinearIndependent F x`
   (`LinearIndependent.of_lowerTriangular_pairing`, `LinearIndependent.of_upperTriangular_pairing`).
4. **Exterior-power tensor rank and tail binomial products**: the rank of a finite tensor product
   of exterior powers equals the product of the binomial coefficients of factor ranks
   (`PiTensorProduct.finrank_exteriorPower`), and the product of tail-sum binomial coefficients
   equals the multinomial coefficient (`Nat.prod_choose_tail_eq_multinomial`).
5. **Non-vacuity witnesses**: explicit non-degenerate witnesses on `Fin 3 → ℚ` and `Fin 2 → ℚ`
   (`LinearMap.exists_injOn_two_lines_fin_three`,
   `PiTensorProduct.exists_lowerTriangular_finrank_multinomial_fin_three`).

## Main declarations

- `LinearMap.exists_injOn_subspaces_of_finrank_le`,
  `LinearMap.exists_injOn_subspaces_of_finrank_eq`
- `Submodule.linearIndependent_fin_append_iff`
- `exteriorPower.wedge_ιMulti_ne_zero_iff`,
  `exteriorPower.coe_ιMulti_mul_coe_ιMulti_ne_zero_iff`,
  `exteriorPower.wedgePairing_ιMulti_ne_zero_iff`
- `LinearIndependent.of_lowerTriangular_pairing`,
  `LinearIndependent.of_upperTriangular_pairing`
- `PiTensorProduct.finrank_exteriorPower`
- `Nat.prod_choose_tail_eq_multinomial`
- `LinearMap.exists_injOn_two_lines_fin_three`,
  `PiTensorProduct.exists_lowerTriangular_finrank_multinomial_fin_three`

## References

* Zhiyi Liu, Lihua Feng, Tingzeng Wu, *Bollobás-type inequalities for subspaces via weight
  invariance*, arXiv:2603.25007 (2026) (source licensed under CC BY 4.0).
-/

public section

section GenericProjection

namespace LinearMap

/-- Over an infinite field `F`, in any finite-dimensional `F`-vector space `V`, finitely many
subspaces `(W i)_{i ∈ S}` of dimension at most `s` admit a single linear projection
`π : V →ₗ[F] (Fin s → F)` that restricts injectively to each `W i`. -/
theorem exists_injOn_subspaces_of_finrank_le {F V ι : Type*} [Field F] [Infinite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {s : ℕ} (S : Finset ι) (W : ι → Submodule F V)
    (hW : ∀ i ∈ S, Module.finrank F (W i) ≤ s) :
    ∃ π : V →ₗ[F] (Fin s → F), ∀ i ∈ S, Set.InjOn π (W i : Set V) := by
  obtain ⟨π, hπ⟩ :=
    LinearMap.exists_inGeneralPosition_of_infinite (W := Fin s → F) (fun i : S ↦ W i.val)
  refine ⟨π, fun i hiS ↦ ?_⟩
  have hgp := hπ.apply_finrank ⟨i, hiS⟩
  rw [Module.finrank_fin_fun, min_eq_left (hW i hiS)] at hgp
  let f : W i →ₗ[F] (Fin s → F) := π.domRestrict (W i)
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict, hgp] at hdim
  have hker0 : Module.finrank F (LinearMap.ker f) = 0 := by omega
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
  intro x hx y hy hxy
  have hfxy : f ⟨x, hx⟩ = f ⟨y, hy⟩ := hxy
  exact congrArg Subtype.val (hinj hfxy)

/-- Over an infinite field `F`, in any finite-dimensional `F`-vector space `V`, finitely many
subspaces `(W i)_{i ∈ S}` of equal dimension `s` admit a single linear projection
`π : V →ₗ[F] (Fin s → F)` that restricts injectively to each `W i`. -/
theorem exists_injOn_subspaces_of_finrank_eq {F V ι : Type*} [Field F] [Infinite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {s : ℕ} (S : Finset ι) (W : ι → Submodule F V)
    (hW : ∀ i ∈ S, Module.finrank F (W i) = s) :
    ∃ π : V →ₗ[F] (Fin s → F), ∀ i ∈ S, Set.InjOn π (W i : Set V) :=
  exists_injOn_subspaces_of_finrank_le S W fun i hi ↦ (hW i hi).le

end LinearMap

end GenericProjection

section BasisAppendAndExterior

namespace Submodule

private theorem linearIndependent_coe_basis {F V ι : Type*} [Ring F]
    [AddCommGroup V] [Module F V] {A : Submodule F V} (b : Module.Basis ι F A) :
    LinearIndependent F (fun i ↦ (b i : V)) := by
  change LinearIndependent F (A.subtype ∘ b)
  exact b.linearIndependent.map' A.subtype (Submodule.ker_subtype A)

private theorem span_range_coe_basis {F V ι : Type*} [Semiring F]
    [AddCommMonoid V] [Module F V] {A : Submodule F V} (b : Module.Basis ι F A) :
    Submodule.span F (Set.range (fun i ↦ (b i : V))) = A := by
  have himg : Set.range (fun i ↦ (b i : V)) = A.subtype '' Set.range b := by
    ext v
    simp [Set.mem_image]
  rw [himg, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]

/-- Over a ring `F`, the concatenation `Fin.append` of `Fin`-indexed bases of two submodules `A`
and `B` of `V` is linearly independent in `V` if and only if `Disjoint A B`. -/
theorem linearIndependent_fin_append_iff {F V : Type*} [Ring F] [AddCommGroup V] [Module F V]
    {a b : ℕ} {A B : Submodule F V}
    (bA : Module.Basis (Fin a) F A) (bB : Module.Basis (Fin b) F B) :
    LinearIndependent F (Fin.append (fun i ↦ (bA i : V)) (fun j ↦ (bB j : V))) ↔
      Disjoint A B := by
  rw [TauCeti.linearIndependent_fin_append, span_range_coe_basis bA, span_range_coe_basis bB]
  exact ⟨fun h ↦ h.2.2,
    fun h ↦ ⟨linearIndependent_coe_basis bA, linearIndependent_coe_basis bB, h⟩⟩

end Submodule

namespace exteriorPower

private theorem coe_linearEquiv_ofEq {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {d e : ℕ} (hde : d = e) (w : ⋀[R]^d M) :
    ((LinearEquiv.ofEq (⋀[R]^d M) (⋀[R]^e M) (congrArg (⋀[R]^· M) hde) w : ⋀[R]^e M) :
      ExteriorAlgebra R M) = w := by
  subst hde
  rfl

/-- Over any field `F`, the exterior-power wedge of pure exterior products of bases of `A` and
`B` is nonzero if and only if `Disjoint A B`. -/
theorem wedge_ιMulti_ne_zero_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {a b : ℕ} {A B : Submodule F V}
    (bA : Module.Basis (Fin a) F A) (bB : Module.Basis (Fin b) F B) :
    wedge F V a b (ιMulti F a (fun i ↦ (bA i : V)))
        (ιMulti F b (fun j ↦ (bB j : V))) ≠ 0 ↔
      Disjoint A B := by
  rw [wedge_ιMulti, ιMulti_ne_zero_iff, Submodule.linearIndependent_fin_append_iff bA bB]

/-- Over any field `F`, the product in `ExteriorAlgebra F V` of the pure exterior products of bases
of `A` and `B` is nonzero if and only if `Disjoint A B`. -/
theorem coe_ιMulti_mul_coe_ιMulti_ne_zero_iff {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {a b : ℕ} {A B : Submodule F V}
    (bA : Module.Basis (Fin a) F A) (bB : Module.Basis (Fin b) F B) :
    (ιMulti F a (fun i ↦ (bA i : V)) : ExteriorAlgebra F V) *
        (ιMulti F b (fun j ↦ (bB j : V)) : ExteriorAlgebra F V) ≠ 0 ↔
      Disjoint A B := by
  rw [← coe_wedge, ne_eq, ZeroMemClass.coe_eq_zero, ← ne_eq, wedge_ιMulti_ne_zero_iff bA bB]

/-- Over any field `F` with a top-degree trivialization `vol : ⋀[F]^(finrank F M) M ≃ₗ[F] F`,
the complementary-degree `wedgePairing` of the pure exterior products of bases of `A` and `B` is
nonzero if and only if `Disjoint A B`. -/
theorem wedgePairing_ιMulti_ne_zero_iff {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (vol : ⋀[F]^(Module.finrank F M) M ≃ₗ[F] F)
    {a b : ℕ} (hab : a + b = Module.finrank F M)
    {A B : Submodule F M}
    (bA : Module.Basis (Fin a) F A) (bB : Module.Basis (Fin b) F B) :
    wedgePairing vol hab (ιMulti F a (fun i ↦ (bA i : M)))
        (ιMulti F b (fun j ↦ (bB j : M))) ≠ 0 ↔
      Disjoint A B := by
  let x : ⋀[F]^a M := ιMulti F a (fun i ↦ (bA i : M))
  let y : ⋀[F]^b M := ιMulti F b (fun j ↦ (bB j : M))
  let w : ⋀[F]^(a + b) M := wedge F M a b x y
  let z : ⋀[F]^(Module.finrank F M) M :=
    LinearEquiv.ofEq (⋀[F]^(a + b) M) (⋀[F]^(Module.finrank F M) M)
      (congrArg (⋀[F]^· M) hab) w
  have hz_coe : (x : ExteriorAlgebra F M) * y = z := by
    rw [← coe_wedge, coe_linearEquiv_ofEq hab w]
  rw [wedgePairing_apply_eq_of_coe_mul_eq vol hab x y z hz_coe, ne_eq,
    LinearEquiv.map_eq_zero_iff, LinearEquiv.map_eq_zero_iff, ← ne_eq,
    wedge_ιMulti_ne_zero_iff bA bB]

end exteriorPower

end BasisAppendAndExterior

section TriangularPairing

namespace LinearIndependent

/-- Over a field `F`, if a bilinear pairing `Φ : E →ₗ[F] H →ₗ[F] G` and families `x : ι → E`,
`y : ι → H` over a linear order `ι` satisfy `Φ (x i) (y i) ≠ 0` for all `i` and
`Φ (x i) (y j) = 0` whenever `i < j`, then `x` is `F`-linearly independent. -/
theorem of_lowerTriangular_pairing {F E H G ι : Type*} [Field F] [LinearOrder ι]
    [AddCommGroup E] [Module F E] [AddCommGroup H] [Module F H]
    [AddCommGroup G] [Module F G]
    (Φ : E →ₗ[F] H →ₗ[F] G) {x : ι → E} {y : ι → H}
    (hdiag : ∀ i, Φ (x i) (y i) ≠ 0)
    (hlt : ∀ ⦃i j : ι⦄, i < j → Φ (x i) (y j) = 0) :
    LinearIndependent F x := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  by_contra hl0
  have hsup : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl0
  let j : ι := l.support.max' hsup
  have hlj : l j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem l.support hsup)
  have hpair : ∑ i ∈ l.support, l i • Φ (x i) (y j) = 0 := by
    have h0 : Φ (Finsupp.linearCombination F x l) (y j) = 0 := by
      rw [hl, map_zero, LinearMap.zero_apply]
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply] using h0
  have hsingle : ∑ i ∈ l.support, l i • Φ (x i) (y j) = l j • Φ (x j) (y j) := by
    refine Finset.sum_eq_single j (fun i hi hij ↦ ?_) (fun hnot ↦ ?_)
    · have hlt_ij : i < j := lt_of_le_of_ne (Finset.le_max' l.support i hi) hij
      rw [hlt hlt_ij, smul_zero]
    · exact False.elim (hnot (Finset.max'_mem l.support hsup))
  rw [hsingle] at hpair
  have hzero : Φ (x j) (y j) = 0 := by
    calc Φ (x j) (y j) = (l j)⁻¹ • (l j • Φ (x j) (y j)) := (inv_smul_smul₀ hlj _).symm
      _ = 0 := by rw [hpair, smul_zero]
  exact hdiag j hzero

/-- Dual upper-triangular pairing criterion: if `Φ (x i) (y i) ≠ 0` for all `i` and
`Φ (x i) (y j) = 0` whenever `j < i`, then `x` is `F`-linearly independent. -/
theorem of_upperTriangular_pairing {F E H G ι : Type*} [Field F] [LinearOrder ι]
    [AddCommGroup E] [Module F E] [AddCommGroup H] [Module F H]
    [AddCommGroup G] [Module F G]
    (Φ : E →ₗ[F] H →ₗ[F] G) {x : ι → E} {y : ι → H}
    (hdiag : ∀ i, Φ (x i) (y i) ≠ 0)
    (hgt : ∀ ⦃i j : ι⦄, j < i → Φ (x i) (y j) = 0) :
    LinearIndependent F x := by
  have hli : LinearIndependent F (x ∘ OrderDual.ofDual) :=
    of_lowerTriangular_pairing (ι := ιᵒᵈ) Φ (fun i ↦ hdiag (OrderDual.ofDual i))
      fun _ _ hij ↦ hgt hij
  exact hli.comp OrderDual.toDual OrderDual.toDual.injective

end LinearIndependent

end TriangularPairing

section TensorExteriorAndMultinomial

open scoped TensorProduct

namespace PiTensorProduct

/-- Over a nontrivial commutative ring `F` satisfying `StrongRankCondition F`, the `Module.finrank`
of a finite indexed tensor product `⨂[F] k, ⋀[F]^(a k) (W k)` of exterior powers of finite free
`F`-modules equals `∏ k, (Module.finrank F (W k)).choose (a k)`. -/
theorem finrank_exteriorPower {F κ : Type*} [CommRing F] [StrongRankCondition F]
    [Nontrivial F] [Fintype κ] {W : κ → Type*}
    [∀ k, AddCommGroup (W k)] [∀ k, Module F (W k)]
    [∀ k, Module.Free F (W k)] [∀ k, Module.Finite F (W k)]
    {a : κ → ℕ} :
    Module.finrank F (⨂[F] k, ⋀[F]^(a k) (W k)) =
      ∏ k, (Module.finrank F (W k)).choose (a k) := by
  classical
  let b := Basis.piTensorProduct (fun k ↦ Module.finBasis F (⋀[F]^(a k) (W k)))
  rw [Module.finrank_eq_card_basis b, Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact Finset.prod_congr rfl fun k _ ↦ exteriorPower.finrank_eq F (W k) (a k)

end PiTensorProduct

namespace Nat

private theorem multinomial_image_succ {d : ℕ} (a : Fin (d + 2) → ℕ) :
    Nat.multinomial ((Finset.univ : Finset (Fin (d + 1))).image Fin.succ) a =
      Nat.multinomial Finset.univ (a ∘ Fin.succ) := by
  simp only [Nat.multinomial, Finset.sum_image (Fin.succ_injective _).injOn,
    Finset.prod_image (Fin.succ_injective _).injOn, Function.comp_apply]

/-- Factorizing a multinomial coefficient as a product of tail-sum binomial coefficients:
for any `a : Fin (d + 1) → ℕ`,
`∏ ℓ : Fin d, (∑ r ≥ ℓ.castSucc, a r).choose (a ℓ.castSucc) = Nat.multinomial Finset.univ a`. -/
theorem prod_choose_tail_eq_multinomial {d : ℕ} (a : Fin (d + 1) → ℕ) :
    ∏ ℓ : Fin d,
        (∑ r ∈ Finset.univ.filter (fun r : Fin (d + 1) ↦ ℓ.castSucc ≤ r), a r).choose
          (a ℓ.castSucc) =
      Nat.multinomial Finset.univ a := by
  induction d with
  | zero =>
    rw [Fin.prod_univ_zero]
    simp [Nat.multinomial, Nat.div_self (Nat.factorial_pos _)]
  | succ d ih =>
    rw [Fin.prod_univ_succ]
    have h0_filter :
        Finset.univ.filter (fun r : Fin (d + 2) ↦ (0 : Fin d.succ).castSucc ≤ r) = Finset.univ :=
      Finset.filter_true_of_mem fun r _ ↦ Fin.zero_le r
    have h0_sum :
        ∑ r ∈ Finset.univ.filter (fun r : Fin (d + 2) ↦ (0 : Fin d.succ).castSucc ≤ r), a r =
          a 0 + ∑ r : Fin (d + 1), a r.succ := by
      rw [h0_filter, Fin.sum_univ_succ]
    have htail :
        ∀ ℓ : Fin d,
          ∑ r ∈ Finset.univ.filter (fun r : Fin (d + 2) ↦ ℓ.succ.castSucc ≤ r), a r =
            ∑ r ∈ Finset.univ.filter (fun r : Fin (d + 1) ↦ ℓ.castSucc ≤ r), a r.succ := by
      intro ℓ
      have h0_not : ¬ (ℓ.succ.castSucc ≤ (0 : Fin (d + 2))) := by
        rw [Fin.castSucc_succ, Fin.not_le]
        exact Fin.succ_pos _
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ, ite_eq_right h0_not, zero_add]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [Fin.castSucc_succ, Fin.succ_le_succ_iff]
    have hprod_eq :
        ∏ ℓ : Fin d,
            (∑ r ∈ Finset.univ.filter (fun r : Fin (d + 2) ↦ ℓ.succ.castSucc ≤ r), a r).choose
              (a ℓ.succ.castSucc) =
          Nat.multinomial Finset.univ (a ∘ Fin.succ) := by
      calc ∏ ℓ : Fin d,
            (∑ r ∈ Finset.univ.filter (fun r : Fin (d + 2) ↦ ℓ.succ.castSucc ≤ r), a r).choose
              (a ℓ.succ.castSucc)
        _ = ∏ ℓ : Fin d,
              (∑ r ∈ Finset.univ.filter (fun r : Fin (d + 1) ↦ ℓ.castSucc ≤ r),
                (a ∘ Fin.succ) r).choose ((a ∘ Fin.succ) ℓ.castSucc) :=
            Finset.prod_congr rfl fun ℓ _ ↦ by
              rw [htail ℓ]
              simp only [Function.comp_apply, Fin.castSucc_succ]
        _ = Nat.multinomial Finset.univ (a ∘ Fin.succ) := ih (a ∘ Fin.succ)
    have huniv :
        (Finset.univ : Finset (Fin (d + 2))) =
          insert 0 ((Finset.univ : Finset (Fin (d + 1))).image Fin.succ) := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
      cases r using Fin.cases with
      | zero => exact Or.inl rfl
      | succ r' => exact Or.inr ⟨r', rfl⟩
    have h0_notMem : (0 : Fin (d + 2)) ∉ (Finset.univ : Finset (Fin (d + 1))).image Fin.succ := by
      simp
    rw [h0_sum, hprod_eq]
    conv_rhs => rw [huniv, Nat.multinomial_insert h0_notMem]
    rw [Finset.sum_image (Fin.succ_injective _).injOn, multinomial_image_succ]
    rfl

end Nat

end TensorExteriorAndMultinomial

section NonVacuityWitnesses

open scoped TensorProduct

namespace LinearMap

/-- Non-vacuity witness on `Fin 3 → ℚ`: two distinct non-axis lines `L₁`, `L₂` admit a generic
projection onto `Fin 1 → ℚ` injective on each line, as well as a projection `π₂` onto `Fin 2 → ℚ`
preserving disjointness and realizing a nonzero complementary-degree wedge pairing. -/
theorem exists_injOn_two_lines_fin_three :
    ∃ (L₁ L₂ : Submodule ℚ (Fin 3 → ℚ)),
      L₁ ≠ L₂ ∧ Module.finrank ℚ L₁ = 1 ∧ Module.finrank ℚ L₂ = 1 ∧ Disjoint L₁ L₂ ∧
      (∃ π₁ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 1 → ℚ),
        Set.InjOn π₁ (L₁ : Set (Fin 3 → ℚ)) ∧ Set.InjOn π₁ (L₂ : Set (Fin 3 → ℚ))) ∧
      (∃ (π₂ : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ))
         (vol : ⋀[ℚ]^(Module.finrank ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ) ≃ₗ[ℚ] ℚ)
         (b₁ : Module.Basis (Fin 1) ℚ ↥(L₁.map π₂))
         (b₂ : Module.Basis (Fin 1) ℚ ↥(L₂.map π₂)),
        Disjoint (L₁.map π₂) (L₂.map π₂) ∧
        exteriorPower.wedgePairing vol (by rw [Module.finrank_fin_fun])
          (exteriorPower.ιMulti ℚ 1 fun i ↦ (b₁ i : Fin 2 → ℚ))
          (exteriorPower.ιMulti ℚ 1 fun j ↦ (b₂ j : Fin 2 → ℚ)) ≠ 0) := by
  let v₁ : Fin 3 → ℚ := Pi.single 0 1 + Pi.single 2 1
  let v₂ : Fin 3 → ℚ := Pi.single 1 1 + Pi.single 2 1
  let L₁ : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ {v₁}
  let L₂ : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ {v₂}
  have hv₁0 : v₁ ≠ 0 := fun h ↦ by simpa [v₁] using congrFun h 0
  have hv₂0 : v₂ ≠ 0 := fun h ↦ by simpa [v₂] using congrFun h 1
  have hfin₁ : Module.finrank ℚ L₁ = 1 := finrank_span_singleton hv₁0
  have hfin₂ : Module.finrank ℚ L₂ = 1 := finrank_span_singleton hv₂0
  have hdisj : Disjoint L₁ L₂ := by
    rw [Submodule.disjoint_span_singleton]
    intro hv12
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv12
    have hc1 := congrFun hc 1
    simp only [v₁, v₂, Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul] at hc1
    norm_num at hc1
  have hne : L₁ ≠ L₂ := fun h ↦ by
    have hv₁_mem : v₁ ∈ L₂ := h ▸ Submodule.subset_span (Set.mem_singleton v₁)
    have hbot : v₁ ∈ L₁ ⊓ L₂ := ⟨Submodule.subset_span (Set.mem_singleton v₁), hv₁_mem⟩
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hbot
    exact hv₁0 hbot
  obtain ⟨π₁, hπ₁⟩ := exists_injOn_subspaces_of_finrank_eq (s := 1) ({false, true} : Finset Bool)
    (fun b ↦ if b then L₂ else L₁) (fun b _ ↦ by cases b <;> simp [hfin₁, hfin₂])
  have hP_le : Module.finrank ℚ ↥(L₁ ⊔ L₂) ≤ 2 := by
    calc Module.finrank ℚ ↥(L₁ ⊔ L₂) ≤ Module.finrank ℚ L₁ + Module.finrank ℚ L₂ :=
        Submodule.finrank_add_le_finrank_add_finrank L₁ L₂
      _ = 2 := by rw [hfin₁, hfin₂]
  obtain ⟨π₂, hπ₂⟩ := exists_injOn_subspaces_of_finrank_le ({()} : Finset Unit)
    (fun _ ↦ L₁ ⊔ L₂) (fun _ _ ↦ hP_le)
  have hπ₂_inj : Set.InjOn π₂ ((L₁ ⊔ L₂ : Submodule ℚ (Fin 3 → ℚ)) : Set (Fin 3 → ℚ)) :=
    hπ₂ () (Finset.mem_singleton_self ())
  have hmap_disj : Disjoint (L₁.map π₂) (L₂.map π₂) := by
    rw [disjoint_iff, eq_bot_iff]
    rintro w ⟨⟨x, hx, hxw⟩, ⟨y, hy, hyw⟩⟩
    have hxy : x = y := hπ₂_inj (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)
      (hxw.trans hyw.symm)
    have hx_bot : x ∈ L₁ ⊓ L₂ := ⟨hx, hxy ▸ hy⟩
    rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hx_bot
    rw [← hxw, hx_bot, map_zero, Submodule.mem_bot]
  have hmap_fin₁ : Module.finrank ℚ ↥(L₁.map π₂) = 1 := by
    let f₁ : L₁ →ₗ[ℚ] (Fin 2 → ℚ) := π₂.domRestrict L₁
    have hf₁_inj : Function.Injective f₁ := by
      intro x y hxy
      exact Subtype.ext (hπ₂_inj (Submodule.mem_sup_left x.property)
        (Submodule.mem_sup_left y.property) hxy)
    have hrange : LinearMap.range f₁ = L₁.map π₂ := LinearMap.range_domRestrict L₁ π₂
    rw [← hrange, LinearMap.finrank_range_of_inj hf₁_inj, hfin₁]
  have hmap_fin₂ : Module.finrank ℚ ↥(L₂.map π₂) = 1 := by
    let f₂ : L₂ →ₗ[ℚ] (Fin 2 → ℚ) := π₂.domRestrict L₂
    have hf₂_inj : Function.Injective f₂ := by
      intro x y hxy
      exact Subtype.ext (hπ₂_inj (Submodule.mem_sup_right x.property)
        (Submodule.mem_sup_right y.property) hxy)
    have hrange : LinearMap.range f₂ = L₂.map π₂ := LinearMap.range_domRestrict L₂ π₂
    rw [← hrange, LinearMap.finrank_range_of_inj hf₂_inj, hfin₂]
  have hvol_dim :
      Module.finrank ℚ (⋀[ℚ]^(Module.finrank ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ)) =
        Module.finrank ℚ ℚ := by
    rw [exteriorPower.finrank_eq, Module.finrank_fin_fun, Module.finrank_self, Nat.choose_self]
  let vol : ⋀[ℚ]^(Module.finrank ℚ (Fin 2 → ℚ)) (Fin 2 → ℚ) ≃ₗ[ℚ] ℚ :=
    LinearEquiv.ofFinrankEq _ _ hvol_dim
  let b₁ : Module.Basis (Fin 1) ℚ ↥(L₁.map π₂) := Module.finBasisOfFinrankEq ℚ _ hmap_fin₁
  let b₂ : Module.Basis (Fin 1) ℚ ↥(L₂.map π₂) := Module.finBasisOfFinrankEq ℚ _ hmap_fin₂
  refine ⟨L₁, L₂, hne, hfin₁, hfin₂, hdisj,
    ⟨π₁, hπ₁ false (by simp), hπ₁ true (by simp)⟩,
    ⟨π₂, vol, b₁, b₂, hmap_disj, ?_⟩⟩
  exact (exteriorPower.wedgePairing_ιMulti_ne_zero_iff vol
    (by rw [Module.finrank_fin_fun]) b₁ b₂).2 hmap_disj

end LinearMap

namespace PiTensorProduct

/-- Non-vacuity witness connecting `LinearIndependent.of_lowerTriangular_pairing`,
`PiTensorProduct.finrank_exteriorPower`, and `Nat.prod_choose_tail_eq_multinomial` on
`Fin 3 → ℚ`. -/
theorem exists_lowerTriangular_finrank_multinomial_fin_three :
    ∃ (W : Fin 2 → Submodule ℚ (Fin 3 → ℚ))
      (a : Fin 3 → ℕ)
      (x : Fin 3 → ⨂[ℚ] k : Fin 2, ⋀[ℚ]^(a k.castSucc) (W k)),
      LinearIndependent ℚ x ∧
      Module.finrank ℚ (⨂[ℚ] k : Fin 2, ⋀[ℚ]^(a k.castSucc) (W k)) =
        Nat.multinomial Finset.univ a := by
  let W : Fin 2 → Submodule ℚ (Fin 3 → ℚ) := fun k ↦
    match k with
    | 0 => ⊤
    | 1 => Submodule.span ℚ {Pi.single 1 (1 : ℚ), Pi.single 2 (1 : ℚ)}
  let a : Fin 3 → ℕ := fun _ ↦ 1
  have hW0 : Module.finrank ℚ (W 0) = 3 := by
    simp [W, finrank_top]
  have hW1 : Module.finrank ℚ (W 1) = 2 := by
    have hli : LinearIndependent ℚ (fun j : Fin 2 ↦ (Pi.single j.succ (1 : ℚ) : Fin 3 → ℚ)) := by
      refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
      have hcoord := congrFun hg j.succ
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Fin.sum_univ_two, Pi.zero_apply] at hcoord
      fin_cases j <;> simpa using hcoord
    have hrange : Set.range (fun j : Fin 2 ↦ (Pi.single j.succ (1 : ℚ) : Fin 3 → ℚ)) =
        {Pi.single 1 (1 : ℚ), Pi.single 2 (1 : ℚ)} := by
      ext v
      simp [Fin.exists_fin_two, eq_comm]
    rw [show W 1 = Submodule.span ℚ
        (Set.range (fun j : Fin 2 ↦ (Pi.single j.succ (1 : ℚ) : Fin 3 → ℚ))) by
      simp [W, hrange], finrank_span_eq_card hli, Fintype.card_fin]
  have hfin_eq :
      Module.finrank ℚ (⨂[ℚ] k : Fin 2, ⋀[ℚ]^(a k.castSucc) (W k)) =
        Nat.multinomial Finset.univ a := by
    rw [PiTensorProduct.finrank_exteriorPower, Fin.prod_univ_two, hW0, hW1]
    have hmult := Nat.prod_choose_tail_eq_multinomial a
    rw [Fin.prod_univ_two] at hmult
    have hf0 :
        ∑ r ∈ Finset.univ.filter (fun r : Fin 3 ↦ (0 : Fin 2).castSucc ≤ r), a r = 3 := by
      decide
    have hf1 :
        ∑ r ∈ Finset.univ.filter (fun r : Fin 3 ↦ (1 : Fin 2).castSucc ≤ r), a r = 2 := by
      decide
    rw [hf0, hf1] at hmult
    simpa [a] using hmult
  let u : Fin 3 → W 0 := fun i ↦
    ⟨fun j ↦ if j ≤ i then 1 else 0, Submodule.mem_top⟩
  let w : W 1 := ⟨Pi.single 1 1, Submodule.subset_span (Set.mem_insert _ _)⟩
  let x : Fin 3 → ⨂[ℚ] k : Fin 2, ⋀[ℚ]^(a k.castSucc) (W k) := fun i ↦
    PiTensorProduct.tprod ℚ fun k ↦
      match k with
      | 0 => exteriorPower.ιMulti ℚ 1 (fun _ ↦ u i)
      | 1 => exteriorPower.ιMulti ℚ 1 (fun _ ↦ w)
  let eval0 : Fin 3 → Module.Dual ℚ (⋀[ℚ]^1 (W 0)) := fun j ↦
    (LinearMap.proj j).comp ((W 0).subtype.comp (exteriorPower.oneEquiv ℚ (W 0)).toLinearMap)
  let eval1 : Module.Dual ℚ (⋀[ℚ]^1 (W 1)) :=
    (LinearMap.proj 1).comp ((W 1).subtype.comp (exteriorPower.oneEquiv ℚ (W 1)).toLinearMap)
  let y : Fin 3 → Module.Dual ℚ (⨂[ℚ] k : Fin 2, ⋀[ℚ]^(a k.castSucc) (W k)) := fun j ↦
    PiTensorProduct.dualDistrib (PiTensorProduct.tprod ℚ fun k ↦
      match k with
      | 0 => eval0 j
      | 1 => eval1)
  let Φ : (⨂[ℚ] k : Fin 2, ⋀[ℚ]^(a k.castSucc) (W k)) →ₗ[ℚ]
      Module.Dual ℚ (⨂[ℚ] k : Fin 2, ⋀[ℚ]^(a k.castSucc) (W k)) →ₗ[ℚ] ℚ :=
    Module.Dual.eval ℚ _
  have hpair : ∀ i j : Fin 3, Φ (x i) (y j) = if j ≤ i then 1 else 0 := by
    intro i j
    simp only [Φ, Module.Dual.eval_apply, y, x, PiTensorProduct.dualDistrib_apply,
      Fin.prod_univ_two, eval0, eval1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Submodule.coe_subtype, LinearMap.proj_apply]
    rw [exteriorPower.oneEquiv_ιMulti, exteriorPower.oneEquiv_ιMulti]
    simp [u, w]
  have hli_x : LinearIndependent ℚ x :=
    LinearIndependent.of_lowerTriangular_pairing Φ
      (fun i ↦ by rw [hpair i i]; simp)
      (fun i j hij ↦ by rw [hpair i j, ite_eq_right (not_le_of_gt hij)])
  exact ⟨W, a, x, hli_x, hfin_eq⟩

end PiTensorProduct

end NonVacuityWitnesses
