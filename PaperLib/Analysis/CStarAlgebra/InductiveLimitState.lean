module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Hom
public import TauCeti.Analysis.CStarAlgebra.State.Space

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# States and Endomorphisms on Inductive Limits of C*-Algebras

Extension of compatible sequences of states and unital $*$-homomorphisms to sequential inductive
limits of unital C*-algebras:

1. **Uniqueness on dense directed unions** (`CStarAlgebra.state_eq_of_inductiveLimit_eq`): two
   continuous linear functionals `ψ₁ ψ₂ : WeakDual ℂ A_inf` (in particular, states) on a unital
   C*-algebra `A_inf` that agree on the images of a family of unital $*$-homomorphisms
   `j : ∀ n, A n →⋆ₐ[ℂ] A_inf` with dense union of ranges are equal.
2. **State extension** (`CStarAlgebra.existsUnique_state_of_compatible`): given a sequence of
   unital C*-algebras `A n`, unital $*$-homomorphisms `f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)`, and an
   inductive limit `(A_inf, j)` with injective `j n`, compatibility `(j (n + 1)).comp (f n) = j n`,
   and dense union `⋃ n, Set.range (j n)`, any compatible sequence of states
   `φ : ∀ n, WeakDual ℂ (A n)` (`φ (n + 1) (f n a) = φ n a`) extends uniquely to a state
   `ψ ∈ TauCeti.stateSpace A_inf` satisfying `∀ n a, ψ (j n a) = φ n a`.
3. **Homomorphism and endomorphism extension**
   (`CStarAlgebra.existsUnique_starAlgHom_of_compatible`,
   `CStarAlgebra.starAlgHom_injective_of_compatible`,
   `CStarAlgebra.existsUnique_inductiveLimitEndo`): any compatible cocone of unital
   $*$-homomorphisms `ψ : ∀ n, A n →⋆ₐ[ℂ] B` extends uniquely to `A_inf →⋆ₐ[ℂ] B` (isometrically
   when each `ψ n` is injective), and any compatible sequence `α : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)`
   extends uniquely to a unital $*$-shift endomorphism `α_inf : A_inf →⋆ₐ[ℂ] A_inf` satisfying
   `α_inf (j n a) = j (n + 1) (α n a)`.

## Main declarations

- `CStarAlgebra.state_eq_of_inductiveLimit_eq`
- `CStarAlgebra.existsUnique_state_of_compatible`
- `CStarAlgebra.existsUnique_starAlgHom_of_compatible`
- `CStarAlgebra.starAlgHom_injective_of_compatible`
- `CStarAlgebra.existsUnique_inductiveLimitEndo`

## References

- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*,
  2nd ed., Springer, 1987, §2.6.1.
- R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*,
  Vol. II, Academic Press, 1986, §11.4.
* Abdessatar Souissi, Amenallah Andolsi, *AKLT State is Indeed the Observation Process of a
  causal Hidden quantum Markov Model*, arXiv:2605.24431 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace CStarAlgebra

section Helpers

private def chainHom {A : ℕ → Type*} [∀ n, CStarAlgebra (A n)]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) (m : ℕ) : ∀ (n : ℕ), m ≤ n → A m →⋆ₐ[ℂ] A n
  | 0, h => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    exact StarAlgHom.id ℂ (A 0)
  | n + 1, h =>
    if hmn : m = n + 1 then
      hmn ▸ StarAlgHom.id ℂ (A m)
    else
      (f n).comp (chainHom f m n (Nat.le_of_lt_succ (lt_of_le_of_ne h hmn)))

private theorem chainHom_self {A : ℕ → Type*} [∀ n, CStarAlgebra (A n)]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) (m : ℕ) :
    chainHom f m m le_rfl = StarAlgHom.id ℂ (A m) := by
  cases m with
  | zero => rfl
  | succ n => simp [chainHom]

private theorem chainHom_succ_right {A : ℕ → Type*} [∀ n, CStarAlgebra (A n)]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) {m n : ℕ} (h : m ≤ n) :
    chainHom f m (n + 1) (Nat.le_succ_of_le h) = (f n).comp (chainHom f m n h) := by
  have hne : m ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp [chainHom, hne]

private theorem cocone_comp_chainHom {A : ℕ → Type*} [∀ n, CStarAlgebra (A n)]
    {A_inf : Type*} [CStarAlgebra A_inf]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (j : ∀ n, A n →⋆ₐ[ℂ] A_inf) (hj : ∀ n, (j (n + 1)).comp (f n) = j n)
    {m n : ℕ} (h : m ≤ n) :
    (j n).comp (chainHom f m n h) = j m := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [chainHom_self]
    ext a
    simp
  | succ k hk ih =>
    rw [chainHom_succ_right f hk, ← StarAlgHom.comp_assoc, hj k, ih]

private theorem cocone_chainHom_apply {A : ℕ → Type*} [∀ n, CStarAlgebra (A n)]
    {A_inf : Type*} [CStarAlgebra A_inf]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (j : ∀ n, A n →⋆ₐ[ℂ] A_inf) (hj : ∀ n, (j (n + 1)).comp (f n) = j n)
    {m n : ℕ} (h : m ≤ n) (a : A m) :
    j n (chainHom f m n h a) = j m a :=
  DFunLike.congr_fun (cocone_comp_chainHom f j hj h) a

private theorem compatible_state_chainHom {A : ℕ → Type*} [∀ n, CStarAlgebra (A n)]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (φ : ∀ n, WeakDual ℂ (A n))
    (hφ_compat : ∀ n (a : A n), φ (n + 1) (f n a) = φ n a)
    {m n : ℕ} (h : m ≤ n) (a : A m) :
    φ n (chainHom f m n h a) = φ m a := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [chainHom_self]
    simp
  | succ k hk ih =>
    rw [chainHom_succ_right f hk, StarAlgHom.comp_apply, hφ_compat k, ih]

private def unionSubmodule {A : ℕ → Type*} [∀ n, CStarAlgebra (A n)]
    {A_inf : Type*} [CStarAlgebra A_inf]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (j : ∀ n, A n →⋆ₐ[ℂ] A_inf) (hj : ∀ n, (j (n + 1)).comp (f n) = j n) :
    Submodule ℂ A_inf where
  carrier := ⋃ n, Set.range (j n)
  zero_mem' := Set.mem_iUnion.2 ⟨0, ⟨0, map_zero (j 0)⟩⟩
  add_mem' := by
    intro x y hx hy
    rcases Set.mem_iUnion.1 hx with ⟨n, a, rfl⟩
    rcases Set.mem_iUnion.1 hy with ⟨m, b, rfl⟩
    refine Set.mem_iUnion.2 ⟨max n m,
      chainHom f n (max n m) (le_max_left n m) a +
      chainHom f m (max n m) (le_max_right n m) b, ?_⟩
    rw [map_add, cocone_chainHom_apply f j hj (le_max_left n m) a,
      cocone_chainHom_apply f j hj (le_max_right n m) b]
  smul_mem' := by
    intro c x hx
    rcases Set.mem_iUnion.1 hx with ⟨n, a, rfl⟩
    exact Set.mem_iUnion.2 ⟨n, c • a, map_smul (j n) c a⟩

private theorem norm_one_le_of_cstar {C : Type*} [CStarAlgebra C] : ‖(1 : C)‖ ≤ 1 := by
  by_cases h : Nontrivial C
  · simp
  · have hsub : Subsingleton C := not_nontrivial_iff_subsingleton.mp h
    rw [Subsingleton.elim (1 : C) 0, norm_zero]
    exact zero_le_one

private theorem starAlgHom_norm_apply_le {B C : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    (g : B →⋆ₐ[ℂ] C) (b : B) : ‖g b‖ ≤ ‖b‖ := by
  have h1 : 0 ≤ star b * b := star_mul_self_nonneg b
  have h2 : star b * b ≤ algebraMap ℝ B (‖b‖ ^ 2) := star_mul_le_algebraMap_norm_sq b
  have hg1 : 0 ≤ g (star b * b) := map_nonneg (PositiveLinearMap.ofClass g) h1
  have hg2 : g (star b * b) ≤ algebraMap ℝ C (‖b‖ ^ 2) := by
    have hmap : PositiveLinearMap.ofClass g (star b * b) ≤
        PositiveLinearMap.ofClass g (algebraMap ℝ B (‖b‖ ^ 2)) :=
      OrderHomClass.mono (PositiveLinearMap.ofClass g) h2
    change g (star b * b) ≤ g (algebraMap ℝ B (‖b‖ ^ 2)) at hmap
    have halg : g (algebraMap ℝ B (‖b‖ ^ 2)) = algebraMap ℝ C (‖b‖ ^ 2) :=
      (g.restrictScalars ℝ).commutes (‖b‖ ^ 2)
    rwa [halg] at hmap
  have hnorm_sq : ‖g b‖ ^ 2 ≤ ‖b‖ ^ 2 := by
    calc ‖g b‖ ^ 2 = ‖g b‖ * ‖g b‖ := sq _
      _ = ‖star (g b) * g b‖ := (CStarRing.norm_star_mul_self).symm
      _ = ‖g (star b * b)‖ := by rw [map_mul, map_star]
      _ ≤ ‖algebraMap ℝ C (‖b‖ ^ 2)‖ := CStarAlgebra.norm_le_norm_of_le_of_nonneg hg2 hg1
      _ = ‖b‖ ^ 2 * ‖(1 : C)‖ := by
        rw [Algebra.algebraMap_eq_smul_one, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ ‖b‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left norm_one_le_of_cstar (sq_nonneg _)
      _ = ‖b‖ ^ 2 := mul_one _
  nlinarith [norm_nonneg (g b), norm_nonneg b]

end Helpers

section InductiveLimit

variable {A : ℕ → Type*} [∀ n, CStarAlgebra (A n)]
  {A_inf : Type*} [CStarAlgebra A_inf]

/-- **Uniqueness of states on a C*-inductive limit.** Two continuous linear functionals
`ψ₁ ψ₂ : WeakDual ℂ A_inf` (in particular, two states) on a unital C*-algebra `A_inf` that agree
on the union of ranges of unital $*$-homomorphisms `j : ∀ n, A n →⋆ₐ[ℂ] A_inf` with dense union
of ranges are equal. -/
theorem state_eq_of_inductiveLimit_eq
    (j : ∀ n, A n →⋆ₐ[ℂ] A_inf)
    (hdense : Dense (⋃ n, Set.range (j n)))
    {ψ₁ ψ₂ : WeakDual ℂ A_inf}
    (heq : ∀ n (a : A n), ψ₁ (j n a) = ψ₂ (j n a)) :
    ψ₁ = ψ₂ := by
  refine DFunLike.ext ψ₁ ψ₂ fun x ↦ ?_
  have h1 : Continuous (fun y : A_inf ↦ ψ₁ y) := (WeakDual.toStrongDual ψ₁).continuous
  have h2 : Continuous (fun y : A_inf ↦ ψ₂ y) := (WeakDual.toStrongDual ψ₂).continuous
  refine hdense.denseRange_subtypeVal.induction ?_ (isClosed_eq h1 h2) x
  rintro _ ⟨⟨_, hx⟩, rfl⟩
  rcases Set.mem_iUnion.1 hx with ⟨n, a, rfl⟩
  exact heq n a

/-- **Existence and uniqueness of state extension on a C*-inductive limit.** Given a sequence of
unital C*-algebras `A n`, unital $*$-homomorphisms `f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)`, and an
inductive limit `(A_inf, j)` with injective `j n`, compatibility `(j (n + 1)).comp (f n) = j n`,
and dense union `⋃ n, Set.range (j n)`, any compatible family of states
`φ : ∀ n, WeakDual ℂ (A n)` extends uniquely to a state `ψ ∈ TauCeti.stateSpace A_inf` such that
`ψ (j n a) = φ n a` for all `n` and `a`. -/
theorem existsUnique_state_of_compatible
    [PartialOrder A_inf] [StarOrderedRing A_inf]
    [∀ n, PartialOrder (A n)] [∀ n, StarOrderedRing (A n)]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (j : ∀ n, A n →⋆ₐ[ℂ] A_inf)
    (hj_inj : ∀ n, Function.Injective (j n))
    (hj_compat : ∀ n, (j (n + 1)).comp (f n) = j n)
    (hdense : Dense (⋃ n, Set.range (j n)))
    (φ : ∀ n, WeakDual ℂ (A n))
    (hφ_state : ∀ n, φ n ∈ TauCeti.stateSpace (A n))
    (hφ_compat : ∀ n (a : A n), φ (n + 1) (f n a) = φ n a) :
    ∃! ψ : WeakDual ℂ A_inf,
      ψ ∈ TauCeti.stateSpace A_inf ∧ ∀ n (a : A n), ψ (j n a) = φ n a := by
  have hwell : ∀ {n m : ℕ} {a : A n} {b : A m}, j n a = j m b → φ n a = φ m b := by
    intro n m a b hab
    let r := max n m
    have hnr : n ≤ r := le_max_left n m
    have hmr : m ≤ r := le_max_right n m
    have hjr : j r (chainHom f n r hnr a) = j r (chainHom f m r hmr b) := by
      rw [cocone_chainHom_apply f j hj_compat hnr a,
        cocone_chainHom_apply f j hj_compat hmr b, hab]
    have hchain := hj_inj r hjr
    rw [← compatible_state_chainHom f φ hφ_compat hnr a,
      ← compatible_state_chainHom f φ hφ_compat hmr b, hchain]
  let U : Submodule ℂ A_inf := unionSubmodule f j hj_compat
  have hU_dense : Dense (U : Set A_inf) := hdense
  have hex_val : ∀ x : U, ∃ (n : ℕ) (a : A n), j n a = x.val := fun x ↦ Set.mem_iUnion.1 x.property
  let gFun : U → ℂ := fun x ↦
    let h := hex_val x
    φ h.choose h.choose_spec.choose
  have hgFun_apply : ∀ (n : ℕ) (a : A n) (hx : j n a ∈ U), gFun ⟨j n a, hx⟩ = φ n a := by
    intro n a hx
    dsimp only [gFun]
    exact hwell (hex_val ⟨j n a, hx⟩).choose_spec.choose_spec
  let gLin : U →ₗ[ℂ] ℂ :=
    { toFun := gFun
      map_add' := by
        rintro ⟨_, hx⟩ ⟨_, hy⟩
        rcases Set.mem_iUnion.1 hx with ⟨n, a, rfl⟩
        rcases Set.mem_iUnion.1 hy with ⟨m, b, rfl⟩
        let r := max n m
        have hnr : n ≤ r := le_max_left n m
        have hmr : m ≤ r := le_max_right n m
        let a' := chainHom f n r hnr a
        let b' := chainHom f m r hmr b
        have ha' : j r a' = j n a := cocone_chainHom_apply f j hj_compat hnr a
        have hb' : j r b' = j m b := cocone_chainHom_apply f j hj_compat hmr b
        have hmem_sum : j r (a' + b') ∈ U := Set.mem_iUnion.2 ⟨r, a' + b', rfl⟩
        have hsum : (⟨j n a, hx⟩ + ⟨j m b, hy⟩ : U) = ⟨j r (a' + b'), hmem_sum⟩ := by
          ext
          simp [ha', hb', map_add]
        rw [hsum, hgFun_apply, hgFun_apply n a hx, hgFun_apply m b hy, map_add,
          compatible_state_chainHom f φ hφ_compat hnr a,
          compatible_state_chainHom f φ hφ_compat hmr b]
      map_smul' := by
        rintro c ⟨_, hx⟩
        rcases Set.mem_iUnion.1 hx with ⟨n, a, rfl⟩
        have hmem_smul : j n (c • a) ∈ U := Set.mem_iUnion.2 ⟨n, c • a, rfl⟩
        have hsmul : c • (⟨j n a, hx⟩ : U) = ⟨j n (c • a), hmem_smul⟩ := by
          ext
          simp [map_smul]
        rw [hsmul, hgFun_apply, hgFun_apply n a hx, RingHom.id_apply, map_smul] }
  have hnorm_bound : ∀ x : U, ‖gLin x‖ ≤ 1 * ‖U.subtype x‖ := by
    intro x
    rcases Set.mem_iUnion.1 x.property with ⟨n, a, ha⟩
    have hx_mem : j n a ∈ U := Set.mem_iUnion.2 ⟨n, a, rfl⟩
    have hx : x = ⟨j n a, hx_mem⟩ := Subtype.ext ha.symm
    rw [hx, one_mul]
    change ‖gFun ⟨j n a, hx_mem⟩‖ ≤ ‖j n a‖
    rw [hgFun_apply, NonUnitalStarAlgHom.norm_map (j n) (hj_inj n)]
    exact TauCeti.norm_apply_le_of_mem_stateSpace (hφ_state n) a
  let ψStrong : StrongDual ℂ A_inf := gLin.extendOfNorm U.subtype
  have hψStrong_apply : ∀ (n : ℕ) (a : A n), ψStrong (j n a) = φ n a := by
    intro n a
    have hx : j n a ∈ U := Set.mem_iUnion.2 ⟨n, a, rfl⟩
    change gLin.extendOfNorm U.subtype (U.subtype ⟨j n a, hx⟩) = φ n a
    rw [LinearMap.extendOfNorm_eq hU_dense.denseRange_subtypeVal ⟨1, hnorm_bound⟩]
    exact hgFun_apply n a hx
  let ψ : WeakDual ℂ A_inf := StrongDual.toWeakDual ψStrong
  have hψ_one : ψ 1 = 1 := by
    change ψStrong 1 = 1
    rw [← map_one (j 0), hψStrong_apply 0 1]
    exact TauCeti.map_one_of_mem_stateSpace (hφ_state 0)
  have hψ_norm_le : ‖ψStrong‖ ≤ 1 :=
    LinearMap.opNorm_extendOfNorm_le hU_dense.denseRange_subtypeVal zero_le_one hnorm_bound
  have hψ_norm : ‖WeakDual.toStrongDual ψ‖ = 1 := by
    have h1 : (1 : ℝ) ≤ ‖ψStrong‖ * ‖(1 : A_inf)‖ := by
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖ψStrong 1‖ := by rw [show ψStrong 1 = 1 from hψ_one]
        _ ≤ ‖ψStrong‖ * ‖(1 : A_inf)‖ := ψStrong.le_opNorm 1
    have hnorm1 : ‖(1 : A_inf)‖ ≤ 1 := norm_one_le_of_cstar
    have hge : 1 ≤ ‖ψStrong‖ := by nlinarith [norm_nonneg ψStrong]
    change ‖ψStrong‖ = 1
    exact le_antisymm hψ_norm_le hge
  refine ⟨ψ, ⟨TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.2 ⟨hψ_norm, hψ_one⟩,
    hψStrong_apply⟩, fun ψ' ⟨_, hψ'⟩ ↦ ?_⟩
  exact state_eq_of_inductiveLimit_eq j hdense fun n a ↦ (hψ' n a).trans (hψStrong_apply n a).symm

/-- **Universal property of sequential C*-inductive limits.** Given a sequence of unital
C*-algebras `A n`, unital $*$-homomorphisms `f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)`, and an inductive
limit `(A_inf, j)` with injective `j n`, compatibility `(j (n + 1)).comp (f n) = j n`, and dense
union `⋃ n, Set.range (j n)`, any compatible cocone of unital $*$-homomorphisms
`ψ : ∀ n, A n →⋆ₐ[ℂ] B` into a unital C*-algebra `B` satisfying `(ψ (n + 1)).comp (f n) = ψ n`
extends uniquely to a unital $*$-homomorphism `ψ_inf : A_inf →⋆ₐ[ℂ] B` such that
`ψ_inf (j n a) = ψ n a` for all `n` and `a`. -/
theorem existsUnique_starAlgHom_of_compatible
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [PartialOrder A_inf] [StarOrderedRing A_inf]
    [∀ n, PartialOrder (A n)] [∀ n, StarOrderedRing (A n)]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (j : ∀ n, A n →⋆ₐ[ℂ] A_inf)
    (hj_inj : ∀ n, Function.Injective (j n))
    (hj_compat : ∀ n, (j (n + 1)).comp (f n) = j n)
    (hdense : Dense (⋃ n, Set.range (j n)))
    (ψ : ∀ n, A n →⋆ₐ[ℂ] B)
    (hψ_compat : ∀ n, (ψ (n + 1)).comp (f n) = ψ n) :
    ∃! ψ_inf : A_inf →⋆ₐ[ℂ] B,
      ∀ n (a : A n), ψ_inf (j n a) = ψ n a := by
  have hwell : ∀ {n m : ℕ} {a : A n} {b : A m}, j n a = j m b → ψ n a = ψ m b := by
    intro n m a b hab
    let r := max n m
    have hnr : n ≤ r := le_max_left n m
    have hmr : m ≤ r := le_max_right n m
    have hjr : j r (chainHom f n r hnr a) = j r (chainHom f m r hmr b) := by
      rw [cocone_chainHom_apply f j hj_compat hnr a,
        cocone_chainHom_apply f j hj_compat hmr b, hab]
    have hchain := hj_inj r hjr
    rw [← cocone_chainHom_apply f ψ hψ_compat hnr a,
      ← cocone_chainHom_apply f ψ hψ_compat hmr b, hchain]
  let U : Submodule ℂ A_inf := unionSubmodule f j hj_compat
  have hU_dense : Dense (U : Set A_inf) := hdense
  have hex_val : ∀ x : U, ∃ (n : ℕ) (a : A n), j n a = x.val := fun x ↦ Set.mem_iUnion.1 x.property
  let gFun : U → B := fun x ↦
    let h := hex_val x
    ψ h.choose h.choose_spec.choose
  have hgFun_apply : ∀ (n : ℕ) (a : A n) (hx : j n a ∈ U), gFun ⟨j n a, hx⟩ = ψ n a := by
    intro n a hx
    dsimp only [gFun]
    exact hwell (hex_val ⟨j n a, hx⟩).choose_spec.choose_spec
  let gLin : U →ₗ[ℂ] B :=
    { toFun := gFun
      map_add' := by
        rintro ⟨_, hx⟩ ⟨_, hy⟩
        rcases Set.mem_iUnion.1 hx with ⟨n, a, rfl⟩
        rcases Set.mem_iUnion.1 hy with ⟨m, b, rfl⟩
        let r := max n m
        have hnr : n ≤ r := le_max_left n m
        have hmr : m ≤ r := le_max_right n m
        let a' := chainHom f n r hnr a
        let b' := chainHom f m r hmr b
        have ha' : j r a' = j n a := cocone_chainHom_apply f j hj_compat hnr a
        have hb' : j r b' = j m b := cocone_chainHom_apply f j hj_compat hmr b
        have hmem_sum : j r (a' + b') ∈ U := Set.mem_iUnion.2 ⟨r, a' + b', rfl⟩
        have hsum : (⟨j n a, hx⟩ + ⟨j m b, hy⟩ : U) = ⟨j r (a' + b'), hmem_sum⟩ := by
          ext
          simp [ha', hb', map_add]
        rw [hsum, hgFun_apply, hgFun_apply n a hx, hgFun_apply m b hy, map_add,
          cocone_chainHom_apply f ψ hψ_compat hnr a,
          cocone_chainHom_apply f ψ hψ_compat hmr b]
      map_smul' := by
        rintro c ⟨_, hx⟩
        rcases Set.mem_iUnion.1 hx with ⟨n, a, rfl⟩
        have hmem_smul : j n (c • a) ∈ U := Set.mem_iUnion.2 ⟨n, c • a, rfl⟩
        have hsmul : c • (⟨j n a, hx⟩ : U) = ⟨j n (c • a), hmem_smul⟩ := by
          ext
          simp [map_smul]
        rw [hsmul, hgFun_apply, hgFun_apply n a hx, RingHom.id_apply, map_smul] }
  have hnorm_bound : ∀ x : U, ‖gLin x‖ ≤ 1 * ‖U.subtype x‖ := by
    intro x
    rcases Set.mem_iUnion.1 x.property with ⟨n, a, ha⟩
    have hx_mem : j n a ∈ U := Set.mem_iUnion.2 ⟨n, a, rfl⟩
    have hx : x = ⟨j n a, hx_mem⟩ := Subtype.ext ha.symm
    rw [hx, one_mul]
    change ‖gFun ⟨j n a, hx_mem⟩‖ ≤ ‖j n a‖
    rw [hgFun_apply, NonUnitalStarAlgHom.norm_map (j n) (hj_inj n)]
    exact starAlgHom_norm_apply_le (ψ n) a
  let ψCLM : A_inf →L[ℂ] B := gLin.extendOfNorm U.subtype
  have hψCLM_apply : ∀ (n : ℕ) (a : A n), ψCLM (j n a) = ψ n a := by
    intro n a
    have hx : j n a ∈ U := Set.mem_iUnion.2 ⟨n, a, rfl⟩
    change gLin.extendOfNorm U.subtype (U.subtype ⟨j n a, hx⟩) = ψ n a
    rw [LinearMap.extendOfNorm_eq hU_dense.denseRange_subtypeVal ⟨1, hnorm_bound⟩]
    exact hgFun_apply n a hx
  have hmul : ∀ x y : A_inf, ψCLM (x * y) = ψCLM x * ψCLM y := by
    intro x
    have hy_step : ∀ (n : ℕ) (a : A n) (y : A_inf), ψCLM (j n a * y) = ψCLM (j n a) * ψCLM y := by
      intro n a y
      refine hdense.denseRange_subtypeVal.induction ?_
        (isClosed_eq (ψCLM.continuous.comp (continuous_const.mul continuous_id))
          (continuous_const.mul ψCLM.continuous)) y
      rintro _ ⟨⟨_, hx⟩, rfl⟩
      rcases Set.mem_iUnion.1 hx with ⟨m, b, rfl⟩
      dsimp only
      let r := max n m
      have hnr : n ≤ r := le_max_left n m
      have hmr : m ≤ r := le_max_right n m
      let a' := chainHom f n r hnr a
      let b' := chainHom f m r hmr b
      have ha' : j r a' = j n a := cocone_chainHom_apply f j hj_compat hnr a
      have hb' : j r b' = j m b := cocone_chainHom_apply f j hj_compat hmr b
      have h1 : ψ r a' = ψ n a := cocone_chainHom_apply f ψ hψ_compat hnr a
      have h2 : ψ r b' = ψ m b := cocone_chainHom_apply f ψ hψ_compat hmr b
      rw [← ha', ← hb', ← map_mul (j r), hψCLM_apply r (a' * b'), map_mul (ψ r),
        h1, h2, hψCLM_apply r a', hψCLM_apply r b', h1, h2]
    intro y
    refine hdense.denseRange_subtypeVal.induction ?_
      (isClosed_eq (ψCLM.continuous.comp (continuous_id.mul continuous_const))
        (ψCLM.continuous.mul continuous_const)) x
    rintro _ ⟨⟨_, hx⟩, rfl⟩
    rcases Set.mem_iUnion.1 hx with ⟨n, a, rfl⟩
    exact hy_step n a y
  have hstar : ∀ x : A_inf, ψCLM (star x) = star (ψCLM x) := by
    intro x
    refine hdense.denseRange_subtypeVal.induction ?_
      (isClosed_eq (ψCLM.continuous.comp continuous_star)
        (continuous_star.comp ψCLM.continuous)) x
    rintro _ ⟨⟨_, hx⟩, rfl⟩
    rcases Set.mem_iUnion.1 hx with ⟨n, a, rfl⟩
    dsimp only
    rw [← map_star (j n), hψCLM_apply n (star a), map_star (ψ n), hψCLM_apply n a]
  have hψCLM_one : ψCLM 1 = 1 :=
    calc ψCLM 1 = ψCLM (j 0 1) := congrArg ψCLM (map_one (j 0)).symm
      _ = ψ 0 1 := hψCLM_apply 0 1
      _ = 1 := map_one (ψ 0)
  let ψ_inf : A_inf →⋆ₐ[ℂ] B :=
    { toFun := ψCLM
      map_one' := hψCLM_one
      map_mul' := hmul
      map_zero' := map_zero ψCLM
      map_add' := map_add ψCLM
      commutes' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, hψCLM_one, Algebra.algebraMap_eq_smul_one]
      map_star' := hstar }
  refine ⟨ψ_inf, hψCLM_apply, fun β hβ ↦ ?_⟩
  ext x
  have hβ_cont : Continuous β :=
    (PositiveContinuousLinearMap.ofClass β : A_inf →L[ℂ] B).continuous
  refine hdense.denseRange_subtypeVal.induction ?_ (isClosed_eq hβ_cont ψCLM.continuous) x
  rintro _ ⟨⟨_, hx⟩, rfl⟩
  rcases Set.mem_iUnion.1 hx with ⟨n, a, rfl⟩
  exact (hβ n a).trans (hψCLM_apply n a).symm

/-- **Injectivity of induced C*-inductive limit homomorphisms.** If a unital $*$-homomorphism
`ψ_inf : A_inf →⋆ₐ[ℂ] B` restricts on a dense union of injective C*-subalgebras `j n : A n →⋆ₐ[ℂ]
A_inf` to injective unital $*$-homomorphisms `ψ n : A n →⋆ₐ[ℂ] B`, then `ψ_inf` is injective. -/
theorem starAlgHom_injective_of_compatible
    {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [PartialOrder A_inf] [StarOrderedRing A_inf]
    (j : ∀ n, A n →⋆ₐ[ℂ] A_inf)
    (hj_inj : ∀ n, Function.Injective (j n))
    (hdense : Dense (⋃ n, Set.range (j n)))
    (ψ : ∀ n, A n →⋆ₐ[ℂ] B)
    (hψ_inj : ∀ n, Function.Injective (ψ n))
    (ψ_inf : A_inf →⋆ₐ[ℂ] B)
    (hψ_inf : ∀ n (a : A n), ψ_inf (j n a) = ψ n a) :
    Function.Injective ψ_inf := by
  have hψ_cont : Continuous ψ_inf :=
    (PositiveContinuousLinearMap.ofClass ψ_inf : A_inf →L[ℂ] B).continuous
  have hisom : ∀ x : A_inf, ‖ψ_inf x‖ = ‖x‖ := by
    intro x
    refine hdense.denseRange_subtypeVal.induction ?_
      (isClosed_eq (continuous_norm.comp hψ_cont) continuous_norm) x
    rintro _ ⟨⟨_, hx⟩, rfl⟩
    rcases Set.mem_iUnion.1 hx with ⟨n, a, rfl⟩
    dsimp only
    rw [hψ_inf n a, NonUnitalStarAlgHom.norm_map (ψ n) (hψ_inj n),
      NonUnitalStarAlgHom.norm_map (j n) (hj_inj n)]
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h0 : ‖x‖ = 0 := by rw [← hisom x, hx, norm_zero]
  exact norm_eq_zero.mp h0

/-- **Extension of compatible shift endomorphisms on a C*-inductive limit.** Given a sequence of
unital C*-algebras `A n`, unital $*$-homomorphisms `f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)`, and an
inductive limit `(A_inf, j)` with injective `j n`, compatibility `(j (n + 1)).comp (f n) = j n`,
and dense union `⋃ n, Set.range (j n)`, any compatible family of unital $*$-homomorphisms
`α : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)` satisfying `(α (n + 1)).comp (f n) = (f (n + 1)).comp (α n)`
extends uniquely to a unital $*$-shift endomorphism `α_inf : A_inf →⋆ₐ[ℂ] A_inf` such that
`α_inf (j n a) = j (n + 1) (α n a)` for all `n` and `a`. -/
theorem existsUnique_inductiveLimitEndo
    [PartialOrder A_inf] [StarOrderedRing A_inf]
    [∀ n, PartialOrder (A n)] [∀ n, StarOrderedRing (A n)]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (j : ∀ n, A n →⋆ₐ[ℂ] A_inf)
    (hj_inj : ∀ n, Function.Injective (j n))
    (hj_compat : ∀ n, (j (n + 1)).comp (f n) = j n)
    (hdense : Dense (⋃ n, Set.range (j n)))
    (α : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))
    (hα_compat : ∀ n, (α (n + 1)).comp (f n) = (f (n + 1)).comp (α n)) :
    ∃! α_inf : A_inf →⋆ₐ[ℂ] A_inf,
      ∀ n (a : A n), α_inf (j n a) = j (n + 1) (α n a) := by
  refine existsUnique_starAlgHom_of_compatible f j hj_inj hj_compat hdense
    (fun n ↦ (j (n + 1)).comp (α n)) fun n ↦ ?_
  rw [StarAlgHom.comp_assoc, hα_compat n, ← StarAlgHom.comp_assoc, hj_compat (n + 1)]

end InductiveLimit

end CStarAlgebra
