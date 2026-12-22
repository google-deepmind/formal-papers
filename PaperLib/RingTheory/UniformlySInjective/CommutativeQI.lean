module

public import PaperLib.RingTheory.Semisimple.Homological
public import PaperLib.RingTheory.UniformlySInjective.PseudoInjective
public import PaperLib.RingTheory.Noncommutative.VRing

import PaperLib.RingTheory.SimpleModule.VonNeumann

/-!
# Semisimple Modules, Left `QI`-Rings, and Byrd's Theorem for Commutative Rings

Over an associative unital ring `R`, every semisimple left `R`-module is quasi-injective: any
`R`-linear homomorphism from a submodule `K ≤ M` to `M` extends to an endomorphism of `M` by
choosing a direct complement of `K`. Consequently, every left `QI`-ring (every quasi-injective left
module is injective) is a left `V`-ring, and every commutative left `QI`-ring is von Neumann
regular.

Combining von Neumann regularity with Byrd's (1972) orthogonal-idempotent obstruction—constructing a
semisimple (hence quasi-injective, hence injective) countable direct sum of simple quotients
`⨁ n : ℕ, R ⧸ 𝔪 n` separating an infinite sequence of nonzero pairwise orthogonal
idempotents—shows that a commutative ring is a left `QI`-ring if and only if it is semisimple.

## Main declarations

- `IsSemisimpleModule.isQuasiInjective`: every semisimple left `R`-module is quasi-injective.
- `Ring.IsQIRing.isLeftVRing`: every left `QI`-ring is a left `V`-ring.
- `Ring.IsQIRing.isVonNeumannRegular`: every commutative left `QI`-ring is von Neumann regular.
- `Ring.IsQIRing.not_exists_isOrthogonalIdempotentSeq`: a commutative left `QI`-ring admits no
  infinite sequence of nonzero pairwise orthogonal idempotents.
- `Ring.isQIRing_iff_isSemisimpleRing`: Byrd's theorem—a commutative ring `R` is a left `QI`-ring
  if and only if `R` is semisimple.

## References

- K. A. Byrd (1972), "Rings whose quasi-injective modules are injective",
  *Proc. Amer. Math. Soc.* 33(2), 235--240.
- C. Faith (1967), *Lectures on Injective Modules and Quotient Rings*,
  Lecture Notes in Math. 49, Springer.
* Mohammad Adarbeh, Mohammad Saleh, *Uniformly S-pseudo-injective modules*, arXiv:2509.05843
  (2026) (source licensed under CC0 1.0).
-/

public section

universe u

section SemisimpleAndVRing

/-- Every semisimple left `R`-module is quasi-injective. -/
theorem IsSemisimpleModule.isQuasiInjective {R : Type u} [Ring R] {M : Type u}
    [AddCommGroup M] [Module R M] [IsSemisimpleModule R M] : Module.IsQuasiInjective R M := by
  rw [Module.isQuasiInjective_iff]
  intro K
  rw [LinearMap.isRelInjective_iff]
  intro g
  obtain ⟨h, hh⟩ := IsSemisimpleModule.extension_property K.subtype K.injective_subtype g
  exact ⟨h, hh⟩

/-- Every left `QI`-ring is a left `V`-ring: every simple left `R`-module is semisimple, hence
quasi-injective, and therefore injective. -/
theorem Ring.IsQIRing.isLeftVRing {R : Type u} [Ring R] [Ring.IsQIRing R] :
    PaperLib.RingTheory.Noncommutative.IsLeftVRing R := by
  rw [PaperLib.RingTheory.Noncommutative.isLeftVRing_iff]
  intro S _ _ _
  have : Module.IsQuasiInjective R S := IsSemisimpleModule.isQuasiInjective
  exact Ring.IsQIRing.injective_of_isQuasiInjective S

/-- Every commutative left `QI`-ring is von Neumann regular. -/
theorem Ring.IsQIRing.isVonNeumannRegular {R : Type u} [CommRing R] [Ring.IsQIRing R] :
    Ring.IsVonNeumannRegular R := by
  rw [Ring.isVonNeumannRegular_iff_forall_isSimpleModule_injective]
  exact PaperLib.RingTheory.Noncommutative.isLeftVRing_iff.mp Ring.IsQIRing.isLeftVRing

end SemisimpleAndVRing

section ByrdTheorem

/-- **Byrd's orthogonal-idempotent obstruction**: a commutative left `QI`-ring admits no infinite
sequence of nonzero pairwise orthogonal idempotents. -/
theorem Ring.IsQIRing.not_exists_isOrthogonalIdempotentSeq {R : Type u} [CommRing R]
    [Ring.IsQIRing R] : ¬ ∃ e : ℕ → R, Ring.IsOrthogonalIdempotentSeq e := by
  rintro ⟨e, he⟩
  have hker_ne_top : ∀ n : ℕ, LinearMap.ker (LinearMap.lsmul R R (e n)) ≠ ⊤ := by
    intro n htop
    have h1 : (1 : R) ∈ LinearMap.ker (LinearMap.lsmul R R (e n)) := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, smul_eq_mul, mul_one] at h1
    exact he.ne_zero n h1
  choose 𝔪 hmax hle using fun n ↦ Ideal.exists_le_maximal _ (hker_ne_top n)
  have he_not_mem : ∀ n : ℕ, e n ∉ 𝔪 n := by
    intro n hn
    have hsub : 1 - e n ∈ LinearMap.ker (LinearMap.lsmul R R (e n)) := by
      rw [LinearMap.mem_ker, LinearMap.lsmul_apply, smul_eq_mul, mul_sub, mul_one,
        (he.isIdempotentElem n).eq, sub_self]
    have h1 : (1 : R) ∈ 𝔪 n := by
      simpa using (𝔪 n).add_mem (hle n hsub) hn
    exact (hmax n).ne_top ((Ideal.eq_top_iff_one (𝔪 n)).mpr h1)
  have he_mem_of_ne : ∀ {m n : ℕ}, m ≠ n → e m ∈ 𝔪 n := by
    intro m n hmn
    apply hle n
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, smul_eq_mul]
    exact he.mul_eq_zero hmn.symm
  classical
  let M : Type u := DirectSum ℕ (fun n ↦ R ⧸ 𝔪 n)
  have hsimple : ∀ n : ℕ, IsSimpleModule R (R ⧸ 𝔪 n) := fun n ↦
    isSimpleModule_iff_isCoatom.mpr (hmax n).out
  have : IsSemisimpleModule R M := by
    refine isSemisimpleModule_of_isSemisimpleModule_submodule'
      (fun n ↦ ?_) DFinsupp.iSup_range_lsingle
    have : IsSemisimpleModule R (R ⧸ 𝔪 n) :=
      @instIsSemisimpleModuleOfIsSimpleModule R _ (R ⧸ 𝔪 n) _ _ (hsimple n)
    exact IsSemisimpleModule.range _
  have : Module.IsQuasiInjective R M := IsSemisimpleModule.isQuasiInjective
  have hM_inj : Module.Injective R M := Ring.IsQIRing.injective_of_isQuasiInjective M
  let Φ : M →ₗ[R] (∀ n : ℕ, R ⧸ 𝔪 n) :=
    { toFun := fun v n ↦ v n
      map_add' := fun u v ↦ funext fun n ↦ DFinsupp.add_apply u v n
      map_smul' := fun r v ↦ funext fun n ↦ DFinsupp.smul_apply r v n }
  have hΦ_inj : Function.Injective Φ := fun u v huv ↦ DFinsupp.ext (congr_fun huv)
  let eΦ : M ≃ₗ[R] LinearMap.range Φ := LinearEquiv.ofInjective Φ hΦ_inj
  let ψ : R →ₗ[R] (∀ n : ℕ, R ⧸ 𝔪 n) :=
    { toFun := fun r n ↦ Ideal.Quotient.mk (𝔪 n) r
      map_add' := fun a b ↦ funext fun n ↦ map_add (Ideal.Quotient.mk (𝔪 n)) a b
      map_smul' := fun r a ↦ funext fun n ↦ by rw [smul_eq_mul, map_mul, Algebra.smul_def]; rfl }
  let J : Ideal R := Ideal.span (Set.range e)
  have hmem : ∀ x : J, ψ x.val ∈ LinearMap.range Φ := by
    intro ⟨x, hx⟩
    change x ∈ (LinearMap.range Φ).comap ψ at *
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨k, rfl⟩
      refine ⟨DirectSum.lof R ℕ (fun n ↦ R ⧸ 𝔪 n) k (Ideal.Quotient.mk (𝔪 k) (e k)), ?_⟩
      ext n
      change (DirectSum.lof R ℕ (fun n ↦ R ⧸ 𝔪 n) k (Ideal.Quotient.mk (𝔪 k) (e k))) n =
        Ideal.Quotient.mk (𝔪 n) (e k)
      by_cases hnk : n = k
      · subst hnk
        simp
      · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne k n _ hnk]
        symm
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (he_mem_of_ne (Ne.symm hnk))
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => exact Submodule.smul_mem _ r ha
  let f : J →ₗ[R] M :=
    eΦ.symm.toLinearMap ∘ₗ ((ψ ∘ₗ J.subtype).codRestrict (LinearMap.range Φ) hmem)
  obtain ⟨g, hg⟩ := hM_inj.out J.subtype J.injective_subtype f
  let k : ℕ := (g 1).support.sup id + 1
  have hk_not_mem : k ∉ (g 1).support := by
    intro hmem_k
    have hle_sup : k ≤ (g 1).support.sup id := Finset.le_sup (f := id) hmem_k
    omega
  have hg1_k : (g 1) k = 0 := DFinsupp.notMem_support_iff.mp hk_not_mem
  have hfk_lhs : (f ⟨e k, Ideal.subset_span ⟨k, rfl⟩⟩) k = Ideal.Quotient.mk (𝔪 k) (e k) := by
    have hval : Φ (f ⟨e k, Ideal.subset_span ⟨k, rfl⟩⟩) = ψ (e k) := by
      have := eΦ.apply_symm_apply ⟨ψ (e k), hmem ⟨e k, Ideal.subset_span ⟨k, rfl⟩⟩⟩
      exact congrArg Subtype.val this
    exact congr_fun hval k
  have hfk_rhs : (f ⟨e k, Ideal.subset_span ⟨k, rfl⟩⟩) k = 0 := by
    have h1 : f ⟨e k, Ideal.subset_span ⟨k, rfl⟩⟩ = g (e k) :=
      (hg ⟨e k, Ideal.subset_span ⟨k, rfl⟩⟩).symm
    rw [h1]
    have h2 : g (e k) = e k • g 1 := by
      simpa [smul_eq_mul] using g.map_smul (e k) (1 : R)
    rw [h2, DFinsupp.smul_apply, hg1_k, smul_zero]
  rw [hfk_lhs] at hfk_rhs
  exact he_not_mem k (Ideal.Quotient.eq_zero_iff_mem.mp hfk_rhs)

/-- **Byrd's theorem (1972)**: a commutative ring `R` is a left `QI`-ring if and only if `R` is
semisimple. -/
theorem Ring.isQIRing_iff_isSemisimpleRing {R : Type u} [CommRing R] :
    Ring.IsQIRing R ↔ IsSemisimpleRing R := by
  refine ⟨fun h ↦ ?_, fun h ↦ IsSemisimpleRing.instIsQIRing⟩
  rw [Ring.isSemisimpleRing_iff_isVonNeumannRegular_and_not_exists_isOrthogonalIdempotentSeq]
  exact ⟨Ring.IsQIRing.isVonNeumannRegular, Ring.IsQIRing.not_exists_isOrthogonalIdempotentSeq⟩

end ByrdTheorem
