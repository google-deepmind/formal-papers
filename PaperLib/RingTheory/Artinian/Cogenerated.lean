module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.Artinian.Module

/-!
# Finitely Cogenerated Modules

This module introduces the dual finiteness condition of finitely cogenerated left modules over
associative unital semirings and rings:

1. **Definition and characterizations (`PaperLib.Module.IsFinitelyCogenerated`)**: a left
   `R`-module `M` is *finitely cogenerated* if every set `S` of submodules of `M` with `sInf S = ⊥`
   admits a finite subset `F ⊆ S` with `F.inf id = ⊥`, together with the indexed-family
   characterizations `PaperLib.Module.IsFinitelyCogenerated.exists_finset_iInf_eq_bot` and
   `PaperLib.Module.IsFinitelyCogenerated.of_forall_iInf_eq_bot`.
2. **Stability and Artinian implication**: closure under injective linear maps
   (`PaperLib.Module.IsFinitelyCogenerated.of_injective`), invariance under linear equivalences
   (`PaperLib.Module.IsFinitelyCogenerated.congr`), and automatic finite cogeneration of Artinian
   modules (`PaperLib.Module.IsFinitelyCogenerated.of_isArtinian`).
3. **Extensions, products, and finite-subproduct projection embeddings**: closure under short exact
   sequences (`PaperLib.Module.IsFinitelyCogenerated.of_exact`), binary products
   (`PaperLib.Module.IsFinitelyCogenerated.prod`), and finite direct products
   (`PaperLib.Module.IsFinitelyCogenerated.pi`) over rings, as well as the projection-embedding
   lemma `PaperLib.LinearMap.exists_finset_pi_comp_injective` into infinite direct products over
   semirings.
4. **Nontrivial witnesses and sharpness counterexamples**: positive witnesses `ℚ` and `Fin 2 → ℚ`
   (`PaperLib.Module.isFinitelyCogenerated_rat`,
   `PaperLib.Module.isFinitelyCogenerated_fin_two_rat`), negative witnesses `ℤ`, `ℕ → R`, and
   `⨁ _ : ℕ, R` (`PaperLib.Module.not_isFinitelyCogenerated_int`,
   `PaperLib.Module.not_isFinitelyCogenerated_pi_nat`,
   `PaperLib.Module.not_isFinitelyCogenerated_directSum_nat`), the cyclic finitely generated
   submodule of `ℕ → R` failing finite support and finite-subproduct containment
   (`PaperLib.Module.exists_fg_submodule_not_finite_support_pi`,
   `PaperLib.Module.exists_fg_submodule_not_le_finite_pi`), and the `NNRat`-module counterexample
   on `ℚ` and `ℚ × ℚ` demonstrating that `of_exact`, `prod`, and `pi` require a ring rather than
   a semiring.

## Main declarations

- `PaperLib.Module.IsFinitelyCogenerated`, `PaperLib.Module.isFinitelyCogenerated_def`,
  `PaperLib.Module.isFinitelyCogenerated_iff`: finitely cogenerated modules and defining
  characterizations.
- `PaperLib.Module.IsFinitelyCogenerated.exists_finset_iInf_eq_bot`,
  `PaperLib.Module.IsFinitelyCogenerated.of_forall_iInf_eq_bot`: indexed-family infimum
  characterizations.
- `PaperLib.Module.IsFinitelyCogenerated.of_injective`,
  `PaperLib.Module.IsFinitelyCogenerated.congr`,
  `PaperLib.Module.IsFinitelyCogenerated.of_isArtinian`: submodule/embedding closure, equivalence
  invariance, and Artinian implication.
- `PaperLib.Module.IsFinitelyCogenerated.of_exact`, `PaperLib.Module.IsFinitelyCogenerated.prod`,
  `PaperLib.Module.IsFinitelyCogenerated.pi`: exact-sequence and finite-product closure over
  rings.
- `PaperLib.LinearMap.exists_finset_pi_comp_injective`: finite-subproduct projection embedding for
  injective linear maps out of finitely cogenerated modules.
- `PaperLib.Module.isFinitelyCogenerated_rat`, `PaperLib.Module.isFinitelyCogenerated_fin_two_rat`,
  `PaperLib.Module.not_isFinitelyCogenerated_int`,
  `PaperLib.Module.not_isFinitelyCogenerated_pi_nat`,
  `PaperLib.Module.not_isFinitelyCogenerated_directSum_nat`,
  `PaperLib.Module.exists_fg_submodule_not_finite_support_pi`,
  `PaperLib.Module.exists_fg_submodule_not_le_finite_pi`,
  `PaperLib.Module.isFinitelyCogenerated_nnrat_rat`,
  `PaperLib.Module.not_isFinitelyCogenerated_nnrat_rat_prod`: nontrivial witnesses and sharpness
  counterexamples.

## Implementation notes

- In `IsFinitelyCogenerated.of_exact`, `IsFinitelyCogenerated.prod`, and
  `IsFinitelyCogenerated.pi`, a `[Ring R]` scalar hypothesis (rather than `[Semiring R]`) is
  mathematically necessary even when all modules are `AddCommGroup`s: over the commutative
  semiring `NNRat`, the `AddCommGroup` `ℚ` has only four `NNRat`-submodules and is therefore
  finitely cogenerated (`PaperLib.Module.isFinitelyCogenerated_nnrat_rat`), whereas `ℚ × ℚ` is
  not finitely cogenerated (`PaperLib.Module.not_isFinitelyCogenerated_nnrat_rat_prod`), refuting
  closure under split exact sequences and binary products over arbitrary semirings.

## References

- Frank W. Anderson and Kent R. Fuller, *Rings and Categories of Modules*, Springer, 1992,
  `doi:10.1007/978-1-4612-4418-9`.
- T. Y. Lam, *Lectures on Modules and Rings*, Springer, 1999, `doi:10.1007/978-1-4612-0525-8`.
* George M. Bergman, *An elementary result on infinite and finite direct sums of modules*,
  arXiv:2208.06511 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

namespace PaperLib

namespace Module

section Definition

universe u v

/-- A left `R`-module `M` over a semiring `R` is *finitely cogenerated* if every set `S` of
submodules of `M` whose infimum is `⊥` contains a finite subset `F ⊆ S` with `F.inf id = ⊥`. -/
class IsFinitelyCogenerated (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M]
    [Module R M] : Prop where
  /-- Every set of submodules of `M` with infimum `⊥` has a finite subset with infimum `⊥`. -/
  exists_finset_inf_eq_bot :
    ∀ S : Set (Submodule R M), sInf S = ⊥ →
      ∃ F : Finset (Submodule R M), (F : Set (Submodule R M)) ⊆ S ∧ F.inf id = ⊥

variable {R : Type u} {M : Type v} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Explicit definitional equality for `Module.IsFinitelyCogenerated`. -/
theorem isFinitelyCogenerated_def :
    IsFinitelyCogenerated R M =
      (∀ S : Set (Submodule R M), sInf S = ⊥ →
        ∃ F : Finset (Submodule R M), (F : Set (Submodule R M)) ⊆ S ∧ F.inf id = ⊥) :=
  propext ⟨fun h ↦ h.exists_finset_inf_eq_bot, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `Module.IsFinitelyCogenerated`. -/
@[grind =]
theorem isFinitelyCogenerated_iff :
    IsFinitelyCogenerated R M ↔
      ∀ S : Set (Submodule R M), sInf S = ⊥ →
        ∃ F : Finset (Submodule R M), (F : Set (Submodule R M)) ⊆ S ∧ F.inf id = ⊥ :=
  ⟨fun h ↦ h.exists_finset_inf_eq_bot, fun h ↦ ⟨h⟩⟩

/-- Over a semiring `R`, if `M` is finitely cogenerated and `N : ι → Submodule R M` is any
indexed family of submodules with `⨅ i, N i = ⊥`, then `⨅ i ∈ F, N i = ⊥` for some finite subset
`F : Finset ι`. -/
theorem IsFinitelyCogenerated.exists_finset_iInf_eq_bot [IsFinitelyCogenerated R M]
    {ι : Type*} (N : ι → Submodule R M) (hN : ⨅ i, N i = ⊥) :
    ∃ F : Finset ι, ⨅ i ∈ F, N i = ⊥ := by
  classical
  have hS : sInf (Set.range N) = ⊥ := by
    simpa [iInf] using hN
  obtain ⟨G, hGS, hGbot⟩ := IsFinitelyCogenerated.exists_finset_inf_eq_bot (Set.range N) hS
  have hpre : ∀ K : G, ∃ i : ι, N i = K.val := fun K ↦ hGS K.property
  choose idx hidx using hpre
  refine ⟨G.attach.image idx, le_bot_iff.mp fun x hx ↦ ?_⟩
  rw [← hGbot]
  refine (Submodule.mem_finsetInf (p := id)).mpr fun K hK ↦ ?_
  have hKeq : N (idx ⟨K, hK⟩) = K := hidx ⟨K, hK⟩
  change x ∈ K
  rw [← hKeq]
  exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hx (idx ⟨K, hK⟩))
    (Finset.mem_image_of_mem idx (Finset.mem_attach G ⟨K, hK⟩))

/-- Over a semiring `R`, a module `M` (in universe `v`) is finitely cogenerated whenever every
`Type v`-indexed family of submodules with infimum `⊥` admits a finite subfamily with infimum `⊥`.
-/
theorem IsFinitelyCogenerated.of_forall_iInf_eq_bot
    (h : ∀ {ι : Type v} (N : ι → Submodule R M),
      ⨅ i, N i = ⊥ → ∃ F : Finset ι, ⨅ i ∈ F, N i = ⊥) :
    IsFinitelyCogenerated R M := by
  classical
  refine ⟨fun S hS ↦ ?_⟩
  have hSi : ⨅ K : S, K.val = ⊥ := by
    rw [← hS]
    exact le_antisymm (le_sInf fun K hK ↦ iInf_le (fun L : S ↦ L.val) ⟨K, hK⟩)
      (le_iInf fun K ↦ sInf_le K.property)
  obtain ⟨F, hF⟩ := h (Subtype.val : S → Submodule R M) hSi
  refine ⟨F.image Subtype.val, ?_, le_bot_iff.mp fun x hx ↦ ?_⟩
  · intro K hK
    rcases Finset.mem_image.mp hK with ⟨L, _, rfl⟩
    exact L.property
  · rw [← hF]
    refine (Submodule.mem_iInf _).mpr fun K ↦ (Submodule.mem_iInf _).mpr fun hK ↦ ?_
    exact (Submodule.mem_finsetInf (p := id)).mp hx K.val (Finset.mem_image_of_mem Subtype.val hK)

end Definition

section Semiring

variable {R : Type*} {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Over a semiring `R`, finite cogeneration passes backwards along any injective `R`-linear map
`f : M →ₗ[R] N` between modules in arbitrary universes. -/
theorem IsFinitelyCogenerated.of_injective {N : Type*} [AddCommMonoid N] [Module R N]
    [IsFinitelyCogenerated R N] (f : M →ₗ[R] N) (hf : Function.Injective f) :
    IsFinitelyCogenerated R M := by
  classical
  refine ⟨fun S hS ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨K₀, hK₀⟩
  · have htop : (⊤ : Submodule R M) = ⊥ := by simpa using hS
    refine ⟨∅, by simp, ?_⟩
    simpa using htop
  · have himg : sInf (Submodule.map f '' S) = ⊥ := by
      refine le_bot_iff.mp fun y hy ↦ ?_
      rcases (Submodule.mem_sInf.mp hy) (Submodule.map f K₀) (Set.mem_image_of_mem _ hK₀) with
        ⟨x, _, rfl⟩
      have hxS : x ∈ sInf S := by
        refine Submodule.mem_sInf.mpr fun K hK ↦ ?_
        rcases (Submodule.mem_sInf.mp hy) (Submodule.map f K) (Set.mem_image_of_mem _ hK) with
          ⟨x', hx', hfx'⟩
        rwa [hf hfx'] at hx'
      rw [hS] at hxS
      simp [(Submodule.mem_bot R).mp hxS]
    obtain ⟨G, hGsub, hGbot⟩ :=
      IsFinitelyCogenerated.exists_finset_inf_eq_bot (Submodule.map f '' S) himg
    have hpre : ∀ L : G, ∃ K ∈ S, Submodule.map f K = L.val := fun L ↦ hGsub L.property
    choose pre hpreS hpreMap using hpre
    refine ⟨G.attach.image pre, ?_, le_bot_iff.mp fun x hx ↦ ?_⟩
    · intro K hK
      rcases Finset.mem_image.mp hK with ⟨L, _, rfl⟩
      exact hpreS L
    · have hfxG : f x ∈ G.inf id := by
        refine (Submodule.mem_finsetInf (p := id)).mpr fun L hL ↦ ?_
        have hxpre : x ∈ pre ⟨L, hL⟩ :=
          (Submodule.mem_finsetInf (p := id)).mp hx _
            (Finset.mem_image_of_mem pre (Finset.mem_attach G ⟨L, hL⟩))
        have hLeq : Submodule.map f (pre ⟨L, hL⟩) = L := hpreMap ⟨L, hL⟩
        change f x ∈ L
        rw [← hLeq]
        exact Submodule.mem_map_of_mem hxpre
      rw [hGbot] at hfxG
      exact hf (((Submodule.mem_bot R).mp hfxG).trans (map_zero f).symm)

/-- Over a semiring `R`, an `R`-linear equivalence `e : M ≃ₗ[R] N` preserves and reflects
finite cogeneration across arbitrary universes. -/
theorem IsFinitelyCogenerated.congr {N : Type*} [AddCommMonoid N] [Module R N] (e : M ≃ₗ[R] N) :
    IsFinitelyCogenerated R M ↔ IsFinitelyCogenerated R N :=
  ⟨fun _ ↦ IsFinitelyCogenerated.of_injective e.symm.toLinearMap e.symm.injective,
   fun _ ↦ IsFinitelyCogenerated.of_injective e.toLinearMap e.injective⟩

/-- Every Artinian `R`-module over a semiring `R` is finitely cogenerated. -/
instance (priority := 100) IsFinitelyCogenerated.of_isArtinian [IsArtinian R M] :
    IsFinitelyCogenerated R M where
  exists_finset_inf_eq_bot S hS := by
    let T : Set (Submodule R M) :=
      {K | ∃ F : Finset (Submodule R M), (F : Set (Submodule R M)) ⊆ S ∧ F.inf id = K}
    have hTne : T.Nonempty := ⟨⊤, ∅, by simp, by simp⟩
    obtain ⟨Kmin, ⟨F, hFS, hFK⟩, hmin⟩ := IsArtinian.set_has_minimal T hTne
    refine ⟨F, hFS, ?_⟩
    rw [hFK]
    refine le_bot_iff.mp (hS ▸ le_sInf fun L hL ↦ ?_)
    have hmem : L ⊓ Kmin ∈ T := by
      classical
      refine ⟨insert L F, ?_, ?_⟩
      · simpa [Finset.coe_insert] using Set.insert_subset_iff.mpr ⟨hL, hFS⟩
      · simp [Finset.inf_insert, hFK]
    have hnotlt : ¬ L ⊓ Kmin < Kmin := hmin _ hmem
    have heq : L ⊓ Kmin = Kmin := (lt_or_eq_of_le inf_le_right).resolve_left hnotlt
    exact heq ▸ inf_le_left

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Over a ring `R`, if `0 → M →[f] N →[g] P` is exact (`Function.Injective f` and
`LinearMap.range f = LinearMap.ker g`) and both `M` and `P` are finitely cogenerated, then `N` is
finitely cogenerated. -/
theorem IsFinitelyCogenerated.of_exact {M N P : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    [IsFinitelyCogenerated R M] [IsFinitelyCogenerated R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hf : Function.Injective f)
    (hexact : LinearMap.range f = LinearMap.ker g) :
    IsFinitelyCogenerated R N := by
  classical
  refine ⟨fun S hS ↦ ?_⟩
  have hM : ⨅ K : S, K.val.comap f = ⊥ := by
    refine le_bot_iff.mp fun m hm ↦ ?_
    have hfm : f m ∈ sInf S := Submodule.mem_sInf.mpr fun K hK ↦
      (Submodule.mem_comap).mp ((Submodule.mem_iInf _).mp hm ⟨K, hK⟩)
    rw [hS] at hfm
    exact hf (((Submodule.mem_bot R).mp hfm).trans (map_zero f).symm)
  obtain ⟨F₁, hF₁⟩ := IsFinitelyCogenerated.exists_finset_iInf_eq_bot (R := R) (M := M)
    (fun K : S ↦ K.val.comap f) hM
  let K₀ : Submodule R N := ⨅ K ∈ F₁, K.val
  let g₀ : K₀ →ₗ[R] P := g.comp K₀.subtype
  have hg₀_inj : Function.Injective g₀ := by
    rw [← LinearMap.ker_eq_bot]
    refine le_bot_iff.mp fun x hx ↦ ?_
    have hxker : (x : N) ∈ LinearMap.ker g := (LinearMap.mem_ker).mp hx
    rw [← hexact] at hxker
    rcases hxker with ⟨m, hm⟩
    have hmF₁ : m ∈ ⨅ K ∈ F₁, K.val.comap f := by
      refine (Submodule.mem_iInf _).mpr fun K ↦ (Submodule.mem_iInf _).mpr fun hK ↦ ?_
      rw [Submodule.mem_comap, hm]
      exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp x.property K) hK
    rw [hF₁] at hmF₁
    have hm0 : m = 0 := (Submodule.mem_bot R).mp hmF₁
    have hx0 : (x : N) = 0 := by rw [← hm, hm0, map_zero]
    exact Subtype.ext hx0
  have hK₀_fc : IsFinitelyCogenerated R K₀ := IsFinitelyCogenerated.of_injective g₀ hg₀_inj
  have hK₀_inf : ⨅ K : S, K.val.comap K₀.subtype = ⊥ := by
    refine le_bot_iff.mp fun x hx ↦ ?_
    have hxS : (x : N) ∈ sInf S := Submodule.mem_sInf.mpr fun K hK ↦
      (Submodule.mem_comap).mp ((Submodule.mem_iInf _).mp hx ⟨K, hK⟩)
    rw [hS] at hxS
    exact Subtype.ext ((Submodule.mem_bot R).mp hxS)
  obtain ⟨F₂, hF₂⟩ := @IsFinitelyCogenerated.exists_finset_iInf_eq_bot R K₀ _ _ _ hK₀_fc S
    (fun K : S ↦ K.val.comap K₀.subtype) hK₀_inf
  refine ⟨(F₁ ∪ F₂).image Subtype.val, ?_, le_bot_iff.mp fun n hn ↦ ?_⟩
  · intro K hK
    rcases Finset.mem_image.mp hK with ⟨L, _, rfl⟩
    exact L.property
  · have hnK₀ : n ∈ K₀ := by
      refine (Submodule.mem_iInf _).mpr fun K ↦ (Submodule.mem_iInf _).mpr fun hK ↦ ?_
      exact (Submodule.mem_finsetInf (p := id)).mp hn K.val
        (Finset.mem_image_of_mem Subtype.val (Finset.mem_union_left F₂ hK))
    have hnF₂ : (⟨n, hnK₀⟩ : K₀) ∈ ⨅ K ∈ F₂, K.val.comap K₀.subtype := by
      refine (Submodule.mem_iInf _).mpr fun K ↦ (Submodule.mem_iInf _).mpr fun hK ↦ ?_
      exact (Submodule.mem_finsetInf (p := id)).mp hn K.val
        (Finset.mem_image_of_mem Subtype.val (Finset.mem_union_right F₁ hK))
    rw [hF₂] at hnF₂
    exact congrArg Subtype.val ((Submodule.mem_bot R).mp hnF₂)

/-- Over a ring `R`, the binary product `M × N` of finitely cogenerated `R`-modules is finitely
cogenerated. -/
instance IsFinitelyCogenerated.prod {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [IsFinitelyCogenerated R M] [IsFinitelyCogenerated R N] :
    IsFinitelyCogenerated R (M × N) :=
  IsFinitelyCogenerated.of_exact (LinearMap.inl R M N) (LinearMap.snd R M N)
    LinearMap.inl_injective (LinearMap.range_inl R M N)

/-- Over a ring `R`, any finite dependent product `∀ i : ι, M i` of finitely cogenerated
`R`-modules is finitely cogenerated. -/
instance IsFinitelyCogenerated.pi {ι : Type*} [Finite ι] :
    ∀ {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
      [∀ i, IsFinitelyCogenerated R (M i)], IsFinitelyCogenerated R (∀ i, M i) := by
  apply Finite.induction_empty_option _ _ _ ι
  · intro _ _ e ih M _ _ _
    have h : IsFinitelyCogenerated R (∀ i, M (e i)) := ih
    exact (IsFinitelyCogenerated.congr (LinearEquiv.piCongrLeft R M e)).mp h
  · intro M _ _ _
    have : Finite (∀ i : PEmpty, M i) := Finite.of_subsingleton
    have : IsArtinian R (∀ i : PEmpty, M i) := isArtinian_of_finite
    exact IsFinitelyCogenerated.of_isArtinian
  · intro _ _ ih M _ _ _
    have h : IsFinitelyCogenerated R (∀ i, M (some i)) := ih
    exact (IsFinitelyCogenerated.congr (LinearEquiv.piOptionEquivProd R)).mpr inferInstance

/-- Non-dependent specialization of `Module.IsFinitelyCogenerated.pi`. -/
instance IsFinitelyCogenerated.pi' {ι M : Type*} [Finite ι] [AddCommGroup M] [Module R M]
    [IsFinitelyCogenerated R M] : IsFinitelyCogenerated R (ι → M) :=
  IsFinitelyCogenerated.pi

end Ring

end Module

namespace LinearMap

/-- Over a semiring `R`, any injective `R`-linear map `f : A →ₗ[R] ∀ i : ι, E i` from a finitely
cogenerated `R`-module `A` (between additive commutative groups) remains injective after projecting
onto some finite subset `s : Finset ι` of coordinates. -/
theorem exists_finset_pi_comp_injective {R A ι : Type*} {E : ι → Type*}
    [Semiring R] [AddCommGroup A] [Module R A]
    [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
    [Module.IsFinitelyCogenerated R A] (f : A →ₗ[R] ∀ i : ι, E i)
    (hf : Function.Injective f) :
    ∃ s : Finset ι, Function.Injective (fun a (i : s) ↦ f a i) := by
  have hker : ⨅ i : ι, LinearMap.ker ((LinearMap.proj i).comp f) = ⊥ := by
    refine le_bot_iff.mp fun a ha ↦ ?_
    have hfa : f a = 0 := funext fun i ↦ (LinearMap.mem_ker).mp ((Submodule.mem_iInf _).mp ha i)
    exact hf (hfa.trans (map_zero f).symm)
  obtain ⟨s, hs⟩ :=
    Module.IsFinitelyCogenerated.exists_finset_iInf_eq_bot
      (fun i : ι ↦ LinearMap.ker ((LinearMap.proj i).comp f)) hker
  refine ⟨s, fun a b hab ↦ ?_⟩
  have hsub : a - b ∈ ⨅ i ∈ s, LinearMap.ker ((LinearMap.proj i).comp f) := by
    refine (Submodule.mem_iInf _).mpr fun i ↦ (Submodule.mem_iInf _).mpr fun hi ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply, map_sub, Pi.sub_apply,
      sub_eq_zero]
    exact congrFun hab ⟨i, hi⟩
  rw [hs] at hsub
  exact sub_eq_zero.mp ((Submodule.mem_bot R).mp hsub)

end LinearMap

namespace Module

section Witnesses

/-- Positive witness: `ℚ` is a finitely cogenerated `ℚ`-module. -/
theorem isFinitelyCogenerated_rat : IsFinitelyCogenerated ℚ ℚ :=
  inferInstance

/-- Positive witness: `Fin 2 → ℚ` is a finitely cogenerated `ℚ`-module. -/
theorem isFinitelyCogenerated_fin_two_rat : IsFinitelyCogenerated ℚ (Fin 2 → ℚ) :=
  inferInstance

/-- Negative witness: `ℤ` is not finitely cogenerated as a `ℤ`-module, as witnessed by the ideals
`(2 ^ n) ℤ`. -/
theorem not_isFinitelyCogenerated_int : ¬ IsFinitelyCogenerated ℤ ℤ := by
  intro hfc
  let N : ℕ → Submodule ℤ ℤ := fun n ↦ Ideal.span {((2 : ℤ) ^ n)}
  have hinf : ⨅ n : ℕ, N n = ⊥ := by
    refine le_bot_iff.mp fun k hk ↦ ?_
    by_contra hk0
    have hdvd : (2 : ℤ) ^ k.natAbs ∣ k := by
      have hmem : k ∈ Ideal.span {((2 : ℤ) ^ k.natAbs)} := (Submodule.mem_iInf _).mp hk k.natAbs
      rwa [Ideal.mem_span_singleton] at hmem
    have hle : (2 : ℕ) ^ k.natAbs ≤ k.natAbs := by
      have hnat : (2 : ℕ) ^ k.natAbs ∣ k.natAbs := Int.natCast_dvd.mp hdvd
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr hk0) hnat
    exact absurd hle (Nat.not_le.mpr (Nat.lt_pow_self (by decide : 1 < 2)))
  obtain ⟨F, hF⟩ := IsFinitelyCogenerated.exists_finset_iInf_eq_bot N hinf
  let m : ℕ := F.sup id
  have hm_mem : (2 : ℤ) ^ m ∈ ⨅ n ∈ F, N n := by
    refine (Submodule.mem_iInf _).mpr fun n ↦ (Submodule.mem_iInf _).mpr fun hn ↦ ?_
    rw [Ideal.mem_span_singleton]
    exact pow_dvd_pow (2 : ℤ) (Finset.le_sup (f := id) hn)
  rw [hF] at hm_mem
  have hm0 : (2 : ℤ) ^ m = 0 := (Submodule.mem_bot ℤ).mp hm_mem
  exact absurd hm0 (pow_ne_zero m (by decide))

/-- Negative witness: over any nontrivial semiring `R`, the infinite direct product `ℕ → R` is not
finitely cogenerated. -/
theorem not_isFinitelyCogenerated_pi_nat {R : Type*} [Semiring R] [Nontrivial R] :
    ¬ IsFinitelyCogenerated R (ℕ → R) := by
  classical
  intro hfc
  let N : ℕ → Submodule R (ℕ → R) := fun n ↦ LinearMap.ker (LinearMap.proj n)
  have hinf : ⨅ n : ℕ, N n = ⊥ := by
    refine le_bot_iff.mp fun x hx ↦ ?_
    rw [Submodule.mem_bot]
    exact funext fun n ↦ (LinearMap.mem_ker).mp ((Submodule.mem_iInf _).mp hx n)
  obtain ⟨F, hF⟩ := IsFinitelyCogenerated.exists_finset_iInf_eq_bot N hinf
  let m : ℕ := F.sup id + 1
  let v : ℕ → R := Pi.single m (1 : R)
  have hv_mem : v ∈ ⨅ n ∈ F, N n := by
    refine (Submodule.mem_iInf _).mpr fun n ↦ (Submodule.mem_iInf _).mpr fun hn ↦ ?_
    have hle : n ≤ F.sup id := Finset.le_sup (f := id) hn
    have hne : n ≠ m := by omega
    rw [LinearMap.mem_ker, LinearMap.proj_apply]
    exact Pi.single_eq_of_ne hne 1
  rw [hF] at hv_mem
  have hv0 : v = 0 := (Submodule.mem_bot R).mp hv_mem
  have h10 : (1 : R) = 0 := by simpa [v] using congrFun hv0 m
  exact one_ne_zero h10

/-- Negative witness: over any nontrivial semiring `R`, the infinite direct sum `⨁ _ : ℕ, R` is
not finitely cogenerated. -/
theorem not_isFinitelyCogenerated_directSum_nat {R : Type*} [Semiring R] [Nontrivial R] :
    ¬ IsFinitelyCogenerated R (⨁ _ : ℕ, R) := by
  classical
  intro hfc
  let N : ℕ → Submodule R (⨁ _ : ℕ, R) :=
    fun n ↦ LinearMap.ker (DirectSum.component R ℕ (fun _ ↦ R) n)
  have hinf : ⨅ n : ℕ, N n = ⊥ := by
    refine le_bot_iff.mp fun x hx ↦ ?_
    rw [Submodule.mem_bot]
    exact DirectSum.ext_component R fun n ↦
      (LinearMap.mem_ker).mp ((Submodule.mem_iInf _).mp hx n)
  obtain ⟨F, hF⟩ := IsFinitelyCogenerated.exists_finset_iInf_eq_bot N hinf
  let m : ℕ := F.sup id + 1
  let v : ⨁ _ : ℕ, R := DirectSum.lof R ℕ (fun _ ↦ R) m (1 : R)
  have hv_mem : v ∈ ⨅ n ∈ F, N n := by
    refine (Submodule.mem_iInf _).mpr fun n ↦ (Submodule.mem_iInf _).mpr fun hn ↦ ?_
    have hle : n ≤ F.sup id := Finset.le_sup (f := id) hn
    have hne : m ≠ n := by omega
    rw [LinearMap.mem_ker, DirectSum.component.of, dite_eq_right (fun h ↦ absurd h hne)]
  rw [hF] at hv_mem
  have hv0 : v = 0 := (Submodule.mem_bot R).mp hv_mem
  have h10 : (1 : R) = 0 := by
    have hm := congrArg (DirectSum.component R ℕ (fun _ ↦ R) m) hv0
    simp [v] at hm
  exact one_ne_zero h10

/-- Over any nontrivial semiring `R`, the cyclic submodule `Submodule.span R {fun _ : ℕ ↦ (1 : R)}`
of `ℕ → R` is finitely generated yet fails to be supported on any finite subset `s : Finset ℕ`. -/
theorem exists_fg_submodule_not_finite_support_pi {R : Type*} [Semiring R] [Nontrivial R] :
    ∃ N : Submodule R (ℕ → R), N.FG ∧ ¬ ∃ s : Finset ℕ, ∀ x ∈ N, ∀ i, i ∉ s → x i = 0 := by
  let e : ℕ → R := fun _ ↦ 1
  refine ⟨Submodule.span R {e}, Submodule.fg_span (Set.finite_singleton e), ?_⟩
  rintro ⟨s, hs⟩
  let m : ℕ := s.sup id + 1
  have hm : m ∉ s := fun hms ↦ by
    have hle : m ≤ s.sup id := Finset.le_sup (f := id) hms
    omega
  have he : e ∈ Submodule.span R {e} := Submodule.subset_span rfl
  exact one_ne_zero (hs e he m hm)

/-- Over any nontrivial semiring `R`, `ℕ → R` contains a finitely generated submodule that is not
contained in any internal finite subproduct `⨆ i ∈ s, LinearMap.range (LinearMap.single R _ i)`.
-/
theorem exists_fg_submodule_not_le_finite_pi {R : Type*} [Semiring R] [Nontrivial R] :
    ∃ N : Submodule R (ℕ → R), N.FG ∧
      ¬ ∃ s : Finset ℕ,
        N ≤ ⨆ i ∈ (s : Set ℕ), LinearMap.range (LinearMap.single R (fun _ : ℕ ↦ R) i) := by
  classical
  obtain ⟨N, hNfg, hNsupp⟩ := exists_fg_submodule_not_finite_support_pi (R := R)
  refine ⟨N, hNfg, ?_⟩
  rintro ⟨s, hs⟩
  refine hNsupp ⟨s, fun x hx i hi ↦ ?_⟩
  have hle :
      ⨆ j ∈ (s : Set ℕ), LinearMap.range (LinearMap.single R (fun _ : ℕ ↦ R) j) ≤
        ⨅ j ∈ ({j : ℕ | j ∉ s} : Set ℕ),
          LinearMap.ker (LinearMap.proj j : (ℕ → R) →ₗ[R] R) :=
    LinearMap.iSup_range_single_le_iInf_ker_proj R (fun _ : ℕ ↦ R) (s : Set ℕ) {j : ℕ | j ∉ s}
      (Set.disjoint_left.mpr fun _ hj hnj ↦ hnj hj)
  have hxker : x ∈ ⨅ j ∈ ({j : ℕ | j ∉ s} : Set ℕ),
      LinearMap.ker (LinearMap.proj j : (ℕ → R) →ₗ[R] R) := hle (hs hx)
  exact (LinearMap.mem_ker).mp ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hxker i) hi)

/-- Sharpness counterexample for `[Ring R]` in `of_exact`, `prod`, and `pi`: over the commutative
semiring `NNRat`, the additive commutative group `ℚ` has only finitely many `NNRat`-submodules and
is therefore finitely cogenerated. -/
theorem isFinitelyCogenerated_nnrat_rat : IsFinitelyCogenerated NNRat ℚ := by
  classical
  let encode : Submodule NNRat ℚ → Bool × Bool :=
    fun K ↦ (decide ((1 : ℚ) ∈ K), decide ((-1 : ℚ) ∈ K))
  have hencode : Function.Injective encode := by
    intro K₁ K₂ hK
    have h1 : (1 : ℚ) ∈ K₁ ↔ (1 : ℚ) ∈ K₂ := by
      have hfst := congrArg Prod.fst hK
      simpa [encode] using hfst
    have hm1 : (-1 : ℚ) ∈ K₁ ↔ (-1 : ℚ) ∈ K₂ := by
      have hsnd := congrArg Prod.snd hK
      simpa [encode] using hsnd
    have hmem : ∀ (K : Submodule NNRat ℚ) (x : ℚ),
        x ∈ K ↔ (x = 0 ∨ (0 < x ∧ (1 : ℚ) ∈ K) ∨ (x < 0 ∧ (-1 : ℚ) ∈ K)) := by
      intro K x
      rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
      · have hnpos : 0 < -x := neg_pos.mpr hxneg
        let q : NNRat := ⟨-x, hnpos.le⟩
        have hqx : q • (-1 : ℚ) = x := by
          change (q : ℚ) * (-1 : ℚ) = x
          simp [q]
        have hqinv : q⁻¹ • x = (-1 : ℚ) := by
          change ((q⁻¹ : NNRat) : ℚ) * x = -1
          rw [NNRat.coe_inv]
          have hqne : (-x) ≠ 0 := hnpos.ne'
          change (-x)⁻¹ * x = -1
          rw [inv_mul_eq_iff_eq_mul₀ hqne]
          ring
        refine ⟨fun hxK ↦ Or.inr (Or.inr ⟨hxneg, hqinv ▸ K.smul_mem q⁻¹ hxK⟩), ?_⟩
        rintro (h0 | ⟨hpos, _⟩ | ⟨_, hm1K⟩)
        · exact absurd h0 hxneg.ne
        · exact absurd hpos (lt_asymm hxneg)
        · exact hqx ▸ K.smul_mem q hm1K
      · simp [K.zero_mem]
      · let q : NNRat := ⟨x, hxpos.le⟩
        have hqx : q • (1 : ℚ) = x := by
          change (q : ℚ) * (1 : ℚ) = x
          simp [q]
        have hqinv : q⁻¹ • x = (1 : ℚ) := by
          change ((q⁻¹ : NNRat) : ℚ) * x = 1
          rw [NNRat.coe_inv]
          have hqne : x ≠ 0 := hxpos.ne'
          change x⁻¹ * x = 1
          exact inv_mul_cancel₀ hqne
        refine ⟨fun hxK ↦ Or.inr (Or.inl ⟨hxpos, hqinv ▸ K.smul_mem q⁻¹ hxK⟩), ?_⟩
        rintro (h0 | ⟨_, h1K⟩ | ⟨hneg, _⟩)
        · exact absurd h0 hxpos.ne'
        · exact hqx ▸ K.smul_mem q h1K
        · exact absurd hneg (lt_asymm hxpos)
    ext x
    rw [hmem K₁ x, hmem K₂ x, h1, hm1]
  have : Finite (Submodule NNRat ℚ) := Finite.of_injective encode hencode
  refine ⟨fun S hS ↦ ?_⟩
  refine ⟨S.toFinite.toFinset, fun _ hK ↦ (Set.Finite.mem_toFinset _).mp hK, ?_⟩
  refine le_bot_iff.mp fun x hx ↦ ?_
  rw [← hS]
  exact Submodule.mem_sInf.mpr fun K hK ↦
    (Submodule.mem_finsetInf (p := id)).mp hx K ((Set.Finite.mem_toFinset _).mpr hK)

/-- Sharpness counterexample for `[Ring R]` in `of_exact`, `prod`, and `pi`: over the commutative
semiring `NNRat`, the product `ℚ × ℚ` of two finitely cogenerated `NNRat`-modules (even in a split
short exact sequence `0 → ℚ → ℚ × ℚ → ℚ → 0` of `AddCommGroup`s) is not finitely cogenerated. -/
theorem not_isFinitelyCogenerated_nnrat_rat_prod : ¬ IsFinitelyCogenerated NNRat (ℚ × ℚ) := by
  intro hfc
  let C : ℕ → Submodule NNRat (ℚ × ℚ) := fun n ↦
    { carrier := {p : ℚ × ℚ | p = 0 ∨ (0 < p.1 ∧ 0 < p.2 ∧ (n : ℚ) * p.2 < p.1)}
      zero_mem' := Or.inl rfl
      add_mem' := by
        rintro p q (rfl | ⟨hp1, hp2, hpn⟩) (rfl | ⟨hq1, hq2, hqn⟩)
        · exact Or.inl (add_zero 0)
        · simpa using Or.inr ⟨hq1, hq2, hqn⟩
        · simpa using Or.inr ⟨hp1, hp2, hpn⟩
        · exact Or.inr ⟨add_pos hp1 hq1, add_pos hp2 hq2, by
            simp only [Prod.fst_add, Prod.snd_add]; linarith⟩
      smul_mem' := by
        rintro r p (rfl | ⟨hp1, hp2, hpn⟩)
        · exact Or.inl (smul_zero r)
        · rcases eq_or_ne r 0 with rfl | hr0
          · exact Or.inl (zero_smul NNRat p)
          · have hrpos : (0 : ℚ) < (r : ℚ) := NNRat.cast_pos.mpr (pos_iff_ne_zero.mpr hr0)
            refine Or.inr ⟨?_, ?_, ?_⟩
            · exact mul_pos hrpos hp1
            · exact mul_pos hrpos hp2
            · calc
                (n : ℚ) * ((r • p).2) = (r : ℚ) * ((n : ℚ) * p.2) := by
                  change (n : ℚ) * ((r : ℚ) * p.2) = (r : ℚ) * ((n : ℚ) * p.2)
                  ring
                _ < (r : ℚ) * p.1 := mul_lt_mul_of_pos_left hpn hrpos }
  have hinf : ⨅ n : ℕ, C n = ⊥ := by
    refine le_bot_iff.mp fun p hp ↦ ?_
    by_contra hp0
    have hp_all : ∀ n : ℕ, 0 < p.1 ∧ 0 < p.2 ∧ (n : ℚ) * p.2 < p.1 := fun n ↦
      ((Submodule.mem_iInf _).mp hp n).resolve_left hp0
    obtain ⟨_, hp2, _⟩ := hp_all 0
    let q : ℚ := p.1 / p.2
    let n : ℕ := q.num.natAbs + 1
    have hq_le : q ≤ (q.num.natAbs : ℚ) := by
      have hden : (1 : ℚ) ≤ (q.den : ℚ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr q.den_nz
      have hnum_int : q.num ≤ (q.num.natAbs : ℤ) := by omega
      have hnum : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
        simpa using (Int.cast_le (R := ℚ)).mpr hnum_int
      calc
        q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        _ ≤ (q.num.natAbs : ℚ) / (q.den : ℚ) := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (q.num.natAbs : ℚ) / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hden
        _ = (q.num.natAbs : ℚ) := div_one _
    have hn : p.1 / p.2 < (n : ℚ) := lt_of_le_of_lt hq_le (by exact_mod_cast Nat.lt_succ_self _)
    have hlt : p.1 < (n : ℚ) * p.2 := (div_lt_iff₀ hp2).mp hn
    exact absurd (hp_all n).2.2 (not_lt.mpr hlt.le)
  obtain ⟨F, hF⟩ := IsFinitelyCogenerated.exists_finset_iInf_eq_bot C hinf
  let N : ℕ := F.sup id + 1
  let p : ℚ × ℚ := ((N : ℚ) + 1, 1)
  have hp_mem : p ∈ ⨅ n ∈ F, C n := by
    refine (Submodule.mem_iInf _).mpr fun n ↦ (Submodule.mem_iInf _).mpr fun hn ↦ Or.inr ?_
    have hle : n ≤ F.sup id := Finset.le_sup (f := id) hn
    have hNpos : (0 : ℚ) < (N : ℚ) + 1 := by positivity
    have hnpos : (n : ℚ) < (N : ℚ) + 1 := by exact_mod_cast (by omega : n < N + 1)
    refine ⟨hNpos, one_pos, ?_⟩
    simpa [p] using hnpos
  rw [hF] at hp_mem
  have hp0 : p = 0 := (Submodule.mem_bot NNRat).mp hp_mem
  have h10 : (1 : ℚ) = 0 := congrArg Prod.snd hp0
  exact one_ne_zero h10

end Witnesses

end Module

end PaperLib

